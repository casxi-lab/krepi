//! The plans of the commit of a child: their order and their content against a model
//! written out from the contract, on tables on which each is executed; the tables
//! and the frames of the largest image; and the write sets and the refusals of their
//! acknowledgements.
//!
//! Feature: krepi.kernel.creation

use super::commit::*;
use super::handles::*;
use super::spawn::{DATA, TEXT};
use super::staged::PACKED;
use super::*;
use crate::page_tables::{Step as Write, WritePlan};
use crate::vm::FramePlan;
use loader::{Accepted, Boot, validate};

/// The pool of a set of lower tables.
pub(crate) type Memory = [[u64; ENTRIES]; KERNEL_TABLES];

/// A plan after the copy of the lower kernel set: the mapping of the page at an
/// address to a physical page, or the plan of a frame; and, of the operations on
/// private memory alone, the unmapping of the page at an address.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Given {
    Map(u64, u64, Kind),
    Unmap(u64),
    Frame(FramePlan),
}

/// The plans of a child of these segments, those of `spawn_segment`, in the order of
/// their staging. The image starts at the page 3 of the bundle. The takes, from the
/// last private page on, get the frames of a whole pool from its lowest on, so the
/// first private page has the highest of them.
pub(crate) fn plans_of(segments: &[[u64; 5]], limits: loader::Limits) -> Vec<Given> {
    let [window, stack] = [limits.image_window_pages, limits.image_stack_pages].map(u64::from);
    let writable = segments.iter().filter(|segment| segment[4] == 6);
    let private = writable.map(|segment| segment[3] / 0x1000).sum::<u64>() + stack;
    let mut frames = (0..private).rev().map(|frame| FRAMES + 0x1000 * frame);
    let mut given = Vec::new();
    for [offset, file, address, memory, flags] in segments.iter().copied() {
        for start in (0..memory).step_by(0x1000) {
            let (address, source) = (address + start, 0x3000 + offset + start);
            if flags == 6 {
                let frame = frames.next().expect("a frame");
                if start < file {
                    let bytes = (file - start).min(0x1000);
                    given.push(Given::Frame(FramePlan::Copy {
                        source,
                        frame,
                        bytes,
                    }));
                }
                given.push(Given::Map(address, frame, Kind::UserReadWrite));
            } else {
                let executable = flags == 5;
                let kind = [Kind::UserReadOnly, Kind::UserReadExecute][executable as usize];
                given.push(Given::Map(address, BUNDLE + source, kind));
            }
        }
    }
    let bottom = 0x40_2000_0000 + 0x1000 * (window - stack);
    let stack =
        |(page, frame): (u64, u64)| Given::Map(bottom + 0x1000 * page, frame, Kind::UserReadWrite);
    given.extend((0..).zip(frames).map(stack));
    given
}

/// Executes the steps on the tables, as the architecture crate does.
pub(crate) fn execute(memory: &mut Memory, steps: &[Write]) {
    for step in steps {
        match *step {
            Write::Zero(table) => memory[table] = [0; ENTRIES],
            Write::Store(table, entry, value) => memory[table][entry] = value,
            Write::Fence | Write::Sync | Write::Invalidate(_) => {}
        }
    }
}

/// The write plan of `given` on the tables of the process slot, of which the lowest
/// `used` are in use.
pub(crate) fn writes(memory: &Memory, slot: u32, used: usize, given: Given) -> Option<WritePlan> {
    let (mut tables, base) = (set(memory, used), SEGMENTS + slot as u64 * 0x2_1000);
    let plan = match given {
        Given::Map(address, physical, kind) => tables.map_page(address, physical, kind, base, BITS),
        Given::Unmap(address) => (tables.unmap_page(address, base, BITS)).map(|(plan, _)| plan),
        Given::Frame(_) => return None,
    };
    Some(plan.expect("a plan"))
}

/// The set of the tables, of which the lowest `used` are in use: the record counts the
/// table of a block below the last root entry, whose plan is not executed.
fn set(memory: &Memory, used: usize) -> Tables<KERNEL_TABLES, false> {
    let mut set = Tables::new(*memory);
    for _ in 1..used {
        let block = set.map_block(0x7f_c000_0000, 0, SEGMENTS, BITS);
        block.expect("a free table");
    }
    set
}

impl Fixture {
    /// The state of a root that has staged a child of the segments that the loading
    /// component accepts of these, with every page that the limits allow it.
    fn imaged(segments: &[[u64; 5]], limits: loader::Limits) -> Fixture {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.root.limits = limits;
        let begun = [OWN, PACKED, 64 << 32, 0, CHILD_IMAGE];
        assert_eq!(fixture.begins(begun), Ok(()));
        for segment in segments {
            let staged = fixture.spawn_segment(*segment);
            assert_eq!(staged.is_ok(), segment[4] < 7, "{segment:x?}");
        }
        fixture
    }

    /// Writes the tables, those that the executed plans have left, into the segment of
    /// the process slot, and gives the number of them in use.
    pub(crate) fn store(&mut self, slot: u32, memory: &Memory) -> usize {
        let tables = &mut self.segments[slot as usize].tables;
        let used = tables.used();
        *tables = set(memory, used);
        used
    }

    /// Takes tables of the segment of the process slot for other mappings, until `used`
    /// of them are in use, and unmaps every page.
    pub(crate) fn crowd(&mut self, slot: u32, used: usize) {
        self.segments[slot as usize].tables = set(&[[0; ENTRIES]; KERNEL_TABLES], used);
    }

    /// Commits what is staged and executes each plan on the segment of the child,
    /// which is in slot 0, before its acknowledgement: the plans are the copy of the
    /// lower kernel set and those of `expected`, and the result comes after them. It
    /// gives the number of the tables in use.
    fn walks(&mut self, expected: &[Given]) -> usize {
        assert_eq!(self.commits(COMMIT), Ok(None));
        let mut memory = Box::new([[0; ENTRIES]; KERNEL_TABLES]);
        assert_eq!(self.copy.0, 0);
        execute(&mut memory, &self.copy.1);
        for given in expected {
            let used = self.store(0, &memory);
            match (self.acknowledge(ROOT), *given) {
                (Ok(Step::MapPage(plan, 0)), Given::Map(..)) => {
                    assert_eq!(Some(plan), writes(&memory, 0, used, *given), "{given:x?}");
                    execute(&mut memory, &plan.steps[..plan.len]);
                }
                (Ok(Step::CopyFrame(plan)), Given::Frame(copied)) => assert_eq!(plan, copied),
                (step, _) => panic!("{:?} or another step than {given:x?}", step.err()),
            }
        }
        let last = staging::cursor_at(self.root.slots, ROOT.slot).expect("a cursor");
        assert_eq!(last.frame, 0);
        match self.acknowledge(ROOT) {
            Ok(Step::Created(handles)) => {
                assert_eq!(handles.map(|handle| handle.0), [at(FREE), at(FREE_TOO)]);
            }
            _ => panic!("another step than the result"),
        }
        self.settled();
        self.segments[0].tables.used()
    }
}

/// The plans of five images in their order. The second has a refused segment between
/// two others, which has no plan. The third has segments of each access against the
/// order of the addresses: pages with a whole page of the file, with a part of one and
/// with none, and a segment that the file ends with a page of. The last two have no
/// private page and no stack. Only the frames are writable, and the guard is unmapped.
#[test]
fn the_plans_of_a_commit_are_those_of_its_image_in_their_order() {
    let stackless = loader::Limits {
        image_stack_pages: 0,
        ..LIMITS
    };
    let base = TEXT[2];
    let mixed = [
        [0x1000, 0x1800, base + 0x5000, 0x3000, 6],
        [0, 0x2000, base, 0x2000, 5],
        [0, 0, base + 0x4000, 0x1000, 6],
        [0x2000, 0x1000, base + 0x3000, 0x1000, 4],
        [0x3000, 0x1000, base + 0x20_0000 - 0x7000, 0x2000, 6],
    ];
    let refused = [0, 0x1000, base + 0x9000, 0x1000, 7];
    for (segments, accepted, limits) in [
        (&[TEXT, DATA][..], &[TEXT, DATA][..], LIMITS),
        (&[TEXT, refused, DATA], &[TEXT, DATA], LIMITS),
        (&mixed, &mixed, LIMITS),
        (&[TEXT, DATA], &[TEXT, DATA], stackless),
        (&[TEXT], &[TEXT], stackless),
    ] {
        let expected = plans_of(accepted, limits);
        for given in &expected {
            if let Given::Map(address, physical, kind) = *given {
                assert_eq!(kind == Kind::UserReadWrite, physical >= FRAMES);
                assert_ne!(address, base + 0x20_0000 - 0x5000);
            }
        }
        // The root, the two tables of the image window and no other.
        assert_eq!(Fixture::imaged(segments, limits).walks(&expected), 3);
    }
}

/// The largest image that the limits allow: as many segments, pages of the window and
/// private pages as they allow, with a lower kernel set that leaves the tables that
/// they need. The commit takes every frame, a level 2 table and a level 3 table for each
/// 2 MiB of the window, and leaves the two of the VM window.
#[test]
fn the_largest_image_takes_the_frames_and_the_tables_of_its_limits() {
    let boot = Boot {
        record_bytes: 92,
        tables: 32 - 25,
        root_private_pages: 0,
        bundle_pages: 9,
        bundle_entries: 4,
    };
    let limits = |image_window_pages| loader::Limits {
        image_window_pages,
        ..LIMITS
    };
    let accepted = |limits| validate(None, loader::Step::Limits(boot), limits);
    let wider = accepted(limits(4 * 512 + 1));
    assert_eq!(wider, Err(loader::Error::WindowTables));
    let limits = limits(4 * 512);
    assert_eq!(accepted(limits), Ok(Accepted::Limits(limits)));
    let (base, small) = (TEXT[2], |page: u64| {
        [0, 0x1000, TEXT[2] + 0x1000 * page, 0x1000, 4]
    });
    let segments = [
        TEXT,
        [0x1000, 0x2800, base + 0x1000 * (512 - 7), 30 * 0x1000, 6],
        small(1),
        small(2 * 512 - 1),
        small(2 * 512),
        small(3 * 512 - 1),
        [0, 0x4000, base + 0x1000 * (4 * 512 - 35), 30 * 0x1000, 6],
        small(3 * 512),
    ];
    let mut fixture = Fixture::imaged(&segments, limits);
    // Kernel pages in 23 blocks of 2 MiB take 25 tables.
    let (mut memory, mut used) = (Box::new([[0; ENTRIES]; KERNEL_TABLES]), 1);
    for block in 0..23 {
        let mut kernel = set(&memory, used);
        let address = KERNEL + 0x20_0000 * block;
        let page = kernel.map_page(address, address, Kind::ReadExecute, KERNEL, BITS);
        let page = page.expect("a plan");
        execute(&mut memory, &page.steps[..page.len]);
        used = kernel.used();
    }
    assert_eq!(used, 25);
    *fixture.kernel = set(&memory, used);
    assert_eq!(fixture.walks(&plans_of(&segments, limits)), 25 + 1 + 4);
    let state = fixture.state();
    assert_eq!(
        (state.free, state.chained.iter().flatten().count()),
        (0, 63)
    );
}

/// Each of the 7 acknowledgements of [`TEXT`], [`DATA`] and the stack writes the process
/// slot of the creator alone, that of the copy as the commit itself does for the first
/// frame, and the last that of the new thread too: it is refused
/// without room for them, and passes beside other items that leave this room and in a
/// buffer that holds the slot of the creator already. Without the segment of the child
/// it is refused as well, but that of the creator is not needed. Each refusal leaves the
/// state, and the plan comes at the next call.
#[test]
fn an_acknowledgement_of_a_commit_has_1_item_and_the_last_2() {
    let full = CreationError::Object(ObjectError::WriteSetFull);
    let creator = WriteKey::Slot(Pool::Process, ROOT.slot);
    for (held, room) in [(None, 1), (Some(creator), 0)] {
        let mut fixture = Fixture::imaged(&[TEXT, DATA], LIMITS);
        assert_eq!(fixture.commits(COMMIT), Ok(None));
        for plan in 0..=7 {
            let last = plan == 7;
            fixture.segments[0].tables = tables();
            fixture.lent = 0;
            let refused = CreationError::InvalidState;
            fixture.refuses(refused, |f| f.acknowledge(ROOT).err());
            fixture.lent = 1;
            fixture.fill(held, (room + last as usize).saturating_sub(1));
            if held.is_none() || last {
                fixture.refuses(full, |f| f.acknowledge(ROOT).err());
            }
            fixture.buffers.buffer.discard();
            fixture.fill(held, room + last as usize);
            let step = fixture
                .acknowledge(ROOT)
                .unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(matches!(step, Step::Created(..)), last, "{plan}");
            fixture.settled();
        }
        fixture.refuses(CreationError::InvalidState, |f| f.acknowledge(ROOT).err());
    }
}
