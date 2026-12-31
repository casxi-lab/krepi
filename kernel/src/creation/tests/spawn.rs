//! The staging of a segment: the plan that it leaves in the staging record of
//! its caller, a caller without a staged creation, and a write set that fails.
//! The tests begin the creation with `spawn_begin`.
//! The checks of a segment are tested in the module `loader`.
//!
//! Feature: krepi.kernel.dispatch

use super::*;
use crate::loader::{Accepted, Error, Plan, validate};

/// A page of instructions at the start of the image window, from the start of
/// the image, and a page for writing after it: the arguments of two calls.
pub(super) const TEXT: [u64; 5] = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
pub(super) const DATA: [u64; 5] = [0x1000, 0x800, 0x40_2000_1000, 0x1000, 6];

/// The error of the check that the caller has staged a creation.
const NOT_STAGED: CreationError = CreationError::Loader(Error::NotStaged);

/// The segment of the five arguments.
fn segment([offset, file_bytes, address, memory_bytes, flags]: [u64; 5]) -> loader::Segment {
    loader::Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    }
}

/// The plan of the image with these segments, as the loading component gives
/// it.
pub(super) fn planned(segments: &[[u64; 5]]) -> Plan {
    segments.iter().fold(IMAGE_PLAN, |plan, arguments| {
        let step = loader::Step::Segment(segment(*arguments));
        match validate(Some(plan), step, LIMITS) {
            Ok(Accepted::Segment(next)) => next,
            other => panic!("{other:?}"),
        }
    })
}

impl Fixture {
    /// The state after the boot of the root, which has staged a child of the image
    /// for the slots 2 and 3 of its table.
    pub(crate) fn staged() -> Fixture {
        let mut fixture = Fixture::completed(16);
        let slots_and_masks = 2 | 3 << 16 | 31 << 32 | 15 << 37;
        let begun = fixture.begins([1 << 16, slots_and_masks, 0, 0, CHILD_IMAGE]);
        assert_eq!(begun, Ok(()));
        fixture
    }

    /// Calls `spawn_segment`.
    pub(super) fn spawn_segment(&mut self, arguments: [u64; 5]) -> Result<(), CreationError> {
        let [offset, file, address, memory, flags] = arguments;
        let (root, buffers, caller) = (&mut self.root, &mut self.buffers, self.caller);
        spawn_segment(root, buffers, caller, offset, file, address, memory, flags)
    }

    /// The same call with the fault-injection point of its write set armed.
    fn spawn_segment_at_fault(&mut self, arguments: [u64; 5]) -> Option<CreationError> {
        let (root, point) = (&mut self.root, FaultPoint::armed());
        let (objects, slots) = (&mut root.objects, &mut *root.slots);
        let (buffers, segment) = (&mut self.buffers, segment(arguments));
        segments::spawn_segment(objects, root.limits, slots, buffers, ROOT, segment, point).err()
    }
}

/// Each segment comes after those that the plan holds, and nothing else of the
/// state changes.
#[test]
fn ex1_a_segment_joins_the_plan_of_its_caller_and_changes_nothing_else() {
    let mut fixture = Fixture::staged();
    let mut expected = fixture.state();
    assert_eq!(expected.staged[3].plan, IMAGE_PLAN);
    for (arguments, after) in [(TEXT, &[TEXT][..]), (DATA, &[TEXT, DATA])] {
        assert_eq!(fixture.spawn_segment(arguments), Ok(()));
        expected.staged[3].plan = planned(after);
        assert_eq!(fixture.state(), expected);
        fixture.settled();
    }
}

/// A segment that the loading component refuses gives the error of that
/// component as it is, by the limits of the kernel root, and leaves the plan:
/// the plan holds two pages, of which a third segment shares the first, and
/// has 63 private pages left. The protections 1 and 3 that an `mprotect` takes, to
/// read and to read and write, are no flags of a segment.
#[test]
fn ex2_a_refused_segment_leaves_the_plan() {
    let mut fixture = Fixture::staged();
    assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
    assert_eq!(fixture.spawn_segment(DATA), Ok(()));
    let next = 0x40_2000_2000;
    let third = [0, 0x1000, next, 0x1000, 5];
    for (error, arguments) in [
        (Error::Bounds, [0, 0x1000, next, 0, 5]),
        (Error::Alignment, [1, 0x1000, next, 0x1000, 5]),
        (Error::Overflow, [0, 0, u64::MAX - 0xfff, 0x1000, 6]),
        (Error::Permissions, [0, 0x1000, next, 0x1000, 7]),
        (Error::Permissions, [0, 0x1000, next, 0x1000, 1]),
        (Error::Permissions, [0, 0x1000, next, 0x1000, 3]),
        (Error::Truncated, [0x4000, 0x1000, next, 0x1000, 5]),
        (Error::Overlap, TEXT),
        (Error::PrivatePages, [0, 0, next, 64 * 0x1000, 6]),
    ] {
        let error = CreationError::Loader(error);
        fixture.refuses(error, |f| f.spawn_segment(arguments).err());
    }
    fixture.root.limits.image_segments = 2;
    let full = CreationError::Loader(Error::Capacity);
    fixture.refuses(full, |f| f.spawn_segment(third).err());
    fixture.root.limits.image_segments = 3;
    assert_eq!(fixture.spawn_segment(third), Ok(()));
}

/// The write set has 1 item, the process slot of the caller: it has room
/// beside 63 others, and in a full buffer that holds that slot already.
#[test]
fn the_write_set_of_a_segment_is_the_process_slot_of_its_caller() {
    let slot = WriteKey::Slot(Pool::Process, ROOT.slot);
    for (held, room) in [(None, 1), (Some(slot), 0)] {
        let mut fixture = Fixture::staged();
        fixture.fill(held, room);
        assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
        assert_eq!(fixture.state().staged[3].plan, planned(&[TEXT]));
        fixture.settled();
    }
}

/// A caller whose record is empty has staged nothing, and neither has one
/// whose record holds a cursor, whatever the plan beside it, or a slot without
/// a record; after the end of the boot no plan is staged, though one lay beside
/// the cursor.
#[test]
fn ex3_a_caller_without_a_staged_creation_is_refused() {
    let mut fixture = Fixture::new();
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
    assert_eq!(fixture.boots(), Ok(ROOT));
    staging::set_plan(fixture.root.slots, ROOT.slot, IMAGE_PLAN);
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
    fixture.complete();
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
    staging::set_plan(fixture.root.slots, 255, IMAGE_PLAN);
    assert_eq!(staging::plan_at(fixture.root.slots, 255), None);
}

/// A write set that fails, at its fault-injection point or for want of room in
/// the buffer, is discarded and leaves the plan, to which the same segment is
/// then added.
#[test]
fn a_failed_write_set_leaves_the_plan() {
    let mut fixture = Fixture::staged();
    let fault = CreationError::Object(ObjectError::InjectedFault);
    fixture.refuses(fault, |f| f.spawn_segment_at_fault(TEXT));
    let before = fixture.state();
    let full = CreationError::Object(ObjectError::WriteSetFull);
    fixture.fill(None, 0);
    assert_eq!(fixture.spawn_segment(TEXT), Err(full));
    fixture.settled();
    assert_eq!(fixture.state(), before);
    assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
    assert_eq!(fixture.state().staged[3].plan, planned(&[TEXT]));
}
