//! The fixture of the tests of the operations: four processes with their quota
//! records, region tables and lower tables, a page pool and the bytes of its
//! frames. A plan that an entry gives changes nothing until the test executes it.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The interface. A process is the number of its slot, 0 to 3, a frame its number
//! in the pool, and [`at`] gives the address of a page of the window.
//!
//! - [`Rig::new`] makes the state before any call, and [`Rig::region`] adds a region
//!   with committed pages.
//! - [`Rig::call`] makes one [`Call`], gives its [`Outcome`] and holds its plan;
//!   [`Rig::enter`] does so for any reference, or at an armed fault-injection
//!   point. `Rig::room` is the room that a composer has left in the buffer.
//! - [`Rig::execute`] executes the plan held, and [`Rig::acknowledge`] does so
//!   unless `execute` has, and acknowledges it. [`Rig::follow`] goes on to the end
//!   of a call, [`Rig::run`] makes a call up to its end, and [`Rig::complete`]
//!   makes it again after each `Again`.
//! - [`Rig::seen`] gives the state of a process in the terms of the contract,
//!   [`Rig::stack`] the free frames, [`Rig::rows`] the row numbers in address order,
//!   and `Rig::frames` the bytes; [`Rig::snapshot`] copies every field, and
//!   [`Rig::unchanged`] compares each.
//! - [`Rig::fill`], [`Rig::load`], [`Rig::quota`], [`Rig::reset`] and a test that
//!   raises `Space::used` write as the process or another component does.

use super::*;
use crate::creation::tests::round_trip::{Memory, execute};
use crate::objects::{Counts, ObjectKind, QuotaItem, QuotaRecord, Slot};
use crate::page_tables::{ENTRIES, Step as Write, descriptor};
use std::boxed::Box;

/// Two of the processes. The others have the slots 2 and 3.
pub(super) const A: usize = 0;
pub(super) const B: usize = 1;

/// The physical width.
const BITS: u8 = 40;

/// The address of the page `page` of the window.
pub(super) fn at(page: u64) -> u64 {
    0x40_4000_0000 + page * PAGE
}

/// A call of an entry, with its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Call {
    Reserve(u64, u64),
    Commit(u64, u64),
    Decommit(u64, u64),
    Mprotect(u64, u64, u64),
    Release(u64),
    Acknowledge,
    Revoke,
}

/// What a call gives: the start of a region, a plan or the end of a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    Start(u64),
    Map(u64, u32, Kind),
    Unmap(u64),
    Zero(u32),
    Again,
    Done,
    Failed(Error),
}

/// The state of a process in the terms of the contract, by default before any call.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Seen {
    /// In address order: the start, the pages, the count, the progress if pending.
    pub(super) regions: Vec<(u64, u64, u64, Option<u64>)>,
    /// The 2 MiB slots of the VM head.
    pub(super) slots: Vec<usize>,
    /// Whether a plan is in flight.
    pub(super) busy: bool,
    /// The ordinary usages of committed and of loaded pages.
    pub(super) usage: [u64; 2],
    /// The frames of the chain from its head, and those of them that are loaded.
    pub(super) chain: Vec<u32>,
    pub(super) loaded: Vec<u32>,
    /// The mapped pages of the window in address order.
    pub(super) pages: Vec<(u64, u32, Kind)>,
    /// The number of tables in use beside the root table.
    pub(super) tables: usize,
}

/// The region table of a process, its lower tables as the executed plans have left
/// them with the number in use, and the plan in flight with whether it is executed.
pub(super) struct Space {
    pub(super) head: Regions,
    rows: Vec<Row>,
    memory: Box<Memory>,
    pub(super) used: usize,
    held: Option<(Step, bool)>,
}

/// The fixture.
pub(super) struct Rig {
    pub(super) objects: ObjectTable<'static>,
    pub(super) processes: [ObjectRef; PROCESSES],
    pub(super) pool: Pool<'static>,
    pub(super) spaces: Vec<Space>,
    /// The items that the buffer has room for when an entry is called.
    pub(super) room: u64,
    /// The bytes of the frames.
    pub(super) frames: Vec<[u8; 4096]>,
    cap: u32,
    buffer: Box<WriteSet>,
    audit: Audit,
}

/// A copy of every field that an entry can reach.
pub(super) struct Snapshot {
    objects: (Vec<Option<Slot>>, Counts, Audit),
    pool: (u64, [u32; 4], Vec<u32>),
    frames: Vec<[u8; 4096]>,
    tables: Vec<(Regions, Vec<Row>)>,
    lower: Vec<(usize, Box<Memory>)>,
}

impl Outcome {
    /// Whether the call gave a plan.
    pub(super) fn is_plan(self) -> bool {
        matches!(self, Self::Map(..) | Self::Unmap(_) | Self::Zero(_))
    }
}

/// The physical base of the segment of the process slot in the table pool.
fn base(slot: usize) -> u64 {
    0x8000_0000 + slot as u64 * 0x2_1000
}

/// The tables after the plan.
fn after(memory: &Memory, plan: &WritePlan) -> Box<Memory> {
    let mut memory = Box::new(*memory);
    memory[..plan.zero_tables].fill([0; ENTRIES]);
    execute(&mut memory, &plan.steps[..plan.len]);
    memory
}

/// The set of the tables, of which the lowest `used` are in use: the record counts
/// the table of a block below the last root entry, whose plan is not executed.
fn set(memory: &Memory, slot: usize, used: usize) -> Box<Tables<KERNEL_TABLES, false>> {
    let mut set = Box::new(Tables::new(*memory));
    for _ in 1..used {
        let block = set.map_block(0x7f_c000_0000, 0, base(slot), BITS);
        block.expect("a free table");
    }
    set
}

/// The number of the frame at the physical address.
fn number(address: u64) -> u32 {
    assert_eq!(address % PAGE, 0, "{address:#x}");
    ((address - BASE) / PAGE) as u32
}

/// The mapped pages of the window in address order. Each has one of two kinds.
fn pages(memory: &Memory, slot: usize) -> Vec<(u64, u32, Kind)> {
    let mut pages = Vec::new();
    let valid = |table: usize| (0..).zip(&memory[table]).filter(|(_, entry)| **entry != 0);
    let below = |entry: u64| (entry - base(slot)) as usize / 0x1000;
    for (_, level2) in valid(0).filter(|(index, _)| *index == 257) {
        for (block, level3) in valid(below(*level2)) {
            for (page, leaf) in valid(below(*level3)) {
                let kinds = [Kind::UserReadWrite, Kind::UserReadOnly];
                let is = |kind: &Kind| descriptor(*kind, *leaf) == *leaf;
                let kind = kinds.into_iter().find(is).expect("a kind of a page");
                let frame = number(leaf & 0xffff_ffff_f000);
                pages.push((at(block * 512 + page), frame, kind));
            }
        }
    }
    pages
}

/// The bits of a set of words, in ascending order.
fn members(words: &[u64]) -> Vec<usize> {
    let member = |bit: &usize| words[bit / 64] >> (bit % 64) & 1 != 0;
    (0..words.len() * 64).filter(member).collect()
}

impl Rig {
    /// The state of a pool of `frames` frames, region tables of `rows` rows, the cap
    /// `cap` and processes that may commit `limit` pages and hold 4 loaded ones.
    pub(super) fn new(frames: u32, rows: usize, cap: u32, limit: u64) -> Rig {
        let (objects, processes) = table();
        let words = 4 * frames as usize + 2 * SLOTS as usize;
        let metadata = std::vec![UNWRITTEN; words].leak();
        let memory = Box::new([[0; ENTRIES]; KERNEL_TABLES]);
        let space = |_| Space {
            head: Regions::new(),
            rows: std::vec![Row::EMPTY; rows],
            memory: memory.clone(),
            used: 1,
            held: None,
        };
        let nothing = AuditCounts {
            occupied: 0,
            released: 0,
        };
        let mut rig = Rig {
            objects,
            processes,
            pool: Pool::new(BASE, frames, metadata, SLOTS),
            spaces: (0..PROCESSES).map(space).collect(),
            room: 64,
            cap,
            buffer: Box::new(WriteSet::empty()),
            audit: Audit {
                pools: [nothing; 6],
            },
            frames: std::vec![[0; 4096]; frames as usize],
        };
        let limits = Limits {
            child_processes: 0,
            endpoints: 0,
            notifications: 0,
            committed_pages: limit,
            loaded_pages: 4,
        };
        for slot in 0..PROCESSES {
            let mut record = rig.record(slot);
            record.start_root(limits).expect("a new record");
            rig.quota(slot, record);
        }
        rig
    }

    /// Makes the call for the process of the slot.
    pub(super) fn call(&mut self, slot: usize, call: Call) -> Result<Outcome, Error> {
        self.enter(self.processes[slot], call, false)
    }

    /// Makes the call for the reference, whose slot gives the parts of a process, at a
    /// fault-injection point when `armed`.
    pub(super) fn enter(
        &mut self,
        process: ObjectRef,
        call: Call,
        armed: bool,
    ) -> Result<Outcome, Error> {
        let slot = process.slot as usize % PROCESSES;
        self.stage(self.room..64);
        let space = &mut self.spaces[slot];
        let mut lower = set(&space.memory, slot, space.used);
        let (head, rows, tables) = (&mut space.head, &mut space.rows[..], &mut *lower);
        let (objects, pool) = (&mut self.objects, &mut self.pool);
        let (buffer, audit) = (&mut *self.buffer, &mut self.audit);
        let (base, cap) = (base(slot), self.cap);
        macro_rules! operation {
            ($entry:ident($($argument:expr),*)) => {
                if armed {
                    operations::$entry(objects, head, rows, $($argument),*, FaultPoint::armed())
                } else {
                    $entry(objects, head, rows, $($argument),*)
                }
            };
        }
        let mut start = None;
        let given = match call {
            Call::Reserve(address, pages) => {
                let given = operation!(reserve(buffer, audit, process, address, pages));
                start = given.ok();
                given.map(|_| Step::Done)
            }
            Call::Commit(address, pages) => operation!(commit(
                tables, base, BITS, pool, cap, buffer, audit, process, address, pages
            )),
            Call::Decommit(address, pages) => operation!(decommit(
                tables, base, BITS, buffer, audit, process, address, pages
            )),
            Call::Mprotect(address, pages, protection) => operation!(mprotect(
                tables, base, BITS, buffer, audit, process, address, pages, protection
            )),
            Call::Release(address) => {
                operation!(release(tables, base, BITS, buffer, audit, process, address))
            }
            Call::Acknowledge => acknowledge(
                objects, head, rows, tables, base, BITS, pool, buffer, audit, process,
            ),
            Call::Revoke => revoke_step(objects, head, pool, buffer, audit, process),
        };
        space.used = lower.used();
        // The entry has left the buffer empty, of the keys from before it as well.
        self.stage(64..128);
        self.buffer.discard();
        let step = given?;
        if let Some(start) = start {
            return Ok(Outcome::Start(start));
        }
        let outcome = self.read(slot, step);
        self.spaces[slot].held = outcome.is_plan().then_some((step, false));
        Ok(outcome)
    }

    /// Stages keys of another component, for which the buffer has room.
    fn stage(&mut self, keys: std::ops::Range<u64>) {
        for key in keys {
            let staged = self.buffer.stage(&self.objects, WriteKey::Other(key));
            staged.expect("room in the buffer");
        }
    }

    /// The step in the terms of the contract. A plan maps a page to a frame of the
    /// process that no page maps, removes a page with `Store` and `Invalidate`, or
    /// zeroes such a frame.
    fn read(&self, slot: usize, step: Step) -> Outcome {
        let own = |frame: u32| {
            assert!(self.chain(slot).contains(&frame), "{step:?}");
            let all = (0..PROCESSES).flat_map(|slot| pages(&self.spaces[slot].memory, slot));
            assert!(all.into_iter().all(|page| page.1 != frame), "{step:?}");
        };
        let plan = match step {
            Step::Again => return Outcome::Again,
            Step::Done => return Outcome::Done,
            Step::Failed(error) => return Outcome::Failed(error),
            Step::Frame(FramePlan::Copy { .. }) => panic!("{step:?}"),
            Step::Frame(FramePlan::Zero { frame }) => {
                own(number(frame));
                return Outcome::Zero(number(frame));
            }
            Step::Write(plan) => plan,
        };
        let memory = &self.spaces[slot].memory;
        let (before, after) = (pages(memory, slot), pages(&after(memory, &plan), slot));
        let maps = after.len() > before.len();
        let changed = (0..).find(|index| before.get(*index) != after.get(*index));
        let changed = changed.expect("a page that changes");
        let (address, frame, kind) = if maps { after } else { before }[changed];
        if maps {
            own(frame);
            return Outcome::Map(address, frame, kind);
        }
        let [Write::Store(_, _, 0), Write::Invalidate(page)] = plan.steps[..plan.len] else {
            panic!("{step:?}");
        };
        assert_eq!(page, address, "{step:?}");
        Outcome::Unmap(address)
    }

    /// Executes the plan in flight of the process, which has not been executed.
    pub(super) fn execute(&mut self, slot: usize) {
        let space = &mut self.spaces[slot];
        let Some((step, false)) = space.held else {
            panic!("no plan to execute");
        };
        space.held = Some((step, true));
        match step {
            Step::Write(plan) => space.memory = after(&space.memory, &plan),
            Step::Frame(FramePlan::Zero { frame }) => {
                self.frames[number(frame) as usize] = [0; 4096];
            }
            _ => panic!("{step:?}"),
        }
    }

    /// Executes the plan in flight of the process, unless `execute` has, and
    /// acknowledges it.
    pub(super) fn acknowledge(&mut self, slot: usize) -> Result<Outcome, Error> {
        if let Some((_, false)) = self.spaces[slot].held {
            self.execute(slot);
        }
        self.call(slot, Call::Acknowledge)
    }

    /// Acknowledges the plan `given` and each after it: all of them in their
    /// order, and what ends the call.
    pub(super) fn follow(&mut self, slot: usize, given: Outcome) -> (Vec<Outcome>, Outcome) {
        let (mut plans, mut given) = (Vec::new(), given);
        while given.is_plan() {
            plans.push(given);
            given = self.acknowledge(slot).expect("the next step");
        }
        (plans, given)
    }

    /// Makes the call with all its plans: the plans and what ends it.
    pub(super) fn run(&mut self, slot: usize, call: Call) -> (Vec<Outcome>, Outcome) {
        let given = self.call(slot, call);
        self.follow(slot, given.expect("a call that succeeds"))
    }

    /// Makes the call with all its plans, and again after each `Again`, up to its
    /// result: the number of the calls.
    pub(super) fn complete(&mut self, slot: usize, call: Call) -> usize {
        let mut calls = 1;
        loop {
            match self.run(slot, call).1 {
                Outcome::Again => calls += 1,
                Outcome::Failed(error) => panic!("{call:x?}: {error:?}"),
                _ => return calls,
            }
        }
    }

    /// Reserves the `pages` pages from the page `page` and commits the first `count`.
    pub(super) fn region(&mut self, slot: usize, page: u64, pages: u64, count: u64) {
        self.complete(slot, Call::Reserve(at(page), pages));
        if count > 0 {
            self.complete(slot, Call::Commit(at(page), count));
        }
    }

    /// The process as the contract describes it.
    pub(super) fn seen(&self, slot: usize) -> Seen {
        let space = &self.spaces[slot];
        let region = |number: usize| {
            let row = &space.rows[number];
            let progress = matches!(row.phase, Phase::Pending).then_some(row.progress);
            (row.start, row.pages, row.count, progress)
        };
        let record = self.record(slot);
        let usage = |item| record.usage(item).ordinary;
        let loaded = |frame: &u32| self.pool.metadata[*frame as usize * 4 + 2] == LOADED;
        let chain = self.chain(slot);
        Seen {
            regions: self.rows(slot).into_iter().map(region).collect(),
            slots: members(&space.head.slots),
            busy: !matches!(space.head.cursor, Cursor::None),
            usage: [QuotaItem::CommittedPages, QuotaItem::LoadedPages].map(usage),
            loaded: chain.iter().copied().filter(loaded).collect(),
            chain,
            pages: pages(&space.memory, slot),
            tables: space.used - 1,
        }
    }

    /// The numbers of the rows in use in address order, once the links of the two
    /// directions and the set of the rows in use agree.
    pub(super) fn rows(&self, slot: usize) -> Vec<usize> {
        let Space { head, rows, .. } = &self.spaces[slot];
        let (mut order, mut previous, mut next) = (Vec::new(), 0, head.first);
        while next != 0 {
            let row = &rows[next as usize - 1];
            assert_eq!(row.previous, previous, "the row {}", next - 1);
            order.push(next as usize - 1);
            assert!(order.len() <= rows.len(), "the links turn back");
            (previous, next) = (next, row.next);
        }
        let mut used = order.clone();
        used.sort_unstable();
        assert_eq!(members(&head.used), used);
        order
    }

    /// The frames from `first` along their links, each of them free or, once the links
    /// of the two directions agree, each of them held.
    fn links(&self, first: u32, free: bool) -> Vec<u32> {
        let (mut frames, mut previous, mut next) = (Vec::new(), NONE, first);
        while next != NONE {
            let words = &self.pool.metadata[next as usize * 4..];
            assert_eq!(words[2] == FREE, free, "the frame {next}");
            assert!(free || words[1] == previous, "the frame {next}");
            frames.push(next);
            assert!(frames.len() <= self.frames.len(), "the links turn back");
            (previous, next) = (next, words[0]);
        }
        frames
    }

    /// The frames of the chain of the process from its head.
    fn chain(&self, slot: usize) -> Vec<u32> {
        self.links(self.pool.metadata[self.frames.len() * 4 + slot * 2], false)
    }

    /// The free frames from the top of the stack.
    pub(super) fn stack(&self) -> Vec<u32> {
        let stack = self.links(self.pool.top, true);
        assert_eq!(stack.len() as u64, self.pool.free());
        stack
    }

    /// Writes the byte into the `pages` pages from the address, each of which is
    /// mapped and writable.
    pub(super) fn fill(&mut self, slot: usize, address: u64, pages: u64, byte: u8) {
        let mut mapped = self.seen(slot).pages;
        mapped.retain(|page| address <= page.0 && page.0 < address + pages * PAGE);
        assert_eq!(mapped.len() as u64, pages, "{address:#x}");
        for (_, frame, kind) in mapped {
            assert_eq!(kind, Kind::UserReadWrite);
            self.frames[frame as usize] = [byte; 4096];
        }
    }

    /// Takes a loaded frame for the process and charges its page.
    pub(super) fn load(&mut self, slot: usize) {
        let mut record = self.record(slot);
        let charged = record.charge(QuotaItem::LoadedPages, 1, AllocClass::Ordinary);
        charged.expect("a page within the limit");
        self.quota(slot, record);
        let taken = self.pool.take(&mut self.objects, self.processes[slot]);
        taken.expect("a free frame");
    }

    /// The quota record of the process.
    pub(super) fn record(&self, slot: usize) -> QuotaRecord {
        let found = self
            .objects
            .resolve(self.processes[slot], ObjectKind::Process);
        found.expect("a live process").record
    }

    /// Writes the quota record of the process.
    pub(super) fn quota(&mut self, slot: usize, record: QuotaRecord) {
        let key = WriteKey::Slot(ObjectPool::Process, slot as u32);
        let (objects, buffer) = (&mut self.objects, &mut self.buffer);
        buffer.stage(objects, key).expect("room in the buffer");
        buffer.set_record(key, record).expect("the copy");
        let written = buffer.commit(objects, &mut self.audit, FaultPoint::NONE);
        written.expect("a commit");
    }

    /// Resets the lower tables of the process, as its end does before the revocation.
    pub(super) fn reset(&mut self, slot: usize) {
        let space = &mut self.spaces[slot];
        assert!(space.held.is_none(), "a plan is in flight");
        space.memory = after(&space.memory, &set(&space.memory, slot, space.used).reset());
        space.used = 1;
    }

    /// A copy of every field.
    pub(super) fn snapshot(&mut self) -> Snapshot {
        let (objects, buffer) = (&self.objects, &mut self.buffer);
        let copy = |slot| {
            let key = WriteKey::Slot(ObjectPool::Process, slot);
            buffer.stage(objects, key).expect("room in the buffer");
            buffer.slot(ObjectPool::Process, slot)
        };
        let slots = (0..SLOTS).map(copy).collect();
        self.buffer.discard();
        let counts = self.objects.counts(ObjectPool::Process);
        let table = |space: &Space| (Regions { ..space.head }, space.rows.clone());
        let lower = |space: &Space| (space.used, space.memory.clone());
        Snapshot {
            objects: (slots, counts, self.audit),
            pool: snapshot(&self.pool),
            frames: self.frames.clone(),
            tables: self.spaces.iter().map(table).collect(),
            lower: self.spaces.iter().map(lower).collect(),
        }
    }

    /// Checks that every field is as in the copy.
    pub(super) fn unchanged(&mut self, before: &Snapshot, place: &str) {
        let after = self.snapshot();
        assert_eq!(after.objects, before.objects, "{place}: the object table");
        assert_eq!(after.tables, before.tables, "{place}: the region tables");
        assert!(after.pool == before.pool, "{place}: the page pool");
        assert!(after.lower == before.lower, "{place}: the lower tables");
        assert!(after.frames == before.frames, "{place}: the frames");
    }
}
