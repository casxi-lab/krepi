//! The host tests of the creation of objects and processes, and what they share:
//! the state before the boot of the root on the tables of a capacity record,
//! with the arguments and the storage of its calls; the end of a write set as
//! the dispatch makes it; a child of the root; the state of the kernel, compared
//! field by field; and the model of the root, written out from the contract. The
//! tests are in the modules of their rules.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! The expected values come from the contracts of the component and of those
//! that it composes, from the frozen vectors and from the models here, never
//! from an earlier run. The core writes no translation table, so the tests, but
//! for those of the module `round_trip`, execute no plan and each acknowledgement finds
//! an empty segment; the tables that the plans of the root make are a test of the
//! board crate of QEMU virt. The storage of each table is leaked, so that a root
//! lives as long as its test.

extern crate std;

use super::*;
use crate::address_space::{Asids, BOOT_INFO, BUNDLE_WINDOW, TablePool};
use crate::capabilities::{Tables as CapabilityTables, TransferMode};
use crate::context::{Bounds, Context};
use crate::ipc::Codes;
use crate::ledger::{Amounts, Class, Parameters};
use crate::lifecycle::{self, states};
use crate::loader;
use crate::objects::{
    AllocClass, Audit, AuditCounts, CapabilityEntry, Capacities, Counts, ItemQuota, Limits,
    ObjectKind, ObjectOwner, ObjectSlot, ObjectTable, Pool, ProcessSlot, QuotaItem, QuotaRecord,
    SlotState, Storage, WriteKey, validate_capacities,
};
use crate::page_tables::{ENTRIES, Kind, Tables};
use crate::waits::WaitCopies;
use crate::{CallTables, SlotTables, vm};
use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec::Vec;

mod boot;
mod checks;
mod children;
mod commit;
mod handles;
mod objects;
mod quotas;
pub(crate) mod results;
pub(crate) mod round_trip;
mod spawn;
mod staged;
mod steps;
mod writes;

/// The capacities of the fixture of the frozen vectors: 4 processes, 8
/// threads, 8 endpoints, 8 notifications, 16 capability slots, and a control
/// reserve of one process and one thread.
const RECORD: [u32; 12] = [4, 8, 8, 8, 1, 16, 1, 1, 1, 0, 0, 0];

/// The VM part of the record: the limit of the root on committed pages, the cap
/// of each process, the frames of the page pool and the reserved field.
const VM_PART: [u32; 4] = [256, 64, 64, 0];

/// The number of the process pool.
const POOL: u64 = 1;

/// The process of the root and its thread, in the reserved slots of
/// [`RECORD`].
pub(crate) const ROOT: ObjectRef = ObjectRef {
    pool: POOL,
    slot: 3,
    generation: 1,
};
pub(crate) const THREAD: ObjectRef = ObjectRef {
    pool: POOL + 1,
    slot: 7,
    generation: 1,
};

/// The reference of zeros, in the place of a child at the boot of the root.
const NO_OBJECT: ObjectRef = ObjectRef {
    pool: 0,
    slot: 0,
    generation: 0,
};

/// The physical bases of the pool of the lower kernel set, of the private
/// allocation, of the boot bundle, of the table pool and of the segment of
/// process slot 3 in it, and of the page pool, and the physical width.
const KERNEL: u64 = 0x4000_0000;
const PRIVATE: u64 = 0x5000_0000;
const BUNDLE: u64 = 0x6000_0000;
pub(crate) const SEGMENTS: u64 = 0x8000_0000;
const SEGMENT: u64 = SEGMENTS + 3 * 0x2_1000;
const FRAMES: u64 = 0x9000_0000;
pub(crate) const BITS: u8 = 40;

/// The entry of the root, the start of its RX segment.
const ENTRY: u64 = 0x40_0000_1000;

/// The segments of the root in a bundle of 6 pages: the access, the first page
/// in the bundle, the bytes in the bundle and in memory, and the address.
const IMAGE: [[u64; 5]; 4] = [
    [1, 1, 0x2000, 0x2000, ENTRY],
    [2, 3, 0x1000, 0x1000, ENTRY + 0x2000],
    [3, 4, 0x800, 0x1800, ENTRY + 0x3000],
    [3, 5, 0x10, 0x10, ENTRY + 0x5000],
];

/// The entries of the directory of a call after that of the root, those of the
/// notation of the frozen vectors: the kind, the first page and the bytes of the
/// image of a child, of the capacity record and of the service manifest.
const FILES: [[u64; 3]; 3] = [[4, 3, 0x4000], [2, 7, 0x60], [3, 8, 0x100]];

/// The index of the image in the directory, and its plan without a segment.
const CHILD_IMAGE: u64 = 1;
const IMAGE_PLAN: loader::Plan = loader::Plan::new(CHILD_IMAGE, 0x3000, 0x4000);

/// The private pages of loaded images of [`IMAGE`]: the 3 pages of its RW
/// segments and the 16 of the stack.
const LOADED: u64 = 19;

/// The limits of loading of the fixture, those of the frozen vectors but for
/// the last three, which the default records of the boards have.
const LIMITS: loader::Limits = loader::Limits {
    image_window_pages: 512,
    image_segments: 8,
    image_private_pages: 64,
    image_stack_pages: 4,
    root_private_pages: 510,
    bundle_pages: 256,
    bundle_entries: 64,
};

/// The pools, in the order of their numbers.
const POOLS: [Pool; 6] = [
    Pool::Process,
    Pool::Thread,
    Pool::Endpoint,
    Pool::Notification,
    Pool::DeviceDirectory,
    Pool::DeviceGrant,
];

/// The items of a quota record.
const ITEMS: [QuotaItem; 7] = [
    QuotaItem::ChildProcesses,
    QuotaItem::Endpoints,
    QuotaItem::Notifications,
    QuotaItem::CapabilitySlots,
    QuotaItem::CommittedPages,
    QuotaItem::LoadedPages,
    QuotaItem::PageTables,
];

/// The capacities of a record of twelve fields, with segments of 33 tables, unlike the
/// number of those of a set.
fn capacities(record: [u32; 12]) -> Capacities {
    capacities_of(record, 33)
}

/// The same with segments of `tables` tables.
fn capacities_of(record: [u32; 12], tables: u64) -> Capacities {
    let bytes: Vec<u8> = record.iter().flat_map(|n| n.to_le_bytes()).collect();
    validate_capacities(&bytes, u64::MAX, tables, 1, 0).expect("the capacities")
}

/// The directory of a bundle of `pages` pages, which it leaks, with the segments
/// of `image` and then the entries of `files`.
fn directory(image: &[[u64; 5]], files: &[[u64; 3]], pages: u64) -> Directory<'static> {
    let count = (image.len() + files.len()) as u64;
    let mut words = std::vec![u64::from_le_bytes(*b"KREPIBB1"), 1 | (count << 32)];
    words.extend([64 + 48 * count, pages * 0x1000, ENTRY, 0, 0, 0]);
    for [access, page, file, memory, address] in image {
        words.extend([
            1 | (access << 32),
            page * 0x1000,
            *file,
            *memory,
            *address,
            0,
        ]);
    }
    for [kind, page, bytes] in files {
        words.extend([*kind, page * 0x1000, *bytes, *bytes, 0, 0]);
    }
    let mut bundle: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    bundle.resize(pages as usize * 0x1000, 0);
    Directory::parse(bundle.leak(), 0).expect("a valid bundle")
}

/// The root plan of a bundle of `pages` pages whose directory names the
/// segments of `image`.
fn plan(image: &[[u64; 5]], pages: u64) -> RootPlan {
    let plan = directory(image, &[], pages).root_plan(1);
    plan.expect("a root plan")
}

/// An empty set of lower tables.
fn tables() -> Tables<KERNEL_TABLES, false> {
    Tables::new([[0; ENTRIES]; KERNEL_TABLES])
}

/// The value of `empty`, leaked. Each large value has a frame of its own, which
/// ends before the next: the stack of a test thread has no room for all of them.
fn leaked<T>(empty: fn() -> T) -> &'static mut T {
    Box::leak(Box::new(empty()))
}

/// The state of a kernel, with the arguments and the storage of its calls,
/// which the tests of the module `dispatch` use as well.
pub(crate) struct Fixture {
    pub(crate) root: KernelRoot<'static>,
    pub(crate) ledger: Ledger,
    pub(crate) queues: RunQueues,
    pub(crate) buffers: Buffers,
    /// The copies of the modules `ipc` and `waits`.
    pub(crate) copies: &'static mut IpcCopies,
    pub(crate) waits: &'static mut WaitCopies,
    /// The process whose calls the tests make: the root, unless a test names
    /// another.
    caller: ObjectRef,
    /// The directory of the boot bundle.
    directory: &'static Directory<'static>,
    pub(crate) kernel: Box<Tables<KERNEL_TABLES, false>>,
    /// The physical base of the pool of the lower kernel set.
    pub(crate) kernel_base: u64,
    pub(crate) segments: Vec<Segment>,
    /// The process slot and the steps of the copy that the last commit gave.
    copy: (u32, Vec<crate::page_tables::Step>),
    /// The number of the segments that a call lends.
    pub(crate) lent: usize,
    plan: RootPlan,
    /// The limit of the root on committed pages.
    committed: u64,
    now: u64,
}

impl Fixture {
    /// The state before the boot of the root of [`IMAGE`] on the tables of
    /// [`RECORD`], in the third period of the ledger. The record of every
    /// segment counts 3 tables, unlike that of the lower kernel set, so that
    /// the copy of that set is seen in the segment that it fills.
    pub(crate) fn new() -> Fixture {
        Fixture::of(RECORD)
    }

    /// The same state on the tables of the record.
    fn of(record: [u32; 12]) -> Fixture {
        Fixture::with(record, VM_PART)
    }

    /// The same state on the tables of the record with this VM part.
    pub(crate) fn with(record: [u32; 12], part: [u32; 4]) -> Fixture {
        Fixture::sized(record, part, capacities(record))
    }

    /// The same state on the tables of the capacities, those of the record.
    fn sized(record: [u32; 12], part: [u32; 4], capacities: Capacities) -> Fixture {
        let fields = record.into_iter().chain(part);
        let bytes: Vec<u8> = fields.flat_map(u32::to_le_bytes).collect();
        let config = vm::check_config(&bytes, record[0]).expect("the VM part");
        let frames = config.pool_pages();
        let [
            processes,
            threads,
            endpoints,
            notifications,
            grants,
            slots,
            ..,
        ] = record;
        let pool = |count: u32| -> &'static mut [ObjectSlot] {
            std::vec![ObjectSlot::UNWRITTEN; count as usize].leak()
        };
        let entry = CapabilityEntry { words: [7; 92] };
        let entries = std::vec![entry; (processes * slots) as usize].leak();
        let capabilities = CapabilityTables::new(capacities, entries).expect("the tables");
        let storage = Storage {
            processes: std::vec![ProcessSlot::UNWRITTEN; processes as usize].leak(),
            threads: pool(threads),
            endpoints: pool(endpoints),
            notifications: pool(notifications),
            device_grants: pool(grants),
            capability_tables: entries,
        };
        let words = std::vec![0; (4 * frames + 2 * processes) as usize].leak();
        let root = KernelRoot::new(
            ObjectTable::new(capacities, POOL, storage).expect("the object table"),
            capacities,
            POOL,
            capabilities,
            Asids::new(processes, 255).expect("the ASIDs"),
            TablePool::new(SEGMENTS, processes),
            LIMITS,
            vm::Pool::new(FRAMES, frames, words, processes),
            std::vec![vm::Row::EMPTY; (processes * record[6]) as usize].leak(),
            record[6],
            config.vm_page_cap(),
            leaked(|| const { SlotTables::empty() }),
            leaked(|| const { CallTables::empty() }),
        );
        let parameters = Parameters {
            replenish_period: 100,
            control_cap: 20,
            interactive_cap: 50,
            background_cap: 25,
            kernel_margin: 5,
        };
        let none = AuditCounts {
            occupied: 0,
            released: 0,
        };
        let segment = |_| {
            let mut tables = tables();
            let page = tables.map_page(ENTRY, BUNDLE, Kind::UserReadOnly, SEGMENTS, BITS);
            page.expect("a plan");
            Segment { tables }
        };
        Fixture {
            root: root.expect("the root"),
            ledger: Ledger::new(parameters, 1_000_000, 0).expect("the ledger"),
            queues: RunQueues::new(10),
            buffers: Buffers {
                buffer: WriteSet::empty(),
                audit: Audit { pools: [none; 6] },
            },
            copies: leaked(IpcCopies::new),
            waits: leaked(WaitCopies::new),
            caller: ROOT,
            directory: leaked(|| directory(&[[1, 1, 0x2000, 0x2000, ENTRY]], &FILES, 9)),
            kernel: Box::new(tables()),
            kernel_base: KERNEL,
            segments: (0..processes).map(segment).collect(),
            copy: (0, Vec::new()),
            lent: processes as usize,
            plan: plan(&IMAGE, 6),
            committed: config.root_vm_pages() as u64,
            now: 250,
        }
    }

    /// The state after `boot_root`, whose plan is dropped.
    fn booted() -> Fixture {
        let mut fixture = Fixture::new();
        assert_eq!(fixture.boots(), Ok(ROOT));
        fixture
    }

    /// The state after the end of the boot of the root on tables of `slots`
    /// capability slots.
    pub(crate) fn completed(slots: u32) -> Fixture {
        let mut record = RECORD;
        record[5] = slots;
        Fixture::of(record).ended()
    }

    /// The same state on tables with 3 region rows for each process and this VM part.
    pub(crate) fn regions(part: [u32; 4]) -> Fixture {
        let mut record = RECORD;
        record[6] = 3;
        Fixture::with(record, part).ended()
    }

    /// The state after the end of the boot of the root, whose slot the record fixes.
    pub(crate) fn ended(mut self) -> Fixture {
        self.caller = self.boots().expect("a root");
        self.complete();
        self
    }

    /// The boot bundle as the board lends it.
    pub(crate) fn images(&self) -> Images<'static> {
        Images::new(self.directory, BUNDLE)
    }

    /// The kernel root, the parts of the CPU and the storage of the lower tables, as
    /// the board lends them.
    #[allow(clippy::type_complexity)] // The parts of one call.
    pub(crate) fn parts(
        &mut self,
    ) -> (
        &mut KernelRoot<'static>,
        (&mut Ledger, &mut RunQueues, &mut Buffers),
        Segments<'_>,
    ) {
        let lent = &mut self.segments[..self.lent];
        let segments = Segments::new(lent, &self.kernel, self.kernel_base, BITS);
        let cpu = (&mut self.ledger, &mut self.queues, &mut self.buffers);
        (&mut self.root, cpu, segments)
    }

    /// The arguments of the boot.
    fn arguments(&self) -> RootBoot {
        let boot = RootBoot::new(self.plan, PRIVATE, BUNDLE, self.committed, self.now);
        boot.expect("the arguments")
    }

    /// Calls `boot_root`.
    fn boot(&mut self) -> Result<(Process, Step<'_>), CreationError> {
        let boot = self.arguments();
        let lent = &mut self.segments[..self.lent];
        let segments = Segments::new(lent, &self.kernel, self.kernel_base, BITS);
        boot_root(
            &mut self.root,
            &mut self.ledger,
            &mut self.queues,
            &mut self.buffers,
            segments,
            boot,
        )
    }

    /// Calls `boot_root` and gives the reference of the process, whose first
    /// plan is the copy of the lower kernel set.
    fn boots(&mut self) -> Result<ObjectRef, CreationError> {
        match self.boot()? {
            (process, Step::CloneKernel(..)) => Ok(process.reference),
            _ => panic!("another first step"),
        }
    }

    /// Calls `acknowledge` for the process of the reference.
    fn acknowledge(&mut self, reference: ObjectRef) -> Result<Step<'_>, CreationError> {
        let lent = &mut self.segments[..self.lent];
        let segments = Segments::new(lent, &self.kernel, self.kernel_base, BITS);
        let process = Process { reference };
        acknowledge(&mut self.root, &mut self.buffers, segments, process)
    }

    /// Calls `acknowledge` for the root, the caller, with its segment emptied.
    fn step(&mut self) -> Result<Step<'_>, CreationError> {
        self.segments[self.caller.slot as usize].tables = tables();
        self.acknowledge(self.caller)
    }

    /// Acknowledges the plans of the root up to the end of its boot, and gives
    /// the number of the mappings.
    fn complete(&mut self) -> usize {
        let mut ended = |_: &usize| matches!(self.step(), Ok(Step::Complete));
        (0..64).find(&mut ended).expect("an end")
    }

    /// Acknowledges the plans of the commit of the caller up to its result, each with
    /// the segment of the child emptied, and gives the two handles.
    fn completes(&mut self) -> [u64; 2] {
        let caller = self.caller;
        let cursor = staging::cursor_at(self.root.slots, caller.slot).expect("a cursor");
        for _ in 0..64 {
            self.segments[cursor.child.slot as usize].tables = tables();
            match self.acknowledge(caller) {
                Ok(Step::Created(handles)) => return handles.map(|handle| handle.0),
                Ok(_) => {}
                Err(error) => panic!("{error:?}"),
            }
        }
        panic!("no end")
    }

    /// Ends the write set in progress as the dispatch does: with the write-back at
    /// `point` when its entries `passed`, and otherwise with the discard.
    pub(crate) fn finish(&mut self, passed: bool, point: FaultPoint) -> Result<(), IpcError> {
        let root = &mut self.root;
        let calls = &mut *root.calls;
        let codes = Codes {
            success: 0,
            timeout: 0,
            peer_closed: 0,
            revoked: 0,
            stale_reference: 0,
            loan_depth: 0,
        };
        self.copies.finish(
            &mut calls.ipc,
            &mut calls.waits,
            self.waits,
            &mut root.capabilities,
            &mut self.queues,
            &mut self.ledger,
            &mut root.objects,
            &mut self.buffers.buffer,
            &mut self.buffers.audit,
            &mut root.slots.contexts,
            &Bounds::new(ENTRY, 0x1000, ENTRY, 0x1000).expect("the bounds"),
            &codes,
            passed,
            point,
        )
    }

    /// Makes the entry of the capability tables in a write set of its own.
    fn table<T, E>(
        &mut self,
        entry: impl FnOnce(&mut CapabilityTables, &ObjectTable<'_>, &mut WriteSet) -> Result<T, E>,
    ) -> Result<T, E> {
        let root = &mut self.root;
        let buffer = &mut self.buffers.buffer;
        let made = entry(&mut root.capabilities, &root.objects, buffer);
        assert_eq!(self.finish(made.is_ok(), FaultPoint::NONE), Ok(()));
        made
    }

    /// Changes the quota record of the process, as no operation of the module
    /// does.
    pub(crate) fn quota(&mut self, process: ObjectRef, change: impl FnOnce(&mut QuotaRecord)) {
        let key = WriteKey::Slot(Pool::Process, process.slot);
        let changed = self.table(|_, objects, buffer| {
            buffer.stage(objects, key)?;
            let mut record = buffer.record(key).expect("a record");
            change(&mut record);
            buffer.set_record(key, record)
        });
        changed.expect("a quota record");
    }

    /// Charges `n` of the item to the process.
    fn charge(&mut self, process: ObjectRef, item: QuotaItem, n: u64) {
        self.quota(process, |record| {
            let charged = record.charge(item, n, AllocClass::Ordinary);
            charged.expect("a charge within the limit");
        });
    }

    /// A new object of the owner in the lowest free slot of the pool, charged to
    /// no one and without a capability.
    pub(crate) fn object(&mut self, pool: Pool, owner: ObjectOwner) -> ObjectRef {
        let made = self.table(|_, objects, buffer| {
            let number = POOL + pool as u64;
            let slot = objects.choose(number, AllocClass::Ordinary)?;
            buffer.stage(objects, WriteKey::Slot(pool, slot))?;
            buffer.stage(objects, WriteKey::Counts(pool))?;
            objects.occupy(buffer, number, slot, owner)
        });
        made.expect("a free slot")
    }

    /// Makes P, a process that the root owns, and its thread S: the root has the
    /// capabilities to them in the slots 2 and 3, and P copies of these with every
    /// right in its fixed slots, and a quota of one child process. The root is not
    /// charged for the two, and they have no budget, no address space and no context;
    /// the lifecycle record of P is alive, and no chain has P.
    fn child(&mut self) -> (ObjectRef, ObjectRef) {
        let owner = ObjectOwner::Process(ROOT);
        let pair = [Pool::Process, Pool::Thread].map(|pool| self.object(pool, owner));
        let [process, thread] = pair;
        self.root.slots.processes[thread.slot as usize] = Some(process);
        states::set_alive(&mut self.root.slots.records, process.slot);
        self.quota(process, |record| {
            let limits = Limits {
                child_processes: 1,
                ..Staging::EMPTY.held().shares
            };
            record.start_root(limits).expect("a new record");
        });
        let kinds = [(ObjectKind::Process, 31), (ObjectKind::Thread, 15)];
        for (slot, (kind, rights)) in (0..).zip(kinds) {
            let given = self.table(|tables, objects, buffer| {
                let (object, own) = (pair[slot as usize], slot + 2);
                tables.install(objects, buffer, ROOT, own, kind, object, rights, 0)
            });
            let (made, mode) = (given.expect("a capability"), TransferMode::Copy);
            let given = self.table(|tables, objects, buffer| {
                let kept =
                    tables.reserve(objects, buffer, ROOT, made, rights, mode, process, slot)?;
                tables.commit(objects, buffer, kept)
            });
            given.expect("a capability of P");
        }
        (process, thread)
    }

    /// Checks that no write set is in progress: the buffer, the changed counts
    /// and the copies of the ledger, of the scheduler and of the modules `ipc` and
    /// `waits` are empty.
    pub(crate) fn settled(&mut self) {
        assert_eq!(items(&self.root.objects, &mut self.buffers.buffer), 0);
        assert!(self.root.capabilities.settled(), "the changed counts");
        assert!(self.ledger.settled(), "the copies of the ledger");
        assert!(self.queues.settled(), "the copies of the scheduler");
        assert!(self.copies.settled(), "the copies of the module ipc");
        assert!(self.waits.settled(), "the copies of the waits");
    }

    /// Every field of the ledger, of the run queues and of the records of the
    /// modules `ipc` and `waits`, with the copies of the first two.
    pub(crate) fn records(&self) -> impl PartialEq + use<> {
        let calls = &self.root.calls;
        let cpu = (self.ledger.snapshot(), self.queues.snapshot());
        (cpu, calls.ipc.snapshot(), calls.waits.snapshot(self.waits))
    }

    /// Checks that the call gives the error, that it changes no field of the
    /// state and that it leaves no write set in progress.
    fn refuses(
        &mut self,
        error: CreationError,
        call: impl FnOnce(&mut Fixture) -> Option<CreationError>,
    ) {
        let (state, records) = (self.state(), self.records());
        assert_eq!(call(self), Some(error));
        assert_eq!(self.state(), state, "{error:?}");
        assert!(self.records() == records, "{error:?}");
        self.settled();
    }

    /// The state between two calls.
    pub(crate) fn state(&self) -> State {
        let (root, table) = (&self.root, &self.root.objects);
        let mut copies = WriteSet::empty();
        let mut slots = Vec::new();
        for pool in POOLS {
            let counts = table.counts(pool);
            let mut rows = Vec::new();
            for slot in 0..(counts.free + counts.allocated + counts.retired) as u32 {
                let staged = copies.stage(table, WriteKey::Slot(pool, slot));
                staged.expect("room in the buffer");
                let copy = copies.slot(pool, slot).expect("a slot");
                let count = table.capability_count(pool, slot).expect("a slot");
                rows.push((copy.state, copy.generation, quota(copy.record), count));
                copies.discard();
            }
            slots.push(rows);
        }
        let staged = copies.stage(table, WriteKey::Kernel);
        staged.expect("room in the buffer");
        let kernel = copies.record(WriteKey::Kernel).expect("the record");
        let place = |slot| staging::cursor_at(root.slots, slot).map(place);
        State {
            slots,
            counts: POOLS.map(|pool| table.counts(pool)),
            kernel: quota(kernel),
            entries: table.entries().to_vec(),
            asids: format!("{:?}", root.asids),
            processes: root.slots.processes.to_vec(),
            spaces: root
                .slots
                .spaces
                .map(|space| space.map(|s| format!("{s:?}"))),
            cursors: (0..255).map(place).collect(),
            staged: root.slots.staging.iter().map(Staging::held).collect(),
            contexts: root.slots.contexts.iter().map(registers).collect(),
            tables: self.segments.iter().map(|s| s.tables.snapshot()).collect(),
            regions: root.slots.regions.iter().map(head).collect(),
            records: root.slots.records.iter().map(life).collect(),
            rows: root.rows.iter().map(|row| format!("{row:?}")).collect(),
            pool: root.pool.snapshot(),
            audit: self.buffers.audit,
            holdings: self.ledger.admitted(),
            threads: self.queues.admitted(),
            ready: [Class::Control, Class::Interactive, Class::Background]
                .map(|class| self.queues.ready(class)),
        }
    }
}

/// A slot of a pool: its state, its generation, the items of its quota record
/// and its count of capabilities.
type Row = (SlotState, u64, [ItemQuota; 7], u64);

/// A cursor: the plan, the index of the mapping and the page in it, the bases
/// of the private allocation and of the bundle, the thread, and the [`Child`].
type Place = (RootPlan, usize, u64, u64, u64, ObjectRef, Child);

/// What a cursor holds of a commit alone: the child, the handles of its creator to it
/// and to its thread, its entry, the frame of its first private page that has no mapping
/// plan yet, and whether the copy into that frame has been given.
type Child = (ObjectRef, [u64; 2], u64, u64, bool);

/// The registers of a context: the general ones, the stack pointer, the return
/// address, `SPSR_EL1`, the two of the thread, FPCR and FPSR; and the vector
/// ones.
pub(crate) type Registers = (Vec<u64>, [u128; 32]);

/// An admitted thread: its reference, whether it is ready, its class, the
/// class of its queue and its time slice left.
type Admitted = (ObjectRef, bool, Class, Class, u64);

/// What a staging record holds beside its cursor, whether or not an operation
/// reads it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Held {
    /// Whether a creation is staged.
    pub(crate) staged: bool,
    /// The plan of the image.
    pub(crate) plan: loader::Plan,
    /// The two slots of the table of the creator and the two masks.
    pub(crate) request: [u64; 4],
    /// The shares.
    pub(crate) shares: Limits,
    /// Each grant that there is room for: the source, the rights and the slot.
    pub(crate) grants: [[u64; 3]; 4],
    /// The number of the grants.
    pub(crate) count: usize,
}

/// Every field of the state that the entries of the module may change, but for
/// those of [`Fixture::records`].
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct State {
    /// The slots of each pool.
    pub(crate) slots: Vec<Vec<Row>>,
    /// The counts of each pool.
    pub(crate) counts: [Counts; 6],
    /// The quota record of the kernel domain.
    kernel: [ItemQuota; 7],
    /// The entries of the capability tables.
    entries: Vec<CapabilityEntry>,
    /// The slots of the ASIDs.
    asids: String,
    /// The process of each thread.
    pub(crate) processes: Vec<Option<ObjectRef>>,
    /// The address space of each process.
    pub(crate) spaces: [Option<String>; 255],
    /// The cursor of each process.
    pub(crate) cursors: Vec<Option<Place>>,
    /// What each process has staged.
    pub(crate) staged: Vec<Held>,
    /// The saved context of each thread.
    pub(crate) contexts: Vec<Registers>,
    /// The number of the tables in use of each segment, and the digest of all its tables.
    pub(crate) tables: Vec<(usize, u64)>,
    /// The VM head of each process, none for an empty one, and every region row.
    pub(crate) regions: Vec<Option<String>>,
    pub(crate) rows: Vec<String>,
    /// The lifecycle record of each process slot, none for an empty one.
    pub(crate) records: Vec<Option<String>>,
    /// The page pool.
    pub(crate) pool: Pages,
    /// The audit counters.
    audit: Audit,
    /// The class, the ceiling and the holdings of each thread slot, the
    /// unallocated holdings and the root flag.
    pub(crate) holdings: (Vec<(Class, Class, Amounts)>, Amounts, bool),
    /// The admitted threads, and whether the CPU has no dispatch.
    threads: (Vec<Admitted>, bool),
    /// The slots of each run queue, with the reschedule flag.
    pub(crate) ready: [(Vec<u32>, bool); 3],
}

/// The page pool: its base; the frames, the process slots, the frame on top of the free
/// stack and the number of the free ones; and the words of the frames and then of the
/// process slots.
pub(crate) type Pages = (u64, [u32; 4], Vec<u32>);

/// A pool of `slots` process slots whose free frames are `free`, from the top of the
/// stack, and whose chains are `chains`: the process slot, the kind of its frames, 1 for
/// committed and 2 for loaded ones, and the frames from the head. Each frame is in one of
/// these lists. It has the words of the one after it, of the one before it on a chain, of
/// its kind and of none, and a process slot those of its head and of none.
pub(crate) fn pages(slots: u32, free: &[u32], chains: &[(u32, u32, &[u32])]) -> Pages {
    let none = u32::MAX;
    let lists = chains.iter().map(|(_, kind, list)| (*kind, *list));
    let lists: Vec<_> = lists.chain([(0, free)]).collect();
    let frames: usize = lists.iter().map(|(_, list)| list.len()).sum();
    let mut words = [none, 0].repeat(2 * frames + slots as usize);
    let at = |list: &[u32], place: usize| list.get(place).copied().unwrap_or(none);
    for (kind, list) in lists {
        for (place, frame) in list.iter().enumerate() {
            let before = if kind == 0 {
                none
            } else {
                at(list, place.wrapping_sub(1))
            };
            let fields = [at(list, place + 1), before, kind, 0];
            words[4 * *frame as usize..][..4].copy_from_slice(&fields);
        }
    }
    for (slot, _, list) in chains {
        words[4 * frames + 2 * *slot as usize] = at(list, 0);
    }
    let counts = [frames as u32, slots, at(free, 0), free.len() as u32];
    (FRAMES, counts, words)
}

/// The items of a quota record.
fn quota(record: QuotaRecord) -> [ItemQuota; 7] {
    ITEMS.map(|item| record.usage(item))
}

/// The fields of a VM head, or none when it is that of a new process.
fn head(head: &vm::Regions) -> Option<String> {
    (*head != vm::Regions::new()).then(|| format!("{head:?}"))
}

/// The fields of a lifecycle record, or none when it is that of a slot without a
/// process.
fn life(record: &lifecycle::Record) -> Option<String> {
    (*record != lifecycle::Record::EMPTY).then(|| format!("{record:?}"))
}

/// The same fields for an alive process that differs from the empty record in its
/// state and its links alone: its first and its last child and its neighbours before
/// and after it, each as its slot plus 1, or 0 for none.
fn alive([first, last, previous, next]: [u32; 4]) -> Option<String> {
    let empty = format!("{:?}", lifecycle::Record::EMPTY);
    let (fields, _) = empty.split_once("first_child").expect("the links are last");
    let fields = fields.replace("state: Dead", "state: Alive");
    let children = format!("first_child: {first}, last_child: {last}");
    let siblings = format!("previous_sibling: {previous}, next_sibling: {next}");
    Some(format!("{fields}{children}, {siblings} }}"))
}

/// The VM head of a process with a region, in which the map of a page is in
/// flight: every field is another than that of a new process.
fn used_head() -> vm::Regions {
    let mut other = Fixture::completed(16);
    let (root, buffers) = (&mut other.root, &mut other.buffers);
    let (head, rows) = (&mut root.slots.regions[3], &mut *root.rows);
    let (objects, buffer, audit) = (&mut root.objects, &mut buffers.buffer, &mut buffers.audit);
    let (tables, start) = (&mut other.segments[3].tables, 0x40_4000_0000);
    let made = vm::reserve(objects, head, rows, buffer, audit, ROOT, start, 1);
    assert_eq!(made, Ok(start));
    let pool = &mut root.pool;
    let step = vm::commit(
        objects, head, rows, tables, SEGMENT, BITS, pool, 1, buffer, audit, ROOT, start, 1,
    );
    assert!(matches!(step, Ok(vm::Step::Write(_))));
    std::mem::replace(head, vm::Regions::new())
}

/// The key of the VM head of the process slot in a write set: the ASCII bytes of
/// `VMREGS` above 257 items for each slot, of which the first is the head.
const fn head_of(slot: u64) -> WriteKey {
    WriteKey::Other(0x564d_5245_4753_0000 + 257 * slot)
}

/// The fields of a cursor.
fn place(cursor: staging::Cursor) -> Place {
    let (private, bundle) = (cursor.private_base, cursor.bundle_base);
    let (mapping, page) = (cursor.mapping, cursor.page);
    let handles = cursor.handles.map(|handle| handle.0);
    let child = (
        cursor.child,
        handles,
        cursor.entry,
        cursor.frame,
        cursor.copied,
    );
    (
        cursor.plan,
        mapping,
        page,
        private,
        bundle,
        cursor.thread,
        child,
    )
}

/// The registers of a context.
fn registers(context: &Context) -> Registers {
    let c = context;
    let others = [c.sp, c.elr, c.spsr, c.tpidr, c.tpidrro, c.fpcr, c.fpsr];
    ([&c.x[..], &others].concat(), c.q)
}

/// The items in the buffer, which it empties: the room that is left is counted
/// with keys that neither a component nor a test gives, since a key that the
/// buffer holds takes no room.
pub(crate) fn items(objects: &ObjectTable<'_>, buffer: &mut WriteSet) -> usize {
    let others = (0..).map(|number| WriteKey::Other(u64::MAX - number));
    let taken = others.take_while(|key| buffer.stage(objects, *key).is_ok());
    let room = taken.count();
    buffer.discard();
    64 - room
}

/// An item of a quota record.
fn item(limit: u64, ordinary: u64, control: u64) -> ItemQuota {
    ItemQuota {
        limit,
        ordinary,
        control,
    }
}

/// The state after the first write set of the boot, from the state before it:
/// the pair in the reserved slots, of the kernel domain, which is charged for
/// it; the starting limits, with the private pages; the two capabilities, each
/// the only one to its object; the process of the thread; the empty VM head; the
/// alive process, in no chain; and the cursor at the first page.
fn with_pair(before: &State) -> State {
    let mut state = before.clone();
    let owned = SlotState::Allocated(ObjectOwner::Kernel);
    let record = [
        item(3, 0, 0),
        item(8, 0, 0),
        item(8, 0, 0),
        item(16, 2, 0),
        item(256, 0, 0),
        item(510, LOADED, 0),
        item(33, 33, 0),
    ];
    state.slots[0][3] = (owned, 1, record, 1);
    state.slots[1][7] = (owned, 1, [item(0, 0, 0); 7], 1);
    for (pool, free) in [(0, 3), (1, 7)] {
        state.counts[pool].free = free;
        state.counts[pool].allocated = 1;
        state.audit.pools[pool].occupied += 1;
    }
    state.kernel[0].control = 1;
    // A usable entry of the first generation for the first process of the
    // slot: its kind with its rights above it, and its object.
    let root = &mut state.entries[3 * 16..];
    root[0].words[..7].copy_from_slice(&[1, 1, 1, 31 << 8, 1, 3, 1]);
    root[1].words[..7].copy_from_slice(&[1, 1, 1, 1 | 15 << 8, 2, 7, 1]);
    state.processes[7] = Some(ROOT);
    state.regions[3] = None;
    state.records[3] = alive([0; 4]);
    let no_child = (NO_OBJECT, [0; 2], 0, 0, false);
    state.cursors[3] = Some((plan(&IMAGE, 6), 0, 0, PRIVATE, BUNDLE, THREAD, no_child));
    state
}

/// The state after the three write sets of the boot, from the state before it:
/// that of [`with_pair`] with the admission of the thread, which gets every
/// holding and is alone in the queue of control, and with ASID 1 of the first
/// generation as the address space.
fn with_root(before: &State) -> State {
    let mut state = with_pair(before);
    let amounts = |control, interactive, background| Amounts {
        control,
        interactive,
        background,
    };
    let control = Class::Control;
    state.holdings.0[7] = (control, control, amounts(20, 50, 25));
    (state.holdings.1, state.holdings.2) = (amounts(0, 0, 0), true);
    state.threads.0.push((THREAD, true, control, control, 10));
    state.ready[0].0.push(7);
    let (free, held) = ("held: false, generation: 0", "held: true, generation: 1");
    state.asids = state.asids.replacen(free, held, 1);
    let space = "Space { token: AsidToken { asid: 1, generation: 1 }, cpus: 0 }";
    state.spaces[3] = Some(space.into());
    state
}
