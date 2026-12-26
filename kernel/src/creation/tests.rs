//! The host tests of the creation of processes: the boot of the root and the
//! round trip of its plans.
//!
//! Feature: krepi.kernel.root
//!
//! The expected values come from the contract of the component and are written
//! out here. The tests cannot execute a plan, since the core writes no
//! translation table, so each acknowledgement finds an empty segment.

extern crate std;

use super::*;
use crate::address_space::{Asids, BOOT_INFO, BUNDLE_WINDOW, Directory, ROOT_STACK_TOP, TablePool};
use crate::capabilities::{Handle, Rights, Tables as CapabilityTables};
use crate::context::USER_PSTATE;
use crate::ledger::{Class, Parameters};
use crate::objects::{
    AuditCounts, CapabilityEntry, Counts, ItemQuota, ObjectKind, ObjectSlot, ObjectTable, Pool,
    ProcessSlot, QuotaItem, Storage, WriteKey, validate_capacities,
};
use crate::page_tables::{ENTRIES, Kind};
use crate::{CallTables, SlotTables};
use std::boxed::Box;
use std::vec::Vec;

/// The capacities of the fixture of the frozen vectors: 4 processes, 8
/// threads, 8 endpoints, 8 notifications, 16 capability slots, and a control
/// reserve of one process and one thread.
const CAPACITIES: [u32; 12] = [4, 8, 8, 8, 1, 16, 1, 1, 1, 0, 0, 0];

/// The number of the process pool.
const POOL: u64 = 1;

/// The process of the root and its thread, in the reserved slots.
const ROOT: ObjectRef = ObjectRef {
    pool: POOL,
    slot: 3,
    generation: 1,
};
const THREAD: ObjectRef = ObjectRef {
    pool: POOL + 1,
    slot: 7,
    generation: 1,
};

/// The physical bases of the pool of the lower kernel set, of the private
/// allocation, of the boot bundle and of the table pool, and the physical
/// width.
const KERNEL: u64 = 0x4000_0000;
const PRIVATE: u64 = 0x5000_0000;
const BUNDLE: u64 = 0x6000_0000;
const SEGMENTS: u64 = 0x8000_0000;
const BITS: u8 = 40;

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

/// The root plan of the directory of [`IMAGE`].
fn plan() -> RootPlan {
    let size = 64 + 48 * IMAGE.len() as u64;
    let mut words = std::vec![u64::from_le_bytes(*b"KREPIBB1")];
    words.extend([
        1 | ((IMAGE.len() as u64) << 32),
        size,
        0x6000,
        ENTRY,
        0,
        0,
        0,
    ]);
    for [access, page, file, memory, address] in IMAGE {
        words.extend([1 | (access << 32), page * 0x1000, file, memory, address, 0]);
    }
    let mut bundle: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    bundle.resize(0x6000, 0);
    let directory = Directory::parse(&bundle, 0).expect("a valid bundle");
    directory.root_plan(1).expect("a root plan")
}

/// The pages of the root in their order, worked out from [`IMAGE`]: the boot
/// information, the segments, the 16 pages of the stack and the bundle.
fn pages() -> Vec<(u64, u64, Kind)> {
    let page = |n: u64| 0x1000 * n;
    let mut pages = std::vec![
        (BOOT_INFO, PRIVATE, Kind::UserReadOnly),
        (ENTRY, BUNDLE + page(1), Kind::UserReadExecute),
        (ENTRY + page(1), BUNDLE + page(2), Kind::UserReadExecute),
        (ENTRY + page(2), BUNDLE + page(3), Kind::UserReadOnly),
        (ENTRY + page(3), PRIVATE + page(1), Kind::UserReadWrite),
        (ENTRY + page(4), PRIVATE + page(2), Kind::UserReadWrite),
        (ENTRY + page(5), PRIVATE + page(3), Kind::UserReadWrite),
    ];
    let stack = ROOT_STACK_TOP - page(16);
    pages.extend((0..16).map(|n| (stack + page(n), PRIVATE + page(4 + n), Kind::UserReadWrite)));
    pages.extend((0..6).map(|n| {
        (
            BUNDLE_WINDOW + page(n),
            BUNDLE + page(n),
            Kind::UserReadOnly,
        )
    }));
    pages
}

/// An empty set of lower tables.
fn tables() -> Tables<KERNEL_TABLES, false> {
    Tables::new([[0; ENTRIES]; KERNEL_TABLES])
}

/// The state before the boot of the root, with the segments of the pool and
/// the lower kernel set.
struct Fixture {
    root: KernelRoot<'static>,
    ledger: Ledger,
    queues: RunQueues,
    buffers: Buffers,
    kernel: Box<Tables<KERNEL_TABLES, false>>,
    segments: Vec<Segment>,
}

impl Fixture {
    fn new() -> Fixture {
        let record: Vec<u8> = CAPACITIES.iter().flat_map(|n| n.to_le_bytes()).collect();
        let capacities = validate_capacities(&record, u64::MAX, 33, 1, 0).expect("the capacities");
        let slots = |count: u32| -> &'static mut [ObjectSlot] {
            std::vec![ObjectSlot::UNWRITTEN; count as usize].leak()
        };
        let entries = std::vec![CapabilityEntry { words: [7; 92] }; 4 * 16].leak();
        let capabilities = CapabilityTables::new(capacities, entries).expect("the tables");
        let storage = Storage {
            processes: std::vec![ProcessSlot::UNWRITTEN; 4].leak(),
            threads: slots(8),
            endpoints: slots(8),
            notifications: slots(8),
            device_grants: slots(1),
            capability_tables: entries,
        };
        let root = KernelRoot::new(
            ObjectTable::new(capacities, POOL, storage).expect("the object table"),
            capacities,
            POOL,
            capabilities,
            Asids::new(4, 255).expect("the ASIDs"),
            TablePool::new(SEGMENTS, 4),
            Box::leak(Box::new(SlotTables::empty())),
            Box::leak(Box::new(CallTables::empty())),
        );
        let parameters = Parameters {
            replenish_period: 100,
            control_cap: 20,
            interactive_cap: 50,
            background_cap: 20,
            kernel_margin: 10,
        };
        let none = AuditCounts {
            occupied: 0,
            released: 0,
        };
        Fixture {
            root: root.expect("the root"),
            ledger: Ledger::new(parameters, 1_000_000, 0).expect("the ledger"),
            queues: RunQueues::new(10),
            buffers: Buffers {
                buffer: WriteSet::empty(),
                audit: Audit { pools: [none; 6] },
            },
            kernel: Box::new(tables()),
            segments: (0..4).map(|_| Segment { tables: tables() }).collect(),
        }
    }

    /// Boots the root, with 256 committed pages and 510 loaded ones as limits.
    fn boot(&mut self) -> Result<(Process, Step<'_>), CreationError> {
        let segments = Segments::new(&mut self.segments, &self.kernel, KERNEL, BITS);
        let boot = RootBoot::new(plan(), PRIVATE, BUNDLE, 256, 510, 0).expect("the arguments");
        let (ledger, queues) = (&mut self.ledger, &mut self.queues);
        boot_root(
            &mut self.root,
            ledger,
            queues,
            &mut self.buffers,
            segments,
            boot,
        )
    }

    /// Acknowledges a plan of the root, lending the first `lent` segments,
    /// that of the root empty.
    fn acknowledge(&mut self, lent: usize) -> Result<Step<'_>, CreationError> {
        self.segments[ROOT.slot as usize].tables = tables();
        let segments = Segments::new(&mut self.segments[..lent], &self.kernel, KERNEL, BITS);
        let process = Process { reference: ROOT };
        acknowledge(&mut self.root, &mut self.buffers, segments, process)
    }

    /// The quota record of the kernel domain, which only a write set reads.
    fn kernel_usage(&mut self, item: QuotaItem) -> ItemQuota {
        let buffer = &mut self.buffers.buffer;
        let staged = buffer.stage(&self.root.objects, WriteKey::Kernel);
        staged.expect("room in the buffer");
        let record = buffer.record(WriteKey::Kernel).expect("the record");
        buffer.discard();
        record.usage(item)
    }
}

/// The boot of the root occupies the reserved pair, with its charges, its
/// limits, its two capabilities, its ASID and its admission, and gives the
/// copy of the lower kernel set; a second one is refused.
#[test]
fn the_boot_makes_the_root_and_gives_the_copy_of_the_kernel_tables() {
    let mut fixture = Fixture::new();
    match fixture.boot() {
        Ok((process, Step::CloneKernel(_))) => assert_eq!(process.parts(), (1, 3, 1)),
        Ok(_) => panic!("another step"),
        Err(error) => panic!("{error:?}"),
    }
    let quota = |limit, ordinary, control| ItemQuota {
        limit,
        ordinary,
        control,
    };
    let pair = fixture.kernel_usage(QuotaItem::ChildProcesses);
    assert_eq!(pair, quota(0, 0, 1));
    let root = &fixture.root;
    let slot = root.objects.resolve(ROOT, ObjectKind::Process);
    let record = slot.expect("the root").record;
    assert_eq!(record.usage(QuotaItem::ChildProcesses), quota(3, 0, 0));
    assert_eq!(record.usage(QuotaItem::Endpoints), quota(8, 0, 0));
    assert_eq!(record.usage(QuotaItem::Notifications), quota(8, 0, 0));
    assert_eq!(record.usage(QuotaItem::CommittedPages), quota(256, 0, 0));
    // The 3 pages of the RW segments and the 16 of the stack.
    assert_eq!(record.usage(QuotaItem::LoadedPages), quota(510, 19, 0));
    assert_eq!(record.usage(QuotaItem::CapabilitySlots), quota(16, 2, 0));
    let counts = |free| Counts {
        free,
        allocated: 1,
        retired: 0,
    };
    assert_eq!(root.objects.counts(Pool::Process), counts(3));
    assert_eq!(root.objects.counts(Pool::Thread), counts(7));
    for (handle, kind, rights, object) in [
        (0x1_0000, ObjectKind::Process, Rights(31), ROOT),
        (0x1_0001, ObjectKind::Thread, Rights(15), THREAD),
    ] {
        let tables = &root.capabilities;
        let found = tables.lookup(&root.objects, ROOT, Handle(handle), kind, rights);
        assert_eq!(found.expect("a capability").object, object);
    }
    assert_eq!(root.slots.processes[7], Some(ROOT));
    let space = root.slots.spaces[3].expect("the address space");
    assert_eq!(space.ttbr0(0), 1 << 48);
    assert_eq!(fixture.queues.ready(Class::Control), (std::vec![7], false));
    let refused = CreationError::Ledger(LedgerError::AdmissionRejected);
    assert_eq!(fixture.boot().err(), Some(refused));
}

/// The acknowledgements give the plan of each page in the order of the root
/// plan, and then the end, which writes the context of the thread; without the
/// segment of the root each is refused and changes nothing.
#[test]
fn the_acknowledgements_map_each_page_and_then_end_the_boot() {
    let mut fixture = Fixture::new();
    let absent = Some(CreationError::InvalidState);
    assert_eq!(fixture.acknowledge(4).err(), absent);
    assert!(fixture.boot().is_ok());
    for (address, physical, kind) in pages() {
        assert_eq!(fixture.acknowledge(3).err(), absent);
        let base = SEGMENTS + 3 * 0x2_1000;
        let expected = tables().map_page(address, physical, kind, base, BITS);
        match fixture.acknowledge(4) {
            Ok(Step::MapPage(plan)) => assert_eq!(Ok(plan), expected, "{address:#x}"),
            Ok(_) => panic!("another step at {address:#x}"),
            Err(error) => panic!("{error:?} at {address:#x}"),
        }
    }
    assert_eq!(fixture.acknowledge(3).err(), absent);
    assert_eq!(fixture.root.slots.contexts[7].sp, 0);
    assert!(matches!(fixture.acknowledge(4), Ok(Step::Complete)));
    let context = &fixture.root.slots.contexts[7];
    let (counter, stack) = (context.elr, context.sp);
    assert_eq!((counter, stack), (ENTRY, 0x40_0020_0000));
    assert_eq!(context.spsr, USER_PSTATE);
    assert_eq!(fixture.acknowledge(4).err(), absent);
}

/// Fills the empty buffer with the item `held`, when there is one, and items of
/// no component until `room` more fit.
fn fill(objects: &ObjectTable<'_>, buffer: &mut WriteSet, held: Option<WriteKey>, room: usize) {
    let others = (0..64).map(WriteKey::Other);
    for key in held.into_iter().chain(others).take(64 - room) {
        buffer.stage(objects, key).expect("room in the buffer");
    }
}

/// The functions that make every call before they look at a result give the
/// error of the first that failed, and what a later one did is only on the
/// copies: with room for no item or for one, or with the second item in the
/// full buffer already, an occupation and the end give the error of the
/// buffer; without a place for the cursor no plan of the page is made; and a
/// ledger that has admitted a root gives its error although the scheduler
/// admits the thread, which the discard undoes.
#[test]
fn the_first_error_is_given_and_what_follows_it_is_discarded() {
    let mut fixture = Fixture::new();
    let boot = RootBoot::new(plan(), PRIVATE, BUNDLE, 256, 510, 0).expect("the arguments");
    let KernelRoot {
        objects,
        capacities,
        capabilities,
        asids,
        tables: pool,
        ..
    } = &mut fixture.root;
    let (ledger, queues) = (&mut fixture.ledger, &mut fixture.queues);
    let buffers = &mut fixture.buffers;
    let checked = root::check(objects, *capacities, POOL, asids, *pool, ledger, 4, &boot);
    let checked = checked.ok().expect("the checks pass");
    let full = CreationError::Object(ObjectError::WriteSetFull);
    let counts = WriteKey::Counts(Pool::Process);
    let slot = WriteKey::Slot(Pool::Thread, 7);
    for (held, room) in [(false, 0), (false, 1), (true, 0)] {
        let buffer = &mut buffers.buffer;
        fill(objects, buffer, held.then_some(counts), room);
        let made = root::create(
            objects,
            *capacities,
            POOL,
            capabilities,
            buffer,
            &checked,
            &boot,
        );
        assert_eq!(made, Err(full), "{held} {room}");
        buffer.discard();
        fill(objects, buffer, held.then_some(slot), room);
        let ended = plans::stage_end(objects, buffer, 3, 7);
        assert_eq!(ended, Err(full), "{held} {room}");
        buffer.discard();
    }
    let (address, physical, kind) = pages()[0];
    let base = SEGMENTS + 3 * 0x2_1000;
    let expected = tables().map_page(address, physical, kind, base, BITS);
    fill(objects, &mut buffers.buffer, None, 0);
    for result in [Err(full), expected.map_err(CreationError::Table)] {
        let page = plans::next_page(staging::first(&boot, THREAD)).expect("a page");
        let segments = Segments::new(&mut fixture.segments, &fixture.kernel, KERNEL, BITS);
        let buffer = &mut buffers.buffer;
        let plan = plans::stage_page(objects, buffer, segments, 3, base, page);
        assert_eq!(plan, result);
        buffer.discard();
    }
    let buffer = &mut buffers.buffer;
    let made = root::create(
        objects,
        *capacities,
        POOL,
        capabilities,
        buffer,
        &checked,
        &boot,
    );
    assert_eq!(made, Ok((ROOT, THREAD)));
    let none = FaultPoint::NONE;
    let written = root::write_back(objects, capabilities, ledger, queues, buffers, none);
    assert_eq!(written, Ok(()));
    let mut booted = Fixture::new();
    assert!(booted.boot().is_ok());
    let ledger = &mut booted.ledger;
    let before = (ledger.snapshot(), queues.snapshot());
    let refused = root::admit(objects, ledger, queues, &mut buffers.buffer, THREAD, 0);
    let rejected = CreationError::Ledger(LedgerError::AdmissionRejected);
    assert_eq!(refused, Err(rejected));
    assert!(
        queues.snapshot() != before.1,
        "the scheduler was not called"
    );
    ledger.discard();
    queues.discard();
    assert!((ledger.snapshot(), queues.snapshot()) == before);
}
