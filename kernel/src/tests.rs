//! The host tests of the kernel root: the bytes of its types and of their
//! fields, the empty tables of the slots, the premises that `KernelRoot::new`
//! checks, at their limits, and what the first return of a process gives.
//!
//! Feature: krepi.kernel.root
//!
//! The expected values come from the contract of the creation component. The
//! storage of each table is leaked, so that a root lives as long as the test.

extern crate std;

use super::*;
use crate::address_space::{Access, RootPlan};
use crate::capabilities::Tables;
use crate::creation::Staging;
use crate::objects::{
    Audit, AuditCounts, CapabilityEntry, FaultPoint, ObjectOwner, ObjectSlot, ProcessSlot, Storage,
    WriteKey, WriteSet, validate_capacities,
};
use std::boxed::Box;
use std::format;
use std::vec::Vec;

/// The number of the process pool.
const POOL: u64 = 1;

/// The processes, the threads, the endpoints and the notifications of the
/// largest object table that a root takes.
const LARGEST: [u32; 4] = [255, 256, 256, 256];

/// The limits of loading, which these tests only keep.
const LIMITS: loader::Limits = loader::Limits {
    image_window_pages: 512,
    image_segments: 8,
    image_private_pages: 64,
    image_stack_pages: 4,
    root_private_pages: 510,
    bundle_pages: 256,
    bundle_entries: 64,
};

/// The capacities of a record with these four pools, one device grant and
/// capability tables of two slots.
fn capacities(pools: [u32; 4]) -> Capacities {
    let [processes, threads, endpoints, notifications] = pools;
    let mut record = [0; 12];
    record[..7].copy_from_slice(&[processes, threads, endpoints, notifications, 1, 2, 1]);
    let bytes: Vec<u8> = record
        .iter()
        .flat_map(|field| field.to_le_bytes())
        .collect();
    validate_capacities(&bytes, u64::MAX, 33, 1, 0).expect("a valid record")
}

/// The error of [`root`], if any, which leaves the tables of the slots empty.
fn error(pools: [u32; 4], stated: [u32; 4], first_pool: u64) -> Option<ObjectError> {
    let mut tables = Box::new(SlotTables::empty());
    let error = root(pools, stated, first_pool, pools[0], &mut tables).err();
    assert_empty(&tables);
    error
}

/// The result of `KernelRoot::new` for an object table of the pools `pools`,
/// whose first pool is [`POOL`], with the capacities of the pools `stated`, the
/// first pool number `first_pool` and a page pool of one frame for `chains`
/// process slots. Each process has one region row.
fn root(
    pools: [u32; 4],
    stated: [u32; 4],
    first_pool: u64,
    chains: u32,
    tables: &mut SlotTables,
) -> Result<KernelRoot<'_>, ObjectError> {
    root_with(pools, stated, first_pool, chains, (pools[0], 1), tables)
}

/// The same with this number of region rows and this number for each process.
fn root_with(
    pools: [u32; 4],
    stated: [u32; 4],
    first_pool: u64,
    chains: u32,
    (rows, vm_regions): (u32, u32),
    tables: &mut SlotTables,
) -> Result<KernelRoot<'_>, ObjectError> {
    let capacity = capacities(pools);
    let words = std::vec![0; 4 + 2 * chains as usize].leak();
    let slots = |count: u32| -> &'static mut [ObjectSlot] {
        std::vec![ObjectSlot::UNWRITTEN; count as usize].leak()
    };
    let entries = std::vec![CapabilityEntry { words: [7; 92] }; 2 * pools[0] as usize].leak();
    let capabilities = Tables::new(capacity, entries).expect("the capability tables");
    let storage = Storage {
        processes: std::vec![ProcessSlot::UNWRITTEN; pools[0] as usize].leak(),
        threads: slots(pools[1]),
        endpoints: slots(pools[2]),
        notifications: slots(pools[3]),
        device_grants: slots(1),
        capability_tables: entries,
    };
    KernelRoot::new(
        ObjectTable::new(capacity, POOL, storage).expect("the object table"),
        capacities(stated),
        first_pool,
        capabilities,
        Asids::new(255, 255).expect("the ASIDs"),
        TablePool::new(0x8000_0000, 255),
        LIMITS,
        vm::Pool::new(0x9000_0000, 1, words, chains),
        std::vec![vm::Row::EMPTY; rows as usize].leak(),
        vm_regions,
        1,
        tables,
        Box::leak(Box::new(CallTables::empty())),
    )
}

/// Checks that no slot has a context, an address space or a process: every
/// register is 0 and the others are none. Every VM head and every lifecycle record
/// is empty.
fn assert_empty(tables: &SlotTables) {
    for context in &tables.contexts {
        let c = context;
        assert_eq!((c.x, c.q), ([0; 31], [0; 32]));
        let others = [c.sp, c.elr, c.spsr, c.tpidr, c.tpidrro, c.fpcr, c.fpsr];
        assert_eq!(others, [0; 7]);
    }
    assert!(tables.spaces.iter().all(|space| space.is_none()));
    assert!(tables.processes.iter().all(|process| process.is_none()));
    let empty = vm::Regions::new();
    assert!(tables.regions.iter().all(|head| *head == empty));
    let empty = lifecycle::Record::EMPTY;
    assert!(tables.records.iter().all(|record| *record == empty));
}

/// The tables of the slots start empty; the tests of the module `creation`
/// check that no staging record has a cursor or a plan and that every field of
/// an empty one is 0, and those of the module `lifecycle` that every field of its
/// empty record is. The root plan of an empty record has every number 0, the
/// first access and the first source, and an empty VM head every number 0 and the
/// first cursor, so that the tables can lie in zeroed storage, as in the image
/// `root-boot`.
#[test]
fn the_tables_of_the_slots_start_empty() {
    assert_empty(&Box::new(SlotTables::empty()));
    let mapping = "RootMapping { address: 0, pages: 0, source: Bundle(0), access: ReadExecute }";
    let mappings = [mapping; 11].join(", ");
    let plan = format!("private_pages: 0, mappings: [{mappings}], count: 0, entry: 0");
    let empty = format!("{:?}", RootPlan::EMPTY);
    assert_eq!(empty, format!("RootPlan {{ {plan} }}"));
    assert_eq!(Access::ReadExecute as u8, 0);
    let zeros = [[0; 4].as_slice(), &[0; 8]].map(|words| format!("{words:?}"));
    let head = format!("used: {}, first: 0, slots: {}", zeros[0], zeros[1]);
    let empty = format!("{:?}", vm::Regions::new());
    assert_eq!(empty, format!("Regions {{ {head}, cursor: None }}"));
}

/// The bytes of the three types, of their 21 fields, of a staging record, of a VM
/// head, of a lifecycle record and of a region row.
#[test]
fn the_root_and_its_tables_have_their_sizes() {
    assert_eq!(size_of::<KernelRoot<'_>>(), 5_864);
    assert_eq!(size_of::<ObjectTable<'_>>(), 536);
    assert_eq!(size_of::<Capacities>(), 64);
    assert_eq!(size_of::<Tables>(), 1_040);
    assert_eq!(size_of::<Asids>(), 4_088);
    assert_eq!(size_of::<TablePool>(), 16);
    assert_eq!(size_of::<loader::Limits>(), 28);
    assert_eq!(size_of::<vm::Pool<'_>>(), 40);
    // The region rows, their number for each process and the cap of its pages.
    assert_eq!(size_of::<(&mut [vm::Row], u32, u32)>(), 24);
    // The two borrowed groups and the first pool number.
    assert_eq!(size_of::<(&mut SlotTables, &mut CallTables, u64)>(), 24);
    assert_eq!(size_of::<[Context; THREADS]>(), 208_896);
    assert_eq!(size_of::<[Option<Space>; PROCESSES]>(), 8_160);
    assert_eq!(size_of::<[Option<ObjectRef>; THREADS]>(), 8_192);
    assert_eq!(size_of::<Staging>(), 1_120);
    assert_eq!(size_of::<[Staging; PROCESSES]>(), 285_600);
    assert_eq!(size_of::<vm::Regions>(), 152);
    assert_eq!(size_of::<[vm::Regions; PROCESSES]>(), 38_760);
    assert_eq!(size_of::<lifecycle::Record>(), 184);
    assert_eq!(size_of::<SlotTables>(), 596_528);
    assert_eq!(size_of::<vm::Row>(), 64);
    assert_eq!(size_of::<Ipc>(), 67_584);
    assert_eq!(size_of::<Waits>(), 167_952);
    assert_eq!(size_of::<CallTables>(), 235_536);
}

/// The largest object table is accepted, and one slot more in each pool for
/// which the root has rows is refused.
#[test]
fn ex7_a_root_takes_as_many_slots_as_its_tables_have_rows() {
    assert_eq!(error(LARGEST, LARGEST, POOL), None);
    // A record has at least as many threads as processes, so 256 processes
    // are refused with 256 threads, the most that the root takes.
    for pool in 0..4 {
        let mut pools = LARGEST;
        pools[pool] += 1;
        let refused = error(pools, pools, POOL);
        assert_eq!(refused, Some(ObjectError::InvalidConfiguration), "{pool}");
    }
}

/// Capacities with another number of processes than the object table and
/// another number than that of its first pool are refused.
#[test]
fn a_root_refuses_capacities_and_a_pool_number_of_another_table() {
    let pools = [4, 6, 3, 2];
    assert_eq!(error(pools, pools, POOL), None);
    let refused = Some(ObjectError::InvalidConfiguration);
    assert_eq!(error(pools, [5, 6, 3, 2], POOL), refused);
    assert_eq!(error(pools, [3, 6, 3, 2], POOL), refused);
    assert_eq!(error(pools, pools, POOL + 1), refused);
    assert_eq!(error(pools, pools, POOL - 1), refused);
}

/// A page pool with a chain for one process slot more or less than the object
/// table has is refused.
#[test]
fn a_root_refuses_a_page_pool_of_another_number_of_process_slots() {
    let pools = [4, 6, 3, 2];
    for (chains, accepted) in [(3, false), (4, true), (5, false)] {
        let mut tables = Box::new(SlotTables::empty());
        let root = root(pools, pools, POOL, chains, &mut tables);
        let refused = (!accepted).then_some(ObjectError::InvalidConfiguration);
        assert_eq!(root.err(), refused, "{chains}");
    }
}

/// A root takes as many region rows as its processes times `vm_regions`, here 4
/// times 3, and refuses one more, one less and those of another `vm_regions`.
#[test]
fn a_root_refuses_another_number_of_region_rows() {
    let pools = [4, 6, 3, 2];
    let refused = Some(ObjectError::InvalidConfiguration);
    for (rows, error) in [
        ((12, 3), None),
        ((13, 3), refused),
        ((11, 3), refused),
        ((12, 4), refused),
        ((0, 3), refused),
    ] {
        let mut tables = Box::new(SlotTables::empty());
        let root = root_with(pools, pools, POOL, 4, rows, &mut tables);
        assert_eq!(root.err(), error, "{rows:?}");
    }
}

/// A root after the creation of process 3, with ASID 1 and thread 5, and the
/// references of both; process 2 is live too and has thread 4 alone.
fn created(tables: &mut SlotTables) -> (KernelRoot<'_>, [ObjectRef; 2]) {
    let pools = [4, 6, 3, 2];
    let mut root = root(pools, pools, POOL, 4, tables).expect("a root");
    let counts = AuditCounts {
        occupied: 0,
        released: 0,
    };
    let mut audit = Audit { pools: [counts; 6] };
    let mut buffer = WriteSet::empty();
    let (p, t) = ((Pool::Process, POOL), (Pool::Thread, POOL + 1));
    let [other, process, thread] = [(p, 2), (p, 3), (t, 5)].map(|((kind, pool), slot)| {
        for key in [WriteKey::Slot(kind, slot), WriteKey::Counts(kind)] {
            buffer.stage(&root.objects, key).expect("room");
        }
        let made = (root.objects).occupy(&mut buffer, pool, slot, ObjectOwner::Kernel);
        made.expect("a free slot")
    });
    let written = buffer.commit(&mut root.objects, &mut audit, FaultPoint::NONE);
    written.expect("the write-back");
    let asid = root.asids.choose().expect("a free ASID");
    root.slots.spaces[3] = Some(Space::new(root.asids.take(asid)));
    root.slots.processes[4] = Some(other);
    root.slots.processes[5] = Some(process);
    root.slots.contexts[5] = Context::new(0x40_0000_1000, 0x40_0020_0000);
    (root, [process, thread])
}

/// The first return gives the segment of slot 3 with ASID 1 above bit 47 and
/// the context of the process's thread, and the CPU joins the address space.
#[test]
fn the_first_return_gives_the_tables_and_the_context_and_joins_the_cpu() {
    let mut tables = Box::new(SlotTables::empty());
    let (mut root, [process, _]) = created(&mut tables);
    for (cpu, cpus) in [(0, "cpus: 1 "), (3, "cpus: 9 ")] {
        let first = first_return(&mut root.objects, root.tables, root.slots, process, cpu);
        let first = first.expect("a first return");
        assert_eq!(first.ttbr0, (1 << 48) + 0x8000_0000 + 3 * 0x2_1000);
        assert_eq!(first.context.elr, 0x40_0000_1000);
        let space = format!("{:?}", root.slots.spaces[3]);
        assert!(space.contains(cpus), "{space}");
    }
}

/// No first return, and no CPU in an address space, for a reference of another
/// generation, even one that a thread still names, or of another pool, and for
/// a live process without an address space, a thread or a segment.
#[test]
fn a_process_that_cannot_return_gives_none_and_changes_nothing() {
    let changes: [fn(&mut KernelRoot<'_>, &mut ObjectRef); 6] = [
        |root, process| {
            process.generation = 2;
            root.slots.processes[5] = Some(*process);
        },
        |_, process| process.pool = POOL + 1,
        |_, process| process.slot = 2,
        |root, _| root.slots.processes[5] = None,
        |root, _| root.slots.spaces[3] = None,
        |root, _| root.tables = TablePool::new(0x8000_0000, 3),
    ];
    for (index, change) in changes.into_iter().enumerate() {
        let mut tables = Box::new(SlotTables::empty());
        let (mut root, [mut process, _]) = created(&mut tables);
        change(&mut root, &mut process);
        let before = format!("{:?}", root.slots.spaces);
        let first = first_return(&mut root.objects, root.tables, root.slots, process, 0);
        assert!(first.is_none(), "{index}");
        assert_eq!(format!("{:?}", root.slots.spaces), before, "{index}");
    }
}
