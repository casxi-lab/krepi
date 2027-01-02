//! The tests of the boot of the root on QEMU virt: the pairing of the RW
//! segments with their private pages in the order of the directory, the
//! kinds of the mappings, the physical page of each page of a mapping, the
//! frames of the page pool and the stop of the boot; the round trip of the
//! boot of the root, its order and its first return, with the scheduler dispatch
//! that it starts and the stop when there is one already; the limits of the root;
//! the plans of the commits of two children and of a kill, as the board gets them; and the
//! lower tables that the plans of the module `creation` make of a zeroed segment of
//! the table pool, executed one after the other on memory of the host, against the
//! kind table of the page-tables contract and the mappings of the address-space
//! contract.
//!
//! Feature: krepi.kernel.user-execution
//! Feature: krepi.kernel.root

use super::*;
use crate::BUDGETS;
use crate::boot_memory::{self, TREE_BASE};
use crate::object_table::{DEFAULT_CAPACITIES, Record};
use crate::transition::{Given, Plan as Planned, local_asid};
use krepi_arch::mmu::{ImageSpans, Plan, WriteSteps};
use krepi_kernel::address_space::{
    Asids, EL0_START, ROOT_IMAGE_END, ROOT_IMAGE_START, ROOT_STACK_PAGES,
};
use krepi_kernel::context::Context;
use krepi_kernel::creation::{self, Images, Segment, Segments, acknowledge, boot_root};
use krepi_kernel::dispatch::{Event, Lent, TablePlan, Working};
use krepi_kernel::fdt::Span;
use krepi_kernel::ledger::Ledger;
use krepi_kernel::loader::{self, Error};
use krepi_kernel::objects::{ObjectTable, Storage, validate_capacities};
use krepi_kernel::page_tables::{ENTRIES, KERNEL_TABLES, Step, Tables, kernel_map};
use krepi_kernel::scheduler::RunQueues;
use krepi_kernel::vm::{FramePlan, Pool, check_config};
use krepi_kernel::{CallTables, SlotTables, capabilities};
use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// The start of the bundles of the tests, a page after the end of an image.
const START: u64 = 0x4029_0000;

/// A bundle of a root with an RX segment, an RW segment of two pages of
/// memory, an RO segment and an RW segment of one page, in this order, each
/// in its page of the bundle after the directory.
fn bundle() -> Vec<u8> {
    let segments: [(u32, u64, u64, u64); 4] = [
        (1, 0x100, 0x100, 0x40_0000_1000),
        (3, 0x10, 0x1800, 0x40_0000_2000),
        (2, 0x20, 0x20, 0x40_0000_4000),
        (3, 0x8, 0x8, 0x40_0000_5000),
    ];
    let length = 0x1000 * (segments.len() as u64 + 1);
    let mut bytes = vec![0; length as usize];
    let mut put = |at: usize, value: &[u8]| bytes[at..at + value.len()].copy_from_slice(value);
    put(0, b"KREPIBB1");
    put(8, &1u32.to_le_bytes());
    put(12, &(segments.len() as u32).to_le_bytes());
    put(16, &(64 + 48 * segments.len() as u64).to_le_bytes());
    put(24, &length.to_le_bytes());
    put(32, &0x40_0000_1000u64.to_le_bytes());
    for (index, (access, file, memory, address)) in segments.into_iter().enumerate() {
        let at = 64 + 48 * index;
        put(at, &1u32.to_le_bytes());
        put(at + 4, &access.to_le_bytes());
        put(at + 8, &(0x1000 * (index as u64 + 1)).to_le_bytes());
        put(at + 16, &file.to_le_bytes());
        put(at + 24, &memory.to_le_bytes());
        put(at + 32, &address.to_le_bytes());
    }
    bytes
}

/// The RW segments pair with the private pages of their mappings in the
/// order of the directory: the boot information takes private page 0, the
/// first RW segment pages 1 and 2, the second page 3; the RX and RO
/// segments copy nothing. Each page of a mapping is the page of its source
/// at the same offset, in the bundle or in the private allocation, and the
/// access gives the user kind of the page tables.
#[test]
fn the_rw_segments_pair_with_their_private_pages_and_each_page_with_its_source() {
    let bytes = bundle();
    let directory = Directory::parse(&bytes, START).unwrap();
    let plan = directory.root_plan(8).unwrap();
    let mut out = [SegmentCopy::default(); MAX_ROOT_SEGMENTS];
    assert_eq!(segment_copies(&directory, &plan, &mut out), Ok(2));
    assert_eq!(
        out[..2],
        [
            SegmentCopy {
                offset: 0x2000,
                file_bytes: 0x10,
                private_page: 1,
            },
            SegmentCopy {
                offset: 0x4000,
                file_bytes: 0x8,
                private_page: 3,
            },
        ]
    );
    assert_eq!(plan.private_pages(), 1 + 3 + 16);
    let mappings = plan.mappings();
    let private = 0x4100_0000;
    assert_eq!(physical_page(&mappings[0], 0, START, private), private);
    assert_eq!(
        physical_page(&mappings[1], 0, START, private),
        START + 0x1000
    );
    assert_eq!(
        physical_page(&mappings[2], 1, START, private),
        private + 2 * 0x1000
    );
    let window = mappings.last().unwrap();
    assert_eq!(physical_page(window, 4, START, private), START + 4 * 0x1000);
    assert_eq!(kind(Access::ReadExecute), Kind::UserReadExecute);
    assert_eq!(kind(Access::ReadOnly), Kind::UserReadOnly);
    assert_eq!(kind(Access::ReadWrite), Kind::UserReadWrite);
}

/// The boot counts the pages of both RW segments of the bundle, 2 and 1, with
/// the 16 of the stack, but not the page of the boot information; the pages of
/// the bundle; and every entry of its directory. An image after the four
/// segments adds a page and an entry to the bundle, and nothing to the root.
#[test]
fn the_facts_of_a_boot_with_a_bundle_are_counted_from_its_directory() {
    let facts = |bytes: &[u8]| {
        let directory = Directory::parse(bytes, START).unwrap();
        let length = bytes.len() as u64;
        object_table::boot_facts(&[0; 92], 7, length, Some(&directory))
    };
    let segments = loader::Boot {
        record_bytes: 92,
        tables: 25,
        root_private_pages: 3 + 16,
        bundle_pages: 5,
        bundle_entries: 4,
    };
    assert_eq!(facts(&bundle()), segments);
    let with_image = loader::Boot {
        bundle_pages: 6,
        bundle_entries: 5,
        ..segments
    };
    assert_eq!(facts(&bundle_with_image()), with_image);
}

/// The bundle of [`bundle`] with an image of 16 bytes after its segments, entry
/// 4 of its directory.
fn bundle_with_image() -> Vec<u8> {
    let mut bytes = bundle();
    let image = 64 + 48 * 4;
    bytes.resize(0x6000, 0);
    let mut put = |at: usize, value: u64| bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    put(8, 1 | 5 << 32);
    put(16, image as u64 + 48);
    put(24, 0x6000);
    put(image, 4);
    put(image + 8, 0x5000);
    put(image + 16, 0x10);
    put(image + 24, 0x10);
    bytes
}

/// The code of a mapping is published in parts of at most 64 KiB, 16 pages,
/// that follow one another up to its last page.
#[test]
fn the_code_is_published_in_parts_of_at_most_64_kib() {
    let parts = |pages| code_parts(START, pages).collect::<Vec<_>>();
    assert_eq!(parts(1), [(START, 0x1000)]);
    assert_eq!(parts(16), [(START, 0x1_0000)]);
    let next = START + 0x1_0000;
    assert_eq!(parts(17), [(START, 0x1_0000), (next, 0x1000)]);
    assert_eq!(parts(494).len(), 31);
    assert_eq!(parts(494).last(), Some(&(START + 0x1e_0000, 0xe000)));
}

/// The maintenance covers the whole boot bundle, here of 37 pages, the last in part,
/// from its first page to its last, each once: also the pages after the segments of the
/// root, which hold the images of its children. Only the pages of the RX segment of the
/// root are given for a record.
#[test]
fn the_code_of_the_whole_bundle_is_published() {
    let (mut kept, mut records) = (vec![0; 39], Vec::new());
    let bundle = Span {
        start: START,
        size: 37 * PAGE_SIZE - 8,
    };
    let invalidate = |start: u64, bytes| {
        for at in (start..start + bytes).step_by(PAGE_SIZE as usize) {
            kept[((at + PAGE_SIZE - START) / PAGE_SIZE) as usize] += 1;
        }
    };
    let published = |start, pages| records.push((start, pages));
    publish_with(&root_plan(), bundle, invalidate, published);
    let mut expected = [1; 39];
    (expected[0], expected[38]) = (0, 0);
    assert_eq!(kept, expected);
    assert_eq!(records, [(START + 0x1000, 1)]);
}

/// The frame of a plan is a whole page of the page pool.
#[test]
fn a_frame_of_a_plan_lies_whole_in_the_page_pool() {
    let pool = PhysRange::new(FRAMES, 3 * PAGE_SIZE).unwrap();
    for (page, inside) in [
        (FRAMES, true),
        (FRAMES + 2 * PAGE_SIZE, true),
        (FRAMES - PAGE_SIZE, false),
        (FRAMES + 2 * PAGE_SIZE + 8, false),
        (FRAMES + 3 * PAGE_SIZE, false),
        (0, false),
        (u64::MAX, false),
    ] {
        assert_eq!(holds(pool, page), inside, "{page:#x}");
    }
}

/// The frames of the page pool are the pages of the range that the boot carved: a
/// first frame one page below or above its start, and one frame less or more, stop the
/// boot.
#[test]
fn a_page_pool_off_its_range_stops_the_boot() {
    let range = PhysRange::new(FRAMES, 9 * PAGE_SIZE).unwrap();
    for (first, frames, same) in [
        (FRAMES, 9, true),
        (FRAMES - PAGE_SIZE, 9, false),
        (FRAMES + PAGE_SIZE, 9, false),
        (FRAMES, 8, false),
        (FRAMES, 10, false),
    ] {
        let mut metadata = [0; 4 * 10 + 2];
        let pool = Pool::new(first, frames, &mut metadata, 1);
        let checked = catch_unwind(AssertUnwindSafe(|| check_frames(&pool, range)));
        let stop = checked.err().and_then(|stop| stop.downcast::<&str>().ok());
        let expected = (!same).then_some("page pool off its range");
        assert_eq!(stop.as_deref().copied(), expected, "{first:#x} {frames}");
    }
}

/// A stop of the boot names the component and its error.
#[test]
#[should_panic(expected = "address-space: RootTables")]
fn a_stop_names_the_address_space_component_and_its_error() {
    stop(AddressSpaceError::RootTables)
}

/// A stop for the page ownership table names the page-tables component and
/// its error.
#[test]
#[should_panic(expected = "page-tables: OutOfMemory")]
fn a_stop_of_the_page_ownership_table_names_its_error() {
    stop_ownership(OwnershipError::OutOfMemory)
}

/// A stop for an error of the module `creation` names its component and its
/// error, and one of a component below it that component and its error.
#[test]
fn a_stop_of_the_creation_names_the_component_and_its_error() {
    let occupied = CreationError::Capability(CapabilityError::SlotOccupied);
    let full = CreationError::Table(TableError::OutOfTables);
    for (error, text) in [
        (CreationError::InvalidState, "creation: InvalidState"),
        // No boot gives one of these thirteen, nor `Ipc`, which no other crate can make.
        (CreationError::ReservedBits, "creation: ReservedBits"),
        (CreationError::SameSlot, "creation: SameSlot"),
        (CreationError::NoImage, "creation: NoImage"),
        (CreationError::NotOwnProcess, "creation: NotOwnProcess"),
        (CreationError::ProcessNotAlive, "creation: ProcessNotAlive"),
        (CreationError::Staged, "creation: Staged"),
        (CreationError::NotStaged, "creation: NotStaged"),
        (CreationError::SlotTaken, "creation: SlotTaken"),
        (CreationError::GrantsFull, "creation: GrantsFull"),
        (CreationError::InvalidClass, "creation: InvalidClass"),
        (CreationError::EntryAlignment, "creation: EntryAlignment"),
        (CreationError::EntrySegment, "creation: EntrySegment"),
        (CreationError::ImageShare, "creation: ImageShare"),
        (occupied, "capabilities: SlotOccupied"),
        (full, "page-tables: OutOfTables"),
        (CreationError::Vm(vm::Error::OutOfPages), "vm: OutOfPages"),
        (CreationError::Loader(Error::Overlap), "loader: Overlap"),
    ] {
        let stopped = catch_unwind(|| stop_creation(error)).unwrap_err();
        assert_eq!(stopped.downcast_ref(), Some(&text));
    }
}

/// An image of 576 KiB at 2 MiB above the start of RAM, before the bundle.
const IMAGE: ImageSpans = ImageSpans {
    text_start: 0x4020_0000,
    text_end: 0x4021_0000,
    rodata_start: 0x4021_0000,
    rodata_end: 0x4021_4000,
    stack_guard: 0x4027_f000,
    stack_bottom: 0x4028_0000,
    image_end: START,
};

/// The physical bases of the pool of the lower kernel set, a page of the data
/// of the image, of the root's private allocation, of the table pool and of the
/// page pool; and the physical address size of the Cortex-A76 of QEMU virt.
const KERNEL: u64 = 0x4021_4000;
const PRIVATE: u64 = 0x4100_0000;
const POOL: u64 = 0x4200_0000;
const FRAMES: u64 = 0x4300_0000;
const BITS: u8 = 40;

/// A set of lower tables.
type Lower = Tables<KERNEL_TABLES, false>;

/// The memory of a set: the entries of its tables, and then the number of the
/// tables in use.
type Words = [u64; KERNEL_TABLES * ENTRIES + 1];

/// The memory of a set.
fn words(set: &mut Lower) -> &mut Words {
    const { assert!(size_of::<Lower>() == size_of::<Words>()) };
    // SAFETY: `Tables` has the layout of C, its pool of entries first and then
    // a `usize`, which is a word on the host; the two types have one size and
    // one alignment, any words form a value of either, and the reference keeps
    // the borrow of the set.
    unsafe { &mut *(&raw mut *set).cast() }
}

/// The set of a segment.
fn set(segment: &mut Segment) -> &mut Lower {
    // SAFETY: `Segment` has the layout of C with the set as its only field, so
    // the set is at its address, and the reference keeps the borrow of the
    // segment.
    unsafe { &mut *(&raw mut *segment).cast() }
}

/// `count` values in zeroed memory, which stays allocated.
///
/// # Safety
///
/// Zeroed memory holds a value of the type.
unsafe fn zeroed<T>(count: usize) -> &'static mut [T] {
    // SAFETY: the caller vouches for zeroed memory.
    Box::leak(unsafe { Box::new_zeroed_slice(count).assume_init() })
}

/// The steps of a plan, in their order.
fn steps(mut plan: impl Plan<KERNEL_TABLES>) -> Vec<Step> {
    std::iter::from_fn(|| plan.next_step()).collect()
}

/// Executes the steps on the memory of a set; a barrier and an invalidation
/// write nothing.
fn execute(words: &mut Words, steps: &[Step]) {
    for step in steps {
        match *step {
            Step::Zero(table) => words[table * ENTRIES..][..ENTRIES].fill(0),
            Step::Store(table, entry, value) => words[table * ENTRIES + entry] = value,
            Step::Fence | Step::Sync | Step::Invalidate(_) => {}
        }
    }
}

/// The leaves of the set at the physical address `base`, each as its virtual
/// address and its descriptor, in the order of the addresses, from a walk of
/// the three levels of a region of 39 bits.
fn leaves(words: &Words, base: u64) -> Vec<(u64, u64)> {
    let mut found = vec![(0, 0)];
    for level in 1..=3 {
        let mut next = Vec::new();
        for (address, table) in found {
            for entry in 0..ENTRIES as u64 {
                let value = words[(table + entry) as usize];
                let address = address << 9 | entry;
                if value & 1 == 0 {
                    continue;
                }
                if level == 3 {
                    next.push((address << 12, value));
                    continue;
                }
                // A table descriptor holds the address of the table alone.
                assert_eq!(value & !0xffff_ffff_f000, 0b11);
                next.push((address, (value - 0b11 - base) / 8));
            }
        }
        found = next;
    }
    found
}

/// The lower kernel set of the image with the bundle, executed.
fn kernel() -> Box<Lower> {
    let mut kernel = Box::new(Tables::new([[0; ENTRIES]; KERNEL_TABLES]));
    let tree = Span {
        start: TREE_BASE,
        size: 0x10_0000,
    };
    let bundle = Span {
        start: START,
        size: bundle().len() as u64,
    };
    let guards = [IMAGE.stack_guard];
    let layout = boot_memory::layout(&IMAGE, tree, bundle, &guards).unwrap();
    let steps = steps(kernel_map(&mut *kernel, layout, KERNEL, BITS).unwrap());
    execute(words(&mut kernel), &steps);
    kernel
}

/// The root plan of the bundle, whose copy of the kernel tables takes 7.
fn root_plan() -> RootPlan {
    let bytes = bundle();
    let directory = Directory::parse(&bytes, START).unwrap();
    directory.root_plan(7).unwrap()
}

/// The lower tables of the root in its segment of the table pool, zeroed at
/// first, once each plan of its boot has been executed on them, their physical
/// address, and what the round trip did after the copy, in its order. The root
/// has no first return before the end, and there its context and tables, with
/// the deadline of the scheduler dispatch that it starts, a time slice later;
/// a second one stops the boot, as a dispatch runs already. Between the two it
/// derives with every right from each of its two first capabilities, and may
/// give a child `root_vm_pages` committed pages of the capacity record, but not
/// one more. It commits that child and a second one, and the board gets each plan as
/// the core gave it, those of the tables with the slot of the child.
fn root_tables(kernel: &Lower, root_vm_pages: u32) -> (&'static Words, u64, String) {
    // A `spawn_begin` with every right to the child and its thread, in slots 4
    // and 5, the image of the bundle and five loaded pages; status 9 is `OVERFLOW`. The
    // second child has no RW segment.
    let (packed, pages) = (4 | 5 << 16 | 31 << 32 | 15 << 37, u64::from(root_vm_pages));
    let (pages, text) = (5 << 32 | pages, 0x40_2000_0000);
    let calls = [
        (0x11, [0x1_0000, 31, 2, 0, 0], [0, 0x1_0002]),
        (0x11, [0x1_0001, 15, 3, 0, 0], [0, 0x1_0003]),
        (0x22, [0x1_0000, packed, pages + 1, 0, 4], [9, 0]),
        (0x22, [0x1_0000, packed, pages, 0, 4], [0, 0]),
        (0x23, [0, 0x1000, text, 0x1000, 5], [0, 0]),
        (0x23, [0, 0x10, text + 0x1000, 0x1000, 6], [0, 0]),
        (0x25, [0x1_0000, text, 0x101, 0, 1], [0, 0x1_0004]),
        (0x22, [0x1_0000, 6 | 7 << 16, 4 << 32, 0, 4], [0, 0]),
        (0x23, [0, 0x1000, text, 0x1000, 5], [0, 0]),
        (0x25, [0x1_0000, text, 0x101, 0, 1], [0, 0x1_0006]),
    ];
    let (tables, base, done, work) = booted(kernel, root_vm_pages, &calls);
    // The copy of the kernel tables, and the pages of the segments and of the stack; and
    // the bytes of the file of the one RW page, the first of five on the pool.
    let (fills, plans): (Vec<_>, Vec<_>) =
        (work.into_iter()).partition(|plan| plan.starts_with("Copy"));
    let child = |slot, pages| format!("clone {slot}") + &format!(", page {slot}").repeat(pages);
    assert_eq!(plans.join(", "), child(0, 6) + ", " + &child(1, 5));
    let copy = FramePlan::Copy {
        source: 0x5000,
        frame: FRAMES + 0x4000,
        bytes: 0x10,
    };
    assert_eq!(fills, [format!("{copy:?}")]);
    (tables, base, done)
}

/// A call of the thread that runs: the operation, `x0` to `x4`, and then `x0` and `x1` of
/// the thread that runs next.
type Called = (u64, [u64; 5], [u64; 2]);

/// What [`root_tables`] gives, with `script` in the place of those of its two children;
/// and the plans of the calls in their order, each once it has been executed: those of
/// tables with the process slot, that of an ASID with the set of its CPUs, and a frame
/// that is zeroed once no segment maps it.
fn booted(
    kernel: &Lower,
    root_vm_pages: u32,
    script: &[Called],
) -> (&'static Words, u64, String, Vec<String>) {
    let record = Record {
        processes: 4,
        threads: 8,
        root_vm_pages,
        pool_pages: 9,
        ..DEFAULT_CAPACITIES
    };
    let capacities = validate_capacities(&record.encode(), u64::MAX, 33, 1, 0).unwrap();
    let config = check_config(&record.encode(), 4).unwrap();
    // SAFETY: the core documents of the slots of the object table, of the
    // entries of the capability tables, of the buffers of a CPU and of a
    // segment that zeroed storage holds them.
    let (storage, entries, buffers, segments) = unsafe {
        let entries = zeroed(4 * record.capability_slots as usize);
        let storage = |capability_tables| Storage {
            processes: zeroed(4),
            threads: zeroed(8),
            endpoints: zeroed(record.endpoints as usize),
            notifications: zeroed(record.notifications as usize),
            device_grants: zeroed(record.device_grants as usize),
            capability_tables,
        };
        let buffers = &mut zeroed::<creation::Buffers>(1)[0];
        (storage, entries, buffers, zeroed::<Segment>(4))
    };
    let capabilities = capabilities::Tables::new(capacities, entries).unwrap();
    let mut slots = Box::new(SlotTables::empty());
    let mut calls = Box::new(CallTables::empty());
    let mut metadata = [0; 4 * 9 + 2 * 4];
    // SAFETY: the core documents of the rows of a region table that zeroed storage
    // holds them.
    let rows = unsafe { zeroed(4 * record.vm_regions as usize) };
    let mut root = KernelRoot::new(
        ObjectTable::new(capacities, 1, storage(entries)).unwrap(),
        capacities,
        1,
        capabilities,
        Asids::new(4, 255).unwrap(),
        table_pool(PhysRange::new(POOL, 4 * 0x2_1000).unwrap()),
        object_table::loading_limits(&record.encode()),
        Pool::new(FRAMES, 9, &mut metadata, 4),
        rows,
        record.vm_regions,
        config.vm_page_cap(),
        &mut slots,
        &mut calls,
    )
    .unwrap();
    let mut ledger = Ledger::new(BUDGETS, 1_000_000, 0).unwrap();
    let mut queues = RunQueues::new(10);
    let boot = root_boot(&root_plan(), &config, PRIVATE, START, 0);
    let lent = Segments::new(segments, kernel, KERNEL, BITS);
    let first = boot_root(&mut root, &mut ledger, &mut queues, buffers, lent, boot);
    let (process, step) = first.unwrap();
    let (_, slot, _) = process.parts();
    let run = |step: creation::Step<'_>| match step {
        creation::Step::CloneKernel(plan, _) => (Executed::Kernel, steps(plan)),
        creation::Step::MapPage(plan, _) => (Executed::Page, steps(WriteSteps::new(plan))),
        creation::Step::Complete => (Executed::End, Vec::new()),
        creation::Step::Failed(error) => stop_creation(error),
        _ => panic!("a step of the commit of a child"),
    };
    let (first, copy) = run(step);
    execute(words(set(&mut segments[slot as usize])), &copy);
    let done = RefCell::new(String::new());
    let mark = |what: &str| *done.borrow_mut() += what;
    let next = || {
        assert!(root.first_return(process, 0).is_none());
        let lent = Segments::new(segments, kernel, KERNEL, BITS);
        let (executed, steps) = run(acknowledge(&mut root, buffers, lent, process).unwrap());
        execute(words(set(&mut segments[slot as usize])), &steps);
        mark(&format!("{executed:?} "));
        executed
    };
    let (fill, publish) = (|| mark("fill "), || mark("publish "));
    round_trip(first, &root_plan(), next, fill, publish);
    let base = POOL + u64::from(slot) * 0x2_1000;
    let mut cpu = Cpu {
        number: 0,
        ledger: &mut ledger,
        queues: &mut queues,
        buffers,
        working: &mut Working::empty(),
    };
    let Transition::Return(first) = first_return(&mut root, &mut cpu, process, 5) else {
        panic!("a return")
    };
    let expected = (0x40_0000_1000, 0x40_0020_0000, 1 << 48 | base, 15);
    let (context, ttbr0) = (first.context, first.ttbr0);
    assert_eq!((context.elr, context.sp, ttbr0, first.deadline), expected);
    let bytes = bundle_with_image();
    let directory = Directory::parse(&bytes, START).unwrap();
    let mut work = Vec::new();
    for &(call, arguments, results) in script {
        let current = dispatch::running(&mut root, &cpu).expect("a thread");
        let next = current.context.elr;
        current.context.x[..5].copy_from_slice(&arguments);
        current.context.x[5..9].copy_from_slice(&[0, 0, 1, call]);
        // An `SVC #0` from EL0 at AArch64.
        let call = Event::Exception {
            vector: 8,
            esr: 0x5600_0000,
            far: 0,
            interrupt: None,
        };
        let mut pending = None;
        loop {
            let lent = Lent {
                segments: Segments::new(segments, kernel, KERNEL, BITS),
                images: Images::new(&directory, START),
            };
            let given = match pending.take() {
                None => dispatch::entry(&mut root, &mut cpu, lent, call, 5),
                Some(pending) => dispatch::resume(&mut root, &mut cpu, lent, pending),
            };
            let Given::Plan(plan) = given.into() else {
                // A step that stops moves the thread back to its `SVC`, which it repeats.
                let current = dispatch::running(&mut root, &cpu).expect("a thread");
                if current.context.elr + 4 == next {
                    current.context.elr = next;
                    continue;
                }
                break;
            };
            pending = Some(match plan {
                Planned::Table(plan, child, pending) => {
                    let (kind, steps) = match plan {
                        TablePlan::Clone(plan) => ("clone", steps(plan)),
                        TablePlan::Page(plan) => ("page", steps(WriteSteps::new(plan))),
                        TablePlan::Reset(plan) => ("reset", steps(WriteSteps::new(plan))),
                    };
                    execute(words(set(&mut segments[child as usize])), &steps);
                    work.push(format!("{kind} {child}"));
                    pending
                }
                Planned::Frame(FramePlan::Zero { frame }, pending) => {
                    for (slot, segment) in (0..).zip(&mut *segments) {
                        let mapped = leaves(words(set(segment)), POOL + slot * 0x2_1000);
                        let other = |&(_, leaf): &(u64, u64)| leaf & 0xffff_ffff_f000 != frame;
                        assert!(mapped.iter().all(other), "{frame:#x} is mapped");
                    }
                    work.push("zero".into());
                    pending
                }
                Planned::Frame(plan, pending) => {
                    work.push(format!("{plan:?}"));
                    pending
                }
                Planned::Release(plan, pending) => {
                    work.push(format!("asid {} of {:#b}", local_asid(plan), plan.cpus()));
                    pending
                }
            });
        }
        let current = dispatch::running(&mut root, &cpu).expect("a thread");
        assert_eq!(current.context.x[..2], results, "{arguments:?}");
    }
    let again = || {
        first_return(&mut root, &mut cpu, process, 6);
    };
    let stopped = catch_unwind(AssertUnwindSafe(again)).unwrap_err();
    assert_eq!(stopped.downcast_ref(), Some(&"scheduler: InvalidState"));
    let tables = words(set(&mut segments[slot as usize]));
    (tables, base, done.into_inner(), work)
}

/// The root kills a child that has run and that has a child of its own, which has not.
/// The board invalidates the ASID of the first, resets the tables in its segment and
/// zeroes its frames, and then does the same for the second, whose set of CPUs is empty.
/// After the reap a third child gets the slot and the ASID of the first and the nine
/// frames of both. The tables of the root, which makes the calls, stay as they are.
#[test]
fn a_kill_invalidates_resets_and_zeroes_before_a_child_gets_the_slot_again() {
    let (kernel, text, slots) = (kernel(), 0x40_2000_0000, 4 | 5 << 16 | 31 << 32);
    let code = (0x23, [0, 0x1000, text, 0x1000, 5], [0, 0]);
    let calls = [
        (0x22, [0x1_0000, slots, 9 << 32, 1, 4], [0, 0]),
        code,
        (0x23, [0, 0x10, text + 0x1000, 0x1000, 6], [0, 0]),
        (0x25, [0x1_0000, text, 0x202, 1_000, 1], [0, 0x1_0004]),
        // The root yields to the child, which commits its own and yields.
        (0x1, [0; 5], [0, 0]),
        (0x22, [0x1_0000, slots, 4 << 32, 0, 4], [0, 0]),
        code,
        (0x25, [0x1_0000, text, 0x101, 0, 1], [0, 0x1_0004]),
        (0x1, [0; 5], [0, 0]),
        // The kill, the reap and the third child, which the root kills too.
        (0x61, [0x1_0004, 0, 0, 0, 0], [0, 0]),
        (0x63, [0x1_0004, 0, 0, 0, 0], [0, 0]),
        (0x22, [0x1_0000, 6 | 7 << 16, 9 << 32, 0, 4], [0, 0]),
        code,
        (0x23, [0, 0x10, text + 0x1000, 0x5000, 6], [0, 0]),
        (0x25, [0x1_0000, text, 0x101, 0, 1], [0, 0x1_0006]),
        (0x61, [0x1_0006, 0, 0, 0, 0], [0, 0]),
    ];
    let (tables, base, _, mut work) = booted(&kernel, 256, &calls);
    work.retain(|plan| !plan.starts_with("page") && !plan.starts_with("Copy"));
    let ended = |asid, cpus, slot, frames| {
        format!("asid {asid} of {cpus:#b}, reset {slot}") + &", zero".repeat(frames)
    };
    let [first, second] = [ended(2, 1, 0, 5), ended(3, 0, 1, 4)];
    let expected = format!("clone 0, clone 1, {first}, {second}, clone 0, ");
    assert_eq!(work.join(", "), expected + &ended(2, 0, 0, 9));
    let (before, same, _) = root_tables(&kernel, 256);
    assert_eq!(leaves(tables, base), leaves(before, same));
}

/// The private pages are written after the copy and before its acknowledgement;
/// the code is published after the last of the 27 pages of the mappings and
/// before its acknowledgement, which gives the end.
#[test]
fn the_round_trip_fills_after_the_copy_and_publishes_after_the_last_page() {
    let expected = format!("fill {}publish End ", "Page ".repeat(27));
    assert_eq!(root_tables(&kernel(), 256).2, expected);
}

/// A saved context that `validate` refuses, here with an entry below the EL0
/// window, gives the halt in place of the first return.
#[test]
fn a_refused_context_is_no_first_return() {
    for (entry, returns) in [(EL0_START, true), (EL0_START - 4, false)] {
        let mut context = Context::new(entry, EL0_END);
        let first = FirstReturn {
            ttbr0: 0,
            context: &mut context,
        };
        let given = checked(first, 1);
        assert_eq!(matches!(given, Transition::Return(_)), returns);
        assert_eq!(matches!(given, Transition::Halt), !returns);
    }
}

/// Another first step than the copy, a page too few and one too many stop the
/// round trip, and only the last after the publication.
#[test]
fn a_round_trip_out_of_order_stops() {
    let (kernel, page) = (Executed::Kernel, Executed::Page);
    for (first, pages, publications) in [(page, 27, 0), (kernel, 26, 0), (kernel, 28, 1)] {
        let (mut steps, mut published) = (0, 0);
        let next = || {
            steps += 1;
            if steps > pages { Executed::End } else { page }
        };
        let publish = || published += 1;
        let trip = || round_trip(first, &root_plan(), next, || (), publish);
        assert!(catch_unwind(AssertUnwindSafe(trip)).is_err(), "{pages}");
        assert_eq!(published, publications, "{pages}");
    }
}

/// The CPU writes a segment of 33 pages at its physical base in the direct map;
/// there is none beyond the pool or outside the direct map.
#[test]
fn a_segment_is_written_in_the_direct_map_at_its_physical_base() {
    let pool = |start| PhysRange::new(start, 64 * 0x2_1000).unwrap();
    let written = 0xffff_ff80_0000_0000 | (POOL + 63 * 0x2_1000);
    assert_eq!(segment_address(pool(POOL), 63), Some(written));
    assert_eq!(segment_address(pool(POOL), 64), None);
    assert_eq!(segment_address(pool(1 << 39), 0), None);
}

/// The boot gives the root the limit of committed VM pages of the capacity
/// record, here two values that differ from that of the default record, as
/// [`root_tables`] checks.
#[test]
fn the_limit_of_committed_pages_is_that_of_the_record() {
    for root_vm_pages in [1, 300] {
        root_tables(&kernel(), root_vm_pages);
    }
}

/// The limits of the root in the default record: that of committed VM pages is
/// the least that a default record gives, and that of private pages of loaded
/// images the most that a root plan charges.
#[test]
fn the_limits_of_the_root_are_those_of_the_contracts() {
    assert_eq!(DEFAULT_CAPACITIES.root_vm_pages, 256);
    let segments = (ROOT_IMAGE_END - ROOT_IMAGE_START) / PAGE_SIZE;
    let most = u64::from(DEFAULT_CAPACITIES.root_private_pages);
    assert_eq!((most, segments + ROOT_STACK_PAGES), (510, 510));
}

/// The bits that keep EL1 and EL0 from executing a page, and AP[2], which
/// makes it read-only.
const PXN: u64 = 1 << 53;
const UXN: u64 = 1 << 54;
const READ_ONLY: u64 = 1 << 7;

/// A page that EL0 reads: PXN; nG, bit 11; AF, bit 10; SH, bits 8 and 9;
/// AP[1], bit 6; the normal memory of AttrIndx 1, bit 2; and bits 0 and 1 of a
/// page.
const USER: u64 = PXN | 1 << 11 | 1 << 10 | 0b11 << 8 | 1 << 6 | 1 << 2 | 0b11;
const RX: u64 = USER | READ_ONLY;
const RO: u64 = USER | READ_ONLY | UXN;
const RW: u64 = USER | UXN;

/// The executed plans map the lower kernel set as it is and then each page of
/// the root at its physical page with its kind, and nothing else: not the
/// guard below the stack nor a page beyond the bundle.
#[test]
fn the_executed_plans_map_the_kernel_and_the_root_and_nothing_else() {
    let mut kernel = kernel();
    let (tables, base, _) = root_tables(&kernel, 256);
    let mut expected = leaves(words(&mut kernel), KERNEL);
    assert!(expected.iter().all(|(address, _)| *address < EL0_START));
    for (address, physical, pages, bits) in [
        (0x40_0000_0000, PRIVATE, 1, RO),
        (0x40_0000_1000, START + 0x1000, 1, RX),
        (0x40_0000_2000, PRIVATE + 0x1000, 2, RW),
        (0x40_0000_4000, START + 0x3000, 1, RO),
        (0x40_0000_5000, PRIVATE + 0x3000, 1, RW),
        (0x40_001f_0000, PRIVATE + 0x4000, 16, RW),
        (0x40_0020_0000, START, 5, RO),
    ] {
        let page = |n: u64| (address + 0x1000 * n, (physical + 0x1000 * n) | bits);
        expected.extend((0..pages).map(page));
    }
    assert_eq!(leaves(tables, base), expected);
}

/// No page of the tables of the root is writable and executable at EL1 or EL0.
#[test]
fn no_page_of_the_root_is_writable_and_executable() {
    let (tables, base, _) = root_tables(&kernel(), 256);
    for (address, leaf) in leaves(tables, base) {
        let executable = leaf & PXN == 0 || leaf & UXN == 0;
        assert!(leaf & READ_ONLY != 0 || !executable, "{address:#x}");
    }
}

/// The root uses the tables of the copy, 7 for an image in one block of 2 MiB,
/// a level 2 table, and a level 3 table each for the root block and for the
/// one block of the bundle.
#[test]
fn the_root_uses_the_tables_that_the_contract_counts() {
    let mut kernel = kernel();
    let used = |words: &Words| words[KERNEL_TABLES * ENTRIES];
    assert_eq!(used(words(&mut kernel)), 7);
    assert_eq!(used(root_tables(&kernel, 256).0), 7 + 2 + 1);
}

/// A segment as the carving leaves it, zeroed, is a target of the copy: it has
/// no table in use, so its plan zeroes none, and the other steps are those for
/// a new set, whose root table is in use.
#[test]
fn a_zeroed_segment_takes_the_copy_without_a_zeroing() {
    let kernel = kernel();
    // SAFETY: the core documents of a segment that zeroed storage holds it.
    let segment = &mut unsafe { zeroed::<Segment>(1) }[0];
    let mut new = Box::new(Tables::new([[0; ENTRIES]; KERNEL_TABLES]));
    let copy = |target: &mut Lower| {
        let plan = target.clone_kernel_from(&kernel, KERNEL, POOL, BITS);
        steps(plan.unwrap())
    };
    let copied = copy(set(segment));
    assert!(!copied.iter().any(|step| matches!(step, Step::Zero(_))));
    let of_new = copy(&mut new);
    assert_eq!(of_new.split_first(), Some((&Step::Zero(0), &copied[..])));
}

/// The arguments of the boot refuse a base off a page boundary, and one with
/// which the address of a page of the 20 private pages or of the 5 of the
/// bundle does not fit 64 bits.
#[test]
fn the_arguments_of_the_boot_keep_every_page_in_64_bits() {
    let accepted = |private, bundle| {
        let boot = RootBoot::new(root_plan(), private, bundle, 256, 0);
        boot.is_some()
    };
    let last = |pages: u64| 0u64.wrapping_sub(pages * PAGE_SIZE);
    assert!(accepted(last(20), last(5)));
    assert!(!accepted(last(19), START));
    assert!(!accepted(PRIVATE, last(4)));
    for offset in [1, 0x800] {
        assert!(!accepted(PRIVATE + offset, START), "{offset}");
        assert!(!accepted(PRIVATE, START + offset), "{offset}");
    }
}
