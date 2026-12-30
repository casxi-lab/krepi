//! The tests of the boot wiring of the object table on the Raspberry Pi 5:
//! the default record, its encoding and the CPU profile, and the exclusions,
//! free pages and carving of the eight allocations on the boot memory map
//! of the 8 GB model, with that of the page pool after them, written from the
//! contracts of the objects and VM components; an
//! ignored test reads the CPU nodes of the device trees of the firmware, and
//! the module `board_run` holds a run of the test build against the
//! contract.
//!
//! Feature: krepi.kernel.object-table

extern crate std;

use super::*;
use crate::resources::Resources;
use crate::resources::tests::IMAGE;
use crate::resources::tests::kernel::kernel_tree;
use krepi_kernel::address_space::{OWNER_ROOT_PAGES, OWNER_TABLE_POOL, TablePool};
use krepi_kernel::fdt::{Fdt, ReservedRegion, Span};
use krepi_kernel::loader::{self, Accepted, Step, validate};
use krepi_kernel::objects::validate_capacities;
use krepi_kernel::vm::check_config;
use std::{env, fs, path::PathBuf, vec::Vec};

mod board_run;

/// The address of the tree, `device_tree_address` of `config.txt`.
const DTB: u64 = 0x1000_0000;

/// The pages of the eight allocations of the default record for the four
/// CPUs of the board, in their order: items times the bytes of an item of
/// the core, rounded up to whole pages.
const DEFAULT_PAGES: [u64; 8] = [4, 4, 4, 4, 1, 2944, 64, 48];

/// The CPU profile `Pi5` of the vectors of the fdt contract, `PI5_CPUS` of
/// `kernel/src/fdt/tests/profiles.rs`: its five values, copied.
const CONTRACT_CPUS: CpuProfile = CpuProfile {
    conduit: PsciConduit::Smc,
    affinity_level: AffinityLevel::Aff1,
    cpu_counts: 0x10,
    cpu0_enable_method: true,
    timer_interrupts: None,
};

/// The source of the host tests of the module `objects` of the core, whose
/// constant `QEMU_VIRT_DEFAULTS` holds the default record of QEMU virt, the
/// values of the default record of this board.
const OBJECT_TESTS: &str = include_str!("../../../../src/objects/tests.rs");

/// The boot memory map of the 8 GB model, with the image of the tests and
/// the tree of the kernel resources at [`DTB`]: three RAM banks, the
/// firmware reservation of the first 512 KiB, the image and the tree.
fn map() -> MemoryPlan {
    let bytes = kernel_tree("");
    let tree = Fdt::parse(&bytes).unwrap();
    Resources::discover(tree, DTB, IMAGE).unwrap().memory
}

/// The allocations of the default record for the four CPUs of the board.
fn allocations() -> [Allocation; 8] {
    let bytes = DEFAULT_CAPACITIES.encode();
    let capacities = validate_capacities(&bytes, u64::MAX, TABLE_POOL, 4, OTHER_PAGES);
    capacities.unwrap().allocations()
}

/// The record encodes its 23 fields little-endian in their order: those of
/// the object part, of the VM part from byte 48 and of the loading part from
/// byte 64.
#[test]
fn the_record_encodes_its_fields_in_order() {
    let record = Record {
        processes: 0x0403_0201,
        threads: 2,
        endpoints: 3,
        notifications: 4,
        device_grants: 5,
        capability_slots: 6,
        vm_regions: 7,
        reserved_processes: 8,
        reserved_threads: 9,
        reserved_endpoints: 10,
        reserved_notifications: 11,
        reserved_device_grants: 0xffff_fffe,
        root_vm_pages: 13,
        vm_page_cap: 14,
        pool_pages: 15,
        vm_reserved: 16,
        image_window_pages: 17,
        image_segments: 18,
        image_private_pages: 19,
        image_stack_pages: 20,
        root_private_pages: 21,
        bundle_pages: 22,
        bundle_entries: 0x1716_1514,
    };
    let bytes = record.encode();
    assert_eq!(bytes[..8], [1, 2, 3, 4, 2, 0, 0, 0]);
    for field in (1..11).chain(12..22) {
        assert_eq!(bytes[4 * field..4 * field + 4], [field as u8 + 1, 0, 0, 0]);
    }
    assert_eq!(bytes[44..48], [0xfe, 0xff, 0xff, 0xff]);
    assert_eq!(bytes[88..], [0x14, 0x15, 0x16, 0x17]);
}

/// The default record takes the values of QEMU virt, which the host tests
/// of the core use, so that the two do not drift apart.
#[test]
fn the_default_record_is_that_of_the_object_tests() {
    let prefix = "const QEMU_VIRT_DEFAULTS: [u32; 12] = [";
    let line = OBJECT_TESTS
        .lines()
        .find_map(|line| line.strip_prefix(prefix))
        .expect("the constant of the default record");
    let fields: Vec<u32> = line
        .trim_end_matches("];")
        .split(", ")
        .map(|field| field.parse().unwrap())
        .collect();
    assert_eq!(fields, DEFAULT_CAPACITIES.fields());
}

/// The VM part of the default record holds the values of QEMU virt, the least
/// limits that the contract of the VM component allows in a default record and a
/// pool of 4,096 frames, and passes `check_config`.
#[test]
fn the_vm_part_of_the_default_record_passes_its_check() {
    let bytes = DEFAULT_CAPACITIES.encode();
    let fields = [256, 256, 4_096, 0].map(u32::to_le_bytes);
    assert_eq!(bytes[48..64], *fields.as_flattened());
    let config = check_config(&bytes, 64).expect("a configuration");
    assert_eq!((config.root_vm_pages(), config.vm_page_cap()), (256, 256));
}

/// The page pool of the default record and its metadata, carved from the page
/// ownership table of the 8 GB model after the storage of the object table, the
/// table pool and the most private pages that a root takes, the 510 of the
/// record and that of the boot information. The twelve allocations lie one
/// after the other above the image, so each adds one extent to the four that
/// are free at boot: of the 160 extents of the table 144 are left, each of which
/// a further allocation of one page takes.
#[test]
fn the_page_pool_and_its_metadata_add_an_extent_each_on_the_8_gb_model() {
    let config = check_config(&DEFAULT_CAPACITIES.encode(), 64).unwrap();
    let pool = config.allocations();
    assert_eq!(pool.map(|allocation| allocation.pages), [4_096, 17]);
    let holder = |pages, owner| Allocation { pages, owner };
    let root = [
        holder(TablePool::pages(64), OWNER_TABLE_POOL),
        holder(511, OWNER_ROOT_PAGES),
    ];
    let mut table = ownership(&map()).unwrap();
    let mut carve = |allocation: Allocation| {
        let choice = table.choose(allocation.owner, allocation.pages, 1, LOW)?;
        table.assign(choice, true).map(|held| held.range)
    };
    let mut start = IMAGE.start + IMAGE.size;
    for allocation in allocations().into_iter().chain(root).chain(pool) {
        let range = carve(allocation).unwrap();
        assert_eq!(range.start(), start);
        start += range.size();
    }
    for _ in 0..EXTENTS - 4 - 12 {
        carve(holder(1, 7)).unwrap();
    }
    assert_eq!(carve(holder(1, 7)), Err(OwnershipError::MetadataExhausted));
}

/// The loading part of the default record holds the provisional values, those
/// of QEMU virt, and passes the step `Limits` with the 21 tables that the image
/// of the board leaves to EL0, and with the 14 that the largest image leaves.
/// The board has no boot bundle yet, so the other facts are 0.
#[test]
fn the_loading_part_of_the_default_record_passes_the_step_of_the_limits() {
    let bytes = DEFAULT_CAPACITIES.encode();
    let words: Vec<u32> = (bytes[64..].as_chunks().0.iter())
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    assert_eq!(words, [512, 8, 64, 4, 510, 256, 64]);
    let [window, segments, private, stack, root, pages, entries] = words[..] else {
        panic!("a loading part of seven fields")
    };
    let limits = loader::Limits {
        image_window_pages: window,
        image_segments: segments,
        image_private_pages: private,
        image_stack_pages: stack,
        root_private_pages: root,
        bundle_pages: pages,
        bundle_entries: entries,
    };
    for tables in [21, 14] {
        let boot = loader::Boot {
            record_bytes: bytes.len() as u64,
            tables,
            root_private_pages: 0,
            bundle_pages: 0,
            bundle_entries: 0,
        };
        let accepted = validate(None, Step::Limits(boot), limits);
        assert_eq!(accepted, Ok(Accepted::Limits(limits)), "{tables}");
    }
}

/// The CPU profile of the board is the profile `Pi5` that the vectors of
/// the fdt contract freeze.
#[test]
fn the_cpu_profile_is_that_of_the_frozen_vectors() {
    assert_eq!(CPU_PROFILE, CONTRACT_CPUS);
}

/// The default record passes checks 2 to 5 on the 8 GB model with four
/// CPUs, provides at least 64 processes and 256 threads, and gives the
/// pages of the contract's computation for its allocations; check 5 counts
/// a segment of the table pool, 33 pages, for each process.
#[test]
fn the_default_record_passes_its_checks_on_the_8_gb_model() {
    let record = DEFAULT_CAPACITIES;
    assert!(record.processes >= 64 && record.threads >= 256);
    let free = free_pages(&map());
    let bytes = record.encode();
    let capacities = validate_capacities(&bytes, free, TABLE_POOL, 4, OTHER_PAGES).unwrap();
    assert_eq!(capacities.allocations(), allocations());
    assert_eq!(
        allocations().map(|allocation| allocation.pages),
        DEFAULT_PAGES
    );
    let needed = DEFAULT_PAGES.iter().sum::<u64>() + 33 * 64;
    assert_eq!(
        validate_capacities(&bytes, needed, TABLE_POOL, 4, OTHER_PAGES),
        Ok(capacities)
    );
    assert_eq!(
        validate_capacities(&bytes, needed - 1, TABLE_POOL, 4, OTHER_PAGES),
        Err(ObjectError::InsufficientMemory)
    );
}

/// The free pages are those of the four usable ranges of the 8 GB model:
/// the rest of the window of the image above it, the first bank above the
/// tree, and the second and third banks whole.
#[test]
fn the_free_pages_are_the_pages_of_the_usable_ranges() {
    let page = |start: u64, end: u64| (end - start) / PAGE_SIZE;
    let usable = page(0xa_0000, DTB)
        + page(DTB + PAGE_SIZE, 0x3fc0_0000)
        + page(0x4000_0000, 0x1_0000_0000)
        + page(0x1_0000_0000, 0x2_0000_0000);
    assert_eq!(free_pages(&map()), usable);
}

/// The exclusions of the 8 GB model are, in this order, the image as the
/// image, the tree as boot storage and the first 512 KiB as firmware; a map
/// with more usable ranges than the table has extents is `MetadataExhausted`.
#[test]
fn the_exclusions_name_the_image_the_tree_and_the_firmware() {
    let page = |start, size| PhysRange::new(start, size).unwrap();
    let (range, owner) = (page(0, PAGE_SIZE), Excluder::Firmware);
    let mut out = [Exclusion { range, owner }; EXCLUSION_RECORDS];
    assert_eq!(exclusions(&map(), &mut out), Ok(3));
    let got: Vec<_> = out[..3].iter().map(|x| (x.range, x.owner)).collect();
    let expected = [
        (page(IMAGE.start, IMAGE.size), Excluder::Image),
        (page(DTB, PAGE_SIZE), Excluder::BootStorage),
        (page(0, 0x8_0000), Excluder::Firmware),
    ];
    assert_eq!(got, expected);
    let span = |start, size| Span::new(start, size).unwrap();
    let ram: Vec<Span> = (0..32).map(|n| span(n << 24, 0x80_0000)).collect();
    let firmware: Vec<ReservedRegion> = (0..128)
        .map(|n: u64| ReservedRegion {
            span: span(0x100_0000 * (n / 4) + 0x10_0000 * (n % 4 + 1), PAGE_SIZE),
            no_map: true,
            reusable: false,
        })
        .collect();
    let image = span(0x60_0000, PAGE_SIZE);
    let crowded = MemoryPlan::all_ram(&ram, &[image], &firmware).unwrap();
    let error = ownership(&crowded).err();
    assert_eq!(error, Some(OwnershipError::MetadataExhausted));
}

/// The allocations are carved in their order at the lowest free pages,
/// right after the image, each range zeroed before it is taken; an
/// allocation that the rest of the window of the image does not hold goes
/// above the tree, and one that no free extent holds is
/// `InsufficientMemory`.
#[test]
fn the_allocations_are_carved_low_in_their_order() {
    let map = map();
    let mut table = ownership(&map).unwrap();
    let mut zeroed = Vec::new();
    let mut list = allocations();
    let ranges = carve_with(&mut table, &list, |range| zeroed.push(range)).unwrap();
    let mut start = IMAGE.start + IMAGE.size;
    for (range, pages) in ranges.iter().zip(DEFAULT_PAGES) {
        assert_eq!((range.start(), range.size()), (start, pages * PAGE_SIZE));
        start += pages * PAGE_SIZE;
    }
    assert_eq!(zeroed, ranges);
    let rest = (DTB - start) / PAGE_SIZE + 48;
    for (pages, at) in [(rest, start - 48 * PAGE_SIZE), (rest + 1, DTB + PAGE_SIZE)] {
        list[7].pages = pages;
        let mut table = ownership(&map).unwrap();
        let ranges = carve_with(&mut table, &list, |_| {}).unwrap();
        assert_eq!(ranges[7].start(), at);
    }
    list[7].pages = 0x1_0000_0000 / PAGE_SIZE + 1;
    let mut table = ownership(&map).unwrap();
    assert_eq!(
        carve_with(&mut table, &list, |_| {}),
        Err(ObjectError::InsufficientMemory)
    );
}

/// A failed check stops the boot with the component and the name of its
/// error.
#[test]
#[should_panic(expected = "objects: InsufficientMemory")]
fn a_stop_names_the_component_and_its_error() {
    stop(ObjectError::InsufficientMemory)
}

/// The check of the budget ledger refuses a record of 257 threads, one more
/// than the 256 records of a ledger, and passes 256, also when the record
/// passes `validate_capacities` on the 8 GB model; `carve` makes it after
/// `validate_capacities`, so a record that fails both stops the boot with
/// the error of the objects component.
#[test]
fn a_thread_capacity_above_the_records_of_a_ledger_is_refused() {
    let threads = |threads| Record {
        threads,
        ..DEFAULT_CAPACITIES
    };
    let free = free_pages(&map());
    let checked = |record: Record| {
        let capacities = validate_capacities(&record.encode(), free, TABLE_POOL, 4, OTHER_PAGES);
        capacities.map(|_| check_threads(&record))
    };
    assert_eq!(checked(threads(256)), Ok(Ok(())));
    assert_eq!(checked(threads(257)), Ok(Err(RecordCapacity)));
    let both = Record {
        processes: 257,
        capability_slots: 65_536,
        ..threads(257)
    };
    assert_eq!(checked(both), Err(ObjectError::InsufficientMemory));
    assert_eq!(check_threads(&both), Err(RecordCapacity));
}

/// The trees that the firmware ships, and those merged with the overlays of
/// a boot configuration, give four CPUs with the profile of the board.
#[test]
#[ignore = "reads device-tree files from KREPI_PI5_SOURCE_DTB_DIR and KREPI_PI5_VALIDATED_DTB_DIR"]
fn the_cpus_of_the_firmware_trees_are_four() {
    for (variable, names) in [
        (
            "KREPI_PI5_SOURCE_DTB_DIR",
            &["bcm2712-rpi-5-b.dtb", "bcm2712d0-rpi-5-b.dtb"][..],
        ),
        (
            "KREPI_PI5_VALIDATED_DTB_DIR",
            &["c1.dtb", "d0.dtb", "d0-auto.dtb"],
        ),
    ] {
        let directory = env::var_os(variable).unwrap_or_else(|| panic!("{variable} must be set"));
        for name in names {
            let path = PathBuf::from(&directory).join(name);
            let bytes = fs::read(&path).unwrap_or_else(|error| panic!("{name}: {error}"));
            let tree = Fdt::parse(&bytes).unwrap_or_else(|error| panic!("{name}: {error:?}"));
            let cpus = tree.discover_cpus(CPU_PROFILE).map(|cpus| cpus.count());
            assert_eq!(cpus, Ok(4), "{name}");
        }
    }
}
