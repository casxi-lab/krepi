//! The tests of the boot wiring of the object table on QEMU virt: the
//! default record and its encoding, the free pages of the page ownership
//! table, and the carving of the eight allocations, written from the
//! contract of the objects component for maps of the shape of QEMU virt.
//!
//! Feature: krepi.kernel.object-table

use super::*;
use crate::boot_memory::{memory_plan, ownership};
use krepi_kernel::fdt::{ReservedRegion, Span};
use krepi_kernel::objects::validate_capacities;

/// The RAM of the runner, 128 MiB at the start of RAM.
const RAM: Span = Span {
    start: 0x4000_0000,
    size: 0x800_0000,
};

/// A tree of 1 MiB at the start of RAM, as QEMU 11.1.2 builds it.
const TREE: Span = Span {
    start: 0x4000_0000,
    size: 0x10_0000,
};

/// An image of 576 KiB at 2 MiB above the start of RAM.
const IMAGE: Span = Span {
    start: 0x4020_0000,
    size: 0x9_0000,
};

/// The pages of the eight allocations of the default record for one CPU,
/// in their order: items times the bytes of an item of the core, rounded up
/// to whole pages.
const DEFAULT_PAGES: [u64; 8] = [4, 4, 4, 4, 1, 2944, 64, 12];

/// The source of the host tests of the module `objects` of the core, whose
/// constant `QEMU_VIRT_DEFAULTS` holds the default record of this board.
const OBJECT_TESTS: &str = include_str!("../../../../src/objects/tests.rs");

/// The boot memory map of the runner's RAM with the image and the tree, and
/// with `firmware`.
fn map(firmware: &[ReservedRegion]) -> MemoryPlan {
    memory_plan(&[RAM], firmware, IMAGE, TREE, Span { size: 0, ..IMAGE }).unwrap()
}

/// The allocations of `pages` pages, with the owner identities of the
/// objects component in the order of their table.
fn allocations(pages: [u64; 8]) -> [Allocation; 8] {
    let owners = [
        krepi_kernel::objects::OWNER_PROCESSES,
        krepi_kernel::objects::OWNER_THREADS,
        krepi_kernel::objects::OWNER_ENDPOINTS,
        krepi_kernel::objects::OWNER_NOTIFICATIONS,
        krepi_kernel::objects::OWNER_DEVICE_GRANTS,
        krepi_kernel::objects::OWNER_CAPABILITY_TABLES,
        krepi_kernel::objects::OWNER_REGION_TABLES,
        krepi_kernel::objects::OWNER_WRITE_SETS,
    ];
    let mut out = [Allocation { pages: 0, owner: 0 }; 8];
    for ((allocation, pages), owner) in out.iter_mut().zip(pages).zip(owners) {
        *allocation = Allocation { pages, owner };
    }
    out
}

/// The record encodes its twelve fields little-endian in their order.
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
    };
    let bytes = record.encode();
    assert_eq!(bytes[..8], [1, 2, 3, 4, 2, 0, 0, 0]);
    for field in 1..11 {
        assert_eq!(bytes[4 * field..4 * field + 4], [field as u8 + 1, 0, 0, 0]);
    }
    assert_eq!(bytes[44..], [0xfe, 0xff, 0xff, 0xff]);
}

/// The default record is the one that the host tests of the core use, so
/// that the two do not drift apart: the board takes it from the decision of
/// its values, and the core's tests hold its checks, allocations and rounds.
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

/// The default record passes checks 2 to 5 on the runner's RAM with one CPU,
/// provides at least 64 processes and 256 threads, and gives the pages of
/// the contract's computation for its allocations; check 5 counts a segment
/// of the table pool, 33 pages, `SEGMENT_PAGES` of the address-space
/// contract, for each process.
#[test]
fn the_default_record_passes_its_checks_on_the_runners_ram() {
    let record = DEFAULT_CAPACITIES;
    assert!(record.processes >= 64 && record.threads >= 256);
    assert_eq!(TABLE_POOL, 33);
    let free = free_pages(&map(&[]));
    let bytes = record.encode();
    let capacities = validate_capacities(&bytes, free, TABLE_POOL, 1, OTHER_PAGES).unwrap();
    assert_eq!(capacities.allocations(), allocations(DEFAULT_PAGES));
    let needed = DEFAULT_PAGES.iter().sum::<u64>() + 33 * 64;
    assert_eq!(
        validate_capacities(&bytes, needed, TABLE_POOL, 1, OTHER_PAGES),
        Ok(capacities)
    );
    assert_eq!(
        validate_capacities(&bytes, needed - 1, TABLE_POOL, 1, OTHER_PAGES),
        Err(ObjectError::InsufficientMemory)
    );
}

/// The free pages are those of the usable ranges: below the image from the
/// end of the tree, and above it to the end of RAM, less the pages of a
/// firmware reservation, rounded outward.
#[test]
fn the_free_pages_are_the_pages_of_the_usable_ranges() {
    let page = |start: u64, end: u64| (end - start) / PAGE_SIZE;
    let below = page(0x4010_0000, 0x4020_0000);
    let above = page(0x4029_0000, 0x4800_0000);
    assert_eq!(free_pages(&map(&[])), below + above);
    let firmware = ReservedRegion {
        span: Span {
            start: 0x4400_0800,
            size: 0x1000,
        },
        no_map: true,
        reusable: false,
    };
    assert_eq!(free_pages(&map(&[firmware])), below + above - 2);
}

/// The allocations are carved in their order at the lowest free pages, each
/// range zeroed before it is taken, and the free pages fall by their pages;
/// an allocation that no free extent holds is `InsufficientMemory`.
#[test]
fn the_allocations_are_carved_low_in_their_order() {
    let map = map(&[]);
    let mut table = ownership(&map).unwrap();
    let mut zeroed = Vec::new();
    let ranges = carve_with(&mut table, &allocations(DEFAULT_PAGES), |range| {
        zeroed.push(range)
    })
    .unwrap();
    // The capability tables do not fit the 239 pages left below the image
    // and go above it, from its end; the others are carved below it.
    let mut start = 0x4010_0000;
    for (index, (range, pages)) in ranges.iter().zip(DEFAULT_PAGES).enumerate() {
        let at = if index == 5 { 0x4029_0000 } else { start };
        assert_eq!((range.start(), range.size()), (at, pages * PAGE_SIZE));
        start += if index == 5 { 0 } else { pages * PAGE_SIZE };
    }
    assert_eq!(zeroed, ranges);
    // The rest of the pages below the image, 163, takes an allocation of 163
    // pages; one of 164 goes above the image, after the capability tables.
    let mut table = ownership(&map).unwrap();
    let mut pages = DEFAULT_PAGES;
    pages[7] = 163 + 12;
    let ranges = carve_with(&mut table, &allocations(pages), |_| {}).unwrap();
    assert_eq!(ranges[7].start(), start - 12 * PAGE_SIZE);
    let mut table = ownership(&map).unwrap();
    pages[7] = 164 + 12;
    let ranges = carve_with(&mut table, &allocations(pages), |_| {}).unwrap();
    assert_eq!(ranges[7].start(), 0x4029_0000 + 2944 * PAGE_SIZE);
    let mut table = ownership(&map).unwrap();
    pages[7] = free_pages(&map);
    assert_eq!(
        carve_with(&mut table, &allocations(pages), |_| {}),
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

/// The limits of the checks on the runner's RAM with one CPU, no pages for
/// other holders and the ASID capacity of 8-bit ASIDs.
fn limits() -> Limits {
    Limits {
        free: free_pages(&map(&[])),
        cpus: 1,
        others: OTHER_PAGES,
        asids: 255,
    }
}

/// A record whose process capacity, 256, is above the ASID capacity, 255,
/// and that passes checks 2 to 5 stops the boot with `AsidCapacity` of the
/// address-space component before any storage is carved: the zeroing never
/// runs and the lowest free pages stay free, where the default record, which
/// passes the checks, is then carved.
#[test]
fn a_process_capacity_above_the_asid_capacity_stops_before_any_carving() {
    let record = Record {
        processes: 256,
        ..DEFAULT_CAPACITIES
    };
    let bytes = record.encode();
    let limits = limits();
    assert!(validate_capacities(&bytes, limits.free, TABLE_POOL, 1, OTHER_PAGES).is_ok());
    assert_eq!(
        check_record(&bytes, limits),
        Err(CheckError::AddressSpace(AddressSpaceError::AsidCapacity))
    );
    let mut table = ownership(&map(&[])).unwrap();
    let mut zeroed = 0;
    let result = carve_record(&mut table, &bytes, limits, |_| zeroed += 1);
    assert_eq!(
        result.err(),
        Some(CheckError::AddressSpace(AddressSpaceError::AsidCapacity))
    );
    assert_eq!(zeroed, 0);
    let (capacities, ranges) =
        carve_record(&mut table, &DEFAULT_CAPACITIES.encode(), limits, |_| {}).unwrap();
    assert_eq!(capacities.allocations(), allocations(DEFAULT_PAGES));
    assert_eq!(ranges[0].start(), 0x4010_0000);
    let fits = Record {
        processes: 255,
        threads: 255,
        ..DEFAULT_CAPACITIES
    };
    assert!(check_record(&fits.encode(), limits).is_ok());
}

/// A record that fails both check 5 and check 6 gets the error of check 5,
/// `InsufficientMemory` of the objects component, the earlier check.
#[test]
fn a_record_that_fails_checks_5_and_6_gets_the_error_of_check_5() {
    let record = Record {
        processes: 256,
        capability_slots: 65_536,
        ..DEFAULT_CAPACITIES
    };
    let bytes = record.encode();
    assert_eq!(
        check_record(&bytes, limits()),
        Err(CheckError::Objects(ObjectError::InsufficientMemory))
    );
}

/// The stop of check 6 names the address-space component and its error.
#[test]
#[should_panic(expected = "address-space: AsidCapacity")]
fn a_stop_of_check_6_names_the_address_space_component() {
    stop_check(CheckError::AddressSpace(AddressSpaceError::AsidCapacity))
}

/// The check of the budget ledger refuses a record of 257 threads, one more
/// than the 256 records of a ledger, and passes 256. It comes after check
/// 5, whose error a record that fails both gets, and before check 6, whose
/// error it takes the place of; the stop names the budget ledger.
#[test]
fn a_thread_capacity_above_the_records_of_a_ledger_stops_the_boot() {
    let threads = |threads| Record {
        threads,
        ..DEFAULT_CAPACITIES
    };
    assert!(check_record(&threads(256).encode(), limits()).is_ok());
    let refused = Err(CheckError::RecordCapacity);
    assert_eq!(check_record(&threads(257).encode(), limits()), refused);
    let with_check_5 = Record {
        capability_slots: 65_536,
        ..threads(257)
    };
    assert_eq!(
        check_record(&with_check_5.encode(), limits()),
        Err(CheckError::Objects(ObjectError::InsufficientMemory))
    );
    let with_check_6 = Record {
        processes: 256,
        ..threads(257)
    };
    assert_eq!(check_record(&with_check_6.encode(), limits()), refused);
}

/// The stop of the check of the budget ledger names the ledger and the
/// error.
#[test]
#[should_panic(expected = "ledger: RecordCapacity")]
fn a_stop_of_the_check_of_the_budget_ledger_names_the_ledger() {
    stop_check(CheckError::RecordCapacity)
}
