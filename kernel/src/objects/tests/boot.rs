//! The free pages that the boot wiring of a board passes to
//! `validate_capacities`: on page ownership tables built from boot memory
//! maps as the boot wiring builds them, the free pages are those of the
//! usable ranges of the map less the pages carved before, as
//! `Ownership::stats` counts them, through each allocation of the default
//! record of QEMU virt carved in one step of zeroing before publication.
//!
//! Feature: krepi.kernel.object-table

use super::*;
use crate::fdt::{MemoryPlan, ReservedRegion, Span};
use crate::page_tables::{
    Direction, EXCLUSION_RECORDS, EXTENTS, Excluder, Exclusion, Ownership, PhysRange, Placement,
};

/// The low placement without a window of the boot wiring.
const LOW: Placement = Placement {
    direction: Direction::Low,
    window: None,
};

/// A span of `size` bytes at `start`.
fn span(start: u64, size: u64) -> Span {
    Span { start, size }
}

/// The page ownership table of `map` in arena 1, as the boot wiring builds
/// it: the managed banks, and the first span of the boot storage as the
/// image, the others as boot storage and the firmware reservations.
fn ownership(map: &MemoryPlan) -> Ownership<EXTENTS, EXCLUSION_RECORDS> {
    let range = |span: &Span| PhysRange::new(span.start, span.size).unwrap();
    let banks: Vec<PhysRange> = map.managed_banks().iter().map(range).collect();
    let boot = map.boot_ranges().iter().enumerate().map(|(index, span)| {
        let owner = if index == 0 {
            Excluder::Image
        } else {
            Excluder::BootStorage
        };
        Exclusion {
            range: range(span),
            owner,
        }
    });
    let firmware = (map.firmware_ranges().iter()).map(|span| Exclusion {
        range: range(span),
        owner: Excluder::Firmware,
    });
    let exclusions: Vec<Exclusion> = boot.chain(firmware).collect();
    Ownership::new(1, &banks, &exclusions).unwrap()
}

/// The pages of the usable ranges of `map`.
fn usable_pages(map: &MemoryPlan) -> u64 {
    let mut ranges = map.available_ranges();
    std::iter::from_fn(|| ranges.next())
        .map(|range| range.size / PAGE_SIZE)
        .sum()
}

/// The maps: the RAM of the QEMU virt runner with an image of 576 KiB and a
/// tree of 1 MiB; and two banks of 64 MiB, one above 4 GiB, with the image
/// and the tree in the first and a firmware reservation off page
/// boundaries in the second.
fn maps() -> [MemoryPlan; 2] {
    let qemu = MemoryPlan::all_ram(
        &[span(0x4000_0000, 0x800_0000)],
        &[span(0x4020_0000, 0x9_0000), span(0x4000_0000, 0x10_0000)],
        &[],
    );
    let firmware = ReservedRegion {
        span: span(0x1_0100_0800, 0x2000),
        no_map: true,
        reusable: false,
    };
    let banks = MemoryPlan::all_ram(
        &[span(0, 0x400_0000), span(0x1_0000_0000, 0x400_0000)],
        &[span(0x8_0000, 0x10_0000), span(0x300_0000, 0x1_0000)],
        &[firmware],
    );
    [qemu.unwrap(), banks.unwrap()]
}

#[test]
fn the_free_pages_are_the_usable_pages_less_the_pages_carved() {
    for map in maps() {
        let mut table = ownership(&map);
        let usable = usable_pages(&map);
        assert_eq!(table.stats().free / PAGE_SIZE, usable);
        let mut carved = 0;
        for allocation in caps(QEMU_VIRT_DEFAULTS).allocations() {
            let choice = (table.choose(allocation.owner, allocation.pages, 1, LOW)).unwrap();
            assert_eq!(choice.range().size(), allocation.pages * PAGE_SIZE);
            table.assign(choice, true).unwrap();
            carved += allocation.pages;
            assert_eq!(table.stats().free / PAGE_SIZE, usable - carved);
        }
    }
}
