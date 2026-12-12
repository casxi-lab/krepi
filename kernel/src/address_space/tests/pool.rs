//! The table pool: its pages, its segments, and its carving from the page
//! ownership table of the 8 GB Raspberry Pi 5 in one step of zeroing before
//! publication, as the boot wiring carves it.
//!
//! Feature: krepi.kernel.user-execution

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

/// The page ownership table of the 8 GB Raspberry Pi 5 in arena 1, as the
/// boot wiring builds it from the boot memory map: its three RAM banks, the
/// firmware reservation of its first 512 KiB, the image at `0x8_0000` and
/// the tree at `0x1000_0000`.
fn pi5() -> Ownership<EXTENTS, EXCLUSION_RECORDS> {
    let firmware = ReservedRegion {
        span: span(0, 0x8_0000),
        no_map: true,
        reusable: false,
    };
    let map = MemoryPlan::all_ram(
        &[
            span(0, 0x3fc0_0000),
            span(0x4000_0000, 0xc000_0000),
            span(0x1_0000_0000, 0x1_0000_0000),
        ],
        &[span(0x8_0000, 0x10_0000), span(0x1000_0000, 0x1_4000)],
        &[firmware],
    )
    .unwrap();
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

/// $32 P$ pages: 2,048 for 64 processes, 8 MiB, and 8,160 for 255.
#[test]
fn the_pool_holds_32_tables_for_each_process() {
    assert_eq!(TablePool::pages(1), 32);
    assert_eq!(TablePool::pages(64), 2_048);
    assert_eq!(TablePool::pages(64) * PAGE, 8 << 20);
    assert_eq!(TablePool::pages(255), 8_160);
    assert_eq!(TablePool::pages(0), 0);
    assert_eq!(TablePool::pages(u32::MAX), u32::MAX as u64 * 32);
}

/// The segment of slot $i$ starts $4096 \cdot 32 \cdot i$ bytes after the
/// base, for every slot below the process capacity and for no other.
#[test]
fn a_segment_is_the_32_tables_of_its_slot() {
    let pool = TablePool::new(0x8000_0000, 3);
    assert_eq!(pool.segment(0), Some(0x8000_0000));
    assert_eq!(pool.segment(1), Some(0x8002_0000));
    assert_eq!(pool.segment(2), Some(0x8004_0000));
    assert_eq!(pool.segment(3), None);
    assert_eq!(pool.segment(u32::MAX), None);
    let high = TablePool::new(u64::MAX - 0x2_0000 + 1, 2);
    assert_eq!(high.segment(0), Some(u64::MAX - 0x1_ffff));
    assert_eq!(high.segment(1), None);
}

/// The pools of 64 and of 255 processes, carved from the page ownership
/// table of the 8 GB Raspberry Pi 5 at a low placement and an alignment of
/// one page with the owner identity of the pool, each add at most one
/// extent, and their segments are disjoint and fill the carved range.
#[test]
fn the_pools_of_64_and_255_processes_carve_from_the_8_gb_pi5() {
    for processes in [64, 255] {
        let mut table = pi5();
        let before = table.stats();
        let pages = TablePool::pages(processes);
        let choice = table.choose(OWNER_TABLE_POOL, pages, 1, LOW).unwrap();
        let range = choice.range();
        assert_eq!(range.size(), pages * PAGE);
        table.assign(choice, true).unwrap();
        let after = table.stats();
        assert!(after.extents <= before.extents + 1, "{processes}");
        assert_eq!(after.free, before.free - pages * PAGE);
        let pool = TablePool::new(range.start(), processes);
        let mut next = range.start();
        for slot in 0..processes {
            let base = pool.segment(slot).unwrap();
            assert_eq!(base, next, "{processes} {slot}");
            next = base + TABLES_PER_SPACE * PAGE;
        }
        assert_eq!(next, range.start() + range.size());
        assert_eq!(pool.segment(processes), None);
    }
}
