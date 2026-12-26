//! The table pool: its pages for a process capacity and the segment of each
//! process slot.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The boot wiring carves the pool once, in one step of zeroing before
//! publication, and the segment of each slot belongs to that slot for the
//! whole boot; these functions compute and write nothing.

use super::{PAGE_SIZE, SEGMENT_PAGES, TablePool};

/// The bytes of a segment: $N$ tables and the page of their record.
const SEGMENT_BYTES: u64 = PAGE_SIZE * SEGMENT_PAGES;

impl TablePool {
    /// `TablePool::pages(processes)`: $33 P$, the pages of the pool for the
    /// process capacity $P$.
    pub fn pages(processes: u32) -> u64 {
        processes as u64 * SEGMENT_PAGES
    }

    /// `TablePool::new(base, processes)`: the pool of `processes` segments
    /// from `base`, the start of the range that the boot wiring carved.
    pub fn new(base: u64, processes: u32) -> TablePool {
        TablePool { base, processes }
    }

    /// `segment(slot)`: the base of the segment of process slot `slot`,
    /// `base` $+ 4096 \cdot 33 \cdot$ `slot`, for a slot below $P$; none for
    /// any other slot, and none when the base would not fit in 64 bits.
    pub fn segment(&self, slot: u32) -> Option<u64> {
        if slot >= self.processes {
            return None;
        }
        self.base.checked_add(slot as u64 * SEGMENT_BYTES)
    }
}
