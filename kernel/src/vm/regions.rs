//! The table of the regions of a process: the empty VM head, the search of the
//! region that holds an address and of the place of a new one, the free rows, the
//! links in address order, the two sets of the head, and the keys of its items in a
//! write set.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The rows of a table are those of one process alone. The regions lie in the VM
//! window, apart and in the order of their links, so a walk along the links meets
//! them in address order. It counts the rows that it walks, so it ends whatever the
//! links are.

use super::{
    Cursor, Error, MAX_REGIONS, PAGE_SIZE, Phase, ROW_WORDS, Regions, Row, SLOT_WORDS, VM_END,
    VM_START,
};
use crate::objects::WriteKey;

/// The link of no row, whose key in a write set is that of the VM head.
pub(super) const NO_ROW: u32 = 0;

/// The number of the first key of another component that this module gives in a
/// write-set buffer, to which the number of the item is added: the ASCII bytes of `VMREGS`
/// and two bytes of 0. The items of any process slot leave its first two bytes as they are.
pub(super) const KEYS: u64 = 0x564d_5245_4753_0000;

/// The keys of the table of one process slot: that of its VM head and those of its
/// rows.
const TABLE_KEYS: u64 = MAX_REGIONS as u64 + 1;

/// The place of a new region.
#[derive(Clone, Copy)]
pub(super) struct Place {
    /// The address of its first page.
    pub(super) start: u64,
    /// The link of the region before it.
    pub(super) previous: u32,
    /// The link of the region after it.
    pub(super) next: u32,
}

impl Regions {
    /// `Regions::new()`: the VM head of a process without a region: no row in use, no
    /// slot with a table and no plan in flight. Every byte is 0.
    pub(crate) const fn new() -> Regions {
        Regions {
            used: [0; ROW_WORDS],
            first: NO_ROW,
            slots: [0; SLOT_WORDS],
            cursor: Cursor::None,
        }
    }
}

impl Row {
    /// A row without a region, every byte 0.
    pub(crate) const EMPTY: Row = Row {
        start: 0,
        pages: 0,
        count: 0,
        progress: 0,
        phase: Phase::Live,
        previous: NO_ROW,
        next: NO_ROW,
        unused: [0; 5],
    };
}

/// The key of the row of a link in the table of the process slot, that of the VM
/// head for [`NO_ROW`]. An item has no copy in the buffer: the entry writes its new
/// value after the write-back.
pub(super) fn key(slot: u32, link: u32) -> WriteKey {
    WriteKey::Other(KEYS + slot as u64 * TABLE_KEYS + link as u64)
}

/// The number of the row of a link other than [`NO_ROW`].
pub(super) fn index(link: u32) -> usize {
    (link - 1) as usize
}

/// The address after the last page of the region of the row. A region lies in the VM
/// window, so the sum fits.
pub(super) fn end_of(row: Row) -> u64 {
    row.start + row.pages * PAGE_SIZE
}

/// Whether the release of a region has begun.
pub(super) fn is_pending(phase: Phase) -> bool {
    match phase {
        Phase::Live => false,
        Phase::Pending => true,
    }
}

/// Whether a plan is in flight.
pub(super) fn in_flight(cursor: Cursor) -> bool {
    match cursor {
        Cursor::None => false,
        _ => true,
    }
}

/// Whether the release of the region is complete: no page of it is left to examine,
/// or none is committed.
pub(super) fn is_released(region: Row) -> bool {
    region.progress >= region.pages || region.count == 0
}

/// Whether the element is in the set.
pub(super) fn holds<const N: usize>(set: [u64; N], element: usize) -> bool {
    (set[element / 64] >> (element % 64)) & 1 != 0
}

/// The set with the element.
pub(super) fn added<const N: usize>(set: [u64; N], element: usize) -> [u64; N] {
    let mut changed = set;
    changed[element / 64] = set[element / 64] | (1 << (element % 64));
    changed
}

/// The set without the element, which it holds.
pub(super) fn removed<const N: usize>(set: [u64; N], element: usize) -> [u64; N] {
    let mut changed = set;
    changed[element / 64] = set[element / 64] ^ (1 << (element % 64));
    changed
}

/// The link of the region that holds the address, or [`NO_ROW`].
pub(super) fn holding(regions: &Regions, rows: &[Row], address: u64) -> u32 {
    let mut link = regions.first;
    let mut walked = 0;
    while link != NO_ROW && walked < rows.len() {
        let row = rows[index(link)];
        if row.start <= address && address < end_of(row) {
            return link;
        }
        link = row.next;
        walked += 1;
    }
    NO_ROW
}

/// The place of a region of `pages` pages at `address` or, for the address 0, at the
/// start of the window or of the first range after a region that has room for them.
/// `Overlap` when a region meets the range of the address, and `WindowFull` when no
/// range has room. The caller has checked that the range, or for the address 0 as
/// many pages, lies in the window, so no sum here passes 64 bits.
pub(super) fn place(
    regions: &Regions,
    rows: &[Row],
    address: u64,
    pages: u64,
) -> Result<Place, Error> {
    let bytes = pages * PAGE_SIZE;
    let mut start = if address == 0 { VM_START } else { address };
    let mut previous = NO_ROW;
    let mut next = regions.first;
    let mut walked = 0;
    while next != NO_ROW && walked < rows.len() {
        let row = rows[index(next)];
        if start + bytes <= row.start {
            return Ok(Place {
                start,
                previous,
                next,
            });
        }
        if address == 0 {
            start = end_of(row);
        } else if start < end_of(row) {
            return Err(Error::Overlap);
        }
        previous = next;
        next = row.next;
        walked += 1;
    }
    if start + bytes > VM_END {
        return Err(Error::WindowFull);
    }
    Ok(Place {
        start,
        previous,
        next,
    })
}

/// The link of the lowest of the `count` rows that is not in use, or [`NO_ROW`].
pub(super) fn free_row(used: [u64; ROW_WORDS], count: usize) -> u32 {
    let mut row = 0;
    while row < count && row < MAX_REGIONS {
        if !holds(used, row) {
            return row as u32 + 1;
        }
        row += 1;
    }
    NO_ROW
}

/// Writes the new region into the row of the link, between its neighbours.
pub(super) fn join(regions: &mut Regions, rows: &mut [Row], link: u32, region: Row) {
    rows[index(link)] = region;
    set_next(regions, rows, region.previous, link);
    set_previous(rows, region.next, link);
}

/// Empties the row of the link, whose region has completed, and links its neighbours
/// with each other.
pub(super) fn leave(regions: &mut Regions, rows: &mut [Row], link: u32, region: Row) {
    rows[index(link)] = Row::EMPTY;
    set_next(regions, rows, region.previous, region.next);
    set_previous(rows, region.next, region.previous);
}

/// Writes the link of the region after that of `link`, or of the first region for
/// [`NO_ROW`].
fn set_next(regions: &mut Regions, rows: &mut [Row], link: u32, next: u32) {
    if link == NO_ROW {
        regions.first = next;
    } else {
        rows[index(link)].next = next;
    }
}

/// Writes the link of the region before that of `link`, nothing for [`NO_ROW`].
fn set_previous(rows: &mut [Row], link: u32, previous: u32) {
    if link != NO_ROW {
        rows[index(link)].previous = previous;
    }
}
