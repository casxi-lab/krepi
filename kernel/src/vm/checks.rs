//! The checks of the five operations, one function for each, which writes nothing
//! and gives all that the write phase needs or the first error in the order of the
//! contract; and the walks of the pages of a range.
//!
//! Feature: krepi.kernel.private-memory
//!
//! A page is committed when the lower tables of the process map it. The kind of its
//! leaf is its access, and the output address of the leaf its frame.

use super::regions::{self, NO_ROW, added, holding, holds, in_flight, is_pending, is_released};
use super::{
    Cursor, Error, MAX_CALL_PAGES, PAGE_SIZE, Phase, Pool, RELEASE_BATCH, ROW_WORDS, Regions, Row,
    SLOT_WORDS, VM_END, VM_START, Work,
};
use crate::address_space::TABLES_PER_SPACE;
use crate::objects::{ObjectError, ObjectKind, ObjectRef, ObjectTable, QuotaItem, QuotaRecord};
use crate::page_tables::{KERNEL_TABLES, Kind, Tables, descriptor};

/// The bits of a protection: read, write and execute.
const READ: u64 = 1;
const WRITE: u64 = 2;
const EXECUTE: u64 = 4;

/// The bits of a page descriptor that hold its output address, 12 to 47.
const FRAME_BITS: u64 = 0x0000_ffff_ffff_f000;

/// The pages of a 2 MiB slot, which one level 3 table maps.
const SLOT_PAGES: u64 = 512;

/// What a `reserve` writes.
#[derive(Clone, Copy)]
pub(super) struct Reserved {
    /// The link of the row that the region takes.
    pub(super) link: u32,
    /// The region.
    pub(super) region: Row,
    /// The set of the rows in use with that row.
    pub(super) used: [u64; ROW_WORDS],
}

/// What a `commit` writes.
#[derive(Clone, Copy)]
pub(super) struct Committed {
    /// The row of the region, with the pages of the commit in its count.
    pub(super) region: Row,
    /// The 2 MiB slots that have a table, with those of the range.
    pub(super) slots: [u64; SLOT_WORDS],
    /// The pages, with the map of the first in flight.
    pub(super) work: Work,
}

/// How an operation goes on after its write set.
#[derive(Clone, Copy)]
pub(super) enum Outcome {
    /// With the plan in flight.
    Planned,
    /// With the same call again, since a step of a release or of a revocation has ended.
    Stopped,
    /// It is complete.
    Done,
    /// It is a release and is complete, so the row of the region leaves the table.
    Released,
}

/// What a step of a `release` writes.
#[derive(Clone, Copy)]
pub(super) struct ReleaseStep {
    /// The link of the row of the region.
    pub(super) link: u32,
    /// The row, pending and with the progress at the end of the step.
    pub(super) region: Row,
    /// The set of the rows in use, without that row once the region has completed.
    pub(super) used: [u64; ROW_WORDS],
    /// The unmap of the first committed page of the step, or no plan.
    pub(super) cursor: Cursor,
    /// How the step goes on.
    pub(super) outcome: Outcome,
}

/// The error of this module for one of the objects component: by its name where the
/// contract gives this module the same, and `InvalidState` for every other, which no
/// input causes.
pub(super) fn refused(error: ObjectError) -> Error {
    match error {
        ObjectError::WrongPool => Error::WrongPool,
        ObjectError::StaleReference => Error::StaleReference,
        ObjectError::QuotaExceeded => Error::QuotaExceeded,
        ObjectError::InjectedFault => Error::InjectedFault,
        _ => Error::InvalidState,
    }
}

/// The result of an entry of the objects component.
pub(super) fn carried(result: Result<(), ObjectError>) -> Result<(), Error> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(refused(error)),
    }
}

/// The quota record of the process, whose reference resolves.
pub(super) fn record_of(
    objects: &mut ObjectTable<'_>,
    process: ObjectRef,
) -> Result<QuotaRecord, Error> {
    match objects.resolve(process, ObjectKind::Process) {
        Ok(slot) => Ok(slot.record),
        Err(error) => Err(refused(error)),
    }
}

/// The checks of `reserve`.
pub(super) fn reserve(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<Reserved, Error> {
    let start = if address == 0 { VM_START } else { address };
    range(start, pages, u64::MAX)?;
    record_of(objects, process)?;
    idle(regions.cursor)?;
    let place = regions::place(regions, rows, address, pages)?;
    let link = regions::free_row(regions.used, rows.len());
    if link == NO_ROW {
        return Err(Error::RegionTableFull);
    }
    Ok(Reserved {
        link,
        region: Row {
            start: place.start,
            pages,
            previous: place.previous,
            next: place.next,
            ..Row::EMPTY
        },
        used: added(regions.used, regions::index(link)),
    })
}

/// The checks of `commit`.
pub(super) fn commit(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    cap: u32,
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<Committed, Error> {
    let stop = range(address, pages, MAX_CALL_PAGES)?;
    let record = record_of(objects, process)?;
    let work = in_region(regions, rows, address, stop)?;
    let region = rows[regions::index(work.row)];
    live(region)?;
    idle(regions.cursor)?;
    match find(tables, base, bits, work, None) {
        Some(_) => return Err(Error::AlreadyCommitted),
        None => {}
    }
    carried(record.check(QuotaItem::CommittedPages, pages))?;
    // The check of the limit leaves room for the sum.
    if record.usage(QuotaItem::CommittedPages).ordinary + pages > cap as u64 {
        return Err(Error::CommitLimit);
    }
    let (first, last) = (slot_of(work.next), slot_of(stop - 1));
    if tables.used() as u64 + missing_tables(regions.slots, first, last) > TABLES_PER_SPACE {
        return Err(Error::OutOfTables);
    }
    if pool.free() < pages {
        return Err(Error::OutOfPages);
    }
    Ok(Committed {
        region: Row {
            count: region.count + pages,
            ..region
        },
        slots: added(added(regions.slots, first), last),
        work: planned(work, work.next, pool.top_frame()),
    })
}

/// The checks of `decommit`, with its cursor, which has the unmap of the first page
/// in flight.
pub(super) fn decommit(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    process: ObjectRef,
    address: u64,
    pages: u64,
) -> Result<Cursor, Error> {
    let stop = range(address, pages, MAX_CALL_PAGES)?;
    record_of(objects, process)?;
    let work = in_region(regions, rows, address, stop)?;
    live(rows[regions::index(work.row)])?;
    idle(regions.cursor)?;
    // Every page has work, so the first of them is the first of the range.
    match all_committed(tables, base, bits, work, None)? {
        Some(work) => Ok(Cursor::Decommit {
            work,
            zeroing: false,
        }),
        None => Err(Error::NotCommitted),
    }
}

/// The checks of `mprotect`, with its cursor, which has the unmap of the first page
/// of another kind in flight, or none when every page has the kind.
pub(super) fn mprotect(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    process: ObjectRef,
    address: u64,
    pages: u64,
    protection: u64,
) -> Result<Cursor, Error> {
    let stop = range(address, pages, MAX_CALL_PAGES)?;
    if protection > READ | WRITE | EXECUTE || protection & READ == 0 {
        return Err(Error::Protection);
    }
    record_of(objects, process)?;
    let work = in_region(regions, rows, address, stop)?;
    if protection & EXECUTE != 0 {
        return Err(Error::ExecuteDenied);
    }
    live(rows[regions::index(work.row)])?;
    idle(regions.cursor)?;
    let kind = if protection & WRITE != 0 {
        Kind::UserReadWrite
    } else {
        Kind::UserReadOnly
    };
    match all_committed(tables, base, bits, work, Some(kind))? {
        Some(work) => Ok(Cursor::Mprotect {
            work,
            kind,
            mapping: false,
        }),
        None => Ok(Cursor::None),
    }
}

/// The checks of a step of `release`.
pub(super) fn release(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    process: ObjectRef,
    address: u64,
) -> Result<ReleaseStep, Error> {
    if address & (PAGE_SIZE - 1) != 0 {
        return Err(Error::Alignment);
    }
    if !in_window(address, 1) {
        return Err(Error::Window);
    }
    record_of(objects, process)?;
    let link = holding(regions, rows, address);
    if link == NO_ROW {
        return Err(Error::NoRegion);
    }
    let found = rows[regions::index(link)];
    if found.start != address {
        return Err(Error::NoRegion);
    }
    idle(regions.cursor)?;
    let left = found.pages - found.progress;
    let batch = if left < RELEASE_BATCH {
        left
    } else {
        RELEASE_BATCH
    };
    let region = Row {
        progress: found.progress + batch,
        phase: Phase::Pending,
        ..found
    };
    let first = address / PAGE_SIZE;
    let step = Work {
        row: link,
        next: first + found.progress,
        stop: first + region.progress,
        frame: 0,
    };
    let cursor = match find(tables, base, bits, step, None) {
        Some(work) => Cursor::Release {
            work,
            zeroing: false,
        },
        None => Cursor::None,
    };
    let outcome = outcome_of(cursor, region);
    Ok(ReleaseStep {
        link,
        region,
        used: used_after(regions.used, link, outcome),
        cursor,
        outcome,
    })
}

/// How a step of the release of the region goes on, whose cursor is `cursor`.
pub(super) fn outcome_of(cursor: Cursor, region: Row) -> Outcome {
    if in_flight(cursor) {
        Outcome::Planned
    } else if is_released(region) {
        Outcome::Released
    } else {
        Outcome::Stopped
    }
}

/// The set of the rows in use after the step, which the row of the link leaves with
/// the end of its region.
pub(super) fn used_after(used: [u64; ROW_WORDS], link: u32, outcome: Outcome) -> [u64; ROW_WORDS] {
    match outcome {
        Outcome::Released => regions::removed(used, regions::index(link)),
        _ => used,
    }
}

/// The checks of a range of `pages` pages at `address`, at least 1 and at most
/// `limit`, in the VM window. It gives the page after the last.
fn range(address: u64, pages: u64, limit: u64) -> Result<u64, Error> {
    if address & (PAGE_SIZE - 1) != 0 {
        return Err(Error::Alignment);
    }
    if pages == 0 || pages > limit {
        return Err(Error::Length);
    }
    if !in_window(address, pages) {
        return Err(Error::Window);
    }
    Ok(address / PAGE_SIZE + pages)
}

/// Whether the pages from `address`, a multiple of 4096, lie in the VM window. It
/// compares the pages with the room above the address, so no sum passes 64 bits.
fn in_window(address: u64, pages: u64) -> bool {
    address >= VM_START && address <= VM_END && pages <= (VM_END - address) / PAGE_SIZE
}

/// The pages from `address` to `stop` in the region that holds the first, none in
/// flight.
fn in_region(regions: &Regions, rows: &[Row], address: u64, stop: u64) -> Result<Work, Error> {
    let row = holding(regions, rows, address);
    if row == NO_ROW {
        return Err(Error::NoRegion);
    }
    if stop > regions::end_of(rows[regions::index(row)]) / PAGE_SIZE {
        return Err(Error::RegionBounds);
    }
    Ok(Work {
        row,
        next: address / PAGE_SIZE,
        stop,
        frame: 0,
    })
}

/// The check that no release of the region has begun.
fn live(region: Row) -> Result<(), Error> {
    if is_pending(region.phase) {
        Err(Error::Pending)
    } else {
        Ok(())
    }
}

/// The check that no plan is in flight.
pub(super) fn idle(cursor: Cursor) -> Result<(), Error> {
    if in_flight(cursor) {
        Err(Error::InvalidState)
    } else {
        Ok(())
    }
}

/// The 2 MiB slot of the VM window that holds the page.
fn slot_of(page: u64) -> usize {
    ((page - VM_START / PAGE_SIZE) / SLOT_PAGES) as usize
}

/// The tables that the maps of a range take, whose first page lies in the slot
/// `first` and its last in `last`, the same or the next: a level 3 table for each of
/// the two that has none, and the level 2 table when no slot has one.
fn missing_tables(slots: [u64; SLOT_WORDS], first: usize, last: usize) -> u64 {
    let mut missing = 0;
    if !holds(slots, first) {
        missing += 1;
    }
    if last != first && !holds(slots, last) {
        missing += 1;
    }
    if is_empty(slots) {
        missing += 1;
    }
    missing
}

/// Whether the set of slots is empty.
fn is_empty(slots: [u64; SLOT_WORDS]) -> bool {
    let low = slots[0] | slots[1] | slots[2] | slots[3];
    let high = slots[4] | slots[5] | slots[6] | slots[7];
    low | high == 0
}

/// The pages of `work` with a plan of `page` in flight, whose frame is `frame`.
fn planned(work: Work, page: u64, frame: u64) -> Work {
    Work {
        row: work.row,
        next: page + 1,
        stop: work.stop,
        frame,
    }
}

/// The descriptor of a page, or none for a page that is not committed.
fn leaf_of(tables: &Tables<KERNEL_TABLES, false>, base: u64, bits: u8, page: u64) -> Option<u64> {
    match tables.lookup_page(page * PAGE_SIZE, base, bits) {
        Ok(leaf) => Some(leaf),
        Err(_) => None,
    }
}

/// Whether an operation has work on a page of the descriptor: every page without a
/// kind to keep, and otherwise one of another kind. A descriptor of the kind is what
/// its own address and the kind give.
fn has_work(leaf: u64, kept: Option<Kind>) -> bool {
    match kept {
        Some(kind) => descriptor(kind, leaf) != leaf,
        None => true,
    }
}

/// The first committed page that is left in `work` and has not the kind `kept`, put in
/// flight, or none. It passes over the pages that are not committed.
pub(super) fn find(
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    work: Work,
    kept: Option<Kind>,
) -> Option<Work> {
    let mut page = work.next;
    while page < work.stop {
        match leaf_of(tables, base, bits, page) {
            Some(leaf) => {
                if has_work(leaf, kept) {
                    return Some(planned(work, page, leaf & FRAME_BITS));
                }
            }
            None => {}
        }
        page += 1;
    }
    None
}

/// The check that every page of `work` is committed. It gives what [`find`] does. It
/// walks from the last page on, so the last page with work that it meets is the first.
fn all_committed(
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    work: Work,
    kept: Option<Kind>,
) -> Result<Option<Work>, Error> {
    let mut found = None;
    let mut page = work.stop;
    while page > work.next {
        page -= 1;
        match leaf_of(tables, base, bits, page) {
            Some(leaf) => {
                if has_work(leaf, kept) {
                    found = Some(planned(work, page, leaf & FRAME_BITS));
                }
            }
            None => return Err(Error::NotCommitted),
        }
    }
    Ok(found)
}
