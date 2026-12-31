//! The write phases of the five operations: the keys and the quota record in the
//! write set, its write-back, the VM head and the rows, the frames, and last the plan
//! of the cursor.
//!
//! Feature: krepi.kernel.private-memory
//!
//! Each function is the body of the entry of its name in the module above, with the
//! fault-injection point of its write-back, which only a test arms. An error up to
//! the write-back discards the buffer and changes nothing else. The plan comes last,
//! since the map of a page takes tables from the pool of the process, outside the
//! write set.

use super::checks::{self, Outcome, carried};
use super::regions::{self, NO_ROW, key};
use super::{Cursor, Error, FramePlan, PAGE_SIZE, Pool, Regions, Row, Step, Work};
use crate::objects::{
    AllocClass, Audit, FaultPoint, ObjectRef, ObjectTable, Pool as Objects, QuotaItem, QuotaRecord,
    WriteKey, WriteSet,
};
use crate::page_tables::{KERNEL_TABLES, Kind, Tables};

/// The body of [`super::reserve`].
pub(super) fn reserve(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
    point: FaultPoint,
) -> Result<u64, Error> {
    let checked = checks::reserve(objects, regions, rows, process, address, pages);
    let reserved = kept(checked, buffer)?;
    let (link, region) = (reserved.link, reserved.region);
    let links = [NO_ROW, link, region.previous, region.next];
    let written = write(objects, buffer, audit, process.slot, links, point);
    kept(written, buffer)?;
    regions.used = reserved.used;
    regions::join(regions, rows, link, region);
    Ok(region.start)
}

/// The body of [`super::commit`].
pub(super) fn commit(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    cap: u32,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
    point: FaultPoint,
) -> Result<Step, Error> {
    let checked = checks::commit(
        objects, regions, rows, tables, base, bits, pool, cap, process, address, pages,
    );
    let committed = kept(checked, buffer)?;
    let (slot, link) = (process.slot, committed.work.row);
    let written = write_charge(objects, buffer, audit, slot, link, pages, point);
    kept(written, buffer)?;
    let cursor = Cursor::Commit {
        work: committed.work,
    };
    regions.slots = committed.slots;
    regions.cursor = cursor;
    rows[regions::index(link)] = committed.region;
    pool.take_committed(slot, pages);
    Ok(given(plan(tables, base, bits, cursor)))
}

/// The body of [`super::decommit`].
pub(super) fn decommit(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
    point: FaultPoint,
) -> Result<Step, Error> {
    let checked = checks::decommit(
        objects, regions, rows, tables, base, bits, process, address, pages,
    );
    let cursor = kept(checked, buffer)?;
    start(
        objects, regions, tables, base, bits, buffer, audit, process, cursor, point,
    )
}

/// The body of [`super::mprotect`]. Without a page to change it has no write phase, so
/// it discards the buffer and meets no fault-injection point.
pub(super) fn mprotect(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    pages: u64,
    protection: u64,
    point: FaultPoint,
) -> Result<Step, Error> {
    let checked = checks::mprotect(
        objects, regions, rows, tables, base, bits, process, address, pages, protection,
    );
    let cursor = kept(checked, buffer)?;
    if !regions::in_flight(cursor) {
        buffer.discard();
        return Ok(Step::Done);
    }
    start(
        objects, regions, tables, base, bits, buffer, audit, process, cursor, point,
    )
}

/// The body of [`super::release`]. A step that ends here without the end of the region
/// writes the row alone.
pub(super) fn release(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    address: u64,
    point: FaultPoint,
) -> Result<Step, Error> {
    let checked = checks::release(objects, regions, rows, tables, base, bits, process, address);
    let step = kept(checked, buffer)?;
    let (link, region, outcome) = (step.link, step.region, step.outcome);
    let links = match outcome {
        Outcome::Stopped => [link, link, link, link],
        _ => links_of(link, region, outcome),
    };
    let written = write(objects, buffer, audit, process.slot, links, point);
    kept(written, buffer)?;
    match outcome {
        Outcome::Planned => {
            regions.cursor = step.cursor;
            rows[regions::index(link)] = region;
            Ok(given(plan(tables, base, bits, step.cursor)))
        }
        Outcome::Released => {
            regions.used = step.used;
            regions::leave(regions, rows, link, region);
            Ok(Step::Done)
        }
        _ => {
            rows[regions::index(link)] = region;
            Ok(Step::Again)
        }
    }
}

/// The write phase of an operation that changes the VM head alone: its cursor, whose
/// plan is the first.
fn start(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    cursor: Cursor,
    point: FaultPoint,
) -> Result<Step, Error> {
    let written = write(objects, buffer, audit, process.slot, HEAD, point);
    kept(written, buffer)?;
    regions.cursor = cursor;
    Ok(given(plan(tables, base, bits, cursor)))
}

/// The links of a write set of the VM head alone.
pub(super) const HEAD: [u32; 4] = [NO_ROW; 4];

/// The links of the items of a write set that writes the VM head and the row of the
/// link, with its neighbours when its region has completed.
pub(super) fn links_of(link: u32, region: Row, outcome: Outcome) -> [u32; 4] {
    match outcome {
        Outcome::Released => [NO_ROW, link, region.previous, region.next],
        _ => [NO_ROW, link, link, link],
    }
}

/// The result of a part of an entry up to its write-back, whose error discards the
/// buffer with every item in it.
pub(super) fn kept<T>(result: Result<T, Error>, buffer: &mut WriteSet) -> Result<T, Error> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => {
            buffer.discard();
            Err(error)
        }
    }
}

/// The step of an operation after its write-back: an error is a step as well.
fn given(step: Result<Step, Error>) -> Step {
    match step {
        Ok(step) => step,
        Err(error) => Step::Failed(error),
    }
}

/// Stages the items of the four links in the table of the process slot: the VM head
/// for [`NO_ROW`], also in the place of a neighbour that a row does not have. The
/// buffer holds an item that is named twice once.
pub(super) fn stage(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
    links: [u32; 4],
) -> Result<(), Error> {
    carried(buffer.stage(objects, key(slot, links[0])))?;
    carried(buffer.stage(objects, key(slot, links[1])))?;
    carried(buffer.stage(objects, key(slot, links[2])))?;
    carried(buffer.stage(objects, key(slot, links[3])))
}

/// Stages the items of the four links and writes the buffer back, at `point`.
pub(super) fn write(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    slot: u32,
    links: [u32; 4],
    point: FaultPoint,
) -> Result<(), Error> {
    stage(objects, buffer, slot, links)?;
    carried(buffer.commit(objects, audit, point))
}

/// The write set of a commit, 3 items: the VM head, the row of the link and the process
/// slot, whose quota record it charges with the pages.
fn write_charge(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    slot: u32,
    link: u32,
    pages: u64,
    point: FaultPoint,
) -> Result<(), Error> {
    let mut record = staged_record(objects, buffer, slot)?;
    carried(record.charge(QuotaItem::CommittedPages, pages, AllocClass::Ordinary))?;
    carried(buffer.set_record(record_key(slot), record))?;
    write(
        objects,
        buffer,
        audit,
        slot,
        [NO_ROW, link, link, link],
        point,
    )
}

/// The key of the process slot, whose copy holds the quota record of its process.
pub(super) fn record_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Objects::Process, slot)
}

/// Stages the process slot and gives the quota record in its copy.
pub(super) fn staged_record(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
) -> Result<QuotaRecord, Error> {
    let key = record_key(slot);
    carried(buffer.stage(objects, key))?;
    match buffer.record(key) {
        Some(record) => Ok(record),
        None => Err(Error::InvalidState),
    }
}

/// The plan in flight of the cursor. A map of a page records the tables that it takes
/// in the set at once. The checks and the acknowledgement of the plan before exclude
/// every error, that of an empty cursor included, in the tables of the process with its
/// `base` and `bits`.
pub(super) fn plan(
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    cursor: Cursor,
) -> Result<Step, Error> {
    match cursor {
        Cursor::None => Err(Error::InvalidState),
        Cursor::Commit { work } => map(tables, base, bits, work, Kind::UserReadWrite),
        Cursor::Decommit { work, zeroing } => unmap_or_zero(tables, base, bits, work, zeroing),
        Cursor::Mprotect {
            work,
            kind,
            mapping,
        } => {
            if mapping {
                map(tables, base, bits, work, kind)
            } else {
                unmap(tables, base, bits, work)
            }
        }
        Cursor::Release { work, zeroing } => unmap_or_zero(tables, base, bits, work, zeroing),
        Cursor::Revoke { frame, .. } => Ok(zero(frame)),
    }
}

/// The plan of a page whose frame returns to the pool: its unmap, and then the zeroing
/// of the frame.
fn unmap_or_zero(
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    work: Work,
    zeroing: bool,
) -> Result<Step, Error> {
    if zeroing {
        Ok(zero(work.frame))
    } else {
        unmap(tables, base, bits, work)
    }
}

/// The plan that zeroes the frame.
fn zero(frame: u64) -> Step {
    Step::Frame(FramePlan::Zero { frame })
}

/// The plan that maps the page in flight to its frame.
fn map(
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    work: Work,
    kind: Kind,
) -> Result<Step, Error> {
    match tables.map_page(address_of(work), work.frame, kind, base, bits) {
        Ok(plan) => Ok(Step::Write(plan)),
        Err(_) => Err(Error::InvalidState),
    }
}

/// The plan that unmaps the page in flight, whose frame the cursor holds already.
fn unmap(
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    work: Work,
) -> Result<Step, Error> {
    match tables.unmap_page(address_of(work), base, bits) {
        Ok((plan, _)) => Ok(Step::Write(plan)),
        Err(_) => Err(Error::InvalidState),
    }
}

/// The address of the page in flight, the one before the next.
fn address_of(work: Work) -> u64 {
    (work.next - 1) * PAGE_SIZE
}
