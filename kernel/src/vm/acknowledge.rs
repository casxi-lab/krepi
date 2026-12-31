//! The continuation of an operation after each of its plans, with the return of a
//! zeroed frame, and the steps of the revocation of a process that has ended.
//!
//! Feature: krepi.kernel.private-memory
//!
//! One function works out the next cursor from the one before and the pages that are
//! left, and the plan is that of the next cursor. The plan is made before the
//! write-back, once every item is staged, since it is the last step that can fail.

use super::checks::{self, Outcome, carried, find, outcome_of, used_after};
use super::operations::{HEAD, kept, links_of, plan, record_key, stage, staged_record, write};
use super::pool::{COMMITTED, LOADED};
use super::regions::{self, NO_ROW, in_flight};
use super::{Cursor, Error, FramePlan, Pool, RELEASE_BATCH, ROW_WORDS, Regions, Row, Step, Work};
use crate::objects::{AllocClass, Audit, FaultPoint, ObjectRef, ObjectTable, QuotaItem, WriteSet};
use crate::page_tables::{KERNEL_TABLES, Tables};

/// A frame that returns to the pool.
#[derive(Clone, Copy)]
struct Returned {
    /// Its physical address.
    frame: u64,
    /// The item that its page is credited to.
    item: QuotaItem,
}

/// What an `acknowledge` writes.
#[derive(Clone, Copy)]
struct Settled {
    /// The cursor after it, whose plan is next, or none.
    cursor: Cursor,
    /// The frame whose zeroing was in flight.
    returned: Option<Returned>,
    /// The link of the row whose count falls with that frame, or [`NO_ROW`].
    link: u32,
    /// That row with the lower count.
    region: Row,
    /// The set of the rows in use, without that row once the region has completed.
    used: [u64; ROW_WORDS],
    /// How the operation goes on.
    outcome: Outcome,
}

/// The body of [`super::acknowledge`].
pub(super) fn acknowledge(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    rows: &mut [Row],
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
) -> Result<Step, Error> {
    let checked = check(objects, regions, rows, tables, base, bits, pool, process);
    let settled = kept(checked, buffer)?;
    let slot = process.slot;
    let written = write_settled(objects, tables, base, bits, buffer, audit, slot, settled);
    let step = kept(written, buffer)?;
    regions.cursor = settled.cursor;
    regions.used = settled.used;
    write_row(regions, rows, settled.link, settled.region, settled.outcome);
    return_frame(pool, slot, settled.returned);
    Ok(step)
}

/// The body of [`super::revoke_step`].
pub(super) fn revoke_step(
    objects: &mut ObjectTable<'_>,
    regions: &mut Regions,
    pool: &mut Pool<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
) -> Result<Step, Error> {
    let checked = check_revocation(objects, regions, pool, process);
    let first = kept(checked, buffer)?;
    let written = write(objects, buffer, audit, process.slot, HEAD, FaultPoint::NONE);
    kept(written, buffer)?;
    match first {
        Some(frame) => {
            regions.cursor = Cursor::Revoke {
                frame,
                left: RELEASE_BATCH,
            };
            Ok(Step::Frame(FramePlan::Zero { frame }))
        }
        None => {
            *regions = Regions::new();
            Ok(Step::Done)
        }
    }
}

/// The checks of `acknowledge`: the reference, that a plan is in flight, and what
/// follows it.
fn check(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    rows: &[Row],
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    process: ObjectRef,
) -> Result<Settled, Error> {
    checks::record_of(objects, process)?;
    let executed = regions.cursor;
    let cursor = following(tables, base, bits, pool, executed)?;
    let (link, frame) = zeroed(executed);
    let returned = returned(pool, frame)?;
    let region = with_page_less(rows, link);
    let outcome = ending(executed, cursor, region);
    Ok(Settled {
        cursor,
        returned,
        link,
        region,
        used: used_after(regions.used, link, outcome),
        outcome,
    })
}

/// The cursor after the plan of `executed`, or none after the last plan of an operation
/// or of a step.
fn following(
    tables: &Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    pool: &mut Pool<'_>,
    executed: Cursor,
) -> Result<Cursor, Error> {
    match executed {
        Cursor::None => Err(Error::InvalidState),
        Cursor::Commit { work } => after_map(pool, work),
        Cursor::Decommit { work, zeroing } => {
            if !zeroing {
                return Ok(Cursor::Decommit {
                    work,
                    zeroing: true,
                });
            }
            match find(tables, base, bits, work, None) {
                Some(work) => Ok(Cursor::Decommit {
                    work,
                    zeroing: false,
                }),
                None => Ok(Cursor::None),
            }
        }
        Cursor::Mprotect {
            work,
            kind,
            mapping,
        } => {
            if !mapping {
                return Ok(Cursor::Mprotect {
                    work,
                    kind,
                    mapping: true,
                });
            }
            match find(tables, base, bits, work, Some(kind)) {
                Some(work) => Ok(Cursor::Mprotect {
                    work,
                    kind,
                    mapping: false,
                }),
                None => Ok(Cursor::None),
            }
        }
        Cursor::Release { work, zeroing } => {
            if !zeroing {
                return Ok(Cursor::Release {
                    work,
                    zeroing: true,
                });
            }
            match find(tables, base, bits, work, None) {
                Some(work) => Ok(Cursor::Release {
                    work,
                    zeroing: false,
                }),
                None => Ok(Cursor::None),
            }
        }
        Cursor::Revoke { frame, left } => Ok(after_zeroing(pool, frame, left)),
    }
}

/// The cursor of a commit after the map of a page: the next page with the frame that
/// joined the chain after that of the page, so towards the head.
fn after_map(pool: &mut Pool<'_>, work: Work) -> Result<Cursor, Error> {
    if work.next >= work.stop {
        return Ok(Cursor::None);
    }
    match pool.previous(work.frame) {
        Some(frame) => Ok(Cursor::Commit {
            work: Work {
                next: work.next + 1,
                frame,
                ..work
            },
        }),
        None => Err(Error::InvalidState),
    }
}

/// The cursor of a revocation after the zeroing of `frame`, the first of its chain: the
/// frame after it, unless the step has returned its frames or the chain is empty.
fn after_zeroing(pool: &mut Pool<'_>, frame: u64, left: u64) -> Cursor {
    match pool.next(frame) {
        Some(frame) => {
            if left > 1 {
                Cursor::Revoke {
                    frame,
                    left: left - 1,
                }
            } else {
                Cursor::None
            }
        }
        None => Cursor::None,
    }
}

/// The frame that the plan of the cursor has zeroed, or none, with the link of the row
/// that counts it, or [`NO_ROW`] for a revocation, which lowers no count.
fn zeroed(executed: Cursor) -> (u32, Option<u64>) {
    match executed {
        Cursor::Decommit { work, zeroing } => zeroed_page(work, zeroing),
        Cursor::Release { work, zeroing } => zeroed_page(work, zeroing),
        Cursor::Revoke { frame, .. } => (NO_ROW, Some(frame)),
        _ => (NO_ROW, None),
    }
}

/// The part of [`zeroed`] for a page of a region.
fn zeroed_page(work: Work, zeroing: bool) -> (u32, Option<u64>) {
    if zeroing {
        (work.row, Some(work.frame))
    } else {
        (NO_ROW, None)
    }
}

/// The return of the frame, if any, with the item of its kind. The frame is one that a
/// process holds.
fn returned(pool: &mut Pool<'_>, frame: Option<u64>) -> Result<Option<Returned>, Error> {
    let frame = match frame {
        Some(frame) => frame,
        None => return Ok(None),
    };
    let kind = pool.kind(frame);
    if kind == COMMITTED {
        let item = QuotaItem::CommittedPages;
        Ok(Some(Returned { frame, item }))
    } else if kind == LOADED {
        let item = QuotaItem::LoadedPages;
        Ok(Some(Returned { frame, item }))
    } else {
        Err(Error::InvalidState)
    }
}

/// The row of the link with one page less in its count, or an empty one for [`NO_ROW`].
/// A region counts the frame that returns, so the count is not 0.
fn with_page_less(rows: &[Row], link: u32) -> Row {
    if link == NO_ROW {
        return Row::EMPTY;
    }
    let row = rows[regions::index(link)];
    Row {
        count: row.count - 1,
        ..row
    }
}

/// How the operation of `executed` goes on with the cursor `cursor`, for a release with
/// its row `region`. A step of a revocation never completes it: the next call finds the
/// chain empty.
fn ending(executed: Cursor, cursor: Cursor, region: Row) -> Outcome {
    match executed {
        Cursor::Release { .. } => outcome_of(cursor, region),
        Cursor::Revoke { .. } => planned_or(cursor, Outcome::Stopped),
        _ => planned_or(cursor, Outcome::Done),
    }
}

/// A plan in flight, or `outcome` without one.
fn planned_or(cursor: Cursor, outcome: Outcome) -> Outcome {
    if in_flight(cursor) {
        Outcome::Planned
    } else {
        outcome
    }
}

/// The write set of an `acknowledge`, at most 5 items: the VM head; with a frame that
/// returns, the process slot, whose quota record it credits, and the row of its region;
/// and the neighbours of a region that has completed. It gives the next step, whose plan
/// it makes once every item is staged.
fn write_settled(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    slot: u32,
    settled: Settled,
) -> Result<Step, Error> {
    let links = links_of(settled.link, settled.region, settled.outcome);
    stage(objects, buffer, slot, links)?;
    credit(objects, buffer, slot, settled.returned)?;
    let step = step_of(tables, base, bits, settled.cursor, settled.outcome)?;
    carried(buffer.commit(objects, audit, FaultPoint::NONE))?;
    Ok(step)
}

/// Credits the page of the frame that returns to the process of the slot, in its copy.
fn credit(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
    returned: Option<Returned>,
) -> Result<(), Error> {
    let item = match returned {
        Some(returned) => returned.item,
        None => return Ok(()),
    };
    let mut record = staged_record(objects, buffer, slot)?;
    carried(record.credit(item, 1, AllocClass::Ordinary))?;
    carried(buffer.set_record(record_key(slot), record))
}

/// The step of the outcome, with the plan of the cursor.
fn step_of(
    tables: &mut Tables<KERNEL_TABLES, false>,
    base: u64,
    bits: u8,
    cursor: Cursor,
    outcome: Outcome,
) -> Result<Step, Error> {
    match outcome {
        Outcome::Planned => plan(tables, base, bits, cursor),
        Outcome::Stopped => Ok(Step::Again),
        Outcome::Done => Ok(Step::Done),
        Outcome::Released => Ok(Step::Done),
    }
}

/// Writes the row of the link, or takes it from the table when its region has
/// completed; nothing for [`NO_ROW`].
fn write_row(regions: &mut Regions, rows: &mut [Row], link: u32, region: Row, outcome: Outcome) {
    if link == NO_ROW {
        return;
    }
    match outcome {
        Outcome::Released => regions::leave(regions, rows, link, region),
        _ => rows[regions::index(link)] = region,
    }
}

/// Moves the frame that returns, if any, from the chain of the process slot to the free
/// stack.
fn return_frame(pool: &mut Pool<'_>, slot: u32, returned: Option<Returned>) {
    match returned {
        Some(returned) => pool.give_back(slot, returned.frame),
        None => {}
    }
}

/// The checks of `revoke_step`: the reference and that no plan is in flight. It gives the
/// first frame of the chain of the process, or none.
fn check_revocation(
    objects: &mut ObjectTable<'_>,
    regions: &Regions,
    pool: &mut Pool<'_>,
    process: ObjectRef,
) -> Result<Option<u64>, Error> {
    checks::record_of(objects, process)?;
    checks::idle(regions.cursor)?;
    Ok(pool.head(process.slot))
}
