//! The plans of the lower tables of a new process: the copy of the lower
//! kernel set, and the round trip that maps the pages of the root one by one.
//!
//! Feature: krepi.kernel.root
//!
//! A plan of the page tables takes effect in the record of the set when it is
//! made, so `acknowledge` stages the process slot for the next cursor first,
//! then makes the plan, which is the last step that can fail, and writes the
//! cursor after the write-back.

use super::staging::{self, Cursor};
use super::{Buffers, CreationError, PAGE_SIZE, Segments, Step};
use crate::SlotTables;
use crate::address_space::{Access, PageSource, ROOT_STACK_TOP, TablePool};
use crate::capabilities;
use crate::objects::{
    FaultPoint, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool, WriteKey, WriteSet,
};
use crate::page_tables::{Kind, WritePlan};

/// A page of the root to map.
pub(super) struct Page {
    /// The virtual address.
    address: u64,
    /// The physical address.
    physical: u64,
    /// The kind of the leaf.
    kind: Kind,
}

/// The physical base of the segment of the process slot, when the slice of
/// `segments` segments holds it; otherwise `InvalidState`.
pub(super) fn segment(tables: TablePool, segments: usize, slot: u32) -> Result<u64, CreationError> {
    if slot as usize >= segments {
        return Err(CreationError::InvalidState);
    }
    match tables.segment(slot) {
        Some(base) => Ok(base),
        None => Err(CreationError::InvalidState),
    }
}

/// The result of an entry of the objects component, with its error as one of
/// this module.
pub(super) fn carried(result: Result<(), ObjectError>) -> Result<(), CreationError> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// The error of the first of two results, or that of the second.
pub(super) fn both(
    first: Result<(), CreationError>,
    second: Result<(), CreationError>,
) -> Result<(), CreationError> {
    first?;
    second
}

/// Stages the item of the key.
pub(super) fn stage(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    key: WriteKey,
) -> Result<(), CreationError> {
    carried(buffer.stage(objects, key))
}

/// Writes the buffer back, at `point`, and then the changed counts.
pub(super) fn write_back(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    buffers: &mut Buffers,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let audit = &mut buffers.audit;
    carried(buffers.buffer.commit(objects, audit, point))?;
    capabilities.write_counts(objects);
    Ok(())
}

/// The first plan of the lower tables of the process slot: the copy of the
/// lower kernel set into its segment, whose physical base is `base`. The plan
/// borrows the segment and the lower kernel set.
pub(super) fn clone_kernel(
    segments: Segments<'_>,
    slot: u32,
    base: u64,
) -> Result<Step<'_>, CreationError> {
    let index = slot as usize;
    if index >= segments.segments.len() {
        return Err(CreationError::InvalidState);
    }
    let set = &mut segments.segments[index].tables;
    let (kernel, kernel_base, bits) = (segments.kernel, segments.kernel_base, segments.bits);
    match set.clone_kernel_from(kernel, kernel_base, base, bits) {
        Ok(plan) => Ok(Step::CloneKernel(plan)),
        Err(error) => Err(CreationError::Table(error)),
    }
}

/// The body of [`super::acknowledge`]: the three checks, whose error is the
/// same, and then the mapping of the next page or the end.
pub(super) fn acknowledge<'s>(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    tables: TablePool,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    process: ObjectRef,
) -> Result<Step<'s>, CreationError> {
    match objects.resolve(process, ObjectKind::Process) {
        Ok(_) => {}
        Err(_) => return Err(CreationError::InvalidState),
    }
    let slot = process.slot;
    let cursor = match staging::cursor_at(slots, slot) {
        Some(cursor) => cursor,
        None => return Err(CreationError::InvalidState),
    };
    let base = segment(tables, segments.segments.len(), slot)?;
    match next_page(cursor) {
        Some((page, next)) => {
            match map(
                objects,
                capabilities,
                slots,
                buffers,
                segments,
                slot,
                base,
                page,
                next,
            ) {
                Ok(plan) => Ok(Step::MapPage(plan)),
                Err(error) => Err(refused(buffers, error)),
            }
        }
        None => {
            let (thread, entry) = (cursor.thread.slot, cursor.plan.entry());
            match finish(objects, capabilities, slots, buffers, slot, thread, entry) {
                Ok(()) => Ok(Step::Complete),
                Err(error) => Err(refused(buffers, error)),
            }
        }
    }
}

/// Discards the write set in progress, whose call gives the error. An
/// `acknowledge` and a `spawn_segment` change no count and no copy of the
/// ledger or of the run queues, so the buffer is all that they discard.
pub(super) fn refused(buffers: &mut Buffers, error: CreationError) -> CreationError {
    buffers.buffer.discard();
    error
}

/// The page at the cursor with the cursor after it, or none after the last
/// page of the plan. Each mapping of a root plan has at least one page, and
/// `RootBoot::new` has checked that the physical address of every page fits 64
/// bits.
pub(super) fn next_page(cursor: Cursor) -> Option<(Page, Cursor)> {
    let mappings = cursor.plan.mappings();
    if cursor.mapping >= mappings.len() {
        return None;
    }
    let mapping = mappings[cursor.mapping];
    let physical = match mapping.source {
        PageSource::Bundle(offset) => cursor.bundle_base + offset + PAGE_SIZE * cursor.page,
        PageSource::Private(first) => cursor.private_base + PAGE_SIZE * (first + cursor.page),
    };
    let mut next = cursor;
    if cursor.page + 1 < mapping.pages {
        next.page = cursor.page + 1;
    } else {
        next.mapping = cursor.mapping + 1;
        next.page = 0;
    }
    let page = Page {
        address: mapping.address + PAGE_SIZE * cursor.page,
        physical,
        kind: kind_of(mapping.access),
    };
    Some((page, next))
}

/// The kind of the leaf of an access.
fn kind_of(access: Access) -> Kind {
    match access {
        Access::ReadExecute => Kind::UserReadExecute,
        Access::ReadOnly => Kind::UserReadOnly,
        Access::ReadWrite => Kind::UserReadWrite,
    }
}

/// Maps the page in the segment of the process slot, whose physical base is
/// `base`, writes the cursor `next` after it and gives the plan.
fn map(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    slot: u32,
    base: u64,
    page: Page,
    next: Cursor,
) -> Result<WritePlan, CreationError> {
    let plan = stage_page(objects, &mut buffers.buffer, segments, slot, base, page)?;
    write_back(objects, capabilities, buffers, FaultPoint::NONE)?;
    staging::set_cursor(slots, slot, next);
    Ok(plan)
}

/// The write set of a page, 1 item: the process slot, for the cursor after the
/// page, which the caller writes after the write-back; and then the plan of
/// the page.
pub(super) fn stage_page(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    segments: Segments<'_>,
    slot: u32,
    base: u64,
    page: Page,
) -> Result<WritePlan, CreationError> {
    let staged = stage(objects, buffer, WriteKey::Slot(Pool::Process, slot));
    plan_page(staged, segments, slot, base, page)
}

/// The plan of the page in the segment of the process slot, once its write set
/// is staged: the plan takes effect in the record of the set, so none is made
/// after the error `staged`. A refusal changes nothing in the set.
fn plan_page(
    staged: Result<(), CreationError>,
    segments: Segments<'_>,
    slot: u32,
    base: u64,
    page: Page,
) -> Result<WritePlan, CreationError> {
    staged?;
    let set = &mut segments.segments[slot as usize].tables;
    match set.map_page(page.address, page.physical, page.kind, base, segments.bits) {
        Ok(plan) => Ok(plan),
        Err(error) => Err(CreationError::Table(error)),
    }
}

/// Ends the boot of the root: writes the initial context of the thread slot,
/// whose thread starts at `entry` with the stack top [`ROOT_STACK_TOP`], and
/// empties the staging record of the process slot.
fn finish(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    slot: u32,
    thread: u32,
    entry: u64,
) -> Result<(), CreationError> {
    stage_end(objects, &mut buffers.buffer, slot, thread)?;
    write_back(objects, capabilities, buffers, FaultPoint::NONE)?;
    staging::set_context(slots, thread, entry, ROOT_STACK_TOP);
    staging::clear(slots, slot);
    Ok(())
}

/// The write set of the end, 2 items: the process slot, whose staging record
/// is emptied, and the thread slot, which gets its context, both after the
/// write-back.
pub(super) fn stage_end(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    process: u32,
    thread: u32,
) -> Result<(), CreationError> {
    let first = stage(objects, buffer, WriteKey::Slot(Pool::Process, process));
    let second = stage(objects, buffer, WriteKey::Slot(Pool::Thread, thread));
    both(first, second)
}
