//! The plans of the lower tables of a new process: the copy of the lower
//! kernel set, and the round trip that fills and maps the pages of the root or of
//! a child one by one.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! No plan is stored: each acknowledgement works its own out from the cursor and
//! the root plan in it, or the plan of the image beside it. The frame of a private
//! page of a child is read from the chain of the child as the page before is mapped.
//!
//! A plan of the page tables takes effect in the record of the set when it is
//! made, so `acknowledge` stages the process slot for the next cursor first,
//! then makes the plan, which is the last step that can fail, and writes the
//! cursor after the write-back.

use super::staging::{self, Cursor};
use super::{Buffers, CreationError, PAGE_SIZE, Segments, Step};
use crate::address_space::{Access, PageSource, ROOT_STACK_TOP, TablePool};
use crate::loader::{IMAGE_BASE, Limits, Segment};
use crate::objects::{
    FaultPoint, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool, WriteKey, WriteSet,
};
use crate::page_tables::{Kind, WritePlan};
use crate::vm::{self, FramePlan};
use crate::{PROCESSES, SlotTables, capabilities};

/// The flags of an RX and of an RW segment of a plan, which else holds R segments.
const READ_EXECUTE: u64 = 5;
const READ_WRITE: u64 = 6;

/// What comes after the plan in flight of a creation.
enum Next {
    /// The mapping of the page, with the cursor after it.
    Map(Page, Cursor),
    /// The copy into the frame of a page, with the cursor after it.
    Copy(FramePlan, Cursor),
    /// The result, since the plan in flight is the last.
    End,
}

/// A page of a new process to map.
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

/// Writes the VM head of a new process, an empty one, into its slot.
pub(super) fn empty_regions(slots: &mut SlotTables, slot: u32) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.regions[index] = vm::Regions::new();
    }
}

/// The first plan of the lower tables of the process slot: the copy of the
/// lower kernel set into its segment, whose physical base is `base`. The plan
/// holds a reference to its source alone, the lower kernel set.
pub(super) fn clone_kernel(
    segments: Segments<'_>,
    slot: u32,
    base: u64,
) -> Result<Step<'_>, CreationError> {
    let ((kernel, kernel_base), bits) = (segments.kernel(), segments.bits());
    match segments.into_tables(slot) {
        Some(set) => match set.clone_kernel_from(kernel, kernel_base, base, bits) {
            Ok(plan) => Ok(Step::CloneKernel(plan, slot)),
            Err(error) => Err(CreationError::Table(error)),
        },
        None => Err(CreationError::InvalidState),
    }
}

/// The body of [`super::acknowledge`]: the three checks, whose error is the
/// same, and then the next plan or the end. The lower tables are those of the child
/// for a commit, whose cursor is in the record of its creator.
pub(super) fn acknowledge<'s>(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    tables: TablePool,
    limits: Limits,
    pool: &mut vm::Pool<'_>,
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
    let target = if cursor.is_commit() {
        cursor.child.slot
    } else {
        slot
    };
    let base = segment(tables, segments.len(), target)?;
    match next(pool, slots, limits, slot, cursor) {
        Next::Map(page, next) => {
            match map(
                objects,
                capabilities,
                slots,
                buffers,
                segments,
                slot,
                target,
                base,
                page,
                next,
            ) {
                Ok(plan) => Ok(Step::MapPage(plan, target)),
                Err(error) => Err(refused(buffers, error)),
            }
        }
        Next::Copy(plan, next) => match write_slot(objects, capabilities, buffers, slot) {
            Ok(()) => {
                staging::set_cursor(slots, slot, next);
                Ok(Step::CopyFrame(plan))
            }
            Err(error) => Err(refused(buffers, error)),
        },
        Next::End => match finish(objects, capabilities, slots, buffers, slot, limits, cursor) {
            Ok(step) => Ok(step),
            Err(error) => Err(refused(buffers, error)),
        },
    }
}

/// Discards the write set in progress, whose call gives the error. An
/// `acknowledge` and a staging call change no count and no copy of the
/// ledger or of the run queues, so the buffer is all that they discard.
pub(super) fn refused(buffers: &mut Buffers, error: CreationError) -> CreationError {
    buffers.buffer.discard();
    error
}

/// What comes at the cursor in the record of the process slot.
fn next(
    pool: &mut vm::Pool<'_>,
    slots: &SlotTables,
    limits: Limits,
    slot: u32,
    cursor: Cursor,
) -> Next {
    if !cursor.is_commit() {
        return match next_page(cursor) {
            Some((page, next)) => Next::Map(page, next),
            None => Next::End,
        };
    }
    let (image, segment) = staging::segment_at(slots, slot, cursor.mapping);
    match segment {
        Some(segment) => next_of_segment(pool, image, segment, cursor),
        None => next_of_stack(pool, limits, cursor),
    }
}

/// What comes in a segment of a child whose image is at the offset `image` of the
/// boot bundle. A page of an RX or R segment is the page of the bundle that holds
/// it. A page of an RW segment is the frame of the cursor, into which its bytes of
/// the file, if any, are copied first. The loading component has checked that the
/// segment has a page and that every sum here fits 64 bits.
fn next_of_segment(pool: &mut vm::Pool<'_>, image: u64, segment: Segment, cursor: Cursor) -> Next {
    let start = PAGE_SIZE * cursor.page;
    let source = image + segment.offset + start;
    let address = segment.address + start;
    let after = after_page(cursor, segment.memory_bytes / PAGE_SIZE);
    if segment.flags != READ_WRITE {
        let kind = if segment.flags == READ_EXECUTE {
            Kind::UserReadExecute
        } else {
            Kind::UserReadOnly
        };
        return Next::Map(page_at(address, cursor.bundle_base + source, kind), after);
    }
    let frame = cursor.frame;
    if !cursor.copied && start < segment.file_bytes {
        let left = segment.file_bytes - start;
        let bytes = if left < PAGE_SIZE { left } else { PAGE_SIZE };
        let plan = FramePlan::Copy {
            source,
            frame,
            bytes,
        };
        let mut next = cursor;
        next.copied = true;
        return Next::Copy(plan, next);
    }
    let page = page_at(address, frame, Kind::UserReadWrite);
    Next::Map(page, next_frame(pool, after))
}

/// What comes in the initial stack of a child, at the top of the image window, from
/// its lowest page on: the frame of the cursor, or the end after the top. The guard
/// below the stack has no plan.
fn next_of_stack(pool: &mut vm::Pool<'_>, limits: Limits, cursor: Cursor) -> Next {
    let pages = limits.image_stack_pages as u64;
    if cursor.page >= pages {
        return Next::End;
    }
    let address = window_top(limits) - PAGE_SIZE * (pages - cursor.page);
    let mut next = cursor;
    next.page = cursor.page + 1;
    let page = page_at(address, cursor.frame, Kind::UserReadWrite);
    Next::Map(page, next_frame(pool, next))
}

/// The end of the image window of every child, the top of its initial stack.
fn window_top(limits: Limits) -> u64 {
    IMAGE_BASE + PAGE_SIZE * limits.image_window_pages as u64
}

/// The page of these three.
fn page_at(address: u64, physical: u64, kind: Kind) -> Page {
    Page {
        address,
        physical,
        kind,
    }
}

/// The cursor, which has passed a private page, with the frame of the next one, that
/// after its own on the chain of the child, or 0 after the last. No copy into it has
/// been given.
fn next_frame(pool: &mut vm::Pool<'_>, cursor: Cursor) -> Cursor {
    let mut next = cursor;
    next.copied = false;
    next.frame = match pool.next(cursor.frame) {
        Some(frame) => frame,
        None => 0,
    };
    next
}

/// The cursor after the page of its mapping, which has `pages` pages: the next page,
/// or the first of the next mapping.
fn after_page(cursor: Cursor, pages: u64) -> Cursor {
    let mut next = cursor;
    if cursor.page + 1 < pages {
        next.page = cursor.page + 1;
    } else {
        next.mapping = cursor.mapping + 1;
        next.page = 0;
    }
    next
}

/// The page at the cursor of the boot of the root with the cursor after it, or none
/// after the last page of the plan. Each mapping of a root plan has at least one
/// page, and `RootBoot::new` has checked that the physical address of every page
/// fits 64 bits.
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
    let page = Page {
        address: mapping.address + PAGE_SIZE * cursor.page,
        physical,
        kind: kind_of(mapping.access),
    };
    Some((page, after_page(cursor, mapping.pages)))
}

/// The kind of the leaf of an access.
fn kind_of(access: Access) -> Kind {
    match access {
        Access::ReadExecute => Kind::UserReadExecute,
        Access::ReadOnly => Kind::UserReadOnly,
        Access::ReadWrite => Kind::UserReadWrite,
    }
}

/// Maps the page in the segment of the process slot `target`, whose physical base is
/// `base`, writes the cursor `next` after it into the record of the process slot
/// `slot` and gives the plan.
fn map(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    slot: u32,
    target: u32,
    base: u64,
    page: Page,
    next: Cursor,
) -> Result<WritePlan, CreationError> {
    let buffer = &mut buffers.buffer;
    let plan = stage_page(objects, buffer, segments, slot, target, base, page)?;
    write_back(objects, capabilities, buffers, FaultPoint::NONE)?;
    staging::set_cursor(slots, slot, next);
    Ok(plan)
}

/// Writes back a write set of 1 item, the process slot, for a cursor without a plan
/// of the tables, which the caller writes after it.
pub(super) fn write_slot(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    buffers: &mut Buffers,
    slot: u32,
) -> Result<(), CreationError> {
    let key = WriteKey::Slot(Pool::Process, slot);
    stage(objects, &mut buffers.buffer, key)?;
    write_back(objects, capabilities, buffers, FaultPoint::NONE)
}

/// The write set of a page, 1 item: the process slot `slot`, for the cursor after
/// the page, which the caller writes after the write-back; and then the plan of
/// the page in the segment of the process slot `target`.
pub(super) fn stage_page(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    segments: Segments<'_>,
    slot: u32,
    target: u32,
    base: u64,
    page: Page,
) -> Result<WritePlan, CreationError> {
    let staged = stage(objects, buffer, WriteKey::Slot(Pool::Process, slot));
    plan_page(staged, segments, target, base, page)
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
    let bits = segments.bits();
    match segments.into_tables(slot) {
        Some(set) => match set.map_page(page.address, page.physical, page.kind, base, bits) {
            Ok(plan) => Ok(plan),
            Err(error) => Err(CreationError::Table(error)),
        },
        None => Err(CreationError::InvalidState),
    }
}

/// Ends the creation of the cursor: writes the initial context of its thread, which
/// starts at its entry with the top of its stack, empties the staging record of the
/// process slot and gives the result.
fn finish<'s>(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    slot: u32,
    limits: Limits,
    cursor: Cursor,
) -> Result<Step<'s>, CreationError> {
    let thread = cursor.thread.slot;
    stage_end(objects, &mut buffers.buffer, slot, thread)?;
    write_back(objects, capabilities, buffers, FaultPoint::NONE)?;
    staging::clear(slots, slot);
    if cursor.is_commit() {
        staging::set_context(slots, thread, cursor.entry, window_top(limits));
        Ok(Step::Created(cursor.handles))
    } else {
        staging::set_context(slots, thread, cursor.plan.entry(), ROOT_STACK_TOP);
        Ok(Step::Complete)
    }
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
