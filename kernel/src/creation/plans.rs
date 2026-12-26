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
use crate::KernelRoot;
use crate::address_space::{Access, PageSource, ROOT_STACK_TOP, TablePool};
use crate::objects::{FaultPoint, ObjectError, ObjectKind, ObjectRef, Pool, WriteKey, WriteSet};
use crate::page_tables::{Kind, WritePlan};

/// A page of the root to map, with the cursor after it.
pub(super) struct Page {
    /// The virtual address.
    address: u64,
    /// The physical address.
    physical: u64,
    /// The kind of the leaf.
    kind: Kind,
    /// The cursor at the page after this one.
    next: Cursor,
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

/// Stages the item of the key.
pub(super) fn stage(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    key: WriteKey,
) -> Result<(), CreationError> {
    carried(buffer.stage(&root.objects, key))
}

/// Writes the buffer back, at `point`, and then the changed counts.
pub(super) fn write_back(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let audit = &mut buffers.audit;
    carried(buffers.buffer.commit(&mut root.objects, audit, point))?;
    root.capabilities.write_counts(&mut root.objects);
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
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    process: ObjectRef,
) -> Result<Step<'s>, CreationError> {
    match root.objects.resolve(process, ObjectKind::Process) {
        Ok(_) => {}
        Err(_) => return Err(CreationError::InvalidState),
    }
    let slot = process.slot;
    let cursor = match staging::cursor_at(root.slots, slot) {
        Some(cursor) => cursor,
        None => return Err(CreationError::InvalidState),
    };
    let base = segment(root.tables, segments.segments.len(), slot)?;
    match next_page(cursor) {
        Some(page) => match map(root, buffers, segments, slot, base, page) {
            Ok(plan) => Ok(Step::MapPage(plan)),
            Err(error) => Err(refused(buffers, error)),
        },
        None => match finish(root, buffers, slot, cursor) {
            Ok(()) => Ok(Step::Complete),
            Err(error) => Err(refused(buffers, error)),
        },
    }
}

/// Discards the write set in progress, whose call gives the error. An
/// `acknowledge` changes no count and no copy of the ledger or of the run
/// queues, so the buffer is all that it discards.
fn refused(buffers: &mut Buffers, error: CreationError) -> CreationError {
    buffers.buffer.discard();
    error
}

/// The page at the cursor, or none after the last page of the plan. Each
/// mapping of a root plan has at least one page, and `RootBoot::new` has
/// checked that the physical address of every page fits 64 bits.
pub(super) fn next_page(cursor: Cursor) -> Option<Page> {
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
    Some(Page {
        address: mapping.address + PAGE_SIZE * cursor.page,
        physical,
        kind: kind_of(mapping.access),
        next,
    })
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
/// `base`, writes the cursor after it and gives the plan.
fn map(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    slot: u32,
    base: u64,
    page: Page,
) -> Result<WritePlan, CreationError> {
    let next = page.next;
    let plan = stage_page(root, &mut buffers.buffer, segments, slot, base, page)?;
    write_back(root, buffers, FaultPoint::NONE)?;
    staging::set_cursor(root.slots, slot, next);
    Ok(plan)
}

/// The write set of a page, 1 item: the process slot, for the cursor after the
/// page, which the caller writes after the write-back. Then it makes the plan
/// of the page, whose refusal changes nothing in the set.
pub(super) fn stage_page(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    segments: Segments<'_>,
    slot: u32,
    base: u64,
    page: Page,
) -> Result<WritePlan, CreationError> {
    stage(root, buffer, WriteKey::Slot(Pool::Process, slot))?;
    let set = &mut segments.segments[slot as usize].tables;
    match set.map_page(page.address, page.physical, page.kind, base, segments.bits) {
        Ok(plan) => Ok(plan),
        Err(error) => Err(CreationError::Table(error)),
    }
}

/// Ends the boot of the root: writes the initial context of its thread, whose
/// stack ends at [`ROOT_STACK_TOP`], and empties the staging record of the
/// process slot.
fn finish(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    slot: u32,
    cursor: Cursor,
) -> Result<(), CreationError> {
    let thread = cursor.thread.slot;
    stage_end(root, &mut buffers.buffer, slot, thread)?;
    write_back(root, buffers, FaultPoint::NONE)?;
    staging::set_context(root.slots, thread, cursor.plan.entry(), ROOT_STACK_TOP);
    staging::clear(root.slots, slot);
    Ok(())
}

/// The write set of the end, 2 items: the process slot, whose staging record
/// is emptied, and the thread slot, which gets its context, both after the
/// write-back.
pub(super) fn stage_end(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    process: u32,
    thread: u32,
) -> Result<(), CreationError> {
    stage(root, buffer, WriteKey::Slot(Pool::Process, process))?;
    stage(root, buffer, WriteKey::Slot(Pool::Thread, thread))
}
