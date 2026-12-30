//! The staging of a child: its begin, its grants and its abort. The staging of a
//! segment is in the module `segments`.
//!
//! Feature: krepi.kernel.creation
//!
//! A staging record is no part of the copy of its slot, so what a call stages is
//! kept beside the buffer and written after the write-back: a write set that
//! fails leaves the record as it was.

use super::staging::{self, Grants, Request};
use super::{Buffers, CreationError, Images, PROCESS_SLOT, THREAD_SLOT, checks, plans};
use crate::SlotTables;
use crate::address_space::EntryKind;
use crate::capabilities::{self, CapabilityError, Handle, Rights};
use crate::loader::Plan;
use crate::objects::{
    Capacities, FaultPoint, Limits, ObjectKind, ObjectRef, ObjectTable, Pool, QuotaItem,
    QuotaRecord, WriteKey,
};

/// The bits of a mask of rights, 0 to 4.
const RIGHTS: u64 = 0b1_1111;

/// The bits of a mask of rights to a thread, 0 to 3.
const THREAD_RIGHTS: u64 = 0b1111;

/// The body of [`super::spawn_begin`] on the parts of the root, whose write set
/// has the fault-injection point `point`.
pub(super) fn begin(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    capabilities: &capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    images: Images<'_>,
    caller: ObjectRef,
    create: Handle,
    slots_and_masks: u64,
    page_shares: u64,
    object_shares: u64,
    image: u64,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let request = check_form(capacities, slots_and_masks, page_shares, object_shares)?;
    let plan = check_begin(
        objects,
        capabilities,
        slots,
        buffers,
        caller,
        create,
        request,
        image_plan(images, image),
    )?;
    write(objects, buffers, caller.slot, point)?;
    staging::begin(slots, caller.slot, request, plan);
    Ok(())
}

/// The checks of the form of the three packed registers of `spawn_begin`: it
/// gives their fields. No call fails at those of the fixed slots: in a table of
/// one slot an earlier check refuses the two slots, and a larger one has both
/// fixed slots.
fn check_form(
    capacities: Capacities,
    slots_and_masks: u64,
    page_shares: u64,
    object_shares: u64,
) -> Result<Request, CreationError> {
    if slots_and_masks >> 42 != 0 || object_shares >> 63 != 0 {
        return Err(CreationError::ReservedBits);
    }
    let request = Request {
        process_slot: slots_and_masks & 0xffff,
        thread_slot: (slots_and_masks >> 16) & 0xffff,
        process_mask: (slots_and_masks >> 32) & RIGHTS,
        thread_mask: (slots_and_masks >> 37) & RIGHTS,
        shares: Limits {
            child_processes: object_shares & 0x1f_ffff,
            endpoints: (object_shares >> 21) & 0x1f_ffff,
            notifications: (object_shares >> 42) & 0x1f_ffff,
            committed_pages: page_shares & 0xffff_ffff,
            loaded_pages: page_shares >> 32,
        },
    };
    checks::in_table(request.process_slot, capacities)?;
    checks::in_table(request.thread_slot, capacities)?;
    if request.process_slot == request.thread_slot {
        return Err(CreationError::SameSlot);
    }
    if request.thread_mask > THREAD_RIGHTS {
        return Err(CreationError::Capability(CapabilityError::InvalidRights));
    }
    if request.process_mask != 0 {
        checks::in_table(PROCESS_SLOT, capacities)?;
    }
    if request.thread_mask != 0 {
        checks::in_table(THREAD_SLOT, capacities)?;
    }
    Ok(request)
}

/// The plan, without a segment, of the image at the index, or `NoImage` when the
/// index names no entry of the directory or one of another kind. The index is
/// compared in its 64 bits before a cast narrows it.
fn image_plan(images: Images<'_>, image: u64) -> Result<Plan, CreationError> {
    if image > u32::MAX as u64 {
        return Err(CreationError::NoImage);
    }
    match images.directory.entry(image as u32) {
        Some(entry) => match entry.kind {
            EntryKind::Image => Ok(Plan::new(image, entry.offset, entry.file_bytes)),
            _ => Err(CreationError::NoImage),
        },
        None => Err(CreationError::NoImage),
    }
}

/// The checks of `spawn_begin` after those of the form, which write nothing, with
/// the plan of the image or its error, which it gives in the place of its check.
fn check_begin(
    objects: &mut ObjectTable<'_>,
    capabilities: &capabilities::Tables,
    slots: &SlotTables,
    buffers: &Buffers,
    caller: ObjectRef,
    create: Handle,
    request: Request,
    plan: Result<Plan, CreationError>,
) -> Result<Plan, CreationError> {
    let create = capabilities.lookup(objects, caller, create, ObjectKind::Process, Rights::CREATE);
    let (create, plan) = checks::both(checks::found(create), plan)?;
    checks::own_process(caller, create)?;
    if !staging::is_empty(slots, caller.slot) {
        return Err(CreationError::Staged);
    }
    let buffer = &buffers.buffer;
    let (process, thread) = (request.process_slot, request.thread_slot);
    checks::checked(capabilities.check_slot(objects, buffer, caller, process))?;
    checks::checked(capabilities.check_slot(objects, buffer, caller, thread))?;
    let record = checks::record_of(objects.resolve(caller, ObjectKind::Process))?;
    check_shares(record, request.shares)?;
    Ok(plan)
}

/// The shares are within what the record has left, that of child processes with
/// 1 more for the child itself. A share of child processes has 21 bits, so the
/// sum fits.
pub(super) fn check_shares(record: QuotaRecord, shares: Limits) -> Result<(), CreationError> {
    let children = shares.child_processes + 1;
    plans::carried(record.check(QuotaItem::ChildProcesses, children))?;
    plans::carried(record.check(QuotaItem::Endpoints, shares.endpoints))?;
    plans::carried(record.check(QuotaItem::Notifications, shares.notifications))?;
    plans::carried(record.check(QuotaItem::CommittedPages, shares.committed_pages))?;
    plans::carried(record.check(QuotaItem::LoadedPages, shares.loaded_pages))
}

/// The body of [`super::spawn_grant`] on the parts of the root, whose write set
/// has the fault-injection point `point`.
pub(super) fn grant(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    capabilities: &capabilities::Tables,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    caller: ObjectRef,
    source: Handle,
    rights: u64,
    slot: u64,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let grants = check_grant(
        objects,
        capacities,
        capabilities,
        slots,
        buffers,
        caller,
        source,
        rights,
        slot,
    )?;
    write(objects, buffers, caller.slot, point)?;
    staging::set_grants(slots, caller.slot, grants);
    Ok(())
}

/// The checks of a grant, which write nothing: the staged grants with it.
fn check_grant(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    capabilities: &capabilities::Tables,
    slots: &SlotTables,
    buffers: &Buffers,
    caller: ObjectRef,
    source: Handle,
    rights: u64,
    slot: u64,
) -> Result<Grants, CreationError> {
    if rights == 0 || rights > RIGHTS {
        return Err(CreationError::Capability(CapabilityError::InvalidRights));
    }
    checks::in_table(slot, capacities)?;
    let (buffer, mask) = (&buffers.buffer, Rights(rights as u8));
    let entry = match capabilities.check_source(objects, buffer, caller, source, mask) {
        Ok(entry) => entry,
        Err(error) => return Err(CreationError::Capability(error)),
    };
    let grants = match staging::grants_at(slots, caller.slot) {
        Some(grants) => grants,
        None => return Err(CreationError::NotStaged),
    };
    if slot == PROCESS_SLOT || slot == THREAD_SLOT || grants.holds(slot) {
        return Err(CreationError::SlotTaken);
    }
    let grants = match grants.add(source.0, rights, slot) {
        Some(grants) => grants,
        None => return Err(CreationError::GrantsFull),
    };
    checks::checked(capabilities.check_depth(objects, buffer, entry))?;
    Ok(grants)
}

/// The body of [`super::spawn_abort`] on the parts of the root, whose write set
/// has the fault-injection point `point`.
pub(super) fn abort(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    caller: ObjectRef,
    point: FaultPoint,
) -> Result<(), CreationError> {
    match staging::grants_at(slots, caller.slot) {
        Some(_) => {}
        None => return Err(CreationError::NotStaged),
    }
    write(objects, buffers, caller.slot, point)?;
    staging::clear(slots, caller.slot);
    Ok(())
}

/// The write set of a staging call, 1 item: the process slot, for the record that
/// the caller writes after the write-back at `point`. It changes no count, and an
/// error discards it.
fn write(
    objects: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    slot: u32,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let key = WriteKey::Slot(Pool::Process, slot);
    let written = match plans::stage(objects, &mut buffers.buffer, key) {
        Ok(()) => plans::carried(buffers.buffer.commit(objects, &mut buffers.audit, point)),
        Err(error) => Err(error),
    };
    match written {
        Ok(()) => Ok(()),
        Err(error) => Err(plans::refused(buffers, error)),
    }
}
