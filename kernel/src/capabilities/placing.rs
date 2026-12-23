//! The filling of an entry: the checks of an installation, a derivation, a
//! copy and a reservation, which give the plan of the new entry; the keys of
//! its write set; and its writes on the copies, with the links of the parent
//! and of the former last child, the count of the object and the charge.
//!
//! Feature: krepi.kernel.capabilities

use super::entry::{EntryLink, cleared, encode, relink, set_mark, set_state};
use super::lookup::{self, handle_of, holds, object_pool, reference_of};
use super::reads::{Ancestors, Stored, ancestors, live_or_none, own_standing, path};
use super::{
    CapabilityError, Changes, Entry, EntryRef, EntryState, Handle, MAX_DEPTH, RevocationMark,
    Rights, counts, entry_key, is_filled, is_move, is_none, key_or, of_object, same_kind,
};
use crate::objects::{
    AllocClass, ObjectError, ObjectKind, ObjectRef, Pool, QuotaItem, Slot, WriteKey, WriteSet,
};

/// The items of the largest write set of a filling.
const ITEMS: usize = 5;

/// The error of a write phase that does not find a copy that it staged. An
/// entry beyond the tables is staged without a copy, and no entry that
/// passed its checks names one.
const NO_COPY: CapabilityError = CapabilityError::Object(ObjectError::InvalidState);

/// The plan of a filling: the new entry with its reference, whose `previous`
/// is the former last child of the parent, and its parent.
#[derive(Clone, Copy)]
pub(super) struct Placement {
    /// The reference of the new entry.
    reference: EntryRef,
    /// The new entry.
    entry: Entry,
    /// The parent, or none for a root entry.
    parent: EntryRef,
    /// Whether the parent has a child already.
    sibling: bool,
}

/// The checks of `install` in their order, on the resolution of its
/// reference, and its plan: a root entry.
pub(super) fn install(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u64,
    kind: ObjectKind,
    reference: ObjectRef,
    object: Result<Slot, ObjectError>,
    rights: u64,
    record: u64,
) -> Result<Placement, CapabilityError> {
    let mask = well_formed(rights)?;
    if !holds(kind_rights(kind), mask) {
        return Err(CapabilityError::InvalidRights);
    }
    let slot = table_slot(stored, slot)?;
    match object {
        Ok(_) => {}
        Err(error) => return Err(of_object(error)),
    }
    if record != 0 && !same_kind(kind, ObjectKind::Reply) {
        return Err(CapabilityError::InvalidBadge);
    }
    let target = free_slot(stored, buffer, process, slot)?;
    let mut entry = cleared(EntryState::Usable, target.generation, target.epoch);
    entry.kind = kind;
    entry.rights = mask;
    entry.object = reference;
    entry.badge = record;
    Ok(Placement {
        reference: target,
        entry,
        parent: EntryRef::NONE,
        sibling: false,
    })
}

/// The checks of `derive` and, with the badge 0, of `reserve` in their order,
/// on the entry of the slot of their source and the resolution of its object,
/// and their plan: a child of the source in the state `state` in the slot of
/// the table of the process `holder`.
pub(super) fn derive(
    stored: Stored<'_>,
    buffer: &WriteSet,
    caller: ObjectRef,
    handle: Handle,
    source: &Entry,
    object: Result<Slot, ObjectError>,
    rights: u64,
    holder: ObjectRef,
    slot: u64,
    badge: u64,
    state: EntryState,
) -> Result<Placement, CapabilityError> {
    let mask = well_formed(rights)?;
    let slot = table_slot(stored, slot)?;
    let above = ancestors(stored, buffer, &source.path);
    lookup::source(stored, handle, source, object, mask, above.marked)?;
    let badge = minted(source, mask, badge)?;
    let parent = reference_of(caller, handle);
    child(
        stored, buffer, holder, slot, parent, source, &above, mask, badge, state,
    )
}

/// The checks of `copy` in their order and its plan: a child of the source
/// with its rights and its badge.
pub(super) fn copy(
    stored: Stored<'_>,
    buffer: &WriteSet,
    caller: ObjectRef,
    handle: Handle,
    source: &Entry,
    object: Result<Slot, ObjectError>,
    slot: u64,
) -> Result<Placement, CapabilityError> {
    let slot = table_slot(stored, slot)?;
    let above = ancestors(stored, buffer, &source.path);
    lookup::source(stored, handle, source, object, Rights(0), above.marked)?;
    let parent = reference_of(caller, handle);
    child(
        stored,
        buffer,
        caller,
        slot,
        parent,
        source,
        &above,
        source.rights,
        source.badge,
        EntryState::Usable,
    )
}

/// The last checks of a child of `source`, the entry of `parent` with the
/// live ancestors `above`, in the state `state` in the slot of the table of
/// the process, and its plan: the last entry of the chain of the children of
/// the source.
fn child(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u32,
    parent: EntryRef,
    source: &Entry,
    above: &Ancestors,
    rights: Rights,
    badge: u64,
    state: EntryState,
) -> Result<Placement, CapabilityError> {
    let target = free_slot(stored, buffer, process, slot)?;
    if above.len >= MAX_DEPTH {
        return Err(CapabilityError::DepthExceeded);
    }
    let mut entry = cleared(state, target.generation, target.epoch);
    entry.kind = source.kind;
    entry.rights = rights;
    entry.object = source.object;
    entry.badge = badge;
    entry.path = child_path(parent, above);
    entry.previous = live_or_none(stored, buffer, source.last_child);
    Ok(Placement {
        reference: target,
        entry,
        parent,
        sibling: !is_none(live_or_none(stored, buffer, source.first_child)),
    })
}

/// The mask of an operation: it is not 0 and has no bit above bit 4.
fn well_formed(rights: u64) -> Result<Rights, CapabilityError> {
    if rights == 0 || rights > 31 {
        Err(CapabilityError::InvalidRights)
    } else {
        Ok(Rights(rights as u8))
    }
}

/// The bits that a kind defines. No capability names a VM region.
fn kind_rights(kind: ObjectKind) -> Rights {
    match kind {
        ObjectKind::Process => Rights(31),
        ObjectKind::Thread => Rights(15),
        ObjectKind::Endpoint => Rights(15),
        ObjectKind::Reply => Rights(1),
        ObjectKind::Notification => Rights(15),
        ObjectKind::VmRegion => Rights(0),
        ObjectKind::DeviceDirectory => Rights(3),
        ObjectKind::DeviceGrant => Rights(15),
    }
}

/// The number of a target slot below `capability_slots`.
fn table_slot(stored: Stored<'_>, slot: u64) -> Result<u32, CapabilityError> {
    if slot < stored.slots as u64 {
        Ok(slot as u32)
    } else {
        Err(CapabilityError::InvalidSlot)
    }
}

/// The body of `check_depth`: the source of the reference has fewer than
/// [`MAX_DEPTH`] live ancestors.
pub(super) fn check_depth(
    stored: Stored<'_>,
    buffer: &WriteSet,
    source: EntryRef,
) -> Result<(), CapabilityError> {
    let named = path(stored, buffer, source);
    if ancestors(stored, buffer, &named).len < MAX_DEPTH {
        Ok(())
    } else {
        Err(CapabilityError::DepthExceeded)
    }
}

/// The body of `check_slot`: the checks of a target slot of the table of the
/// process.
pub(super) fn check_slot(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u64,
) -> Result<(), CapabilityError> {
    let slot = table_slot(stored, slot)?;
    free_slot(stored, buffer, process, slot)?;
    Ok(())
}

/// The reference that an entry gets in the slot of the table of the process,
/// which holds no capability and has not retired.
fn free_slot(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u32,
) -> Result<EntryRef, CapabilityError> {
    let entry = own_standing(stored, buffer, process, slot);
    if is_filled(entry.state) {
        return Err(CapabilityError::SlotOccupied);
    }
    match entry.state {
        EntryState::Retired => Err(CapabilityError::GenerationExhausted),
        _ => Ok(EntryRef {
            process: process.slot,
            epoch: process.generation,
            slot: slot as u16,
            generation: entry.generation,
        }),
    }
}

/// The badge of a derivation: that of the source for the badge 0, and
/// otherwise the badge, set once, on an endpoint capability with SEND.
fn minted(source: &Entry, mask: Rights, badge: u64) -> Result<u64, CapabilityError> {
    if badge == 0 {
        return Ok(source.badge);
    }
    if same_kind(source.kind, ObjectKind::Endpoint)
        && source.badge == 0
        && holds(mask, Rights::SEND)
    {
        Ok(badge)
    } else {
        Err(CapabilityError::InvalidBadge)
    }
}

/// The path of a child: its parent, then the live ancestors of the parent,
/// which are fewer than [`MAX_DEPTH`].
fn child_path(parent: EntryRef, above: &Ancestors) -> [EntryRef; MAX_DEPTH] {
    let mut path = [EntryRef::NONE; MAX_DEPTH];
    path[0] = parent;
    let mut index = 1;
    while index < MAX_DEPTH {
        path[index] = above.live[index - 1];
        index += 1;
    }
    path
}

/// The keys of the write set of a filling in the table of process slot
/// `process`: the new entry, its parent, the former last child of the
/// parent, the object slot and the process slot of the table, which also
/// stands for a parent and a sibling that a root or an only child lacks, and
/// alone for a refused call.
pub(super) fn keys(plan: &Result<Placement, CapabilityError>, process: u32) -> [WriteKey; ITEMS] {
    let record = WriteKey::Slot(Pool::Process, process);
    match plan {
        Ok(plan) => [
            entry_key(plan.reference),
            key_or(plan.parent, record),
            key_or(plan.entry.previous, record),
            WriteKey::Slot(object_pool(plan.entry.kind), plan.entry.object.slot),
            record,
        ],
        Err(_) => [record; ITEMS],
    }
}

/// The pool and the slot of the object of the new entry, whose count the
/// filling reads; for a refused call, any slot.
pub(super) fn counted(plan: &Result<Placement, CapabilityError>) -> (Pool, u32) {
    match plan {
        Ok(plan) => (object_pool(plan.entry.kind), plan.entry.object.slot),
        Err(_) => (Pool::Process, 0),
    }
}

/// The writes of a filling on the copies, once every key is staged, with
/// `stored`, the count of the object in the table: the charge, the only write
/// that can fail, first; the new entry; the former last child and the parent,
/// which link it, for a move also as the reservation; and the count. It gives
/// the reference of the new entry.
pub(super) fn fill(
    buffer: &mut WriteSet,
    changes: &mut Changes,
    plan: &Result<Placement, CapabilityError>,
    staged: &[Result<(), ObjectError>],
    stored: Option<u64>,
) -> Result<EntryRef, CapabilityError> {
    let plan = match plan {
        Ok(plan) => plan,
        Err(error) => return Err(*error),
    };
    all_staged(staged)?;
    let target = plan.reference;
    charge(buffer, target.process)?;
    write(buffer, target, &plan.entry)?;
    link(buffer, plan.entry.previous, EntryLink::Next, target)?;
    link(buffer, plan.parent, EntryLink::LastChild, target)?;
    if !plan.sibling {
        link(buffer, plan.parent, EntryLink::FirstChild, target)?;
    }
    if is_move(plan.entry.state) {
        link(buffer, plan.parent, EntryLink::Moving, target)?;
    }
    count_one(changes, plan.entry.kind, plan.entry.object.slot, stored)?;
    Ok(target)
}

/// The handle of the entry of a filling or its error.
pub(super) fn handle(filled: Result<EntryRef, CapabilityError>) -> Result<Handle, CapabilityError> {
    match filled {
        Ok(reference) => Ok(handle_of(reference)),
        Err(error) => Err(error),
    }
}

/// Whether every key was staged, or the first error.
pub(super) fn all_staged(staged: &[Result<(), ObjectError>]) -> Result<(), CapabilityError> {
    let mut index = 0;
    while index < staged.len() {
        carried(staged[index])?;
        index += 1;
    }
    Ok(())
}

/// The result of an entry of the objects component with its error as the
/// entries of this module return it.
pub(super) fn carried(result: Result<(), ObjectError>) -> Result<(), CapabilityError> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(of_object(error)),
    }
}

/// Replaces the copy of the entry of the reference.
pub(super) fn write(
    buffer: &mut WriteSet,
    reference: EntryRef,
    entry: &Entry,
) -> Result<(), CapabilityError> {
    carried(buffer.set_entry(reference.process, reference.slot as u32, encode(entry)))
}

/// Makes `other` the link `field` of the copy of the entry of the reference;
/// nothing for none.
pub(super) fn link(
    buffer: &mut WriteSet,
    reference: EntryRef,
    field: EntryLink,
    other: EntryRef,
) -> Result<(), CapabilityError> {
    if is_none(reference) {
        return Ok(());
    }
    match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => {
            let mut stored = copy;
            relink(&mut stored, field, other);
            carried(buffer.set_entry(reference.process, reference.slot as u32, stored))
        }
        None => Err(NO_COPY),
    }
}

/// Makes `state` the state of the copy of the entry of the reference.
pub(super) fn restate(
    buffer: &mut WriteSet,
    reference: EntryRef,
    state: EntryState,
) -> Result<(), CapabilityError> {
    match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => {
            let mut stored = copy;
            set_state(&mut stored, state);
            carried(buffer.set_entry(reference.process, reference.slot as u32, stored))
        }
        None => Err(NO_COPY),
    }
}

/// Makes `mark` the revocation mark of the copy of the entry of the
/// reference; nothing for none.
pub(super) fn remark(
    buffer: &mut WriteSet,
    reference: EntryRef,
    mark: RevocationMark,
) -> Result<(), CapabilityError> {
    if is_none(reference) {
        return Ok(());
    }
    match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => {
            let mut stored = copy;
            set_mark(&mut stored, mark);
            carried(buffer.set_entry(reference.process, reference.slot as u32, stored))
        }
        None => Err(NO_COPY),
    }
}

/// Adds one to the count of the object of a new entry of the kind, which
/// `slot` names; nothing for a reply, which counts for no object.
fn count_one(
    changes: &mut Changes,
    kind: ObjectKind,
    slot: u32,
    stored: Option<u64>,
) -> Result<(), CapabilityError> {
    if same_kind(kind, ObjectKind::Reply) {
        return Ok(());
    }
    let pool = object_pool(kind);
    let count = counts::current(changes, pool, slot, stored);
    counts::change(changes, pool, slot, count + 1)
}

/// Charges one capability slot, ordinary, to the process of the slot.
fn charge(buffer: &mut WriteSet, process: u32) -> Result<(), CapabilityError> {
    let key = WriteKey::Slot(Pool::Process, process);
    match buffer.record(key) {
        Some(copy) => {
            let mut record = copy;
            carried(record.charge(QuotaItem::CapabilitySlots, 1, AllocClass::Ordinary))?;
            carried(buffer.set_record(key, record))
        }
        None => Err(NO_COPY),
    }
}

/// Credits one of the item, ordinary, to the record of the key.
pub(super) fn credit(
    buffer: &mut WriteSet,
    key: WriteKey,
    item: QuotaItem,
) -> Result<(), CapabilityError> {
    match buffer.record(key) {
        Some(copy) => {
            let mut record = copy;
            carried(record.credit(item, 1, AllocClass::Ordinary))?;
            carried(buffer.set_record(key, record))
        }
        None => Err(NO_COPY),
    }
}
