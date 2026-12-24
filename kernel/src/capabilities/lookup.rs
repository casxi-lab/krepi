//! The checks of a handle: its slot number and its generation, and the eight
//! checks of a lookup with their variants for the source of a derivation, for
//! a close and for a revocation.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The entry of the slot of the handle is the one that its process sees,
//! which is retired beyond the table. The checks that need its object take it
//! with the resolution of the object, which the caller made; the others read
//! it themselves. All read the ancestors that the path names.

use super::reads::{Stored, ancestors, marked, nearest, own_copy, removing};
use super::removal::Deletion;
use super::{
    CapabilityError, Entry, EntryRef, EntryState, Found, Handle, RevocationMark, Rights, is_none,
    same_kind,
};
use crate::objects::{ObjectError, ObjectKind, ObjectRef, Pool, Slot, WriteSet};

/// The slot number of a handle, its low 16 bits.
pub(super) fn slot_number(handle: Handle) -> u32 {
    (handle.0 & 0xffff) as u32
}

/// The generation of a handle, its high 48 bits.
fn generation(handle: Handle) -> u64 {
    handle.0 >> 16
}

/// The handle of the entry of a reference in the table of its process.
pub(super) fn handle_of(reference: EntryRef) -> Handle {
    Handle((reference.generation << 16) | reference.slot as u64)
}

/// The reference of the entry that a checked handle of the caller names.
pub(super) fn reference_of(caller: ObjectRef, handle: Handle) -> EntryRef {
    EntryRef {
        process: caller.slot,
        epoch: caller.generation,
        slot: slot_number(handle) as u16,
        generation: generation(handle),
    }
}

/// The kind with which the reference of an entry of the kind resolves: a
/// reply names the calling thread, every other kind its own object.
pub(super) fn object_kind(kind: ObjectKind) -> ObjectKind {
    match kind {
        ObjectKind::Reply => ObjectKind::Thread,
        other => other,
    }
}

/// The pool of the slot that an entry of the kind names. A VM region has no
/// pool: no entry names one and its reference never resolves, so the process
/// pool stands for it.
pub(super) fn object_pool(kind: ObjectKind) -> Pool {
    match kind {
        ObjectKind::Process => Pool::Process,
        ObjectKind::Thread => Pool::Thread,
        ObjectKind::Endpoint => Pool::Endpoint,
        ObjectKind::Reply => Pool::Thread,
        ObjectKind::Notification => Pool::Notification,
        ObjectKind::VmRegion => Pool::Process,
        ObjectKind::DeviceDirectory => Pool::DeviceDirectory,
        ObjectKind::DeviceGrant => Pool::DeviceGrant,
    }
}

/// Whether the mask holds every right of `need`.
pub(super) fn holds(mask: Rights, need: Rights) -> bool {
    mask.0 & need.0 == need.0
}

/// The body of `lookup`: its eight checks in their order, on the entry of the
/// slot of the handle and the resolution of its object.
pub(super) fn lookup(
    stored: Stored<'_>,
    caller: ObjectRef,
    handle: Handle,
    entry: &Entry,
    object: Result<Slot, ObjectError>,
    kind: ObjectKind,
    rights: Rights,
) -> Result<Found, CapabilityError> {
    named(stored, handle, entry)?;
    if !same_kind(entry.kind, kind) {
        return Err(CapabilityError::WrongType);
    }
    live(object)?;
    if !holds(entry.rights, rights) {
        return Err(CapabilityError::PermissionDenied);
    }
    settled(entry, marked(stored, &entry.path))?;
    Ok(Found {
        entry: reference_of(caller, handle),
        object: entry.object,
        badge: entry.badge,
    })
}

/// The checks of the source of a derivation, a copy or a transfer: those of
/// `lookup` for any kind, with GRANT and the rights `requested`. `marked`
/// says whether a live ancestor of the source is marked for revocation.
pub(super) fn source(
    stored: Stored<'_>,
    handle: Handle,
    entry: &Entry,
    object: Result<Slot, ObjectError>,
    requested: Rights,
    marked: bool,
) -> Result<(), CapabilityError> {
    named(stored, handle, entry)?;
    live(object)?;
    if !holds(entry.rights, Rights(Rights::GRANT.0 | requested.0)) {
        return Err(CapabilityError::PermissionDenied);
    }
    settled(entry, marked)
}

/// The body of `check_source`: the checks of `source` on the copies, and the
/// reference of the entry.
pub(super) fn check_source(
    stored: Stored<'_>,
    buffer: &WriteSet,
    sender: ObjectRef,
    handle: Handle,
    entry: &Entry,
    object: Result<Slot, ObjectError>,
    requested: Rights,
) -> Result<EntryRef, CapabilityError> {
    let above = ancestors(stored, buffer, &entry.path);
    source(stored, handle, entry, object, requested, above.marked)?;
    Ok(reference_of(sender, handle))
}

/// The checks of `close`: the checks of the handle and of the state of the
/// entry. It gives the deletion of the entry.
pub(super) fn close(
    stored: Stored<'_>,
    buffer: &WriteSet,
    caller: ObjectRef,
    handle: Handle,
) -> Result<Deletion, CapabilityError> {
    let entry = own_copy(stored, buffer, caller, slot_number(handle));
    named(stored, handle, &entry)?;
    let above = ancestors(stored, buffer, &entry.path);
    settled(&entry, above.marked)?;
    Ok(Deletion {
        reference: reference_of(caller, handle),
        ancestor: nearest(&above),
    })
}

/// The checks of `revoke`: the checks of the handle, REVOKE, and those of the
/// state of the entry but for its own mark, with which a call continues the
/// revocation of the entry. It gives that mark.
pub(super) fn revoke(
    stored: Stored<'_>,
    buffer: &WriteSet,
    caller: ObjectRef,
    handle: Handle,
) -> Result<RevocationMark, CapabilityError> {
    let entry = own_copy(stored, buffer, caller, slot_number(handle));
    named(stored, handle, &entry)?;
    if !holds(entry.rights, Rights::REVOKE) {
        return Err(CapabilityError::PermissionDenied);
    }
    let above = ancestors(stored, buffer, &entry.path);
    if above.marked {
        return Err(CapabilityError::RevocationPending);
    }
    if !is_none(entry.moving) {
        return Err(CapabilityError::TransferPending);
    }
    Ok(entry.revocation)
}

/// Checks 1 to 3: the slot number of the handle is below `capability_slots`,
/// the slot holds a usable capability, and its generation is that of the
/// handle.
fn named(stored: Stored<'_>, handle: Handle, entry: &Entry) -> Result<(), CapabilityError> {
    if slot_number(handle) >= stored.slots {
        return Err(CapabilityError::InvalidHandle);
    }
    if !is_usable(entry.state) {
        return Err(CapabilityError::NoCapability);
    }
    if entry.generation != generation(handle) {
        return Err(CapabilityError::StaleHandle);
    }
    Ok(())
}

/// Check 5: the object is live.
fn live(object: Result<Slot, ObjectError>) -> Result<(), CapabilityError> {
    match object {
        Ok(_) => Ok(()),
        Err(_) => Err(CapabilityError::StaleReference),
    }
}

/// Checks 7 and 8: neither the entry nor, as `marked` says, a live ancestor
/// is marked for revocation, and the entry is not the source of a pending
/// move.
fn settled(entry: &Entry, marked: bool) -> Result<(), CapabilityError> {
    if marked || removing(entry.revocation) {
        return Err(CapabilityError::RevocationPending);
    }
    if !is_none(entry.moving) {
        return Err(CapabilityError::TransferPending);
    }
    Ok(())
}

/// Whether an entry of the state is usable.
pub(super) fn is_usable(state: EntryState) -> bool {
    match state {
        EntryState::Usable => true,
        _ => false,
    }
}
