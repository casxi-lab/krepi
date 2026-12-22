//! The table side of a transfer: the state of a reservation by its mode; the
//! checks of its commit and of its abort, which give the deletion that each
//! makes, that of the source of a move or that of the reservation; the
//! received entry made usable on its copy; and the results.
//!
//! Feature: krepi.kernel.capabilities
//!
//! A reservation is filled as a child of its source is, by the module of the
//! filling. The source of a move is the entry that the first reference of the
//! path of the reservation names, while it is live with the reservation in
//! its `moving`.

use super::entry::EntryLink;
use super::lookup::handle_of;
use super::placing::{carried, restate};
use super::reads::{Ancestors, Stored, ancestors, linked, nearest, path, state_of};
use super::removal::Deletion;
use super::{
    AbortResult, CapabilityError, EntryRef, EntryState, Handle, TransferMode, entry_key, is_move,
    is_none, same_reference,
};
use crate::objects::{ObjectError, Pool, WriteKey, WriteSet};

/// The state of a reservation of the mode.
pub(super) fn reserved(mode: TransferMode) -> EntryState {
    match mode {
        TransferMode::Copy => EntryState::ReservedCopy,
        TransferMode::Move => EntryState::ReservedMove,
    }
}

/// Whether an entry of the state is reserved.
fn is_reserved(state: EntryState) -> bool {
    match state {
        EntryState::ReservedCopy => true,
        EntryState::ReservedMove => true,
        _ => false,
    }
}

/// The checks of `commit` in their order, and the deletion that it makes,
/// that of the source of a move.
pub(super) fn commit(
    stored: Stored<'_>,
    buffer: &WriteSet,
    reservation: EntryRef,
) -> Result<Deletion, CapabilityError> {
    let state = state_of(stored, buffer, reservation);
    if !is_reserved(state) {
        return Err(CapabilityError::TransferGone);
    }
    let named = path(stored, buffer, reservation);
    let above = ancestors(stored, buffer, &named);
    let source = if is_move(state) {
        moved(stored, buffer, reservation, named[0], &above)?
    } else {
        Deletion::NONE
    };
    if above.marked {
        return Err(CapabilityError::RevocationPending);
    }
    Ok(source)
}

/// The deletion of `source`, the source of the move of the reservation with
/// the live ancestors `above`, of which the source is the nearest while it is
/// live; the next one is then the nearest live ancestor of the source.
fn moved(
    stored: Stored<'_>,
    buffer: &WriteSet,
    reservation: EntryRef,
    source: EntryRef,
    above: &Ancestors,
) -> Result<Deletion, CapabilityError> {
    if !same_reference(nearest(above), source) {
        return Err(CapabilityError::TransferGone);
    }
    let moving = linked(stored, buffer, source, EntryLink::Moving);
    if !same_reference(moving, reservation) {
        return Err(CapabilityError::TransferGone);
    }
    Ok(Deletion {
        reference: source,
        ancestor: above.live[1],
    })
}

/// The deletion of `abort`: that of the reservation, or none when it is
/// gone.
pub(super) fn abort(stored: Stored<'_>, buffer: &WriteSet, reservation: EntryRef) -> Deletion {
    if is_reserved(state_of(stored, buffer, reservation)) {
        let named = path(stored, buffer, reservation);
        Deletion {
            reference: reservation,
            ancestor: nearest(&ancestors(stored, buffer, &named)),
        }
    } else {
        Deletion::NONE
    }
}

/// The key of the reservation that a commit receives, or, for a refused
/// call, that of the process slot of its table.
pub(super) fn key(source: &Result<Deletion, CapabilityError>, reservation: EntryRef) -> WriteKey {
    match source {
        Ok(_) => entry_key(reservation),
        Err(_) => table_key(reservation),
    }
}

/// The key of the process slot of the table of a reservation.
pub(super) fn table_key(reservation: EntryRef) -> WriteKey {
    WriteKey::Slot(Pool::Process, reservation.process)
}

/// Makes the reservation usable on its copy, whose key was staged with
/// `staged`, and gives the deletion of its source or the error of the call.
pub(super) fn receive(
    buffer: &mut WriteSet,
    source: Result<Deletion, CapabilityError>,
    staged: Result<(), ObjectError>,
    reservation: EntryRef,
) -> Result<Deletion, CapabilityError> {
    let source = source?;
    carried(staged)?;
    restate(buffer, reservation, EntryState::Usable)?;
    Ok(source)
}

/// The result of `commit` after the deletion of the source: the handle of
/// the received capability.
pub(super) fn received(
    deleted: Result<(), CapabilityError>,
    reservation: EntryRef,
) -> Result<Handle, CapabilityError> {
    deleted?;
    Ok(handle_of(reservation))
}

/// The result of `abort` after its deletion.
pub(super) fn aborted(
    deletion: Deletion,
    deleted: Result<(), CapabilityError>,
) -> Result<AbortResult, CapabilityError> {
    deleted?;
    if is_none(deletion.reference) {
        Ok(AbortResult::Gone)
    } else {
        Ok(AbortResult::Aborted)
    }
}
