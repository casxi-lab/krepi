//! The checks of the entries on values: the form of the arguments, the two
//! lookups of a call, the states of the records, the end at once, and the
//! errors of other components as the entries return them.
//!
//! Feature: krepi.kernel.ipc
//!
//! No function here takes the object table: an entry makes the lookups and
//! the resolutions and passes their results as values.

use super::copies::same;
use super::{CallState, Endpoint, IpcError, QueuedTransfer, Reply, Transfer};
use crate::capabilities::{CapabilityError, Found, Handle, TransferMode};
use crate::ledger::{LedgerError, Withdrawal};
use crate::objects::{ObjectError, ObjectRef, Slot};
use crate::scheduler::SchedulerError;
use crate::waits::{Outcome, Waiting, WaitsError};

/// The bits of a rights mask of a transfer, 0 to 4.
const RIGHTS: u64 = 0b1_1111;

/// The result of the resolution of a reference that a composer passes.
pub(super) fn resolution(resolved: Result<Slot, ObjectError>) -> Result<(), IpcError> {
    match resolved {
        Ok(_) => Ok(()),
        Err(ObjectError::WrongPool) => Err(IpcError::WrongPool),
        Err(ObjectError::StaleReference) => Err(IpcError::StaleReference),
        Err(error) => Err(IpcError::Object(error)),
    }
}

/// An error of a check of the capabilities component as the entries return it.
fn refused(error: CapabilityError) -> IpcError {
    match error {
        CapabilityError::InvalidRights => IpcError::InvalidRights,
        CapabilityError::InvalidSlot => IpcError::InvalidSlot,
        CapabilityError::InvalidHandle => IpcError::InvalidHandle,
        CapabilityError::NoCapability => IpcError::NoCapability,
        CapabilityError::StaleHandle => IpcError::StaleHandle,
        CapabilityError::WrongType => IpcError::WrongType,
        CapabilityError::WrongPool => IpcError::WrongPool,
        CapabilityError::StaleReference => IpcError::StaleReference,
        CapabilityError::PermissionDenied => IpcError::PermissionDenied,
        CapabilityError::RevocationPending => IpcError::RevocationPending,
        CapabilityError::TransferPending => IpcError::TransferPending,
        CapabilityError::SlotOccupied => IpcError::SlotOccupied,
        CapabilityError::GenerationExhausted => IpcError::SlotGenerationExhausted,
        CapabilityError::DepthExceeded => IpcError::DepthExceeded,
        other => IpcError::Capability(other),
    }
}

/// The result of a lookup.
pub(super) fn found(found: Result<Found, CapabilityError>) -> Result<Found, IpcError> {
    match found {
        Ok(found) => Ok(found),
        Err(error) => Err(refused(error)),
    }
}

/// The result of a check of a slot or of a path, or of a close.
pub(super) fn slot(checked: Result<(), CapabilityError>) -> Result<(), IpcError> {
    match checked {
        Ok(()) => Ok(()),
        Err(error) => Err(refused(error)),
    }
}

/// The value of the handle of an entry that the write phase filled.
pub(super) fn filled(handle: Result<Handle, CapabilityError>) -> Result<u64, IpcError> {
    match handle {
        Ok(handle) => Ok(handle.0),
        Err(error) => Err(IpcError::Capability(error)),
    }
}

/// The result of a loan.
pub(super) fn lent(lent: Result<(), LedgerError>) -> Result<(), IpcError> {
    match lent {
        Ok(()) => Ok(()),
        Err(LedgerError::LoanDepth) => Err(IpcError::LoanDepth),
        Err(error) => Err(IpcError::Ledger(error)),
    }
}

/// The result of an entry of the waits component in the write phase.
pub(super) fn waited(waited: Result<(), WaitsError>) -> Result<(), IpcError> {
    match waited {
        Ok(()) => Ok(()),
        Err(error) => Err(IpcError::Waits(error)),
    }
}

/// The result of an entry of the scheduler in the write phase.
pub(super) fn scheduled(scheduled: Result<(), SchedulerError>) -> Result<(), IpcError> {
    match scheduled {
        Ok(()) => Ok(()),
        Err(error) => Err(IpcError::Scheduler(error)),
    }
}

/// The result of the requeue of the last thread that an end withdrew: one that
/// is blocked, or that a kill has removed from the scheduler, gives
/// `InvalidState` and stays as it is, since only a thread that is ready or
/// running is requeued.
pub(super) fn requeued(requeued: Result<(), SchedulerError>) -> Result<(), IpcError> {
    match requeued {
        Ok(()) => Ok(()),
        Err(SchedulerError::InvalidState) => Ok(()),
        Err(error) => Err(IpcError::Scheduler(error)),
    }
}

/// Whether a withdrawal found a loan.
pub(super) fn withdrawn(withdrawn: Result<Withdrawal, LedgerError>) -> Result<bool, IpcError> {
    match withdrawn {
        Ok(Withdrawal::Withdrawn) => Ok(true),
        Ok(Withdrawal::None) => Ok(false),
        Err(error) => Err(IpcError::Ledger(error)),
    }
}

/// Whether the mode is that of a move.
fn is_move(mode: TransferMode) -> bool {
    match mode {
        TransferMode::Copy => false,
        TransferMode::Move => true,
    }
}

/// The form of the transfer of a call through the handle `endpoint`: its mask
/// is not 0 and has no bit above bit 4 (`InvalidRights`), and a move does not
/// name `endpoint` as its source (`SelfTransfer`).
pub(super) fn transfer_form(endpoint: u64, transfer: Option<Transfer>) -> Result<(), IpcError> {
    let transfer = match transfer {
        Some(transfer) => transfer,
        None => return Ok(()),
    };
    if transfer.rights == 0 || transfer.rights > RIGHTS {
        return Err(IpcError::InvalidRights);
    }
    if is_move(transfer.mode) && transfer.source == endpoint {
        return Err(IpcError::SelfTransfer);
    }
    Ok(())
}

/// The place of an error of a lookup in the order of errors: the resolution of
/// the handle, the rights, and the state of the object.
fn place(error: CapabilityError) -> u8 {
    match error {
        CapabilityError::PermissionDenied => 1,
        CapabilityError::RevocationPending => 2,
        CapabilityError::TransferPending => 2,
        _ => 0,
    }
}

/// The two lookups of a call, of its endpoint and of the source of its
/// transfer. Of two errors the one of the earlier place decides, and at the
/// same place that of the endpoint.
pub(super) fn call_lookups(
    endpoint: Result<Found, CapabilityError>,
    source: Result<Option<QueuedTransfer>, CapabilityError>,
) -> Result<(Found, Option<QueuedTransfer>), IpcError> {
    match (endpoint, source) {
        (Ok(found), Ok(source)) => Ok((found, source)),
        (Err(error), Ok(_)) => Err(refused(error)),
        (Ok(_), Err(error)) => Err(refused(error)),
        (Err(first), Err(second)) => {
            if place(second) < place(first) {
                Err(refused(second))
            } else {
                Err(refused(first))
            }
        }
    }
}

/// The check of the generation of the reply record of a caller: the end of a
/// delivery at the largest one would have no next generation.
pub(super) fn reply_generation(caller: Reply) -> Result<(), IpcError> {
    if caller.generation == u64::MAX {
        Err(IpcError::ReplyExhausted)
    } else {
        Ok(())
    }
}

/// The check of a reply with a capability of the badge `badge`: the call of
/// the caller is delivered and its reply record has that generation
/// (`ReplyGone`).
pub(super) fn answers(caller: Reply, badge: u64) -> Result<(), IpcError> {
    match caller.call {
        CallState::Delivered => {}
        _ => return Err(IpcError::ReplyGone),
    }
    if caller.generation == badge {
        Ok(())
    } else {
        Err(IpcError::ReplyGone)
    }
}

/// Whether a deadline has passed at `now`.
fn passed(deadline: u64, now: u64) -> bool {
    deadline != 0 && deadline <= now
}

/// The outcome of an operation that ends at once: `Timeout` for a deadline
/// that has passed, then `PeerClosed` for an endpoint that is not served; none
/// for one that goes on.
pub(super) fn ended_at_once(deadline: u64, now: u64, served: bool) -> Option<Outcome> {
    if passed(deadline, now) {
        Some(Outcome::Timeout)
    } else if served {
        None
    } else {
        Some(Outcome::PeerClosed)
    }
}

/// The check of `waits::begin` of the wait generation, for an operation that
/// does not end at once.
pub(super) fn wait_generation(ended: Option<Outcome>, wait: Waiting) -> Result<(), IpcError> {
    match ended {
        Some(_) => Ok(()),
        None => {
            if wait.generation == u64::MAX {
                Err(IpcError::WaitGenerationExhausted)
            } else {
                Ok(())
            }
        }
    }
}

/// Whether the check of a slot refused its number.
fn is_beyond(checked: Result<(), CapabilityError>) -> bool {
    match checked {
        Err(CapabilityError::InvalidSlot) => true,
        _ => false,
    }
}

/// The numbers of the reply slot and of the transfer slot of a receive, with
/// the results of their checks: both lie in the table (`InvalidSlot`) and they
/// differ (`SameSlot`). What the slots hold is a later check.
pub(super) fn slot_numbers(
    reply: Result<(), CapabilityError>,
    transfer: Result<(), CapabilityError>,
    reply_slot: u64,
    transfer_slot: u64,
) -> Result<(), IpcError> {
    if is_beyond(reply) || is_beyond(transfer) {
        return Err(IpcError::InvalidSlot);
    }
    if reply_slot == transfer_slot {
        return Err(IpcError::SameSlot);
    }
    Ok(())
}

/// The check that `thread` is the bound thread of the endpoint.
pub(super) fn binding(endpoint: Endpoint, thread: ObjectRef) -> Result<(), IpcError> {
    if same(endpoint.bound, thread) {
        Ok(())
    } else {
        Err(IpcError::NotReceiver)
    }
}

/// The check that a receiver serves no call.
pub(super) fn serves_none(receiver: Reply) -> Result<(), IpcError> {
    match receiver.serving {
        Some(_) => Err(IpcError::ReplyPending),
        None => Ok(()),
    }
}

/// The body of `check_receiver`: the resolution of the endpoint and its
/// binding.
pub(super) fn receiver(
    resolved: Result<Slot, ObjectError>,
    endpoint: Endpoint,
    thread: ObjectRef,
) -> Result<(), IpcError> {
    resolution(resolved)?;
    binding(endpoint, thread)
}

/// The body of `has_call`: the resolution of the endpoint and whether its
/// queue has a first call.
pub(super) fn holds_call(
    resolved: Result<Slot, ObjectError>,
    endpoint: Endpoint,
) -> Result<bool, IpcError> {
    resolution(resolved)?;
    match endpoint.first {
        Some(_) => Ok(true),
        None => Ok(false),
    }
}
