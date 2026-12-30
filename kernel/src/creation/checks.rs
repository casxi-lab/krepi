//! The checks that the operations share, on values: a slot against the size of
//! a capability table, the order of the errors of two lookups, the process of a
//! creation right, and the quota record of the caller.
//!
//! Feature: krepi.kernel.creation
//!
//! No function here takes the object table: an entry makes the lookups and the
//! resolutions and passes their results as values.

use super::CreationError;
use crate::capabilities::{CapabilityError, Found};
use crate::objects::{Capacities, ObjectError, ObjectRef, QuotaRecord, Slot};

/// The slot is below `capability_slots` (`InvalidSlot`).
pub(super) fn in_table(slot: u64, capacities: Capacities) -> Result<(), CreationError> {
    if slot < capacities.capability_slots() as u64 {
        Ok(())
    } else {
        Err(CreationError::Capability(CapabilityError::InvalidSlot))
    }
}

/// The result of a check of the capabilities component.
pub(super) fn checked(result: Result<(), CapabilityError>) -> Result<(), CreationError> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// The result of a lookup.
pub(super) fn found(result: Result<Found, CapabilityError>) -> Result<Found, CreationError> {
    match result {
        Ok(found) => Ok(found),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// The values of a lookup and of a check beside it, or the error that decides:
/// of two errors the one of the earlier place, and at the same place the first.
pub(super) fn both<T, U>(
    first: Result<T, CreationError>,
    second: Result<U, CreationError>,
) -> Result<(T, U), CreationError> {
    match (first, second) {
        (Ok(value), Ok(other)) => Ok((value, other)),
        (Ok(_), Err(error)) => Err(error),
        (Err(error), Ok(_)) => Err(error),
        (Err(error), Err(other)) => {
            if place(other) < place(error) {
                Err(other)
            } else {
                Err(error)
            }
        }
    }
}

/// The place of an error of a lookup in the order of the checks: 0 the
/// resolution of the handle, also for `NoImage`; 1 its rights; 2 its object state.
fn place(error: CreationError) -> u8 {
    match error {
        CreationError::Capability(CapabilityError::PermissionDenied) => 1,
        CreationError::Capability(CapabilityError::RevocationPending) => 2,
        CreationError::Capability(CapabilityError::TransferPending) => 2,
        _ => 0,
    }
}

/// The process that the lookup of `create` found is the caller
/// (`NotOwnProcess`), compared field by field.
pub(super) fn own_process(caller: ObjectRef, create: Found) -> Result<(), CreationError> {
    let named = create.object;
    if named.pool == caller.pool
        && named.slot == caller.slot
        && named.generation == caller.generation
    {
        Ok(())
    } else {
        Err(CreationError::NotOwnProcess)
    }
}

/// The quota record of the caller, from the resolution of its reference.
pub(super) fn record_of(caller: Result<Slot, ObjectError>) -> Result<QuotaRecord, CreationError> {
    match caller {
        Ok(slot) => Ok(slot.record),
        Err(error) => Err(CreationError::Object(error)),
    }
}
