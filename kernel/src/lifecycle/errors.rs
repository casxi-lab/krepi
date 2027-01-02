//! The errors of the modules below as the entries of this one give them.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! Each component has a function on its error enumeration without a wildcard arm, so an
//! error that a component adds does not compile until it has a variant here. An error of
//! a lookup or of a reference that the contract names keeps its name, and so does that of
//! a fault-injection point. Every other one comes from a step that the checks have made
//! certain, and is `InvalidState`.

use super::LifecycleError;
use crate::address_space::AddressSpaceError;
use crate::capabilities::{CapabilityError, Found};
use crate::ipc::{IpcError, SettleResult};
use crate::ledger::LedgerError;
use crate::objects::{ObjectError, ObjectRef};
use crate::scheduler::SchedulerError;
use crate::vm;
use crate::waits::WaitsError;

/// The object of a lookup, or the error of one of its eight checks.
pub(super) fn found(found: Result<Found, CapabilityError>) -> Result<ObjectRef, LifecycleError> {
    match found {
        Ok(Found { object, .. }) => Ok(object),
        Err(error) => Err(of_lookup(error)),
    }
}

/// The objects of the two lookups of `watch`. Of two errors the one of the earlier place
/// decides, and at the same place that of the first.
pub(super) fn found_both(
    first: Result<Found, CapabilityError>,
    second: Result<Found, CapabilityError>,
) -> Result<(ObjectRef, ObjectRef), LifecycleError> {
    match (first, second) {
        (Ok(first), Ok(second)) => Ok((first.object, second.object)),
        (Err(error), Ok(_)) => Err(of_lookup(error)),
        (Ok(_), Err(error)) => Err(of_lookup(error)),
        (Err(first), Err(second)) => {
            if place(second) < place(first) {
                Err(of_lookup(second))
            } else {
                Err(of_lookup(first))
            }
        }
    }
}

/// The place of an error of a lookup in the order of errors: the resolution of the
/// handle, the rights, and the state of the entry.
fn place(error: CapabilityError) -> u8 {
    match error {
        CapabilityError::PermissionDenied => 1,
        CapabilityError::RevocationPending | CapabilityError::TransferPending => 2,
        CapabilityError::InvalidConfiguration
        | CapabilityError::InvalidRights
        | CapabilityError::InvalidSlot
        | CapabilityError::InvalidHandle
        | CapabilityError::NoCapability
        | CapabilityError::StaleHandle
        | CapabilityError::WrongType
        | CapabilityError::WrongPool
        | CapabilityError::StaleReference
        | CapabilityError::TransferGone
        | CapabilityError::InvalidBadge
        | CapabilityError::SlotOccupied
        | CapabilityError::GenerationExhausted
        | CapabilityError::DepthExceeded
        | CapabilityError::Object(_) => 0,
    }
}

/// The error of a lookup: the eight that its checks give, as themselves.
fn of_lookup(error: CapabilityError) -> LifecycleError {
    match error {
        CapabilityError::InvalidHandle => LifecycleError::InvalidHandle,
        CapabilityError::NoCapability => LifecycleError::NoCapability,
        CapabilityError::StaleHandle => LifecycleError::StaleHandle,
        CapabilityError::WrongType => LifecycleError::WrongType,
        CapabilityError::StaleReference => LifecycleError::StaleReference,
        CapabilityError::PermissionDenied => LifecycleError::PermissionDenied,
        CapabilityError::RevocationPending => LifecycleError::RevocationPending,
        CapabilityError::TransferPending => LifecycleError::TransferPending,
        CapabilityError::InvalidConfiguration
        | CapabilityError::InvalidRights
        | CapabilityError::InvalidSlot
        | CapabilityError::WrongPool
        | CapabilityError::TransferGone
        | CapabilityError::InvalidBadge
        | CapabilityError::SlotOccupied
        | CapabilityError::GenerationExhausted
        | CapabilityError::DepthExceeded
        | CapabilityError::Object(_) => LifecycleError::InvalidState,
    }
}

/// The error of the resolution of the reference that `destroy_step` or `acknowledge`
/// takes: the two that its checks give, as themselves.
pub(super) fn of_resolve(error: ObjectError) -> LifecycleError {
    match error {
        ObjectError::WrongPool => LifecycleError::WrongPool,
        ObjectError::StaleReference => LifecycleError::StaleReference,
        ObjectError::InvalidConfiguration
        | ObjectError::InsufficientMemory
        | ObjectError::QuotaExceeded
        | ObjectError::PoolExhausted
        | ObjectError::InvalidState
        | ObjectError::WriteSetFull
        | ObjectError::InjectedFault => LifecycleError::InvalidState,
    }
}

/// The error of a step of the module `objects` after the checks.
pub(super) fn of_objects(error: ObjectError) -> LifecycleError {
    match error {
        ObjectError::InjectedFault => LifecycleError::InjectedFault,
        ObjectError::InvalidConfiguration
        | ObjectError::InsufficientMemory
        | ObjectError::WrongPool
        | ObjectError::StaleReference
        | ObjectError::QuotaExceeded
        | ObjectError::PoolExhausted
        | ObjectError::InvalidState
        | ObjectError::WriteSetFull => LifecycleError::InvalidState,
    }
}

/// The result of a stage.
pub(super) fn staged(staged: Result<(), ObjectError>) -> Result<(), LifecycleError> {
    match staged {
        Ok(()) => Ok(()),
        Err(error) => Err(of_objects(error)),
    }
}

/// The result of a write-back, whose one error is that of its fault-injection point.
pub(super) fn of_written(written: Result<(), IpcError>) -> Result<(), LifecycleError> {
    match written {
        Ok(()) => Ok(()),
        Err(error) => Err(of_ipc(error)),
    }
}

/// The result of the settlement of a call or of a receive that the thread has, so that
/// [`SettleResult::None`] is an error as well.
pub(super) fn settled(settled: Result<SettleResult, IpcError>) -> Result<(), LifecycleError> {
    match settled {
        Ok(SettleResult::Settled) => Ok(()),
        Ok(SettleResult::None) => Err(LifecycleError::InvalidState),
        Err(error) => Err(of_ipc(error)),
    }
}

/// The error of a step of the module `ipc` after the checks.
pub(super) fn of_ipc(error: IpcError) -> LifecycleError {
    match error {
        IpcError::Object(error) => of_objects(error),
        IpcError::InvalidRights
        | IpcError::SelfTransfer
        | IpcError::InvalidSlot
        | IpcError::SameSlot
        | IpcError::InvalidHandle
        | IpcError::NoCapability
        | IpcError::StaleHandle
        | IpcError::WrongType
        | IpcError::WrongPool
        | IpcError::StaleReference
        | IpcError::PermissionDenied
        | IpcError::RevocationPending
        | IpcError::TransferPending
        | IpcError::NotReceiver
        | IpcError::ReplyPending
        | IpcError::SlotOccupied
        | IpcError::SlotGenerationExhausted
        | IpcError::ReplyExhausted
        | IpcError::SelfCall
        | IpcError::Cycle
        | IpcError::WaitGenerationExhausted
        | IpcError::ReplyGone
        | IpcError::DepthExceeded
        | IpcError::LoanDepth
        | IpcError::Capability(_)
        | IpcError::Ledger(_)
        | IpcError::Waits(_)
        | IpcError::Scheduler(_) => LifecycleError::InvalidState,
    }
}

/// The error of a step of the module `waits` after the checks.
pub(super) fn of_waits(error: WaitsError) -> LifecycleError {
    match error {
        WaitsError::InvalidBits
        | WaitsError::InvalidPosition
        | WaitsError::InvalidHandle
        | WaitsError::NoCapability
        | WaitsError::StaleHandle
        | WaitsError::WrongType
        | WaitsError::WrongPool
        | WaitsError::StaleReference
        | WaitsError::PermissionDenied
        | WaitsError::RevocationPending
        | WaitsError::TransferPending
        | WaitsError::DuplicateSource
        | WaitsError::PositionOccupied
        | WaitsError::PositionEmpty
        | WaitsError::EmptyWaitSet
        | WaitsError::GenerationExhausted
        | WaitsError::InvalidState
        | WaitsError::Capability(_) => LifecycleError::InvalidState,
    }
}

/// The error of a step of the scheduler after the checks.
pub(super) fn of_scheduler(error: SchedulerError) -> LifecycleError {
    match error {
        SchedulerError::InvalidConfiguration
        | SchedulerError::WrongPool
        | SchedulerError::StaleReference
        | SchedulerError::InvalidState
        | SchedulerError::AdmissionRejected => LifecycleError::InvalidState,
    }
}

/// The error of a step of the budget ledger after the checks.
pub(super) fn of_ledger(error: LedgerError) -> LifecycleError {
    match error {
        LedgerError::InvalidConfiguration
        | LedgerError::Overflow
        | LedgerError::WrongPool
        | LedgerError::StaleReference
        | LedgerError::OutstandingLoan
        | LedgerError::AdmissionRejected
        | LedgerError::LoanDepth => LifecycleError::InvalidState,
    }
}

/// The error of a step of the teardown of a capability table after the checks.
pub(super) fn of_teardown(error: CapabilityError) -> LifecycleError {
    match error {
        CapabilityError::Object(error) => of_objects(error),
        CapabilityError::InvalidConfiguration
        | CapabilityError::InvalidRights
        | CapabilityError::InvalidSlot
        | CapabilityError::InvalidHandle
        | CapabilityError::NoCapability
        | CapabilityError::StaleHandle
        | CapabilityError::WrongType
        | CapabilityError::WrongPool
        | CapabilityError::StaleReference
        | CapabilityError::TransferGone
        | CapabilityError::PermissionDenied
        | CapabilityError::RevocationPending
        | CapabilityError::TransferPending
        | CapabilityError::InvalidBadge
        | CapabilityError::SlotOccupied
        | CapabilityError::GenerationExhausted
        | CapabilityError::DepthExceeded => LifecycleError::InvalidState,
    }
}

/// The error of the revocation of the frames of a process or of the acknowledgement of
/// one of its plans, which have no fault-injection point.
pub(super) fn of_vm(error: vm::Error) -> LifecycleError {
    match error {
        vm::Error::InvalidConfiguration
        | vm::Error::Alignment
        | vm::Error::Length
        | vm::Error::Window
        | vm::Error::Protection
        | vm::Error::WrongPool
        | vm::Error::StaleReference
        | vm::Error::NoRegion
        | vm::Error::RegionBounds
        | vm::Error::ExecuteDenied
        | vm::Error::Overlap
        | vm::Error::WindowFull
        | vm::Error::Pending
        | vm::Error::AlreadyCommitted
        | vm::Error::NotCommitted
        | vm::Error::QuotaExceeded
        | vm::Error::CommitLimit
        | vm::Error::OutOfTables
        | vm::Error::RegionTableFull
        | vm::Error::OutOfPages
        | vm::Error::InvalidState
        | vm::Error::InjectedFault => LifecycleError::InvalidState,
    }
}

/// The error of a release plan or of the release of an ASID after the checks.
pub(super) fn of_address_space(error: AddressSpaceError) -> LifecycleError {
    match error {
        AddressSpaceError::AsidCapacity
        | AddressSpaceError::Exhausted
        | AddressSpaceError::GenerationExhausted
        | AddressSpaceError::InvalidToken
        | AddressSpaceError::TooLong
        | AddressSpaceError::Address
        | AddressSpaceError::KernelLayout
        | AddressSpaceError::BundleRange
        | AddressSpaceError::Magic
        | AddressSpaceError::Version
        | AddressSpaceError::DirectoryRange
        | AddressSpaceError::Reserved
        | AddressSpaceError::EntryKind
        | AddressSpaceError::EntryRange
        | AddressSpaceError::EntryForm
        | AddressSpaceError::Segment
        | AddressSpaceError::RootEntry
        | AddressSpaceError::CapacityRecords
        | AddressSpaceError::RootTables => LifecycleError::InvalidState,
    }
}

/// Whether a part of a write set passed.
pub(super) fn passed(made: Result<(), LifecycleError>) -> bool {
    match made {
        Ok(()) => true,
        Err(_) => false,
    }
}

/// The first error of two parts of a write set.
pub(super) fn first(
    first: Result<(), LifecycleError>,
    second: Result<(), LifecycleError>,
) -> Result<(), LifecycleError> {
    match first {
        Ok(()) => second,
        Err(error) => Err(error),
    }
}
