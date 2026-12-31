//! The statuses: their values, and the status of each error of each component,
//! as the inventory of the operations gives them.
//!
//! Feature: krepi.kernel.dispatch

use super::*;
use crate::address_space::AddressSpaceError;
use crate::capabilities::CapabilityError;
use crate::creation::CreationError;
use crate::ipc::IpcError;
use crate::ledger::LedgerError;
use crate::loader;
use crate::objects::ObjectError;
use crate::page_tables::TableError;
use crate::scheduler::SchedulerError;
use crate::waits::WaitsError;
use status::{Request, of_capabilities, of_creation, of_ipc, of_scheduler, of_vm, of_waits};

/// The values are those of the inventory, from 0 to 15 without 12.
#[test]
fn a_status_has_the_value_of_the_inventory() {
    let values = [
        (Status::Ok, 0),
        (Status::PermissionDenied, 1),
        (Status::InvalidHandle, 2),
        (Status::InvalidArgument, 3),
        (Status::UnsupportedVersion, 4),
        (Status::UnsupportedOperation, 5),
        (Status::NoCapacity, 6),
        (Status::InvalidState, 7),
        (Status::ObjectGone, 8),
        (Status::Overflow, 9),
        (Status::WrongType, 10),
        (Status::TimedOut, 11),
        (Status::PeerClosed, 13),
        (Status::Deadlock, 14),
        (Status::Revoked, 15),
    ];
    for (status, value) in values {
        assert_eq!(status.code(), value, "{status:?}");
    }
}

/// The errors of a component by their status.
type Rows<'a, E> = &'a [(Status, &'a [E])];

/// Checks the status that each of the functions gives each error.
fn check<E: Copy + core::fmt::Debug>(functions: &[fn(E) -> Status], rows: Rows<'_, E>) {
    for (status, errors) in rows {
        for error in *errors {
            for (index, function) in functions.iter().enumerate() {
                assert_eq!(function(*error), *status, "{error:?} by {index}");
            }
        }
    }
}

/// The status of an error of the module `creation` in a request for a segment.
fn of_segment(error: CreationError) -> Status {
    of_creation(error, Request::SpawnSegment)
}

/// The errors of `objects`, which reach an operation inside those of others.
#[test]
fn an_error_of_objects_has_its_status_wherever_it_is_carried() {
    use ObjectError as E;
    let functions: [fn(E) -> Status; 3] = [
        |error| of_capabilities(CapabilityError::Object(error)),
        |error| of_ipc(IpcError::Object(error)),
        |error| of_segment(CreationError::Object(error)),
    ];
    let rows: Rows<'_, E> = &[
        (Status::ObjectGone, &[E::StaleReference]),
        (Status::Overflow, &[E::QuotaExceeded]),
        (
            Status::NoCapacity,
            &[E::PoolExhausted, E::WriteSetFull, E::InjectedFault],
        ),
        (
            Status::InvalidState,
            &[
                E::InvalidConfiguration,
                E::InsufficientMemory,
                E::WrongPool,
                E::InvalidState,
            ],
        ),
    ];
    check(&functions, rows);
}

/// The errors of `capabilities`, of its own operations and inside others.
#[test]
fn an_error_of_capabilities_has_its_status_wherever_it_is_carried() {
    use CapabilityError as E;
    let functions: [fn(E) -> Status; 4] = [
        of_capabilities,
        |error| of_waits(WaitsError::Capability(error)),
        |error| of_ipc(IpcError::Capability(error)),
        |error| of_segment(CreationError::Capability(error)),
    ];
    let rows: Rows<'_, E> = &[
        (Status::InvalidArgument, &[E::InvalidRights, E::InvalidSlot]),
        (
            Status::InvalidHandle,
            &[E::InvalidHandle, E::NoCapability, E::StaleHandle],
        ),
        (Status::WrongType, &[E::WrongType]),
        (Status::ObjectGone, &[E::StaleReference]),
        (Status::PermissionDenied, &[E::PermissionDenied]),
        (
            Status::InvalidState,
            &[
                E::InvalidConfiguration,
                E::WrongPool,
                E::TransferGone,
                E::RevocationPending,
                E::TransferPending,
                E::InvalidBadge,
                E::SlotOccupied,
            ],
        ),
        (Status::Overflow, &[E::GenerationExhausted]),
        (Status::NoCapacity, &[E::DepthExceeded]),
    ];
    check(&functions, rows);
}

/// The errors of `waits`, of its own operations and inside those of `ipc`.
#[test]
fn an_error_of_waits_has_its_status_wherever_it_is_carried() {
    use WaitsError as E;
    let functions: [fn(E) -> Status; 2] = [of_waits, |error| of_ipc(IpcError::Waits(error))];
    let rows: Rows<'_, E> = &[
        (
            Status::InvalidArgument,
            &[E::InvalidBits, E::InvalidPosition],
        ),
        (
            Status::InvalidHandle,
            &[E::InvalidHandle, E::NoCapability, E::StaleHandle],
        ),
        (Status::WrongType, &[E::WrongType]),
        (Status::ObjectGone, &[E::StaleReference]),
        (Status::PermissionDenied, &[E::PermissionDenied]),
        (
            Status::InvalidState,
            &[
                E::WrongPool,
                E::RevocationPending,
                E::TransferPending,
                E::DuplicateSource,
                E::PositionOccupied,
                E::PositionEmpty,
                E::EmptyWaitSet,
                E::InvalidState,
            ],
        ),
        (Status::Overflow, &[E::GenerationExhausted]),
    ];
    check(&functions, rows);
}

/// The errors of `ipc` itself, of its own operations and inside those of
/// `creation`.
#[test]
fn an_error_of_ipc_has_its_status_wherever_it_is_carried() {
    use IpcError as E;
    let rows: Rows<'_, E> = &[
        (
            Status::InvalidArgument,
            &[
                E::InvalidRights,
                E::SelfTransfer,
                E::InvalidSlot,
                E::SameSlot,
            ],
        ),
        (
            Status::InvalidHandle,
            &[E::InvalidHandle, E::NoCapability, E::StaleHandle],
        ),
        (Status::WrongType, &[E::WrongType]),
        (Status::ObjectGone, &[E::StaleReference]),
        (
            Status::PermissionDenied,
            &[E::PermissionDenied, E::NotReceiver],
        ),
        (
            Status::InvalidState,
            &[
                E::WrongPool,
                E::RevocationPending,
                E::TransferPending,
                E::ReplyPending,
                E::SlotOccupied,
                E::ReplyGone,
            ],
        ),
        (Status::Deadlock, &[E::SelfCall, E::Cycle]),
        (
            Status::Overflow,
            &[
                E::SlotGenerationExhausted,
                E::ReplyExhausted,
                E::WaitGenerationExhausted,
            ],
        ),
        (Status::NoCapacity, &[E::DepthExceeded, E::LoanDepth]),
    ];
    let functions: [fn(E) -> Status; 2] = [of_ipc, |error| of_segment(CreationError::Ipc(error))];
    check(&functions, rows);
}

/// The errors of `ledger`, inside those of others, and of `scheduler`, of its
/// own operation and inside those of others.
#[test]
fn an_error_of_ledger_or_scheduler_has_its_status_wherever_it_is_carried() {
    use LedgerError as L;
    let functions: [fn(L) -> Status; 2] = [
        |error| of_ipc(IpcError::Ledger(error)),
        |error| of_segment(CreationError::Ledger(error)),
    ];
    let rows: Rows<'_, L> = &[
        (Status::InvalidArgument, &[L::InvalidConfiguration]),
        (
            Status::InvalidState,
            &[L::Overflow, L::WrongPool, L::OutstandingLoan],
        ),
        (Status::ObjectGone, &[L::StaleReference]),
        (Status::Overflow, &[L::AdmissionRejected]),
        (Status::NoCapacity, &[L::LoanDepth]),
    ];
    check(&functions, rows);

    use SchedulerError as S;
    let functions: [fn(S) -> Status; 3] = [
        of_scheduler,
        |error| of_ipc(IpcError::Scheduler(error)),
        |error| of_segment(CreationError::Scheduler(error)),
    ];
    let rows: Rows<'_, S> = &[
        (
            Status::InvalidState,
            &[S::InvalidConfiguration, S::WrongPool, S::InvalidState],
        ),
        (Status::ObjectGone, &[S::StaleReference]),
        (Status::Overflow, &[S::AdmissionRejected]),
    ];
    check(&functions, rows);
}

/// The errors of `address_space` and of `page_tables`, which only those of `creation`
/// carry; those of `vm`, which its operations give and those of `creation` carry; and
/// those of `creation` itself.
#[test]
fn an_error_of_creation_or_of_the_address_space_has_its_status() {
    use AddressSpaceError as A;
    let rows: Rows<'_, A> = &[
        (Status::NoCapacity, &[A::Exhausted, A::GenerationExhausted]),
        (
            Status::InvalidState,
            &[
                A::AsidCapacity,
                A::InvalidToken,
                A::TooLong,
                A::Address,
                A::KernelLayout,
                A::BundleRange,
                A::Magic,
                A::Version,
                A::DirectoryRange,
                A::Reserved,
                A::EntryKind,
                A::EntryRange,
                A::EntryForm,
                A::Segment,
                A::RootEntry,
                A::CapacityRecords,
                A::RootTables,
            ],
        ),
    ];
    check(
        &[|error| of_segment(CreationError::AddressSpace(error))],
        rows,
    );

    use TableError as T;
    let rows: Rows<'_, T> = &[
        (Status::Overflow, &[T::OutOfTables]),
        (
            Status::InvalidState,
            &[
                T::Alignment,
                T::AddressWidth,
                T::TableBacking,
                T::AlreadyMapped,
                T::NotMapped,
                T::InvalidDescriptor,
            ],
        ),
    ];
    check(&[|error| of_segment(CreationError::Table(error))], rows);

    use crate::vm::Error as V;
    let functions: [fn(V) -> Status; 2] = [of_vm, |error| of_segment(CreationError::Vm(error))];
    let rows: Rows<'_, V> = &[
        (
            Status::InvalidArgument,
            &[
                V::Alignment,
                V::Length,
                V::Window,
                V::Protection,
                V::NoRegion,
                V::RegionBounds,
            ],
        ),
        (Status::PermissionDenied, &[V::ExecuteDenied]),
        (Status::NoCapacity, &[V::OutOfPages, V::InjectedFault]),
        (Status::ObjectGone, &[V::StaleReference]),
        (
            Status::InvalidState,
            &[
                V::InvalidConfiguration,
                V::WrongPool,
                V::Overlap,
                V::WindowFull,
                V::Pending,
                V::AlreadyCommitted,
                V::NotCommitted,
                V::InvalidState,
            ],
        ),
        (
            Status::Overflow,
            &[
                V::QuotaExceeded,
                V::CommitLimit,
                V::OutOfTables,
                V::RegionTableFull,
            ],
        ),
    ];
    check(&functions, rows);

    use CreationError as E;
    let rows: Rows<'_, E> = &[
        (
            Status::InvalidArgument,
            &[
                E::ReservedBits,
                E::SameSlot,
                E::NoImage,
                E::InvalidClass,
                E::EntryAlignment,
            ],
        ),
        (Status::PermissionDenied, &[E::NotOwnProcess]),
        (
            Status::InvalidState,
            &[
                E::RootSlots,
                E::InvalidState,
                E::Staged,
                E::NotStaged,
                E::SlotTaken,
                E::EntrySegment,
            ],
        ),
        (Status::Overflow, &[E::GrantsFull, E::ImageShare]),
    ];
    check(&[of_segment], rows);
}

/// The errors of `loader` in a request for a segment and in one for a commit.
/// They differ for `Capacity` alone: a full plan is the quota of the caller,
/// and a plan without a segment the state of its creation. `Overflow` is of an
/// argument, and not the status of that name.
#[test]
fn an_error_of_loader_has_the_status_of_its_request() {
    use loader::Error as E;
    let functions: [fn(E) -> Status; 2] = [
        |error| of_segment(CreationError::Loader(error)),
        |error| of_creation(CreationError::Loader(error), Request::SpawnCommit),
    ];
    let rows: Rows<'_, E> = &[
        (
            Status::InvalidArgument,
            &[E::Bounds, E::Alignment, E::Overflow, E::Permissions],
        ),
        (
            Status::InvalidState,
            &[
                E::Entry,
                E::NotStaged,
                E::Truncated,
                E::Overlap,
                E::InvalidConfiguration,
                E::WindowTables,
                E::RootPrivatePages,
                E::BundleLimits,
            ],
        ),
        (Status::Overflow, &[E::PrivatePages]),
    ];
    check(&functions, rows);
    let [segment, commit] = functions.map(|function| function(E::Capacity));
    assert_eq!((segment, commit), (Status::Overflow, Status::InvalidState));
}
