//! The statuses of the ABI, and the status of each error of the components
//! whose entries an operation composes and of each outcome of a wait.
//!
//! Feature: krepi.kernel.dispatch
//!
//! All are written from the inventory of the operations,
//! `kernel/abi/inventory.toml`. Each component has a function on its error
//! enumeration, `of_` and the name of its module, without a wildcard arm, so an
//! error that a component adds does not compile until it has a status here. An
//! error that no program causes in release 0.1 has a status as well:
//! `NoCapacity` for a full write set and for a fault-injection point,
//! `ObjectGone` for a stale reference and `InvalidState` for the others, among them
//! a full write set below the modules `vm` and `lifecycle`.

use crate::address_space::AddressSpaceError;
use crate::capabilities::CapabilityError;
use crate::creation::CreationError;
use crate::ipc::IpcError;
use crate::ledger::LedgerError;
use crate::lifecycle::LifecycleError;
use crate::loader;
use crate::objects::ObjectError;
use crate::page_tables::TableError;
use crate::scheduler::SchedulerError;
use crate::vm;
use crate::waits::{DeliveryError, Outcome, WaitsError};

/// A status, which a call gets in `x0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Status {
    /// Success.
    Ok,
    /// A refused authority: a right that a capability lacks, or a caller that
    /// is not the one that the operation asks for.
    PermissionDenied,
    /// A handle that names no capability of the caller.
    InvalidHandle,
    /// The form of an argument register, or a register that must be 0.
    InvalidArgument,
    /// A version that the kernel does not serve.
    UnsupportedVersion,
    /// An immediate or a number without an operation.
    UnsupportedOperation,
    /// A capacity that the processes share, which is used up.
    NoCapacity,
    /// The state of an object, which does not allow the operation.
    InvalidState,
    /// A capability whose object no longer exists.
    ObjectGone,
    /// The quota of the caller, the cap of its committed pages, its page tables or its
    /// region rows, a class, a ceiling or an amount above that of the caller, or the
    /// exhausted generations of a capability slot, a wait or a reply. An end beyond 64
    /// bits, `loader::Error::Overflow`, is an `InvalidArgument`.
    Overflow,
    /// A capability for an object of another kind.
    WrongType,
    /// A wait whose deadline has passed.
    TimedOut,
    /// A wait whose peer is gone.
    PeerClosed,
    /// A call to the caller itself, or one that would close a cycle of calls.
    Deadlock,
    /// A capability that a revocation withdraws, for a call through it and for a wait.
    Revoked,
}

impl Status {
    /// `code()`: the value of the status in `x0`. No status has the value 12.
    pub(crate) const fn code(self) -> u64 {
        match self {
            Status::Ok => 0,
            Status::PermissionDenied => 1,
            Status::InvalidHandle => 2,
            Status::InvalidArgument => 3,
            Status::UnsupportedVersion => 4,
            Status::UnsupportedOperation => 5,
            Status::NoCapacity => 6,
            Status::InvalidState => 7,
            Status::ObjectGone => 8,
            Status::Overflow => 9,
            Status::WrongType => 10,
            Status::TimedOut => 11,
            Status::PeerClosed => 13,
            Status::Deadlock => 14,
            Status::Revoked => 15,
        }
    }
}

/// The status of an outcome of a wait, for a call that ends at once and for one that
/// has waited: the codes of the results of a wait are those of these statuses. A wait
/// that a kill ends gives its thread no result.
pub(super) const fn of_outcome(outcome: Outcome) -> Status {
    match outcome {
        Outcome::Success(_) => Status::Ok,
        Outcome::Timeout => Status::TimedOut,
        Outcome::PeerClosed => Status::PeerClosed,
        Outcome::Revoked(_, _) => Status::Revoked,
        Outcome::Refused(DeliveryError::StaleReference) => Status::ObjectGone,
        Outcome::Refused(DeliveryError::LoanDepth) => Status::NoCapacity,
        Outcome::Cancelled => Status::InvalidState,
    }
}

/// The operation that made a request to the module `loader`, for its error whose
/// status depends on the operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Request {
    /// `spawn_segment`, which asks for the step of a segment.
    SpawnSegment,
    /// `spawn_commit`, which asks for the step of a commit.
    SpawnCommit,
}

/// The status of an error of the module `objects`.
fn of_objects(error: ObjectError) -> Status {
    match error {
        ObjectError::StaleReference => Status::ObjectGone,
        ObjectError::QuotaExceeded => Status::Overflow,
        ObjectError::PoolExhausted | ObjectError::WriteSetFull | ObjectError::InjectedFault => {
            Status::NoCapacity
        }
        ObjectError::InvalidConfiguration
        | ObjectError::InsufficientMemory
        | ObjectError::WrongPool
        | ObjectError::InvalidState => Status::InvalidState,
    }
}

/// The status of an error of the module `capabilities`.
pub(super) fn of_capabilities(error: CapabilityError) -> Status {
    match error {
        CapabilityError::InvalidRights | CapabilityError::InvalidSlot => Status::InvalidArgument,
        CapabilityError::InvalidHandle
        | CapabilityError::NoCapability
        | CapabilityError::StaleHandle => Status::InvalidHandle,
        CapabilityError::WrongType => Status::WrongType,
        CapabilityError::StaleReference => Status::ObjectGone,
        CapabilityError::PermissionDenied => Status::PermissionDenied,
        CapabilityError::RevocationPending => Status::Revoked,
        CapabilityError::InvalidConfiguration
        | CapabilityError::WrongPool
        | CapabilityError::TransferGone
        | CapabilityError::TransferPending
        | CapabilityError::InvalidBadge
        | CapabilityError::SlotOccupied => Status::InvalidState,
        CapabilityError::GenerationExhausted => Status::Overflow,
        CapabilityError::DepthExceeded => Status::NoCapacity,
        CapabilityError::Object(error) => of_objects(error),
    }
}

/// The status of an error of the module `waits`.
pub(super) fn of_waits(error: WaitsError) -> Status {
    match error {
        WaitsError::InvalidBits | WaitsError::InvalidPosition => Status::InvalidArgument,
        WaitsError::InvalidHandle | WaitsError::NoCapability | WaitsError::StaleHandle => {
            Status::InvalidHandle
        }
        WaitsError::WrongType => Status::WrongType,
        WaitsError::StaleReference => Status::ObjectGone,
        WaitsError::PermissionDenied => Status::PermissionDenied,
        WaitsError::RevocationPending => Status::Revoked,
        WaitsError::WrongPool
        | WaitsError::TransferPending
        | WaitsError::DuplicateSource
        | WaitsError::PositionOccupied
        | WaitsError::PositionEmpty
        | WaitsError::EmptyWaitSet
        | WaitsError::InvalidState => Status::InvalidState,
        WaitsError::GenerationExhausted => Status::Overflow,
        WaitsError::Capability(error) => of_capabilities(error),
    }
}

/// The status of an error of the module `ledger`.
fn of_ledger(error: LedgerError) -> Status {
    match error {
        LedgerError::InvalidConfiguration => Status::InvalidArgument,
        LedgerError::Overflow | LedgerError::WrongPool | LedgerError::OutstandingLoan => {
            Status::InvalidState
        }
        LedgerError::StaleReference => Status::ObjectGone,
        LedgerError::AdmissionRejected => Status::Overflow,
        LedgerError::LoanDepth => Status::NoCapacity,
    }
}

/// The status of an error of the module `scheduler`.
pub(super) fn of_scheduler(error: SchedulerError) -> Status {
    match error {
        SchedulerError::InvalidConfiguration
        | SchedulerError::WrongPool
        | SchedulerError::InvalidState => Status::InvalidState,
        SchedulerError::StaleReference => Status::ObjectGone,
        SchedulerError::AdmissionRejected => Status::Overflow,
    }
}

/// The status of an error of the module `ipc`.
pub(super) fn of_ipc(error: IpcError) -> Status {
    match error {
        IpcError::InvalidRights
        | IpcError::SelfTransfer
        | IpcError::InvalidSlot
        | IpcError::SameSlot => Status::InvalidArgument,
        IpcError::InvalidHandle | IpcError::NoCapability | IpcError::StaleHandle => {
            Status::InvalidHandle
        }
        IpcError::WrongType => Status::WrongType,
        IpcError::StaleReference => Status::ObjectGone,
        IpcError::PermissionDenied | IpcError::NotReceiver => Status::PermissionDenied,
        IpcError::RevocationPending => Status::Revoked,
        IpcError::WrongPool
        | IpcError::TransferPending
        | IpcError::ReplyPending
        | IpcError::SlotOccupied
        | IpcError::ReplyGone => Status::InvalidState,
        IpcError::SelfCall | IpcError::Cycle => Status::Deadlock,
        IpcError::SlotGenerationExhausted
        | IpcError::ReplyExhausted
        | IpcError::WaitGenerationExhausted => Status::Overflow,
        IpcError::DepthExceeded | IpcError::LoanDepth => Status::NoCapacity,
        IpcError::Object(error) => of_objects(error),
        IpcError::Capability(error) => of_capabilities(error),
        IpcError::Ledger(error) => of_ledger(error),
        IpcError::Waits(error) => of_waits(error),
        IpcError::Scheduler(error) => of_scheduler(error),
    }
}

/// The status of an error of the module `address_space`. A process cannot be
/// created without an ASID, so the end of their generations is one of a shared
/// capacity.
fn of_address_space(error: AddressSpaceError) -> Status {
    match error {
        AddressSpaceError::Exhausted | AddressSpaceError::GenerationExhausted => Status::NoCapacity,
        AddressSpaceError::AsidCapacity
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
        | AddressSpaceError::RootTables => Status::InvalidState,
    }
}

/// The status of an error of the module `page_tables`.
fn of_page_tables(error: TableError) -> Status {
    match error {
        TableError::OutOfTables => Status::Overflow,
        TableError::Alignment
        | TableError::AddressWidth
        | TableError::TableBacking
        | TableError::AlreadyMapped
        | TableError::NotMapped
        | TableError::InvalidDescriptor => Status::InvalidState,
    }
}

/// The status of an error of the module `vm`. An address that names no region or a
/// range beyond the end of one is the form of an argument, since no handle names a
/// region.
pub(super) fn of_vm(error: vm::Error) -> Status {
    match error {
        vm::Error::Alignment
        | vm::Error::Length
        | vm::Error::Window
        | vm::Error::Protection
        | vm::Error::NoRegion
        | vm::Error::RegionBounds => Status::InvalidArgument,
        vm::Error::ExecuteDenied => Status::PermissionDenied,
        vm::Error::StaleReference => Status::ObjectGone,
        vm::Error::InvalidConfiguration
        | vm::Error::WrongPool
        | vm::Error::Overlap
        | vm::Error::WindowFull
        | vm::Error::Pending
        | vm::Error::AlreadyCommitted
        | vm::Error::NotCommitted
        | vm::Error::InvalidState => Status::InvalidState,
        vm::Error::QuotaExceeded
        | vm::Error::CommitLimit
        | vm::Error::OutOfTables
        | vm::Error::RegionTableFull => Status::Overflow,
        vm::Error::OutOfPages | vm::Error::InjectedFault => Status::NoCapacity,
    }
}

/// The status of an error of the module `lifecycle`. A reap by a process that is not
/// the owner is a refused authority, as a missing right is.
pub(super) fn of_lifecycle(error: LifecycleError) -> Status {
    match error {
        LifecycleError::InvalidExitCode
        | LifecycleError::InvalidSelector
        | LifecycleError::InvalidBits => Status::InvalidArgument,
        LifecycleError::InvalidHandle
        | LifecycleError::NoCapability
        | LifecycleError::StaleHandle => Status::InvalidHandle,
        LifecycleError::WrongType => Status::WrongType,
        LifecycleError::StaleReference => Status::ObjectGone,
        LifecycleError::PermissionDenied | LifecycleError::NotOwner => Status::PermissionDenied,
        LifecycleError::RevocationPending => Status::Revoked,
        LifecycleError::WrongPool
        | LifecycleError::TransferPending
        | LifecycleError::InvalidState => Status::InvalidState,
        LifecycleError::WatchCapacity | LifecycleError::InjectedFault => Status::NoCapacity,
    }
}

/// The status of an error of the module `loader` in an operation. `Overflow` is
/// an end beyond 64 bits, the form of an argument, and not [`Status::Overflow`].
/// A full plan is the quota of the caller, and a plan without a segment, which
/// a commit refuses with the same error, the state of its creation.
fn of_loader(error: loader::Error, request: Request) -> Status {
    match error {
        loader::Error::Bounds
        | loader::Error::Alignment
        | loader::Error::Overflow
        | loader::Error::Permissions => Status::InvalidArgument,
        loader::Error::Entry
        | loader::Error::NotStaged
        | loader::Error::Truncated
        | loader::Error::Overlap
        | loader::Error::InvalidConfiguration
        | loader::Error::WindowTables
        | loader::Error::RootPrivatePages
        | loader::Error::BundleLimits => Status::InvalidState,
        loader::Error::Capacity => match request {
            Request::SpawnSegment => Status::Overflow,
            Request::SpawnCommit => Status::InvalidState,
        },
        loader::Error::PrivatePages => Status::Overflow,
    }
}

/// The status of an error of the module `creation` in an operation.
pub(super) fn of_creation(error: CreationError, request: Request) -> Status {
    match error {
        CreationError::ReservedBits
        | CreationError::SameSlot
        | CreationError::NoImage
        | CreationError::InvalidClass
        | CreationError::EntryAlignment => Status::InvalidArgument,
        CreationError::NotOwnProcess => Status::PermissionDenied,
        CreationError::RootSlots
        | CreationError::InvalidState
        | CreationError::ProcessNotAlive
        | CreationError::Staged
        | CreationError::NotStaged
        | CreationError::SlotTaken
        | CreationError::EntrySegment => Status::InvalidState,
        CreationError::GrantsFull | CreationError::ImageShare => Status::Overflow,
        CreationError::Object(error) => of_objects(error),
        CreationError::Capability(error) => of_capabilities(error),
        CreationError::AddressSpace(error) => of_address_space(error),
        CreationError::Ledger(error) => of_ledger(error),
        CreationError::Scheduler(error) => of_scheduler(error),
        CreationError::Table(error) => of_page_tables(error),
        CreationError::Loader(error) => of_loader(error, request),
        CreationError::Vm(error) => of_vm(error),
        CreationError::Ipc(error) => of_ipc(error),
    }
}
