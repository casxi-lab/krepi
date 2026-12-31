//! The operations of the dispatch table: what the entry of each gives, as the
//! end of its call; the end of its write set; and the result in the saved
//! context of the caller.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Every error of an entry, and of the write-back of its write set, is the
//! status of the call. The result is written after the write-back, so a call
//! whose write set fails has the status of that error and nothing else of it
//! stays.

use super::status::{self, Request};
use super::{Cpu, Status, finish, succeeded};
use crate::capabilities::{CapabilityError, Handle, RevokeResult, Tables};
use crate::context::{Bounds, Context};
use crate::creation::{CreationError, Step};
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::{self, SchedulerError};
use crate::waits::{self, Outcome, Party, VALUES, WaitReturn, Waits};
use crate::{CallTables, THREADS, vm};

/// The results of an operation that gives none.
const NO_RESULTS: [u64; VALUES] = [0; VALUES];

/// The end of a call in its transition.
#[derive(Clone, Copy)]
pub(super) enum Ending {
    /// Success, with the values of `x1` to `x5`.
    Success([u64; VALUES]),
    /// A refusal by the dispatch or by the operation.
    Failure(Status),
    /// The thread waits; the settlement of its wait writes the result.
    Blocked,
    /// A step of a long operation, after which the thread makes the call again.
    Again,
}

/// The end of a call before that of its write set.
pub(super) enum Staged<'s> {
    /// The write set is in progress, to be written back for an ending and
    /// discarded for the status of an error.
    Open(Result<Ending, Status>),
    /// No write set is in progress.
    Closed(Ending),
    /// No write set is in progress, and the call may go on: the first step of a
    /// commit of a child that its checks have passed.
    Step(Step<'s>),
    /// No write set is in progress, and the call may go on: the first step of an
    /// operation on private memory.
    Memory(vm::Step),
    /// No write set is in progress, and the call was not made, since a part that it
    /// needs of its process is missing: the halt.
    Halt,
}

/// The end of `yield`.
pub(super) fn yielded(result: Result<(), SchedulerError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(()) => Ok(Ending::Success(NO_RESULTS)),
        Err(error) => Err(status::of_scheduler(error)),
    })
}

/// `sleep` until `deadline`, on the copies: it blocks the caller, the current
/// thread, or ends at once when the deadline is not later than `now`.
pub(super) fn sleep(
    objects: &mut ObjectTable<'_>,
    waits: &Waits,
    cpu: &mut Cpu<'_>,
    caller: Party,
    deadline: u64,
    now: u64,
) -> Staged<'static> {
    let (copies, buffer) = (&mut cpu.working.waits, &mut cpu.buffers.buffer);
    let slept = waits::sleep(waits, copies, objects, buffer, caller, deadline, now);
    Staged::Open(match slept {
        Ok(WaitReturn::Blocked) => {
            match scheduler::block(cpu.queues, cpu.ledger, objects, buffer, now) {
                Ok(()) => Ok(Ending::Blocked),
                Err(error) => Err(status::of_scheduler(error)),
            }
        }
        Ok(WaitReturn::Results(Outcome::Success(values))) => Ok(Ending::Success(values)),
        // A sleep that ends at once ends with success.
        Ok(WaitReturn::Results(_)) => Err(Status::InvalidState),
        Err(error) => Err(status::of_waits(error)),
    })
}

/// The end of `copy` or of `derive`, whose result is the handle of the new
/// capability.
pub(super) fn placed(result: Result<Handle, CapabilityError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(handle) => Ok(Ending::Success([handle.0, 0, 0, 0, 0])),
        Err(error) => Err(status::of_capabilities(error)),
    })
}

/// The end of `close`.
pub(super) fn closed(result: Result<(), CapabilityError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(()) => Ok(Ending::Success(NO_RESULTS)),
        Err(error) => Err(status::of_capabilities(error)),
    })
}

/// The end of `revoke`, whose steps but the last end with `Again`.
pub(super) fn revoked(result: Result<RevokeResult, CapabilityError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(RevokeResult::Again) => Ok(Ending::Again),
        Ok(RevokeResult::Complete) => Ok(Ending::Success(NO_RESULTS)),
        Err(error) => Err(status::of_capabilities(error)),
    })
}

/// The end of `create_endpoint` or of `create_notification`, whose result is the
/// handle of the first capability of the new object. Neither asks the module
/// `loader`, so no error of theirs has a status that depends on the request.
pub(super) fn created(result: Result<Handle, CreationError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(handle) => Ok(Ending::Success([handle.0, 0, 0, 0, 0])),
        Err(error) => Err(status::of_creation(error, Request::SpawnSegment)),
    })
}

/// The end of `spawn_begin`, `spawn_segment`, `spawn_grant` or `spawn_abort`,
/// whose entries have ended their write sets. Of the four `spawn_segment` alone
/// asks the module `loader`.
pub(super) fn spawned(result: Result<(), CreationError>) -> Staged<'static> {
    Staged::Closed(match result {
        Ok(()) => Ending::Success(NO_RESULTS),
        Err(error) => Ending::Failure(status::of_creation(error, Request::SpawnSegment)),
    })
}

/// The end of `spawn_commit`, whose entry has ended its write sets: its first step,
/// or the refusal of a call that has changed nothing.
pub(super) fn committed(result: Result<Step<'_>, CreationError>) -> Staged<'_> {
    match result {
        Ok(step) => Staged::Step(step),
        Err(error) => Staged::Closed(Ending::Failure(status::of_creation(
            error,
            Request::SpawnCommit,
        ))),
    }
}

/// The end of `reserve`, whose entry has ended its write set and whose result is the
/// start of the region.
pub(super) fn reserved(result: Result<u64, vm::Error>) -> Staged<'static> {
    Staged::Closed(match result {
        Ok(start) => Ending::Success([start, 0, 0, 0, 0]),
        Err(error) => Ending::Failure(status::of_vm(error)),
    })
}

/// The end of `commit`, `decommit`, `mprotect` or `release`, whose entry has ended its
/// write set: its first step, or the refusal of a call that has changed nothing.
pub(super) fn begun(result: Result<vm::Step, vm::Error>) -> Staged<'static> {
    match result {
        Ok(step) => Staged::Memory(step),
        Err(error) => Staged::Closed(Ending::Failure(status::of_vm(error))),
    }
}

/// The end of the write set of an operation that gave `result`, at the
/// fault-injection point `point`, and that of the call: a failure of the
/// write-back takes the place of what the operation gave.
pub(super) fn end(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    result: Result<Ending, Status>,
    point: FaultPoint,
) -> Ending {
    let passed = succeeded(&result);
    let written = finish(objects, tables, contexts, calls, cpu, bounds, passed, point);
    match (result, written) {
        (Err(status), _) => Ending::Failure(status),
        (Ok(_), Err(error)) => Ending::Failure(status::of_ipc(error)),
        (Ok(ending), Ok(())) => ending,
    }
}

/// Writes the end of a call into the saved context of its caller: `OK` with the
/// results, or the status of the failure with 0 in `x1` to `x5`; nothing for a
/// blocked call; and for `Again` the `elr` moved back by 4, from the address
/// after the `SVC` to the `SVC`. No other field changes.
pub(super) fn write(context: &mut Context, bounds: &Bounds, ending: Ending) {
    let values = match ending {
        Ending::Success(v) => [Status::Ok.code(), v[0], v[1], v[2], v[3], v[4]],
        Ending::Failure(status) => [status.code(), 0, 0, 0, 0, 0],
        Ending::Blocked => return,
        Ending::Again => {
            // An `elr` below 4 is outside the window, before and after.
            context.elr = context.elr.wrapping_sub(4);
            return;
        }
    };
    // A context that `validate` refuses keeps its registers. The return that
    // chooses its thread validates it again and gives the halt.
    let _ = context.set_return_registers(bounds, values);
}

/// The process of the thread, as its row of the kernel root gives it, or none.
pub(super) fn process_of(
    processes: &[Option<ObjectRef>; THREADS],
    thread: ObjectRef,
) -> Option<ObjectRef> {
    let slot = thread.slot as usize;
    if slot < THREADS {
        processes[slot]
    } else {
        None
    }
}
