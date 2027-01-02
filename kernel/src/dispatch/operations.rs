//! The operations of the dispatch table: what the entry of each gives, as the
//! end of its call; the end of its write set; and the result in the saved
//! context of the caller.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Every error of an entry, and of the write-back of its write set, is the
//! status of the call. The result is written after the write-back, so a call
//! whose write set fails has the status of that error and nothing else of it
//! stays. An outcome that ends a call at once has the status that it has at the end
//! of a wait.

use super::status::{self, Request};
use super::{Cpu, Status, finish, succeeded};
use crate::capabilities::{CapabilityError, EntryRef, Handle, Tables};
use crate::context::{Bounds, Context};
use crate::creation::{CreationError, Step};
use crate::ipc::{IpcError, Returned};
use crate::lifecycle::LifecycleError;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::{self, SchedulerError};
use crate::waits::{self, Outcome, Party, VALUES, WaitReturn, Waits, WaitsError};
use crate::{CallTables, THREADS, lifecycle, vm};

/// The results of an operation that gives none.
pub(super) const NO_RESULTS: [u64; VALUES] = [0; VALUES];

/// The end of a call in its transition.
#[derive(Clone, Copy)]
pub(super) enum Ending {
    /// Success, with the values of `x1` to `x5`.
    Success([u64; VALUES]),
    /// A refusal by the dispatch or by the operation, or an outcome without values.
    Failure(Status),
    /// The thread waits; the settlement of its wait writes the result.
    Blocked,
    /// A step of a long operation, after which the thread makes the call again.
    Again,
    /// The step that marks the capability for its revocation: after its write-back
    /// the waits through the subtree are settled, and the thread makes the call again.
    Marked(EntryRef),
    /// The process of the thread has ended, and the thread gets no result.
    NoReturn,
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
    /// No write set is in progress, and the call may go on: the step of an operation
    /// that ends a process.
    Process(lifecycle::Step),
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
    Staged::Open(waited(objects, cpu, slept, now))
}

/// The end of `sleep`, `wait` or `wait_set_wait`, on the copies: the block of the
/// caller, the current thread, when its wait has begun.
pub(super) fn waited(
    objects: &mut ObjectTable<'_>,
    cpu: &mut Cpu<'_>,
    result: Result<WaitReturn, WaitsError>,
    now: u64,
) -> Result<Ending, Status> {
    let buffer = &mut cpu.buffers.buffer;
    match result {
        Ok(WaitReturn::Blocked) => {
            match scheduler::block(cpu.queues, cpu.ledger, objects, buffer, now) {
                Ok(()) => Ok(Ending::Blocked),
                Err(error) => Err(status::of_scheduler(error)),
            }
        }
        Ok(WaitReturn::Results(outcome)) => concluded(outcome),
        Err(error) => Err(status::of_waits(error)),
    }
}

/// The end of `call`, `receive` or `reply`, whose entry blocks the caller itself.
pub(super) fn returned(result: Result<Returned, IpcError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(Returned::Results(outcome)) => concluded(outcome),
        Ok(Returned::Blocked) => Ok(Ending::Blocked),
        Err(error) => Err(status::of_ipc(error)),
    })
}

/// The end of a call that ends at once with the outcome. One without values has
/// changed nothing, so its write set is discarded with its status.
fn concluded(outcome: Outcome) -> Result<Ending, Status> {
    match outcome {
        Outcome::Success(values) => Ok(Ending::Success(values)),
        _ => Err(status::of_outcome(outcome)),
    }
}

/// The readiness, on the copies, of the thread that the end of a wait or of a pause
/// gives, if it gives one.
pub(super) fn woken(
    objects: &mut ObjectTable<'_>,
    cpu: &mut Cpu<'_>,
    given: Result<Option<ObjectRef>, WaitsError>,
    now: u64,
) -> Result<(), Status> {
    let buffer = &mut cpu.buffers.buffer;
    match given {
        Ok(Some(thread)) => {
            match scheduler::enqueue(cpu.queues, cpu.ledger, objects, buffer, thread, now) {
                Ok(()) => Ok(()),
                Err(error) => Err(status::of_scheduler(error)),
            }
        }
        Ok(None) => Ok(()),
        Err(error) => Err(status::of_waits(error)),
    }
}

/// The end of `wait_set_add` or of `wait_set_remove`.
pub(super) fn registered(result: Result<(), WaitsError>) -> Result<Ending, Status> {
    match result {
        Ok(()) => Ok(Ending::Success(NO_RESULTS)),
        Err(error) => Err(status::of_waits(error)),
    }
}

/// The end of `copy` or of `derive`, whose result is the handle of the new
/// capability.
pub(super) fn placed(result: Result<Handle, CapabilityError>) -> Staged<'static> {
    Staged::Open(match result {
        Ok(handle) => Ok(Ending::Success([handle.0, 0, 0, 0, 0])),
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

/// The end of `exit` or of `kill`, whose entry has ended its write sets: its step, or
/// the refusal of a call that has changed nothing.
pub(super) fn left(result: Result<lifecycle::Step, LifecycleError>) -> Staged<'static> {
    match result {
        Ok(step) => Staged::Process(step),
        Err(error) => Staged::Closed(Ending::Failure(status::of_lifecycle(error))),
    }
}

/// The end of `query`, which writes nothing and whose results are those of its selector.
pub(super) fn answered(result: Result<lifecycle::Status, LifecycleError>) -> Staged<'static> {
    Staged::Closed(match result {
        Ok(lifecycle::Status::State {
            state,
            reason,
            code,
            cpu,
        }) => Ending::Success([state, reason, code, cpu, 0]),
        Ok(lifecycle::Status::Fault {
            cause,
            flags,
            ec,
            address,
        }) => Ending::Success([cause, flags, ec, address, 0]),
        Err(error) => Ending::Failure(status::of_lifecycle(error)),
    })
}

/// The end of `reap` or of `watch`, whose entry has ended its write set.
pub(super) fn settled_process(result: Result<(), LifecycleError>) -> Staged<'static> {
    Staged::Closed(match result {
        Ok(()) => Ending::Success(NO_RESULTS),
        Err(error) => Ending::Failure(status::of_lifecycle(error)),
    })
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
/// blocked call and for one that has ended its caller; and for a call made again the
/// `elr` moved back by 4, from the address after the `SVC` to the `SVC`. No other field
/// changes.
pub(super) fn write(context: &mut Context, bounds: &Bounds, ending: Ending) {
    let values = match ending {
        Ending::Success(v) => [Status::Ok.code(), v[0], v[1], v[2], v[3], v[4]],
        Ending::Failure(status) => [status.code(), 0, 0, 0, 0, 0],
        Ending::Blocked | Ending::NoReturn => return,
        Ending::Again | Ending::Marked(_) => {
            // An `elr` below 4 is outside the window, before and after.
            context.elr = context.elr.wrapping_sub(4);
            return;
        }
    };
    // A context that `validate` refuses keeps its registers. The return that
    // chooses its thread validates it again and ends its process.
    let _ = context.set_return_registers(bounds, values);
}
