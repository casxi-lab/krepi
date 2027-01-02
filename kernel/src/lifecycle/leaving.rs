//! How a process leaves Alive: the checks of `exit`, `fault` and `kill`, phase 0 of its
//! destruction, and the death notifications that follow it.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! Phase 0 is one transaction. It ends the wait of the thread of the process, takes the
//! thread out of scheduling and, after the write-back, writes the record. The first
//! cause decides, since the checks let only an alive process through. Each registration
//! that the record held then gives its death notification, in a transaction of its own,
//! in the order of the positions. An error of phase 0 leaves every state as it was. One
//! of a later transaction, which no contract allows, is the step [`Step::Failed`].

use super::records::{self, End, Standing};
use super::{
    FaultRecord, LifecycleError, Registration, Step, WATCH_SLOTS, destruction, errors, transaction,
};
use crate::address_space::Asids;
use crate::capabilities::{Handle, Rights, Tables};
use crate::context::Bounds;
use crate::ipc::{self, Codes, IpcCopies, SettleOutcome};
use crate::ledger::Ledger;
use crate::objects::{
    FaultPoint, ObjectKind, ObjectRef, ObjectTable, Occupant, Pool, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues};
use crate::vm;
use crate::waits::{self, WaitCopies, WaitKind};
use crate::{Buffers, CallTables, Segments, SlotTables, names, thread_of};

/// The largest exit code, which has 32 bits.
const EXIT_CODE_MAX: u64 = 0xffff_ffff;

/// An alive process that is to leave Alive, as its checks have fixed it.
#[derive(Clone, Copy)]
pub(super) struct Leaver {
    /// The process.
    process: ObjectRef,
    /// Its thread.
    thread: ObjectRef,
    /// Whether the thread is the current thread, which then does not return.
    current: bool,
}

/// What the state of a process lets a cause do.
enum Aim {
    /// The process is the root: the system halts.
    Halt,
    /// It is alive: it leaves Alive.
    Leave(Leaver),
    /// It is dying.
    Dying,
    /// It is dead.
    Dead,
    /// The reference is not live.
    Absent,
}

/// The alive process with its thread, or `InvalidState` without one, although every
/// process has a thread until its reap. It writes nothing.
pub(super) fn leaver(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    queues: &RunQueues,
    process: ObjectRef,
) -> Result<Leaver, LifecycleError> {
    // Without a thread the slot is beyond the pool.
    let slot = thread_of(&slots.processes, process) as u32;
    match objects.occupant(Pool::Thread, slot) {
        Some(Occupant { reference, .. }) => Ok(Leaver {
            process,
            thread: reference,
            current: runs(queues, reference),
        }),
        None => Err(LifecycleError::InvalidState),
    }
}

/// Whether the thread is the current thread.
fn runs(queues: &RunQueues, thread: ObjectRef) -> bool {
    match scheduler::running(queues) {
        Some(running) => names(Some(running.thread), thread),
        None => false,
    }
}

/// The checks that every cause makes of the process: whether it is the root, then its
/// state, then the thread of an alive one. They write nothing.
fn aim(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    queues: &RunQueues,
    process: ObjectRef,
) -> Result<Aim, LifecycleError> {
    let resolved = objects.resolve(process, ObjectKind::Process);
    match records::standing(&slots.records, process.slot, resolved) {
        Standing::Root => Ok(Aim::Halt),
        Standing::Alive => Ok(Aim::Leave(leaver(objects, slots, queues, process)?)),
        Standing::Dying => Ok(Aim::Dying),
        Standing::Dead => Ok(Aim::Dead),
        Standing::Absent => Ok(Aim::Absent),
    }
}

/// The body of [`super::exit`], with the fault-injection point `point` of phase 0.
pub(super) fn exit(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    code: u64,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    if code > EXIT_CODE_MAX {
        return Err(LifecycleError::InvalidExitCode);
    }
    let cause = End::Exit(code as u32);
    leave_own(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        process, cause, now, point,
    )
}

/// The body of [`super::fault`], with the fault-injection point `point` of phase 0. An
/// error of the checks or of phase 0 is the step [`Step::Failed`] as well.
pub(super) fn fault(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    record: FaultRecord,
    now: u64,
    point: FaultPoint,
) -> Step {
    let cause = End::Fault(record);
    let left = leave_own(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        process, cause, now, point,
    );
    match left {
        Ok(step) => step,
        Err(error) => Step::Failed(error),
    }
}

/// The end of the process of the current thread for the cause: the halt for the root,
/// phase 0 with its death notifications for an alive process, and no change for any
/// other. In the last two cases the thread does not return.
fn leave_own(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    cause: End,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let step = Step::NoReturn;
    match aim(objects, slots, queues, process)? {
        Aim::Halt => Ok(Step::Halt),
        Aim::Leave(leaver) => leave(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, leaver, cause, step, now, point,
        ),
        Aim::Dying | Aim::Dead | Aim::Absent => Ok(step),
    }
}

/// The body of [`super::kill`], with the fault-injection point `point` of the first
/// transaction. `asids`, `frames` and `segments` are for a step of the destruction of a
/// dying process.
pub(super) fn kill(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    asids: &mut Asids,
    frames: &mut vm::Pool<'_>,
    segments: Segments<'_>,
    caller: ObjectRef,
    process: Handle,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (kind, rights) = (ObjectKind::Process, Rights::CONTROL);
    let target = errors::found(tables.lookup(objects, caller, process, kind, rights))?;
    match aim(objects, slots, queues, target)? {
        Aim::Halt => Ok(Step::Halt),
        Aim::Leave(leaver) => killed(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, leaver, now, point,
        ),
        Aim::Dying => destruction::step(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, asids, frames, segments, target, now, point,
        ),
        Aim::Dead => Ok(Step::Done),
        // The lookup has just found the process live.
        Aim::Absent => Err(LifecycleError::InvalidState),
    }
}

/// The process leaves Alive by its kill or by a step of the destruction of its owner: the
/// call is made again, or does not return when the thread of the process is the current one.
pub(super) fn killed(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    leaver: Leaver,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let step = if leaver.current {
        Step::NoReturn
    } else {
        Step::Again
    };
    let cause = End::Kill;
    leave(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        leaver, cause, step, now, point,
    )
}

/// The process leaves Alive for the cause: phase 0 and then its death notifications,
/// after which it gives `step`, or [`Step::Failed`] of a notification that failed. Its
/// error is that of phase 0, after which nothing is written.
fn leave(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    leaver: Leaver,
    cause: End,
    step: Step,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let taken = phase_zero(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        leaver, cause, now, point,
    )?;
    let notified = notify(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        taken, now,
    );
    match notified {
        Ok(()) => Ok(step),
        Err(error) => Ok(Step::Failed(error)),
    }
}

/// The transaction of phase 0: the end of the thread and, after the write-back, the
/// record. It gives the registrations that the record held. It writes at most 16 items,
/// and at most 5 for the current thread.
fn phase_zero(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    leaver: Leaver,
    cause: End,
    now: u64,
    point: FaultPoint,
) -> Result<[Registration; WATCH_SLOTS], LifecycleError> {
    let buffer = &mut buffers.buffer;
    let made = stage_phase_zero(
        objects, calls, ledger, queues, buffer, copies, w_copies, leaver, now,
    );
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )?;
    let slot = leaver.process.slot;
    Ok(records::leave(&mut slots.records, slot, cause))
}

/// The items of phase 0, on the copies: the slot of the process, which stands for its
/// record, and those of the end of its thread.
pub(super) fn stage_phase_zero(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    leaver: Leaver,
    now: u64,
) -> Result<(), LifecycleError> {
    let key = WriteKey::Slot(Pool::Process, leaver.process.slot);
    let thread = leaver.thread;
    let staged = errors::staged(buffer.stage(objects, key));
    let ended = end_thread(
        objects, calls, ledger, queues, buffer, copies, w_copies, thread, now,
    );
    errors::first(staged, ended)
}

/// The end of the wait of the thread and then its removal from scheduling, on the
/// copies. The end of a delivered call charges the current dispatch when that runs on
/// the context that the thread lent.
fn end_thread(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    thread: ObjectRef,
    now: u64,
) -> Result<(), LifecycleError> {
    end_wait(
        objects, calls, ledger, queues, buffer, copies, w_copies, thread, now,
    )?;
    match scheduler::remove(queues, ledger, objects, buffer, thread, now) {
        Ok(()) => Ok(()),
        Err(error) => Err(errors::of_scheduler(error)),
    }
}

/// The end, on the copies, of what the thread waits for, without a result. The module
/// `ipc` ends a receive, and a call with the withdrawal of the context that it lent; the
/// module `waits` ends every other wait or a pause, and changes nothing for a thread with
/// neither.
fn end_wait(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    thread: ObjectRef,
    now: u64,
) -> Result<(), LifecycleError> {
    let waits = &calls.waits;
    match waits.waiting(w_copies, thread).kind {
        WaitKind::Call | WaitKind::Receive => {
            let cancelled = SettleOutcome::Cancelled;
            errors::settled(ipc::settle(
                &calls.ipc, copies, waits, w_copies, queues, ledger, objects, buffer, thread,
                cancelled, now,
            ))
        }
        WaitKind::None | WaitKind::Notification | WaitKind::WaitSet | WaitKind::Sleep => {
            match waits::cancel(waits, w_copies, objects, buffer, thread) {
                Ok(()) => Ok(()),
                Err(error) => Err(errors::of_waits(error)),
            }
        }
    }
}

/// The death notifications of the registrations `taken`, in the order of the positions,
/// each in a transaction of its own. The first error ends them.
fn notify(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    taken: [Registration; WATCH_SLOTS],
    now: u64,
) -> Result<(), LifecycleError> {
    let mut index = 0;
    while index < WATCH_SLOTS {
        let watch = taken[index];
        notify_one(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, watch, now,
        )?;
        index += 1;
    }
    Ok(())
}

/// The death notification of one registration, and nothing for a position without one or
/// for a notification that has been released. It follows the write-back of phase 0, so it
/// has no fault-injection point.
fn notify_one(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    watch: Registration,
    now: u64,
) -> Result<(), LifecycleError> {
    let (target, bits, none) = (watch.notification, watch.bits, FaultPoint::NONE);
    match objects.resolve(target, ObjectKind::Notification) {
        Ok(_) => transaction::signal(
            objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds,
            codes, target, bits, now, none,
        ),
        Err(_) => Ok(()),
    }
}
