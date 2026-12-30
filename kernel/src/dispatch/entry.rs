//! The body of a transition: the settlement of the expired waits, the class of
//! the event, and the operation of a system call up to its result.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The current thread is read from the scheduler record after the settlements
//! and before the operation, since `yield` and a `sleep` that blocks end its
//! dispatch. The result goes to the thread that was read.

use super::operations::{self, Ending, Staged};
use super::{
    Call, Cpu, Event, Lent, Status, Transition, compose_return, finish, succeeded, syscall, window,
};
use crate::address_space::{self, Exception};
use crate::capabilities::{Handle, Tables};
use crate::context::{Bounds, Context};
use crate::ipc::{self, SettleOutcome, SettleResult};
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::{self, RunQueues};
use crate::waits::{self, Expiry, Outcome, Party, VALUES, WaitCopies, WaitKind, Waits};
use crate::{CallTables, KernelRoot, SlotTables, THREADS, creation};

/// What an event asks for.
enum Caught {
    /// The halt.
    Halt,
    /// Nothing but the return.
    Interrupt,
    /// The system call of the current thread, or the status that refuses it.
    Call(Party, Result<Call, Status>),
}

/// The body of [`super::entry()`], with the fault-injection point `point` of the
/// write set of the operation.
pub(super) fn transition<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    lent: Lent<'_>,
    event: Event,
    now: u64,
    point: FaultPoint,
) -> Transition<'r> {
    let bounds = match window() {
        Ok(bounds) => bounds,
        Err(_) => return Transition::Halt,
    };
    let settled = settle_expired(
        &mut root.objects,
        &mut root.capabilities,
        &mut root.slots.contexts,
        root.calls,
        cpu,
        &bounds,
        now,
    );
    if !settled {
        return Transition::Halt;
    }
    let (caller, call) = match caught(cpu.queues, root.slots, event) {
        Caught::Halt => return Transition::Halt,
        Caught::Interrupt => return compose_return(root, cpu, now),
        Caught::Call(caller, call) => (caller, call),
    };
    let process = caller.process;
    let (objects, buffer) = (&mut root.objects, &mut cpu.buffers.buffer);
    let staged = match call {
        Err(status) => Staged::Closed(Ending::Failure(status)),
        Ok(Call::Yield) => {
            let yielded = scheduler::yield_now(cpu.queues, cpu.ledger, objects, buffer, now);
            operations::yielded(yielded)
        }
        Ok(Call::Sleep { deadline }) => {
            operations::sleep(objects, &root.calls.waits, cpu, caller, deadline, now)
        }
        Ok(Call::Copy { source, slot }) => {
            let source = Handle(source);
            let copied = (root.capabilities).copy(objects, buffer, process, source, slot);
            operations::placed(copied)
        }
        Ok(Call::Derive {
            source,
            rights,
            slot,
            badge,
        }) => {
            let (tables, source) = (&mut root.capabilities, Handle(source));
            let derived = tables.derive(objects, buffer, process, source, rights, slot, badge);
            operations::placed(derived)
        }
        Ok(Call::Close { handle }) => {
            let closed = (root.capabilities).close(objects, buffer, process, Handle(handle));
            operations::closed(closed)
        }
        Ok(Call::Revoke { handle }) => {
            let revoked = (root.capabilities).revoke(objects, buffer, process, Handle(handle));
            operations::revoked(revoked)
        }
        Ok(Call::CreateEndpoint {
            create,
            thread,
            slot,
        }) => {
            let (create, thread) = (Handle(create), Handle(thread));
            let copies = &mut cpu.working.ipc;
            operations::created(creation::create_endpoint(
                root, copies, buffer, process, create, thread, slot,
            ))
        }
        Ok(Call::CreateNotification { create, slot }) => {
            let create = Handle(create);
            operations::created(creation::create_notification(
                root, buffer, process, create, slot,
            ))
        }
        Ok(Call::SpawnBegin {
            create,
            slots_and_masks,
            page_shares,
            object_shares,
            image,
        }) => operations::spawned(creation::spawn_begin(
            root,
            cpu.buffers,
            lent.images,
            process,
            Handle(create),
            slots_and_masks,
            page_shares,
            object_shares,
            image,
        )),
        Ok(Call::SpawnSegment {
            offset,
            file_bytes,
            address,
            memory_bytes,
            flags,
        }) => operations::spawned(creation::spawn_segment(
            root,
            cpu.buffers,
            process,
            offset,
            file_bytes,
            address,
            memory_bytes,
            flags,
        )),
        Ok(Call::SpawnGrant {
            source,
            rights,
            slot,
        }) => {
            let source = Handle(source);
            operations::spawned(creation::spawn_grant(
                root,
                cpu.buffers,
                process,
                source,
                rights,
                slot,
            ))
        }
        Ok(Call::SpawnAbort) => {
            operations::spawned(creation::spawn_abort(root, cpu.buffers, process))
        }
    };
    let ending = operations::end(
        &mut root.objects,
        &mut root.capabilities,
        &mut root.slots.contexts,
        root.calls,
        cpu,
        &bounds,
        staged,
        point,
    );
    let context = &mut root.slots.contexts[caller.thread.slot as usize];
    operations::write(context, &bounds, ending);
    compose_return(root, cpu, now)
}

/// What the event asks for. An exception needs a current thread with a process:
/// without one, at a vector that takes no entry from EL0, and for a user fault,
/// every class but `Svc` and `Irq`, it is the halt. An interrupt needs no rule:
/// the return compares the time with the deadline of the dispatch.
fn caught(queues: &RunQueues, slots: &SlotTables, event: Event) -> Caught {
    let (vector, esr) = match event {
        Event::Exception { vector, esr, .. } => (vector, esr),
        Event::Pending { .. } | Event::Wake { .. } => return Caught::Interrupt,
    };
    let caller = match current(queues, &slots.processes) {
        Some(caller) => caller,
        None => return Caught::Halt,
    };
    match address_space::classify(vector, esr) {
        Some((Exception::Irq, _)) => Caught::Interrupt,
        Some((Exception::Svc, _)) => {
            let registers = registers(&slots.contexts[caller.thread.slot as usize]);
            // The immediate is the low 16 bits of the syndrome of an `SVC`.
            Caught::Call(caller, syscall((esr & 0xffff) as u16, &registers))
        }
        Some(_) | None => Caught::Halt,
    }
}

/// The current thread with its process, or none without a dispatch or without a
/// process.
pub(super) fn current(
    queues: &RunQueues,
    processes: &[Option<ObjectRef>; THREADS],
) -> Option<Party> {
    let thread = match scheduler::running(queues) {
        Some(running) => running.thread,
        None => return None,
    };
    match operations::process_of(processes, thread) {
        Some(process) => Some(Party { thread, process }),
        None => None,
    }
}

/// The registers `x0` to `x8` of a call, as the entry from EL0 saved them.
fn registers(context: &Context) -> [u64; 9] {
    let x = &context.x;
    [x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]]
}

/// Settles every wait whose deadline is not later than `now`, in the order of
/// the deadline table and each in a write set of its own, and gives whether
/// every settlement passed. A thread has at most one wait, and a settlement that
/// passes ends one, so one for each thread slot leaves none.
fn settle_expired(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> bool {
    let mut settled = 0;
    while settled < THREADS {
        let expiry = match expired(&calls.waits, &cpu.working.waits, now) {
            Some(expiry) => expiry,
            None => return true,
        };
        let ended = match expiry.kind {
            WaitKind::Call | WaitKind::Receive => end_call(objects, calls, cpu, expiry, now),
            WaitKind::Sleep => {
                let outcome = Outcome::Success([0; VALUES]);
                end_wait(objects, &calls.waits, cpu, expiry, outcome, now)
            }
            WaitKind::Notification | WaitKind::WaitSet => {
                end_wait(objects, &calls.waits, cpu, expiry, Outcome::Timeout, now)
            }
            // A thread without a wait is not in the deadline table.
            WaitKind::None => false,
        };
        let point = FaultPoint::NONE;
        let written = finish(objects, tables, contexts, calls, cpu, bounds, ended, point);
        if !ended || !succeeded(&written) {
            return false;
        }
        settled += 1;
    }
    true
}

/// The first wait of the deadline table when its deadline is not later than
/// `now`.
fn expired(waits: &Waits, copies: &WaitCopies, now: u64) -> Option<Expiry> {
    match waits::first_deadline(waits, copies) {
        Some(expiry) => {
            if expiry.deadline <= now {
                Some(expiry)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The end of a wait of the module `waits` with `outcome`, on the copies, and
/// the readiness of its thread: whether both passed. A wait that has ended
/// already, which the deadline table does not hold, would stay in it, so it
/// counts as a failure.
fn end_wait(
    objects: &mut ObjectTable<'_>,
    waits: &Waits,
    cpu: &mut Cpu<'_>,
    expiry: Expiry,
    outcome: Outcome,
    now: u64,
) -> bool {
    let (copies, buffer) = (&mut cpu.working.waits, &mut cpu.buffers.buffer);
    let (thread, generation) = (expiry.thread, expiry.generation);
    match waits::complete(waits, copies, objects, buffer, thread, generation, outcome) {
        Ok(Some(thread)) => {
            let queued = scheduler::enqueue(cpu.queues, cpu.ledger, objects, buffer, thread, now);
            succeeded(&queued)
        }
        Ok(None) | Err(_) => false,
    }
}

/// The end of a call or of a receive with a timeout, on the copies, which makes
/// its thread ready itself: whether it passed. A thread without such a wait
/// counts as a failure, as in [`end_wait`].
fn end_call(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    expiry: Expiry,
    now: u64,
) -> bool {
    let settled = ipc::settle(
        &calls.ipc,
        &mut cpu.working.ipc,
        &calls.waits,
        &mut cpu.working.waits,
        cpu.queues,
        cpu.ledger,
        objects,
        &mut cpu.buffers.buffer,
        expiry.thread,
        SettleOutcome::Timeout,
        now,
    );
    match settled {
        Ok(SettleResult::Settled) => true,
        Ok(SettleResult::None) | Err(_) => false,
    }
}
