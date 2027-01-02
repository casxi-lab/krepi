//! The steps of a return: the stop of a dispatch that is over, the choice of
//! the next thread, the end of a process whose context is refused, and the plan of
//! the return of the thread that runs.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The stop, the choice and the end of a process are transactions of their own,
//! which belong to no call: no status could show their failure, so it gives the
//! halt. The scheduler record then names the thread that runs, chosen now or before.

use super::{CODES, Cpu, ReturnPlan, Transition, finish, succeeded};
use crate::address_space::TablePool;
use crate::capabilities::Tables;
use crate::context::{Bounds, Context};
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::{self, Running, SchedulerError};
use crate::{CallTables, PROCESSES, SlotTables, THREADS, lifecycle, process_of, waits};

/// What the CPU does after a transition.
pub(super) enum Chosen {
    /// The thread of the current dispatch returns, whose saved context has passed
    /// `validate`.
    Runs(Running),
    /// No thread is ready, and the CPU waits.
    Idle,
    /// The halt.
    Halts,
}

/// What one round of the choice gives.
enum Round {
    /// The choice.
    Made(Chosen),
    /// The process of the current thread, whose saved context `validate` refuses.
    Refused(ObjectRef),
}

/// The choice of the thread to return to: the thread that runs, the wait or the halt.
/// A refused context ends its process, and the choice starts again, at most once for
/// each thread slot; the root, and one more refusal, give the halt. It takes the parts
/// of the kernel root, so that [`super::compose_return`] lends the root once after it,
/// for the plan.
pub(super) fn settled(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> Chosen {
    let mut refused = 0;
    while refused < THREADS {
        match round(objects, tables, slots, calls, cpu, bounds, now) {
            Round::Made(chosen) => return chosen,
            Round::Refused(process) => {
                if !refuse(objects, tables, slots, calls, cpu, bounds, process, now) {
                    return Chosen::Halts;
                }
            }
        }
        refused += 1;
    }
    match round(objects, tables, slots, calls, cpu, bounds, now) {
        Round::Made(chosen) => chosen,
        Round::Refused(_) => Chosen::Halts,
    }
}

/// One round of the choice: [`select`], and the check of the saved context of the thread
/// that runs then.
fn round(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> Round {
    let contexts = &mut slots.contexts;
    if !select(objects, tables, contexts, calls, cpu, bounds, now) {
        return Round::Made(Chosen::Halts);
    }
    match scheduler::running(cpu.queues) {
        Some(running) => checked(slots, running, bounds),
        None => Round::Made(Chosen::Idle),
    }
}

/// The check of the saved context of the thread that runs with the EL0 window. A thread
/// without a process gives the halt.
fn checked(slots: &SlotTables, running: Running, bounds: &Bounds) -> Round {
    match process_of(&slots.processes, running.thread) {
        Some(process) => {
            let context = &slots.contexts[running.thread.slot as usize];
            match context.validate(bounds) {
                Ok(()) => Round::Made(Chosen::Runs(running)),
                Err(_) => Round::Refused(process),
            }
        }
        None => Round::Made(Chosen::Halts),
    }
}

/// The end of the process of the current thread, whose saved context is refused: whether
/// it has left Alive or had before. The root halts the system, and so does an error.
fn refuse(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    process: ObjectRef,
    now: u64,
) -> bool {
    let (copies, w_copies) = (&mut cpu.working.ipc, &mut cpu.working.waits);
    let (ledger, queues, buffers) = (&mut *cpu.ledger, &mut *cpu.queues, &mut *cpu.buffers);
    let step = lifecycle::refused(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, &CODES,
        process, now,
    );
    match step {
        lifecycle::Step::NoReturn => true,
        _ => false,
    }
}

/// The stop of the current dispatch when its deadline is not later than `now` or
/// its reschedule flag is set, and the choice of the next when none runs then:
/// whether every write set passed.
pub(super) fn select(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> bool {
    match scheduler::running(cpu.queues) {
        Some(running) => {
            if running.deadline > now && !running.flag {
                return true;
            }
            if !preempt(objects, tables, contexts, calls, cpu, bounds, now) {
                return false;
            }
        }
        None => {}
    }
    let chosen = choose(objects, tables, contexts, calls, cpu, bounds, now);
    succeeded(&chosen)
}

/// `scheduler::preempt` in a write set of its own: whether both passed.
fn preempt(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> bool {
    let buffer = &mut cpu.buffers.buffer;
    let stopped = scheduler::preempt(cpu.queues, cpu.ledger, objects, buffer, now);
    let (stopped, point) = (succeeded(&stopped), FaultPoint::NONE);
    let written = finish(
        objects, tables, contexts, calls, cpu, bounds, stopped, point,
    );
    stopped && succeeded(&written)
}

/// `scheduler::choose` in a write set of its own, with the first deadline of the
/// waits as the external deadline. A write-back that fails, which no buffer that
/// was empty meets, is `InvalidState`.
pub(super) fn choose(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> Result<(), SchedulerError> {
    let external = match waits::first_deadline(&calls.waits, &cpu.working.waits) {
        Some(expiry) => Some(expiry.deadline),
        None => None,
    };
    let (ledger, buffer) = (&*cpu.ledger, &mut cpu.buffers.buffer);
    let chosen = scheduler::choose(cpu.queues, ledger, objects, buffer, now, external);
    let (passed, point) = (succeeded(&chosen), FaultPoint::NONE);
    let written = finish(objects, tables, contexts, calls, cpu, bounds, passed, point);
    match (chosen, written) {
        (Err(error), _) => Err(error),
        (Ok(_), Err(_)) => Err(SchedulerError::InvalidState),
        (Ok(_), Ok(())) => Ok(()),
    }
}

/// The return of the thread that runs on the CPU `cpu`, whose saved context
/// [`settled`] has checked. It adds the CPU to the CPU record of the address space of
/// the process. For a thread without a process, an address space or a segment of the
/// table pool, it gives the halt and changes nothing.
pub(super) fn plan<'r>(
    tables: TablePool,
    slots: &'r mut SlotTables,
    running: Running,
    cpu: u32,
) -> Transition<'r, 'static> {
    let process = match process_of(&slots.processes, running.thread) {
        Some(process) => process,
        None => return Transition::Halt,
    };
    let (thread, index) = (running.thread.slot as usize, process.slot as usize);
    if index >= PROCESSES {
        return Transition::Halt;
    }
    match (slots.spaces[index], tables.segment(process.slot)) {
        (Some(space), Some(base)) => {
            let mut joined = space;
            joined.join(cpu);
            slots.spaces[index] = Some(joined);
            Transition::Return(ReturnPlan {
                context: &mut slots.contexts[thread],
                ttbr0: joined.ttbr0(base),
                deadline: running.deadline,
            })
        }
        _ => Transition::Halt,
    }
}
