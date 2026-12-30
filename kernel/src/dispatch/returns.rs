//! The steps of a return: the stop of a dispatch that is over, the choice of
//! the next thread, and the plan of the return of the thread that runs.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The stop and the choice are write sets of their own, which belong to no call:
//! no status could show their failure, so it gives the halt. The scheduler
//! record then names the thread that runs, chosen now or before.

use super::operations::process_of;
use super::{Cpu, ReturnPlan, Transition, finish, succeeded};
use crate::address_space::TablePool;
use crate::capabilities::Tables;
use crate::context::{Bounds, Context};
use crate::objects::{FaultPoint, ObjectTable};
use crate::scheduler::{self, Running, SchedulerError};
use crate::{CallTables, PROCESSES, SlotTables, THREADS, waits};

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

/// The return of the thread that runs on the CPU `cpu`, whose saved context has
/// passed `validate` with the EL0 window. It adds the CPU to the CPU record of
/// the address space of the process. For a refused context, and for a thread
/// without a process, an address space or a segment of the table pool, it gives
/// the halt and changes nothing.
pub(super) fn plan<'r>(
    tables: TablePool,
    slots: &'r mut SlotTables,
    running: Running,
    cpu: u32,
    bounds: &Bounds,
) -> Transition<'r, 'static> {
    let process = match process_of(&slots.processes, running.thread) {
        Some(process) => process,
        None => return Transition::Halt,
    };
    let (thread, index) = (running.thread.slot as usize, process.slot as usize);
    if index >= PROCESSES {
        return Transition::Halt;
    }
    match slots.contexts[thread].validate(bounds) {
        Ok(()) => {}
        Err(_) => return Transition::Halt,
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
