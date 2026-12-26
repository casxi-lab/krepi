//! The test composition of scheduling: three functions that compose the
//! entries of the objects, budget-ledger and scheduler components for a test
//! image of QEMU virt, the occupation of a thread slot with the admission of
//! its thread, the selection and the preemption, each with the write-back or
//! the discard of its write sets.
//!
//! Feature: krepi.kernel.scheduling
//!
//! Only the test image of budgets and scheduling calls the module, while the
//! core composes these entries in the boot of the root alone; no production
//! code calls it, and
//! it is removed once the modules `creation` and `dispatch` compose them.
//! The module is in layer 6 of the core: it refers to `objects`, `ledger`
//! and `scheduler`. It is outside the roles of the provable Rust subset, and
//! it keeps the mechanical checks of the subset, as every listed file does;
//! its functions are rows of the scheduler contract's entry points and open
//! obligations, and its value types are its own, so that no `pub(crate)`
//! type of another module leaves the core.
//!
//! The image holds [`Buffers`], the write-set buffer and the audit counters
//! of its CPU, in a zeroed static, which is an empty buffer and counters of
//! 0, and lends it by `&mut` with the ledger, the scheduler record and the
//! object table to one function at a time. Each function writes a write set
//! back with the copies of the ledger and of the scheduler record when all
//! its entries pass, and otherwise discards the three, so the buffer is
//! empty between two calls. Each write set holds at most six items, within
//! the capacity of the buffer. The write-back increases the audit counters;
//! the objects contract publishes them by a Release store for a reader on
//! another CPU, which one CPU does not have, so the module makes none.
//!
//! [`spawn`] is not `Composed.spawn` of the specification of the budget
//! ledger, which occupies the thread slot and admits its thread in one step.
//! A reference to a slot that the buffer occupies before its write-back does
//! not resolve for the entries of the ledger and the scheduler, so, as the
//! boot of the root does, it admits after a write-back, with up to three
//! write sets: the first occupies the lowest free slot of the ordinary range
//! of the thread pool for the kernel domain and is written back; the second
//! admits the thread with `ledger::admit` and then `scheduler::admit`, with
//! the first of their errors in the order of the scheduler contract's
//! errors; when the admission fails, the second is discarded and a third
//! releases the slot. A refused spawn therefore leaves the slot free at a
//! generation one higher, and the audit counters of the thread pool with one
//! occupation and one release more. The boot of the root excludes the errors
//! of the admission before its first write instead.

#[cfg(test)]
mod tests;

use crate::ledger::{self, Admitter, Amounts, Class, Ledger, LedgerError};
use crate::objects::{
    AllocClass, Audit, FaultPoint, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable,
    Pool, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues, SchedulerError, Selection};

/// The write-set buffer and the audit counters of the CPU, which the test
/// image lends to the functions of this module. Its fields are private, and
/// the layout is that of C: zeroed storage holds an empty buffer, as the
/// objects component states for its buffer, and audit counters of 0, which
/// hold integers alone.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
}

/// A thread: the pool number, the slot number and the generation of its
/// reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Thread {
    /// The number of the thread pool.
    pub pool: u64,
    /// The number of the slot.
    pub slot: u32,
    /// The generation.
    pub generation: u64,
}

/// The priority class of a thread or of its ceiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Priority {
    /// The highest class.
    Control,
    /// The middle class.
    Interactive,
    /// The lowest class.
    Background,
}

/// One amount for each class, in ticks: the budget of the class of the
/// thread and its holdings of the classes below it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Holdings {
    /// The amount of the class control.
    pub control: u64,
    /// The amount of the class interactive.
    pub interactive: u64,
    /// The amount of the class background.
    pub background: u64,
}

/// What [`choose`] gives: the thread that runs with the deadline of its
/// dispatch, or an idle CPU with its wake time, if it has one; each deadline
/// is also the timer deadline, in the virtual count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The chosen thread and the deadline of its dispatch.
    Thread(Thread, u64),
    /// An idle CPU and its wake time.
    Idle(Option<u64>),
}

/// The error of a function of this module: that of the component whose
/// entry refused, as the entry gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RigError {
    /// An error of the object table.
    Objects(ObjectError),
    /// An error of the budget ledger.
    Ledger(LedgerError),
    /// An error of the scheduler.
    Scheduler(SchedulerError),
}

/// `spawn(pool, creator, class, holdings, ceiling, now)`: a new thread in
/// the thread pool of the number `pool`, admitted at `now` by `creator`
/// with `holdings`, the class `class` and the ceiling `ceiling`, or, without
/// a creator, by the kernel domain as the root's thread, of the class and
/// the ceiling control with every unallocated holding, whatever `class`,
/// `holdings` and `ceiling` say. It writes the write sets of the module
/// documentation and gives the thread, or `PoolExhausted` of the objects
/// component without a free slot, or the first error of the admission,
/// after the release of the slot.
// The function takes the state of the CPU and the arguments of the
// admission one by one.
#[allow(clippy::too_many_arguments)]
pub fn spawn(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    pool: u64,
    creator: Option<Thread>,
    class: Priority,
    holdings: Holdings,
    ceiling: Priority,
    now: u64,
) -> Result<Thread, RigError> {
    let level = |priority| match priority {
        Priority::Control => Class::Control,
        Priority::Interactive => Class::Interactive,
        Priority::Background => Class::Background,
    };
    let (admitter, class, ceiling) = match creator {
        None => (Admitter::Kernel, Class::Control, Class::Control),
        Some(creator) => {
            let reference = ObjectRef {
                pool: creator.pool,
                slot: creator.slot,
                generation: creator.generation,
            };
            (Admitter::Creator(reference), level(class), level(ceiling))
        }
    };
    let amounts = Amounts {
        control: holdings.control,
        interactive: holdings.interactive,
        background: holdings.background,
    };
    let Buffers { buffer, audit } = buffers;
    let slot = table
        .choose(pool, AllocClass::Ordinary)
        .map_err(RigError::Objects)?;
    let keys = [
        WriteKey::Slot(Pool::Thread, slot),
        WriteKey::Counts(Pool::Thread),
    ];
    for key in keys {
        if let Err(error) = buffer.stage(table, key) {
            buffer.discard();
            return Err(RigError::Objects(error));
        }
    }
    let thread = match table.occupy(buffer, pool, slot, ObjectOwner::Kernel) {
        Ok(thread) => thread,
        Err(error) => {
            buffer.discard();
            return Err(RigError::Objects(error));
        }
    };
    buffer
        .commit(table, audit, FaultPoint::NONE)
        .map_err(RigError::Objects)?;
    let carved = ledger::admit(
        ledger, table, buffer, admitter, thread, class, amounts, ceiling, now,
    );
    let admitted = scheduler::admit(
        queues, ledger, table, buffer, admitter, thread, class, ceiling, now,
    );
    // The form of the amounts comes first, then the references, the state
    // and the class of the scheduler, then the holdings of the ledger.
    let refused = match (carved, admitted) {
        (Err(LedgerError::InvalidConfiguration), _) => {
            RigError::Ledger(LedgerError::InvalidConfiguration)
        }
        (_, Err(error)) => RigError::Scheduler(error),
        (Err(error), Ok(())) => RigError::Ledger(error),
        (Ok(()), Ok(())) => {
            return match buffer.commit(table, audit, FaultPoint::NONE) {
                Ok(()) => {
                    ledger.commit();
                    queues.commit();
                    Ok(Thread {
                        pool: thread.pool,
                        slot: thread.slot,
                        generation: thread.generation,
                    })
                }
                Err(error) => {
                    ledger.discard();
                    queues.discard();
                    Err(RigError::Objects(error))
                }
            };
        }
    };
    buffer.discard();
    ledger.discard();
    queues.discard();
    for key in keys {
        if let Err(error) = buffer.stage(table, key) {
            buffer.discard();
            return Err(RigError::Objects(error));
        }
    }
    if let Err(error) = table.release(buffer, thread, ObjectKind::Thread) {
        buffer.discard();
        return Err(RigError::Objects(error));
    }
    buffer
        .commit(table, audit, FaultPoint::NONE)
        .map_err(RigError::Objects)?;
    Err(refused)
}

/// `choose(now, external)`: `scheduler::choose` in a write set of its own,
/// written back when it passes, with the thread that runs or the idle CPU,
/// and discarded with its error otherwise.
pub fn choose(
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    now: u64,
    external: Option<u64>,
) -> Result<Choice, RigError> {
    let Buffers { buffer, audit } = buffers;
    let selection = match scheduler::choose(queues, ledger, table, buffer, now, external) {
        Ok(selection) => selection,
        Err(error) => {
            buffer.discard();
            queues.discard();
            return Err(RigError::Scheduler(error));
        }
    };
    if let Err(error) = buffer.commit(table, audit, FaultPoint::NONE) {
        queues.discard();
        return Err(RigError::Objects(error));
    }
    queues.commit();
    Ok(match selection {
        Selection::Thread(thread, deadline) => Choice::Thread(
            Thread {
                pool: thread.pool,
                slot: thread.slot,
                generation: thread.generation,
            },
            deadline,
        ),
        Selection::Idle(wake) => Choice::Idle(wake),
    })
}

/// `preempt(now)`: `scheduler::preempt` in a write set of its own, with the
/// charge of the dispatch to the ledger, written back when it passes and
/// discarded with its error otherwise.
pub fn preempt(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    now: u64,
) -> Result<(), RigError> {
    let Buffers { buffer, audit } = buffers;
    if let Err(error) = scheduler::preempt(queues, ledger, table, buffer, now) {
        buffer.discard();
        ledger.discard();
        queues.discard();
        return Err(RigError::Scheduler(error));
    }
    if let Err(error) = buffer.commit(table, audit, FaultPoint::NONE) {
        ledger.discard();
        queues.discard();
        return Err(RigError::Objects(error));
    }
    ledger.commit();
    queues.commit();
    Ok(())
}
