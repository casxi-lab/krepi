//! The scheduler of each CPU: three priority classes with a FIFO run queue
//! for each; the selection of the thread that runs and the deadline of its
//! dispatch; time slices; preemption at the deadline and by the reschedule
//! flag; the stops of a dispatch, each charged to the budget ledger;
//! blocking, readiness and removal; the checks of admission and of the time
//! slice; and the copies through which the write entries change the record.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The rules are those of `docs/domains/scheduling/scheduler/contract.md`.
//! The module is in layer 5 of the core: it refers to `objects`, for the
//! references, their resolution and the write sets, and to `ledger`, for the
//! classes, the dispatch credit and the charge of a dispatch. Every entry but
//! [`validate_parameters`], [`RunQueues::new`] and the two reads of the record,
//! [`running`] and [`timer`], takes the scheduler record
//! of the executing CPU and its budget ledger, the object table by `&`, with
//! which it resolves its thread references and calls the ledger, and the
//! write-set buffer of the CPU. Every entry makes all its checks before its
//! first write and returns the first error of its order; a refused entry
//! changes no field of the record, no scheduling state and no budget record.
//! `check_class` is no entry: it makes one check of `admit` alone, takes no
//! write-set buffer and writes nothing.
//!
//! The state of the component, as the contract's state fields classify it:
//!
//! - The run queues, the current dispatch with its start, deadline and
//!   context, the timer deadline and the reschedule flag are per-CPU fields
//!   of the scheduler record, the [`RunQueues`] that the per-CPU record of
//!   the architecture crate holds and lends by `&mut`, with interrupts
//!   masked, to one entry at a time. The write-back of the write set is
//!   their linearization point; they are not published, since their single
//!   owner never changes, and another CPU would ask for a change through the
//!   pending queue of the CPU, which does not exist with one CPU.
//! - The scheduling state of each thread, its state, the class of the queue
//!   that holds it, its link and its time slice left, is per-thread. It is
//!   not in the thread slot of the objects component: the record keeps a
//!   table of it by slot number, each entry with the reference of the thread
//!   that it describes, so that an entry of another generation reads as a
//!   new thread. The table holds `RECORDS` entries, as the record table of
//!   the budget ledger does: a slot beyond it reads as new and a write there
//!   changes nothing, so a thread pool of at most `RECORDS` slots is a
//!   premise of the composition. Its owner is the CPU that runs the thread,
//!   the CPU whose run queue holds it, or the object that it waits on; with
//!   one CPU the executing CPU holds every token. The write-back is its
//!   linearization point, and the release of the token of the object whose
//!   completion makes it ready publishes it at a handover.
//! - The time slice in ticks is per-CPU and read-only after boot: only
//!   [`RunQueues::new`], before any entry from EL0, writes it.
//!
//! A write entry changes the copies that the record keeps for the write set
//! in progress, up to the capacity of a write-set buffer, and stages each
//! item in the caller's buffer, a thread slot by its key and the record of
//! the CPU by a key of another component that this module numbers, so that
//! the buffer counts the items that the contract lists; a write set within
//! that capacity is a premise of the composition. The composer calls
//! `RunQueues::commit` or `RunQueues::discard` with the commit or the
//! discard of its buffer and of the ledger. Every entry reads the record
//! through the copies and the ledger through its entries, which read its
//! copies, so it sees the changes of the write set in progress.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) with one exception that its
//! contract states. The entries hold no branch: they resolve, read the
//! ledger, stage their keys and pass the results as values to a function of
//! a submodule that checks and writes. One function calls an entry of the
//! ledger, which takes the object table, in a loop: the walk of a run queue,
//! which reads the credit of each thread that it passes; the pinned tools
//! reject such a function, and the module has no proof target yet. The three
//! classes are written out one by one; classes are compared by level,
//! references field by field, never with a derived method.

// The subset writes a `match` or a comparison where Clippy suggests a
// library function without a model or a shape that the pinned tools reject;
// the entries take the state of the CPU and their arguments one by one.
#![allow(
    clippy::implicit_saturating_sub,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod copies;
mod parameters;
mod queues;
mod readiness;
mod selection;
mod stops;

#[cfg(test)]
mod tests;

use crate::ledger::{self, Admitter, Class, Ledger, RECORDS};
use crate::objects::{ObjectKind, ObjectRef, ObjectTable, WRITE_SET_CAPACITY, WriteSet};

/// `PRIORITIES` = 3: the priority classes, control, interactive and
/// background, those of `ledger::Class` in its order.
// The three classes are written out one by one; the constant names their
// number for the work bounds.
#[allow(dead_code)]
pub(crate) const PRIORITIES: usize = 3;

/// The scheduling states that the copies hold: the capacity of a write-set
/// buffer.
const STAGE: usize = WRITE_SET_CAPACITY;

/// The platform parameters of a board in microseconds that the scheduler
/// checks with [`validate_parameters`]: `TIME_SLICE` and `REPLENISH_PERIOD`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    /// `TIME_SLICE`, the time slice of a dispatch.
    pub time_slice: u64,
    /// `REPLENISH_PERIOD`, the period, which `Ledger::new` checks.
    pub replenish_period: u64,
}

/// An error of the scheduler: the rule that the input breaks, as the error
/// table of the contract names it, in the order of that table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchedulerError {
    /// A time slice below 1 tick, or not below the period.
    InvalidConfiguration,
    /// A reference of another pool than the thread pool.
    WrongPool,
    /// A thread reference that is not live.
    StaleReference,
    /// A thread or a dispatch in another state than the entry needs.
    InvalidState,
    /// A class, or a service ceiling, above the class of the creator.
    AdmissionRejected,
}

/// The output of `choose`: the thread that runs with the deadline of its
/// dispatch, or an idle CPU with its wake time, if it has one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Selection {
    /// The chosen thread and the deadline of its dispatch, which is also the
    /// timer deadline.
    Thread(ObjectRef, u64),
    /// An idle CPU and its wake time, which is also the timer deadline.
    Idle(Option<u64>),
}

/// What `running` gives of the dispatch that runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Running {
    /// The current thread.
    pub(crate) thread: ObjectRef,
    /// The deadline of its dispatch.
    pub(crate) deadline: u64,
    /// The reschedule flag.
    pub(crate) flag: bool,
}

/// The state of a thread in the scheduling state of its slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunState {
    /// Its slot is occupied and the thread is not admitted yet.
    New,
    /// In the run queue of its effective class.
    Ready,
    /// The current thread of the CPU.
    Running,
    /// In a wait of the waits or IPC component.
    Blocked,
    /// Taken out of scheduling until its slot is released.
    Removed,
}

/// The scheduling state of a thread slot. A slot whose entry describes
/// another reference holds a new thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ThreadState {
    /// The reference of the thread.
    thread: ObjectRef,
    /// Its state.
    state: RunState,
    /// Its class, fixed when it is admitted.
    class: Class,
    /// The class of the run queue that holds it while it is ready.
    queue: Class,
    /// The slot of the next thread of that queue, none for the last.
    next: Option<u32>,
    /// The time slice left, in ticks.
    left: u64,
}

/// The run queue of one class: the slots of its first and its last thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Queue {
    /// The first thread.
    first: Option<u32>,
    /// The last thread.
    last: Option<u32>,
}

/// The run queue of each class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Queues {
    /// The run queue of the class control.
    control: Queue,
    /// The run queue of the class interactive.
    interactive: Queue,
    /// The run queue of the class background.
    background: Queue,
}

/// The dispatch of the current thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Dispatch {
    /// The current thread.
    thread: ObjectRef,
    /// The owner of the context of the dispatch.
    owner: ObjectRef,
    /// The time from which the dispatch has not been charged.
    start: u64,
    /// The deadline.
    deadline: u64,
    /// The effective class of the thread.
    class: Class,
}

/// The fields of the scheduler record of a CPU that the write entries
/// change, one item of a write set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CpuRecord {
    /// The run queues.
    queues: Queues,
    /// The current dispatch, none on an idle CPU.
    current: Option<Dispatch>,
    /// The timer deadline: the deadline of the dispatch, or the wake time of
    /// an idle CPU, or none.
    timer: Option<u64>,
    /// The reschedule flag.
    flag: bool,
}

/// The copies of a scheduler record for the write set in progress: the
/// fields of the record of the CPU, and the scheduling states that the write
/// set changes, the first `len` of `states`, each slot once, with its slot
/// number in `slots` and found by it in `at`.
struct Copies {
    /// The fields of the record of the CPU.
    record: CpuRecord,
    /// For each slot of the table, 0 when the copies hold no state of it, and
    /// otherwise one more than the index of its copy.
    at: [u8; RECORDS],
    /// The slot numbers of the states.
    slots: [u32; STAGE],
    /// The states.
    states: [ThreadState; STAGE],
    /// The number of states.
    len: usize,
}

/// The scheduler record of one CPU: the time slice in ticks; the run queues,
/// the current dispatch, the timer deadline, the reschedule flag and the
/// table of scheduling states as the last write-back left them; and the
/// copies of the write set in progress. Its fields are private, so only
/// [`RunQueues::new`] builds one and only the entries of this module change
/// one.
pub struct RunQueues {
    /// The time slice, in ticks.
    slice: u64,
    /// The fields of the record of the CPU.
    record: CpuRecord,
    /// The scheduling state of each thread slot, by its slot number.
    states: [ThreadState; RECORDS],
    /// The copies of the write set in progress.
    copies: Copies,
}

/// `validate_parameters(parameters, frequency)`: the time slice in
/// $\lfloor u f / 10^6 \rfloor$ ticks of $u$ microseconds at the counter
/// frequency $f$ in hertz, when it is at least 1 tick and fewer ticks than
/// the period, and otherwise `InvalidConfiguration`. It writes nothing; the
/// boot wiring calls it once, after `Ledger::new`, before any entry from EL0.
pub fn validate_parameters(parameters: Parameters, frequency: u64) -> Result<u64, SchedulerError> {
    parameters::validate(parameters, frequency)
}

impl RunQueues {
    /// `RunQueues::new(time_slice)`: the scheduler record of one CPU with the
    /// time slice in ticks that `validate_parameters` gives, every run queue
    /// empty, no dispatch, no timer deadline, the reschedule flag clear and
    /// every thread new. The boot wiring calls it once for each CPU and
    /// stores the record in the per-CPU record, before any entry from EL0.
    pub fn new(time_slice: u64) -> RunQueues {
        copies::empty(time_slice)
    }

    /// `commit()`: writes the copies of the write set in progress back into
    /// the record and empties them, with the commit of the composer's buffer.
    pub(crate) fn commit(&mut self) {
        copies::commit(self)
    }

    /// `discard()`: drops the copies, so that the record is as the last
    /// write-back left it, with the discard of the composer's buffer or a
    /// commit of it that fails at a fault-injection point.
    pub(crate) fn discard(&mut self) {
        copies::discard(self)
    }
}

/// `admit(admitter, thread, class, ceiling, now)`: the admission of a new
/// thread by its creator, or of the root's thread by the kernel domain, of
/// the class control. It checks in this order: the creator and the thread
/// resolve; the thread is new (`InvalidState`); its class and its ceiling
/// are not above the class of the creator (`AdmissionRejected`). The thread
/// joins the tail of the run queue of its class with a whole time slice, and
/// sets the reschedule flag when a dispatch runs and it has credit and a
/// class above the effective class of the current thread. The class of a
/// creator without a source is the effective class that `available` gives;
/// that of a creator with a source, the class recorded at its admission.
/// The credit is read through the ledger's copies, so after `ledger::admit`
/// of the same write set, which follows the write-back that occupied the slot
/// of the thread. It stages the thread slot, the slot of the last
/// thread of the queue and the record.
pub(crate) fn admit(
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    admitter: Admitter,
    thread: ObjectRef,
    class: Class,
    ceiling: Class,
    now: u64,
) -> Result<(), SchedulerError> {
    let creator = readiness::creator_reference(admitter, thread);
    let creator_slot = table.resolve(creator, ObjectKind::Thread);
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let creator_credit = ledger::available(ledger, table, creator, now);
    let credit = ledger::available(ledger, table, thread, now);
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    let _ = buffer.stage(table, queues::tail_key(queues, class));
    let _ = buffer.stage(table, copies::record_key());
    readiness::admit(
        queues,
        admitter,
        creator_slot,
        creator_credit,
        thread,
        thread_slot,
        credit,
        class,
        ceiling,
    )
}

/// `check_class(creator, class, ceiling, now)`: the check that `admit` makes
/// of the class and the ceiling of a new thread, for a caller that makes it
/// before its own first write: it resolves the creator, and the class and
/// the ceiling are not above the class of the creator, as `admit` takes it
/// (`AdmissionRejected`). It names no new thread and writes nothing.
// Called by the commit of a child in the module creation, which is planned.
#[allow(dead_code)]
pub(crate) fn check_class(
    queues: &RunQueues,
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    creator: ObjectRef,
    class: Class,
    ceiling: Class,
    now: u64,
) -> Result<(), SchedulerError> {
    let creator_slot = table.resolve(creator, ObjectKind::Thread);
    let credit = ledger::available(ledger, table, creator, now);
    readiness::check_class(queues, creator, creator_slot, credit, class, ceiling)
}

/// `enqueue(thread, now)`: the readiness of a blocked thread whose wait the
/// composer has completed. It checks that the thread resolves and is blocked
/// (`InvalidState`); the thread joins the tail of the run queue of its
/// effective class with a whole time slice, with credit or without, and sets
/// the reschedule flag as `admit` does. It stages the items of `admit`.
pub(crate) fn enqueue(
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    now: u64,
) -> Result<(), SchedulerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let credit = ledger::available(ledger, table, thread, now);
    let _ = buffer.stage(table, copies::slot_key(thread.slot));
    let _ = buffer.stage(table, readiness::joined_key(queues, credit));
    let _ = buffer.stage(table, copies::record_key());
    readiness::enqueue(queues, thread, thread_slot, credit)
}

/// `running()`: the current thread with the deadline of its dispatch and the
/// reschedule flag, as the copies give them, or none for a CPU without a
/// dispatch. It writes nothing.
pub(crate) fn running(queues: &RunQueues) -> Option<Running> {
    let record = copies::record(queues);
    match record.current {
        Some(dispatch) => Some(Running {
            thread: dispatch.thread,
            deadline: dispatch.deadline,
            flag: record.flag,
        }),
        None => None,
    }
}

/// `timer()`: the timer deadline, as the copies give it: that of the dispatch,
/// or the wake time of an idle CPU, or none. It writes nothing.
pub(crate) fn timer(queues: &RunQueues) -> Option<u64> {
    copies::record(queues).timer
}

/// `choose(now, external)`: the selection on a CPU without a dispatch,
/// `InvalidState` with one. From control to background, it takes the first
/// thread of a run queue whose credit at `now` is above 0, passing over the
/// others; it leaves its queue and runs from `now` on the context whose
/// owner `available` gives, with the deadline $\min(now + s, now + a, p, e)$
/// of its slice left $s$, its credit $a$, the end of the period $p$ and the
/// external deadline $e$, also the timer deadline. Without one, the CPU is
/// idle until the earlier of $p$, when a ready thread is throttled, and $e$.
/// It stages the chosen slot, the slot before it and the record.
pub(crate) fn choose(
    queues: &mut RunQueues,
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    now: u64,
    external: Option<u64>,
) -> Result<Selection, SchedulerError> {
    let control = selection::walk(queues, ledger, table, Class::Control, now);
    let interactive = selection::walk(queues, ledger, table, Class::Interactive, now);
    let background = selection::walk(queues, ledger, table, Class::Background, now);
    let pick = selection::pick(control, interactive, background);
    let _ = buffer.stage(table, selection::chosen_key(pick));
    let _ = buffer.stage(table, selection::before_key(pick));
    let _ = buffer.stage(table, copies::record_key());
    selection::choose(queues, pick, now, external)
}

/// `preempt(now)`: the stop of the current dispatch at or after its
/// deadline or with the reschedule flag set, `InvalidState` otherwise. It
/// charges the dispatch from its start to `now` with `ledger::charge`, takes
/// the interval from the slice left, and makes the thread ready in the queue
/// of its effective class: at the head with the rest of its slice when it
/// has credit and slice left, and at the tail with a whole slice otherwise.
/// It clears the flag. It stages the thread slot, the slot of the last
/// thread of the queue when the thread joins the tail and the record, with
/// the items of `ledger::charge`.
pub(crate) fn preempt(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    now: u64,
) -> Result<(), SchedulerError> {
    let plan = stops::preempt_plan(queues, now);
    let key = stops::stopped_key(plan);
    let charged = stops::settle(ledger, table, buffer, stops::charge_of(plan), key, now);
    let credit = ledger::available(ledger, table, stops::thread_of(plan), now);
    let _ = buffer.stage(table, key);
    let _ = buffer.stage(table, stops::placed_key(queues, plan, credit, now));
    let _ = buffer.stage(table, copies::record_key());
    stops::preempt(queues, plan, charged, credit, now)
}

/// `yield_now(now)`, the entry of the operation `yield`: the stop of the
/// current dispatch, `InvalidState` without one, charged as `preempt` does,
/// with the thread at the tail of its queue with a whole time slice and the
/// flag cleared. It stages the items of `preempt`.
pub(crate) fn yield_now(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    now: u64,
) -> Result<(), SchedulerError> {
    let plan = stops::current_plan(queues);
    let key = stops::stopped_key(plan);
    let charged = stops::settle(ledger, table, buffer, stops::charge_of(plan), key, now);
    let credit = ledger::available(ledger, table, stops::thread_of(plan), now);
    let _ = buffer.stage(table, key);
    let _ = buffer.stage(table, stops::tail_key(queues, plan, credit));
    let _ = buffer.stage(table, copies::record_key());
    stops::yield_now(queues, plan, charged, credit)
}

/// `block(now)`: the stop of the current dispatch by a call that blocks its
/// caller, `InvalidState` without one, charged as `preempt` does, with the
/// interval taken from the slice left, the thread blocked and the flag
/// cleared. It stages the thread slot and the record, with the items of
/// `ledger::charge`.
pub(crate) fn block(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    now: u64,
) -> Result<(), SchedulerError> {
    let plan = stops::current_plan(queues);
    let key = stops::stopped_key(plan);
    let charged = stops::settle(ledger, table, buffer, stops::charge_of(plan), key, now);
    let _ = buffer.stage(table, key);
    let _ = buffer.stage(table, copies::record_key());
    stops::block(queues, plan, charged, now)
}

/// `remove(thread, now)`: takes a thread out of scheduling. It checks that
/// the thread resolves and is neither new nor removed (`InvalidState`). The
/// current thread stops its dispatch, charged as `preempt` does, and the
/// flag is cleared; a ready thread leaves its queue; a blocked one stays as
/// it is. It stages the thread slot, for the current thread the record and
/// the items of `ledger::charge`, and for a ready thread the slot before it
/// and the record.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn remove(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    now: u64,
) -> Result<(), SchedulerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let plan = readiness::removal(queues, thread, thread_slot);
    let key = copies::slot_key(thread.slot);
    let charge = readiness::change_charge(plan);
    let charged = stops::settle(ledger, table, buffer, charge, key, now);
    let _ = buffer.stage(table, key);
    let _ = buffer.stage(table, readiness::before_key(plan, key));
    let _ = buffer.stage(table, readiness::removal_record_key(plan, thread));
    readiness::remove(queues, plan, charged)
}

/// `requeue(thread, now)`: the move of a thread whose context a loan has
/// changed, or of the current thread before a change of the record of the
/// owner of its context. It checks that the thread resolves and is ready or
/// running (`InvalidState`). A ready thread moves to the tail of the queue
/// of its new effective class with its slice left, and sets the flag as
/// `admit` does. The current dispatch is charged up to `now` to its old
/// owner, the interval taken from the slice left, and continues from `now`
/// on the context that `available` gives, with its deadline and the flag
/// set. It stages the thread slot and the record, for a ready thread the
/// slot before it and the slot of the last thread of its new queue, and for
/// the current thread the items of `ledger::charge`.
pub(crate) fn requeue(
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    now: u64,
) -> Result<(), SchedulerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let credit = ledger::available(ledger, table, thread, now);
    let plan = readiness::requeueing(queues, thread, thread_slot);
    let key = copies::slot_key(thread.slot);
    let charge = readiness::change_charge(plan);
    let charged = stops::settle(ledger, table, buffer, charge, key, now);
    let _ = buffer.stage(table, key);
    let _ = buffer.stage(table, readiness::before_key(plan, copies::record_key()));
    let _ = buffer.stage(table, readiness::requeue_tail_key(queues, plan, credit));
    let _ = buffer.stage(table, copies::record_key());
    readiness::requeue(queues, plan, charged, credit, now)
}
