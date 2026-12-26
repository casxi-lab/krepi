//! The host tests of the module `scheduler`: the check of the time slice,
//! the run queues against an independent model, the deadline of a dispatch
//! and the wake time of an idle CPU, preemption with the reschedule flag,
//! the states of a thread, the errors that change nothing, the write sets,
//! the examples of the feature document and the frozen vectors of the
//! contract.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected values come from the contract, its frozen vectors and
//! independent models, never from an earlier run. Every test passes its
//! times and its parameters; none reads a counter. A test holds the
//! scheduler record with the budget ledger, an object table and the
//! write-set buffer of its CPU as a composer does: a write entry is staged
//! in the buffer, which is then written back with the copies of the ledger
//! and of the scheduler record, or discarded with them when the entry
//! fails. The table is that of the contract's fixtures: one process, 16
//! threads and one object of every other kind, with no reserve, at the
//! first pool number 1, so that the thread pool has the number 2.

extern crate std;

use super::*;
use crate::ledger::{Amounts, Available, LedgerError, Parameters as Budgets};
use crate::objects::{
    AllocClass, Audit, AuditCounts, Capacities, FaultPoint, ObjectOwner, ObjectSlot, Pool,
    ProcessSlot, Storage, WriteKey, validate_capacities,
};
use core::fmt::Debug;
use std::vec::Vec;

mod budget;
mod examples;
mod model;
mod rules;
mod vectors;
mod writes;

/// The counter frequency at which a microsecond is a tick.
const MHZ: u64 = 1_000_000;

/// The thread slots of the table of the tests.
const THREADS: usize = 16;

/// The first pool number of the table of the tests.
const FIRST: u64 = 1;

/// The pool number of the thread pool, the second pool.
const THREAD_POOL: u64 = FIRST + 1;

/// The budget fixture of the contract: `REPLENISH_PERIOD` 100,
/// `CONTROL_CAP` 20, `INTERACTIVE_CAP` 50, `BACKGROUND_CAP` 20 and
/// `KERNEL_MARGIN` 10, in microseconds, with `TIME_SLICE` 10.
const BUDGET: Budgets = Budgets {
    replenish_period: 100,
    control_cap: 20,
    interactive_cap: 50,
    background_cap: 20,
    kernel_margin: 10,
};

/// The round-robin fixture of the contract: `REPLENISH_PERIOD` 1,000,000,
/// `CONTROL_CAP` 100,000, `INTERACTIVE_CAP` 800,000, `BACKGROUND_CAP`
/// 50,000 and `KERNEL_MARGIN` 50,000, in microseconds.
const ROUND_ROBIN: Budgets = Budgets {
    replenish_period: 1_000_000,
    control_cap: 100_000,
    interactive_cap: 800_000,
    background_cap: 50_000,
    kernel_margin: 50_000,
};

/// The budget of each thread of the round-robin fixture, of the class
/// interactive.
const PEER: u64 = 100_000;

/// The reference of thread slot 0 with the pool number of the process pool.
const WRONG_POOL: ObjectRef = ObjectRef {
    pool: FIRST,
    slot: 0,
    generation: 1,
};

/// The capacities of the tests: one process, 16 threads and one object of
/// every other kind, with no reserve, a table pool of 1 page and one CPU.
fn capacities() -> Capacities {
    let fields: [u32; 12] = [1, THREADS as u32, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
    let mut bytes = [0; 48];
    for (index, field) in fields.iter().enumerate() {
        bytes[index * 4..index * 4 + 4].copy_from_slice(&field.to_le_bytes());
    }
    validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record of the tests")
}

/// The storage of the five carved pools of the table of the tests.
struct Store {
    /// The process pool.
    processes: [ProcessSlot; 1],
    /// The thread pool.
    threads: [ObjectSlot; THREADS],
    /// The endpoint pool.
    endpoints: [ObjectSlot; 1],
    /// The notification pool.
    notifications: [ObjectSlot; 1],
    /// The device-grant pool.
    grants: [ObjectSlot; 1],
}

impl Store {
    /// Unwritten storage.
    fn new() -> Store {
        Store {
            processes: [ProcessSlot::UNWRITTEN],
            threads: [ObjectSlot::UNWRITTEN; THREADS],
            endpoints: [ObjectSlot::UNWRITTEN],
            notifications: [ObjectSlot::UNWRITTEN],
            grants: [ObjectSlot::UNWRITTEN],
        }
    }
}

/// The error of a composed operation: of the ledger or of the scheduler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refused {
    /// An error of an entry of the ledger.
    Ledger(LedgerError),
    /// An error of an entry of the scheduler.
    Scheduler(SchedulerError),
}

/// The error of a composed admission in the order of the contract's errors:
/// the form of the amounts that `ledger::admit` checks, then the errors of
/// `admit`, the references, the state and the class, then the holdings that
/// `ledger::admit` checks.
fn admission(
    ledger: Result<(), LedgerError>,
    scheduler: Result<(), SchedulerError>,
) -> Result<(), Refused> {
    match (ledger, scheduler) {
        (Err(LedgerError::InvalidConfiguration), _) => {
            Err(Refused::Ledger(LedgerError::InvalidConfiguration))
        }
        (_, Err(error)) => Err(Refused::Scheduler(error)),
        (Err(error), Ok(())) => Err(Refused::Ledger(error)),
        (Ok(()), Ok(())) => Ok(()),
    }
}

/// A scheduler record with the budget ledger of its CPU, the object table of
/// the tests and the write-set buffer and the audit counters of the CPU.
struct Bench<'a> {
    /// The scheduler record.
    queues: RunQueues,
    /// The budget ledger.
    ledger: Ledger,
    /// The object table.
    table: ObjectTable<'a>,
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
    /// The root's thread, which `ledger::admit` alone admits at the epoch.
    root: ObjectRef,
}

impl<'a> Bench<'a> {
    /// The fixture of `budgets` at 1,000,000 Hz with the time slice `slice`
    /// in microseconds, at the epoch 0, on a table of `store`, with the
    /// root's thread in the lowest thread slot.
    fn new(store: &'a mut Store, budgets: Budgets, slice: u64) -> Bench<'a> {
        Bench::at(store, budgets, slice, 0)
    }

    /// The fixture of [`Bench::new`] at the epoch `epoch`, at which the root's
    /// thread is admitted.
    fn at(store: &'a mut Store, budgets: Budgets, slice: u64, epoch: u64) -> Bench<'a> {
        let storage = Storage {
            processes: &mut store.processes,
            threads: &mut store.threads,
            endpoints: &mut store.endpoints,
            notifications: &mut store.notifications,
            device_grants: &mut store.grants,
            capability_tables: &mut [],
        };
        let parameters = Parameters {
            time_slice: slice,
            replenish_period: budgets.replenish_period,
        };
        let ticks = validate_parameters(parameters, MHZ).expect("the time slice of the test");
        let mut bench = Bench {
            queues: RunQueues::new(ticks),
            ledger: Ledger::new(budgets, MHZ, epoch).expect("the ledger of the test"),
            table: ObjectTable::new(capacities(), FIRST, storage).expect("the table of the tests"),
            buffer: WriteSet::empty(),
            audit: Audit {
                pools: [AuditCounts {
                    occupied: 0,
                    released: 0,
                }; 6],
            },
            root: copies::NOWHERE,
        };
        let root = bench.occupy();
        let admitted = bench.compose(|_, ledger, table, buffer| {
            let none = amounts(Class::Control, 0);
            let (kernel, control) = (Admitter::Kernel, Class::Control);
            ledger::admit(
                ledger, table, buffer, kernel, root, control, none, control, epoch,
            )
        });
        admitted.expect("the admission of the root");
        bench.root = root;
        bench
    }

    /// The lowest free thread slot, occupied for the kernel domain in a
    /// write set of its own, and its reference.
    fn occupy(&mut self) -> ObjectRef {
        let slot = self.table.choose(THREAD_POOL, AllocClass::Ordinary);
        let slot = slot.expect("a free thread slot");
        self.stage_slot(slot);
        let thread = self
            .table
            .occupy(&mut self.buffer, THREAD_POOL, slot, ObjectOwner::Kernel);
        let thread = thread.expect("an occupation");
        self.commit_table();
        thread
    }

    /// The thread slot of `thread` released in a write set of its own.
    fn free(&mut self, thread: ObjectRef) {
        self.stage_slot(thread.slot);
        let released = self
            .table
            .release(&mut self.buffer, thread, ObjectKind::Thread);
        released.expect("a release");
        self.commit_table();
    }

    /// Stages a thread slot and the counts of the thread pool.
    fn stage_slot(&mut self, slot: u32) {
        let keys = [
            WriteKey::Slot(Pool::Thread, slot),
            WriteKey::Counts(Pool::Thread),
        ];
        for key in keys {
            self.buffer
                .stage(&self.table, key)
                .expect("room in the buffer");
        }
    }

    /// Writes back a write set of the table alone.
    fn commit_table(&mut self) {
        let committed = self
            .buffer
            .commit(&mut self.table, &mut self.audit, FaultPoint::NONE);
        committed.expect("the write-back");
    }

    /// Calls the entries of a composed operation with the buffer and writes
    /// back its write set with the copies of the ledger and of the scheduler
    /// record, or discards all three when it fails.
    fn compose<T, E>(
        &mut self,
        entry: impl FnOnce(&mut RunQueues, &mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<T, E>,
    ) -> Result<T, E> {
        let result = entry(
            &mut self.queues,
            &mut self.ledger,
            &self.table,
            &mut self.buffer,
        );
        match result {
            Ok(_) => {
                self.commit_table();
                self.ledger.commit();
                self.queues.commit();
            }
            Err(_) => {
                self.buffer.discard();
                self.ledger.discard();
                self.queues.discard();
            }
        }
        result
    }

    /// The admission of `thread` by `creator` with `amounts`, the class
    /// `class` and the ceiling `ceiling` at `now`: `ledger::admit` and
    /// `admit` in one write set, with the error of the composition.
    fn admit_by(
        &mut self,
        creator: ObjectRef,
        thread: ObjectRef,
        class: Class,
        amounts: Amounts,
        ceiling: Class,
        now: u64,
    ) -> Result<(), Refused> {
        let creator = Admitter::Creator(creator);
        self.compose(|queues, ledger, table, buffer| {
            let carved = ledger::admit(
                ledger, table, buffer, creator, thread, class, amounts, ceiling, now,
            );
            let admitted = admit(
                queues, ledger, table, buffer, creator, thread, class, ceiling, now,
            );
            admission(carved, admitted)
        })
    }

    /// The admission of a new thread in the lowest free thread slot by
    /// `creator` with `amounts`, the class `class` and the ceiling `ceiling`
    /// at `now`; the slot is released again when the admission is refused.
    fn admit_new(
        &mut self,
        creator: ObjectRef,
        class: Class,
        amounts: Amounts,
        ceiling: Class,
        now: u64,
    ) -> Result<ObjectRef, Refused> {
        let thread = self.occupy();
        match self.admit_by(creator, thread, class, amounts, ceiling, now) {
            Ok(()) => Ok(thread),
            Err(error) => {
                self.free(thread);
                Err(error)
            }
        }
    }

    /// The admission of a new thread by the root with `budget` of `class`
    /// and 0 of every other class and the ceiling `class` at `now`, as the
    /// contract's notation `admit(t, class, budget)` writes it.
    fn admit(&mut self, class: Class, budget: u64, now: u64) -> Result<ObjectRef, Refused> {
        let root = self.root;
        self.admit_new(root, class, amounts(class, budget), class, now)
    }

    /// The reap of a removed thread by the root at `now`: `ledger::release`
    /// and the release of its thread slot.
    fn reap(&mut self, thread: ObjectRef, now: u64) {
        let root = self.root;
        let released = self.compose(|_, ledger, table, buffer| {
            ledger::release(ledger, table, buffer, root, thread, now)
        });
        released.expect("a release");
        self.free(thread);
    }

    /// A write entry of the scheduler alone, in a write set of its own.
    fn write<T>(
        &mut self,
        entry: impl FnOnce(
            &mut RunQueues,
            &mut Ledger,
            &ObjectTable<'a>,
            &mut WriteSet,
        ) -> Result<T, SchedulerError>,
    ) -> Result<T, SchedulerError> {
        self.compose(entry)
    }

    /// `choose(now, external)`.
    fn choose(&mut self, now: u64, external: Option<u64>) -> Result<Selection, SchedulerError> {
        self.write(|queues, ledger, table, buffer| {
            choose(queues, ledger, table, buffer, now, external)
        })
    }

    /// `preempt(now)`.
    fn preempt(&mut self, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| preempt(queues, ledger, table, buffer, now))
    }

    /// `yield_now(now)`.
    fn yield_now(&mut self, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| yield_now(queues, ledger, table, buffer, now))
    }

    /// `block(now)`.
    fn block(&mut self, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| block(queues, ledger, table, buffer, now))
    }

    /// `enqueue(thread, now)`.
    fn enqueue(&mut self, thread: ObjectRef, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| {
            enqueue(queues, ledger, table, buffer, thread, now)
        })
    }

    /// `remove(thread, now)`.
    fn remove(&mut self, thread: ObjectRef, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| {
            remove(queues, ledger, table, buffer, thread, now)
        })
    }

    /// `requeue(thread, now)`.
    fn requeue(&mut self, thread: ObjectRef, now: u64) -> Result<(), SchedulerError> {
        self.write(|queues, ledger, table, buffer| {
            requeue(queues, ledger, table, buffer, thread, now)
        })
    }

    /// Asserts that `choose(now, external)` gives `thread` with `deadline`.
    fn runs(&mut self, now: u64, external: Option<u64>, thread: ObjectRef, deadline: u64) {
        let chosen = self.choose(now, external);
        let expected = Ok(Selection::Thread(thread, deadline));
        assert_eq!(chosen, expected, "choose({now}, {external:?})");
    }

    /// Asserts that `choose(now, external)` gives an idle CPU with `wake`.
    fn idles(&mut self, now: u64, external: Option<u64>, wake: Option<u64>) {
        let chosen = self.choose(now, external);
        assert_eq!(
            chosen,
            Ok(Selection::Idle(wake)),
            "choose({now}, {external:?})"
        );
    }

    /// Asserts that `call` refuses with `error` and changes no field of the
    /// scheduler record and nothing that the ledger gives for `threads` at
    /// `now`.
    fn refuses<T, E: Debug + PartialEq>(
        &mut self,
        error: E,
        threads: &[ObjectRef],
        now: u64,
        call: impl FnOnce(&mut Bench<'a>) -> Result<T, E>,
    ) {
        let before = (self.view(), self.accounts(threads, now));
        let result = call(self);
        assert_eq!(result.err(), Some(error));
        assert_eq!((self.view(), self.accounts(threads, now)), before);
    }

    /// What `ledger::available` at `now` and `ledger::cpu_time` give for
    /// each of `threads`.
    fn accounts(&self, threads: &[ObjectRef], now: u64) -> Vec<Accounts> {
        let read = |&thread: &ObjectRef| {
            let available = ledger::available(&self.ledger, &self.table, thread, now);
            (
                available,
                ledger::cpu_time(&self.ledger, &self.table, thread),
            )
        };
        threads.iter().map(read).collect()
    }

    /// The CPU time of `thread`, which the budget ledger gives.
    fn cpu_time(&self, thread: ObjectRef) -> u64 {
        let time = ledger::cpu_time(&self.ledger, &self.table, thread);
        time.expect("the CPU time of a live thread")
    }

    /// What `ledger::available` gives for `thread` at `now`.
    fn available(&self, thread: ObjectRef, now: u64) -> Available {
        let given = ledger::available(&self.ledger, &self.table, thread, now);
        given.expect("the credit of a live thread")
    }

    /// The dispatch credit of `thread` at `now`.
    fn credit(&self, thread: ObjectRef, now: u64) -> u64 {
        self.available(thread, now).credit
    }

    /// The scheduling state of `thread` as the copies give it.
    fn state(&self, thread: ObjectRef) -> RunState {
        copies::run_state(copies::state_at(&self.queues, thread.slot), thread)
    }

    /// The time slice left of `thread`.
    fn left(&self, thread: ObjectRef) -> u64 {
        copies::state_at(&self.queues, thread.slot).left
    }

    /// The slots of the run queue of `class`, from its first thread.
    fn queue(&self, class: Class) -> Vec<u32> {
        let mut slots = Vec::new();
        let mut at = queues::queue(copies::record(&self.queues).queues, class).first;
        while let Some(slot) = at {
            assert!(slots.len() < RECORDS, "a run queue without an end");
            slots.push(slot);
            at = copies::state_at(&self.queues, slot).next;
        }
        slots
    }

    /// The current dispatch.
    fn current(&self) -> Option<Dispatch> {
        copies::record(&self.queues).current
    }

    /// The reschedule flag.
    fn flag(&self) -> bool {
        copies::record(&self.queues).flag
    }

    /// Every field of the scheduler record, as the last write-back left it
    /// and as the copies give it.
    fn view(&self) -> View {
        view(&self.queues)
    }
}

/// What the tests of the module `creation` read of an admitted thread: its
/// reference, whether it is ready, its class, the class of its queue and its
/// time slice left.
type Admitted = (ObjectRef, bool, Class, Class, u64);

impl RunQueues {
    /// Every field of the record and of its copies, which the tests of the
    /// module `ipc` compare. Only this test module defines it.
    pub(crate) fn snapshot(&self) -> impl PartialEq + use<> {
        view(self)
    }

    /// The threads in the run queue of `class` by slot, from the first, and the
    /// reschedule flag, which the tests of the module `ipc` read. Only this test
    /// module defines it.
    pub(crate) fn ready(&self, class: Class) -> (Vec<u32>, bool) {
        let record = copies::record(self);
        let (mut slots, mut next) = (Vec::new(), queues::queue(record.queues, class).first);
        while let Some(slot) = next {
            assert!(slots.len() < RECORDS, "a run queue without an end");
            slots.push(slot);
            next = copies::state_at(self, slot).next;
        }
        (slots, record.flag)
    }

    /// Each thread that is not new, and whether the CPU has neither a dispatch
    /// nor a timer deadline, as the last write-back left them. Only this test
    /// module defines it.
    pub(crate) fn admitted(&self) -> (Vec<Admitted>, bool) {
        let mut threads = Vec::new();
        for state in self.states.iter().filter(|s| s.state != RunState::New) {
            let ready = state.state == RunState::Ready;
            threads.push((state.thread, ready, state.class, state.queue, state.left));
        }
        let record = self.record;
        (threads, record.current.is_none() && record.timer.is_none())
    }

    /// Whether the copies are empty, as between two write sets. Only this test
    /// module defines it.
    pub(crate) fn settled(&self) -> bool {
        self.copies.record == self.record && self.copies.len == 0
    }
}

/// Every field of the scheduler record, as the last write-back left it and as
/// the copies give it.
fn view(queues: &RunQueues) -> View {
    let staged = queues.copies.len;
    View {
        slice: queues.slice,
        record: queues.record,
        states: queues.states.to_vec(),
        copied: queues.copies.record,
        slots: queues.copies.slots[..staged].to_vec(),
        staged: queues.copies.states[..staged].to_vec(),
    }
}

/// What the ledger gives for a thread: its credit and its CPU time.
type Accounts = (Result<Available, LedgerError>, Result<u64, LedgerError>);

/// Every field of a scheduler record, which tests compare field by field.
#[derive(Debug, PartialEq)]
struct View {
    /// The time slice.
    slice: u64,
    /// The fields of the record of the CPU.
    record: CpuRecord,
    /// The table of scheduling states.
    states: Vec<ThreadState>,
    /// The copy of the fields of the record of the CPU.
    copied: CpuRecord,
    /// The slot numbers of the copied states.
    slots: Vec<u32>,
    /// The copied states.
    staged: Vec<ThreadState>,
}

/// A call of an entry of the scheduler with its arguments, for the tests
/// that make many.
#[derive(Clone, Copy, Debug)]
enum Call {
    /// `admit(admitter, thread, class, ceiling, now)`.
    Admit(Admitter, ObjectRef, Class, Class),
    /// `enqueue(thread, now)`.
    Enqueue(ObjectRef),
    /// `choose(now, external)`, with its output dropped.
    Choose(Option<u64>),
    /// `preempt(now)`.
    Preempt,
    /// `yield_now(now)`.
    Yield,
    /// `block(now)`.
    Block,
    /// `remove(thread, now)`.
    Remove(ObjectRef),
    /// `requeue(thread, now)`.
    Requeue(ObjectRef),
}

/// Makes the call `entry` at `now` on the state of a CPU.
fn call(
    entry: Call,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    now: u64,
) -> Result<(), SchedulerError> {
    match entry {
        Call::Admit(admitter, thread, class, ceiling) => admit(
            queues, ledger, table, buffer, admitter, thread, class, ceiling, now,
        ),
        Call::Enqueue(thread) => enqueue(queues, ledger, table, buffer, thread, now),
        Call::Choose(external) => choose(queues, ledger, table, buffer, now, external).map(|_| ()),
        Call::Preempt => preempt(queues, ledger, table, buffer, now),
        Call::Yield => yield_now(queues, ledger, table, buffer, now),
        Call::Block => block(queues, ledger, table, buffer, now),
        Call::Remove(thread) => remove(queues, ledger, table, buffer, thread, now),
        Call::Requeue(thread) => requeue(queues, ledger, table, buffer, thread, now),
    }
}

/// The amounts with `budget` of `class` and 0 of every other class.
fn amounts(class: Class, budget: u64) -> Amounts {
    match class {
        Class::Control => Amounts {
            control: budget,
            interactive: 0,
            background: 0,
        },
        Class::Interactive => Amounts {
            control: 0,
            interactive: budget,
            background: 0,
        },
        Class::Background => Amounts {
            control: 0,
            interactive: 0,
            background: budget,
        },
    }
}

/// A generator of fixed seeds for the property tests: xorshift64*, which
/// the tests seed with a constant, so every run draws the same values.
struct Draw(u64);

impl Draw {
    /// The next value.
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A value below `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

/// The check of the time slice, with the period 2,000,000 microseconds: the
/// slice in ticks is $\lfloor u f / 10^6 \rfloor$ for $u$ microseconds at
/// the frequency $f$, accepted from 1 tick to 1 tick fewer than the period,
/// at 1,000,000 Hz, at 54,000,000 Hz, the frequency of the counter of the
/// Raspberry Pi 5, at 62,500,000 Hz, that of QEMU virt, and at 1 Hz, where
/// the period is 2 ticks.
#[test]
fn the_time_slice_is_at_least_one_tick_and_below_the_period() {
    let refused = Err(SchedulerError::InvalidConfiguration);
    let cases = [
        (MHZ, 0, refused),
        (MHZ, 1, Ok(1)),
        (MHZ, 1_999_999, Ok(1_999_999)),
        (MHZ, 2_000_000, refused),
        (54_000_000, 1, Ok(54)),
        (54_000_000, 1_999_999, Ok(107_999_946)),
        (54_000_000, 2_000_000, refused),
        (62_500_000, 1, Ok(62)),
        (62_500_000, 1_999_999, Ok(124_999_937)),
        (62_500_000, 2_000_000, refused),
        (1, 999_999, refused),
        (1, 1_000_000, Ok(1)),
        (1, 1_999_999, Ok(1)),
        (1, 2_000_000, refused),
        (MHZ, u64::MAX, refused),
    ];
    for (frequency, slice, expected) in cases {
        let parameters = Parameters {
            time_slice: slice,
            replenish_period: 2_000_000,
        };
        let checked = validate_parameters(parameters, frequency);
        assert_eq!(checked, expected, "{slice} at {frequency} Hz");
    }
}
