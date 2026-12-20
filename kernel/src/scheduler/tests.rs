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
use crate::ledger::{Amounts, LedgerError, Parameters as Budgets};
use crate::objects::{
    AllocClass, Audit, AuditCounts, Capacities, FaultPoint, ObjectOwner, ObjectSlot, Pool,
    ProcessSlot, Storage, WriteKey, validate_capacities,
};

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

/// The error of a composed admission: of the ledger or of the scheduler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refused {
    /// An error of `ledger::admit`.
    Ledger(LedgerError),
    /// An error of `admit` of the scheduler.
    Scheduler(SchedulerError),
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
    /// The root's thread, which `ledger::admit` alone admits at the epoch 0.
    root: ObjectRef,
}

impl<'a> Bench<'a> {
    /// The fixture of `budgets` at 1,000,000 Hz with the time slice `slice`
    /// in microseconds, at the epoch 0, on a table of `store`, with the
    /// root's thread in the lowest thread slot.
    fn new(store: &'a mut Store, budgets: Budgets, slice: u64) -> Bench<'a> {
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
            ledger: Ledger::new(budgets, MHZ, 0).expect("the ledger of the test"),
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
            let none = Amounts {
                control: 0,
                interactive: 0,
                background: 0,
            };
            let kernel = Admitter::Kernel;
            let admitted = ledger::admit(
                ledger,
                table,
                buffer,
                kernel,
                root,
                Class::Control,
                none,
                Class::Control,
                0,
            );
            admitted.map_err(Refused::Ledger)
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

    /// The admission of a new thread by the root with `budget` of `class`
    /// and 0 of every other class and the ceiling `class` at `now`: the
    /// occupation of the lowest free thread slot, then `ledger::admit` and
    /// `admit` in one write set; the slot is released again when either
    /// refuses.
    fn admit(&mut self, class: Class, budget: u64, now: u64) -> Result<ObjectRef, Refused> {
        let thread = self.occupy();
        let creator = Admitter::Creator(self.root);
        let amounts = amounts(class, budget);
        let admitted = self.compose(|queues, ledger, table, buffer| {
            let ledger_admitted = ledger::admit(
                ledger, table, buffer, creator, thread, class, amounts, class, now,
            );
            let admitted = admit(
                queues, ledger, table, buffer, creator, thread, class, class, now,
            );
            match (ledger_admitted, admitted) {
                (Err(LedgerError::InvalidConfiguration), _) => {
                    Err(Refused::Ledger(LedgerError::InvalidConfiguration))
                }
                (_, Err(error)) => Err(Refused::Scheduler(error)),
                (Err(error), Ok(())) => Err(Refused::Ledger(error)),
                (Ok(()), Ok(())) => Ok(()),
            }
        });
        match admitted {
            Ok(()) => Ok(thread),
            Err(error) => Err(error),
        }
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

    /// The CPU time of `thread`, which the budget ledger gives.
    fn cpu_time(&self, thread: ObjectRef) -> u64 {
        let time = ledger::cpu_time(&self.ledger, &self.table, thread);
        time.expect("the CPU time of a live thread")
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

/// `scheduler-1`: two peers rotate on each expired slice of 5 ticks, and
/// each has run 15 ticks after three dispatches.
#[test]
fn two_noncooperative_peers_rotate_on_each_expired_quantum() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, ROUND_ROBIN, 5);
    let a = bench.admit(Class::Interactive, PEER, 0).expect("a");
    let b = bench.admit(Class::Interactive, PEER, 0).expect("b");
    for (round, thread) in [a, b, a, b, a, b].into_iter().enumerate() {
        let now = 5 * round as u64;
        assert_eq!(
            bench.choose(now, None),
            Ok(Selection::Thread(thread, now + 5))
        );
        assert_eq!(bench.preempt(now + 5), Ok(()));
    }
    assert_eq!(bench.cpu_time(a), 15);
    assert_eq!(bench.cpu_time(b), 15);
}

/// `scheduler-budget-1`: with every class loaded, control runs its cap,
/// interactive its cap and background its cap in one period, then every
/// thread is throttled and the CPU idles until the end of the period.
#[test]
fn strict_classes_preserve_background_capacity_and_nominal_kernel_slack() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let b = bench.admit(Class::Background, 20, 0).expect("b");
    let i = bench.admit(Class::Interactive, 50, 0).expect("i");
    let c = bench.admit(Class::Control, 20, 0).expect("c");
    let order = [c, c, i, i, i, i, i, b, b];
    for (round, thread) in order.into_iter().enumerate() {
        let now = 10 * round as u64;
        assert_eq!(
            bench.choose(now, None),
            Ok(Selection::Thread(thread, now + 10)),
            "round {round}"
        );
        assert_eq!(bench.preempt(now + 10), Ok(()));
    }
    assert_eq!(bench.choose(90, None), Ok(Selection::Idle(Some(100))));
    assert_eq!(bench.cpu_time(c), 20);
    assert_eq!(bench.cpu_time(i), 50);
    assert_eq!(bench.cpu_time(b), 20);
    assert_eq!(bench.choose(100, None), Ok(Selection::Thread(c, 110)));
}

/// `scheduler-3`: a thread woken at the end of its sleep joins the tail, and
/// the preempted thread with time slice left and credit returns to the
/// head with the rest of its slice.
#[test]
fn a_ready_thread_prevents_idle_even_while_another_thread_sleeps() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, ROUND_ROBIN, 10);
    let a = bench.admit(Class::Interactive, PEER, 0).expect("a");
    let b = bench.admit(Class::Interactive, PEER, 0).expect("b");
    assert_eq!(bench.choose(0, None), Ok(Selection::Thread(a, 10)));
    assert_eq!(bench.block(1), Ok(()));
    assert_eq!(bench.choose(1, Some(7)), Ok(Selection::Thread(b, 7)));
    assert_eq!(bench.enqueue(a, 7), Ok(()));
    assert_eq!(bench.preempt(7), Ok(()));
    assert_eq!(bench.choose(7, None), Ok(Selection::Thread(b, 11)));
    assert_eq!(bench.preempt(11), Ok(()));
    assert_eq!(bench.choose(11, None), Ok(Selection::Thread(a, 21)));
    assert_eq!(bench.cpu_time(b), 10);
}

/// `scheduler-8`, for one case: a removal charges the dispatch and leaves
/// the CPU idle, and a second `remove` is `InvalidState`. Before it, the
/// stops refuse without a dispatch and change nothing.
#[test]
fn terminal_outcomes_are_retained_until_explicit_removal() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, ROUND_ROBIN, 10);
    let a = bench.admit(Class::Interactive, PEER, 0).expect("a");
    let record = bench.queues.record;
    assert_eq!(bench.preempt(0), Err(SchedulerError::InvalidState));
    assert_eq!(bench.yield_now(0), Err(SchedulerError::InvalidState));
    assert_eq!(bench.block(0), Err(SchedulerError::InvalidState));
    assert_eq!(bench.queues.record, record);
    assert_eq!(bench.choose(0, None), Ok(Selection::Thread(a, 10)));
    assert_eq!(bench.remove(a, 4), Ok(()));
    assert_eq!(bench.cpu_time(a), 4);
    assert_eq!(bench.choose(5, None), Ok(Selection::Idle(None)));
    assert_eq!(bench.remove(a, 5), Err(SchedulerError::InvalidState));
}
