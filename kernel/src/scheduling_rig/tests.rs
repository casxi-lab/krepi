//! The host tests of the module `scheduling_rig`: the admission of the
//! root's thread and of a thread that it creates, the selection, an idle
//! CPU and the preemption, and the three write sets of a refused spawn.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected values come from the contracts of the budget ledger and of
//! the scheduler, at a counter frequency at which a microsecond is a tick,
//! for the budget fixture of the scheduler contract: `REPLENISH_PERIOD` 100,
//! `CONTROL_CAP` 20, `INTERACTIVE_CAP` 50, `BACKGROUND_CAP` 20,
//! `KERNEL_MARGIN` 10 and `TIME_SLICE` 10. Every test passes its times; none
//! reads a counter. The storage of each table is leaked, so that the table
//! lives as long as the test.

extern crate std;

use super::*;
use crate::ledger::Parameters as Budgets;
use crate::objects::{AuditCounts, ObjectSlot, ProcessSlot, Storage, validate_capacities};
use crate::scheduler::{Parameters, validate_parameters};
use std::boxed::Box;

/// The thread slots of the table of the tests.
const THREADS: u32 = 4;

/// The pool number of the thread pool, after the process pool of number 1.
const POOL: u64 = 2;

/// No amount of any class, which the admission of the root ignores.
const NONE: Holdings = Holdings {
    control: 0,
    interactive: 0,
    background: 0,
};

/// The state of a CPU as the test image holds it: the scheduler record, the
/// budget ledger, the object table and the buffers.
struct Cpu(RunQueues, Ledger, ObjectTable<'static>, Buffers);

impl Cpu {
    /// The state of a CPU at the epoch 0 with the budget fixture, on a table
    /// of one process, four threads and one object of every other kind.
    fn new() -> Cpu {
        let fields: [u32; 12] = [1, THREADS, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
        let bytes: std::vec::Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
        let capacities = validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record");
        let object = || Box::leak(Box::new([ObjectSlot::UNWRITTEN]));
        let storage = Storage {
            processes: Box::leak(Box::new([ProcessSlot::UNWRITTEN])),
            threads: Box::leak(Box::new([ObjectSlot::UNWRITTEN; THREADS as usize])),
            endpoints: object(),
            notifications: object(),
            device_grants: object(),
            capability_tables: &mut [],
        };
        let budgets = Budgets {
            replenish_period: 100,
            control_cap: 20,
            interactive_cap: 50,
            background_cap: 20,
            kernel_margin: 10,
        };
        let parameters = Parameters {
            time_slice: 10,
            replenish_period: 100,
        };
        let slice = validate_parameters(parameters, 1_000_000).expect("the time slice");
        let zero = AuditCounts {
            occupied: 0,
            released: 0,
        };
        Cpu(
            RunQueues::new(slice),
            Ledger::new(budgets, 1_000_000, 0).expect("the ledger"),
            ObjectTable::new(capacities, POOL - 1, storage).expect("the table"),
            Buffers {
                buffer: WriteSet::empty(),
                audit: Audit { pools: [zero; 6] },
            },
        )
    }

    /// `spawn` at 0 with the ceiling of the class.
    fn spawn(&mut self, creator: Option<Thread>, class: Priority, holdings: Holdings) -> Spawned {
        let Cpu(queues, ledger, table, buffers) = self;
        spawn(
            queues, ledger, table, buffers, POOL, creator, class, holdings, class, 0,
        )
    }

    /// `choose` without an external deadline.
    fn choose(&mut self, now: u64) -> Result<Choice, RigError> {
        let Cpu(queues, ledger, table, buffers) = self;
        choose(queues, ledger, table, buffers, now, None)
    }

    /// `preempt`.
    fn preempt(&mut self, now: u64) -> Result<(), RigError> {
        let Cpu(queues, ledger, table, buffers) = self;
        preempt(queues, ledger, table, buffers, now)
    }
}

/// The result of `spawn`.
type Spawned = Result<Thread, RigError>;

/// The thread of slot `slot` at generation `generation`.
fn thread(slot: u32, generation: u64) -> Thread {
    Thread {
        pool: POOL,
        slot,
        generation,
    }
}

#[test]
fn root_and_child_run_by_class_and_preempt_at_deadline() {
    let mut cpu = Cpu::new();
    // The root is of the class control whatever the class given.
    assert_eq!(
        cpu.spawn(None, Priority::Background, NONE),
        Ok(thread(0, 1))
    );
    let amounts = Holdings {
        interactive: 30,
        ..NONE
    };
    let child = cpu.spawn(Some(thread(0, 1)), Priority::Interactive, amounts);
    assert_eq!(child, Ok(thread(1, 1)));
    // The slice of 10 ticks ends before the credit of 20 and the period end.
    assert_eq!(cpu.choose(0), Ok(Choice::Thread(thread(0, 1), 10)));
    let state = RigError::Scheduler(SchedulerError::InvalidState);
    assert_eq!(cpu.choose(5), Err(state));
    assert_eq!(cpu.preempt(5), Err(state));
    assert_eq!(cpu.preempt(10), Ok(()));
    // The credit of 10 left ends the next dispatch.
    assert_eq!(cpu.choose(10), Ok(Choice::Thread(thread(0, 1), 20)));
    assert_eq!(cpu.preempt(20), Ok(()));
    // The root is throttled until the period end; the child runs.
    assert_eq!(cpu.choose(20), Ok(Choice::Thread(thread(1, 1), 30)));
    let counts = AuditCounts {
        occupied: 2,
        released: 0,
    };
    assert_eq!(cpu.3.audit.pools[1], counts);
}

#[test]
fn refused_spawn_releases_its_slot_in_a_third_write_set() {
    let mut cpu = Cpu::new();
    let root = cpu.spawn(None, Priority::Control, NONE).expect("the root");
    // The root holds 50 ticks of the class interactive.
    let beyond = Holdings {
        interactive: 51,
        ..NONE
    };
    let refused = cpu.spawn(Some(root), Priority::Interactive, beyond);
    assert_eq!(
        refused,
        Err(RigError::Ledger(LedgerError::AdmissionRejected))
    );
    let counts = AuditCounts {
        occupied: 2,
        released: 1,
    };
    assert_eq!(cpu.3.audit.pools[1], counts);
    // The slot is free again, one generation higher, and the root still
    // holds all of its holding.
    let within = Holdings {
        interactive: 50,
        ..NONE
    };
    let child = cpu.spawn(Some(root), Priority::Interactive, within);
    assert_eq!(child, Ok(thread(1, 2)));
    // A class above the creator's is the scheduler's error, which comes
    // before the holding of the ledger that the creator lacks.
    let control = Holdings { control: 1, ..NONE };
    let above = cpu.spawn(Some(thread(1, 2)), Priority::Control, control);
    let class = RigError::Scheduler(SchedulerError::AdmissionRejected);
    assert_eq!(above, Err(class));
    // A malformed amount is the ledger's error, which comes before the
    // scheduler's error of the class.
    let malformed = cpu.spawn(Some(thread(1, 2)), Priority::Control, NONE);
    let form = RigError::Ledger(LedgerError::InvalidConfiguration);
    assert_eq!(malformed, Err(form));
    let counts = AuditCounts {
        occupied: 5,
        released: 3,
    };
    assert_eq!(cpu.3.audit.pools[1], counts);
}

#[test]
fn spawn_without_a_free_slot_is_pool_exhausted() {
    let mut cpu = Cpu::new();
    let root = cpu.spawn(None, Priority::Control, NONE).expect("the root");
    let amounts = Holdings {
        background: 1,
        ..NONE
    };
    for slot in 1..THREADS {
        let child = cpu.spawn(Some(root), Priority::Background, amounts);
        assert_eq!(child, Ok(thread(slot, 1)));
    }
    let full = cpu.spawn(Some(root), Priority::Background, amounts);
    assert_eq!(full, Err(RigError::Objects(ObjectError::PoolExhausted)));
}

/// Once every thread has spent its credit, `choose` gives an idle CPU whose
/// wake time is the end of the period, and at that end the replenished root
/// runs again.
#[test]
fn choose_gives_an_idle_cpu_until_the_end_of_the_period() {
    let mut cpu = Cpu::new();
    let root = cpu.spawn(None, Priority::Control, NONE).expect("the root");
    let amounts = Holdings {
        background: 10,
        ..NONE
    };
    let child = cpu.spawn(Some(root), Priority::Background, amounts);
    let child = child.expect("the child");
    // The root runs two slices on its credit of 20, the child one on its 10.
    for (now, thread, deadline) in [(0, root, 10), (10, root, 20), (20, child, 30)] {
        assert_eq!(cpu.choose(now), Ok(Choice::Thread(thread, deadline)));
        assert_eq!(cpu.preempt(deadline), Ok(()));
    }
    assert_eq!(cpu.choose(30), Ok(Choice::Idle(Some(100))));
    assert_eq!(cpu.choose(100), Ok(Choice::Thread(root, 110)));
}
