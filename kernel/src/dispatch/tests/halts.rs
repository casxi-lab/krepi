//! The halts of a transition: the events that give one until the end of a
//! process exists, and the broken premises of the core, which these tests make
//! by changing the state of the kernel as no entry does.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, IRQ, NOW, PENDING, WAKE, given, places, svc, synchronous};
use super::composition::waiting;
use super::results::{COMMIT, SPAWN_COMMIT};
use super::*;
use crate::address_space::TablePool;
use crate::creation::tests::{ROOT, THREAD};
use crate::creation::{CreationError, Step};
use crate::ledger::Class;
use crate::waits::{self, Party, WaitReturn};

/// Calls `resume` with a value that this module makes.
fn resumes(bench: &mut Bench, process: ObjectRef) -> Given {
    bench.lend(|root, cpu, lent| {
        let (places, pending) = (places(root), Pending { process, now: NOW });
        given(resume(root, cpu, lent, pending), &places)
    })
}

/// Checks that the event gives the halt at `now` and changes no field of the
/// state of the kernel or of its records.
fn halts(bench: &mut Bench, event: Event, now: u64, name: &str) {
    halts_in(bench, name, |bench| bench.enter(event, now));
}

/// The same for what `enters` calls.
fn halts_in(bench: &mut Bench, name: &str, enters: impl FnOnce(&mut Bench) -> Given) {
    let (state, records) = (bench.fixture.state(), bench.records());
    assert_eq!(enters(bench), Given::Halts, "{name}");
    assert_eq!(bench.fixture.state(), state, "{name}");
    assert!(bench.records() == records, "{name}");
}

/// Every class of a user fault, each by an `EC` of the architecture: a data and
/// an instruction abort, a misaligned PC and SP, a trapped access, a trapped
/// wait, a breakpoint, an unknown reason and another class.
#[test]
fn a_user_fault_halts() {
    let mut bench = Bench::started();
    for class in [0x24, 0x20, 0x22, 0x26, 0x18, 0x01, 0x3c, 0x00, 0x2c] {
        halts(&mut bench, synchronous(class, 4), NOW, "a user fault");
    }
}

/// A vector that takes no entry from EL0, with the syndrome of an `SVC`.
#[test]
fn a_vector_that_is_not_one_of_el0_halts() {
    let mut bench = Bench::started();
    for vector in [0, 5, 7, 10, 11, 16, u64::MAX] {
        let event = Event::Exception {
            vector,
            esr: 0x15 << 26,
            far: 0,
            interrupt: None,
        };
        halts(&mut bench, event, NOW, "a vector");
    }
}

/// An exception from EL0 on a CPU without a dispatch: a call, an interrupt and a
/// user fault.
#[test]
fn an_exception_without_a_dispatch_halts() {
    let mut bench = Bench::booted();
    for event in [svc(0), IRQ, synchronous(0x24, 4)] {
        halts(&mut bench, event, NOW, "no dispatch");
    }
}

/// A saved context that `validate` refuses: a program counter or a stack pointer
/// outside the window, or a processor state of EL1. After a call the operation
/// has taken effect, and no result is written.
#[test]
fn a_refused_context_halts() {
    let changes: [fn(&mut Context); 3] = [
        |context| context.elr = 0x1000,
        |context| context.sp = 0x1000,
        |context| context.spsr = 0x5,
    ];
    for change in changes {
        let mut bench = Bench::started();
        change(bench.context(7));
        halts(&mut bench, PENDING, NOW, "a refused context");
        bench.load(7, 0x0010, &[1 << 16, 5]);
        let before = bench.fixture.state().contexts;
        let capabilities = bench.fixture.root.objects.entries().to_vec();
        assert_eq!(bench.enter(svc(0), NOW), Given::Halts);
        assert_eq!(bench.fixture.state().contexts, before);
        assert!(bench.fixture.root.objects.entries() != capabilities);
    }
}

/// A thread that runs, or one that is chosen, without a process, an address space
/// or a segment of the table pool.
#[test]
fn a_thread_without_a_process_a_space_or_a_segment_halts() {
    type Change = fn(&mut KernelRoot<'_>);
    let changes: [(&str, Change); 3] = [
        ("a process", |root| root.slots.processes[7] = None),
        ("a space", |root| root.slots.spaces[3] = None),
        ("a segment", |root| root.tables = TablePool::new(0, 3)),
    ];
    for (name, change) in changes {
        let mut running = Bench::started();
        change(&mut running.fixture.root);
        for event in [IRQ, PENDING] {
            halts(&mut running, event, NOW, name);
        }
        let mut chosen = Bench::booted();
        change(&mut chosen.fixture.root);
        assert_eq!(chosen.enter(WAKE, NOW), Given::Halts, "{name}");
    }
}

/// A pending value without a plan in flight: before a commit; in the middle of one on
/// a CPU whose thread is of another process, which has no plan, or has no process, and
/// for a process that is no longer live or is another one; and after its result.
#[test]
fn a_pending_value_without_a_plan_in_flight_halts() {
    let mut bench = Bench::started();
    let other = bench.object(Pool::Process);
    let refuses = |bench: &mut Bench, process, name| {
        halts_in(bench, name, |bench| resumes(bench, process));
    };
    refuses(&mut bench, ROOT, "before a commit");
    bench.stages();
    assert_eq!(bench.call(7, SPAWN_COMMIT, &COMMIT, NOW), Given::Plans);
    let generation = ROOT.generation + 1;
    refuses(
        &mut bench,
        ObjectRef { generation, ..ROOT },
        "a stale process",
    );
    refuses(&mut bench, other, "another process");
    for current in [Some(other), None] {
        bench.fixture.root.slots.processes[7] = current;
        refuses(&mut bench, ROOT, "a thread of another process");
    }
    bench.fixture.root.slots.processes[7] = Some(ROOT);
    // The board has executed none of the plans, which these values acknowledge.
    let mut given = (0..64).map(|_| resumes(&mut bench, ROOT));
    let last = given.find(|given| *given != Given::Plans);
    assert_eq!(last, Some(Given::Returns(7, 260)));
    refuses(&mut bench, ROOT, "after the result");
    let mut idle = Bench::booted();
    refuses(&mut idle, ROOT, "no dispatch");
}

/// The two steps that no commit gives without a broken premise: a failure after the
/// first write-back, which is no status of the call, and the end of the boot of a root.
#[test]
fn a_failed_step_and_the_end_of_a_boot_halt() {
    let mut bench = Bench::started();
    let failed = Step::Failed(CreationError::InvalidState);
    for step in [failed, Step::Complete] {
        halts_in(&mut bench, "a step", |bench| {
            bench.on(|root, cpu| {
                let (places, bounds) = (places(root), window().expect("the window"));
                let caller = Party {
                    thread: THREAD,
                    process: ROOT,
                };
                given(
                    entry::stepped(root, cpu, &bounds, caller, step, NOW),
                    &places,
                )
            })
        });
    }
}

/// A call of a thread without a process makes no operation.
#[test]
fn a_call_without_a_process_halts_before_its_operation() {
    let mut bench = Bench::started();
    bench.fixture.root.slots.processes[7] = None;
    bench.load(7, 0x0001, &[]);
    halts(&mut bench, svc(0), NOW, "a call");
}

/// The settlement of a wait whose thread is no longer live fails: a sleep, which
/// this module completes, and a receive, which the module `ipc` settles. So does
/// that of a thread that runs while it sleeps, at its second entry, which finds
/// it not blocked. The event is not handled, and the write set is discarded: each
/// wait is still pending.
#[test]
fn a_failed_settlement_halts() {
    let mut bench = Bench::booted();
    let sleeper = bench.thread(Class::Interactive, 20);
    assert_eq!(bench.start(NOW), Ok(260));
    let slept = bench.call(7, 2, &[290], NOW);
    assert_eq!(slept, Given::Returns(sleeper.slot, 260));
    let slept = bench.call(sleeper.slot, 2, &[270], NOW);
    assert_eq!(slept, Given::Waits(Some(270)));
    bench.release(sleeper);
    halts(&mut bench, WAKE, 270, "a sleep");

    let (mut bench, [receiver, ..], _) = waiting();
    bench.release(receiver);
    halts(&mut bench, WAKE, 270, "a receive");

    let mut bench = Bench::started();
    bench.write(|root, cpu| {
        let (waits, copies) = (&root.calls.waits, &mut cpu.working.waits);
        let (objects, buffer) = (&mut root.objects, &mut cpu.buffers.buffer);
        let caller = Party {
            thread: THREAD,
            process: ROOT,
        };
        let slept = waits::sleep(waits, copies, objects, buffer, caller, 255, NOW);
        assert_eq!(slept, Ok(WaitReturn::Blocked));
    });
    halts(&mut bench, PENDING, 255, "a thread that runs");
}

/// The stop of a dispatch fails when its thread is no longer live: the return
/// chooses no other thread, though one is ready.
#[test]
fn a_failed_stop_halts() {
    let mut bench = Bench::booted();
    bench.thread(Class::Control, 8);
    assert_eq!(bench.start(NOW), Ok(260));
    bench.release(THREAD);
    halts(&mut bench, PENDING, 260, "a stop");
}
