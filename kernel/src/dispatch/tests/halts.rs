//! The halts of a transition: the events that end the root, which end another process
//! alone, and the broken premises of the core, which these tests make by changing the
//! state of the kernel as no entry does.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{
    Bench, Given, IRQ, NOW, PENDING, WAKE, given, handle, places, svc, synchronous,
};
use super::composition::waiting;
use super::results::*;
use super::*;
use crate::address_space::TablePool;
use crate::creation::tests::{ROOT, SEGMENTS, THREAD};
use crate::creation::{CreationError, Step};
use crate::ledger::Class;
use crate::lifecycle::{self, LifecycleError};
use crate::objects::ObjectKind;
use crate::vm;
use crate::waits::{self, Party, WaitReturn};

/// The start of the VM window, where the first region of a process lies.
const START: u64 = 0x40_4000_0000;

/// Calls `resume` with a value that this module makes, for a call of the root.
fn resumes(bench: &mut Bench, giver: Giver, process: ObjectRef) -> Given {
    resumes_of(bench, giver, THREAD, process)
}

/// The same for a call of the thread.
fn resumes_of(bench: &mut Bench, giver: Giver, thread: ObjectRef, process: ObjectRef) -> Given {
    bench.lend(|root, cpu, lent| {
        let (places, now) = (places(root), NOW);
        let pending = Pending {
            thread,
            process,
            now,
            giver,
        };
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

/// Two children of the root, whose threads have the slots 0 and 1, with a capability of the
/// root to the first in its slot 9.
fn children() -> Bench {
    let (mut bench, [_, _]) = Bench::parties();
    let first = bench.fixture.root.slots.processes[0].expect("a child");
    bench.install(9, ObjectKind::Process, first);
    bench
}

/// Checks that the first of these has faulted with the cause, where `given` is the return of
/// the second, which has the 2 ticks of its period.
fn faulted(mut bench: Bench, given: Given, cause: u64) {
    assert_eq!(given, Given::Returns(1, NOW + 2));
    bench.makes(1, YIELD, &[], 7);
    for (selector, expected) in [(0, [0, 1, 3]), (1, [0, cause, (cause != 9) as u64])] {
        let results = bench.makes(7, QUERY, &[handle(9), selector], 7);
        assert_eq!(results[..2], expected[..2], "{cause}");
    }
}

/// Every class of a user fault, each by an `EC` of the architecture: a data and
/// an instruction abort, a misaligned PC and SP, a trapped access, a trapped
/// wait, a breakpoint, an unknown reason and another class. Of the root each halts;
/// of a child each ends the child alone, with the cause of its class, and another
/// thread runs.
#[test]
fn a_user_fault_halts_for_the_root_and_ends_a_child() {
    let mut bench = Bench::started();
    for (class, cause) in [
        (0x24, 1),
        (0x20, 3),
        (0x22, 5),
        (0x26, 5),
        (0x18, 7),
        (0x01, 7),
        (0x3c, 8),
        (0x00, 6),
        (0x2c, 9),
    ] {
        let fault = synchronous(class, 4);
        halts(&mut bench, fault, NOW, "a user fault");
        let mut bench = children();
        bench.makes(7, YIELD, &[], 0);
        let given = bench.enter(fault, NOW);
        faulted(bench, given, cause);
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
/// outside the window, or a processor state of EL1. That of the root halts: after a call
/// the operation has taken effect, and no result is written. That of a child ends the
/// child, and the return starts again with another thread.
#[test]
fn a_refused_context_halts_for_the_root_and_ends_a_child() {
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
        let mut bench = children();
        change(bench.context(0));
        let given = bench.call(7, YIELD, &[], NOW);
        faulted(bench, given, 9);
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

/// A pending value without a plan in flight in the component that it names: before the
/// call that gives one; in the middle of its plans when it names another component, on a
/// CPU whose current thread is not the one that made the call, or has no process, and for
/// a process that is no longer live, whether the thread names it too or not, or is another
/// one; and after the result. The process is that of the caller, and for a `kill` its
/// target, so that the caller's own is another one there.
#[test]
fn a_pending_value_without_a_plan_in_flight_halts() {
    let refuses = |bench: &mut Bench, giver, process, name| {
        halts_in(bench, name, |bench| resumes(bench, giver, process));
    };
    let givers = [Giver::Creation, Giver::Memory, Giver::Lifecycle];
    for (giver, number, arguments) in [
        (Giver::Creation, SPAWN_COMMIT, &COMMIT[..]),
        (Giver::Memory, COMMIT_PAGES, &[START, 2]),
        (Giver::Lifecycle, KILL, &[handle(9)]),
    ] {
        let mut bench = Bench::started();
        bench.stages();
        let reserved = bench.call(7, RESERVE, &[0, 2], NOW);
        assert_eq!(reserved, Given::Returns(7, 260));
        let thread = bench.thread(Class::Control, 2);
        let target = bench.process(thread);
        bench.install(9, ObjectKind::Process, target);
        let (process, other) = match giver {
            Giver::Lifecycle => (target, ROOT),
            _ => (ROOT, target),
        };
        refuses(&mut bench, giver, process, "before the call");
        // A kill comes to its first plan after the steps of the phases before it.
        let mut given = (0..64).map(|_| bench.call(7, number, arguments, NOW));
        assert!(given.any(|given| given == Given::Plans));
        for without in givers.into_iter().filter(|without| *without != giver) {
            refuses(&mut bench, without, process, "a plan of another component");
        }
        let stale = |of: ObjectRef| ObjectRef {
            generation: of.generation + 1,
            ..of
        };
        refuses(&mut bench, giver, stale(process), "a stale process");
        refuses(&mut bench, giver, other, "another process");
        for current in [thread, stale(THREAD)] {
            halts_in(&mut bench, "another thread", |bench| {
                resumes_of(bench, giver, current, process)
            });
        }
        bench.fixture.root.slots.processes[7] = None;
        refuses(&mut bench, giver, process, "a thread without a process");
        bench.fixture.root.slots.processes[7] = Some(stale(process));
        let name = "a thread of a stale process";
        refuses(&mut bench, giver, stale(process), name);
        bench.fixture.root.slots.processes[7] = Some(ROOT);
        // The board has executed none of the plans, which these values acknowledge.
        let mut given = (0..64).map(|_| resumes(&mut bench, giver, process));
        let last = given.find(|given| *given != Given::Plans);
        assert_eq!(last, Some(Given::Returns(7, 260)));
        refuses(&mut bench, giver, process, "after the result");
        let mut idle = Bench::booted();
        refuses(&mut idle, giver, ROOT, "no dispatch");
    }
}

/// With a plan of the commit of a child and one of a `commit` of its creator in flight
/// together, which no transition leaves, a pending value goes on with the plans of the
/// component that it names, and the cursor of the other stays.
#[test]
fn a_pending_value_goes_on_with_the_plans_of_its_component_alone() {
    let mut bench = Bench::started();
    bench.stages();
    let reserved = bench.call(7, RESERVE, &[0, 2], NOW);
    assert_eq!(reserved, Given::Returns(7, 260));
    for (number, arguments) in [(SPAWN_COMMIT, &COMMIT[..]), (COMMIT_PAGES, &[START, 2])] {
        assert_eq!(bench.call(7, number, arguments, NOW), Given::Plans);
    }
    for giver in [Giver::Memory, Giver::Creation] {
        let mut expected = bench.fixture.state();
        assert_eq!(resumes(&mut bench, giver, ROOT), Given::Plans);
        let after = bench.fixture.state();
        // The child has the slot 0. A map records the tables that it takes.
        if giver == Giver::Memory {
            assert_ne!(after.regions[3], expected.regions[3]);
            expected.regions[3].clone_from(&after.regions[3]);
            expected.tables[3] = after.tables[3];
        } else {
            assert_ne!(after.cursors[3], expected.cursors[3]);
            expected.cursors[3] = after.cursors[3];
            expected.tables[0] = after.tables[0];
        }
        assert_eq!(after, expected);
    }
}

/// An operation on private memory for a process without a part that it needs, which no
/// boot leaves, is not made and has no status, and neither has the continuation of one:
/// without its rows, of which the last is missing, its lower tables or its segment.
#[test]
fn an_operation_without_a_part_of_its_process_halts() {
    type Change = fn(&mut Bench);
    let changes: [(&str, Change); 3] = [
        ("the region rows", |bench| {
            bench.fixture.root.rows = std::vec![vm::Row::EMPTY; 3].leak();
        }),
        ("the lower tables", |bench| bench.fixture.lent = 3),
        ("the segment", |bench| {
            bench.fixture.root.tables = TablePool::new(SEGMENTS, 3);
        }),
    ];
    for (name, change) in changes {
        let mut bench = Bench::started();
        let reserved = bench.call(7, RESERVE, &[0, 2], NOW);
        assert_eq!(reserved, Given::Returns(7, 260));
        let given = bench.call(7, COMMIT_PAGES, &[START, 1], NOW);
        assert_eq!(given, Given::Plans);
        change(&mut bench);
        halts_in(&mut bench, name, |bench| {
            resumes(bench, Giver::Memory, ROOT)
        });
        for (number, arguments) in [
            (RESERVE, &[0, 1][..]),
            (COMMIT_PAGES, &[START, 1]),
            (DECOMMIT, &[START, 1]),
            (MPROTECT, &[START, 1, 1]),
            (RELEASE, &[START]),
        ] {
            bench.load(7, number, arguments);
            halts(&mut bench, svc(0), NOW, name);
        }
    }
}

/// A map that fails, in a state that no operation leaves: every table of the segment is
/// in use, and those that the VM head counts have gone; or the second frame of the pool
/// lies beyond the physical width of 40 bits, whose last page the first is. A `commit`
/// whose own first map fails has written its write set, so it gives the halt and no
/// status. In the acknowledgement of the plan before, the map fails before the
/// write-back: the halt, and no change.
#[test]
fn a_map_that_fails_halts_and_writes_no_result() {
    type Change = fn(&mut Bench);
    let changes: [(&str, Change, Change); 2] = [
        ("no table", |_| (), |bench| bench.fixture.crowd(3, 32)),
        (
            "the physical width",
            |bench| {
                let words = std::vec![0; 4 * 64 + 2 * 4].leak();
                bench.fixture.root.pool = vm::Pool::new((1 << 40) - 0x1000, 64, words, 4);
            },
            |_| (),
        ),
    ];
    for (name, first, then) in changes {
        for pages in [1, 2] {
            let mut bench = Bench::started();
            first(&mut bench);
            let reserved = bench.call(7, RESERVE, &[0, 2], NOW);
            assert_eq!(reserved, Given::Returns(7, 260));
            let given = bench.call(7, COMMIT_PAGES, &[START, pages], NOW);
            assert_eq!(given, Given::Plans, "{name}");
            if pages == 2 {
                then(&mut bench);
                halts_in(&mut bench, name, |bench| {
                    resumes(bench, Giver::Memory, ROOT)
                });
                continue;
            }
            let returned = resumes(&mut bench, Giver::Memory, ROOT);
            assert_eq!(returned, Given::Returns(7, 260));
            then(&mut bench);
            bench.load(7, COMMIT_PAGES, &[START + 0x1000, 1]);
            let before = bench.fixture.state();
            assert_eq!(bench.enter(svc(0), NOW), Given::Halts, "{name}");
            let after = bench.fixture.state();
            assert_eq!(after.contexts, before.contexts, "{name}");
            assert_eq!(after.pool.1[3], before.pool.1[3] - 1, "{name}");
        }
    }
}

/// The steps that no operation gives without a broken premise: of a commit a failure after
/// the first write-back, which is no status of the call, and the end of the boot of a root;
/// and of the end of a process such a failure, and the end of the calling thread while that
/// keeps its dispatch. The end of the root halts too.
#[test]
fn a_failed_step_and_the_end_of_a_boot_halt() {
    let mut bench = Bench::started();
    let (thread, process) = (THREAD, ROOT);
    let (bounds, caller) = (window().expect("the window"), Party { thread, process });
    let failed = Step::Failed(CreationError::InvalidState);
    for step in [failed, Step::Complete] {
        halts_in(&mut bench, "a step", |bench| {
            bench.on(|root, cpu| {
                let places = places(root);
                let step = entry::stepped(root, cpu, &bounds, caller, step, NOW);
                given(step, &places)
            })
        });
    }
    use lifecycle::Step as End;
    let failed = End::Failed(LifecycleError::InvalidState);
    for step in [failed, End::NoReturn, End::Halt] {
        halts_in(&mut bench, "a step of an end", |bench| {
            bench.on(|root, cpu| {
                let places = places(root);
                let step = entry::process_stepped(root, cpu, &bounds, caller, ROOT, step, NOW);
                given(step, &places)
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

/// The settlement of a wait that a revocation ends fails after the write-back of the
/// mark, here since the thread that serves the call, whose loan it ends, is no longer
/// live. The call is not ended, and the `revoke` is not made again.
#[test]
fn a_failed_settlement_of_a_revocation_halts() {
    let (mut bench, [server, _]) = Bench::parties();
    bench.endpoint(4, server);
    bench.grant(4, 2, 0, 1);
    bench.grant(4, 1, 1, 1);
    bench.makes(7, YIELD, &[], 0);
    bench.makes(0, RECEIVE, &[handle(1), 0, 2, 3], 1);
    let call = bench.makes(1, CALL, &[handle(1), 1, 2, 0, 0, 0], 7);
    bench.release(server);
    bench.load(7, REVOKE, &[handle(4)]);
    let before = bench.fixture.state().contexts;
    assert_eq!(bench.enter(svc(0), NOW), Given::Halts);
    assert_eq!(bench.fixture.state().contexts, before);
    assert_eq!(bench.results(1), call);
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
