//! The composition of a transition: the first dispatch of the root, the address
//! space of a return, the wake of a CPU that waits, the expiry of waits before the
//! event, an interrupt before a return, and the write set of an operation that
//! fails.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, IRQ, NOW, PENDING, WAKE, handle, svc};
use super::*;
use crate::capabilities::Rights;
use crate::creation::tests::{Fixture, ROOT, THREAD};
use crate::ipc::{self, Returned};
use crate::ledger::Class;
use crate::objects::{ObjectKind, ObjectRef, Pool};
use crate::waits::{self, Party, WaitReturn};
use std::vec::Vec;

/// The first dispatch is that of the root, with the deadline of its time slice,
/// which the timer has too, and changes neither the address space nor a saved
/// context. A second call finds a dispatch, and without a ready thread there is
/// none to choose: both are errors.
#[test]
fn start_chooses_the_root_and_gives_its_deadline() {
    let mut bench = Bench::booted();
    let before = bench.fixture.state();
    assert_eq!(bench.start(NOW), Ok(260));
    let queues = &bench.fixture.queues;
    let running = scheduler::running(queues).expect("a dispatch");
    assert_eq!((running.thread, running.deadline), (THREAD, 260));
    assert_eq!(scheduler::timer(queues), Some(260));
    let after = bench.fixture.state();
    assert_eq!(after.ready[0], (Vec::new(), false));
    assert_eq!(after.contexts, before.contexts);
    assert_eq!(after.spaces, before.spaces);
    assert_eq!(bench.start(NOW), Err(SchedulerError::InvalidState));
    assert_eq!(bench.enter(IRQ, 259), Given::Returns(7, 260));

    let mut idle = Bench::of(Fixture::new);
    assert_eq!(idle.start(NOW), Err(SchedulerError::InvalidState));
}

/// The return adds the executing CPU to the CPU record of the address space.
#[test]
fn a_return_joins_the_cpu_to_the_address_space() {
    let mut bench = Bench::started();
    for (number, cpus) in [(0, "cpus: 1 "), (3, "cpus: 9 ")] {
        let images = bench.fixture.images();
        bench.on(|root, cpu| {
            cpu.number = number;
            let given = entry(root, cpu, Lent { images }, IRQ, NOW);
            assert!(matches!(given, Transition::Return(_)));
        });
        let space = bench.fixture.state().spaces[3].clone();
        assert!(space.expect("a space").contains(cpus), "{number}");
    }
}

/// The return of a thread of another process than that of the caller has the
/// address space of its own process, whose value [`Bench::enter`] checks, and
/// adds the CPU to the CPU record of that space alone.
#[test]
fn a_return_to_a_thread_of_another_process_has_its_address_space() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Control, 8);
    let process = bench.process(other);
    assert_eq!(bench.start(NOW), Ok(260));
    let cpus = |bench: &Bench| {
        let spaces = bench.fixture.state().spaces;
        [process, ROOT].map(|process| {
            let space = spaces[process.slot as usize].as_deref();
            space.expect("a space").contains("cpus: 1 ")
        })
    };
    assert_eq!(bench.call(7, 1, &[], 251), Given::Returns(other.slot, 259));
    assert_eq!(cpus(&bench), [true, false]);
    assert_eq!(bench.call(other.slot, 1, &[], 252), Given::Returns(7, 262));
    assert_eq!(cpus(&bench), [true, true]);
}

/// A CPU whose ready thread has no credit left waits until the end of the period,
/// or until the first deadline of a wait when that is earlier, and then runs the
/// thread that this time makes ready. The root spends its 20 ticks of the period
/// in two time slices.
#[test]
fn a_cpu_whose_ready_thread_has_no_credit_wakes_at_the_end_of_the_period() {
    let mut bench = Bench::started();
    assert_eq!(bench.enter(IRQ, 260), Given::Returns(7, 270));
    assert_eq!(bench.enter(IRQ, 270), Given::Waits(Some(300)));
    assert_eq!(bench.enter(WAKE, 299), Given::Waits(Some(300)));
    assert_eq!(bench.enter(WAKE, 300), Given::Returns(7, 310));

    // The other thread, in the slot 0, sleeps until the deadline.
    for (deadline, wake, next) in [
        (290, 290, Given::Returns(0, 300)),
        (350, 300, Given::Returns(7, 310)),
    ] {
        let mut bench = Bench::booted();
        assert_eq!(bench.thread(Class::Interactive, 20).slot, 0);
        assert_eq!(bench.start(NOW), Ok(260));
        assert_eq!(bench.enter(IRQ, 260), Given::Returns(7, 270));
        assert_eq!(bench.enter(IRQ, 270), Given::Returns(0, 280));
        let slept = bench.call(0, 2, &[deadline], 272);
        assert_eq!(slept, Given::Waits(Some(wake)));
        assert_eq!(bench.enter(WAKE, wake), next);
    }
}

/// A thread whose sleep has expired is ready before the operation of the same
/// transition: of two threads of one class it is before the one that yields, so
/// it runs next, with its result.
#[test]
fn an_expired_sleep_is_settled_before_the_operation() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Control, 8);
    assert_eq!(bench.start(NOW), Ok(260));
    // The other has 8 ticks of credit, and the root 12.
    assert_eq!(bench.call(7, 1, &[], 251), Given::Returns(other.slot, 259));
    // The end of that sleep is the external deadline of the next dispatch.
    let slept = bench.call(other.slot, 2, &[255], 252);
    assert_eq!(slept, Given::Returns(7, 255));
    assert_eq!(bench.results(other.slot)[0], 255);
    // One tick is spent, so 7 of credit are left.
    assert_eq!(bench.call(7, 1, &[], 255), Given::Returns(other.slot, 262));
    assert_eq!(bench.results(other.slot), [0; 6]);
    assert_eq!(bench.results(7), [0; 6]);
}

/// Of a class above that of the current thread, a thread whose sleep has expired
/// runs next, after the operation, which keeps its result.
#[test]
fn a_thread_that_an_expiry_makes_ready_stops_a_lower_class() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Interactive, 20);
    assert_eq!(bench.start(NOW), Ok(260));
    let slept = bench.call(7, 2, &[258], NOW);
    assert_eq!(slept, Given::Returns(other.slot, 258));
    let copied = bench.call(other.slot, 0x0010, &[handle(0), 5], 258);
    assert_eq!(copied, Given::Returns(7, 268));
    assert_eq!(bench.results(other.slot), [0, handle(5), 0, 0, 0, 0]);
    assert_eq!(bench.results(7), [0; 6]);
}

/// The state in which four threads of the class interactive wait until 270 and
/// the CPU is idle: in a receive, in a queued call, on a notification and in a
/// sleep, in this order. It gives the threads, and the endpoints of the first two.
pub(super) fn waiting() -> (Bench, [ObjectRef; 4], [ObjectRef; 2]) {
    let mut bench = Bench::booted();
    let threads = [(); 4].map(|()| bench.thread(Class::Interactive, 10));
    let [receiver, caller, waiter, sleeper] = threads;
    let ends = [Pool::Endpoint, Pool::Endpoint, Pool::Notification];
    let [served, unserved, signal] = ends.map(|pool| bench.object(pool));
    bench.write(|root, cpu| {
        let (copies, buffer) = (&mut cpu.working.ipc, &mut cpu.buffers.buffer);
        for (endpoint, bound) in [(served, receiver), (unserved, THREAD)] {
            let created = ipc::init_endpoint(copies, &mut root.objects, buffer, endpoint, bound);
            assert_eq!(created, Ok(()));
        }
        let capabilities = [
            (2, ObjectKind::Endpoint, served, Rights::RECEIVE),
            (3, ObjectKind::Endpoint, unserved, Rights::SEND),
            (4, ObjectKind::Notification, signal, Rights::WAIT),
        ];
        for (slot, kind, object, rights) in capabilities {
            let (tables, rights) = (&mut root.capabilities, rights.0 as u64);
            let made = tables.install(&root.objects, buffer, ROOT, slot, kind, object, rights, 0);
            assert_eq!(made.map(|handle| handle.0), Ok(handle(slot)));
        }
    });
    assert_eq!(bench.start(NOW), Ok(260));
    let slept = bench.call(7, 2, &[290], NOW);
    assert_eq!(slept, Given::Returns(receiver.slot, 260));
    let ipc_party = |thread| ipc::Party {
        thread,
        process: ROOT,
    };
    bench.write(|root, cpu| {
        let (calls, copies) = (&mut *root.calls, &mut *cpu.working);
        let (buffers, bounds) = (&mut *cpu.buffers, window().expect("the window"));
        let blocked = ipc::receive(
            &mut calls.ipc,
            &mut copies.ipc,
            &mut calls.waits,
            &mut copies.waits,
            &mut root.capabilities,
            cpu.queues,
            cpu.ledger,
            &mut root.objects,
            &mut buffers.buffer,
            &mut buffers.audit,
            &mut root.slots.contexts,
            &bounds,
            &CODES,
            ipc_party(receiver),
            handle(2),
            270,
            8,
            9,
            true,
            NOW,
        );
        assert_eq!(blocked, Ok(Returned::Blocked));
    });
    let next = bench.enter(PENDING, NOW);
    assert_eq!(next, Given::Returns(caller.slot, 260));
    bench.write(|root, cpu| {
        let (calls, copies) = (&*root.calls, &mut *cpu.working);
        let blocked = ipc::call(
            &calls.ipc,
            &mut copies.ipc,
            &calls.waits,
            &mut copies.waits,
            &mut root.capabilities,
            cpu.queues,
            cpu.ledger,
            &mut root.objects,
            &mut cpu.buffers.buffer,
            ipc_party(caller),
            handle(3),
            [1, 2],
            270,
            None,
            true,
            NOW,
        );
        assert_eq!(blocked, Ok(Returned::Blocked));
    });
    let next = bench.enter(PENDING, NOW);
    assert_eq!(next, Given::Returns(waiter.slot, 260));
    bench.write(|root, cpu| {
        let (waits, copies) = (&root.calls.waits, &mut cpu.working.waits);
        let (tables, objects) = (&root.capabilities, &mut root.objects);
        let buffer = &mut cpu.buffers.buffer;
        let caller = Party {
            thread: waiter,
            process: ROOT,
        };
        let blocked = waits::wait(
            waits,
            copies,
            tables,
            objects,
            buffer,
            caller,
            handle(4),
            270,
            NOW,
        );
        assert_eq!(blocked, Ok(WaitReturn::Blocked));
        let stopped = scheduler::block(cpu.queues, cpu.ledger, objects, buffer, NOW);
        assert_eq!(stopped, Ok(()));
    });
    let next = bench.enter(PENDING, NOW);
    assert_eq!(next, Given::Returns(sleeper.slot, 260));
    let slept = bench.call(sleeper.slot, 2, &[270], NOW);
    assert_eq!(slept, Given::Waits(Some(270)));
    (bench, threads, [served, unserved])
}

/// Every wait of each kind whose deadline has passed ends in one transition, in
/// the order in which the waits began: a receive, a call and a wait on a
/// notification with `TIMED_OUT`, a sleep with `OK`. Each thread is ready once,
/// and no other field of its saved context changes; no thread is left on the
/// endpoints; a wait with a later deadline goes on.
#[test]
fn every_expired_wait_ends_with_the_result_of_its_kind() {
    let (mut bench, threads, endpoints) = waiting();
    let quiet = |bench: &Bench| endpoints.map(|end| bench.fixture.root.calls.ipc.is_quiet(end));
    assert_eq!(quiet(&bench), [false, false]);
    let mut expected = bench.fixture.state().contexts;
    for (thread, code) in threads.iter().zip([11, 11, 11, 0]) {
        let results = &mut expected[thread.slot as usize].0[..6];
        results.copy_from_slice(&[code, 0, 0, 0, 0, 0]);
    }
    let [receiver, caller, waiter, sleeper] = threads.map(|thread| thread.slot);
    assert_eq!(bench.enter(WAKE, 270), Given::Returns(receiver, 280));
    let state = bench.fixture.state();
    assert_eq!(state.contexts, expected);
    assert_eq!(quiet(&bench), [true, true]);
    let ready = Vec::from([caller, waiter, sleeper]);
    assert_eq!(state.ready[1], (ready, false));
    // The root is in a sleep until 290, in the class above.
    let given = bench.call(receiver, 1, &[], 290);
    assert_eq!(given, Given::Returns(7, 300));
}

/// An interrupt before a return is a transition of its own for the thread of
/// that return: before the deadline of its dispatch it goes on with it, and at
/// the deadline the next thread runs. The timer interrupt from EL0 does the same.
/// Neither writes a result.
#[test]
fn an_interrupt_before_a_return_is_handled_first() {
    for event in [PENDING, IRQ] {
        let mut bench = Bench::booted();
        let other = bench.thread(Class::Control, 8);
        assert_eq!(bench.start(NOW), Ok(260));
        let before = bench.fixture.state().contexts;
        assert_eq!(bench.enter(event, 259), Given::Returns(7, 260));
        assert_eq!(bench.enter(event, 260), Given::Returns(other.slot, 268));
        assert_eq!(bench.fixture.state().contexts, before);
    }
}

/// A transition some time after a deadline ends the wait and stops the dispatch as
/// one at the deadline does, whether a call, an interrupt from EL0 or one before a
/// return starts it.
#[test]
fn a_transition_after_a_deadline_ends_the_wait_and_the_dispatch() {
    for event in [svc(0), IRQ, PENDING] {
        let mut bench = Bench::booted();
        let other = bench.thread(Class::Control, 8);
        assert_eq!(bench.start(NOW), Ok(260));
        assert_eq!(bench.call(7, 1, &[], 251), Given::Returns(other.slot, 259));
        let slept = bench.call(other.slot, 2, &[255], 252);
        assert_eq!(slept, Given::Returns(7, 255));
        bench.load(7, 0x0010, &[handle(0), 5]);
        // The root has run since 252, so 1 tick of its time slice is left.
        assert_eq!(bench.enter(event, 261), Given::Returns(7, 262));
        assert_eq!(bench.results(other.slot), [0; 6]);
    }
}

/// A thread that becomes ready while one of a lower class runs, here by its
/// admission, runs at the next return, before the deadline of the dispatch.
#[test]
fn a_thread_of_a_higher_class_runs_at_the_next_return() {
    let mut bench = Bench::booted();
    let lower = bench.thread(Class::Interactive, 20);
    assert_eq!(bench.start(NOW), Ok(260));
    let slept = bench.call(7, 2, &[290], NOW);
    assert_eq!(slept, Given::Returns(lower.slot, 260));
    assert_eq!(bench.enter(PENDING, 251), Given::Returns(lower.slot, 260));
    let higher = bench.thread(Class::Control, 8);
    let given = bench.enter(PENDING, 251);
    assert_eq!(given, Given::Returns(higher.slot, 259));
}

/// A write set that fails at its fault-injection point is that of the operation
/// alone: the capability does not exist, the sleep that expired before it has
/// ended, and the call gets the status of that error. A thread that would have
/// blocked, or joined the tail of its queue with a whole time slice, runs on with
/// the rest of its own.
#[test]
fn a_failed_write_set_discards_the_operation_and_keeps_the_settlements() {
    for (number, arguments) in [(0x0010, &[handle(0), 5][..]), (2, &[400]), (1, &[])] {
        let mut bench = Bench::booted();
        let other = bench.thread(Class::Interactive, 20);
        assert_eq!(bench.start(NOW), Ok(260));
        let slept = bench.call(7, 2, &[252], NOW);
        assert_eq!(slept, Given::Returns(other.slot, 252));
        let slept = bench.call(other.slot, 2, &[255], 252);
        assert_eq!(slept, Given::Returns(7, 255));
        bench.load(7, number, arguments);
        let entries = bench.fixture.root.objects.entries().to_vec();
        // The root has run since 252, so 7 ticks of its time slice are left.
        let given = bench.enter_at_fault(svc(0), 255);
        assert_eq!(given, Given::Returns(7, 262), "{number:#x}");
        assert_eq!(bench.results(7), [6, 0, 0, 0, 0, 0]);
        assert_eq!(bench.results(other.slot), [0; 6]);
        assert!(bench.fixture.root.objects.entries() == entries);
        let ready = Vec::from([other.slot]);
        assert_eq!(bench.fixture.state().ready[1], (ready, false));
    }
}
