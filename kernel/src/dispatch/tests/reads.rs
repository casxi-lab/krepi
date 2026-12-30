//! What a test image reads between two transitions: the current thread of the CPU
//! and the numbers of the allocated slots.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, NOW};
use super::*;
use crate::creation::tests::{ROOT, THREAD};
use crate::ledger::Class;
use crate::objects::ObjectRef;

/// Of two threads of two processes the one that has the dispatch is the current
/// thread, with its own process, its own slot and its own saved context. A CPU
/// without a dispatch has none, and a thread without a process is none. The
/// reading changes nothing.
#[test]
fn the_current_thread_is_given_with_its_process_and_its_context() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Control, 8);
    let process = bench.process(other);
    let read = |bench: &mut Bench| {
        let before = (bench.fixture.state(), bench.records());
        let given = bench.on(|root, cpu| {
            let place = |context: &mut Context| &raw const *context;
            running(root, cpu)
                .map(|current| (current.process, current.thread, place(current.context)))
        });
        assert!((bench.fixture.state(), bench.records()) == before);
        given
    };
    assert_eq!(read(&mut bench), None);
    assert_eq!(bench.start(NOW), Ok(260));
    let expected = |bench: &mut Bench, thread: ObjectRef, reference| {
        let place = &raw const *bench.context(thread.slot);
        Some((Process { reference }, thread.slot, place))
    };
    let of_root = expected(&mut bench, THREAD, ROOT);
    assert_eq!(read(&mut bench), of_root);
    assert_eq!(bench.call(7, 1, &[], 251), Given::Returns(other.slot, 259));
    let of_other = expected(&mut bench, other, process);
    assert_eq!(read(&mut bench), of_other);
    bench.fixture.root.slots.processes[other.slot as usize] = None;
    assert_eq!(read(&mut bench), None);
}

/// The counts are those of the object table, of processes, threads, endpoints and
/// notifications in this order: the pair of the root, then other objects of each
/// pool. The reading changes nothing.
#[test]
fn the_counts_are_the_allocated_slots_of_the_four_pools() {
    let mut bench = Bench::started();
    let pools = [
        Pool::Process,
        Pool::Thread,
        Pool::Endpoint,
        Pool::Notification,
    ];
    let read = |bench: &mut Bench| {
        let before = (bench.fixture.state(), bench.records());
        let given = bench.on(|root, _| counts(root));
        assert!((bench.fixture.state(), bench.records()) == before);
        let objects = &bench.fixture.root.objects;
        assert_eq!(given, pools.map(|pool| objects.counts(pool).allocated));
        given
    };
    assert_eq!(read(&mut bench), [1, 1, 0, 0]);
    for (pool, more) in pools.into_iter().zip([1, 2, 4, 5]) {
        for _ in 0..more {
            bench.object(pool);
        }
    }
    assert_eq!(read(&mut bench), [2, 3, 4, 5]);
}
