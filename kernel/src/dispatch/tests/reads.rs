//! What a test image reads between two transitions: the current thread of the CPU
//! and the numbers of what is in use.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, NOW};
use super::*;
use crate::creation::tests::{ROOT, THREAD};
use crate::ledger::Class;
use crate::objects::{ObjectKind, ObjectRef};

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
/// notifications, and then the pages, the capabilities and the ASIDs in use, in this
/// order: the pair of the root with what it holds, then other objects of each pool, pages
/// and capabilities of the root, then a process with an address space, and one in the last
/// slot. The reading changes nothing.
#[test]
fn the_counts_are_the_allocated_slots_the_pages_the_capabilities_and_the_asids() {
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
        assert_eq!(given[..4], pools.map(|pool| objects.counts(pool).allocated));
        given
    };
    assert_eq!(read(&mut bench), [1, 1, 0, 0, 0, 2, 1]);
    for (pool, more) in pools.into_iter().zip([1, 1, 4, 5]) {
        for _ in 0..more {
            bench.object(pool);
        }
    }
    let thread = bench.object(Pool::Thread);
    for slot in 2..7 {
        bench.install(slot, ObjectKind::Thread, thread);
    }
    let root = &mut bench.fixture.root;
    for _ in 0..6 {
        assert!(root.pool.take(&mut root.objects, ROOT).is_ok());
    }
    assert_eq!(read(&mut bench), [2, 3, 4, 5, 6, 7, 1]);
    bench.process(thread);
    assert_eq!(read(&mut bench), [3, 3, 4, 5, 6, 7, 2]);
    let spaces = &mut bench.fixture.root.slots.spaces;
    spaces[PROCESSES - 1] = spaces[ROOT.slot as usize];
    assert_eq!(read(&mut bench)[6], 3);
}
