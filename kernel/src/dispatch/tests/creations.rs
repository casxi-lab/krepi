//! The calls that create objects or stage a child: the registers of each reach
//! the arguments of their names, the caller is the process of the current thread,
//! and who ends their write sets, also after an error.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, NOW, handle, svc};
use super::results::*;
use super::*;
use crate::capabilities::Handle;
use crate::creation::tests::{Held, ROOT};
use crate::creation::{CreationError, Staging, create_endpoint};
use crate::ledger::Class;
use crate::loader::Plan;
use crate::objects::Limits;
use operations::{Ending, Staged};

/// Makes the call of the root and gives its registers `x0` and `x1`.
fn calls(bench: &mut Bench, number: u64, arguments: &[u64]) -> [u64; 2] {
    let given = bench.call(7, number, arguments, NOW);
    assert_eq!(given, Given::Returns(7, 260), "{number:#x}");
    let [status, first, others @ ..] = bench.results(7);
    assert_eq!(others, [0; 4]);
    [status, first]
}

/// The registers of `spawn_begin` and of `spawn_grant` reach the fields of their
/// names in the record of the caller, for the image of the directory that the
/// board lends. No two registers of a call have one value.
#[test]
fn each_register_of_a_staging_call_reaches_its_field_of_the_record() {
    let mut bench = Bench::started();
    assert_eq!(calls(&mut bench, SPAWN_ABORT, &[]), [0, 0]);
    let slots_and_masks = 11 << 37 | 21 << 32 | 12 << 16 | 13;
    let object_shares = 7 << 42 | 8 << 21 | 1;
    let begin = [handle(0), slots_and_masks, 6 << 32 | 5, object_shares, 1];
    assert_eq!(calls(&mut bench, SPAWN_BEGIN, &begin), [0, 0]);
    let grant = [handle(1), 5, 4];
    assert_eq!(calls(&mut bench, SPAWN_GRANT, &grant), [0, 0]);
    let mut expected = Held {
        staged: true,
        plan: Plan::new(1, 0x3000, 0x4000),
        request: [13, 12, 21, 11],
        shares: Limits {
            child_processes: 1,
            endpoints: 8,
            notifications: 7,
            committed_pages: 5,
            loaded_pages: 6,
        },
        count: 1,
        ..Staging::EMPTY.held()
    };
    expected.grants[0] = grant;
    assert_eq!(bench.fixture.state().staged[3], expected);
}

/// The caller is the process of the current thread: a process with an empty table
/// has no creation right and has staged nothing, whatever the root has. An unused
/// register is refused before what it has not staged.
#[test]
fn the_caller_of_a_creation_is_the_process_of_the_current_thread() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Control, 8);
    bench.process(other);
    assert_eq!(bench.start(NOW), Ok(260));
    let next = bench.call(7, 1, &[], NOW);
    assert_eq!(next, Given::Returns(other.slot, 258));
    let before = bench.fixture.state().staged;
    for (number, arguments, status) in [
        (CREATE_ENDPOINT, &[handle(0), handle(1), 5][..], 2),
        (CREATE_NOTIFICATION, &[handle(0), 5], 2),
        (SPAWN_BEGIN, &BEGIN, 2),
        (SPAWN_SEGMENT, &[0, 0x1000, 0x40_2000_0000, 0x1000, 5], 7),
        (SPAWN_GRANT, &[handle(1), 1, 2], 2),
        (SPAWN_ABORT, &[1], 3),
        (SPAWN_ABORT, &[], 7),
    ] {
        let given = bench.call(other.slot, number, arguments, NOW);
        assert_eq!(given, Given::Returns(other.slot, 258));
        assert_eq!(bench.results(other.slot), [status, 0, 0, 0, 0, 0]);
    }
    assert_eq!(bench.fixture.state().staged, before);
}

/// The write sets of the four calls that stage are their own: each has ended when
/// the entry returns, so the fault-injection point of the dispatch reaches none.
#[test]
fn a_staging_call_ends_its_own_write_set() {
    let mut bench = Bench::started();
    let segment = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
    for (number, arguments) in [
        (SPAWN_SEGMENT, &segment[..]),
        (SPAWN_GRANT, &[handle(1), 1, 2]),
        (SPAWN_ABORT, &[]),
        (SPAWN_BEGIN, &BEGIN),
    ] {
        let staged = bench.fixture.state().staged;
        bench.load(7, number, arguments);
        let given = bench.enter_at_fault(svc(0), NOW);
        assert_eq!(given, Given::Returns(7, 260));
        assert_eq!(bench.results(7), [0; 6], "{number:#x}");
        assert_ne!(bench.fixture.state().staged, staged, "{number:#x}");
    }
}

/// Every field of the state after a call that fails, when there is one, and then
/// a copy and the creation of an endpoint and of a notification that pass.
fn after(failed: &dyn Fn(&mut Bench)) -> impl PartialEq + use<> {
    let mut bench = Bench::started();
    failed(&mut bench);
    let next = [
        (COPY, &[handle(0), 9][..], 9),
        (CREATE_ENDPOINT, &[handle(0), handle(1), 5], 5),
        (CREATE_NOTIFICATION, &[handle(0), 6], 6),
    ];
    for (number, arguments, slot) in next {
        assert_eq!(calls(&mut bench, number, arguments), [0, handle(slot)]);
    }
    (bench.fixture.state(), bench.records())
}

/// The dispatch discards the write set and the copies of a creation that fails:
/// at each of its 4 items, at the write-back, and with an error of the module
/// `ipc`, which no state gives, after its copy of the endpoint has been made. The
/// calls after it give the state that they give without it.
#[test]
fn a_creation_that_fails_leaves_nothing_to_the_next_calls() {
    let alone = after(&|_| ());
    let endpoint = (CREATE_ENDPOINT, &[handle(0), handle(1), 12][..]);
    let notification = (CREATE_NOTIFICATION, &[handle(0), 12][..]);
    for (number, arguments) in [endpoint, notification] {
        for room in 0..4 {
            let failed = after(&|bench| {
                bench.fixture.fill(None, room);
                assert_eq!(calls(bench, number, arguments), [6, 0], "{room}");
            });
            assert!(failed == alone, "{number:#x}, {room}");
        }
        let failed = after(&|bench| {
            bench.load(7, number, arguments);
            let given = bench.enter_at_fault(svc(0), NOW);
            assert_eq!(given, Given::Returns(7, 260));
            assert_eq!(bench.results(7), [6, 0, 0, 0, 0, 0]);
        });
        assert!(failed == alone, "{number:#x}, at the write-back");
    }
    let failed = after(&|bench| {
        let ending = bench.on(|root, cpu| {
            let (create, thread) = (Handle(handle(0)), Handle(handle(1)));
            let (copies, buffer) = (&mut cpu.working.ipc, &mut cpu.buffers.buffer);
            let made = create_endpoint(root, copies, buffer, ROOT, create, thread, 12);
            assert_eq!(made, Ok(Handle(handle(12))));
            assert!(!cpu.working.ipc.settled());
            let error = CreationError::Ipc(IpcError::StaleReference);
            let Staged::Open(result) = operations::created(Err(error)) else {
                panic!("a write set in progress");
            };
            operations::end(
                &mut root.objects,
                &mut root.capabilities,
                &mut root.slots.contexts,
                root.calls,
                cpu,
                &window().expect("the window"),
                result,
                FaultPoint::NONE,
            )
        });
        assert!(matches!(ending, Ending::Failure(Status::ObjectGone)));
    });
    assert!(failed == alone, "an error of the module ipc");
}
