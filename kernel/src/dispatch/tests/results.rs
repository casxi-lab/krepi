//! The result of a call in the saved context of its caller: after a success, a
//! failure, a blocked call and execution again.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, NOW, PENDING, SVC, WAKE, handle, svc};
use super::*;
use crate::address_space::{EL0_END, EL0_START};
use crate::creation::tests::{Registers, THREAD};
use crate::ledger::Class;
use crate::loader::Segment;
use crate::waits;

/// The numbers of the operations.
pub(super) const YIELD: u64 = 0x0001;
pub(super) const SLEEP: u64 = 0x0002;
pub(super) const COPY: u64 = 0x0010;
pub(super) const DERIVE: u64 = 0x0011;
pub(super) const CLOSE: u64 = 0x0012;
pub(super) const REVOKE: u64 = 0x0013;
pub(super) const CREATE_ENDPOINT: u64 = 0x0020;
pub(super) const CREATE_NOTIFICATION: u64 = 0x0021;
pub(super) const SPAWN_BEGIN: u64 = 0x0022;
pub(super) const SPAWN_SEGMENT: u64 = 0x0023;
pub(super) const SPAWN_GRANT: u64 = 0x0024;
pub(super) const SPAWN_COMMIT: u64 = 0x0025;
pub(super) const SPAWN_ABORT: u64 = 0x0026;
pub(super) const CALL: u64 = 0x0030;
pub(super) const RECEIVE: u64 = 0x0031;
pub(super) const REPLY: u64 = 0x0032;
pub(super) const SIGNAL: u64 = 0x0040;
pub(super) const WAIT: u64 = 0x0041;
pub(super) const WAIT_SET_ADD: u64 = 0x0042;
pub(super) const WAIT_SET_REMOVE: u64 = 0x0043;
pub(super) const WAIT_SET_WAIT: u64 = 0x0044;
pub(super) const RESERVE: u64 = 0x0050;
pub(super) const COMMIT_PAGES: u64 = 0x0051;
pub(super) const DECOMMIT: u64 = 0x0052;
pub(super) const MPROTECT: u64 = 0x0053;
pub(super) const RELEASE: u64 = 0x0054;
pub(super) const EXIT: u64 = 0x0060;
pub(super) const KILL: u64 = 0x0061;
pub(super) const QUERY: u64 = 0x0062;
pub(super) const REAP: u64 = 0x0063;
pub(super) const WATCH: u64 = 0x0064;

/// The registers of a `spawn_begin` of the root that passes: the image of the
/// directory for the slots 12 and 13, without a right or a share.
pub(super) const BEGIN: [u64; 5] = [handle(0), 13 << 16 | 12, 0, 0, 1];

/// Those of a `spawn_commit` of the root: the entry at the first page of the image, the
/// class interactive with the ceiling control, and amounts of the two lower classes.
pub(super) const COMMIT: [u64; 6] = [handle(0), 0x40_2000_0ffc, 2 << 8 | 1, 0, 10, 5];

/// Every register of the saved context of the root's thread.
fn saved(bench: &Bench) -> Registers {
    bench.fixture.state().contexts[7].clone()
}

/// The registers after the results are written, from those before the call.
fn with(mut registers: Registers, results: [u64; 6]) -> Registers {
    registers.0[..6].copy_from_slice(&results);
    registers
}

/// Each operation that completes gives `OK` with its results from `x1` and 0 in
/// the registers of `x1` to `x5` that it does not use, whatever they held, and
/// changes no other field of the saved context. The root has staged a child. The
/// commit of one, and the operations on private memory that give plans, have tests
/// with their plans, a call, its receive and its reply have one of their own, and the end
/// of a process has those of the module `lifecycle`.
#[test]
fn a_call_that_completes_gives_ok_with_its_results_and_zeros() {
    let mut bench = Bench::started();
    let segment = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
    let calls: [(u64, &[u64], u64); 22] = [
        (YIELD, &[], 0),
        (SLEEP, &[NOW], 0),
        (SLEEP, &[0], 0),
        (COPY, &[handle(0), 5], handle(5)),
        (DERIVE, &[handle(0), 31, 6, 0], handle(6)),
        (CLOSE, &[handle(5)], 0),
        (REVOKE, &[handle(6)], 0),
        (SPAWN_SEGMENT, &segment, 0),
        (SPAWN_GRANT, &[handle(1), 1, 2], 0),
        (SPAWN_ABORT, &[], 0),
        (SPAWN_BEGIN, &BEGIN, 0),
        (CREATE_ENDPOINT, &[handle(0), handle(1), 7], handle(7)),
        (CREATE_NOTIFICATION, &[handle(0), 8], handle(8)),
        (RESERVE, &[0, 2], 0x40_4000_0000),
        // A report names the ready position 1 and takes nothing; a wait takes the bits.
        (SIGNAL, &[handle(8), 5], 0),
        (WAIT_SET_ADD, &[1, handle(8)], 0),
        (WAIT_SET_WAIT, &[0], 2),
        (WAIT_SET_REMOVE, &[1], 0),
        (WAIT, &[handle(8), 0], 5),
        (QUERY, &[handle(0), 0], 0),
        (QUERY, &[handle(0), 1], 0),
        (WATCH, &[handle(0), handle(8), 1], 0),
    ];
    for (number, arguments, result) in calls {
        bench.load(7, number, arguments);
        let before = saved(&bench);
        assert_eq!(bench.enter(svc(0), NOW), Given::Returns(7, 260));
        let expected = with(before, [0, result, 0, 0, 0, 0]);
        assert_eq!(saved(&bench), expected, "{number:#x}");
    }
}

/// A call that the dispatch refuses, or whose operation does, gets the status of
/// the first check that fails and 0 in `x1` to `x5`. Nothing else changes: no
/// other field of its context, and no field of the state of the kernel or of its
/// records.
#[test]
fn a_refused_call_gets_its_status_and_changes_nothing_else() {
    let mut bench = Bench::started();
    // The first return joins the CPU to the address space.
    assert_eq!(bench.enter(PENDING, NOW), Given::Returns(7, 260));
    let segment = [0, 0x1000, 0x40_2000_0000, 0, 5];
    let with_flags = |flags| [0, 0x1000, 0x40_2000_0000, 0x1000, flags];
    let [_, slots, ..] = BEGIN;
    let [_, entry, class, amounts @ ..] = COMMIT;
    // A commit uses `x0` to `x5`, so `x6` is the first that it does not use.
    let commit = |create, entry, x6| {
        let [control, interactive, background] = amounts;
        [create, entry, class, control, interactive, background, x6]
    };
    let calls: [(u16, u64, &[u64], u64); 55] = [
        (1, COPY, &[handle(0), 5], 5),
        (1 << 15, COPY, &[handle(0), 5], 5),
        (0, 0x0014, &[], 5),
        // The unused `x2` comes before the handle, which names nothing.
        (0, COPY, &[handle(9), 5, 1], 3),
        (0, COPY, &[handle(9), 5], 2),
        (0, DERIVE, &[handle(0), 1 << 8, 5, 0], 3),
        (0, CLOSE, &[handle(9)], 2),
        (0, REVOKE, &[handle(9)], 2),
        (0, SPAWN_SEGMENT, &segment, 3),
        // The protections that an `mprotect` takes, which are no flags of a segment.
        (0, SPAWN_SEGMENT, &with_flags(1), 3),
        (0, SPAWN_SEGMENT, &with_flags(3), 3),
        (0, COPY, &[handle(0), 1], 7),
        // `x5`, which only a `call` and a `spawn_commit` use, and `x6`.
        (0, SLEEP, &[0, 0, 0, 0, 0, 1], 3),
        (0, SLEEP, &[0, 0, 0, 0, 0, 0, 1], 3),
        // For each operation that creates the first register that it does not use
        // before its handle, and errors of its own.
        (0, CREATE_ENDPOINT, &[handle(9), handle(1), 5, 1], 3),
        (0, CREATE_ENDPOINT, &[handle(9), handle(1), 5], 2),
        (0, CREATE_ENDPOINT, &[handle(0), handle(0), 5], 10),
        (0, CREATE_NOTIFICATION, &[handle(9), 5, 1], 3),
        (0, CREATE_NOTIFICATION, &[handle(9), 5], 2),
        (0, CREATE_NOTIFICATION, &[handle(0), 1], 7),
        (0, SPAWN_BEGIN, &[handle(9), slots, 0, 0, 1, 1], 3),
        (0, SPAWN_BEGIN, &[handle(9), slots, 0, 0, 1], 2),
        (0, SPAWN_BEGIN, &[handle(0), slots, 0, 0, 0], 3),
        (0, SPAWN_BEGIN, &BEGIN, 7),
        (0, SPAWN_GRANT, &[handle(9), 1, 2, 1], 3),
        (0, SPAWN_GRANT, &[handle(9), 1, 2], 2),
        (0, SPAWN_GRANT, &[handle(1), 1, 1], 7),
        (0, SPAWN_COMMIT, &commit(handle(9), entry, 1), 3),
        (0, SPAWN_COMMIT, &commit(handle(9), entry, 0), 2),
        (0, SPAWN_COMMIT, &commit(handle(9), entry + 2, 0), 3),
        // What is staged has no segment.
        (0, SPAWN_COMMIT, &commit(handle(0), entry, 0), 7),
        // For each operation on messages and waits the register after its arguments or
        // the form of these before its handle, and errors of its own.
        (0, CALL, &[handle(9), 1, 2, 0, 0, 0, 1], 3),
        (0, CALL, &[handle(9), 1, 2, 0, 0, 0], 2),
        (0, RECEIVE, &[handle(9), 0, 5, 5], 3),
        (0, RECEIVE, &[handle(9), 0, 5, 6], 2),
        (0, REPLY, &[handle(9), 1, 2, 1], 3),
        (0, REPLY, &[handle(0), 1, 2], 10),
        (0, SIGNAL, &[handle(9), 0], 3),
        (0, SIGNAL, &[handle(9), 1], 2),
        (0, WAIT, &[handle(9), 0, 1], 3),
        (0, WAIT, &[handle(0), 0], 10),
        (0, WAIT_SET_ADD, &[4, handle(9)], 3),
        (0, WAIT_SET_ADD, &[3, handle(9)], 2),
        (0, WAIT_SET_REMOVE, &[4], 3),
        (0, WAIT_SET_REMOVE, &[3], 7),
        (0, WAIT_SET_WAIT, &[NOW], 7),
        // The same for each operation on processes.
        (0, EXIT, &[0, 1], 3),
        (0, EXIT, &[1 << 32], 3),
        (0, KILL, &[handle(9), 1], 3),
        (0, KILL, &[handle(9)], 2),
        (0, QUERY, &[handle(9), 2], 3),
        (0, QUERY, &[handle(9), 0], 2),
        (0, REAP, &[handle(9), 1], 3),
        (0, REAP, &[handle(0)], 1),
        (0, WATCH, &[handle(9), handle(9), 0], 3),
    ];
    for (immediate, number, arguments, status) in calls {
        bench.load(7, number, arguments);
        bench.keeps(7, status, |bench| bench.enter(svc(immediate), NOW));
    }
}

/// The five argument registers of `spawn_segment` reach the fields of their names
/// in the plan of the caller. No two values are equal, and with the offset in the
/// place of the bytes of the file or of memory the segment would be accepted too,
/// so that only its fields show such an exchange.
#[test]
fn each_register_of_a_segment_reaches_its_field_of_the_plan() {
    let mut bench = Bench::started();
    let arguments = [0x2000, 0x1000, 0x40_2000_4000, 0x3000, 6];
    let given = bench.call(7, SPAWN_SEGMENT, &arguments, NOW);
    assert_eq!(given, Given::Returns(7, 260));
    assert_eq!(bench.results(7), [0; 6]);
    let segment = Segment {
        offset: 0x2000,
        file_bytes: 0x1000,
        address: 0x40_2000_4000,
        memory_bytes: 0x3000,
        flags: 6,
    };
    assert_eq!(bench.fixture.state().staged[3].plan.held(), [segment]);
}

/// A segment beyond the number that the limits allow has the status of a quota of
/// its caller, which the same error of a commit does not have.
#[test]
fn a_segment_too_many_is_an_overflow() {
    let mut bench = Bench::started();
    bench.fixture.root.limits.image_segments = 0;
    let segment = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
    let given = bench.call(7, SPAWN_SEGMENT, &segment, NOW);
    assert_eq!(given, Given::Returns(7, 260));
    assert_eq!(bench.results(7), [9, 0, 0, 0, 0, 0]);
}

/// A sleep of a thread whose wait has the last generation is refused, and the
/// thread keeps its dispatch.
#[test]
fn a_sleep_that_cannot_begin_its_wait_is_refused() {
    let mut bench = Bench::started();
    let waits = &mut bench.fixture.root.calls.waits;
    waits.set_generation(THREAD, u64::MAX);
    assert_eq!(bench.call(7, SLEEP, &[400], NOW), Given::Returns(7, 260));
    assert_eq!(bench.results(7), [9, 0, 0, 0, 0, 0]);
}

/// A sleep whose second entry fails, here for a thread that is no longer live,
/// leaves nothing of its first: no wait is pending, and the call is refused.
#[test]
fn an_operation_that_fails_after_its_first_entry_leaves_nothing() {
    let mut bench = Bench::started();
    bench.release(THREAD);
    assert_eq!(bench.call(7, SLEEP, &[400], NOW), Given::Returns(7, 260));
    assert_eq!(bench.results(7), [8, 0, 0, 0, 0, 0]);
    let waits = &bench.fixture.root.calls.waits;
    assert_eq!(waits::first_deadline(waits, &Working::empty().waits), None);
}

/// A sleep until a later time writes nothing. The CPU, which has no other thread,
/// waits until that time, also after a wake before it. The transition at that
/// time writes the result, and the thread runs with a whole time slice in the
/// credit of a new period.
#[test]
fn a_blocked_call_gets_its_result_when_its_wait_ends() {
    let mut bench = Bench::started();
    bench.load(7, SLEEP, &[400]);
    let before = saved(&bench);
    assert_eq!(bench.enter(svc(0), 255), Given::Waits(Some(400)));
    assert_eq!(saved(&bench), before);
    assert_eq!(bench.enter(WAKE, 399), Given::Waits(Some(400)));
    assert_eq!(saved(&bench), before);
    assert_eq!(bench.enter(WAKE, 400), Given::Returns(7, 410));
    assert_eq!(saved(&bench), with(before, [0; 6]));
}

/// Each step of a revocation but the last writes no result and moves `elr` from
/// the address after the `SVC` to the `SVC`; the thread makes the same call, and
/// the last step gives the result. The first call marks the capability, and the
/// others delete four of its five descendants and the last.
#[test]
fn a_call_made_again_keeps_its_registers_and_moves_elr_to_the_svc() {
    let mut bench = Bench::started();
    for slot in 2..7 {
        let arguments = [handle(0), 1, slot, 0];
        let given = bench.call(7, DERIVE, &arguments, NOW);
        assert_eq!(given, Given::Returns(7, 260));
        assert_eq!(bench.results(7), [0, handle(slot), 0, 0, 0, 0]);
    }
    bench.load(7, REVOKE, &[handle(0)]);
    let mut again = saved(&bench);
    // The registers after the general ones are `sp` and `elr`.
    assert_eq!(again.0[32], SVC + 4);
    again.0[32] = SVC;
    for _ in 0..2 {
        assert_eq!(bench.enter(svc(0), NOW), Given::Returns(7, 260));
        assert_eq!(saved(&bench), again);
        // The thread executes the `SVC` again.
        bench.context(7).elr = SVC + 4;
    }
    let before = saved(&bench);
    assert_eq!(bench.enter(svc(0), NOW), Given::Returns(7, 260));
    assert_eq!(saved(&bench), with(before, [0; 6]));
    let gone = bench.call(7, CLOSE, &[handle(2)], NOW);
    assert_eq!(gone, Given::Returns(7, 260));
    assert_eq!(bench.results(7), [2, 0, 0, 0, 0, 0]);
}

/// After a step of a revocation that ends at a later time than the deadline of the
/// dispatch the next thread runs, and the caller returns to its `SVC` after it.
#[test]
fn a_call_made_again_stops_at_the_deadline_of_its_dispatch() {
    let mut bench = Bench::booted();
    let other = bench.thread(Class::Control, 8);
    assert_eq!(bench.start(NOW), Ok(260));
    let derived = bench.call(7, DERIVE, &[handle(0), 1, 2, 0], NOW);
    assert_eq!(derived, Given::Returns(7, 260));
    let given = bench.call(7, REVOKE, &[handle(0)], 261);
    assert_eq!(given, Given::Returns(other.slot, 269));
    // The root has spent 11 of its 12 ticks of credit.
    let given = bench.call(other.slot, YIELD, &[], 262);
    assert_eq!(given, Given::Returns(7, 263));
    assert_eq!(bench.context(7).elr, SVC);
}

/// A step of a revocation whose write set fails is refused, not made again.
#[test]
fn a_step_of_a_revocation_whose_write_set_fails_is_refused() {
    let mut bench = Bench::started();
    let derived = bench.call(7, DERIVE, &[handle(0), 1, 2, 0], NOW);
    assert_eq!(derived, Given::Returns(7, 260));
    bench.load(7, REVOKE, &[handle(0)]);
    let entries = bench.fixture.root.objects.entries().to_vec();
    let given = bench.enter_at_fault(svc(0), NOW);
    assert_eq!(given, Given::Returns(7, 260));
    assert_eq!(bench.results(7), [6, 0, 0, 0, 0, 0]);
    assert_eq!(bench.context(7).elr, SVC + 4);
    assert!(bench.fixture.root.objects.entries() == entries);
}

/// The codes of the outcomes of a wait, each by its name.
#[test]
fn an_outcome_of_a_wait_has_the_code_of_its_status() {
    assert_eq!(CODES.success, 0);
    assert_eq!(CODES.timeout, 11);
    assert_eq!(CODES.peer_closed, 13);
    assert_eq!(CODES.revoked, 15);
    assert_eq!(CODES.stale_reference, 8);
    assert_eq!(CODES.loan_depth, 6);
}

/// The bounds of a saved context are the EL0 window: the code from its start to
/// before its end, and the stack to its end.
#[test]
fn the_bounds_of_a_saved_context_are_the_window() {
    let bounds = window().expect("the window");
    for (elr, sp, accepted) in [
        (EL0_START, EL0_START, true),
        (EL0_END - 4, EL0_END, true),
        (EL0_START - 4, EL0_END, false),
        (EL0_END, EL0_END, false),
        (EL0_START, EL0_START - 16, false),
        (EL0_START, EL0_END + 16, false),
    ] {
        let context = Context::new(elr, sp);
        assert_eq!(context.validate(&bounds).is_ok(), accepted, "{elr:#x}");
    }
}
