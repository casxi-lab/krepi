//! The host tests of the record that each cause of a user fault leaves, and of what a
//! query gives of a process in each of its states.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::*;
use crate::address_space::classify;

/// The address of an access of a program to its own window, and that of one to the
/// kernel.
const USER: u64 = 0x40_2000_1008;
const KERNEL: u64 = 0xffff_0000_4008_0010;

/// What a query gives: the state, the reason, the exit code and the CPU time for the
/// selector 0, and the cause, the flags, the bits of `EC` and the address for 1.
pub(super) fn seen(world: &mut World, who: Party, process: u64) -> [[u64; 4]; 2] {
    [0, 1].map(|selector| match world.query(who, process, selector) {
        Ok(Status::State {
            state,
            reason,
            code,
            cpu,
        }) => [state, reason, code, cpu],
        Ok(Status::Fault {
            cause,
            flags,
            ec,
            address,
        }) => [cause, flags, ec, address],
        Err(error) => panic!("{error:?}"),
    })
}

/// ex6: each user fault leaves the reason Faulted, the code 0 and its record, made from
/// what the classification gives of its syndrome: the eleven cases of the contract, an
/// alignment fault of a data access, a trapped `WFI`, a second cause `Other`, and a saved
/// context that is refused.
/// `FAR_EL1` always holds an address, which only the record of an abort or of a misaligned
/// access or branch keeps. A later fault or exit, of a process that is dying or dead, and
/// one by a reference that is not live, change nothing, and the thread does not return.
#[test]
fn ex6_each_cause_has_its_record() {
    let exceptions = [
        // A read of the guard of a stack, and a write of a sentinel of the kernel.
        (0x24, 0x07, USER, [1, 3, 0x24, USER]),
        (0x24, 0x4f, KERNEL, [2, 3, 0x24, KERNEL]),
        // A branch to a page without a mapping, to a data page, and to no multiple of 4.
        (0x20, 0x07, USER, [3, 3, 0x20, USER]),
        (0x20, 0x0f, USER, [4, 3, 0x20, USER]),
        (0x22, 0, USER + 2, [5, 3, 0x22, USER + 2]),
        // `UDF`, a read of `PMCCNTR_EL0`, `BRK #0x76` and a software step.
        (0x00, 0, USER, [6, 1, 0, 0]),
        (0x18, 0x30_e41b, USER, [7, 1, 0x18, 0]),
        (0x3c, 0x76, USER, [8, 1, 0x3c, 0]),
        (0x32, 0x22, USER, [9, 1, 0x32, 0]),
        // A load through a stack pointer that is no multiple of 16, and `HVC`.
        (0x26, 0, USER, [5, 1, 0x26, 0]),
        (0x00, 0, USER, [6, 1, 0, 0]),
        // The alignment fault of a data access, the trapped `WFI`, and a trapped
        // floating-point exception.
        (0x24, 0x21, USER + 1, [5, 3, 0x24, USER + 1]),
        (0x01, 0, USER, [7, 1, 0x01, 0]),
        (0x2c, 0, USER, [9, 1, 0x2c, 0]),
    ];
    let records = exceptions.map(|(class, syndrome, far, expected)| {
        let esr = class << 26 | 1 << 25 | syndrome;
        let (exception, cause) = classify(8, esr).expect("an entry from EL0");
        let cause = cause.expect("a user fault");
        (fault_record(exception, cause, esr, far), expected)
    });
    let refused = (FaultRecord::RefusedContext, [9, 0, 0, 0]);
    for (record, expected) in records.into_iter().chain([refused]) {
        let (mut world, [p]) = World::new::<1>();
        assert_eq!(world.fault(p.process, record), Step::NoReturn);
        let root = world.root;
        assert_eq!(seen(&mut world, root, handle(2)), [[1, 3, 0, 0], expected]);
    }

    let (mut world, [p]) = World::new::<1>();
    let mut stale = p;
    stale.process.generation += 1;
    for (who, state) in [(stale, State::Alive), (p, State::Dying), (p, State::Dead)] {
        world.fixture.root.slots.records[0].state = state;
        let fault = world.unchanged(|world| world.fault(who.process, FaultRecord::Undefined));
        let exit = world.unchanged(|world| world.exit(who, 1));
        assert_eq!((fault, exit), (Step::NoReturn, Ok(Step::NoReturn)));
    }
}

/// P runs for 3 ticks, Q for 1, and P for 2 more until its exit. Before the exit P gets its
/// own time without the 2 ticks of its current dispatch, and the root gets that of Q. After
/// it the root gets the state, the reason, the code and the 5 ticks of P, which stay while
/// Q runs on and once P is dead. An exit leaves no fault record.
#[test]
fn query_gives_the_state_the_reason_the_code_and_the_time() {
    let (mut world, [p, q]) = World::new::<2>();
    let root = world.root;
    for (who, ticks) in [(p, 3), (q, 1), (p, 2)] {
        world.run(who);
        world.now += ticks;
    }
    assert_eq!(seen(&mut world, p, handle(0)), [[0, 0, 0, 3], [0; 4]]);
    assert_eq!(seen(&mut world, root, handle(4)), [[0, 0, 0, 1], [0; 4]]);
    assert_eq!(world.exit(p, 9), Ok(Step::NoReturn));
    assert_eq!(seen(&mut world, root, handle(2)), [[1, 1, 9, 5], [0; 4]]);
    world.run(q);
    world.now += 1;
    world.run(root);
    assert_eq!(seen(&mut world, root, handle(4)), [[0, 0, 0, 2], [0; 4]]);
    assert_eq!(seen(&mut world, root, handle(2)), [[1, 1, 9, 5], [0; 4]]);
    set_dead(&mut world.fixture.root.slots.records, p.process.slot);
    assert_eq!(seen(&mut world, root, handle(2)), [[2, 1, 9, 5], [0; 4]]);
}
