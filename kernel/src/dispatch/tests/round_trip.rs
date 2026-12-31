//! The round trip of a commit: `entry`, and `resume` for each plan that the host
//! double of the board executes, up to the return. The plans are compared with the
//! list that the tests of the module `creation` compute from the contract.
//!
//! Feature: krepi.kernel.dispatch

use super::bench::{Bench, Given, NOW, PENDING, given, handle, places, svc};
use super::results::{BEGIN, COMMIT, SPAWN_ABORT, SPAWN_BEGIN, SPAWN_COMMIT, SPAWN_SEGMENT};
use super::*;
use crate::creation::tests::round_trip::{self as model, Given as Planned, Memory};
use crate::ledger::{Amounts, Class};
use crate::page_tables::ENTRIES;
use std::boxed::Box;

/// The segments of the child, one of them with a page of the file and one without.
const TEXT: [u64; 5] = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
const DATA: [u64; 5] = [0x1000, 0x800, 0x40_2000_1000, 0x2000, 6];

impl Bench {
    /// Stages that child of the root, for the slots 12 and 13 of its table, with 6
    /// loaded and 5 committed pages.
    pub(super) fn stages(&mut self) {
        let [create, slots, _, objects, image] = BEGIN;
        let begin = [create, slots, 6 << 32 | 5, objects, image];
        let calls = [
            (SPAWN_ABORT, &[][..]),
            (SPAWN_BEGIN, &begin),
            (SPAWN_SEGMENT, &TEXT),
            (SPAWN_SEGMENT, &DATA),
        ];
        for (number, arguments) in calls {
            let given = self.call(7, number, arguments, NOW);
            assert!(matches!(given, Given::Returns(7, _)), "{number:#x}");
            assert_eq!(self.results(7), [0; 6], "{number:#x}");
        }
    }

    /// Enters the event at `now` as the board does: it executes each plan and then
    /// gives its pending value back, with no other time. The plans are the copy of
    /// the lower kernel set and `expected`, each once and for the child in slot 0,
    /// and what comes after the last is the result.
    fn commits(&mut self, event: Event, now: u64, expected: &[Planned]) -> Given {
        let mut memory: Box<Memory> = Box::new([[0; ENTRIES]; _]);
        let mut pending = None;
        for index in 0..=expected.len() + 1 {
            let used = self.fixture.store(0, &memory);
            let last = self.lend(|root, cpu, lent| {
                let places = places(root);
                let transition = match pending.take() {
                    None => entry(root, cpu, lent, event, now),
                    Some(value) => resume(root, cpu, lent, value),
                };
                let planned = index.checked_sub(1).and_then(|index| expected.get(index));
                pending = Some(match (transition, planned) {
                    (Transition::Write(TablePlan::Clone(mut plan), 0, pending), _) => {
                        assert_eq!(index, 0);
                        while let Some(step) = plan.next() {
                            model::execute(&mut memory, &[step]);
                        }
                        pending
                    }
                    (Transition::Write(TablePlan::Page(plan), 0, pending), Some(planned)) => {
                        assert_eq!(Some(plan), model::writes(&memory, 0, used, *planned));
                        model::execute(&mut memory, &plan.steps[..plan.len]);
                        pending
                    }
                    (Transition::Frame(plan, pending), Some(Planned::Frame(copy))) => {
                        assert_eq!(plan, *copy);
                        pending
                    }
                    (transition, None) if index > 0 => return Some(given(transition, &places)),
                    _ => panic!("another plan at {index}, or one for another slot"),
                });
                None
            });
            if let Some(last) = last {
                return last;
            }
        }
        panic!("a plan too many")
    }
}

/// The number of the plans of the child after the first: a mapping of `TEXT`, a copy
/// and two mappings of `DATA`, and the four pages of the stack.
const PLANS: usize = 8;

/// A commit gives the caller `OK` and its handles to the child and to its thread
/// after the last plan, and changes no other saved context. At 255 the root has half
/// of its time slice left and goes on until the end of it. At 260 it has none, so a
/// child of its class runs first, with the address space of the child, until its 8
/// ticks from the time of the call are spent; the results of the root are there all
/// the same. The thread of the child has the entry, the class, the ceiling and the
/// amounts of the arguments.
#[test]
fn a_commit_gives_its_plans_in_their_order_and_then_the_two_handles() {
    let [create, address, ..] = COMMIT;
    let control = [create, address, 2 << 8 | 2, 8, 0, 0];
    let amounts = |control, interactive, background| Amounts {
        control,
        interactive,
        background,
    };
    let below = (Class::Interactive, Class::Control, amounts(0, 10, 5));
    let equal = (Class::Control, Class::Control, amounts(8, 0, 0));
    for (arguments, now, runs, admitted) in [
        (COMMIT, 255, Given::Returns(7, 260), below),
        (control, 260, Given::Returns(0, 268), equal),
    ] {
        let mut bench = Bench::started();
        bench.stages();
        let expected = model::plans_of(&[TEXT, DATA], bench.fixture.root.limits);
        assert_eq!(expected.len(), PLANS);
        bench.load(7, SPAWN_COMMIT, &arguments);
        let mut contexts = bench.fixture.state().contexts;
        contexts[7].0[..6].copy_from_slice(&[0, handle(12), handle(13), 0, 0, 0]);
        assert_eq!(bench.commits(svc(0), now, &expected), runs);
        let saved = bench.fixture.state().contexts;
        assert_eq!(saved[7], contexts[7]);
        assert_eq!(saved[1..], contexts[1..]);
        // The register after the general ones and `sp` is `elr`.
        assert_eq!(saved[0].0[32], address);
        assert_eq!(bench.fixture.ledger.admitted().0[0], admitted);
    }
}

/// The return after the last plan is composed at the time of the call, which the
/// pending value holds: a wait that has expired meanwhile stays pending, and the next
/// event, that of an interrupt before the return, settles it first.
#[test]
fn the_return_of_a_commit_is_composed_at_the_time_of_its_call() {
    let mut bench = Bench::booted();
    let sleeper = bench.thread(Class::Control, 8);
    assert_eq!(bench.start(NOW), Ok(260));
    let yielded = bench.call(7, 1, &[], NOW);
    assert_eq!(yielded, Given::Returns(sleeper.slot, 258));
    let slept = bench.call(sleeper.slot, 2, &[262], NOW);
    assert_eq!(slept, Given::Returns(7, 260));
    bench.stages();
    let expected = model::plans_of(&[TEXT, DATA], bench.fixture.root.limits);
    bench.load(7, SPAWN_COMMIT, &COMMIT);
    let before = bench.results(sleeper.slot);
    let given = bench.commits(svc(0), 255, &expected);
    assert_eq!(given, Given::Returns(7, 260));
    assert_eq!(bench.results(sleeper.slot), before);
    // The slice of the root is spent, and the sleeper has its 8 ticks.
    let next = bench.enter(PENDING, 262);
    assert_eq!(next, Given::Returns(sleeper.slot, 270));
    assert_eq!(bench.results(sleeper.slot), [0; 6]);
}
