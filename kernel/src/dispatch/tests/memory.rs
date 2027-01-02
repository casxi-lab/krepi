//! The operations on private memory through `entry` and `resume`: the registers of
//! their results and refusals, their plans, which a double of the board executes one
//! at a time, the call that is made again, the write sets, and the process on whose
//! memory a call works.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The expected state of a process is a [`Held`], written from the contract of the VM
//! component. The regions of these tests start at the start of the VM window.

use super::bench::{Bench, Given, NOW, PENDING, SVC, WAKE, given, places, svc};
use super::results::{COMMIT_PAGES, DECOMMIT, MPROTECT, RELEASE, RESERVE};
use super::*;
use crate::creation::tests::round_trip::{self as model, Given as Planned, Memory};
use crate::creation::tests::{Fixture, ROOT, State, pages};
use crate::ledger::Class;
use crate::objects::Limits;
use crate::page_tables::Kind::{UserReadOnly as RO, UserReadWrite as RW};
use crate::page_tables::{ENTRIES, KERNEL_TABLES, Tables};
use crate::vm::Row;
use Planned::{Map, Unmap};
use std::boxed::Box;
use std::format;
use std::vec::Vec;

/// The limit of the root on committed pages, the cap of a process, the frames of the
/// page pool and the reserved field of the capacity record.
const PART: [u32; 4] = [256, 64, 64, 0];

/// The slot of the thread of the root with the deadline of its dispatch from [`NOW`]
/// on, and those of a thread of 8 ticks in the slot 0.
const OF_ROOT: (u32, u64) = (7, 260);
const OF_OTHER: (u32, u64) = (0, 258);

/// The address of a page of the VM window.
const fn at(page: u64) -> u64 {
    0x40_4000_0000 + 0x1000 * page
}

/// The physical address of a frame of the page pool.
const fn frame(number: u64) -> u64 {
    0x9000_0000 + 0x1000 * number
}

/// The plan that zeroes the frame.
const fn zero(number: u64) -> Planned {
    let frame = frame(number);
    Planned::Frame(FramePlan::Zero { frame })
}

/// The private memory of a process between two transitions.
#[derive(Clone, Copy)]
struct Held<'a> {
    /// Of its region, if any, the pages, those of them that hold a frame, and those
    /// that a release has examined.
    region: Option<[u64; 3]>,
    /// The tables of its segment that are in use, and whether one of them maps the
    /// first 2 MiB of the window.
    tables: (usize, bool),
    /// Its committed frames from the head of its chain.
    frames: &'a [u64],
}

/// That of a process with a region.
const fn held(region: [u64; 3], tables: (usize, bool), frames: &[u64]) -> Held<'_> {
    Held {
        region: Some(region),
        tables,
        frames,
    }
}

/// That of a process without a region.
const fn none(tables: (usize, bool)) -> Held<'static> {
    Held {
        region: None,
        tables,
        frames: &[],
    }
}

/// That of the process slot 0 before its first call: the fixture counts 3 tables in
/// every segment but that of the root, which has the root table alone.
const OTHER: Held<'_> = none((3, false));

/// The state `before` with this private memory of the root and of the process in the
/// slot 0, and with none of any other process, after the plans. The regions of a process,
/// one at most, take the lowest of its 3 rows. Each frame that a plan zeroes returns to the
/// top of the free stack after it.
fn with(before: &State, held: [Held<'_>; 2], plans: &[Planned]) -> State {
    let mut state = before.clone();
    state.regions.fill(None);
    state.rows.fill(format!("{:?}", Row::EMPTY));
    for (process, held) in [3, 0].into_iter().zip(held) {
        let (used, slot) = (held.region.is_some() as u64, held.tables.1 as u64);
        if used + slot > 0 {
            let rows = format!("used: [{used}, 0, 0, 0], first: {used}");
            let slots = format!("slots: [{slot}, 0, 0, 0, 0, 0, 0, 0]");
            state.regions[process] = Some(format!("Regions {{ {rows}, {slots}, cursor: None }}"));
        }
        if let Some([pages, count, progress]) = held.region {
            let phase = ["Live", "Pending"][(progress > 0) as usize];
            let counts = format!("pages: {pages}, count: {count}, progress: {progress}");
            let links = "previous: 0, next: 0, unused: [0, 0, 0, 0, 0]";
            let row = format!("start: {}, {counts}, phase: {phase}, {links}", at(0));
            state.rows[3 * process] = format!("Row {{ {row} }}");
        }
        state.slots[0][process].2[4].ordinary = held.frames.len() as u64;
        state.tables[process].0 = held.tables.0;
    }
    let number = |frame: &u64| *frame as u32;
    let [root, other] = held.map(|held| held.frames.iter().map(number).collect::<Vec<_>>());
    let (_, [_, slots, top, count], words) = &before.pool;
    let next = |frame: &u32| Some(words[4 * *frame as usize]);
    let stack = std::iter::successors(Some(*top), next).take(*count as usize);
    let mut free: Vec<_> = stack.collect();
    free.retain(|frame| !root.contains(frame) && !other.contains(frame));
    for plan in plans {
        if let Planned::Frame(FramePlan::Zero { frame }) = plan {
            free.insert(0, ((frame - self::frame(0)) / 0x1000) as u32);
        }
    }
    state.pool = pages(*slots, &free, &[(3, 1, &root), (0, 1, &other)]);
    state
}

/// A plan of private memory, as a transition gives it.
enum Plan {
    Write(WritePlan, u32),
    Frame(FramePlan),
}

/// A bench with the lower tables of each process slot, as the plans that the double of
/// the board has executed leave them.
struct Machine {
    bench: Bench,
    memory: Vec<Box<Memory>>,
    /// Whether the fault-injection point of the dispatch is armed.
    armed: bool,
}

impl Machine {
    /// The state after the first return of the root, on a record with this VM part.
    fn new(part: [u32; 4]) -> Machine {
        let mut machine = Machine::of(Bench::filled(|| Fixture::regions(part)));
        assert_eq!(machine.bench.start(NOW), Ok(260));
        let returned = machine.bench.enter(PENDING, NOW);
        assert_eq!(returned, Given::Returns(7, 260));
        machine
    }

    /// The machine of the bench, on which no plan has been executed.
    fn of(bench: Bench) -> Machine {
        let empty = |_| -> Box<Memory> { Box::new([[0; ENTRIES]; _]) };
        Machine {
            bench,
            memory: (0..4).map(empty).collect(),
            armed: false,
        }
    }

    /// Enters the `SVC` of the thread at `now` as the board does: it executes each plan
    /// and then gives its pending value back. The plans are `expected`, each once and
    /// for the process of the thread, whose saved context changes with none of them. It
    /// gives what comes after the last.
    fn enter(&mut self, thread: u32, now: u64, expected: &[Planned]) -> Given {
        let fixture = &self.bench.fixture;
        let process = fixture.root.slots.processes[thread as usize].expect("a process");
        let (process, thread) = (process.slot, thread as usize);
        let context = fixture.state().contexts[thread].clone();
        let mut pending = None;
        for planned in expected.iter().map(Some).chain([None]) {
            let used = (self.bench.fixture).store(process, &self.memory[process as usize]);
            let point = if self.armed {
                FaultPoint::armed()
            } else {
                FaultPoint::NONE
            };
            let turn = self.bench.lend(|root, cpu, lent| {
                let places = places(root);
                let transition = match pending.take() {
                    None => entry::transition(root, cpu, lent, svc(0), now, point),
                    Some(value) => resume(root, cpu, lent, value),
                };
                match transition {
                    Transition::Write(TablePlan::Page(plan), slot, value) => {
                        Ok((Plan::Write(plan, slot), value))
                    }
                    Transition::Frame(plan, value) => Ok((Plan::Frame(plan), value)),
                    transition => Err(given(transition, &places)),
                }
            });
            let (plan, planned) = match (turn, planned) {
                (Err(given), None) => return given,
                (Ok((plan, value)), Some(planned)) => {
                    pending = Some(value);
                    (plan, *planned)
                }
                (Err(given), Some(planned)) => panic!("{given:?} in the place of {planned:x?}"),
                (Ok(_), None) => panic!("a plan too many"),
            };
            let memory = &mut self.memory[process as usize];
            match (plan, planned) {
                (Plan::Frame(plan), Planned::Frame(planned)) => assert_eq!(plan, planned),
                (Plan::Write(plan, slot), planned) => {
                    let expected = model::writes(memory, process, used, planned);
                    assert_eq!((slot, Some(plan)), (process, expected), "{planned:x?}");
                    model::execute(memory, &plan.steps[..plan.len]);
                }
                (Plan::Frame(plan), planned) => panic!("{plan:x?} in the place of {planned:x?}"),
            }
            assert_eq!(self.bench.fixture.state().contexts[thread], context);
        }
        unreachable!("the last turn has no plan")
    }

    /// Makes the call of the thread, whose dispatch ends at the deadline, with its plans.
    /// After it `x0` and `x1` are `results` and `x2` to `x5` are 0, or, without results,
    /// the thread is at its `SVC` again. The root and the process of the slot 0 have
    /// `held` or, without it, what they had, and nothing else has changed.
    fn calls(
        &mut self,
        (thread, deadline): (u32, u64),
        (number, arguments): (u64, &[u64]),
        plans: &[Planned],
        results: Option<[u64; 2]>,
        held: Option<[Held<'_>; 2]>,
    ) {
        self.bench.load(thread, number, arguments);
        self.bench.context(thread).elr = SVC + 4;
        let (before, records) = (self.bench.fixture.state(), self.bench.records());
        let mut expected = held.map_or(before.clone(), |held| with(&before, held, plans));
        // The register after the general ones and `sp` is `elr`.
        let registers = &mut expected.contexts[thread as usize].0;
        match results {
            Some([status, result]) => {
                registers[..6].copy_from_slice(&[status, result, 0, 0, 0, 0]);
            }
            None => registers[32] = SVC,
        }
        let given = self.enter(thread, NOW, plans);
        let place = format!("{number:#x} {arguments:x?}");
        assert_eq!(given, Given::Returns(thread, deadline), "{place}");
        // The plans, each of which is the expected one, have changed these tables.
        for process in [0, 3].into_iter().filter(|_| held.is_some()) {
            let tables = Tables::<KERNEL_TABLES, false>::new(*self.memory[process]);
            expected.tables[process].1 = tables.snapshot().1;
        }
        assert_eq!(self.bench.fixture.state(), expected, "{place}");
        assert!(self.bench.records() == records, "{place}");
    }

    /// Makes a call of the root that is refused with the status and changes nothing.
    fn refuses(&mut self, call: (u64, &[u64]), status: u64) {
        self.calls(OF_ROOT, call, &[], Some([status, 0]), None);
    }

    /// Reserves the region of the root and commits its first pages, which take the
    /// frames from the lowest on.
    fn region(&mut self, pages: u64, count: u64) {
        let maps: Vec<_> = (0..count)
            .map(|page| Map(at(page), frame(page), RW))
            .collect();
        let chain: Vec<_> = (0..count).rev().collect();
        let reserved = [held([pages, 0, 0], (1, false), &[]), OTHER];
        let committed = [held([pages, count, 0], (3, true), &chain), OTHER];
        let (reserve, commit) = ([0, pages], [at(0), count]);
        let made = Some([0, at(0)]);
        self.calls(OF_ROOT, (RESERVE, &reserve), &[], made, Some(reserved));
        let made = Some([0, 0]);
        self.calls(
            OF_ROOT,
            (COMMIT_PAGES, &commit),
            &maps,
            made,
            Some(committed),
        );
    }
}

/// The operations on a region of 2 pages, each with its plans, one at a time, and then
/// its result. A page is unmapped before its frame is zeroed or mapped again, a page
/// that has the access already has no plan, and the frame that has returned last is the
/// first that is taken.
#[test]
fn each_operation_gives_its_plans_and_then_its_result() {
    let mut machine = Machine::new(PART);
    let tables = (3, true);
    let committed = held([2, 2, 0], tables, &[1, 0]);
    for (call, plans, result, held) in [
        (
            (RESERVE, &[0, 2][..]),
            &[][..],
            at(0),
            held([2, 0, 0], (1, false), &[]),
        ),
        (
            (COMMIT_PAGES, &[at(0), 2]),
            &[Map(at(0), frame(0), RW), Map(at(1), frame(1), RW)],
            0,
            committed,
        ),
        (
            (MPROTECT, &[at(0), 2, 1]),
            &[
                Unmap(at(0)),
                Map(at(0), frame(0), RO),
                Unmap(at(1)),
                Map(at(1), frame(1), RO),
            ],
            0,
            committed,
        ),
        ((MPROTECT, &[at(0), 2, 1]), &[], 0, committed),
        (
            (MPROTECT, &[at(1), 1, 3]),
            &[Unmap(at(1)), Map(at(1), frame(1), RW)],
            0,
            committed,
        ),
        (
            (DECOMMIT, &[at(0), 2]),
            &[Unmap(at(0)), zero(0), Unmap(at(1)), zero(1)],
            0,
            held([2, 0, 0], tables, &[]),
        ),
        (
            (COMMIT_PAGES, &[at(0), 2]),
            &[Map(at(0), frame(1), RW), Map(at(1), frame(0), RW)],
            0,
            held([2, 2, 0], tables, &[0, 1]),
        ),
        (
            (RELEASE, &[at(0)]),
            &[Unmap(at(0)), zero(1), Unmap(at(1)), zero(0)],
            0,
            none(tables),
        ),
    ] {
        machine.calls(OF_ROOT, call, plans, Some([0, result]), Some([held, OTHER]));
    }
}

/// A release of 130 pages takes three steps, of which the last alone writes a result.
/// The first ends after its plans, in the acknowledgement of the last of them, and the
/// second, which finds no committed page, in the `release` itself: after both the thread
/// is at its `SVC` with the registers of the call. An interrupt that is pending then is
/// handled before the next step and changes neither that step nor the state at the end.
#[test]
fn a_release_of_130_pages_is_made_again_until_its_last_step() {
    let ends = [false, true].map(|interrupted| {
        let mut machine = Machine::new(PART);
        machine.region(130, 2);
        let (tables, page) = ((3, true), Map(at(129), frame(2), RW));
        let region =
            |count, progress, frames| Some([held([130, count, progress], tables, frames), OTHER]);
        let commit = (COMMIT_PAGES, &[at(129), 1][..]);
        machine.calls(
            OF_ROOT,
            commit,
            &[page],
            Some([0, 0]),
            region(3, 0, &[2, 1, 0]),
        );
        for (plans, results, held) in [
            (
                &[Unmap(at(0)), zero(0), Unmap(at(1)), zero(1)][..],
                None,
                region(1, 64, &[2]),
            ),
            (&[], None, region(1, 128, &[2])),
            (
                &[Unmap(at(129)), zero(2)],
                Some([0, 0]),
                Some([none(tables), OTHER]),
            ),
        ] {
            machine.calls(OF_ROOT, (RELEASE, &[at(0)]), plans, results, held);
            if interrupted {
                let state = machine.bench.fixture.state();
                let returned = machine.bench.enter(PENDING, NOW);
                assert_eq!(returned, Given::Returns(7, 260));
                assert_eq!(machine.bench.fixture.state(), state);
            }
        }
        (machine.bench.fixture.state(), machine.bench.records())
    });
    assert!(ends[0] == ends[1]);
}

/// After a step of a release that leaves the call to be made again the return is that of
/// the time of its entry, both for a step that ends in the acknowledgement of a plan and
/// for one that finds no committed page. At the first the time slice of the root is over
/// and at the second its budget, so the other thread runs, for the rest of its own.
#[test]
fn a_release_made_again_stops_at_the_deadline_of_its_dispatch() {
    let mut bench = Bench::filled(|| Fixture::regions(PART));
    let other = bench.thread(Class::Control, 8).slot;
    assert_eq!(bench.start(NOW), Ok(260));
    assert_eq!(bench.enter(PENDING, NOW), Given::Returns(7, 260));
    let mut machine = Machine::of(bench);
    machine.region(130, 1);
    machine.bench.load(7, COMMIT_PAGES, &[at(129), 1]);
    let last = machine.enter(7, NOW, &[Map(at(129), frame(1), RW)]);
    assert_eq!(last, Given::Returns(7, 260));
    machine.bench.load(7, RELEASE, &[at(0)]);
    let first = machine.enter(7, 260, &[Unmap(at(0)), zero(0)]);
    assert_eq!(first, Given::Returns(other, 268));
    assert_eq!(machine.bench.context(7).elr, SVC);
    // The root has 2 of its 12 ticks left, and the other thread then 7 of its 8.
    let yielded = machine.bench.call(other, 1, &[], 261);
    assert_eq!(yielded, Given::Returns(7, 263));
    machine.bench.context(7).elr = SVC + 4;
    let second = machine.enter(7, 263, &[]);
    assert_eq!(second, Given::Returns(other, 270));
    assert_eq!(machine.bench.context(7).elr, SVC);
}

/// An operation that its own checks refuse gets the status of its error and changes
/// nothing: that of a state for a range that meets a region and for a page that is
/// committed already or not at all; that of a right for a protection to execute; and
/// that of an argument for the flags 4 and 6 of a segment, which are no protections, and
/// for an address at which no region starts. The same call with an unused register other
/// than 0, or with another version, has the status of the dispatch.
#[test]
fn a_refused_operation_changes_nothing_and_the_dispatch_refuses_first() {
    let mut machine = Machine::new(PART);
    machine.region(2, 1);
    for (number, arguments, status) in [
        (RESERVE, &[at(1), 1][..], 7),
        (COMMIT_PAGES, &[at(0), 2], 7),
        (DECOMMIT, &[at(0), 2], 7),
        (MPROTECT, &[at(0), 1, 5], 1),
        (MPROTECT, &[at(0), 1, 4], 3),
        (MPROTECT, &[at(0), 1, 6], 3),
        (RELEASE, &[at(1)], 3),
    ] {
        machine.refuses((number, arguments), status);
        let mut registers = arguments.to_vec();
        registers.push(1);
        machine.refuses((number, &registers), 3);
        registers.resize(7, 0);
        registers.push(2);
        machine.refuses((number, &registers), 4);
    }
    // Of the region itself, which the call without the register releases.
    machine.refuses((RELEASE, &[at(0), 1]), 3);
}

/// The calls that pass on the region of [`Machine::region`] with 2 pages, of which one is
/// committed.
const PASSING: [(u64, &[u64]); 5] = [
    (RESERVE, &[0, 1]),
    (COMMIT_PAGES, &[at(1), 1]),
    (DECOMMIT, &[at(0), 1]),
    (MPROTECT, &[at(0), 1, 1]),
    (RELEASE, &[at(0)]),
];

/// What no program causes is refused as well before the first write, with the status of
/// its error: a process of another pool, one that is no longer live, and a call while a
/// plan is in flight.
#[test]
fn a_broken_state_that_an_operation_checks_is_refused_with_its_status() {
    type Change = fn(&mut Bench);
    let changes: [(Change, u64); 3] = [
        (|bench| with_process(bench, |process| process.pool += 1), 7),
        (
            |bench| with_process(bench, |process| process.generation += 1),
            8,
        ),
        (
            |bench| {
                let given = bench.call(7, COMMIT_PAGES, &[at(1), 1], NOW);
                assert_eq!(given, Given::Plans);
            },
            7,
        ),
    ];
    for (change, status) in changes {
        let mut machine = Machine::new(PART);
        machine.region(2, 1);
        change(&mut machine.bench);
        for call in PASSING {
            machine.refuses(call, status);
        }
    }
}

/// Changes the reference of the process of the thread of the root.
fn with_process(bench: &mut Bench, change: fn(&mut ObjectRef)) {
    let mut process = ROOT;
    change(&mut process);
    bench.fixture.root.slots.processes[7] = Some(process);
}

/// The cap of the committed pages of a process is that of the capacity record: with two
/// values of it a process commits as many pages, in two calls, and not one more. The
/// limit of the root, 256 pages, leaves room for each.
#[test]
fn the_cap_of_a_commit_is_that_of_the_capacity_record() {
    for cap in [3, 5] {
        let mut machine = Machine::new([256, cap, 64, 0]);
        let cap = cap as u64;
        machine.region(8, cap - 1);
        machine.refuses((COMMIT_PAGES, &[at(cap - 1), 2]), 9);
        let chain: Vec<_> = (0..cap).rev().collect();
        let full = [held([8, cap, 0], (3, true), &chain), OTHER];
        let last = (COMMIT_PAGES, &[at(cap - 1), 1][..]);
        let map = [Map(at(cap - 1), frame(cap - 1), RW)];
        machine.calls(OF_ROOT, last, &map, Some([0, 0]), Some(full));
        machine.refuses((COMMIT_PAGES, &[at(cap), 1]), 9);
    }
}

/// The state in which the root runs from 251 on and five other threads sleep, one until
/// each of the times 252 to 256.
fn sleeping() -> Machine {
    let mut bench = Bench::filled(|| Fixture::regions(PART));
    let sleepers = [(); 5].map(|()| bench.thread(Class::Interactive, 8).slot);
    assert_eq!(sleepers, [0, 1, 2, 3, 4]);
    assert_eq!(bench.start(NOW), Ok(260));
    let slept = bench.call(7, 2, &[251], NOW);
    assert!(matches!(slept, Given::Returns(0, _)));
    for sleeper in sleepers {
        bench.call(sleeper, 2, &[252 + sleeper as u64], NOW);
    }
    assert_eq!(bench.enter(WAKE, 251), Given::Returns(7, 252));
    Machine::of(bench)
}

/// Each of the five operations ends its own write set, whether it passes or is refused:
/// the bench finds none in progress after any transition, and with the fault-injection
/// point of the dispatch armed each call gives what it gives without. A wait that has
/// expired at the time of the call is settled in the same transition and stays so. The
/// deadline of each return is that of the next wait and, after the last one, the end of
/// the time slice of the root, which runs from 251 on.
#[test]
fn an_operation_on_private_memory_ends_its_own_write_set() {
    let passes = [
        ((RESERVE, &[0, 2][..]), &[][..]),
        (
            (COMMIT_PAGES, &[at(0), 2]),
            &[Map(at(0), frame(0), RW), Map(at(1), frame(1), RW)],
        ),
        (
            (MPROTECT, &[at(0), 1, 1]),
            &[Unmap(at(0)), Map(at(0), frame(0), RO)],
        ),
        ((DECOMMIT, &[at(1), 1]), &[Unmap(at(1)), zero(1)]),
        ((RELEASE, &[at(0)]), &[Unmap(at(0)), zero(0)]),
    ];
    // Without a region: a range that does not start at a page, and one in no region.
    let refused = [
        ((RESERVE, &[at(0) + 1, 1][..]), &[][..]),
        ((COMMIT_PAGES, &[at(0), 1]), &[]),
        ((MPROTECT, &[at(0), 1, 1]), &[]),
        ((DECOMMIT, &[at(0), 1]), &[]),
        ((RELEASE, &[at(0)]), &[]),
    ];
    for (calls, status) in [(passes, 0), (refused, 3)] {
        let ends = [false, true].map(|armed| {
            let mut machine = sleeping();
            machine.armed = armed;
            for (sleeper, ((number, arguments), plans)) in (0..).zip(calls) {
                let now = 252 + sleeper as u64;
                let deadline = if sleeper < 4 { now + 1 } else { 261 };
                assert_eq!(machine.bench.results(sleeper)[0], now);
                machine.bench.load(7, number, arguments);
                let given = machine.enter(7, now, plans);
                assert_eq!(given, Given::Returns(7, deadline), "{number:#x}");
                assert_eq!(machine.bench.results(7)[0], status, "{number:#x}");
                assert_eq!(machine.bench.results(sleeper), [0; 6], "{number:#x}");
            }
            (machine.bench.fixture.state(), machine.bench.records())
        });
        assert!(ends[0] == ends[1], "{status}");
    }
}

/// A call works on the memory of the process of its thread, and so does the continuation
/// of its plans: on the VM head, the region rows and the lower tables of that process and
/// from the base of its segment. The root and another process, which has 3 tables more in
/// use, have a region at the same address, of other pages, and take turns: every call
/// changes what its own process has, by the contract, and nothing of the other.
#[test]
fn each_process_works_on_its_own_memory() {
    let mut bench = Bench::filled(|| Fixture::regions(PART));
    let thread = bench.thread(Class::Control, 8);
    let process = bench.process(thread);
    assert_eq!((thread.slot, process.slot), (0, 0));
    bench.fixture.quota(process, |record| {
        let limits = Limits {
            child_processes: 0,
            endpoints: 0,
            notifications: 0,
            committed_pages: 3,
            loaded_pages: 0,
        };
        record.start_root(limits).expect("a new record");
    });
    assert_eq!(bench.start(NOW), Ok(260));
    let mut machine = Machine::of(bench);
    let (mine, its) = ((3, true), (5, true));
    let (root, other) = (held([3, 1, 0], mine, &[0]), held([2, 2, 0], its, &[1, 2]));
    let yields = |machine: &mut Machine, (thread, _), (next, deadline)| {
        let given = machine.bench.call(thread, 1, &[], NOW);
        assert_eq!(given, Given::Returns(next, deadline));
    };
    // The first return of each joins the CPU to its address space.
    yields(&mut machine, OF_ROOT, OF_OTHER);
    yields(&mut machine, OF_OTHER, OF_ROOT);
    let mut current = OF_ROOT;
    for (caller, call, plans, result, held) in [
        (
            OF_ROOT,
            (RESERVE, &[0, 3][..]),
            &[][..],
            at(0),
            [held([3, 0, 0], (1, false), &[]), OTHER],
        ),
        (
            OF_ROOT,
            (COMMIT_PAGES, &[at(0), 2]),
            &[Map(at(0), frame(0), RW), Map(at(1), frame(1), RW)],
            0,
            [held([3, 2, 0], mine, &[1, 0]), OTHER],
        ),
        (
            OF_OTHER,
            (RESERVE, &[0, 2]),
            &[],
            at(0),
            [
                held([3, 2, 0], mine, &[1, 0]),
                held([2, 0, 0], (3, false), &[]),
            ],
        ),
        (
            OF_OTHER,
            (COMMIT_PAGES, &[at(1), 1]),
            &[Map(at(1), frame(2), RW)],
            0,
            [held([3, 2, 0], mine, &[1, 0]), held([2, 1, 0], its, &[2])],
        ),
        (
            OF_ROOT,
            (DECOMMIT, &[at(1), 1]),
            &[Unmap(at(1)), zero(1)],
            0,
            [root, held([2, 1, 0], its, &[2])],
        ),
        (
            OF_OTHER,
            (COMMIT_PAGES, &[at(0), 1]),
            &[Map(at(0), frame(1), RW)],
            0,
            [root, other],
        ),
        (
            OF_ROOT,
            (MPROTECT, &[at(0), 1, 1]),
            &[Unmap(at(0)), Map(at(0), frame(0), RO)],
            0,
            [root, other],
        ),
        (
            OF_OTHER,
            (RELEASE, &[at(0)]),
            &[Unmap(at(0)), zero(1), Unmap(at(1)), zero(2)],
            0,
            [root, none(its)],
        ),
        (
            OF_ROOT,
            (RELEASE, &[at(0)]),
            &[Unmap(at(0)), zero(0)],
            0,
            [none(mine), none(its)],
        ),
    ] {
        if caller != current {
            yields(&mut machine, current, caller);
            current = caller;
        }
        machine.calls(caller, call, plans, Some([0, result]), Some(held));
    }
    // Neither takes a row of the other: each has 3.
    for caller in [OF_ROOT, OF_OTHER] {
        let statuses = [(); 4].map(|()| {
            let given = machine.bench.call(caller.0, RESERVE, &[0, 1], NOW);
            assert_eq!(given, Given::Returns(caller.0, caller.1));
            machine.bench.results(caller.0)[0]
        });
        assert_eq!(statuses, [0, 0, 0, 9]);
        if caller == OF_ROOT {
            yields(&mut machine, OF_ROOT, OF_OTHER);
        }
    }
}
