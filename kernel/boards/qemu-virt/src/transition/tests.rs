//! The host tests of the order of the steps of a transition: the interrupt,
//! the time, the entry of the core, the timer and the look for a pending
//! interrupt before a return; the plans, each executed before the core goes on;
//! the wait and the wake; the records of a halt; and the CPUs of a release plan. A
//! machine of the tests stands for the CPU and for the core: it holds a count and a
//! timer, gives the results of the core that a test names, with a number as a plan,
//! and records each call. The registers, the borrows, the writes of a plan and the
//! return to EL0 are not in them. The plans of the core itself, those of a destruction
//! among them, are in the tests of the module `root`.
//!
//! Feature: krepi.kernel.dispatch

use super::*;
use krepi_kernel::address_space::{Asids, Space};
use krepi_kernel::dispatch::ReturnPlan;
use std::collections::VecDeque;
use std::panic::catch_unwind;

/// The vectors of an `SVC` and of an IRQ from EL0, and the syndrome of an
/// `SVC #0`.
const SYNC: u64 = 8;
const IRQ: u64 = 9;
const SVC: u64 = 0x5600_0000;

/// The interrupt ID of the timer and a special one.
const TIMER: u32 = 27;
const SPECIAL: u32 = 1023;

/// The time after which the timer of a handled timer interrupt fires again.
const PERIOD: u64 = 1_000;

/// The machine of the tests.
#[derive(Default)]
struct Bench {
    /// The count, which each read moves by 1.
    count: u64,
    /// The compare value of the timer, or none while it is stopped.
    timer: Option<u64>,
    /// The interrupts that are pending at each look or acknowledgement, in
    /// their order, or none.
    interrupts: VecDeque<Option<u32>>,
    /// The results of the core, in their order.
    given: VecDeque<Given<u32>>,
    /// The depth of the stack at each plan, as the address of a local value.
    depths: Vec<usize>,
    /// The events with which the core was entered, each with its time.
    entered: Vec<(Event, u64)>,
    /// The calls, in their order.
    calls: Vec<String>,
}

impl Bench {
    /// A machine at the count 100 whose core gives `given` and which has
    /// `interrupts`.
    fn new(given: impl Into<VecDeque<Given<u32>>>, interrupts: &[Option<u32>]) -> Bench {
        Bench {
            count: 100,
            given: given.into(),
            interrupts: interrupts.iter().copied().collect(),
            ..Bench::default()
        }
    }

    /// The transition of an exception, and those that follow: the context, the
    /// value of `TTBR0_EL1` and the deadline of the return, or none for a halt.
    fn exception(&mut self, vector: u64, served: bool) -> Option<(usize, u64, u64)> {
        let event = event(self, vector, SVC, 0xfa, served);
        let given = transition(self, event);
        let returned = execute(self, given)?;
        Some((returned.context.addr(), returned.ttbr0, returned.deadline))
    }

    /// The calls, as one line.
    fn line(&self) -> String {
        self.calls.join(", ")
    }
}

impl Machine for Bench {
    type Plan = u32;
    type Pending = u32;

    fn handle(&mut self) -> Option<u32> {
        self.calls.push("handle".into());
        let taken = self.interrupts.pop_front().flatten();
        if taken == Some(TIMER) {
            self.timer = Some(self.count + PERIOD);
        }
        taken.filter(|&intid| intid != SPECIAL)
    }

    fn now(&mut self) -> u64 {
        self.calls.push("now".into());
        self.count += 1;
        self.count
    }

    fn enter(&mut self, event: Event, now: u64) -> Given<u32> {
        self.calls.push("enter".into());
        self.entered.push((event, now));
        self.given.pop_front().expect("a result of the core")
    }

    fn perform(&mut self, plan: u32) -> u32 {
        self.calls.push(format!("perform {plan}"));
        self.depths.push((&raw const plan).addr());
        plan
    }

    fn resume(&mut self, pending: u32) -> Given<u32> {
        self.calls.push(format!("resume {pending}"));
        self.given.pop_front().expect("a result of the core")
    }

    fn arm(&mut self, deadline: Option<u64>) {
        self.calls.push("arm".into());
        self.timer = deadline;
    }

    fn pending(&mut self) -> bool {
        self.calls.push("pending".into());
        // A look that finds none uses its entry up; an interrupt stays for
        // `handle`.
        let pending = self.interrupts.front().copied().flatten();
        if pending.is_none() {
            self.interrupts.pop_front();
        }
        pending.is_some()
    }

    fn unload(&mut self) {
        self.calls.push("unload".into());
    }

    fn wait(&mut self) {
        self.calls.push(format!("wait {:?}", self.timer));
    }

    fn print(&mut self, record: fmt::Arguments<'_>) {
        self.calls.push(format!("print {record}"));
    }
}

/// The return of the thread whose context is at the address `context`, with
/// `TTBR0_EL1` one more, at `deadline`.
fn returns(context: usize, deadline: u64) -> Given<u32> {
    Given::Return(Return {
        // No test reads through the pointer.
        context: std::ptr::without_provenance_mut(context),
        ttbr0: context as u64 + 1,
        deadline,
    })
}

/// The deadline of a return is armed after the interrupt was handled, which
/// arms the timer for one of its own periods: the thread returns with the
/// timer at its deadline. The time is read once, after the interrupt.
#[test]
fn the_deadline_is_armed_after_the_interrupt_is_handled() {
    let mut bench = Bench::new([returns(0x10, 700)], &[Some(TIMER)]);
    assert_eq!(bench.exception(IRQ, false), Some((0x10, 0x11, 700)));
    assert_eq!(bench.timer, Some(700));
    assert_eq!(bench.line(), "handle, now, enter, arm, pending");
    let event = Event::Exception {
        vector: IRQ,
        esr: SVC,
        far: 0xfa,
        interrupt: Some(TIMER),
    };
    assert_eq!(bench.entered, [(event, 101)]);
}

/// An interrupt that is pending once the deadline is armed enters the core
/// before the return, which is then that of the new result; each one does,
/// also another than that of the timer. A special ID is as none: the thread
/// returns.
#[test]
fn an_interrupt_pending_before_a_return_enters_the_core_first() {
    let given = [returns(0x10, 700), returns(0x20, 800), returns(0x30, 900)];
    let mut bench = Bench::new(given, &[Some(TIMER), Some(40), None]);
    assert_eq!(bench.exception(SYNC, false), Some((0x30, 0x31, 900)));
    assert_eq!(bench.timer, Some(900));
    let step = "now, enter, arm, pending";
    assert_eq!(
        bench.line(),
        format!("{step}, handle, {step}, handle, {step}")
    );
    let pending = |interrupt| Event::Pending { interrupt };
    assert_eq!(bench.entered[1], (pending(Some(TIMER)), 102));
    assert_eq!(bench.entered[2], (pending(Some(40)), 103));

    let mut bench = Bench::new([returns(0x10, 700)], &[Some(SPECIAL)]);
    assert_eq!(bench.exception(SYNC, false), Some((0x10, 0x11, 700)));
    assert_eq!(bench.line(), format!("{step}, handle"));
}

/// Every plan is executed before the core goes on with its own pending value, and
/// nothing comes between the first plan and the return: no read of the time, no
/// timer and no look for an interrupt, though one is pending all the while. The
/// return after the last arms its deadline and takes that interrupt first, as every
/// return does, and a plan of the transition that follows is executed as well.
#[test]
fn each_plan_is_executed_and_then_the_core_goes_on_with_nothing_between() {
    let [first, second, third, last] = [1, 2, 3, 4].map(Given::Plan);
    let (before, after) = (returns(0x10, 700), returns(0x20, 800));
    let given = [first, second, third, before, last, after];
    let mut bench = Bench::new(given, &[Some(TIMER), None]);
    assert_eq!(bench.exception(SYNC, false), Some((0x20, 0x21, 800)));
    let plans = |plans: &[u32]| {
        let steps = plans.iter().map(|n| format!("perform {n}, resume {n}"));
        steps.collect::<Vec<_>>().join(", ")
    };
    let expected = [
        "now, enter",
        &plans(&[1, 2, 3]),
        "arm, pending, handle, now, enter",
        &plans(&[4]),
        "arm, pending",
    ];
    assert_eq!(bench.line(), expected.join(", "));
    assert_eq!((bench.entered.len(), bench.timer), (2, Some(800)));
}

/// The stack does not grow with the plans: each is executed at the same depth, for
/// more plans than an image of 512 pages has.
#[test]
fn the_plans_are_executed_in_a_loop() {
    let mut given: Vec<_> = (0..1_100).map(Given::Plan).collect();
    given.push(returns(0x10, 700));
    let mut bench = Bench::new(given, &[]);
    assert_eq!(bench.exception(SYNC, false), Some((0x10, 0x11, 700)));
    assert_eq!(bench.depths.len(), 1_100);
    assert!(bench.depths.iter().all(|&depth| depth == bench.depths[0]));
}

/// A halt after a plan writes the records of a halt, and no thread returns.
#[test]
fn a_halt_after_a_plan_returns_to_no_thread() {
    let mut bench = Bench::new([Given::Plan(1), Given::Halt], &[Some(TIMER)]);
    assert_eq!(bench.exception(SYNC, false), None);
    let records = "print \nCASXI_DISPATCH_HALT\n, print CASXI_HALTED\n";
    let expected = format!("now, enter, perform 1, resume 1, {records}");
    assert_eq!(bench.line(), expected);
}

/// A halt writes its own record, on a line of its own and without a field, then
/// the last record of a fatal path, and enters the core no more.
#[test]
fn a_halt_writes_its_record_before_the_last_one() {
    let mut bench = Bench::new([Given::Halt], &[]);
    assert_eq!(bench.exception(SYNC, false), None);
    let records = "print \nCASXI_DISPATCH_HALT\n, print CASXI_HALTED\n";
    assert_eq!(bench.line(), format!("now, enter, {records}"));
}

/// An idle CPU leaves the tables of the process, waits with the timer at the
/// deadline as the core gave it, any 64-bit value, or stopped without one,
/// though the interrupt before armed it, and enters the core with what woke
/// it, a special ID as none.
#[test]
fn an_idle_cpu_waits_for_its_deadline_and_enters_with_the_wake() {
    let given = [
        Given::Wait(Some(u64::MAX)),
        Given::Wait(None),
        Given::Wait(Some(600)),
        returns(0x10, 700),
    ];
    let mut bench = Bench::new(given, &[Some(TIMER), Some(SPECIAL), Some(TIMER)]);
    assert_eq!(bench.exception(SYNC, false), Some((0x10, 0x11, 700)));
    let step = |timer: &str| format!("unload, arm, wait {timer}, handle, now, enter");
    let waits = ["Some(18446744073709551615)", "None", "Some(600)"].map(step);
    assert_eq!(
        bench.line(),
        format!("now, enter, {}, arm, pending", waits.join(", "))
    );
    let woken = [Some(TIMER), None, Some(TIMER)];
    for (entered, interrupt) in bench.entered[1..].iter().zip(woken) {
        assert_eq!(entered.0, Event::Wake { interrupt });
    }
}

/// An entry that the image has served enters the core as an interrupt pending
/// at a return, without one, and none is acknowledged for it, whatever its vector.
#[test]
fn a_served_entry_composes_the_return_again() {
    for vector in [SYNC, IRQ] {
        let mut bench = Bench::new([returns(0x10, 700)], &[]);
        assert_eq!(bench.exception(vector, true), Some((0x10, 0x11, 700)));
        assert_eq!(bench.line(), "now, enter, arm, pending");
        let event = Event::Pending { interrupt: None };
        assert_eq!(bench.entered, [(event, 101)]);
    }
}

/// The result of the core loses its borrow and nothing else: the return keeps
/// the address of the context, `TTBR0_EL1` and the deadline.
#[test]
fn a_result_of_the_core_keeps_its_values() {
    let mut context = Context::new(0x1000, 0x2000);
    let at = &raw mut context;
    let plan = ReturnPlan {
        context: &mut context,
        ttbr0: 3,
        deadline: 4,
    };
    let Given::Return(kept) = Transition::Return(plan).into() else {
        panic!("a return")
    };
    assert_eq!((kept.context, kept.ttbr0, kept.deadline), (at, 3, 4));
    let wait = Transition::Wait { deadline: Some(5) };
    assert!(matches!(wait.into(), Given::Wait(Some(5))));
    assert!(matches!(Transition::Halt.into(), Given::Halt));
}

/// The boot CPU invalidates the ASID of a process that it ran and, just as well, that
/// of one that never ran, whose set of CPUs is empty. Another CPU in the set stops the
/// image, with the boot CPU in it or without.
#[test]
fn an_asid_is_invalidated_unless_another_cpu_is_in_the_set_of_its_plan() {
    for (cpus, local) in [(0u64, true), (1, true), (2, false), (1 | 1 << 63, false)] {
        let mut asids = Asids::new(1, 255).unwrap();
        let choice = asids.choose().unwrap();
        let mut space = Space::new(asids.take(choice));
        let joined = (0..64u32).filter(|&cpu| cpus >> cpu & 1 == 1);
        joined.for_each(|cpu| space.join(cpu));
        let plan = asids.release_plan(&space).unwrap();
        assert_eq!(plan.cpus(), cpus);
        let asid = catch_unwind(|| local_asid(plan));
        assert_eq!(asid.ok(), local.then_some(1), "{cpus:#x}");
    }
}
