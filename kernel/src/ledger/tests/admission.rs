//! The admission and the release: the carving of holdings by class, with
//! the checks of `admit` in their order; Conservation over a tree of
//! threads of every class; the root admitted once; and an admission and a
//! release within a dispatch, composed after the charge of `requeue`.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected holdings follow the contract's Admission and release: an
//! admission moves, for each class separately, its amount from the creator
//! to the child, and a release moves every holding of the child back.

use super::*;

/// The amounts with the amount of `class` set to `value`.
fn with(amounts: Amounts, class: Class, value: u64) -> Amounts {
    match class {
        Class::Control => Amounts {
            control: value,
            ..amounts
        },
        Class::Interactive => Amounts {
            interactive: value,
            ..amounts
        },
        Class::Background => Amounts {
            background: value,
            ..amounts
        },
    }
}

/// Whether the class `a` is above the class `b`, by the order of the
/// contract: control, interactive, background.
fn above(a: Class, b: Class) -> bool {
    let rank = |class| CLASSES.iter().position(|named| *named == class);
    rank(a) < rank(b)
}

/// The holdings that R gives a creator of each class: at least 1 tick of
/// its class and of each class below it.
fn creator_holdings(class: Class) -> Amounts {
    match class {
        Class::Control => amounts(10, 20, 10),
        Class::Interactive => amounts(0, 20, 10),
        Class::Background => amounts(0, 0, 10),
    }
}

/// A reference to the free thread slot 15, which is not live.
const STALE: ObjectRef = ObjectRef {
    pool: THREAD_POOL,
    slot: 15,
    generation: 1,
};

/// For a creator of each class and a thread of each class not above it: the
/// admission of the creator's whole holding of the thread's class and of
/// each class below it passes, and one tick more of any of them is
/// `AdmissionRejected`; an amount of a class above the thread's is
/// `InvalidConfiguration`, also beyond the creator's holding, and so is a
/// budget of 0 with a reference of the creator that is not live. The
/// creator's budget falls by the thread's when the thread is of its class
/// and stays otherwise; the thread admits from a holding of a lower class
/// that it received; and the releases return every holding.
#[test]
fn admission_carves_each_class_from_its_holding() {
    use LedgerError::{AdmissionRejected, InvalidConfiguration};
    for creator_class in CLASSES {
        for class in CLASSES
            .into_iter()
            .filter(|class| !above(*class, creator_class))
        {
            let mut store = Store::new();
            let mut bench = Bench::new(&mut store, FIXTURE, 0);
            let root = bench.root(0);
            let given = creator_holdings(creator_class);
            let creator = bench.admit(root, creator_class, given, creator_class, 0);
            let creator = creator.expect("the creator");
            let mut exact = given;
            for higher in CLASSES.into_iter().filter(|higher| above(*higher, class)) {
                exact = with(exact, higher, 0);
                let refused = bench.admit(creator, class, with(exact, higher, 1_000), class, 0);
                assert_eq!(refused, Err(InvalidConfiguration));
            }
            for lower in CLASSES.into_iter().filter(|lower| !above(*lower, class)) {
                let more = with(exact, lower, amount(exact, lower) + 1);
                assert_eq!(
                    bench.admit(creator, class, more, class, 0),
                    Err(AdmissionRejected)
                );
            }
            let zero = with(exact, class, 0);
            assert_eq!(
                bench.admit(STALE, class, zero, class, 0),
                Err(InvalidConfiguration)
            );
            assert_eq!(bench.record(creator).holdings, given);
            let child = bench
                .admit(creator, class, exact, class, 5)
                .expect("the child");
            let left = bench.record(creator);
            let budget = match class == creator_class {
                true => 0,
                false => amount(given, creator_class),
            };
            assert_eq!(accounts::budget(left), budget);
            let carved = Amounts {
                control: given.control - exact.control,
                interactive: given.interactive - exact.interactive,
                background: given.background - exact.background,
            };
            assert_eq!(left.holdings, carved);
            let record = bench.record(child);
            assert_eq!(
                (record.class, record.ceiling, record.holdings),
                (class, class, exact)
            );
            assert_eq!((record.spent, record.cpu, record.source), (0, 0, None));
            assert_eq!((record.effective, record.pending), (class, 0));
            let lowest = Class::Background;
            let grandchild = match class == lowest {
                true => None,
                false => {
                    let share = amounts(0, 0, exact.background);
                    Some(
                        bench
                            .admit(child, lowest, share, lowest, 5)
                            .expect("a grandchild"),
                    )
                }
            };
            if let Some(grandchild) = grandchild {
                bench
                    .release(child, grandchild, 9)
                    .expect("the release of the grandchild");
                assert_eq!(bench.record(child).holdings, exact);
            }
            bench
                .release(creator, child, 9)
                .expect("the release of the child");
            assert_eq!(bench.record(creator).holdings, given);
            assert_eq!(bench.record(child), CLEARED);
        }
    }
}

/// Whether the holdings of each class of every record and the unallocated
/// holding of the class add up to its cap, no record holds anything of a
/// class above its own, and the pending ticks of every record are 0, as
/// they stay with one CPU.
fn conserved(bench: &Bench<'_>) -> bool {
    let records = &bench.ledger.records;
    let caps = bench.ledger.caps;
    let unallocated = bench.ledger.unallocated;
    let sums = CLASSES.map(|class| {
        let held: u64 = records
            .iter()
            .map(|record| amount(record.holdings, class))
            .sum();
        held + amount(unallocated, class) == amount(caps, class)
    });
    let bounded = records.iter().all(|record| {
        CLASSES
            .into_iter()
            .filter(|class| above(*class, record.class))
            .all(|class| amount(record.holdings, class) == 0)
    });
    let pending = records.iter().all(|record| record.pending == 0);
    sums.iter().all(|sum| *sum) && bounded && pending
}

/// Conservation over admissions and releases in a tree of threads of every
/// class, with fixed seeds: creators that give their whole budget away,
/// creators that give holdings of lower classes to threads that admit from
/// them in turn, amounts beyond a holding and amounts of a class above the
/// thread's; after every write-back and every refusal, each class's
/// holdings and unallocated holding add up to its cap, and no record has
/// pending ticks.
#[test]
fn holdings_and_unallocated_holdings_add_up_to_the_caps() {
    let mut draw = Draw(0x4c45_4447_4552_0002);
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    assert!(conserved(&bench));
    // The live threads with their creators.
    let mut live: Vec<(ObjectRef, ObjectRef)> = Vec::new();
    for step in 0..3_000 {
        let now = step;
        let leaves: Vec<usize> = (0..live.len())
            .filter(|at| live.iter().all(|(_, creator)| *creator != live[*at].0))
            .collect();
        let reap = live.len() == THREADS - 1 || (!leaves.is_empty() && draw.range(0, 2) == 0);
        if reap {
            let at = leaves[draw.range(0, leaves.len() as u64 - 1) as usize];
            let (child, creator) = live.remove(at);
            bench
                .release(creator, child, now)
                .expect("the release of a leaf");
        } else {
            let creators: Vec<ObjectRef> = core::iter::once(root)
                .chain(live.iter().map(|(thread, _)| *thread))
                .collect();
            let creator = creators[draw.range(0, creators.len() as u64 - 1) as usize];
            let record = bench.record(creator);
            let lower: Vec<Class> = CLASSES
                .into_iter()
                .filter(|class| !above(*class, record.class))
                .collect();
            let class = lower[draw.range(0, lower.len() as u64 - 1) as usize];
            let mut holdings = NO_AMOUNTS;
            for each in CLASSES {
                let held = amount(record.holdings, each);
                let value = match (above(each, class), draw.range(0, 9)) {
                    (true, 0) => 1,
                    (true, _) => 0,
                    (false, 0) => held + 1,
                    (false, 1 | 2) => held,
                    (false, _) => draw.range(0, held),
                };
                holdings = with(holdings, each, value);
            }
            let ceiling = class;
            if let Ok(child) = bench.admit(creator, class, holdings, ceiling, now) {
                live.push((child, creator));
            }
        }
        assert!(conserved(&bench), "step {step}");
    }
}

/// A second admission of the root is `AdmissionRejected` and changes
/// nothing, also when every cap is 0.
#[test]
fn the_root_is_admitted_once() {
    for caps in [amounts(20, 50, 20), NO_AMOUNTS] {
        let mut store = Store::new();
        let mut bench = Bench::new(&mut store, parameters(100, caps, 10), 0);
        let root = bench.root(0);
        assert_eq!(bench.record(root).holdings, caps);
        assert_eq!(bench.ledger.unallocated, NO_AMOUNTS);
        let again = bench.occupy();
        let before = bench.view();
        let admitted = admit(
            &mut bench.ledger,
            &bench.table,
            &mut bench.buffer,
            Admitter::Kernel,
            again,
            Class::Control,
            NO_AMOUNTS,
            Class::Control,
            5,
        );
        assert_eq!(admitted, Err(LedgerError::AdmissionRejected));
        assert_eq!(bench.view(), before);
    }
}

/// An admission and a release by a thread that runs on its own context,
/// within a dispatch that crossed a boundary by a late stop: the composer
/// first charges the dispatch up to the change, as `requeue` does, so the
/// `spent` of the record is that of the tick model with the budget from
/// before each change up to it and the new budget after it.
#[test]
fn a_change_of_the_budget_within_a_dispatch_is_charged_in_parts() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let thread = bench.admit(root, Class::Control, amounts(20, 0, 0), Class::Control, 0);
    let thread = thread.expect("the thread");
    // The dispatch from 90 is stopped late at 130, in the next period, where
    // the thread admits a child of its class with 5 of its budget of 20.
    bench
        .charge(thread, thread, 90, 130)
        .expect("the charge of requeue");
    let mut spent = tick_model(100, 0, 20, 0, 0, 90, 130);
    assert_eq!(bench.record(thread).spent, spent);
    let child = bench.admit(
        thread,
        Class::Control,
        amounts(5, 0, 0),
        Class::Control,
        130,
    );
    let child = child.expect("the child");
    bench
        .charge(thread, thread, 130, 170)
        .expect("the charge of requeue");
    spent = tick_model(100, 0, 15, spent, 1, 130, 170);
    assert_eq!(bench.record(thread).spent, spent);
    // At 170 it reaps the child, and its budget is 20 again; the dispatch
    // stops at 210, after the next boundary.
    bench.release(thread, child, 170).expect("the release");
    bench
        .charge(thread, thread, 170, 210)
        .expect("the charge of the stop");
    spent = tick_model(100, 0, 20, spent, 1, 170, 210);
    let record = bench.record(thread);
    assert_eq!((record.spent, record.stamp, record.cpu), (spent, 2, 120));
    assert_eq!((spent, debt(record)), (90, 70));
}
