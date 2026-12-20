//! The examples of the feature document `docs/features/kernel/scheduling.md`,
//! one test for each, named after its number.
//!
//! Feature: krepi.kernel.scheduling

use super::*;

/// ex1: the ledger of the fixture's parameters at the counter frequency of
/// QEMU virt, 62,500,000 Hz: 62.5 ticks for each microsecond.
#[test]
fn ex1_the_parameters_in_ticks_of_qemu_virt() {
    let ledger = Ledger::new(FIXTURE, 62_500_000, 0).expect("the ledger");
    assert_eq!(ledger.period, 6_250);
    assert_eq!(ledger.caps, amounts(1_250, 3_125, 1_250));
    assert_eq!(ledger.margin, 625);
    assert_eq!(ledger.unallocated, ledger.caps);
}

/// ex2: caps and a margin that exceed the period, and a counter frequency of
/// 0, are refused.
#[test]
fn ex2_parameters_beyond_the_period_are_refused() {
    let wide = Parameters {
        kernel_margin: 11,
        ..FIXTURE
    };
    let error = Err(LedgerError::InvalidConfiguration);
    assert_eq!(Ledger::new(wide, MHZ, 0).map(|_| ()), error);
    assert_eq!(Ledger::new(FIXTURE, 0, 0).map(|_| ()), error);
}

/// ex3: an overrun leaves debt, which the next boundaries repay.
#[test]
fn ex3_an_overrun_is_repaid_at_the_next_boundaries() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let thread = bench.admit(root, Class::Control, amounts(20, 0, 0), Class::Control, 0);
    let thread = thread.expect("T");
    bench.run(thread, 0, 45).expect("a run");
    let record = bench.record_at(thread, 45);
    assert_eq!((remaining(record), debt(record)), (0, 25));
    assert_eq!(bench.class_at(Class::Control, 45).spent, 45);
    assert_eq!(debt(bench.record_at(thread, 100)), 5);
    let given = bench.available(thread, 200).expect("the credit");
    assert_eq!((given.owner, given.credit, given.end), (thread, 15, 300));
}

/// ex4: an admission carves the holdings of each class from the creator's,
/// and a release returns them.
#[test]
fn ex4_holdings_are_carved_and_returned_by_class() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let (interactive, background) = (Class::Interactive, Class::Background);
    let a = bench
        .admit(root, interactive, amounts(0, 30, 10), interactive, 0)
        .expect("A");
    assert_eq!(bench.record(root).holdings, amounts(20, 20, 10));
    let b = bench
        .admit(a, background, amounts(0, 0, 10), background, 0)
        .expect("B");
    assert_eq!(bench.record(a).holdings, amounts(0, 30, 0));
    assert_eq!(bench.record(b).holdings, amounts(0, 0, 10));
    bench.release(a, b, 50).expect("the reap of B");
    assert_eq!(bench.record(a).holdings, amounts(0, 30, 10));
    bench.release(root, a, 50).expect("the reap of A");
    assert_eq!(bench.record(root).holdings, amounts(20, 50, 20));
}

/// ex5: a loan charges the lender, and its withdrawal returns the borrower
/// to its own context.
#[test]
fn ex5_a_loan_charges_the_lender() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let (control, background) = (Class::Control, Class::Background);
    let a = bench
        .admit(root, control, amounts(20, 0, 0), control, 0)
        .expect("A");
    let b = bench
        .admit(root, background, amounts(0, 0, 10), control, 0)
        .expect("B");
    bench.lend(a, b).expect("the loan");
    let given = bench.available(b, 0).expect("the credit");
    assert_eq!(
        (given.owner, given.credit, given.effective),
        (a, 20, control)
    );
    bench.run(b, 0, 7).expect("a run");
    let (lent, own) = (bench.record(a), bench.record(b));
    assert_eq!((lent.spent, own.spent, own.cpu), (7, 0, 7));
    assert_eq!(bench.ledger.classes.control.spent, 7);
    assert_eq!(bench.ledger.classes.background.spent, 0);
    assert_eq!(bench.withdraw(b), Ok(Withdrawal::Withdrawn));
    let given = bench.available(b, 7).expect("the credit");
    assert_eq!(
        (given.owner, given.credit, given.effective),
        (b, 10, background)
    );
}

/// ex6: a ninth loan along a chain is refused and changes nothing.
#[test]
fn ex6_the_ninth_loan_is_refused() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let (control, background) = (Class::Control, Class::Background);
    let first = bench
        .admit(root, control, amounts(10, 0, 0), control, 0)
        .expect("T0");
    let mut chain = std::vec![first];
    for _ in 1..10 {
        let next = bench.admit(root, background, amounts(0, 0, 1), control, 0);
        chain.push(next.expect("a thread of the chain"));
    }
    for depth in 1..=8 {
        bench.lend(chain[depth - 1], chain[depth]).expect("a loan");
    }
    let source = Some(Source {
        owner: first,
        depth: 8,
    });
    assert_eq!(bench.record(chain[8]).source, source);
    let before = bench.committed();
    assert_eq!(bench.lend(chain[8], chain[9]), Err(LedgerError::LoanDepth));
    assert_eq!(bench.committed(), before);
    assert_eq!(bench.record(chain[9]).source, None);
}
