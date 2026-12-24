//! The loans and their withdrawal: chains of every depth with the ninth
//! loan refused, a withdrawal in the middle of a chain, the effective class
//! of every combination of class, ceiling and lender, and the charges of
//! intervals on a borrowed context, also around a loan and a withdrawal
//! within a dispatch.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected effective class is the rule of the contract's Lending, the
//! higher of the borrower's class and the lower of the lender's effective
//! class and the borrower's ceiling, by the order control, interactive,
//! background, which the test writes as a rank of its own.

use super::*;

/// The ten threads of a chain: R admits T0 in control with 10 and T1 to T9
/// in background with 1 each, with the ceiling control.
fn chain(bench: &mut Bench<'_>) -> Vec<ObjectRef> {
    let root = bench.root(0);
    let first = bench.admit(root, Class::Control, amounts(10, 0, 0), Class::Control, 0);
    let mut threads = std::vec![first.expect("T0")];
    for _ in 1..10 {
        let next = bench.admit(root, Class::Background, amounts(0, 0, 1), Class::Control, 0);
        threads.push(next.expect("a thread of the chain"));
    }
    threads
}

/// Loans T$n$ to T$(n+1)$ give T$(n+1)$ the source T0 at depth $n + 1$, for
/// the depths 1 to 8; the ninth loan is `LoanDepth` and changes nothing; the
/// withdrawal of T4, the receiver of a call in the middle of the chain,
/// leaves the loans upstream and downstream of it.
#[test]
fn a_chain_holds_eight_loans_and_withdraws_in_the_middle() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let threads = chain(&mut bench);
    let owner = threads[0];
    for depth in 1..=8u8 {
        let (lender, borrower) = (threads[depth as usize - 1], threads[depth as usize]);
        bench.lend(lender, borrower).expect("a loan");
        let source = Some(Source { owner, depth });
        assert_eq!(bench.record(borrower).source, source);
        assert_eq!(bench.record(borrower).effective, Class::Control);
        assert_eq!(
            bench.available(borrower, 0).map(|given| given.owner),
            Ok(owner)
        );
    }
    let before = bench.committed();
    assert_eq!(
        bench.lend(threads[8], threads[9]),
        Err(LedgerError::LoanDepth)
    );
    assert_eq!(bench.committed(), before);
    assert_eq!(bench.withdraw(threads[4]), Ok(Withdrawal::Withdrawn));
    let record = bench.record(threads[4]);
    assert_eq!((record.source, record.effective), (None, Class::Background));
    for depth in (1..=8u8).filter(|depth| *depth != 4) {
        let source = Some(Source { owner, depth });
        assert_eq!(bench.record(threads[depth as usize]).source, source);
    }
    assert_eq!(bench.withdraw(threads[4]), Ok(Withdrawal::None));
}

/// The depth check of a loan made apart passes for the owner of a context
/// and for its borrowers up to the depth 7, and gives `LoanDepth` at the
/// depth 8 and the errors of the resolution of the lender.
#[test]
fn the_depth_of_a_loan_is_checked_apart() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let threads = chain(&mut bench);
    for pair in threads[..9].windows(2) {
        bench.lend(pair[0], pair[1]).expect("a loan");
    }
    let check = |lender| check_loan_depth(&bench.ledger, &bench.table, lender);
    for (index, lender) in threads.iter().enumerate() {
        let expected = (index == 8).then_some(LedgerError::LoanDepth);
        assert_eq!(check(*lender).err(), expected, "{index}");
    }
    let [mut stale, mut other] = [threads[0]; 2];
    stale.generation += 1;
    other.pool = FIRST;
    assert_eq!(check(stale), Err(LedgerError::StaleReference));
    assert_eq!(check(other), Err(LedgerError::WrongPool));
}

/// The rank of a class in the order of the contract, the highest first.
fn rank(class: Class) -> usize {
    [Class::Control, Class::Interactive, Class::Background]
        .iter()
        .position(|named| *named == class)
        .expect("a class")
}

/// For each of the 27 combinations of the borrower's class, its ceiling and
/// the lender's effective class, the borrower's effective class after the
/// loan is the higher of its class and the lower of the lender's and its
/// ceiling, and its own class after the withdrawal.
#[test]
fn the_effective_class_of_each_combination() {
    for class in CLASSES {
        for ceiling in CLASSES {
            for lender_class in CLASSES {
                let mut store = Store::new();
                let mut bench = Bench::new(&mut store, FIXTURE, 0);
                let root = bench.root(0);
                let holding = with_one(lender_class);
                let lender = bench.admit(root, lender_class, holding, lender_class, 0);
                let lender = lender.expect("the lender");
                let borrower = bench.admit(root, class, with_one(class), ceiling, 0);
                let borrower = borrower.expect("the borrower");
                bench.lend(lender, borrower).expect("the loan");
                let clipped = match rank(lender_class) > rank(ceiling) {
                    true => lender_class,
                    false => ceiling,
                };
                let expected = match rank(clipped) < rank(class) {
                    true => clipped,
                    false => class,
                };
                let case = (class, ceiling, lender_class);
                assert_eq!(bench.record(borrower).effective, expected, "{case:?}");
                let given = bench.available(borrower, 0).expect("the credit");
                assert_eq!(
                    (given.owner, given.effective),
                    (lender, expected),
                    "{case:?}"
                );
                bench.withdraw(borrower).expect("the withdrawal");
                assert_eq!(bench.record(borrower).effective, class, "{case:?}");
            }
        }
    }
}

/// An amount of 1 tick of `class` and nothing of any other.
fn with_one(class: Class) -> Amounts {
    match class {
        Class::Control => amounts(1, 0, 0),
        Class::Interactive => amounts(0, 1, 0),
        Class::Background => amounts(0, 0, 1),
    }
}

/// The interval of a borrower on a borrowed context changes the `spent` of
/// the owner and of the owner's class alone, and the `cpu` of the borrower
/// alone.
#[test]
fn a_borrowed_context_charges_its_owner() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let lender = bench.admit(
        root,
        Class::Interactive,
        amounts(0, 20, 0),
        Class::Interactive,
        0,
    );
    let lender = lender.expect("the lender");
    let borrower = bench.admit(
        root,
        Class::Background,
        amounts(0, 0, 10),
        Class::Control,
        0,
    );
    let borrower = borrower.expect("the borrower");
    bench.lend(lender, borrower).expect("the loan");
    bench.run(borrower, 10, 20).expect("a run");
    let (lent, own) = (bench.record(lender), bench.record(borrower));
    assert_eq!((lent.spent, lent.cpu, own.spent, own.cpu), (10, 0, 0, 10));
    assert_eq!(bench.ledger.classes.interactive.spent, 10);
    assert_eq!(bench.ledger.classes.background.spent, 0);
    assert_eq!(bench.ledger.classes.control.spent, 0);
    assert_eq!(bench.record(root).spent, 0);
    assert_eq!(
        bench.available(borrower, 20).map(|given| given.credit),
        Ok(10)
    );
}

/// A loan and a withdrawal during a dispatch: the composer charges the
/// dispatch up to each change, as `requeue` does, so the interval up to a
/// change stays charged to the owner of the context that the dispatch had,
/// and the interval after it goes to the owner of the new context.
#[test]
fn a_loan_within_a_dispatch_charges_each_part_to_its_context() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let lender = bench.admit(root, Class::Control, amounts(10, 0, 0), Class::Control, 0);
    let lender = lender.expect("the lender");
    let borrower = bench.admit(root, Class::Control, amounts(10, 0, 0), Class::Control, 0);
    let borrower = borrower.expect("the borrower");
    // The borrower runs on its own context from 0; at 5 a call lends it the
    // lender's context, at 12 the call ends, and it stops at 15.
    let owner = bench.available(borrower, 0).expect("the credit").owner;
    assert_eq!(owner, borrower);
    bench
        .charge(borrower, owner, 0, 5)
        .expect("the charge up to the loan");
    bench.lend(lender, borrower).expect("the loan");
    let owner = bench.available(borrower, 5).expect("the credit").owner;
    assert_eq!(owner, lender);
    bench
        .charge(borrower, owner, 5, 12)
        .expect("the charge up to the withdrawal");
    assert_eq!(bench.withdraw(borrower), Ok(Withdrawal::Withdrawn));
    bench
        .run(borrower, 12, 15)
        .expect("the rest of the dispatch");
    let (lent, own) = (bench.record(lender), bench.record(borrower));
    assert_eq!((lent.spent, own.spent, lent.cpu, own.cpu), (7, 8, 0, 15));
    assert_eq!(bench.ledger.classes.control.spent, 15);
}
