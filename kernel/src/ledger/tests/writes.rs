//! The write sets of the entries: each error leaves every record, class
//! ledger and holding as before; a write set that fails at the
//! fault-injection point of the commit leaves the ledger as before; the
//! largest write set of each entry stays within the item counts of the
//! contract's Check and execute; and the copies through which the entries
//! read and write.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A test of an error calls the entry on the bench and compares everything
//! that the entries change, as the copies give it, right after the call,
//! before the composer discards the write set: a refused entry writes
//! nothing, also into the copies. A test counts the items of a write set
//! through the room that it leaves in the buffer, whose length is private
//! to the objects module: a buffer of 60 items of another component takes
//! the items of the entry and then as many more as it has room for.

use super::*;
use crate::objects::ObjectError;

/// The reference of thread slot 0 with the pool number of the process pool.
const WRONG_POOL: ObjectRef = ObjectRef {
    pool: FIRST,
    slot: 0,
    generation: 1,
};

/// Calls a write or read entry on the bench, which must refuse it with
/// `expected` and write nothing, and discards the write set.
fn refuses<'a>(
    bench: &mut Bench<'a>,
    expected: LedgerError,
    entry: impl FnOnce(&mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<(), LedgerError>,
) {
    let before = bench.view();
    let result = entry(&mut bench.ledger, &bench.table, &mut bench.buffer);
    assert_eq!(result, Err(expected));
    assert_eq!(bench.view(), before);
    bench.buffer.discard();
    bench.ledger.discard();
    assert_eq!(bench.view(), before);
}

/// The threads of the state of the tests: R, A, B and C, a chain of loans
/// from A to C and on through D to J at the depth 8, K in no loan, and a
/// reference S that is no longer live.
struct Threads {
    /// R.
    root: ObjectRef,
    /// A, in control with 10, the owner of the chain.
    a: ObjectRef,
    /// B, in interactive with 20 and 5 of background.
    b: ObjectRef,
    /// The borrowers C to J, at the depths 1 to 8.
    chain: Vec<ObjectRef>,
    /// K, in background with 1, which has no source.
    k: ObjectRef,
    /// S, reaped.
    stale: ObjectRef,
}

/// The state of the tests: admissions of every class, charges with debt,
/// a chain of eight loans and a reaped thread.
fn state(bench: &mut Bench<'_>) -> Threads {
    let root = bench.root(0);
    let (control, background) = (Class::Control, Class::Background);
    let a = bench
        .admit(root, control, amounts(10, 0, 0), control, 0)
        .expect("A");
    let b = bench.admit(
        root,
        Class::Interactive,
        amounts(0, 20, 5),
        Class::Interactive,
        0,
    );
    let b = b.expect("B");
    let mut chain = Vec::new();
    for _ in 0..8 {
        let borrower = bench.admit(root, background, amounts(0, 0, 1), control, 0);
        chain.push(borrower.expect("a borrower"));
    }
    let k = bench
        .admit(root, background, amounts(0, 0, 1), control, 0)
        .expect("K");
    let stale = bench
        .admit(root, background, amounts(0, 0, 1), control, 0)
        .expect("S");
    bench.release(root, stale, 0).expect("the reap of S");
    bench.run(a, 0, 30).expect("a run of A");
    bench.run(b, 30, 40).expect("a run of B");
    let mut lender = a;
    for borrower in chain.iter().copied() {
        bench.lend(lender, borrower).expect("a loan of the chain");
        lender = borrower;
    }
    bench.run(chain[0], 40, 45).expect("a run of C");
    Threads {
        root,
        a,
        b,
        chain,
        k,
        stale,
    }
}

/// Each error of the contract's error table that an entry of the ledger
/// gives, by each entry that gives it, leaves every record, class ledger,
/// holding and the root flag as before, compared field by field.
#[test]
fn every_error_changes_nothing() {
    use LedgerError::{
        AdmissionRejected, InvalidConfiguration, LoanDepth, OutstandingLoan, StaleReference,
        WrongPool,
    };
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let Threads {
        root,
        a,
        b,
        chain,
        k,
        stale,
    } = state(&mut bench);
    let (c, j) = (chain[0], chain[7]);
    let free = bench.occupy();
    let creator = |of: ObjectRef| Admitter::Creator(of);
    let (control, interactive) = (Class::Control, Class::Interactive);
    let none = NO_AMOUNTS;
    let some = amounts(0, 1, 0);
    // admit
    for (admitter, child, holdings, expected) in [
        (creator(b), free, none, InvalidConfiguration),
        (creator(b), free, amounts(1, 1, 0), InvalidConfiguration),
        (creator(WRONG_POOL), free, some, WrongPool),
        (creator(b), WRONG_POOL, some, WrongPool),
        (creator(stale), free, some, StaleReference),
        (creator(b), stale, some, StaleReference),
        (creator(b), free, amounts(0, 21, 0), AdmissionRejected),
        (creator(b), free, amounts(0, 1, 6), AdmissionRejected),
        (Admitter::Kernel, free, none, AdmissionRejected),
        (Admitter::Kernel, stale, none, StaleReference),
    ] {
        refuses(&mut bench, expected, |ledger, table, buffer| {
            admit(
                ledger,
                table,
                buffer,
                admitter,
                child,
                interactive,
                holdings,
                control,
                50,
            )
        });
    }
    // release
    for (owner, child, expected) in [
        (WRONG_POOL, k, WrongPool),
        (root, WRONG_POOL, WrongPool),
        (stale, k, StaleReference),
        (root, stale, StaleReference),
        (root, c, OutstandingLoan),
        (root, j, OutstandingLoan),
    ] {
        refuses(&mut bench, expected, |ledger, table, buffer| {
            release(ledger, table, buffer, owner, child, 50)
        });
    }
    // charge
    for (thread, owner, expected) in [
        (WRONG_POOL, a, WrongPool),
        (c, WRONG_POOL, WrongPool),
        (stale, a, StaleReference),
        (c, stale, StaleReference),
    ] {
        refuses(&mut bench, expected, |ledger, table, buffer| {
            charge(ledger, table, buffer, thread, owner, 45, 50)
        });
    }
    // replenish, withdraw, available and cpu_time
    for (thread, expected) in [(WRONG_POOL, WrongPool), (stale, StaleReference)] {
        let target = ReplenishTarget::Thread(thread);
        refuses(&mut bench, expected, |ledger, table, buffer| {
            replenish(ledger, table, buffer, target, 150)
        });
        refuses(&mut bench, expected, |ledger, table, buffer| {
            withdraw(ledger, table, buffer, thread).map(|_| ())
        });
        refuses(&mut bench, expected, |ledger, table, _| {
            available(ledger, table, thread, 50).map(|_| ())
        });
        refuses(&mut bench, expected, |ledger, table, _| {
            cpu_time(ledger, table, thread).map(|_| ())
        });
    }
    // lend
    for (lender, borrower, expected) in [
        (WRONG_POOL, k, WrongPool),
        (a, WRONG_POOL, WrongPool),
        (stale, k, StaleReference),
        (a, stale, StaleReference),
        (a, a, OutstandingLoan),
        (b, c, OutstandingLoan),
        (c, a, OutstandingLoan),
        (j, a, OutstandingLoan),
        (j, k, LoanDepth),
    ] {
        refuses(&mut bench, expected, |ledger, table, buffer| {
            lend(ledger, table, buffer, lender, borrower)
        });
    }
}

/// A loan from a borrower whose source names an owner that is no longer
/// live is `StaleReference`: the owner of the source resolves as well. The
/// reap of an owner before the withdrawal of its loans breaks a premise of
/// the composition, which the entry does not check.
#[test]
fn the_owner_of_a_source_must_be_live() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let (control, background) = (Class::Control, Class::Background);
    let owner = bench
        .admit(root, control, amounts(10, 0, 0), control, 0)
        .expect("O");
    let lender = bench
        .admit(root, background, amounts(0, 0, 1), control, 0)
        .expect("L");
    let borrower = bench
        .admit(root, background, amounts(0, 0, 1), control, 0)
        .expect("X");
    bench.lend(owner, lender).expect("a loan");
    bench.release(root, owner, 0).expect("the reap of O");
    refuses(
        &mut bench,
        LedgerError::StaleReference,
        |ledger, table, buffer| lend(ledger, table, buffer, lender, borrower),
    );
}

/// A write entry that passes, whose write set then fails at the armed
/// fault-injection point of the commit, which writes nothing back: the
/// composer discards the copies, and the ledger and the table are as
/// before.
fn fails_at_the_commit<'a>(
    bench: &mut Bench<'a>,
    entry: impl FnOnce(&mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<(), LedgerError>,
) {
    let (before, threads) = (bench.committed(), bench.table.counts(Pool::Thread));
    let result = entry(&mut bench.ledger, &bench.table, &mut bench.buffer);
    assert_eq!(result, Ok(()));
    let committed = bench
        .buffer
        .commit(&mut bench.table, &mut bench.audit, FaultPoint::armed());
    assert_eq!(committed, Err(ObjectError::InjectedFault));
    bench.ledger.discard();
    assert_eq!(bench.committed(), before);
    assert_eq!(bench.view(), before);
    assert_eq!(bench.table.counts(Pool::Thread), threads);
}

/// Each write entry whose write set fails at the fault-injection point
/// leaves every record, class ledger, holding and the root flag as before.
#[test]
fn a_fault_at_the_commit_leaves_the_ledger_as_before() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.occupy();
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        let kernel = Admitter::Kernel;
        admit(
            ledger,
            table,
            buffer,
            kernel,
            root,
            Class::Control,
            NO_AMOUNTS,
            Class::Control,
            0,
        )
    });
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let Threads {
        root,
        a,
        b,
        chain,
        k,
        ..
    } = state(&mut bench);
    let (c, j) = (chain[0], chain[7]);
    let child = bench.occupy();
    let creator = Admitter::Creator(b);
    let (interactive, background) = (Class::Interactive, Class::Background);
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        let holdings = amounts(0, 5, 5);
        admit(
            ledger,
            table,
            buffer,
            creator,
            child,
            interactive,
            holdings,
            interactive,
            60,
        )
    });
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        release(ledger, table, buffer, root, k, 60)
    });
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        charge(ledger, table, buffer, c, a, 45, 160)
    });
    for target in [
        ReplenishTarget::Thread(a),
        ReplenishTarget::Class(background),
    ] {
        fails_at_the_commit(&mut bench, |ledger, table, buffer| {
            replenish(ledger, table, buffer, target, 250)
        });
    }
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        lend(ledger, table, buffer, b, k)
    });
    fails_at_the_commit(&mut bench, |ledger, table, buffer| {
        withdraw(ledger, table, buffer, j).map(|_| ())
    });
}

/// The items that a write entry that passes stages in the buffer, which is
/// then discarded with the copies.
fn items<'a>(
    bench: &mut Bench<'a>,
    entry: impl FnOnce(&mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<(), LedgerError>,
) -> u64 {
    for key in 0..60 {
        bench
            .buffer
            .stage(&bench.table, WriteKey::Other(key))
            .expect("room for a filler");
    }
    let result = entry(&mut bench.ledger, &bench.table, &mut bench.buffer);
    assert_eq!(result, Ok(()));
    let mut room = 0;
    while bench
        .buffer
        .stage(&bench.table, WriteKey::Other(100 + room))
        .is_ok()
    {
        room += 1;
    }
    bench.buffer.discard();
    bench.ledger.discard();
    4 - room
}

/// The largest write set of each write entry is reached and stays within
/// the item counts of the contract: `admit` 2, for the root as well,
/// `release` 2, `charge` 3 when the thread is not the owner of its context
/// and 2 when it is, `replenish` 2 for a thread and 1 for a class, `lend`
/// 1 and `withdraw` 1, with a source and without one.
#[test]
fn each_write_set_stays_within_its_items() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.occupy();
    let staged = items(&mut bench, |ledger, table, buffer| {
        let kernel = Admitter::Kernel;
        admit(
            ledger,
            table,
            buffer,
            kernel,
            root,
            Class::Control,
            NO_AMOUNTS,
            Class::Control,
            0,
        )
    });
    assert_eq!(staged, 2);
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let Threads {
        root,
        a,
        b,
        chain,
        k,
        ..
    } = state(&mut bench);
    let (c, j) = (chain[0], chain[7]);
    let child = bench.occupy();
    let creator = Admitter::Creator(b);
    let interactive = Class::Interactive;
    let staged = items(&mut bench, |ledger, table, buffer| {
        let holdings = amounts(0, 5, 5);
        admit(
            ledger,
            table,
            buffer,
            creator,
            child,
            interactive,
            holdings,
            interactive,
            60,
        )
    });
    assert_eq!(staged, 2);
    let staged = items(&mut bench, |ledger, table, buffer| {
        release(ledger, table, buffer, root, k, 60)
    });
    assert_eq!(staged, 2);
    let staged = items(&mut bench, |ledger, table, buffer| {
        charge(ledger, table, buffer, c, a, 45, 160)
    });
    assert_eq!(staged, 3);
    let staged = items(&mut bench, |ledger, table, buffer| {
        charge(ledger, table, buffer, b, b, 45, 160)
    });
    assert_eq!(staged, 2);
    let target = ReplenishTarget::Thread(b);
    let staged = items(&mut bench, |ledger, table, buffer| {
        replenish(ledger, table, buffer, target, 250)
    });
    assert_eq!(staged, 2);
    let target = ReplenishTarget::Class(Class::Control);
    let staged = items(&mut bench, |ledger, table, buffer| {
        replenish(ledger, table, buffer, target, 250)
    });
    assert_eq!(staged, 1);
    let staged = items(&mut bench, |ledger, table, buffer| {
        lend(ledger, table, buffer, b, k)
    });
    assert_eq!(staged, 1);
    for borrower in [j, k] {
        let staged = items(&mut bench, |ledger, table, buffer| {
            withdraw(ledger, table, buffer, borrower).map(|_| ())
        });
        assert_eq!(staged, 1);
    }
}

/// `charge_if` of a charge gives the result of `charge`, writes what it
/// writes and stages as many items, also when it is refused; for none it
/// passes, writes nothing and stages its key alone.
#[test]
fn a_charge_is_made_or_not() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let Threads {
        a, b, chain, stale, ..
    } = state(&mut bench);
    let (c, since, key) = (chain[0], 45, WriteKey::Other(99));
    for (thread, owner, staged) in [(c, a, 3), (b, b, 2), (c, stale, 3), (WRONG_POOL, a, 3)] {
        let run = Some(Charge {
            thread,
            owner,
            since,
        });
        let outcomes = [None, run].map(|made| {
            let mut outcome = None;
            let count = items(&mut bench, |ledger, table, buffer| {
                let result = match made {
                    None => charge(ledger, table, buffer, thread, owner, since, 160),
                    run => charge_if(ledger, table, buffer, run, key, 160),
                };
                outcome = Some((result, ledger.copies.records, ledger.copies.classes));
                Ok(())
            });
            assert_eq!(count, staged);
            outcome
        });
        assert_eq!(outcomes[0], outcomes[1]);
    }
    let before = bench.view();
    let staged = items(&mut bench, |ledger, table, buffer| {
        charge_if(ledger, table, buffer, None, key, 160)?;
        assert_eq!(ledger.copies.len, 0);
        assert_eq!(ledger.copies.classes, before.classes);
        buffer.stage(table, key).map_err(|_| LedgerError::Overflow)
    });
    assert_eq!(staged, 1);
}

/// The entries read through the copies of the write set in progress, so a
/// charge that is not yet written back lowers the credit that `available`
/// gives; the commit writes the copies back and the discard drops them. The
/// copies hold the records of 64 thread slots, the capacity of a buffer,
/// and a write beyond them, which only a write set beyond the capacity of a
/// buffer meets, goes to the record table, where the discard does not undo
/// it; a slot beyond the record table holds the cleared record, which no
/// write changes.
#[test]
fn the_copies_hold_the_write_set_in_progress() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let root = bench.root(0);
    let thread = bench.admit(root, Class::Control, amounts(20, 0, 0), Class::Control, 0);
    let thread = thread.expect("the thread");
    let credit = |bench: &Bench<'_>| bench.available(thread, 10).map(|given| given.credit);
    let charged = charge(
        &mut bench.ledger,
        &bench.table,
        &mut bench.buffer,
        thread,
        thread,
        0,
        10,
    );
    assert_eq!(charged, Ok(()));
    assert_eq!(credit(&bench), Ok(10));
    assert_eq!(bench.ledger.records[thread.slot as usize].spent, 0);
    bench.buffer.discard();
    bench.ledger.discard();
    assert_eq!(credit(&bench), Ok(20));
    bench.charge(thread, thread, 0, 10).expect("a charge");
    assert_eq!(credit(&bench), Ok(10));
    assert_eq!(bench.ledger.records[thread.slot as usize].spent, 10);
    // Records of 65 slots in one write set (beyond the premise of the
    // composition): the last goes to the table.
    let written = |slot: u32| Record {
        cpu: slot as u64 + 1,
        ..CLEARED
    };
    for slot in 100..165 {
        copies::set_record(&mut bench.ledger, slot, written(slot));
    }
    assert_eq!(bench.ledger.copies.len, 64);
    assert!((100..165).all(|slot| copies::record_at(&bench.ledger, slot) == written(slot)));
    assert_eq!(bench.ledger.records[164], written(164));
    assert_eq!(bench.ledger.records[100], CLEARED);
    bench.ledger.commit();
    assert!((100..165).all(|slot| bench.ledger.records[slot as usize] == written(slot)));
    copies::set_record(&mut bench.ledger, RECORDS as u32, written(0));
    assert_eq!(copies::record_at(&bench.ledger, RECORDS as u32), CLEARED);
    assert_eq!(bench.ledger.copies.len, 0);
}
