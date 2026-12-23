//! The loan of a caller's context to the service of its call and its
//! withdrawal, on the copies of a ledger.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A loan moves no credit and writes no `spent`: it gives the borrower the
//! context of the lender, the lender's own record at depth 1 when it has no
//! source and otherwise its source one level deeper, and an effective class
//! bounded by the borrower's ceiling. That the lender has lent its context
//! to no other thread, and that the loans downstream of a thread are
//! withdrawn before its reap, are rules of the IPC component that `lend` and
//! `release` rely on and do not check.

use super::admission::has_source;
use super::charging::slot_of;
use super::copies::{record_at, set_record};
use super::{Class, Ledger, LedgerError, MAX_LOAN_DEPTH, Record, Source, Withdrawal, level};
use crate::objects::{ObjectError, ObjectRef, Slot};

/// The owner of the context that `lender` lends, as the copies give its
/// record: the lender itself without a source and the owner of its source
/// with one. `lend` resolves it, and reads the result only when the lender
/// has a source.
pub(super) fn lent_owner(ledger: &Ledger, lender: ObjectRef) -> ObjectRef {
    owner_of(lender, record_at(ledger, lender.slot).source)
}

/// The owner of the context of a thread whose record has the source
/// `source`.
fn owner_of(thread: ObjectRef, source: Option<Source>) -> ObjectRef {
    match source {
        Some(lent) => lent.owner,
        None => thread,
    }
}

/// The depth of the loans before a new one: that of the source, or 0
/// without one.
fn depth_of(source: Option<Source>) -> u8 {
    match source {
        Some(lent) => lent.depth,
        None => 0,
    }
}

/// The body of `lend`: the lender, the borrower and, when the lender has a
/// source, the owner of the source resolve; the borrower has no source and
/// is neither the lender nor that owner (`OutstandingLoan`); the new depth
/// does not exceed `MAX_LOAN_DEPTH` (`LoanDepth`); and then the record of
/// the borrower.
pub(super) fn lend(
    ledger: &mut Ledger,
    lender: ObjectRef,
    lender_slot: Result<Slot, ObjectError>,
    borrower: ObjectRef,
    borrower_slot: Result<Slot, ObjectError>,
    owner_slot: Result<Slot, ObjectError>,
) -> Result<(), LedgerError> {
    let lender_at = slot_of(lender_slot, lender)?;
    let borrower_at = slot_of(borrower_slot, borrower)?;
    let lent = record_at(ledger, lender_at);
    let owner = owner_of(lender, lent.source);
    let owner_at = owner_slot_of(lent.source, owner_slot, owner, lender_at)?;
    let record = record_at(ledger, borrower_at);
    if has_source(record.source) || borrower_at == lender_at || borrower_at == owner_at {
        return Err(LedgerError::OutstandingLoan);
    }
    let before = depth_of(lent.source);
    if before >= MAX_LOAN_DEPTH {
        return Err(LedgerError::LoanDepth);
    }
    let borrowed = Record {
        source: Some(Source {
            owner,
            depth: before + 1,
        }),
        effective: borrowed_effective(record.class, record.ceiling, lent.effective),
        ..record
    };
    set_record(ledger, borrower_at, borrowed);
    Ok(())
}

/// The body of `check_loan_depth`: the lender resolves, and the depth of its
/// context is below `MAX_LOAN_DEPTH`.
pub(super) fn check_loan_depth(
    ledger: &Ledger,
    lender: ObjectRef,
    lender_slot: Result<Slot, ObjectError>,
) -> Result<(), LedgerError> {
    let lender_at = slot_of(lender_slot, lender)?;
    if depth_of(record_at(ledger, lender_at).source) < MAX_LOAN_DEPTH {
        Ok(())
    } else {
        Err(LedgerError::LoanDepth)
    }
}

/// The slot number of the owner of the lent context: that of the owner of
/// the source, which must resolve, when the lender has one, and the
/// lender's own otherwise.
fn owner_slot_of(
    source: Option<Source>,
    owner_slot: Result<Slot, ObjectError>,
    owner: ObjectRef,
    lender_at: u32,
) -> Result<u32, LedgerError> {
    match source {
        Some(_) => slot_of(owner_slot, owner),
        None => Ok(lender_at),
    }
}

/// The effective class of a borrower of the class `class` and the ceiling
/// `ceiling` on the context of a lender whose effective class is `lender`:
/// the higher of its own class and the lower of the lender's effective
/// class and its ceiling.
fn borrowed_effective(class: Class, ceiling: Class, lender: Class) -> Class {
    let clipped = if level(lender) < level(ceiling) {
        lender
    } else {
        ceiling
    };
    if level(class) < level(clipped) {
        clipped
    } else {
        class
    }
}

/// The body of `withdraw`: the borrower resolves, and then, for a record
/// with a source, the record without it and with its own class as its
/// effective class, `Withdrawn`; for a record without a source, nothing and
/// `None`.
pub(super) fn withdraw(
    ledger: &mut Ledger,
    borrower: ObjectRef,
    borrower_slot: Result<Slot, ObjectError>,
) -> Result<Withdrawal, LedgerError> {
    let at = slot_of(borrower_slot, borrower)?;
    let record = record_at(ledger, at);
    if !has_source(record.source) {
        return Ok(Withdrawal::None);
    }
    let own = Record {
        source: None,
        effective: record.class,
        ..record
    };
    set_record(ledger, at, own);
    Ok(Withdrawal::Withdrawn)
}
