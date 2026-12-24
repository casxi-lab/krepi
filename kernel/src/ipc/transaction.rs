//! The end of a write set of this module: the write-back of the buffer with
//! the copies of every component that the entries change and the results of a
//! completed wait, or their discard.
//!
//! Feature: krepi.kernel.ipc
//!
//! An entry changes the copies of this module, of the waits, of the ledger and
//! of the scheduler, and the counts of the capability tables, beside the items
//! of the buffer. Nothing is written before the commit of the buffer has
//! passed, and nothing after it can fail.

use super::{Codes, Ipc, IpcCopies, IpcError, copies};
use crate::capabilities::Tables;
use crate::context::{Bounds, Context};
use crate::ledger::Ledger;
use crate::objects::{Audit, FaultPoint, ObjectTable, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::{Completion, DeliveryError, Outcome, WaitCopies, Waits};

/// The code of an outcome. No results are those of `Cancelled`, whose thread
/// is killed.
fn code_of(codes: &Codes, outcome: Outcome) -> u64 {
    match outcome {
        Outcome::Timeout => codes.timeout,
        Outcome::PeerClosed => codes.peer_closed,
        Outcome::Revoked(_, _) => codes.revoked,
        Outcome::Refused(DeliveryError::StaleReference) => codes.stale_reference,
        Outcome::Refused(DeliveryError::LoanDepth) => codes.loan_depth,
        _ => codes.success,
    }
}

/// Writes the results of a completed wait into the saved context of its
/// thread, `contexts` by the number of its slot, with the bounds of the EL0
/// window; nothing for none and beyond the contexts.
fn write_results(
    completion: Option<Completion>,
    contexts: &mut [Context],
    bounds: &Bounds,
    codes: &Codes,
) {
    match completion {
        Some(results) => {
            let slot = results.thread.slot as usize;
            if slot < contexts.len() {
                let code = code_of(codes, results.outcome);
                results.write(&mut contexts[slot], bounds, code);
            }
        }
        None => {}
    }
}

/// Writes the write set in progress back: the buffer first, at `point`, then
/// the changed counts, the ledger, the scheduler record, the records of this
/// module and those of the waits, and the results of the wait that it
/// completed. At an armed fault-injection point it writes nothing, and the
/// copies stay for their discard.
pub(super) fn write_back(
    ipc: &mut Ipc,
    copies: &mut IpcCopies,
    waits: &mut Waits,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    audit: &mut Audit,
    contexts: &mut [Context],
    bounds: &Bounds,
    codes: &Codes,
    point: FaultPoint,
) -> Result<(), IpcError> {
    match buffer.commit(table, audit, point) {
        Ok(()) => {}
        Err(error) => return Err(IpcError::Object(error)),
    }
    tables.write_counts(table);
    ledger.commit();
    queues.commit();
    copies::commit(copies, ipc);
    write_results(w_copies.commit(waits), contexts, bounds, codes);
    Ok(())
}

/// Discards the write set in progress: the buffer, the changed counts and the
/// copies of the ledger, of the scheduler record, of this module and of the
/// waits.
fn discard(
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    tables: &mut Tables,
    queues: &mut RunQueues,
    ledger: &mut Ledger,
    buffer: &mut WriteSet,
) {
    buffer.discard();
    tables.drop_counts();
    ledger.discard();
    queues.discard();
    copies::discard(copies);
    w_copies.discard();
}

impl IpcCopies {
    /// `finish(.., passed, point)`: the end of the write set of a transaction,
    /// for its composer. When every entry of it passed, it writes the buffer
    /// and every copy back, and the results of a completed wait into the saved
    /// context of its thread. When one failed, or the commit fails at the
    /// fault-injection point `point`, whose error it gives, it discards all of
    /// them, so the next write set begins without a change of this one.
    // Called by the composers of the write entries, which are planned.
    #[allow(dead_code)]
    pub(crate) fn finish(
        &mut self,
        ipc: &mut Ipc,
        waits: &mut Waits,
        w_copies: &mut WaitCopies,
        tables: &mut Tables,
        queues: &mut RunQueues,
        ledger: &mut Ledger,
        table: &mut ObjectTable<'_>,
        buffer: &mut WriteSet,
        audit: &mut Audit,
        contexts: &mut [Context],
        bounds: &Bounds,
        codes: &Codes,
        passed: bool,
        point: FaultPoint,
    ) -> Result<(), IpcError> {
        if !passed {
            discard(self, w_copies, tables, queues, ledger, buffer);
            return Ok(());
        }
        let written = write_back(
            ipc, self, waits, w_copies, tables, queues, ledger, table, buffer, audit, contexts,
            bounds, codes, point,
        );
        match written {
            Ok(()) => {}
            Err(_) => discard(self, w_copies, tables, queues, ledger, buffer),
        }
        written
    }
}
