//! Phase 5 of a destruction: the teardown of the capability table of the process.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! A step deletes the capabilities of a few slots, with the end of the call of each live
//! reply among them. Where it meets the target of a pending revocation, it makes one step
//! of that revocation in its place, with the end of the pauses at the capabilities that
//! this removes.

use super::{LifecycleError, Phase, Step, end_pause, errors, records, transaction};
use crate::capabilities::{EntryRef, Removal, Removals, Tables, TeardownResult};
use crate::context::Bounds;
use crate::ipc::{self, Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectKind, ObjectRef, ObjectTable, Pool, WriteKey, WriteSet};
use crate::scheduler::RunQueues;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, SlotTables, THREADS};

/// A step of phase 5 from the slot `next` of the capability table of the process on.
pub(super) fn teardown(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    next: u64,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (processes, buffer) = (&slots.processes, &mut buffers.buffer);
    let torn = stage_teardown(
        objects, tables, processes, calls, ledger, queues, buffer, copies, w_copies, process, next,
        now,
    );
    let made = match torn {
        Ok(_) => Ok(()),
        Err(error) => Err(error),
    };
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )?;
    let phase = match torn? {
        TeardownResult::Next(next) => Phase::Table(next),
        TeardownResult::Complete => Phase::Asid(false),
    };
    records::set_phase(&mut slots.records, process.slot, phase);
    Ok(Step::Again)
}

/// The items of a step of the teardown, on the copies: those of the step, the slot of the
/// process, and those of the calls or of the pauses that end with what it removes. It gives
/// the progress of the teardown. It stages at most 54 items, and at most 46 in a step of a
/// revocation.
pub(super) fn stage_teardown(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    processes: &[Option<ObjectRef>; THREADS],
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    process: ObjectRef,
    next: u64,
    now: u64,
) -> Result<TeardownResult, LifecycleError> {
    // The entries are gone after the step, so what it removes is read before it.
    let Removals { target, places } = tables.teardown_removals(objects, buffer, process, next);
    let torn = match tables.teardown_step(objects, buffer, process, next) {
        Ok(torn) => torn,
        Err(error) => return Err(errors::of_teardown(error)),
    };
    let (pool, key) = (process.pool, WriteKey::Slot(Pool::Process, process.slot));
    errors::staged(buffer.stage(objects, key))?;
    follow(
        objects, processes, calls, ledger, queues, buffer, copies, w_copies, pool, target,
        places[0], now,
    )?;
    follow(
        objects, processes, calls, ledger, queues, buffer, copies, w_copies, pool, target,
        places[1], now,
    )?;
    follow(
        objects, processes, calls, ledger, queues, buffer, copies, w_copies, pool, target,
        places[2], now,
    )?;
    follow(
        objects, processes, calls, ledger, queues, buffer, copies, w_copies, pool, target,
        places[3], now,
    )?;
    Ok(torn)
}

/// What follows the removal at a place of the step, on the copies: in a step of the
/// revocation of `target`, the end of the pause there, and in one without a target the end
/// of the call of a reply that is live. `pool` is the number of the process pool.
fn follow(
    objects: &mut ObjectTable<'_>,
    processes: &[Option<ObjectRef>; THREADS],
    calls: &CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    pool: u64,
    target: EntryRef,
    place: Option<Removal>,
    now: u64,
) -> Result<(), LifecycleError> {
    let (ipc, waits) = (&calls.ipc, &calls.waits);
    if target.generation != 0 {
        let waiter = end_pause(objects, processes, waits, w_copies, buffer, pool, place);
        return transaction::woken(objects, ledger, queues, buffer, waiter, now);
    }
    match place {
        Some(removal) => match removal.kind {
            ObjectKind::Reply => {
                let (caller, generation) = (removal.object, removal.badge);
                let ended = ipc::reply_deleted(
                    ipc, copies, waits, w_copies, queues, ledger, objects, buffer, caller,
                    generation, now,
                );
                match ended {
                    // A reply that is not live has no call to end.
                    Ok(_) => Ok(()),
                    Err(error) => Err(errors::of_ipc(error)),
                }
            }
            _ => Ok(()),
        },
        None => Ok(()),
    }
}
