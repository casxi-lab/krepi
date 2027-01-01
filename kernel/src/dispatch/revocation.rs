//! The steps of `revoke`, and what each does to the threads that wait through the
//! capabilities that it withdraws.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The first call of a revocation sets its mark. After that write-back, in the same
//! transition, every wait through the subtree ends with the outcome `Revoked`, each in
//! a write set of its own that belongs to no call. Its thread has the result but is
//! not ready: it is paused until the step that removes the entry of its wait, which
//! makes it ready in the write set of the step. So no thread runs while the revocation
//! still has to remove the capability that it waited through.

use super::entry::end_call;
use super::operations::{self, Ending, NO_RESULTS};
use super::{Cpu, Status, finish, status, succeeded};
use crate::capabilities::{EntryRef, Handle, Removal, Removals, RevokeResult, Tables};
use crate::context::{Bounds, Context};
use crate::ipc::SettleOutcome;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, Occupant, Pool};
use crate::waits::{self, Outcome, Revocation, WaitKind, Waits};
use crate::{CallTables, THREADS, thread_of};

/// `revoke`, on the copies: its mark or one of its steps, with the end of the pauses
/// at the capabilities that the step removes, in the order of their removal. `pool` is
/// the number of the process pool.
pub(super) fn revoke(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    processes: &[Option<ObjectRef>; THREADS],
    waits: &Waits,
    cpu: &mut Cpu<'_>,
    pool: u64,
    caller: ObjectRef,
    handle: Handle,
    now: u64,
) -> Result<Ending, Status> {
    let buffer = &mut cpu.buffers.buffer;
    let Removals { target, places } = tables.revoke_removals(objects, buffer, caller, handle);
    match tables.revoke(objects, buffer, caller, handle) {
        Ok(step) => {
            end_pause(objects, processes, waits, cpu, pool, places[0], now)?;
            end_pause(objects, processes, waits, cpu, pool, places[1], now)?;
            end_pause(objects, processes, waits, cpu, pool, places[2], now)?;
            end_pause(objects, processes, waits, cpu, pool, places[3], now)?;
            // A step that is not the last fills every place, and the mark removes nothing.
            match (step, places[0]) {
                (RevokeResult::Complete, _) => Ok(Ending::Success(NO_RESULTS)),
                (RevokeResult::Again, Some(_)) => Ok(Ending::Again),
                (RevokeResult::Again, None) => Ok(Ending::Marked(target)),
            }
        }
        Err(error) => Err(status::of_capabilities(error)),
    }
}

/// Ends the pause at the capability of a place of a step, if the thread of the process
/// whose table held it is paused there, and makes the thread ready.
fn end_pause(
    objects: &mut ObjectTable<'_>,
    processes: &[Option<ObjectRef>; THREADS],
    waits: &Waits,
    cpu: &mut Cpu<'_>,
    pool: u64,
    place: Option<Removal>,
    now: u64,
) -> Result<(), Status> {
    match place {
        Some(Removal { entry, .. }) => {
            let process = ObjectRef {
                pool,
                slot: entry.process,
                generation: entry.epoch,
            };
            // For a process without a thread the slot is beyond the pool.
            match objects.occupant(Pool::Thread, thread_of(processes, process) as u32) {
                Some(Occupant { reference, .. }) => {
                    let (copies, buffer) = (&mut cpu.working.waits, &mut cpu.buffers.buffer);
                    let given = waits::unpause(waits, copies, objects, buffer, reference, entry);
                    operations::woken(objects, cpu, given, now)
                }
                None => Ok(()),
            }
        }
        None => Ok(()),
    }
}

/// Settles every wait through the subtree of `target`, whose mark has just been written
/// back, in the order of the thread slots, and gives whether every settlement passed.
pub(super) fn settle(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    target: EntryRef,
    now: u64,
) -> bool {
    let mut slot = 0;
    while slot < THREADS as u32 {
        if !settle_slot(
            objects, tables, contexts, calls, cpu, bounds, slot, target, now,
        ) {
            return false;
        }
        slot += 1;
    }
    true
}

/// Settles the wait of the thread in the slot when it goes through the subtree of
/// `target`, and gives whether nothing failed.
fn settle_slot(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    slot: u32,
    target: EntryRef,
    now: u64,
) -> bool {
    match objects.occupant(Pool::Thread, slot) {
        Some(Occupant { reference, .. }) => {
            let (waits, copies) = (&calls.waits, &cpu.working.waits);
            match waits::revoked(waits, copies, tables, objects, reference, target) {
                Ok(Some(found)) => {
                    let ended = end_revoked(objects, calls, cpu, reference, found, now);
                    let point = FaultPoint::NONE;
                    let written =
                        finish(objects, tables, contexts, calls, cpu, bounds, ended, point);
                    ended && succeeded(&written)
                }
                Ok(None) => true,
                Err(_) => false,
            }
        }
        None => true,
    }
}

/// The end of the wait of the thread with a revocation, on the copies, which pauses
/// the thread: whether it passed.
fn end_revoked(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    thread: ObjectRef,
    found: Revocation,
    now: u64,
) -> bool {
    let (waits, copies) = (&calls.waits, &mut cpu.working.waits);
    match waits.waiting(copies, thread).kind {
        WaitKind::Call | WaitKind::Receive => {
            let outcome = SettleOutcome::Revoked(found.entry);
            end_call(objects, calls, cpu, thread, outcome, now)
        }
        // The other waits through a capability: on a notification and on a wait set.
        _ => {
            let outcome = Outcome::Revoked(found.entry, found.positions);
            let (buffer, generation) = (&mut cpu.buffers.buffer, found.generation);
            succeeded(&waits::complete(
                waits, copies, objects, buffer, thread, generation, outcome,
            ))
        }
    }
}
