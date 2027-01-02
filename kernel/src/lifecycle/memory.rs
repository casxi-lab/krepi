//! Phase 6 of a destruction: the return of the address space and of the frames of the
//! process, in four sub-steps.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! 6a gives the release plan of the ASID, 6b the reset plan of the lower tables, 6c the
//! zero plans of the frames, and 6d frees the ASID. The order keeps a frame out of the
//! pool until no table maps it and no TLB holds a translation of it. The progress says
//! that the plan of 6a or of 6b is in flight, and the VM head that one of 6c is.

use super::{LifecycleError, Phase, Step, destruction, errors, records};
use crate::address_space::{Asids, ReleasePlan, Space, TablePool};
use crate::objects::{
    FaultPoint, ItemQuota, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool, QuotaItem, Slot,
    WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues};
use crate::vm;
use crate::{Buffers, PROCESSES, Segments, SlotTables, THREADS, memory_of, names, process_of};

/// 6a: the release plan of the ASID of the process, whose address space no CPU has loaded.
pub(super) fn asid(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    queues: &RunQueues,
    buffers: &mut Buffers,
    asids: &Asids,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (slot, next) = (process.slot, Phase::Asid(true));
    let plan = release_plan(&slots.spaces, asids, slot)?;
    if is_loaded(queues, &slots.processes, process) {
        return Err(LifecycleError::InvalidState);
    }
    destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
    Ok(Step::Release(plan))
}

/// The release plan of the ASID that the address space of the process slot holds, or
/// `InvalidState` without one. It writes nothing, so 6d gets the plan of 6a once more.
fn release_plan(
    spaces: &[Option<Space>; PROCESSES],
    asids: &Asids,
    slot: u32,
) -> Result<ReleasePlan, LifecycleError> {
    let index = slot as usize;
    if index >= PROCESSES {
        return Err(LifecycleError::InvalidState);
    }
    let space = spaces[index];
    match space {
        Some(space) => match asids.release_plan(&space) {
            Ok(plan) => Ok(plan),
            Err(error) => Err(errors::of_address_space(error)),
        },
        None => Err(LifecycleError::InvalidState),
    }
}

/// Whether the CPU has loaded the address space of the process: that of the process of its
/// current thread.
fn is_loaded(
    queues: &RunQueues,
    processes: &[Option<ObjectRef>; THREADS],
    process: ObjectRef,
) -> bool {
    match scheduler::running(queues) {
        Some(running) => names(process_of(processes, running.thread), process),
        None => false,
    }
}

/// 6b: the reset of the lower tables in the segment of the process, with its plan.
pub(super) fn lower_tables(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (slot, next) = (process.slot, Phase::Tables(true));
    match segments.into_tables(slot) {
        Some(tables) => {
            destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
            // The call changes the set itself, so it follows the write-back and comes once.
            Ok(Step::Reset(tables.reset(), slot))
        }
        None => Err(LifecycleError::InvalidState),
    }
}

/// 6c: the zero plan of the first frame that the process holds, or, without one, the end of
/// the revocation of its frames with the next sub-step. It has no fault-injection point.
pub(super) fn frames(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    process: ObjectRef,
) -> Result<Step, LifecycleError> {
    let (slot, index) = (process.slot, process.slot as usize);
    if index >= PROCESSES {
        return Err(LifecycleError::InvalidState);
    }
    let held = holds_frames(objects.resolve(process, ObjectKind::Process))?;
    let Buffers { buffer, audit } = buffers;
    stage_end(objects, buffer, slot, held)?;
    let regions = &mut slots.regions[index];
    let revoked = vm::revoke_step(objects, regions, frames, buffer, audit, process);
    match (held, revoked) {
        (true, Ok(vm::Step::Frame(plan))) => Ok(Step::Zero(plan)),
        (false, Ok(vm::Step::Done)) => {
            records::set_phase(&mut slots.records, slot, Phase::Release);
            Ok(Step::Again)
        }
        // The usages and the chain of the frames disagree, and the step is written back.
        (_, Ok(_)) => Ok(Step::Failed(LifecycleError::InvalidState)),
        (_, Err(error)) => Err(errors::of_vm(error)),
    }
}

/// Whether the process holds a frame: whether the quota record of its slot, to which its
/// reference resolves, counts a page committed or loaded. Between two transitions the chain
/// of its frames is empty exactly when it counts none.
fn holds_frames(resolved: Result<Slot, ObjectError>) -> Result<bool, LifecycleError> {
    match resolved {
        Ok(Slot { record, .. }) => {
            let committed = record.usage(QuotaItem::CommittedPages);
            Ok(is_used(committed) || is_used(record.usage(QuotaItem::LoadedPages)))
        }
        Err(error) => Err(errors::of_objects(error)),
    }
}

/// Whether the item counts a usage of either class.
fn is_used(quota: ItemQuota) -> bool {
    quota.ordinary != 0 || quota.control != 0
}

/// Stages the process slot for the end of 6c, and nothing while the process holds a frame.
/// The write-back of the module `vm` takes the item with its own. An error discards it.
fn stage_end(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
    held: bool,
) -> Result<(), LifecycleError> {
    if held {
        return Ok(());
    }
    match buffer.stage(objects, WriteKey::Slot(Pool::Process, slot)) {
        Ok(()) => Ok(()),
        Err(error) => {
            buffer.discard();
            Err(errors::of_objects(error))
        }
    }
}

/// 6d: the release of the ASID of the process, and the end of its address space.
pub(super) fn release_asid(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    asids: &mut Asids,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    let (slot, next) = (process.slot, Phase::Children);
    let plan = release_plan(&slots.spaces, asids, slot)?;
    destruction::advance(objects, &mut slots.records, buffers, slot, next, point)?;
    match asids.release(plan) {
        Ok(()) => {
            slots.spaces[slot as usize] = None;
            Ok(Step::Again)
        }
        Err(error) => Ok(Step::Failed(errors::of_address_space(error))),
    }
}

/// The acknowledgement of a zero plan of 6c: the frame returns to the pool, and the next
/// zero plan follows, or the end of the step. The arguments are those of
/// [`acknowledge`](super::destruction::acknowledge).
pub(super) fn zeroed(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    rows: &mut [vm::Row],
    count: u32,
    pool: TablePool,
    segments: Segments<'_>,
    process: ObjectRef,
) -> Result<Step, LifecycleError> {
    let memory = match memory_of(slots, rows, count, segments, pool, process.slot) {
        Some(memory) => memory,
        None => return Err(LifecycleError::InvalidState),
    };
    let Buffers { buffer, audit } = buffers;
    let (regions, rows, tables) = (memory.regions, memory.rows, memory.tables);
    let (base, bits) = (memory.base, memory.bits);
    // It stages its two items itself.
    let acknowledged = vm::acknowledge(
        objects, regions, rows, tables, base, bits, frames, buffer, audit, process,
    );
    match acknowledged {
        Ok(vm::Step::Frame(plan)) => Ok(Step::Zero(plan)),
        Ok(vm::Step::Again) => Ok(Step::Again),
        // No other operation has a plan in flight in a process that is dying.
        Ok(vm::Step::Write(_) | vm::Step::Done | vm::Step::Failed(_)) => {
            Ok(Step::Failed(LifecycleError::InvalidState))
        }
        Err(error) => Err(errors::of_vm(error)),
    }
}
