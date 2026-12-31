//! The first write set of a commit before its two slots were occupied by
//! `root::occupy` and the VM head of the child was staged before its
//! capabilities: the code of krepi commit 9b6241c at the lines below, copied
//! verbatim with the suffix `_old` added to each name and to each call of a
//! copied item, for the differential tests.
//!
//! - `kernel/src/creation/commit.rs:433-494`: `create`;
//! - `kernel/src/creation/commit.rs:496-512`: `occupied`.
//!
//! Feature: krepi.kernel.creation

use super::*;

/// The first write set of a commit on the copies, at most 26 items: the process
/// and its thread in the slots that the checks chose, of the process `caller`; the
/// shares and the charges; the capabilities of the caller to the two; and those of
/// the child, in its fixed slots and by the grants. It gives the process, the thread
/// and the handles of the caller to the two. The process of the thread and the
/// cursor belong to the items of the thread slot and of the process slot of the
/// caller, and the commit writes them after the write-back. The empty VM head of the
/// child has an item of its own and is written then too.
pub(in crate::creation) fn create_old(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    checked: &Checked,
) -> Result<(ObjectRef, ObjectRef, [Handle; 2]), CreationError> {
    let request = checked.request;
    let number = first_pool;
    let pool = Pool::Process;
    let process = occupied_old(objects, buffer, pool, number, checked.process, caller)?;
    let number = number + 1;
    let pool = Pool::Thread;
    let thread = occupied_old(objects, buffer, pool, number, checked.thread, caller)?;
    let creator = WriteKey::Slot(Pool::Process, caller.slot);
    let child = WriteKey::Slot(Pool::Process, process.slot);
    plans::stage(objects, buffer, creator)?;
    share(buffer, creator, child, request.shares, checked.pages)?;
    let (kind, slot) = (ObjectKind::Process, request.process_slot);
    let rights = PROCESS_RIGHTS;
    let placed = capabilities.install(objects, buffer, caller, slot, kind, process, rights, 0);
    let own = placed_at(placed)?;
    let (kind, slot) = (ObjectKind::Thread, request.thread_slot);
    let rights = THREAD_RIGHTS;
    let placed = capabilities.install(objects, buffer, caller, slot, kind, thread, rights, 0);
    let other = placed_at(placed)?;
    let (rights, slot) = (request.process_mask, PROCESS_SLOT);
    give(
        objects,
        capabilities,
        buffer,
        caller,
        own,
        rights,
        process,
        slot,
    )?;
    let (rights, slot) = (request.thread_mask, THREAD_SLOT);
    give(
        objects,
        capabilities,
        buffer,
        caller,
        other,
        rights,
        process,
        slot,
    )?;
    let grants = checked.grants;
    give_grants(objects, capabilities, buffer, caller, grants, process)?;
    plans::stage(objects, buffer, vm::head_key(process.slot))?;
    Ok((process, thread, [own, other]))
}

/// Occupies the slot of the pool, whose number is `number`, for the process
/// `owner`, and gives the reference of the new object.
fn occupied_old(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    pool: Pool,
    number: u64,
    slot: u32,
    owner: ObjectRef,
) -> Result<ObjectRef, CreationError> {
    plans::stage(objects, buffer, WriteKey::Slot(pool, slot))?;
    plans::stage(objects, buffer, WriteKey::Counts(pool))?;
    match objects.occupy(buffer, number, slot, ObjectOwner::Process(owner)) {
        Ok(reference) => Ok(reference),
        Err(error) => Err(CreationError::Object(error)),
    }
}
