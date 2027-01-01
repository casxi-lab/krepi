//! The steps of the two long operations, a revocation and the teardown of a
//! table: the plan of each step, which names every entry that the step
//! deletes with its nearest live ancestor and the change of the mark of the
//! target, all before the first write of the step; the change of that mark
//! on the copy; and the results.
//!
//! Feature: krepi.kernel.capabilities
//!
//! A plan holds at most [`REVOKE_BATCH`] deletions in their order. It rests
//! on the entries as they are before the step, so it takes into account what
//! its own earlier deletions change: the first children of an entry whose
//! subtree they removed, and an ancestor that they deleted.

use super::entry::EntryLink;
use super::lookup::{self, is_usable, reference_of};
use super::placing::{carried, remark};
use super::reads::{Ancestors, Stored, ancestors, linked, nearest, own_standing, path, removing};
use super::removal::{self, Deletion};
use super::{
    CapabilityError, EntryRef, Handle, MAX_DEPTH, REVOKE_BATCH, Removal, Removals, RevocationMark,
    RevokeResult, TeardownResult, is_filled, is_none, key_or, same_reference,
};
use crate::objects::{ObjectError, ObjectRef, Pool, WriteKey, WriteSet};

/// The plan of a step.
#[derive(Clone, Copy)]
pub(super) struct Batch {
    /// The deletions in their order; [`Deletion::NONE`] in the places that
    /// need none.
    deletions: [Deletion; REVOKE_BATCH],
    /// The target of the revocation whose mark the step changes, or none.
    target: EntryRef,
    /// The mark of the target after the step.
    mark: RevocationMark,
    /// Whether the step completes the revocation or, in a teardown, leaves
    /// no capability in its slots.
    complete: bool,
}

/// Where a revocation goes on after its first deletions.
#[derive(Clone, Copy)]
struct Descent {
    /// The entry below which the next leaf lies, or none when the subtree is
    /// empty.
    start: EntryRef,
    /// Whether the deletions removed every child of `start`, so that it is
    /// the next leaf itself.
    childless: bool,
}

/// A plan without a deletion and without a change of a mark.
const NOTHING: Batch = Batch {
    deletions: [Deletion::NONE; REVOKE_BATCH],
    target: EntryRef::NONE,
    mark: RevocationMark::Clear,
    complete: true,
};

/// The checks of `revoke` and the plan of its call: a step for a marked
/// target, the pending transition for a target with a child, and nothing for
/// a target without one.
pub(super) fn revoke(
    stored: Stored<'_>,
    buffer: &WriteSet,
    caller: ObjectRef,
    handle: Handle,
) -> Result<Batch, CapabilityError> {
    let mark = lookup::revoke(stored, buffer, caller, handle)?;
    let target = reference_of(caller, handle);
    if removing(mark) {
        return Ok(step(stored, buffer, target));
    }
    if is_none(linked(stored, buffer, target, EntryLink::FirstChild)) {
        return Ok(NOTHING);
    }
    let mut batch = NOTHING;
    batch.target = target;
    batch.mark = RevocationMark::Removing;
    batch.complete = false;
    Ok(batch)
}

/// The check of the progress of `teardown_step` and the plan of its call: a
/// step of the revocation of the lowest of its slots that is the target of
/// one, which leaves the slots to a later call, and otherwise the deletion
/// of every filled entry of the slots.
pub(super) fn teardown(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    next: u64,
) -> Result<Batch, CapabilityError> {
    if next >= stored.slots as u64 {
        return Err(CapabilityError::InvalidSlot);
    }
    let first = next as u32;
    let target = pending_target(stored, buffer, process, first);
    if is_none(target) {
        return Ok(closing(stored, buffer, process, first));
    }
    let mut batch = step(stored, buffer, target);
    batch.complete = false;
    Ok(batch)
}

/// The plan of a step of the revocation of the target: at most
/// [`REVOKE_BATCH`] leaves of its subtree in post-order, children before
/// parents and siblings in the order of their chain, and, when none is left
/// after them, the target without its mark.
fn step(stored: Stored<'_>, buffer: &WriteSet, target: EntryRef) -> Batch {
    let mut batch = NOTHING;
    let mut descent = Descent {
        start: linked(stored, buffer, target, EntryLink::FirstChild),
        childless: false,
    };
    let mut index = 0;
    while index < REVOKE_BATCH {
        if !is_none(descent.start) {
            let reference = leaf(stored, buffer, descent);
            let deletion = Deletion {
                reference,
                ancestor: nearest(&above(stored, buffer, reference)),
            };
            batch.deletions[index] = deletion;
            descent = after(stored, buffer, target, deletion);
        }
        index += 1;
    }
    if is_none(descent.start) {
        batch.target = target;
    } else {
        batch.complete = false;
    }
    batch
}

/// The next leaf of the subtree.
fn leaf(stored: Stored<'_>, buffer: &WriteSet, descent: Descent) -> EntryRef {
    if descent.childless {
        descent.start
    } else {
        lowest(stored, buffer, descent.start)
    }
}

/// The entry without children that the first children lead to from `start`,
/// an entry of the subtree of a target, below which they are at most
/// [`MAX_DEPTH`].
fn lowest(stored: Stored<'_>, buffer: &WriteSet, start: EntryRef) -> EntryRef {
    let mut reference = start;
    let mut depth = 0;
    while depth < MAX_DEPTH {
        let child = linked(stored, buffer, reference, EntryLink::FirstChild);
        if is_none(child) {
            return reference;
        }
        reference = child;
        depth += 1;
    }
    reference
}

/// Where the revocation of the target goes on after the deletion of a leaf,
/// the first of its siblings that is left: below its next sibling, or, for
/// the last sibling, with their nearest live ancestor, which has no child
/// then; and nowhere when that is the target.
fn after(stored: Stored<'_>, buffer: &WriteSet, target: EntryRef, deletion: Deletion) -> Descent {
    let next = linked(stored, buffer, deletion.reference, EntryLink::Next);
    if !is_none(next) {
        return Descent {
            start: next,
            childless: false,
        };
    }
    let start = if same_reference(deletion.ancestor, target) {
        EntryRef::NONE
    } else {
        deletion.ancestor
    };
    Descent {
        start,
        childless: true,
    }
}

/// The live ancestors of the entry of a live reference.
fn above(stored: Stored<'_>, buffer: &WriteSet, reference: EntryRef) -> Ancestors {
    ancestors(stored, buffer, &path(stored, buffer, reference))
}

/// The reference of the entry in the lowest slot of a step of a teardown
/// from the slot `first` that is the target of a pending revocation, a usable
/// entry with the mark, or none.
fn pending_target(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    first: u32,
) -> EntryRef {
    let mut index = 0;
    while index < REVOKE_BATCH {
        let slot = first + index as u32;
        let entry = own_standing(stored, buffer, process, slot);
        if is_usable(entry.state) && removing(entry.revocation) {
            return reference_in(process, slot, entry.generation);
        }
        index += 1;
    }
    EntryRef::NONE
}

/// The plan of a step of a teardown from the slot `first`: the deletion of
/// each filled entry of its slots, in ascending order. The slots beyond the
/// table hold none.
fn closing(stored: Stored<'_>, buffer: &WriteSet, process: ObjectRef, first: u32) -> Batch {
    let mut batch = NOTHING;
    let mut index = 0;
    while index < REVOKE_BATCH {
        let slot = first + index as u32;
        let entry = own_standing(stored, buffer, process, slot);
        if is_filled(entry.state) {
            let reference = reference_in(process, slot, entry.generation);
            let ancestor = left(&above(stored, buffer, reference), &batch.deletions);
            batch.deletions[index] = Deletion {
                reference,
                ancestor,
            };
        }
        index += 1;
    }
    batch
}

/// The reference of the entry of slot `slot` of the table of the process at
/// the generation.
fn reference_in(process: ObjectRef, slot: u32, generation: u64) -> EntryRef {
    EntryRef {
        process: process.slot,
        epoch: process.generation,
        slot: slot as u16,
        generation,
    }
}

/// The nearest of the live ancestors that the deletions leave, or none.
fn left(ancestors: &Ancestors, deletions: &[Deletion; REVOKE_BATCH]) -> EntryRef {
    let mut index = 0;
    while index < MAX_DEPTH {
        if !deletes(deletions, ancestors.live[index]) {
            return ancestors.live[index];
        }
        index += 1;
    }
    EntryRef::NONE
}

/// Whether one of the deletions is that of the entry of the reference.
fn deletes(deletions: &[Deletion; REVOKE_BATCH], reference: EntryRef) -> bool {
    let mut index = 0;
    while index < REVOKE_BATCH {
        if same_reference(deletions[index].reference, reference) {
            return true;
        }
        index += 1;
    }
    false
}

/// The target of the revocation of which a teardown makes a step at `next`, or none.
pub(super) fn resumed(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    next: u64,
) -> EntryRef {
    if next < stored.slots as u64 {
        pending_target(stored, buffer, process, next as u32)
    } else {
        EntryRef::NONE
    }
}

/// What the plan removes, each capability at its place, with `target`, or none for a
/// plan that changes nothing and for a refused call.
pub(super) fn removals(
    stored: Stored<'_>,
    buffer: &WriteSet,
    plan: &Result<Batch, CapabilityError>,
    target: EntryRef,
) -> Removals {
    let batch = match plan {
        Ok(batch) => *batch,
        Err(_) => NOTHING,
    };
    let places = [
        removed(stored, buffer, batch.deletions[0]),
        removed(stored, buffer, batch.deletions[1]),
        removed(stored, buffer, batch.deletions[2]),
        removed(stored, buffer, batch.deletions[3]),
    ];
    let target = if is_none(batch.target) && is_none(batch.deletions[0].reference) {
        EntryRef::NONE
    } else {
        target
    };
    Removals { target, places }
}

/// The capability that the deletion removes, or none for no deletion.
fn removed(stored: Stored<'_>, buffer: &WriteSet, deletion: Deletion) -> Option<Removal> {
    if is_none(deletion.reference) {
        return None;
    }
    let entry = removal::deleting(stored, buffer, &Ok(deletion));
    Some(Removal {
        entry: deletion.reference,
        kind: entry.kind,
        object: entry.object,
        badge: entry.badge,
    })
}

/// A key of the write set of the step, which stands for each item that a
/// place of the plan does not need: the target whose mark changes, the first
/// deleted entry, or the process slot `process`, that of the table of the
/// call, for a step that changes neither and for a refused call.
pub(super) fn key(plan: &Result<Batch, CapabilityError>, process: u32) -> WriteKey {
    let record = WriteKey::Slot(Pool::Process, process);
    match plan {
        Ok(batch) => key_or(batch.target, key_or(batch.deletions[0].reference, record)),
        Err(_) => record,
    }
}

/// The deletion of the place `index` of the plan, or the error of the call
/// or of the deletions before it, which gave `before`.
pub(super) fn deletion(
    plan: &Result<Batch, CapabilityError>,
    index: usize,
    before: Result<(), CapabilityError>,
) -> Result<Deletion, CapabilityError> {
    before?;
    match plan {
        Ok(batch) => Ok(batch.deletions[index]),
        Err(error) => Err(*error),
    }
}

/// The end of a step after `deleted`, the result of its deletions: the mark
/// of the target on its copy, whose key was staged with `staged`. It gives
/// whether the plan completes its operation.
pub(super) fn settle(
    buffer: &mut WriteSet,
    plan: &Result<Batch, CapabilityError>,
    deleted: Result<(), CapabilityError>,
    staged: Result<(), ObjectError>,
) -> Result<bool, CapabilityError> {
    deleted?;
    let batch = match plan {
        Ok(batch) => batch,
        Err(error) => return Err(*error),
    };
    carried(staged)?;
    remark(buffer, batch.target, batch.mark)?;
    Ok(batch.complete)
}

/// The result of `revoke` after its step.
pub(super) fn revoked(
    complete: Result<bool, CapabilityError>,
) -> Result<RevokeResult, CapabilityError> {
    if complete? {
        Ok(RevokeResult::Complete)
    } else {
        Ok(RevokeResult::Again)
    }
}

/// The result of `teardown_step` after its step from the progress `next` of
/// a table of `slots` slots: `next` again when its slots are left to a later
/// step, and otherwise the slot after them or, at the end of the table,
/// completion.
pub(super) fn progress(
    slots: u32,
    next: u64,
    complete: Result<bool, CapabilityError>,
) -> Result<TeardownResult, CapabilityError> {
    if !complete? {
        return Ok(TeardownResult::Next(next));
    }
    let following = next + REVOKE_BATCH as u64;
    if following < slots as u64 {
        Ok(TeardownResult::Next(following))
    } else {
        Ok(TeardownResult::Complete)
    }
}
