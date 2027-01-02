//! The reads of the entries and of the object slots: the entry of a slot as
//! its process sees it, the entry that a reference names, with its links and
//! its live ancestors, whether it lies in the subtree of a target, the number of
//! the filled entries, and the slot of an object, from the table or, for a write
//! entry, through the copies of its write set.
//!
//! Feature: krepi.kernel.capabilities
//!
//! A function that takes the buffer reads an item from its copy when the
//! buffer holds one, and from the table otherwise. A slot beyond the tables
//! holds no entry: its process sees it as retired, and no reference to it is
//! live.

use super::entry::{EntryLink, Standing, cleared, decode, epoch, link_of, path_of, standing};
use super::lookup::object_pool;
use super::{
    Entry, EntryRef, EntryState, MAX_DEPTH, RevocationMark, is_filled, is_none, same_reference,
};
use crate::objects::{
    CapabilityEntry, ObjectError, ObjectKind, ObjectOwner, ObjectRef, Slot, SlotState, WriteSet,
};

/// The entries of the object table with the number of slots of a table,
/// which the functions that hold the branches take in place of the object
/// table.
#[derive(Clone, Copy)]
pub(super) struct Stored<'b> {
    /// The entries, `slots` for each process slot in their order.
    entries: &'b [CapabilityEntry],
    /// The slots of a table.
    pub(super) slots: u32,
}

/// The live ancestors of an entry.
#[derive(Clone, Copy)]
pub(super) struct Ancestors {
    /// The live references of the path, nearest first, then none.
    pub(super) live: [EntryRef; MAX_DEPTH],
    /// Their number.
    pub(super) len: usize,
    /// Whether one of them is marked for revocation.
    pub(super) marked: bool,
}

/// The entries of the object table with the number of slots of a table.
pub(super) fn stored(entries: &[CapabilityEntry], slots: u32) -> Stored<'_> {
    Stored { entries, slots }
}

/// The index of slot `slot` of the table of process slot `process`, or none
/// beyond the tables.
fn index_of(stored: Stored<'_>, process: u32, slot: u32) -> Option<usize> {
    if slot >= stored.slots {
        return None;
    }
    let index = process as usize * stored.slots as usize + slot as usize;
    if index < stored.entries.len() {
        Some(index)
    } else {
        None
    }
}

/// The entry of slot `slot` of the table of the process, as the process sees
/// it, in the table.
pub(super) fn own(stored: Stored<'_>, process: ObjectRef, slot: u32) -> Entry {
    match index_of(stored, process.slot, slot) {
        Some(index) => as_seen(&stored.entries[index], process),
        None => cleared(EntryState::Retired, 0, process.generation),
    }
}

/// The entry of slot `slot` of the table of the process, as the process sees
/// it, through the copies.
pub(super) fn own_copy(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u32,
) -> Entry {
    match buffer.entry(process.slot, slot) {
        Some(copy) => as_seen(&copy, process),
        None => own(stored, process, slot),
    }
}

/// The entry of the words as the process sees it: the entry when its epoch
/// is the generation of the process, and otherwise, for an entry of an
/// earlier process or of none, empty at generation 1.
fn as_seen(entry: &CapabilityEntry, process: ObjectRef) -> Entry {
    if epoch(entry) == process.generation {
        decode(entry)
    } else {
        cleared(EntryState::Empty, 1, process.generation)
    }
}

/// The state, the generations and the mark of the entry of slot `slot` of
/// the table of the process, as the process sees it, through the copies.
pub(super) fn own_standing(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: ObjectRef,
    slot: u32,
) -> Standing {
    match standing_copy(stored, buffer, process.slot, slot) {
        Some(entry) => {
            if entry.epoch == process.generation {
                entry
            } else {
                clear(EntryState::Empty, 1, process)
            }
        }
        None => clear(EntryState::Retired, 0, process),
    }
}

/// The state and the generation as those of an entry of the process without
/// a mark.
fn clear(state: EntryState, generation: u64, process: ObjectRef) -> Standing {
    Standing {
        state,
        generation,
        epoch: process.generation,
        revocation: RevocationMark::Clear,
    }
}

/// The state, the generations and the mark of the entry of slot `slot` of
/// the table of process slot `process`, in the table.
fn standing_of(stored: Stored<'_>, process: u32, slot: u32) -> Option<Standing> {
    match index_of(stored, process, slot) {
        Some(index) => Some(standing(&stored.entries[index])),
        None => None,
    }
}

/// The state, the generations and the mark of the entry of slot `slot` of
/// the table of process slot `process`, through the copies.
fn standing_copy(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: u32,
    slot: u32,
) -> Option<Standing> {
    match buffer.entry(process, slot) {
        Some(copy) => Some(standing(&copy)),
        None => standing_of(stored, process, slot),
    }
}

/// Whether the reference is live: not none, and the entry of its slot filled
/// with both of its generations.
fn is_live(reference: EntryRef, entry: Option<Standing>) -> bool {
    match entry {
        Some(entry) => {
            !is_none(reference)
                && is_filled(entry.state)
                && entry.epoch == reference.epoch
                && entry.generation == reference.generation
        }
        None => false,
    }
}

/// Whether the entry of the slot of a reference is marked for revocation.
fn is_marked(entry: Option<Standing>) -> bool {
    match entry {
        Some(entry) => removing(entry.revocation),
        None => false,
    }
}

/// Whether the mark is set.
pub(super) fn removing(mark: RevocationMark) -> bool {
    match mark {
        RevocationMark::Removing => true,
        RevocationMark::Clear => false,
    }
}

/// The state, the generations and the mark of the entry of the slot that a
/// reference names, through the copies.
fn named_standing(stored: Stored<'_>, buffer: &WriteSet, reference: EntryRef) -> Option<Standing> {
    standing_copy(stored, buffer, reference.process, reference.slot as u32)
}

/// The reference when it is live through the copies, and none otherwise.
pub(super) fn live_or_none(stored: Stored<'_>, buffer: &WriteSet, reference: EntryRef) -> EntryRef {
    if is_live(reference, named_standing(stored, buffer, reference)) {
        reference
    } else {
        EntryRef::NONE
    }
}

/// The state of the entry of the reference through the copies, or empty when
/// the reference is not live.
pub(super) fn state_of(stored: Stored<'_>, buffer: &WriteSet, reference: EntryRef) -> EntryState {
    match named_standing(stored, buffer, reference) {
        Some(entry) => {
            if is_live(reference, Some(entry)) {
                entry.state
            } else {
                EntryState::Empty
            }
        }
        None => EntryState::Empty,
    }
}

/// The entry of a live reference through the copies, or a retired one for
/// none.
pub(super) fn named_copy(stored: Stored<'_>, buffer: &WriteSet, reference: EntryRef) -> Entry {
    if is_none(reference) {
        return cleared(EntryState::Retired, 0, 0);
    }
    match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => decode(&copy),
        None => match index_of(stored, reference.process, reference.slot as u32) {
            Some(index) => decode(&stored.entries[index]),
            None => cleared(EntryState::Retired, 0, 0),
        },
    }
}

/// The live entry that the link `link` of the entry of a live reference
/// names through the copies, or none; none also for none.
pub(super) fn linked(
    stored: Stored<'_>,
    buffer: &WriteSet,
    reference: EntryRef,
    link: EntryLink,
) -> EntryRef {
    if is_none(reference) {
        return EntryRef::NONE;
    }
    let other = match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => link_of(&copy, link),
        None => match index_of(stored, reference.process, reference.slot as u32) {
            Some(index) => link_of(&stored.entries[index], link),
            None => EntryRef::NONE,
        },
    };
    live_or_none(stored, buffer, other)
}

/// The path of the entry of a live reference through the copies.
pub(super) fn path(
    stored: Stored<'_>,
    buffer: &WriteSet,
    reference: EntryRef,
) -> [EntryRef; MAX_DEPTH] {
    match buffer.entry(reference.process, reference.slot as u32) {
        Some(copy) => path_of(&copy),
        None => match index_of(stored, reference.process, reference.slot as u32) {
            Some(index) => path_of(&stored.entries[index]),
            None => [EntryRef::NONE; MAX_DEPTH],
        },
    }
}

/// Whether a live reference of the path names an entry of the table that is
/// marked for revocation.
pub(super) fn marked(stored: Stored<'_>, path: &[EntryRef; MAX_DEPTH]) -> bool {
    let mut index = 0;
    while index < MAX_DEPTH {
        let entry = standing_of(stored, path[index].process, path[index].slot as u32);
        if is_live(path[index], entry) && is_marked(entry) {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether the reference `entry` is live in the table and `target`, which is
/// not none, is among the references of its path.
pub(super) fn in_subtree(stored: Stored<'_>, target: EntryRef, entry: EntryRef) -> bool {
    match index_of(stored, entry.process, entry.slot as u32) {
        Some(index) => {
            !is_none(target)
                && is_live(entry, Some(standing(&stored.entries[index])))
                && holds(&path_of(&stored.entries[index]), target)
        }
        None => false,
    }
}

/// Whether the path holds the reference.
fn holds(path: &[EntryRef; MAX_DEPTH], reference: EntryRef) -> bool {
    let mut index = 0;
    while index < MAX_DEPTH {
        if same_reference(path[index], reference) {
            return true;
        }
        index += 1;
    }
    false
}

/// The number of the filled entries.
pub(super) fn filled(entries: &[CapabilityEntry]) -> u64 {
    let mut count = 0;
    let mut index = 0;
    while index < entries.len() {
        if is_filled(standing(&entries[index]).state) {
            count += 1;
        }
        index += 1;
    }
    count
}

/// The live ancestors that the references of the path name through the
/// copies.
pub(super) fn ancestors(
    stored: Stored<'_>,
    buffer: &WriteSet,
    path: &[EntryRef; MAX_DEPTH],
) -> Ancestors {
    let mut found = Ancestors {
        live: [EntryRef::NONE; MAX_DEPTH],
        len: 0,
        marked: false,
    };
    let mut index = 0;
    while index < MAX_DEPTH {
        let entry = named_standing(stored, buffer, path[index]);
        if is_live(path[index], entry) {
            found.live[found.len] = path[index];
            found.len += 1;
            if is_marked(entry) {
                found.marked = true;
            }
        }
        index += 1;
    }
    found
}

/// The nearest live ancestor, or none.
pub(super) fn nearest(ancestors: &Ancestors) -> EntryRef {
    ancestors.live[0]
}

/// The slot of the object of a reference of the kind through the copies, or
/// the error of its resolution. `resolved` is the resolution of the reference
/// in the table, whose pool number no write set changes; a slot whose copy
/// the buffer holds, such as that of an object that the same write set
/// allocates, is live as its copy is.
pub(super) fn object(
    resolved: Result<Slot, ObjectError>,
    buffer: &WriteSet,
    reference: ObjectRef,
    kind: ObjectKind,
) -> Result<Slot, ObjectError> {
    if is_wrong_pool(resolved) {
        return resolved;
    }
    match buffer.slot(object_pool(kind), reference.slot) {
        Some(copy) => {
            if is_allocated(copy.state) && copy.generation == reference.generation {
                Ok(copy)
            } else {
                Err(ObjectError::StaleReference)
            }
        }
        None => resolved,
    }
}

/// Whether the resolution refused the pool of the reference.
fn is_wrong_pool(resolved: Result<Slot, ObjectError>) -> bool {
    match resolved {
        Ok(_) => false,
        Err(error) => is_pool_error(error),
    }
}

/// Whether the error is that of a reference of another pool.
pub(super) fn is_pool_error(error: ObjectError) -> bool {
    match error {
        ObjectError::WrongPool => true,
        _ => false,
    }
}

/// Whether a slot of the state holds an object.
fn is_allocated(state: SlotState) -> bool {
    match owner_of(state) {
        Some(_) => true,
        None => false,
    }
}

/// The owner of the object of a slot of the state, or none.
pub(super) fn owner_of(state: SlotState) -> Option<ObjectOwner> {
    match state {
        SlotState::Allocated(owner) => Some(owner),
        _ => None,
    }
}
