//! The deletion of a filled entry: its plan, with the live neighbours of the
//! entry and the release of an object at its last capability; the keys of
//! its write set; and its writes on the copies, with the children of the
//! entry in its place, its slot emptied or retired, the credits and the
//! count.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The entry that deletes takes the object table by `&` and calls
//! `ObjectTable::release` itself, between [`apply`] and [`finish`]; when the
//! deletion releases no object, it names a reference of no pool, which
//! `release` refuses without a change.

use super::entry::{EntryLink, cleared};
use super::lookup::object_pool;
use super::placing::{all_staged, carried, credit, link, write};
use super::reads::{Stored, live_or_none, owner_of};
use super::{
    CapabilityError, Changes, Entry, EntryRef, EntryState, GENERATION_MAX, counts, entry_key,
    is_none, key_or, of_object,
};
use crate::objects::{
    ObjectError, ObjectKind, ObjectOwner, ObjectRef, Pool, QuotaItem, Slot, WriteKey, WriteSet,
};

/// The items of the largest write set of a deletion.
const ITEMS: usize = 10;

/// A reference of no pool, which never resolves: pool numbers start at 1.
const NOWHERE: ObjectRef = ObjectRef {
    pool: 0,
    slot: 0,
    generation: 0,
};

/// The plan of a deletion: the entry, its live neighbours in the derivation
/// tree and what becomes of the count of its object.
#[derive(Clone, Copy)]
pub(super) struct Removal {
    /// The reference of the deleted entry.
    reference: EntryRef,
    /// The previous sibling, or none.
    previous: EntryRef,
    /// The next sibling, or none.
    next: EntryRef,
    /// The first child, or none.
    first: EntryRef,
    /// The last child, or none.
    last: EntryRef,
    /// The nearest live ancestor, or none.
    ancestor: EntryRef,
    /// The kind of the entry.
    kind: ObjectKind,
    /// The object of the entry.
    object: ObjectRef,
    /// The count of the object after the deletion, or none when the deletion
    /// changes no count.
    count: Option<u64>,
    /// The quota item of an object that the deletion releases, or none.
    release: Option<QuotaItem>,
    /// The key of the record that is credited for the released object, or
    /// that of the process of the table without a release.
    owner: WriteKey,
}

/// The process that owns the object, or a reference that never resolves when
/// the kernel domain owns it or it is not live.
pub(super) fn holder(object: Result<Slot, ObjectError>) -> ObjectRef {
    match owner_in(object) {
        Some(ObjectOwner::Process(process)) => process,
        _ => NOWHERE,
    }
}

/// The owner of the object, or none when it is not live.
fn owner_in(object: Result<Slot, ObjectError>) -> Option<ObjectOwner> {
    match object {
        Ok(slot) => owner_of(slot.state),
        Err(_) => None,
    }
}

/// The plan of the deletion of the filled entry `entry` of slot `slot` of
/// the table of process slot `process`, or the error of its checks.
/// `checked` is the nearest live ancestor that the checks gave, `object` the
/// slot of the object, `owner` the slot of the process that owns the object,
/// and `count` the count of the object. A release whose owner is a process
/// that is not live fails with the error of its reference.
pub(super) fn plan(
    stored: Stored<'_>,
    buffer: &WriteSet,
    process: u32,
    slot: u32,
    entry: &Entry,
    checked: Result<EntryRef, CapabilityError>,
    object: Result<Slot, ObjectError>,
    owner: Result<Slot, ObjectError>,
    count: u64,
) -> Result<Removal, CapabilityError> {
    let ancestor = checked?;
    let count = count_after(entry.kind, object, count);
    let release = released_item(entry.kind, count);
    let owner = match release {
        Some(_) => owner_key(object, owner)?,
        None => WriteKey::Slot(Pool::Process, process),
    };
    Ok(Removal {
        reference: EntryRef {
            process,
            epoch: entry.epoch,
            slot: slot as u16,
            generation: entry.generation,
        },
        previous: live_or_none(stored, buffer, entry.previous),
        next: live_or_none(stored, buffer, entry.next),
        first: live_or_none(stored, buffer, entry.first_child),
        last: live_or_none(stored, buffer, entry.last_child),
        ancestor,
        kind: entry.kind,
        object: entry.object,
        count,
        release,
        owner,
    })
}

/// The count of the object of an entry of the kind after its deletion, or
/// none for a reply, which counts for no object, and for an object that is
/// not live.
fn count_after(kind: ObjectKind, object: Result<Slot, ObjectError>, count: u64) -> Option<u64> {
    match kind {
        ObjectKind::Reply => None,
        _ => match object {
            Ok(_) => Some(if count == 0 { 0 } else { count - 1 }),
            Err(_) => None,
        },
    }
}

/// The item of an object of the kind that the count after a deletion
/// releases: an endpoint or a notification at the count 0. The other kinds
/// are released by their own components.
fn released_item(kind: ObjectKind, count: Option<u64>) -> Option<QuotaItem> {
    match count {
        Some(count) => {
            if count == 0 {
                item_of(kind)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The quota item of a kind that is released at its last capability.
fn item_of(kind: ObjectKind) -> Option<QuotaItem> {
    match kind {
        ObjectKind::Endpoint => Some(QuotaItem::Endpoints),
        ObjectKind::Notification => Some(QuotaItem::Notifications),
        _ => None,
    }
}

/// The key of the record of the owner of the object: that of the kernel
/// domain, or the slot of a live process, whose slot is `owner`.
fn owner_key(
    object: Result<Slot, ObjectError>,
    owner: Result<Slot, ObjectError>,
) -> Result<WriteKey, CapabilityError> {
    match owner_in(object) {
        Some(ObjectOwner::Kernel) => Ok(WriteKey::Kernel),
        Some(ObjectOwner::Process(process)) => match owner {
            Ok(_) => Ok(WriteKey::Slot(Pool::Process, process.slot)),
            Err(error) => Err(of_object(error)),
        },
        None => Err(CapabilityError::StaleReference),
    }
}

/// The keys of the write set of a deletion in the table of process slot
/// `process`, in the order of the contract: the entry, its previous and next
/// siblings, its first and last children, its nearest live ancestor, the
/// object slot, the process slot of the table, and, for a release, the counts
/// of the pool and the record of the owner. The process slot of the table
/// also stands for each item that the deletion lacks, and alone for a refused
/// call.
pub(super) fn keys(plan: &Result<Removal, CapabilityError>, process: u32) -> [WriteKey; ITEMS] {
    let record = WriteKey::Slot(Pool::Process, process);
    match plan {
        Ok(plan) => {
            let pool = object_pool(plan.kind);
            let counts = match plan.release {
                Some(_) => WriteKey::Counts(pool),
                None => record,
            };
            [
                entry_key(plan.reference),
                key_or(plan.previous, record),
                key_or(plan.next, record),
                key_or(plan.first, record),
                key_or(plan.last, record),
                key_or(plan.ancestor, record),
                WriteKey::Slot(pool, plan.object.slot),
                record,
                counts,
                plan.owner,
            ]
        }
        Err(_) => [record; ITEMS],
    }
}

/// The writes of a deletion on the copies but for its release and its count,
/// once every key is staged: the credit of one capability slot to the
/// process of the table, the links around the entry, and the entry emptied
/// or retired.
pub(super) fn apply(
    buffer: &mut WriteSet,
    plan: &Result<Removal, CapabilityError>,
    staged: &[Result<(), ObjectError>],
) -> Result<(), CapabilityError> {
    let plan = match plan {
        Ok(plan) => plan,
        Err(error) => return Err(*error),
    };
    all_staged(staged)?;
    let record = WriteKey::Slot(Pool::Process, plan.reference.process);
    credit(buffer, record, QuotaItem::CapabilitySlots)?;
    unlink(buffer, plan)?;
    write(buffer, plan.reference, &deleted(plan.reference))
}

/// Takes an entry out of its sibling chain with its children in its place,
/// in their order: what precedes it, its previous sibling or, as the start
/// of its chain, its nearest live ancestor, then points to its first child,
/// and its last child to what follows it, its next sibling or that ancestor;
/// without children the two sides point to each other.
fn unlink(buffer: &mut WriteSet, plan: &Removal) -> Result<(), CapabilityError> {
    let head = if is_none(plan.first) {
        plan.next
    } else {
        plan.first
    };
    let tail = if is_none(plan.first) {
        plan.previous
    } else {
        plan.last
    };
    if is_none(plan.previous) {
        link(buffer, plan.ancestor, EntryLink::FirstChild, head)?;
    } else {
        link(buffer, plan.previous, EntryLink::Next, head)?;
    }
    link(buffer, plan.first, EntryLink::Previous, plan.previous)?;
    link(buffer, plan.last, EntryLink::Next, plan.next)?;
    if is_none(plan.next) {
        link(buffer, plan.ancestor, EntryLink::LastChild, tail)
    } else {
        link(buffer, plan.next, EntryLink::Previous, tail)
    }
}

/// The entry of a slot after the deletion of the entry of the reference:
/// empty at the next generation, or retired at the largest one, with its
/// epoch.
fn deleted(reference: EntryRef) -> Entry {
    if reference.generation < GENERATION_MAX {
        cleared(EntryState::Empty, reference.generation + 1, reference.epoch)
    } else {
        cleared(EntryState::Retired, reference.generation, reference.epoch)
    }
}

/// The reference and the kind that `ObjectTable::release` takes after
/// [`apply`] gave `applied`: the object that the deletion releases, or a
/// reference of no pool.
pub(super) fn released(
    plan: &Result<Removal, CapabilityError>,
    applied: Result<(), CapabilityError>,
) -> (ObjectRef, ObjectKind) {
    match applied {
        Ok(()) => match plan {
            Ok(plan) => match plan.release {
                Some(_) => (plan.object, plan.kind),
                None => (NOWHERE, plan.kind),
            },
            Err(_) => (NOWHERE, ObjectKind::Endpoint),
        },
        Err(_) => (NOWHERE, ObjectKind::Endpoint),
    }
}

/// The end of a deletion after `applied`, the result of [`apply`], and
/// `released`, that of `ObjectTable::release`: the count of the object and,
/// for a release, the credit of its item, ordinary, to its owner.
pub(super) fn finish(
    buffer: &mut WriteSet,
    changes: &mut Changes,
    plan: &Result<Removal, CapabilityError>,
    applied: Result<(), CapabilityError>,
    released: Result<(), ObjectError>,
) -> Result<(), CapabilityError> {
    applied?;
    let plan = match plan {
        Ok(plan) => plan,
        Err(error) => return Err(*error),
    };
    match plan.count {
        Some(count) => counts::change(changes, object_pool(plan.kind), plan.object.slot, count)?,
        None => {}
    }
    match plan.release {
        Some(item) => {
            carried(released)?;
            credit(buffer, plan.owner, item)
        }
        None => Ok(()),
    }
}
