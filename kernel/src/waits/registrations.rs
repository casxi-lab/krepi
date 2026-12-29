//! The wait sets and their copies for the write set in progress: the read and
//! the write of a position, the checks of the entries that change one, the
//! source that a lookup gives, the position that registers a source, the first
//! wait on an object, the entries of a wait, the links of a thread in its
//! registrations, the report of a wait set with its values, the clearing of
//! positions, and the write-back and the discard of the copies.
//!
//! Feature: krepi.kernel.waits
//!
//! A wait set names the thread whose sources it registers, so that of a slot
//! that was released and occupied again reads as one without a registration:
//! the release clears nothing and the creation writes nothing. A wait set is
//! read from its copy, if any, and otherwise from the table. The first write
//! of a slot in a write set adds its copy, up to `STAGE`; a write that finds
//! the copies full, which no write set within the capacity of a buffer meets,
//! and one beyond the table change nothing. A position that a function takes is
//! below `WAIT_SET_SOURCES`. No function here takes the object table: the
//! caller of a write stages the thread slot.

use super::copies::{UNLINKED, same, wait_at, wait_of};
use super::notifications::notification_of;
use super::records::found;
use super::{
    Links, NO_POSITION, Positions, Queue, RECORDS, Registered, Registration, Report, SCANNED,
    STAGE, Source, SourceKind, VALUES, WAIT_SET_SOURCES, Wait, WaitCopies, WaitKind, WaitSet,
    WaitSetCopies, Waits, WaitsError,
};
use crate::capabilities::{CapabilityError, EntryRef, Found, Handle, Rights};
use crate::objects::{ObjectKind, ObjectRef};

/// A free position.
const FREE: Registration = Registration { held: None };

/// A wait set without a registration. Its reference is one that no thread has,
/// since no pool has the number 0.
// The positions are written out: a repeat expression of an `Option` brings
// `Option::clone`, which has no model, into the extraction.
pub(super) const NO_SET: WaitSet = WaitSet {
    thread: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
    positions: [FREE, FREE, FREE, FREE],
};

/// Copies of no wait set.
// `WaitCopies::new` alone uses the value, which an image puts into a static of
// its own: a static here would be a second one, copied from this one.
#[allow(clippy::large_const_arrays)]
pub(super) const NO_SET_COPIES: WaitSetCopies = WaitSetCopies {
    index: [0; RECORDS],
    fields: [NO_SET; STAGE],
    len: 0,
};

/// What the position holds in the wait set when that is the one of `thread`,
/// and none otherwise.
fn held_in(wait_set: &WaitSet, thread: ObjectRef, position: usize) -> Option<Registered> {
    if same(wait_set.thread, thread) {
        wait_set.positions[position].held
    } else {
        None
    }
}

/// What the position of the wait set of `thread` holds as the copies give it:
/// its registration, or none at a free position.
pub(super) fn held_at(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    position: usize,
) -> Option<Registered> {
    let index = thread.slot as usize;
    if index >= RECORDS {
        return None;
    }
    let copy = copies.sets.index[index];
    if copy == 0 {
        held_in(&waits.sets[index], thread, position)
    } else {
        held_in(&copies.sets.fields[(copy - 1) as usize], thread, position)
    }
}

/// Writes the wait set of `thread` with the positions `held` into the copy at
/// `copy`.
fn write_copy(
    copies: &mut WaitSetCopies,
    copy: usize,
    thread: ObjectRef,
    held: [Option<Registered>; WAIT_SET_SOURCES],
) {
    copies.fields[copy].thread = thread;
    copies.fields[copy].positions[0].held = held[0];
    copies.fields[copy].positions[1].held = held[1];
    copies.fields[copy].positions[2].held = held[2];
    copies.fields[copy].positions[3].held = held[3];
}

/// Writes what the position of the wait set of `thread` holds, a registration
/// or none, into the copy of its slot.
pub(super) fn set_held(
    waits: &Waits,
    copies: &mut WaitCopies,
    thread: ObjectRef,
    position: usize,
    registered: Option<Registered>,
) {
    let index = thread.slot as usize;
    if index >= RECORDS {
        return;
    }
    let mut held = [
        held_at(waits, copies, thread, 0),
        held_at(waits, copies, thread, 1),
        held_at(waits, copies, thread, 2),
        held_at(waits, copies, thread, 3),
    ];
    held[position] = registered;
    let copy = copies.sets.index[index];
    let len = copies.sets.len;
    if copy != 0 {
        write_copy(&mut copies.sets, (copy - 1) as usize, thread, held);
    } else if len < STAGE {
        write_copy(&mut copies.sets, len, thread, held);
        copies.sets.index[index] = (len + 1) as u8;
        copies.sets.len = len + 1;
    }
}

/// The index of a position that a caller names, below `WAIT_SET_SOURCES`.
pub(super) fn index_of(position: u64) -> Result<usize, WaitsError> {
    if position < WAIT_SET_SOURCES as u64 {
        Ok(position as usize)
    } else {
        Err(WaitsError::InvalidPosition)
    }
}

/// The kind of the capability of a source and the right that the source needs.
pub(super) fn use_of(kind: SourceKind) -> (ObjectKind, Rights) {
    match kind {
        SourceKind::Notification => (ObjectKind::Notification, Rights::WAIT),
        SourceKind::Endpoint => (ObjectKind::Endpoint, Rights::RECEIVE),
    }
}

/// The source of the kind that a lookup gives, or its error.
pub(super) fn source_of(
    kind: SourceKind,
    looked_up: Result<Found, CapabilityError>,
) -> Result<Source, WaitsError> {
    let found = found(looked_up)?;
    Ok(Source {
        kind,
        object: found.object,
        entry: found.entry,
    })
}

/// The handle of an entry in the table of its process: the slot in the low 16
/// bits and the generation in the high 48.
pub(super) fn handle_of(entry: EntryRef) -> Handle {
    Handle((entry.generation << 16) | entry.slot as u64)
}

/// Whether a position holds a registration.
fn is_taken(held: Option<Registered>) -> bool {
    match held {
        Some(_) => true,
        None => false,
    }
}

/// Whether a position registers the object as a source of either kind.
fn holds(held: Option<Registered>, object: ObjectRef) -> bool {
    match held {
        Some(registered) => same(registered.source.object, object),
        None => false,
    }
}

/// Whether a position of the wait set of `thread` other than `own` registers
/// the object.
fn is_elsewhere(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    own: usize,
    object: ObjectRef,
) -> bool {
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        if position != own && holds(held_at(waits, copies, thread, position), object) {
            return true;
        }
        position += 1;
    }
    false
}

/// The checks of `wait_set_add` after that of the position, in their order.
pub(super) fn check_add(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    position: usize,
    object: ObjectRef,
) -> Result<(), WaitsError> {
    if is_elsewhere(waits, copies, thread, position, object) {
        return Err(WaitsError::DuplicateSource);
    }
    if is_taken(held_at(waits, copies, thread, position)) {
        Err(WaitsError::PositionOccupied)
    } else {
        Ok(())
    }
}

/// The check of `wait_set_remove` after that of the position.
pub(super) fn check_taken(held: Option<Registered>) -> Result<(), WaitsError> {
    if is_taken(held) {
        Ok(())
    } else {
        Err(WaitsError::PositionEmpty)
    }
}

/// The check of `wait_set_wait`: the wait set of `thread` holds a registration.
pub(super) fn check_any(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
) -> Result<(), WaitsError> {
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        if is_taken(held_at(waits, copies, thread, position)) {
            return Ok(());
        }
        position += 1;
    }
    Err(WaitsError::EmptyWaitSet)
}

/// The object of the source that a position holds when it is of the kind, and
/// none otherwise.
fn source_in(held: Option<Registered>, kind: SourceKind) -> Option<ObjectRef> {
    match held {
        Some(registered) => match (registered.source.kind, kind) {
            (SourceKind::Notification, SourceKind::Notification) => Some(registered.source.object),
            (SourceKind::Endpoint, SourceKind::Endpoint) => Some(registered.source.object),
            _ => None,
        },
        None => None,
    }
}

/// Whether a position registers the object as a source of the kind.
fn registers(held: Option<Registered>, kind: SourceKind, object: ObjectRef) -> bool {
    match source_in(held, kind) {
        Some(source) => same(source, object),
        None => false,
    }
}

/// The first position of the wait set of `thread` that registers the object as
/// a source of the kind, or none.
fn position_of(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    kind: SourceKind,
    object: ObjectRef,
) -> Option<usize> {
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        if registers(held_at(waits, copies, thread, position), kind, object) {
            return Some(position);
        }
        position += 1;
    }
    None
}

/// The position at which the thread of the wait `wait` registers the object as
/// a source of the kind while it waits on its wait set, and none otherwise.
pub(super) fn waits_on(
    waits: &Waits,
    copies: &WaitCopies,
    wait: Wait,
    kind: SourceKind,
    object: ObjectRef,
) -> Option<usize> {
    match wait.kind {
        WaitKind::WaitSet => position_of(waits, copies, wait.thread, kind, object),
        _ => None,
    }
}

/// The endpoint that the position of the wait set of `thread` registers, none
/// for a free position and for a notification.
pub(super) fn endpoint_at(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    position: usize,
) -> Option<ObjectRef> {
    source_in(
        held_at(waits, copies, thread, position),
        SourceKind::Endpoint,
    )
}

/// The wait of the first thread of the waiter queue of the notification, with
/// the position of a wait set that registers it; none for an empty queue.
pub(super) fn first_waiter(
    waits: &Waits,
    copies: &WaitCopies,
    object: ObjectRef,
) -> Option<(Wait, Option<usize>)> {
    match notification_of(waits, copies, object).waiters.first {
        Some(slot) => {
            let wait = wait_at(waits, copies, slot);
            let position = waits_on(waits, copies, wait, SourceKind::Notification, object);
            Some((wait, position))
        }
        None => None,
    }
}

/// The wait of `thread` on its wait set with the position that registers the
/// endpoint, or none.
pub(super) fn bound_waiter(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    endpoint: ObjectRef,
) -> Option<(Wait, Option<usize>)> {
    let wait = wait_of(waits, copies, thread);
    match waits_on(waits, copies, wait, SourceKind::Endpoint, endpoint) {
        Some(position) => Some((wait, Some(position))),
        None => None,
    }
}

/// The entry of the source at the position of the wait set of the thread of
/// `wait` when it waits on its wait set, and none otherwise.
fn entry_at(waits: &Waits, copies: &WaitCopies, wait: Wait, position: usize) -> Option<EntryRef> {
    match (wait.kind, held_at(waits, copies, wait.thread, position)) {
        (WaitKind::WaitSet, Some(registered)) => Some(registered.source.entry),
        _ => None,
    }
}

/// The entries through which the thread of `wait` waits: those of its record,
/// then those of its registrations by position; none without a pending wait.
pub(super) fn entries_of(
    waits: &Waits,
    copies: &WaitCopies,
    wait: Wait,
) -> [Option<EntryRef>; SCANNED] {
    let own = match wait.kind {
        WaitKind::None => [None, None],
        _ => wait.entries,
    };
    [
        own[0],
        own[1],
        entry_at(waits, copies, wait, 0),
        entry_at(waits, copies, wait, 1),
        entry_at(waits, copies, wait, 2),
        entry_at(waits, copies, wait, 3),
    ]
}

/// The waiter queue of the source at the position of the wait set of `thread`,
/// none for a free position and for an endpoint, which has no such queue.
pub(super) fn queue_at(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    position: usize,
) -> Option<Queue> {
    let held = held_at(waits, copies, thread, position);
    match source_in(held, SourceKind::Notification) {
        Some(object) => Some(Queue::Waiters(object)),
        None => None,
    }
}

/// The links of a registration, those of no queue at a free position.
fn links_in(held: Option<Registered>) -> Links {
    match held {
        Some(registered) => registered.links,
        None => UNLINKED,
    }
}

/// The registration with the links, none at a free position.
fn with_links(held: Option<Registered>, links: Links) -> Option<Registered> {
    match held {
        Some(registered) => Some(Registered {
            links,
            ..registered
        }),
        None => None,
    }
}

/// The links of `thread` in its registration of the notification `object`,
/// those of no queue when no position registers it.
pub(super) fn links_of(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    object: ObjectRef,
) -> Links {
    match position_of(waits, copies, thread, SourceKind::Notification, object) {
        Some(position) => links_in(held_at(waits, copies, thread, position)),
        None => UNLINKED,
    }
}

/// Writes the links that `links_of` gives; nothing when no position registers
/// the notification.
pub(super) fn set_links(
    waits: &Waits,
    copies: &mut WaitCopies,
    thread: ObjectRef,
    object: ObjectRef,
    links: Links,
) {
    match position_of(waits, copies, thread, SourceKind::Notification, object) {
        Some(position) => {
            let held = with_links(held_at(waits, copies, thread, position), links);
            set_held(waits, copies, thread, position, held);
        }
        None => {}
    }
}

/// Clears the positions of the wait set of `thread`.
pub(super) fn clear(
    waits: &Waits,
    copies: &mut WaitCopies,
    thread: ObjectRef,
    positions: Positions,
) {
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        if positions[position] {
            set_held(waits, copies, thread, position, None);
        }
        position += 1;
    }
}

/// The set of the position alone.
pub(super) fn single(position: usize) -> Positions {
    let mut positions = NO_POSITION;
    positions[position] = true;
    positions
}

/// Whether a report has a position that holds `held` as removed: a registration
/// that the event removes.
fn is_removed(held: Option<Registered>, removed: bool) -> bool {
    match held {
        Some(_) => removed,
        None => false,
    }
}

/// Whether a position holds an endpoint on which a call is queued, as `queued`
/// gives it, which is not read at another position.
pub(super) fn is_called(held: Option<Registered>, queued: bool) -> bool {
    match source_in(held, SourceKind::Endpoint) {
        Some(_) => queued,
        None => false,
    }
}

/// Whether a position holds a notification whose word is not 0.
fn is_signalled(waits: &Waits, copies: &WaitCopies, held: Option<Registered>) -> bool {
    match source_in(held, SourceKind::Notification) {
        Some(object) => notification_of(waits, copies, object).word != 0,
        None => false,
    }
}

/// Whether a report has a position that holds `held` as ready: a registration
/// that it does not have as removed, and either one of the ready positions that
/// the event gives or a notification whose word is not 0.
pub(super) fn is_ready(
    waits: &Waits,
    copies: &WaitCopies,
    held: Option<Registered>,
    ready: bool,
    removed: bool,
) -> bool {
    match held {
        Some(_) => {
            if removed {
                false
            } else if ready {
                true
            } else {
                is_signalled(waits, copies, held)
            }
        }
        None => false,
    }
}

/// The report of the wait set of `thread` for an event that makes the positions
/// `ready` ready and removes the positions `removed`: of its registered
/// positions, those of `removed` as removed, and as ready those of `ready` and
/// every other notification whose word is not 0.
pub(super) fn report_of(
    waits: &Waits,
    copies: &WaitCopies,
    thread: ObjectRef,
    ready: Positions,
    removed: Positions,
) -> Report {
    let mut report = Report {
        ready: NO_POSITION,
        removed: NO_POSITION,
    };
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        let held = held_at(waits, copies, thread, position);
        let (event, gone) = (ready[position], removed[position]);
        report.ready[position] = is_ready(waits, copies, held, event, gone);
        report.removed[position] = is_removed(held, gone);
        position += 1;
    }
    report
}

/// Whether the set holds a position.
pub(super) fn holds_any(positions: Positions) -> bool {
    positions[0] || positions[1] || positions[2] || positions[3]
}

/// Whether a report names no position.
pub(super) fn is_empty(report: Report) -> bool {
    !holds_any(report.ready) && !holds_any(report.removed)
}

/// The bit `value` of a position that is in a set, and 0 otherwise.
fn bit(contained: bool, value: u64) -> u64 {
    if contained { value } else { 0 }
}

/// A set of positions as a number, whose bit $i$ is the position $i$.
fn mask(positions: Positions) -> u64 {
    bit(positions[0], 1) | bit(positions[1], 2) | bit(positions[2], 4) | bit(positions[3], 8)
}

/// The values of a report, until the ABI inventory has the operation (planned)
/// and its encoding: the ready set, the removed set and 0 for each unused one.
pub(super) fn values_of(report: Report) -> [u64; VALUES] {
    [mask(report.ready), mask(report.removed), 0, 0, 0]
}

/// Writes each copied wait set into the table, in the order of the copies.
pub(super) fn write_back(copies: &WaitSetCopies, sets: &mut [WaitSet; RECORDS]) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let index = copies.fields[position].thread.slot as usize;
        if index < RECORDS {
            sets[index].thread = copies.fields[position].thread;
            sets[index].positions[0].held = copies.fields[position].positions[0].held;
            sets[index].positions[1].held = copies.fields[position].positions[1].held;
            sets[index].positions[2].held = copies.fields[position].positions[2].held;
            sets[index].positions[3].held = copies.fields[position].positions[3].held;
        }
        position += 1;
    }
}

/// Forgets the copy of each copied wait set.
pub(super) fn forget(copies: &mut WaitSetCopies) {
    let mut position = 0;
    while position < copies.len && position < STAGE {
        let index = copies.fields[position].thread.slot as usize;
        if index < RECORDS {
            copies.index[index] = 0;
        }
        position += 1;
    }
    copies.len = 0;
}
