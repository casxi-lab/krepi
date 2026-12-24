//! The state after boot, and the copies of the endpoint records and of the
//! reply records for the write set in progress: the reads through them, their
//! writes, their write-back and their discard, and the keys of the slots.
//!
//! Feature: krepi.kernel.ipc
//!
//! A record is read from its copy, if any, and otherwise from its table. The
//! first write of a slot in a write set adds the copy of its record, up to
//! `STAGE` of each table. A write that finds the copies full changes nothing,
//! which no write set within the capacity of a buffer meets. A copy is found
//! by its slot number, so no read or write loops; the write-back and the
//! discard walk the copies.

use super::{
    CallState, Endpoint, EndpointRecord, Ipc, IpcCopies, MESSAGE_WORDS, Places, RECORDS, Reply,
    ReplyRecord, STAGE,
};
use crate::objects::{ObjectRef, Pool, WriteKey};

/// The reference that no object has, since no pool has the number 0.
const NOWHERE: ObjectRef = ObjectRef {
    pool: 0,
    slot: 0,
    generation: 0,
};

/// The fields of an endpoint that `init_endpoint` has not written.
const CLEARED: Endpoint = Endpoint {
    endpoint: NOWHERE,
    bound: NOWHERE,
    first: None,
    last: None,
    receiver: None,
};

/// The fields of the reply record of a new thread: the generation 1 and no
/// call.
const FRESH: Reply = Reply {
    thread: NOWHERE,
    generation: 1,
    call: CallState::None,
    badge: 0,
    message: [0; MESSAGE_WORDS],
    transfer: None,
    receive: None,
    serving: None,
};

/// The record of an endpoint that `init_endpoint` has not written.
const CLEARED_RECORD: EndpointRecord = EndpointRecord { fields: CLEARED };

/// The reply record of a new thread.
const FRESH_RECORD: ReplyRecord = ReplyRecord { fields: FRESH };

/// The places of copies that hold nothing.
const NO_PLACES: Places = Places {
    index: [0; RECORDS],
    slots: [0; STAGE],
    len: 0,
};

impl Ipc {
    /// The state after boot: every endpoint record cleared and every reply
    /// record that of a new thread. The value is larger than a boot stack, so
    /// an image initializes a static with it and never holds it in a frame.
    // Called by the holder of the state of the module, which is planned.
    #[allow(dead_code)]
    pub(crate) const fn new() -> Ipc {
        Ipc {
            endpoints: [CLEARED_RECORD; RECORDS],
            replies: [FRESH_RECORD; RECORDS],
        }
    }
}

impl IpcCopies {
    /// Copies that hold nothing. The value takes more than a quarter of a boot
    /// stack, so an image initializes a static with it.
    // Called by the holder of the write-set buffer, which is planned.
    #[allow(dead_code)]
    pub(crate) const fn new() -> IpcCopies {
        IpcCopies {
            endpoint_places: NO_PLACES,
            endpoints: [CLEARED_RECORD; STAGE],
            reply_places: NO_PLACES,
            replies: [FRESH_RECORD; STAGE],
        }
    }
}

/// The key of a thread slot, which holds the reply record of its thread.
pub(super) fn thread_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Pool::Thread, slot)
}

/// The key of an endpoint slot, which holds the record of its endpoint.
pub(super) fn endpoint_key(slot: u32) -> WriteKey {
    WriteKey::Slot(Pool::Endpoint, slot)
}

/// Whether two references are the same, compared field by field.
pub(super) fn same(a: ObjectRef, b: ObjectRef) -> bool {
    a.pool == b.pool && a.slot == b.slot && a.generation == b.generation
}

/// The index of the copy of slot `slot`, or none.
fn place_of(places: &Places, slot: u32) -> Option<usize> {
    let number = slot as usize;
    if number >= RECORDS {
        return None;
    }
    let place = places.index[number];
    if place == 0 {
        None
    } else {
        Some((place - 1) as usize)
    }
}

/// The index of the copy of slot `slot`, which the first write of the slot
/// adds; none at or beyond the table of records and when the copies are full.
fn place_for(places: &mut Places, slot: u32) -> Option<usize> {
    let number = slot as usize;
    if number >= RECORDS {
        return None;
    }
    let place = places.index[number];
    if place != 0 {
        return Some((place - 1) as usize);
    }
    let len = places.len;
    if len >= STAGE {
        return None;
    }
    places.slots[len] = slot;
    places.index[number] = (len + 1) as u8;
    places.len = len + 1;
    Some(len)
}

/// The fields of the reply record of thread slot `slot`, whatever thread it
/// describes: those of a thread that a queue, a receiver or a served call
/// names by its slot.
pub(super) fn reply_at(ipc: &Ipc, copies: &IpcCopies, slot: u32) -> Reply {
    let number = slot as usize;
    if number >= RECORDS {
        return FRESH;
    }
    match place_of(&copies.reply_places, slot) {
        Some(place) => copies.replies[place].fields,
        None => ipc.replies[number].fields,
    }
}

/// The fields of the reply record of `thread`: those of its slot when they
/// describe `thread`, and otherwise those of a new thread, as for the thread
/// of a slot that was released and occupied again.
pub(super) fn reply_of(ipc: &Ipc, copies: &IpcCopies, thread: ObjectRef) -> Reply {
    let reply = reply_at(ipc, copies, thread.slot);
    if same(reply.thread, thread) {
        reply
    } else {
        Reply { thread, ..FRESH }
    }
}

/// The fields of the record of endpoint slot `slot`, whatever endpoint it
/// describes.
fn endpoint_at(ipc: &Ipc, copies: &IpcCopies, slot: u32) -> Endpoint {
    let number = slot as usize;
    if number >= RECORDS {
        return CLEARED;
    }
    match place_of(&copies.endpoint_places, slot) {
        Some(place) => copies.endpoints[place].fields,
        None => ipc.endpoints[number].fields,
    }
}

/// The fields of the record of `endpoint`: those of its slot when they
/// describe `endpoint`, and otherwise cleared ones.
pub(super) fn endpoint_of(ipc: &Ipc, copies: &IpcCopies, endpoint: ObjectRef) -> Endpoint {
    let fields = endpoint_at(ipc, copies, endpoint.slot);
    if same(fields.endpoint, endpoint) {
        fields
    } else {
        Endpoint {
            endpoint,
            ..CLEARED
        }
    }
}

/// The reply record without the parts of a queued call, in the state `call`:
/// that of a call which has been delivered or has ended.
pub(super) fn without_call(reply: Reply, call: CallState) -> Reply {
    Reply {
        call,
        badge: 0,
        message: [0; MESSAGE_WORDS],
        transfer: None,
        ..reply
    }
}

/// Writes the reply record of the thread that `reply` describes.
pub(super) fn set_reply(copies: &mut IpcCopies, reply: Reply) {
    match place_for(&mut copies.reply_places, reply.thread.slot) {
        Some(place) => copies.replies[place].fields = reply,
        None => {}
    }
}

/// Writes the record of the endpoint that `endpoint` describes.
pub(super) fn set_endpoint(copies: &mut IpcCopies, endpoint: Endpoint) {
    match place_for(&mut copies.endpoint_places, endpoint.endpoint.slot) {
        Some(place) => copies.endpoints[place].fields = endpoint,
        None => {}
    }
}

/// Writes the copies back into `ipc` and empties them.
pub(super) fn commit(copies: &mut IpcCopies, ipc: &mut Ipc) {
    write_endpoints(copies, ipc);
    write_replies(copies, ipc);
    discard(copies);
}

/// Empties the copies without a write.
pub(super) fn discard(copies: &mut IpcCopies) {
    forget(&mut copies.endpoint_places);
    forget(&mut copies.reply_places);
}

/// Writes each copied endpoint record into its table, in the order of the
/// copies.
fn write_endpoints(copies: &IpcCopies, ipc: &mut Ipc) {
    let mut place = 0;
    while place < copies.endpoint_places.len && place < STAGE {
        let slot = copies.endpoint_places.slots[place] as usize;
        if slot < RECORDS {
            ipc.endpoints[slot].fields = copies.endpoints[place].fields;
        }
        place += 1;
    }
}

/// Writes each copied reply record into its table, in the order of the
/// copies.
fn write_replies(copies: &IpcCopies, ipc: &mut Ipc) {
    let mut place = 0;
    while place < copies.reply_places.len && place < STAGE {
        let slot = copies.reply_places.slots[place] as usize;
        if slot < RECORDS {
            ipc.replies[slot].fields = copies.replies[place].fields;
        }
        place += 1;
    }
}

/// Forgets each copy of a table.
fn forget(places: &mut Places) {
    let mut place = 0;
    while place < places.len && place < STAGE {
        let slot = places.slots[place] as usize;
        if slot < RECORDS {
            places.index[slot] = 0;
        }
        place += 1;
    }
    places.len = 0;
}
