//! The words of an entry: the storage that the object table and the copies
//! of a write set hold for an entry of a capability table, read and written
//! as the fields of the contract; the fresh and the cleared entries; and the
//! fields that change alone after an entry was filled, its links, its state
//! and its mark.
//!
//! Feature: krepi.kernel.capabilities
//!
//! Each field has its place in the layout of C: the state, the generation
//! and the epoch take a word each; the kind, the rights and the mark are the
//! three low bytes of the next word; the object reference takes three words,
//! the badge one, and each entry reference four, its process slot, its
//! epoch, its table slot and its generation. Zeroed storage is an empty
//! entry with the epoch 0.

use super::{Entry, EntryRef, EntryState, MAX_DEPTH, RevocationMark, Rights, kind_number};
use crate::objects::{CapabilityEntry, ObjectKind, ObjectRef};

/// The words of an entry.
const WORDS: usize = 92;

/// The word of the state.
const STATE: usize = 0;

/// The word of the generation.
const GENERATION: usize = 1;

/// The word of the epoch.
const EPOCH: usize = 2;

/// The word of the kind in bits 0 to 7, the rights in bits 8 to 15 and the
/// revocation mark in bits 16 to 23.
const TRAITS: usize = 3;

/// The first word of the object reference.
const OBJECT: usize = 4;

/// The word of the badge.
const BADGE: usize = 7;

/// The first word of `moving`.
const MOVING: usize = 8;

/// The first word of the path.
const PATH: usize = 12;

/// The first word of `previous`.
const PREVIOUS: usize = 76;

/// The first word of `next`.
const NEXT: usize = 80;

/// The first word of `first_child`.
const FIRST_CHILD: usize = 84;

/// The first word of `last_child`.
const LAST_CHILD: usize = 88;

/// The words of an entry reference.
const REFERENCE_WORDS: usize = 4;

/// The five references of an entry that change after it was filled.
#[derive(Clone, Copy)]
pub(super) enum EntryLink {
    /// `moving`.
    Moving,
    /// `previous`.
    Previous,
    /// `next`.
    Next,
    /// `first_child`.
    FirstChild,
    /// `last_child`.
    LastChild,
}

/// The state, the generations and the mark of an entry, which decide whether
/// a reference to it is live and marked.
#[derive(Clone, Copy)]
pub(super) struct Standing {
    /// The state.
    pub(super) state: EntryState,
    /// The generation of the slot.
    pub(super) generation: u64,
    /// The epoch.
    pub(super) epoch: u64,
    /// The revocation mark.
    pub(super) revocation: RevocationMark,
}

/// Writes every entry empty at generation 1 with the epoch 0.
pub(super) fn write_fresh(entries: &mut [CapabilityEntry]) {
    let fresh = encode(&cleared(EntryState::Empty, 1, 0));
    let mut index = 0;
    while index < entries.len() {
        entries[index] = fresh;
        index += 1;
    }
}

/// An entry that keeps only its state, its generation and its epoch, the
/// others none or 0, as an empty or retired entry does.
pub(super) fn cleared(state: EntryState, generation: u64, epoch: u64) -> Entry {
    Entry {
        state,
        generation,
        epoch,
        kind: ObjectKind::Process,
        rights: Rights(0),
        revocation: RevocationMark::Clear,
        object: ObjectRef {
            pool: 0,
            slot: 0,
            generation: 0,
        },
        badge: 0,
        moving: EntryRef::NONE,
        path: [EntryRef::NONE; MAX_DEPTH],
        previous: EntryRef::NONE,
        next: EntryRef::NONE,
        first_child: EntryRef::NONE,
        last_child: EntryRef::NONE,
    }
}

/// Makes `reference` the link `link` of the entry of the words, whose other
/// words stay as they are.
pub(super) fn relink(stored: &mut CapabilityEntry, link: EntryLink, reference: EntryRef) {
    put(&mut stored.words, word_of(link), reference);
}

/// The link `link` of the entry of the words.
pub(super) fn link_of(stored: &CapabilityEntry, link: EntryLink) -> EntryRef {
    reference(&stored.words, word_of(link))
}

/// The first word of a link.
fn word_of(link: EntryLink) -> usize {
    match link {
        EntryLink::Moving => MOVING,
        EntryLink::Previous => PREVIOUS,
        EntryLink::Next => NEXT,
        EntryLink::FirstChild => FIRST_CHILD,
        EntryLink::LastChild => LAST_CHILD,
    }
}

/// The path of the entry of the words.
pub(super) fn path_of(stored: &CapabilityEntry) -> [EntryRef; MAX_DEPTH] {
    path(&stored.words)
}

/// Makes `state` the state of the entry of the words, whose other words stay
/// as they are.
pub(super) fn set_state(stored: &mut CapabilityEntry, state: EntryState) {
    stored.words[STATE] = state_number(state) as u64;
}

/// Makes `mark` the revocation mark of the entry of the words, whose kind,
/// rights and other words stay as they are.
pub(super) fn set_mark(stored: &mut CapabilityEntry, mark: RevocationMark) {
    let traits = stored.words[TRAITS] & 0xffff;
    stored.words[TRAITS] = traits | ((mark_number(mark) as u64) << 16);
}

/// The epoch of the entry of the words.
pub(super) fn epoch(stored: &CapabilityEntry) -> u64 {
    stored.words[EPOCH]
}

/// The state, the generations and the mark of the entry of the words.
pub(super) fn standing(stored: &CapabilityEntry) -> Standing {
    Standing {
        state: state_of(stored.words[STATE] as u8),
        generation: stored.words[GENERATION],
        epoch: stored.words[EPOCH],
        revocation: mark_of((stored.words[TRAITS] >> 16) as u8),
    }
}

/// The entry of the words.
pub(super) fn decode(stored: &CapabilityEntry) -> Entry {
    let words = &stored.words;
    Entry {
        state: state_of(words[STATE] as u8),
        generation: words[GENERATION],
        epoch: words[EPOCH],
        kind: kind_of(words[TRAITS] as u8),
        rights: Rights((words[TRAITS] >> 8) as u8),
        revocation: mark_of((words[TRAITS] >> 16) as u8),
        object: ObjectRef {
            pool: words[OBJECT],
            slot: words[OBJECT + 1] as u32,
            generation: words[OBJECT + 2],
        },
        badge: words[BADGE],
        moving: reference(words, MOVING),
        path: path(words),
        previous: reference(words, PREVIOUS),
        next: reference(words, NEXT),
        first_child: reference(words, FIRST_CHILD),
        last_child: reference(words, LAST_CHILD),
    }
}

/// The words of an entry.
pub(super) fn encode(entry: &Entry) -> CapabilityEntry {
    let mut words = [0; WORDS];
    words[STATE] = state_number(entry.state) as u64;
    words[GENERATION] = entry.generation;
    words[EPOCH] = entry.epoch;
    words[TRAITS] = kind_number(entry.kind) as u64
        | ((entry.rights.0 as u64) << 8)
        | ((mark_number(entry.revocation) as u64) << 16);
    words[OBJECT] = entry.object.pool;
    words[OBJECT + 1] = entry.object.slot as u64;
    words[OBJECT + 2] = entry.object.generation;
    words[BADGE] = entry.badge;
    put(&mut words, MOVING, entry.moving);
    put_path(&mut words, &entry.path);
    put(&mut words, PREVIOUS, entry.previous);
    put(&mut words, NEXT, entry.next);
    put(&mut words, FIRST_CHILD, entry.first_child);
    put(&mut words, LAST_CHILD, entry.last_child);
    CapabilityEntry { words }
}

/// The entry reference in the four words from `word` on.
fn reference(words: &[u64; WORDS], word: usize) -> EntryRef {
    EntryRef {
        process: words[word] as u32,
        epoch: words[word + 1],
        slot: words[word + 2] as u16,
        generation: words[word + 3],
    }
}

/// Writes the entry reference into the four words from `word` on.
fn put(words: &mut [u64; WORDS], word: usize, reference: EntryRef) {
    words[word] = reference.process as u64;
    words[word + 1] = reference.epoch;
    words[word + 2] = reference.slot as u64;
    words[word + 3] = reference.generation;
}

/// The path of the words.
fn path(words: &[u64; WORDS]) -> [EntryRef; MAX_DEPTH] {
    let mut path = [EntryRef::NONE; MAX_DEPTH];
    let mut index = 0;
    while index < MAX_DEPTH {
        path[index] = reference(words, PATH + REFERENCE_WORDS * index);
        index += 1;
    }
    path
}

/// Writes the path into the words.
fn put_path(words: &mut [u64; WORDS], path: &[EntryRef; MAX_DEPTH]) {
    let mut index = 0;
    while index < MAX_DEPTH {
        put(words, PATH + REFERENCE_WORDS * index, path[index]);
        index += 1;
    }
}

/// The number of a state in the order of [`EntryState`].
fn state_number(state: EntryState) -> u8 {
    match state {
        EntryState::Empty => 0,
        EntryState::Usable => 1,
        EntryState::ReservedCopy => 2,
        EntryState::ReservedMove => 3,
        EntryState::Retired => 4,
    }
}

/// The state of a number; every number that no state has gives retired,
/// which holds no capability and takes none.
fn state_of(number: u8) -> EntryState {
    match number {
        0 => EntryState::Empty,
        1 => EntryState::Usable,
        2 => EntryState::ReservedCopy,
        3 => EntryState::ReservedMove,
        _ => EntryState::Retired,
    }
}

/// The number of a revocation mark.
fn mark_number(mark: RevocationMark) -> u8 {
    match mark {
        RevocationMark::Clear => 0,
        RevocationMark::Removing => 1,
    }
}

/// The revocation mark of a number; every number but 0 gives removing, under
/// which the entry is refused.
fn mark_of(number: u8) -> RevocationMark {
    match number {
        0 => RevocationMark::Clear,
        _ => RevocationMark::Removing,
    }
}

/// The kind of a number of [`kind_number`]; every number that no kind has
/// gives the VM region, which no capability names.
fn kind_of(number: u8) -> ObjectKind {
    match number {
        0 => ObjectKind::Process,
        1 => ObjectKind::Thread,
        2 => ObjectKind::Endpoint,
        3 => ObjectKind::Reply,
        4 => ObjectKind::Notification,
        6 => ObjectKind::DeviceDirectory,
        7 => ObjectKind::DeviceGrant,
        _ => ObjectKind::VmRegion,
    }
}
