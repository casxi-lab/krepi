//! The capability table of each process: the handles that name its slots
//! with their generations; the rights of each kind of capability and the
//! lookup of a handle; the derivation links between capabilities, through
//! every table; installation, derivation and copy with badges and the bound
//! of depth; `close`, which leaves the descendants of a capability in its
//! place; `revoke`, which withdraws them in two phases, a pending transition
//! and steps; the reservation, the commit and the abort of a transfer; the
//! teardown of the table of a process in steps; and the count of the
//! capabilities of each object, with the release of an endpoint or a
//! notification at its last one.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The rules are those of the component's contract,
//! `docs/domains/objects-capabilities/capabilities/contract.md`. The module
//! is in layer 4 of the module order of the core: it refers to the module
//! `objects`, for the references, the resolution of objects, the quota
//! records and the write sets, and to no module of its own layer or above.
//! Every entry makes all its checks before its first write and returns one
//! error of [`CapabilityError`], the first of its order, and nothing else.
//!
//! The entries of the tables are the storage that the boot carves for them.
//! `Tables::new` writes it before the object table takes it, and from then
//! on the object table holds the entries as words, which this module alone
//! gives a meaning. [`Tables`] itself holds the number of slots of a table
//! and the counts that the write set in progress changes. Every entry but
//! `Tables::new` takes the object table by `&`, the table on whose entries
//! `Tables::new` made these tables, as the last commit left it. The read
//! entries, `lookup`, `count`, `filled` and `in_subtree`, read the object table alone.
//! The checks of a reservation made apart, `check_source`, `check_depth` and
//! `check_slot`, take the buffer by `&` and read through its copies. A write
//! entry also takes the write-set buffer of the executing CPU by `&mut`, reads
//! every item through the copies that the buffer holds, so it sees the
//! changes of the write set in progress, stages the items that it changes
//! and changes their copies. `revoke_removals` and `teardown_removals`, which
//! say what the next step removes, take the buffer as those checks do.
//!
//! What a composer of a write entry does, in this order:
//!
//! 1. It calls the entries of its operation with one buffer. An entry that
//!    is refused or has nothing to change, a `revoke` of an unmarked
//!    capability without children, an `abort` of a reservation that is gone
//!    or a `teardown_step` over empty slots, changes no copy and no count,
//!    but it may leave a key in the buffer with the copy of its item as it is.
//! 2. When every entry has succeeded, it commits the buffer with
//!    `WriteSet::commit` and then, with nothing between them that can fail,
//!    calls [`Tables::write_counts`], which writes the changed counts in
//!    place through `ObjectTable::set_capability_count`. The commit clears
//!    the count of a slot that it writes back unallocated and changes no
//!    other count.
//! 3. When an entry has failed, or the commit fails at a fault-injection
//!    point, it discards the buffer and calls [`Tables::drop_counts`].
//!
//! The state of the component, as the contract's state fields classify it:
//!
//! - The `state`, `generation`, `epoch`, `kind`, `rights`, `object`, `badge`
//!   and `moving` of each entry are per-process. Their owner is the token of
//!   the process of the table; an operation that changes the entry through a
//!   capability of another process, a transfer, a step of a revocation or of
//!   a teardown, or a close that splices it, holds that token too. With one
//!   CPU the executing CPU holds every token. The release of the tokens after
//!   the write-back of the write set is their linearization point and
//!   publishes them.
//! - The derivation links of each entry, `path`, `previous`, `next`,
//!   `first_child` and `last_child`, are per-process with the same owner,
//!   linearization point and publication. The path is an array of
//!   [`MAX_DEPTH`] references, so a lookup reads at most 17 entries, its own
//!   and those of the ancestors, which can lie in the tables of other
//!   processes and whose tokens it holds as well.
//! - The revocation mark of each entry is per-process with its entry. Its 8
//!   bits are clear or removing, and with the subtree of the entry they are
//!   the whole progress of its revocation: no other field holds any. The
//!   pending transition and every step of the revocation hold the token of
//!   the process of the table.
//! - The count of capabilities of each object is shared. It is a field of
//!   the slot of the object in the object table, a process slot or a slot of
//!   another pool, and this module reads and writes it in place through the
//!   accessors of the module `objects` alone, after the write-back and at no
//!   point that can fail. Its owner is the token of the pool of the object;
//!   with one CPU the executing CPU holds it, so the count needs neither an
//!   atomic nor a lock. The release of the token after the write-back is its
//!   linearization point and publishes it.
//!
//! The changed counts that [`Tables`] keeps between an entry and
//! [`Tables::write_counts`] belong to the write set in progress, as the
//! copies of the buffer do: they are the state of the CPU whose buffer holds
//! that write set, and there are none between two write sets.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path
//! (`docs/domains/objects-capabilities/capabilities/proof.md`). The entries
//! are defined in this file at the paths of the roots of the target; the
//! submodules hold their bodies. A function that takes the object table by
//! `&` holds no branch and no loop itself: it reads the slice of the
//! entries, the slots of the objects and their counts, and passes them as
//! values to a function of a submodule that holds the checks and gives a
//! plan, a value that says what to write or the error of the call; it stages
//! the keys of the plan, which are those of its write set, and a function
//! that takes the buffer alone changes the copies. Every deletion of an entry
//! goes through one function, `Tables::delete`, and a step of a revocation or
//! of a teardown calls it once for each place of a plan that names all its
//! deletions before the first write. Entry references and object references
//! are compared field by field, and kinds, states and marks with a `match`,
//! never with a derived method. The walks of a path, of the first children
//! below a target and of the places of a plan are index loops up to
//! [`MAX_DEPTH`] or [`REVOKE_BATCH`]. An entry is read by reference where its
//! fields are enough, and a link, a state or a mark is replaced in the words
//! of the copy, so that few entries lie on the stack at once.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator, the `?` of an `Option`, `unwrap_or`, `is_some` or `matches!`:
// each of those would reach a library function without a model or a shape
// that the pinned tools reject. The entries take the arguments of their
// rules one by one.
#![allow(
    clippy::manual_map,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod counts;
mod entry;
mod lookup;
mod placing;
mod reads;
mod removal;
mod revocation;
mod transfer;

#[cfg(test)]
mod tests;

use crate::objects::{
    CapabilityEntry, Capacities, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool,
    WRITE_SET_CAPACITY, WriteKey, WriteSet,
};

/// `MAX_DEPTH`: the most references that the path of an entry holds, and so
/// the most ancestors of a capability.
pub(crate) const MAX_DEPTH: usize = 16;

/// `REVOKE_BATCH`: the most capabilities that a step of a revocation
/// removes, and the slots that a step of a teardown takes.
pub(crate) const REVOKE_BATCH: usize = 4;

/// The largest generation of a table slot, $2^{48} - 1$: a deletion at it
/// retires the slot.
const GENERATION_MAX: u64 = 0xffff_ffff_ffff;

/// An error of the capability tables: the rule that the input breaks, as the
/// error table of the contract names it, in the order of that table, and an
/// error of the objects component that a write entry meets in its write
/// phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapabilityError {
    /// Storage of another size than the process capacity times
    /// `capability_slots` entries.
    InvalidConfiguration,
    /// A rights mask of 0 or with a bit above bit 4; for `install`, one with
    /// a bit that the kind does not define.
    InvalidRights,
    /// A target slot that is not below `capability_slots`.
    InvalidSlot,
    /// A handle whose slot number is not below `capability_slots`.
    InvalidHandle,
    /// A handle of a slot that is empty, reserved or retired.
    NoCapability,
    /// A handle whose generation differs from that of its slot.
    StaleHandle,
    /// An entry of another kind than the operation needs.
    WrongType,
    /// A reference of another pool than its kind's.
    WrongPool,
    /// A reference of an object that is not live.
    StaleReference,
    /// A reservation that no longer exists, or one for a move whose source
    /// no longer names it.
    TransferGone,
    /// A right that the operation needs and the entry lacks.
    PermissionDenied,
    /// An entry that is marked for revocation, or a live ancestor of which
    /// is.
    RevocationPending,
    /// The source of a pending move.
    TransferPending,
    /// A badge set on a source that is not an endpoint capability without a
    /// badge, or without SEND among the requested rights; for `install`, a
    /// record that is not 0 for another kind than a reply.
    InvalidBadge,
    /// A target slot that holds a capability.
    SlotOccupied,
    /// A target slot that has retired.
    GenerationExhausted,
    /// A new path longer than [`MAX_DEPTH`].
    DepthExceeded,
    /// Another error of an entry of the objects component in the write
    /// phase: `WriteSetFull` of `stage`, which the write sets of the contract
    /// exclude; `QuotaExceeded` of the charge of a capability slot, which an
    /// empty target slot excludes; and `InvalidState` of a credit, which the
    /// invariants of the tables and of the quota records exclude.
    Object(ObjectError),
}

/// The state of an entry. A filled entry is usable or reserved and holds a
/// capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryState {
    /// The slot holds no capability.
    Empty,
    /// The entry holds a capability that its handle names.
    Usable,
    /// The entry holds the capability of a pending copy, which no lookup
    /// reaches.
    ReservedCopy,
    /// The entry holds the capability of a pending move, which no lookup
    /// reaches.
    ReservedMove,
    /// The slot was emptied at the largest generation and holds no
    /// capability of the same process again.
    Retired,
}

/// The revocation mark of an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RevocationMark {
    /// No revocation of the descendants of the entry is pending.
    Clear,
    /// A revocation of the descendants of the entry is pending.
    Removing,
}

/// A rights mask of an entry or of an operation. Each kind gives the five
/// bits their meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Rights(pub(crate) u8);

/// The rights by their names: bit 0 is OBSERVE, SEND, REPLY, SIGNAL or MAP,
/// bit 1 CONTROL, RECEIVE, WAIT, ISSUE or INTERRUPT, and bits 2, 3 and 4 are
/// GRANT, REVOKE and CREATE.
// The rights are the constants of the operations that look up a handle. Those of
// a device, which take ISSUE, MAP and INTERRUPT, are planned.
#[allow(dead_code)]
impl Rights {
    /// Query a process, a thread or the device directory, and subscribe to
    /// the death notification of a process.
    pub(crate) const OBSERVE: Rights = Rights(1);
    /// Call an endpoint.
    pub(crate) const SEND: Rights = Rights(1);
    /// Send the one reply of a reply capability.
    pub(crate) const REPLY: Rights = Rights(1);
    /// Signal a notification.
    pub(crate) const SIGNAL: Rights = Rights(1);
    /// Map the window of a device grant.
    pub(crate) const MAP: Rights = Rights(1);
    /// Kill a process and reap it as its owner; bind a thread as the receive
    /// thread of an endpoint.
    pub(crate) const CONTROL: Rights = Rights(2);
    /// Receive from an endpoint.
    pub(crate) const RECEIVE: Rights = Rights(2);
    /// Wait on a notification.
    pub(crate) const WAIT: Rights = Rights(2);
    /// Create device grants from the device directory.
    pub(crate) const ISSUE: Rights = Rights(2);
    /// Bind and acknowledge the interrupt of a device grant.
    pub(crate) const INTERRUPT: Rights = Rights(2);
    /// Derive, copy and transfer the capability.
    pub(crate) const GRANT: Rights = Rights(4);
    /// Revoke the descendants of the capability.
    pub(crate) const REVOKE: Rights = Rights(8);
    /// Create processes, endpoints and notifications through a process.
    pub(crate) const CREATE: Rights = Rights(16);
}

/// A handle: the slot number in the low 16 bits and the generation of the
/// slot in the high 48. Any value forms one; every entry that takes a handle
/// checks it against the caller's own table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Handle(pub(crate) u64);

/// An entry reference: a process slot with the generation of the process
/// that occupies it, and a table slot with its generation. The reference
/// with the table generation 0, which no slot has, is none. A reference is
/// live while its entry is filled with both of its generations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct EntryRef {
    /// The process slot.
    pub(crate) process: u32,
    /// The generation of the process.
    pub(crate) epoch: u64,
    /// The slot of the table.
    pub(crate) slot: u16,
    /// The generation of the table slot, below $2^{48}$.
    pub(crate) generation: u64,
}

impl EntryRef {
    /// None.
    pub(crate) const NONE: EntryRef = EntryRef {
        process: 0,
        epoch: 0,
        slot: 0,
        generation: 0,
    };
}

/// An entry of a capability table, its fields in the order of the contract.
/// An empty or retired entry keeps only its `state`, `generation` and
/// `epoch`, the others none or 0. The fields are private, so only the entries
/// of this module write an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct Entry {
    /// The state.
    state: EntryState,
    /// The generation of the slot, from 1, below $2^{48}$.
    generation: u64,
    /// The generation of the process for which `generation` counts, or 0.
    epoch: u64,
    /// The kind of the object.
    kind: ObjectKind,
    /// The rights, only bits that the kind defines.
    rights: Rights,
    /// The revocation mark.
    revocation: RevocationMark,
    /// The reference of the object; for a reply, of the calling thread.
    object: ObjectRef,
    /// The badge of an endpoint capability, 0 for none; for a reply, the
    /// generation of the reply record of the calling thread; 0 for the other
    /// kinds.
    badge: u64,
    /// The reservation of a pending move of this entry, or none.
    moving: EntryRef,
    /// The references of the ancestors when the entry was filled, nearest
    /// first, the unused ones none. A path never changes; its references go
    /// stale as their entries are deleted.
    path: [EntryRef; MAX_DEPTH],
    /// The previous entry of the sibling chain, or none.
    previous: EntryRef,
    /// The next entry of the sibling chain, or none.
    next: EntryRef,
    /// The first entry of the chain of the children, or none.
    first_child: EntryRef,
    /// The last entry of the chain of the children, or none.
    last_child: EntryRef,
}

/// The capability tables of the process pool: the number of slots of a table
/// and the counts that the write set in progress changes. The entries lie in
/// the storage that `Tables::new` wrote, which the object table holds. The
/// fields are private, so only [`Tables::new`] builds the tables and only
/// the entries of this module change them; `Tables` is neither `Clone` nor
/// `Copy`.
pub struct Tables {
    /// `capability_slots`, the slots of every table.
    slots: u32,
    /// The counts that the write set in progress changes.
    changes: Changes,
}

/// The counts that the write set in progress changes: the first `len` items,
/// each slot of an object once. The slot of each is staged in the buffer of
/// the same write set, so the capacity of a buffer bounds them.
struct Changes {
    /// The changed counts.
    items: [Change; WRITE_SET_CAPACITY],
    /// The number of changed counts.
    len: usize,
}

/// A changed count of capabilities.
#[derive(Clone, Copy)]
struct Change {
    /// The pool of the object.
    pool: Pool,
    /// The slot of the object.
    slot: u32,
    /// The count after the write set.
    count: u64,
}

/// What a lookup gives: the reference of the entry, the reference of its
/// object and its badge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Found {
    /// The entry of the caller's table.
    pub(crate) entry: EntryRef,
    /// The object; for a reply, the calling thread.
    pub(crate) object: ObjectRef,
    /// The badge; for a reply, the generation of its reply record.
    pub(crate) badge: u64,
}

/// How a transfer passes its capability on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TransferMode {
    /// The source stays with the sender.
    Copy,
    /// The commit deletes the source, which no lookup reaches meanwhile.
    Move,
}

/// What `revoke` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RevokeResult {
    /// The revocation is pending: the same call goes on with it.
    Again,
    /// The capability has no descendant and no mark.
    Complete,
}

/// What `abort` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AbortResult {
    /// The reservation is deleted.
    Aborted,
    /// The reservation did not exist any more, and nothing changed.
    Gone,
}

/// What `teardown_step` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TeardownResult {
    /// The progress of the next step.
    Next(u64),
    /// Every slot of the table is empty or retired.
    Complete,
}

/// A capability that the next step of a revocation or of a teardown removes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Removal {
    /// The entry.
    pub(crate) entry: EntryRef,
    /// The kind of its object.
    pub(crate) kind: ObjectKind,
    /// The object; for a reply, the calling thread.
    pub(crate) object: ObjectRef,
    /// The badge; for a reply, the generation of its reply record.
    pub(crate) badge: u64,
}

/// What the next step of a revocation or of a teardown removes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Removals {
    /// The target of the revocation that the step begins or goes on with, or none.
    pub(crate) target: EntryRef,
    /// The removed capabilities in the order of their removal, none at an unused place.
    pub(crate) places: [Option<Removal>; REVOKE_BATCH],
}

// `Tables::step` holds no loop, so it names the places of the plan of a step
// one by one: four.
const _: () = assert!(REVOKE_BATCH == 4);

// The storage of an entry holds exactly the fields of the contract in the
// layout of C, so the words of `CapabilityEntry` have room for each field
// at its place.
const _: () = assert!(size_of::<Entry>() == size_of::<CapabilityEntry>());

/// The trait of the assertion of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// The tables are neither `Clone` nor `Copy`: they have a single owner, and a
// copy would let two sets of changed counts diverge, so that a count stops
// being the number of filled entries that name its object.
const _: () = <Tables as AmbiguousIfClone<_>>::CHECK;

impl Tables {
    /// `Tables::new(capacities, entries)`: the tables of the capacities on
    /// `entries`, the slice of the capability tables of the carved storage.
    /// It checks that the slice holds `capability_slots` entries for every
    /// slot of the process pool (`InvalidConfiguration`), and then writes
    /// every entry of every table empty at generation 1 with the epoch 0,
    /// which no process has. The boot wiring calls it once, before it hands
    /// the same slice to the object table; the check is of the slice itself,
    /// since the object table reads no entry beyond its capacities.
    pub fn new(
        capacities: Capacities,
        entries: &mut [CapabilityEntry],
    ) -> Result<Tables, CapabilityError> {
        let slots = capacities.capability_slots();
        if entries.len() as u64 != capacities.processes() as u64 * slots as u64 {
            return Err(CapabilityError::InvalidConfiguration);
        }
        entry::write_fresh(entries);
        Ok(Tables {
            slots,
            changes: counts::NO_CHANGES,
        })
    }

    /// `lookup(table, caller, handle, kind, rights)`: the usable capability
    /// that the handle names in the table of the process `caller`, for an
    /// operation that needs the kind and the rights, a constant of the
    /// operation. It makes these checks in this order: the slot number is
    /// below `capability_slots` (`InvalidHandle`); the slot holds a usable
    /// capability of the process (`NoCapability`); its generation is that of
    /// the handle (`StaleHandle`); its kind is `kind` (`WrongType`); its
    /// object is live (`StaleReference`); it holds every right of `rights`
    /// (`PermissionDenied`); neither it nor a live ancestor is marked for
    /// revocation (`RevocationPending`); it is not the source of a pending
    /// move (`TransferPending`). It writes nothing.
    pub(crate) fn lookup(
        &self,
        table: &ObjectTable<'_>,
        caller: ObjectRef,
        handle: Handle,
        kind: ObjectKind,
        rights: Rights,
    ) -> Result<Found, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = reads::own(stored, caller, lookup::slot_number(handle));
        let object = table.resolve(entry.object, lookup::object_kind(entry.kind));
        lookup::lookup(stored, caller, handle, &entry, object, kind, rights)
    }

    /// `in_subtree(table, target, entry)`: whether the capability of the entry
    /// reference `entry` lies in the subtree of a revocation of `target`: it
    /// is live, and `target`, which is not none, is among the references of
    /// its path. A path keeps the reference of an ancestor that has been
    /// removed. It writes nothing.
    pub(crate) fn in_subtree(
        &self,
        table: &ObjectTable<'_>,
        target: EntryRef,
        entry: EntryRef,
    ) -> bool {
        reads::in_subtree(reads::stored(table.entries(), self.slots), target, entry)
    }

    /// `install(table, buffer, process, slot, kind, reference, rights,
    /// record)`, on the copies of `buffer`: puts a capability without a
    /// source, a root entry without a badge, into the slot of the table of
    /// `process`, and gives its handle. For a reply the reference is that of
    /// the calling thread, and the entry keeps `record`, the generation of
    /// its reply record, in its `badge` field. It checks in this order: the
    /// mask is not 0 and holds only bits of the kind (`InvalidRights`); the
    /// slot is below `capability_slots` (`InvalidSlot`); the reference is
    /// one of the pool of the kind (`WrongPool`) to a live object
    /// (`StaleReference`), which may be one that the same write set
    /// allocates; `record` is 0 for another kind than a reply
    /// (`InvalidBadge`); the slot holds no capability (`SlotOccupied`) and
    /// has not retired (`GenerationExhausted`). It charges one capability
    /// slot to the process and, but for a reply, adds one to the count of
    /// the object. Its write set is the entry, the object slot and the
    /// process slot of the table.
    pub(crate) fn install(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        process: ObjectRef,
        slot: u64,
        kind: ObjectKind,
        reference: ObjectRef,
        rights: u64,
        record: u64,
    ) -> Result<Handle, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let resolved = table.resolve(reference, lookup::object_kind(kind));
        let object = reads::object(resolved, buffer, reference, kind);
        let plan = placing::install(
            stored, buffer, process, slot, kind, reference, object, rights, record,
        );
        placing::handle(self.place(table, buffer, process, plan))
    }

    /// `derive(table, buffer, caller, source, rights, slot, badge)`, on the
    /// copies of `buffer`: puts a child of the capability that `source` names
    /// into the slot of the caller's table, with the rights of the mask and
    /// the badge `badge`, or the badge of the source for the badge 0, and
    /// gives its handle. It checks in this order: the mask is not 0 and has
    /// no bit above bit 4 (`InvalidRights`); the slot is below
    /// `capability_slots` (`InvalidSlot`); the source, as `lookup` does but
    /// for its kind, with GRANT and the rights of the mask; a badge is set
    /// only on an endpoint capability without one and with SEND among the
    /// rights (`InvalidBadge`); the slot holds no capability
    /// (`SlotOccupied`) and has not retired (`GenerationExhausted`); the
    /// path of the child, the source and its live ancestors, holds at most
    /// [`MAX_DEPTH`] references (`DepthExceeded`). The child joins the end of
    /// the chain of the children of the source. It charges one capability
    /// slot to the caller and adds one to the count of the object. Its write
    /// set is the new entry, the source, the former last child of the
    /// source, the object slot and the process slot of the caller.
    pub(crate) fn derive(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        caller: ObjectRef,
        source: Handle,
        rights: u64,
        slot: u64,
        badge: u64,
    ) -> Result<Handle, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = reads::own_copy(stored, buffer, caller, lookup::slot_number(source));
        let resolved = table.resolve(entry.object, lookup::object_kind(entry.kind));
        let object = reads::object(resolved, buffer, entry.object, entry.kind);
        let plan = placing::derive(
            stored,
            buffer,
            caller,
            source,
            &entry,
            object,
            rights,
            caller,
            slot,
            badge,
            EntryState::Usable,
        );
        placing::handle(self.place(table, buffer, caller, plan))
    }

    /// `copy(table, buffer, caller, source, slot)`, on the copies of
    /// `buffer`: `derive` with the rights and the badge of the source, which
    /// needs GRANT alone. It checks in the same order, without a mask and a
    /// badge, and has the same write set.
    pub(crate) fn copy(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        caller: ObjectRef,
        source: Handle,
        slot: u64,
    ) -> Result<Handle, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = reads::own_copy(stored, buffer, caller, lookup::slot_number(source));
        let resolved = table.resolve(entry.object, lookup::object_kind(entry.kind));
        let object = reads::object(resolved, buffer, entry.object, entry.kind);
        let plan = placing::copy(stored, buffer, caller, source, &entry, object, slot);
        placing::handle(self.place(table, buffer, caller, plan))
    }

    /// `close(table, buffer, caller, handle)`, on the copies of `buffer`:
    /// deletes the capability that the handle names in the caller's table.
    /// It needs no right and no live object. It checks in this order: the
    /// slot number is below `capability_slots` (`InvalidHandle`); the slot
    /// holds a usable capability of the caller (`NoCapability`); its
    /// generation is that of the handle (`StaleHandle`); neither it nor a
    /// live ancestor is marked for revocation (`RevocationPending`); it is
    /// not the source of a pending move (`TransferPending`). The entry is
    /// emptied at its next generation, or retired at the largest one; its
    /// children take its place in its sibling chain, in their order; the
    /// caller is credited one capability slot; and, but for a reply or a
    /// stale reference, the count of the object loses one. The last
    /// capability of an endpoint or a notification releases the object and
    /// credits its owner. The write set is the entry; its previous and next
    /// siblings; its first and last children; its nearest live ancestor; the
    /// object slot; the process slot of the caller; and, for a release, the
    /// counts of the pool and the record of the owner: at most 10 items.
    pub(crate) fn close(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        caller: ObjectRef,
        handle: Handle,
    ) -> Result<(), CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let deletion = lookup::close(stored, buffer, caller, handle);
        let record = WriteKey::Slot(Pool::Process, caller.slot);
        self.delete(table, buffer, deletion, record)
    }

    /// `revoke(table, buffer, caller, handle)`, on the copies of `buffer`:
    /// withdraws every descendant of the capability that the handle names in
    /// the caller's table, which itself stays. It needs no live object. It
    /// checks in this order: the slot number is below `capability_slots`
    /// (`InvalidHandle`); the slot holds a usable capability of the caller
    /// (`NoCapability`); its generation is that of the handle
    /// (`StaleHandle`); it holds REVOKE (`PermissionDenied`); no live
    /// ancestor is marked for revocation (`RevocationPending`), while its own
    /// mark is that of the revocation that the call goes on with; it is not
    /// the source of a pending move (`TransferPending`).
    ///
    /// It is a long operation, and each call makes one transaction. A
    /// capability without children is `Complete` at once. For one with a
    /// child and without a mark, the call is the pending transition: it sets
    /// the mark, from which on no lookup reaches the descendants, and gives
    /// `Again`. For a marked one it is a step: it deletes, as `close` does, at
    /// most [`REVOKE_BATCH`] descendants in post-order, each time the entry
    /// without children that the first children lead to. The step that leaves
    /// no descendant, or finds none, clears the mark and gives `Complete`;
    /// every other one gives `Again`, and the same call goes on. The progress
    /// is the mark and the descendants that remain. The write set of the
    /// pending transition is the entry; that of a step, for each deleted
    /// entry, the items of its deletion, with the entry when its mark
    /// changes: at most 32 items.
    pub(crate) fn revoke(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        caller: ObjectRef,
        handle: Handle,
    ) -> Result<RevokeResult, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let plan = revocation::revoke(stored, buffer, caller, handle);
        revocation::revoked(self.step(table, buffer, &plan, caller.slot))
    }

    /// `revoke_removals(table, buffer, caller, handle)`: what the next call of
    /// `revoke`, with these arguments, removes; its target is the capability of the
    /// handle, or none when the call changes nothing or is refused. A call that
    /// removes nothing and gives `Again` is the pending transition.
    pub(crate) fn revoke_removals(
        &self,
        table: &ObjectTable<'_>,
        buffer: &WriteSet,
        caller: ObjectRef,
        handle: Handle,
    ) -> Removals {
        let stored = reads::stored(table.entries(), self.slots);
        let plan = revocation::revoke(stored, buffer, caller, handle);
        revocation::removals(stored, buffer, &plan, lookup::reference_of(caller, handle))
    }

    /// `reserve(table, buffer, sender, source, rights, mode, receiver,
    /// slot)`, on the copies of `buffer`: puts a reserved child of the
    /// capability that `source` names in the sender's table, with the rights
    /// of the mask and the badge of the source, into the slot of the table of
    /// `receiver`, and gives its reference, by which `commit` and `abort` name
    /// it. It checks as `derive` does, without a badge, the source in the
    /// sender's table and the slot in the receiver's. No lookup reaches a
    /// reserved entry, and for a move the source names the reservation, which
    /// hides the source from every lookup too (`TransferPending`). It charges
    /// one capability slot to the receiver and adds one to the count of the
    /// object. Its write set is that of `derive`, with the process slot of
    /// the receiver.
    pub(crate) fn reserve(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        sender: ObjectRef,
        source: Handle,
        rights: u64,
        mode: TransferMode,
        receiver: ObjectRef,
        slot: u64,
    ) -> Result<EntryRef, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = reads::own_copy(stored, buffer, sender, lookup::slot_number(source));
        let resolved = table.resolve(entry.object, lookup::object_kind(entry.kind));
        let object = reads::object(resolved, buffer, entry.object, entry.kind);
        let plan = placing::derive(
            stored,
            buffer,
            sender,
            source,
            &entry,
            object,
            rights,
            receiver,
            slot,
            0,
            transfer::reserved(mode),
        );
        self.place(table, buffer, receiver, plan)
    }

    /// `check_source(table, buffer, sender, source, rights)`: the checks that
    /// `reserve` makes of its source, for a caller that makes them before a
    /// reservation or without one: those of `lookup` for any kind, with GRANT
    /// and the rights `rights`, in the same order. It gives the reference of
    /// the source and writes nothing.
    pub(crate) fn check_source(
        &self,
        table: &ObjectTable<'_>,
        buffer: &WriteSet,
        sender: ObjectRef,
        source: Handle,
        rights: Rights,
    ) -> Result<EntryRef, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = reads::own_copy(stored, buffer, sender, lookup::slot_number(source));
        let resolved = table.resolve(entry.object, lookup::object_kind(entry.kind));
        let object = reads::object(resolved, buffer, entry.object, entry.kind);
        lookup::check_source(stored, buffer, sender, source, &entry, object, rights)
    }

    /// `check_depth(table, buffer, source)`: the check that `reserve` makes
    /// of the depth of its new path, for the source that `check_source` gave:
    /// the source and its live ancestors are at most [`MAX_DEPTH`] references
    /// (`DepthExceeded`). It writes nothing.
    pub(crate) fn check_depth(
        &self,
        table: &ObjectTable<'_>,
        buffer: &WriteSet,
        source: EntryRef,
    ) -> Result<(), CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        placing::check_depth(stored, buffer, source)
    }

    /// `check_slot(table, buffer, receiver, slot)`: the checks that `install`
    /// and `reserve` make of their target, in the same order: the slot is
    /// below `capability_slots` (`InvalidSlot`), holds no capability
    /// (`SlotOccupied`) and has not retired (`GenerationExhausted`). It writes
    /// nothing.
    pub(crate) fn check_slot(
        &self,
        table: &ObjectTable<'_>,
        buffer: &WriteSet,
        receiver: ObjectRef,
        slot: u64,
    ) -> Result<(), CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        placing::check_slot(stored, buffer, receiver, slot)
    }

    /// `commit(table, buffer, reservation)`, on the copies of `buffer`: makes
    /// the reserved entry usable and gives the receiver's handle of it. For a
    /// move it then deletes the source as `close` does, so the received
    /// capability takes its place among its siblings. It checks in this
    /// order: the entry is still reserved at both generations of the
    /// reference, and the source of a move is live and names the reservation
    /// (`TransferGone`); no live ancestor is marked for revocation
    /// (`RevocationPending`). A copy whose source has been closed commits all
    /// the same. The write set is the reservation and, for a move, that of the
    /// deletion of the source: at most 9 items.
    pub(crate) fn commit(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        reservation: EntryRef,
    ) -> Result<Handle, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let source = transfer::commit(stored, buffer, reservation);
        let key = transfer::key(&source, reservation);
        let staged = buffer.stage(table, key);
        let source = transfer::receive(buffer, source, staged, reservation);
        transfer::received(self.delete(table, buffer, source, key), reservation)
    }

    /// `abort(table, buffer, reservation)`, on the copies of `buffer`:
    /// deletes the entry when it is still reserved at both generations of the
    /// reference, credits the receiver, takes it from the count of its object
    /// and, for a move whose source is live, makes the source usable again,
    /// and gives `Aborted`. Otherwise it changes nothing and gives `Gone`: it
    /// never restores a source that has been deleted and never touches a
    /// capability that has taken the slot since. It refuses no reservation.
    /// The write set is that of the deletion of the reservation: at most 8
    /// items.
    // No composer of release 0.1 calls it: the module ipc commits a
    // reservation in the write set that makes it.
    #[allow(dead_code)]
    pub(crate) fn abort(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        reservation: EntryRef,
    ) -> Result<AbortResult, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let deletion = transfer::abort(stored, buffer, reservation);
        let record = transfer::table_key(reservation);
        transfer::aborted(deletion, self.delete(table, buffer, Ok(deletion), record))
    }

    /// `teardown_step(table, buffer, process, next)`, on the copies of
    /// `buffer`: one step of the closing of the table of a process that is
    /// destroyed, from the progress `next`, a slot number, which its caller
    /// keeps and starts from 0. It checks that `next` is below
    /// `capability_slots` (`InvalidSlot`); its caller makes the checks of the
    /// destruction. The step takes at most [`REVOKE_BATCH`] slots from `next`
    /// on, as the process sees them. It deletes each filled entry of them in
    /// ascending order, a usable one as `close` does without its refusals and
    /// a reservation as `abort` does, and gives the next progress, or
    /// `Complete` after the last slot of the table. When one of the slots is
    /// the target of a pending revocation, it instead makes one step of the
    /// revocation of the lowest such slot and gives `next` unchanged. The
    /// write set is that of the deletions, or that of the step of the
    /// revocation: at most 37 items.
    pub(crate) fn teardown_step(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        process: ObjectRef,
        next: u64,
    ) -> Result<TeardownResult, CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let plan = revocation::teardown(stored, buffer, process, next);
        let complete = self.step(table, buffer, &plan, process.slot);
        revocation::progress(stored.slots, next, complete)
    }

    /// `teardown_removals(table, buffer, process, next)`: what the next call of
    /// `teardown_step`, with these arguments, removes; its target is that of the
    /// revocation of which the call makes a step, or none.
    pub(crate) fn teardown_removals(
        &self,
        table: &ObjectTable<'_>,
        buffer: &WriteSet,
        process: ObjectRef,
        next: u64,
    ) -> Removals {
        let stored = reads::stored(table.entries(), self.slots);
        let plan = revocation::teardown(stored, buffer, process, next);
        let target = revocation::resumed(stored, buffer, process, next);
        revocation::removals(stored, buffer, &plan, target)
    }

    /// `count(table, reference)`: the count of capabilities of a live object
    /// in the object table, or the error of its resolution for the kind of
    /// the pool that its pool number names: `WrongPool` when no pool has the
    /// number, `StaleReference` when the object is not live. It writes
    /// nothing.
    // Called by the tests; the write entries read a count with the changes
    // of the write set in progress.
    #[allow(dead_code)]
    pub(crate) fn count(
        &self,
        table: &ObjectTable<'_>,
        reference: ObjectRef,
    ) -> Result<u64, CapabilityError> {
        counts::found([
            counted(table, reference, ObjectKind::Process),
            counted(table, reference, ObjectKind::Thread),
            counted(table, reference, ObjectKind::Endpoint),
            counted(table, reference, ObjectKind::Notification),
            counted(table, reference, ObjectKind::DeviceDirectory),
            counted(table, reference, ObjectKind::DeviceGrant),
        ])
    }

    /// `filled(table)`: the number of the filled entries of every table, that of a free
    /// process slot too. It counts the entries and not their charges in the quota records,
    /// so an entry that stays when its charge is gone counts as well. It writes nothing.
    pub(crate) fn filled(&self, table: &ObjectTable<'_>) -> u64 {
        reads::filled(table.entries())
    }

    /// `write_counts(table)`: writes the counts that the write set changed
    /// in place and leaves none. The composer calls it right after the
    /// commit of its buffer. It cannot fail.
    pub(crate) fn write_counts(&mut self, table: &mut ObjectTable<'_>) {
        counts::write(&self.changes, table);
        self.changes.len = 0;
    }

    /// `drop_counts()`: drops the counts that the write set changed. The
    /// composer calls it when it discards its buffer, and when a commit of
    /// the buffer fails at a fault-injection point.
    pub(crate) fn drop_counts(&mut self) {
        self.changes.len = 0;
    }

    /// The write phase of a filling: stages the keys of the plan and fills
    /// the entry on the copies, or gives the error of the plan. For a refused
    /// call it stages the process slot of the table alone, as it is.
    fn place(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        process: ObjectRef,
        plan: Result<placing::Placement, CapabilityError>,
    ) -> Result<EntryRef, CapabilityError> {
        let keys = placing::keys(&plan, process.slot);
        let staged = [
            buffer.stage(table, keys[0]),
            buffer.stage(table, keys[1]),
            buffer.stage(table, keys[2]),
            buffer.stage(table, keys[3]),
            buffer.stage(table, keys[4]),
        ];
        let (pool, slot) = placing::counted(&plan);
        let count = table.capability_count(pool, slot);
        placing::fill(buffer, &mut self.changes, &plan, &staged, count)
    }

    /// The write phase of a step of a revocation or of a teardown: the
    /// deletions of the plan, each on the copies that the one before it
    /// leaves, and the mark of the target. It gives whether the plan completes
    /// its operation, or the error of the plan. `process` is the process slot
    /// of the table of the call.
    fn step(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        plan: &Result<revocation::Batch, CapabilityError>,
        process: u32,
    ) -> Result<bool, CapabilityError> {
        let key = revocation::key(plan, process);
        let deletion = revocation::deletion(plan, 0, Ok(()));
        let deleted = self.delete(table, buffer, deletion, key);
        let deletion = revocation::deletion(plan, 1, deleted);
        let deleted = self.delete(table, buffer, deletion, key);
        let deletion = revocation::deletion(plan, 2, deleted);
        let deleted = self.delete(table, buffer, deletion, key);
        let deletion = revocation::deletion(plan, 3, deleted);
        let deleted = self.delete(table, buffer, deletion, key);
        let staged = buffer.stage(table, key);
        revocation::settle(buffer, plan, deleted, staged)
    }

    /// The deletion that the checks of a call gave, or their error: the plan
    /// of the deletion on the entry as the copies hold it, the keys of its
    /// write set and the changes of the copies. For no deletion and for a
    /// refused call it stages `other`, a key of the call, alone, as it is.
    fn delete(
        &mut self,
        table: &ObjectTable<'_>,
        buffer: &mut WriteSet,
        deletion: Result<removal::Deletion, CapabilityError>,
        other: WriteKey,
    ) -> Result<(), CapabilityError> {
        let stored = reads::stored(table.entries(), self.slots);
        let entry = removal::deleting(stored, buffer, &deletion);
        let resolved = table.resolve(entry.object, lookup::object_kind(entry.kind));
        let object = reads::object(resolved, buffer, entry.object, entry.kind);
        let (pool, number) = (lookup::object_pool(entry.kind), entry.object.slot);
        let count = table.capability_count(pool, number);
        let count = counts::current(&self.changes, pool, number, count);
        let holder = removal::holder(object);
        let resolved = table.resolve(holder, ObjectKind::Process);
        let owner = reads::object(resolved, buffer, holder, ObjectKind::Process);
        let plan = removal::plan(stored, buffer, &deletion, &entry, object, owner, count);
        let keys = removal::keys(&plan, other);
        let staged = [
            buffer.stage(table, keys[0]),
            buffer.stage(table, keys[1]),
            buffer.stage(table, keys[2]),
            buffer.stage(table, keys[3]),
            buffer.stage(table, keys[4]),
            buffer.stage(table, keys[5]),
            buffer.stage(table, keys[6]),
            buffer.stage(table, keys[7]),
            buffer.stage(table, keys[8]),
            buffer.stage(table, keys[9]),
        ];
        let removed = removal::apply(buffer, &plan, &staged);
        let (reference, kind) = removal::released(&plan, removed);
        let released = table.release(buffer, reference, kind);
        removal::finish(buffer, &mut self.changes, &plan, removed, released)
    }
}

/// The count of capabilities of the object of the reference in the pool of
/// the kind, or the error of its resolution.
fn counted(
    table: &ObjectTable<'_>,
    reference: ObjectRef,
    kind: ObjectKind,
) -> Result<u64, ObjectError> {
    counts::read(
        table.resolve(reference, kind),
        table.capability_count(lookup::object_pool(kind), reference.slot),
    )
}

/// The key of the entry of a reference, or `other` for none.
fn key_or(reference: EntryRef, other: WriteKey) -> WriteKey {
    if is_none(reference) {
        other
    } else {
        entry_key(reference)
    }
}

/// The key of the entry of a reference.
fn entry_key(reference: EntryRef) -> WriteKey {
    WriteKey::Entry(reference.process, reference.slot as u32)
}

/// Whether a reference is none.
fn is_none(reference: EntryRef) -> bool {
    reference.generation == 0
}

/// Whether two references are the same.
fn same_reference(a: EntryRef, b: EntryRef) -> bool {
    a.process == b.process && a.epoch == b.epoch && a.slot == b.slot && a.generation == b.generation
}

/// Whether an entry of the state is the reservation of a move.
fn is_move(state: EntryState) -> bool {
    match state {
        EntryState::ReservedMove => true,
        _ => false,
    }
}

/// Whether an entry of the state is filled: usable or reserved.
fn is_filled(state: EntryState) -> bool {
    match state {
        EntryState::Usable => true,
        EntryState::ReservedCopy => true,
        EntryState::ReservedMove => true,
        _ => false,
    }
}

/// The number of a kind in the order of [`ObjectKind`], which the words of
/// an entry hold and by which two kinds are compared.
fn kind_number(kind: ObjectKind) -> u8 {
    match kind {
        ObjectKind::Process => 0,
        ObjectKind::Thread => 1,
        ObjectKind::Endpoint => 2,
        ObjectKind::Reply => 3,
        ObjectKind::Notification => 4,
        ObjectKind::VmRegion => 5,
        ObjectKind::DeviceDirectory => 6,
        ObjectKind::DeviceGrant => 7,
    }
}

/// Whether two kinds are the same, compared by their number.
fn same_kind(a: ObjectKind, b: ObjectKind) -> bool {
    kind_number(a) == kind_number(b)
}

/// An error of the objects component as the entries return it: the three of
/// the error table of the contract as themselves, and every other one
/// carried as it is.
fn of_object(error: ObjectError) -> CapabilityError {
    match error {
        ObjectError::InvalidConfiguration => CapabilityError::InvalidConfiguration,
        ObjectError::WrongPool => CapabilityError::WrongPool,
        ObjectError::StaleReference => CapabilityError::StaleReference,
        other => CapabilityError::Object(other),
    }
}
