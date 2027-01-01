//! The life of a process: whether it is alive, dying or dead, what has ended it,
//! where its destruction stands, the registrations for its death notification and
//! its place among the children of its creator.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The rules are those of
//! `docs/domains/objects-capabilities/lifecycle/contract.md`. No entry ends a
//! process yet: [`init`] makes the process of a new record alive and links it last
//! among the children of its creator, [`chain_end`] gives the process slot whose
//! link that changes, and [`is_alive`] reads the state.
//!
//! The module is in layer 7 of the core: it refers to `objects`, for the references,
//! the owners and the resolution of a process, and to the number of the process
//! slots of the kernel root.
//!
//! State: the [`Record`] of each process slot is shared. Its owner is the token of
//! the process slot, and a link is written under the token of the process that holds
//! it; with one CPU the executing CPU holds every token. The release of the token
//! after the write-back is the linearization point of a record and publishes it. A
//! write set holds no copy of a record: the composer of `init` stages the slots of
//! the new process, of its creator and of the former last child of the creator, and
//! calls `init` after their write-back.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the component's
//! proof path (`docs/domains/objects-capabilities/lifecycle/proof.md`). The functions
//! here are called below the entries that take the kernel root, so they take its
//! parts.

// The code shapes write a `match` where Clippy suggests `matches!` or `is_ok`, which
// would reach a library function without a model.
#![allow(clippy::match_like_matches_macro, clippy::redundant_pattern_matching)]

#[cfg(test)]
pub(crate) mod states;
#[cfg(test)]
mod tests;

use crate::objects::{ObjectKind, ObjectOwner, ObjectRef, ObjectTable};
use crate::{AmbiguousIfClone, PROCESSES};

/// `WATCH_SLOTS`, 4: the registrations that a process takes at most.
pub(crate) const WATCH_SLOTS: usize = 4;

/// The link that names no process. Another link is the number of a process slot
/// plus 1.
const NO_PROCESS: u32 = 0;

/// The state of a process. That of a slot without one is the first, so that it is
/// 0 and never reads as alive.
// No entry ends a process yet, so none makes one dying.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// The destruction is over, or the slot holds no process.
    Dead,
    /// The process has left Alive, and its destruction goes on.
    Dying,
    /// The thread of the process runs, waits or is ready.
    Alive,
}

/// What has made a process leave Alive.
// No entry ends a process yet.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reason {
    /// Nothing: the process is alive, or the slot holds none.
    None,
    /// Its exit, with the exit code of the record.
    Exited,
    /// Its kill, or the destruction of its owner.
    Killed,
    /// A user fault of its thread, with the fault record.
    Faulted,
}

/// The record of a user fault as numbers, each 0 without one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fault {
    /// The value of the cause class, from 1 to 9.
    cause: u8,
    /// Bit 0 says that the record holds the bits of `EC`, and bit 1 that it holds
    /// an address.
    flags: u8,
    /// The bits of `EC` of `ESR_EL1`.
    ec: u8,
    /// The user virtual address of `FAR_EL1`.
    address: u64,
}

/// A registration for the death notification of a process, or none, which has the
/// pool number 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Registration {
    /// The notification.
    notification: ObjectRef,
    /// The bits of its signal, not 0.
    bits: u64,
}

/// Where the destruction of a process stands. Its field is private, so only the
/// entries of this module give a progress.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Progress {
    /// The phase.
    phase: Phase,
}

/// The phase of a destruction with what is left of it: the next slot of a pool or of
/// the capability table, or whether the plan of the phase is in flight. The layout is
/// that of C and the phase of no destruction is first, so that every byte of it is 0.
// No entry begins a destruction yet.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
enum Phase {
    /// The process is not dying.
    None,
    /// The device grants.
    Devices,
    /// The endpoints that the process owns.
    Endpoints(u32),
    /// The endpoints of other processes that its thread is bound to.
    Bindings(u32),
    /// The notifications that it owns.
    Notifications(u32),
    /// Its capability table.
    Table(u64),
    /// The invalidation of its ASID.
    Asid(bool),
    /// The reset of its lower tables.
    Tables(bool),
    /// Its frames.
    Frames,
    /// The release of its ASID.
    Release,
    /// Its children.
    Children,
}

/// The record of a process slot: the state of its process, what has ended it, its
/// registrations, the progress of its destruction and its links in the two chains of
/// children, its own and that of its owner. The fields are private, so only the
/// entries of this module write a record; it is neither `Clone` nor `Copy`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Record {
    /// The state.
    state: State,
    /// The exit reason.
    reason: Reason,
    /// The exit code, 0 unless the reason is `Exited`.
    code: u32,
    /// The fault record, empty unless the reason is `Faulted`.
    fault: Fault,
    /// The registrations.
    watches: [Registration; WATCH_SLOTS],
    /// The progress, that of no destruction unless the process is dying.
    progress: Progress,
    /// The link of the first of its children, in the order of their creation.
    first_child: u32,
    /// The link of the last of its children.
    last_child: u32,
    /// The link of the child of its owner before it.
    previous_sibling: u32,
    /// The link of the child of its owner after it.
    next_sibling: u32,
}

// A record is neither `Clone` nor `Copy`: a copy put back would make a process alive
// again, or take a step of its destruction twice.
const _: () = <Record as AmbiguousIfClone<_>>::CHECK;

/// No registration.
const NO_REGISTRATION: Registration = Registration {
    notification: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
    bits: 0,
};

impl Record {
    /// The record of a slot without a process. Every byte is 0.
    pub(crate) const EMPTY: Record = Record::new(State::Dead);

    /// The record of the state without an exit reason, a registration, a progress or
    /// a link.
    const fn new(state: State) -> Record {
        Record {
            state,
            reason: Reason::None,
            code: 0,
            fault: Fault {
                cause: 0,
                flags: 0,
                ec: 0,
                address: 0,
            },
            watches: [NO_REGISTRATION; WATCH_SLOTS],
            progress: Progress { phase: Phase::None },
            first_child: NO_PROCESS,
            last_child: NO_PROCESS,
            previous_sibling: NO_PROCESS,
            next_sibling: NO_PROCESS,
        }
    }
}

/// `init(process, owner)`: writes every field of the record of a new process, which
/// is then alive, and links it last among the children of its owner, unless that is
/// the kernel domain, which keeps no chain. It checks nothing and does not fail: its
/// composer has occupied the slot of the process and written it back.
pub(crate) fn init(records: &mut [Record; PROCESSES], process: ObjectRef, owner: ObjectOwner) {
    let index = process.slot as usize;
    if index >= PROCESSES {
        return;
    }
    records[index] = Record::new(State::Alive);
    match owner {
        ObjectOwner::Process(owner) => link(records, index, owner.slot as usize),
        ObjectOwner::Kernel => {}
    }
}

/// Links the process slot `child` after the last child of the process slot `owner`.
fn link(records: &mut [Record; PROCESSES], child: usize, owner: usize) {
    if owner >= PROCESSES {
        return;
    }
    let last = records[owner].last_child;
    let own = child as u32 + 1;
    records[child].previous_sibling = last;
    records[owner].last_child = own;
    follow(records, owner, last, own);
}

/// Writes the link `own` of a new last child where the chain of `owner` reaches it
/// from: in the former last child, of the link `last`, or in the owner without one.
fn follow(records: &mut [Record; PROCESSES], owner: usize, last: u32, own: u32) {
    if last == NO_PROCESS {
        records[owner].first_child = own;
    } else {
        let index = (last - 1) as usize;
        if index < PROCESSES {
            records[index].next_sibling = own;
        }
    }
}

/// `chain_end(process)`: the process slot of the last child of the process slot, or
/// `process` itself for one without a child. It is the slot, beside those of the two
/// processes, whose link a new child changes. It writes nothing.
pub(crate) fn chain_end(records: &[Record; PROCESSES], process: u32) -> u32 {
    let index = process as usize;
    if index >= PROCESSES {
        return process;
    }
    let last = records[index].last_child;
    if last == NO_PROCESS {
        process
    } else {
        last - 1
    }
}

/// `is_alive(process)`: whether `process` is the reference of a live process whose
/// state is Alive, and false for every other reference. It writes nothing and does
/// not fail.
pub(crate) fn is_alive(
    objects: &mut ObjectTable<'_>,
    records: &[Record; PROCESSES],
    process: ObjectRef,
) -> bool {
    match objects.resolve(process, ObjectKind::Process) {
        Ok(_) => says_alive(records, process.slot),
        Err(_) => false,
    }
}

/// Whether the record of the process slot has the state Alive.
fn says_alive(records: &[Record; PROCESSES], slot: u32) -> bool {
    let index = slot as usize;
    if index >= PROCESSES {
        return false;
    }
    let state = records[index].state;
    match state {
        State::Alive => true,
        _ => false,
    }
}
