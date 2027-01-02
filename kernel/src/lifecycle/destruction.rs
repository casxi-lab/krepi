//! The steps of a destruction: the descent from the target of a kill to the working
//! process, the choice of its phase, phases 1 and 8, and the acknowledgement of a plan.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The working process is the target or, while that is dying in phase 7, the process at
//! which the descent along the first children stops. A step does one thing for it: the
//! next step of its phase, phase 0 when it is alive, or its reap when it is dead. Each
//! transaction writes the record of the process after its write-back, so an error of the
//! first one leaves every state as it was. An error of a later one, which no contract
//! allows, is the step [`Step::Failed`].

// None of these functions has its body yet. The bodies take this line away.
#![allow(dead_code, unused_variables)]

use super::{LifecycleError, Phase, Record, Step};
use crate::address_space::{Asids, TablePool};
use crate::capabilities::Tables;
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::RunQueues;
use crate::vm;
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, PROCESSES, Segments, SlotTables};

/// What a step takes for the address space and the frames of the working process. It is
/// moved into the step, which takes it apart.
pub(super) struct Spaces<'r, 'a> {
    /// The ASIDs.
    pub(super) asids: &'r mut Asids,
    /// The page pool.
    pub(super) frames: &'r mut vm::Pool<'a>,
    /// The storage of the lower tables.
    pub(super) segments: Segments<'r>,
}

/// One step of the destruction of `target`, a live process that is dying, as its callers
/// have checked. `point` is the fault-injection point of its first transaction, if that has
/// one.
pub(super) fn step(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    memory: Spaces<'_, '_>,
    target: ObjectRef,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The body of [`super::destroy_step`], with the fault-injection point `point` of
/// [`step`].
pub(super) fn destroy_step(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    memory: Spaces<'_, '_>,
    target: ObjectRef,
    now: u64,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The body of [`super::acknowledge`]. `rows` holds `count` region rows for each process
/// slot, and `pool` gives the physical base of each segment.
pub(super) fn acknowledge(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    rows: &mut [vm::Row],
    count: u32,
    pool: TablePool,
    segments: Segments<'_>,
    target: ObjectRef,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The transaction whose one item is the process slot, and after its write-back the phase
/// `next` in the record of the slot. An error leaves every state as it was.
pub(super) fn advance(
    objects: &mut ObjectTable<'_>,
    records: &mut [Record; PROCESSES],
    buffers: &mut Buffers,
    slot: u32,
    next: Phase,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    Err(LifecycleError::InvalidState)
}
