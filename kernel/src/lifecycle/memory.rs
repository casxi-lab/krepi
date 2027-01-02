//! Phase 6 of a destruction: the return of the address space and of the frames of the
//! process, in four sub-steps.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! 6a gives the release plan of the ASID, 6b the reset plan of the lower tables, 6c the
//! zero plans of the frames, and 6d frees the ASID. The order keeps a frame out of the
//! pool until no table maps it and no TLB holds a translation of it. The progress says
//! that the plan of 6a or of 6b is in flight, and the VM head that one of 6c is.

// None of these functions has its body yet. The bodies take this line away.
#![allow(dead_code, unused_variables)]

use super::{LifecycleError, Step};
use crate::address_space::{Asids, TablePool};
use crate::objects::{FaultPoint, ObjectRef, ObjectTable};
use crate::scheduler::RunQueues;
use crate::vm;
use crate::{Buffers, Segments, SlotTables};

/// 6a: the release plan of the ASID of the process, whose address space no CPU has loaded.
pub(super) fn asid(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    queues: &RunQueues,
    buffers: &mut Buffers,
    asids: &Asids,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// 6b: the reset of the lower tables in the segment of the process, with its plan.
pub(super) fn lower_tables(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// 6c: the zero plan of the first frame that the process holds, or, without one, the end of
/// the revocation of its frames with the next sub-step. It has no fault-injection point.
pub(super) fn frames(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    process: ObjectRef,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// 6d: the release of the ASID of the process, and the end of its address space.
pub(super) fn release_asid(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    asids: &mut Asids,
    process: ObjectRef,
    point: FaultPoint,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}

/// The acknowledgement of a zero plan of 6c: the frame returns to the pool, and the next
/// zero plan follows, or the end of the step. The arguments are those of
/// [`acknowledge`](super::destruction::acknowledge).
pub(super) fn zeroed(
    objects: &mut ObjectTable<'_>,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    frames: &mut vm::Pool<'_>,
    rows: &mut [vm::Row],
    count: u32,
    pool: TablePool,
    segments: Segments<'_>,
    process: ObjectRef,
) -> Result<Step, LifecycleError> {
    Err(LifecycleError::InvalidState)
}
