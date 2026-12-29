//! The staging of a segment of an image: its check by the loading component,
//! the write set of the process slot of the caller, and the plan that the
//! staging record holds afterwards.
//!
//! Feature: krepi.kernel.dispatch
//!
//! A staging record is no part of the copy of its slot, so the plan with the
//! segment is kept beside the buffer and written after the write-back: a write
//! set that fails leaves the plan as it was.

use super::{Buffers, CreationError, plans, staging};
use crate::SlotTables;
use crate::loader::{self, Accepted, Limits, Plan, Segment, Step};
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, Pool, WriteKey};

/// The body of [`super::spawn_segment`] on the parts of the root, whose write
/// set has the fault-injection point `point`. It ends its write set itself.
pub(super) fn spawn_segment(
    objects: &mut ObjectTable<'_>,
    limits: Limits,
    slots: &mut SlotTables,
    buffers: &mut Buffers,
    caller: ObjectRef,
    segment: Segment,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let slot = caller.slot;
    let plan = accepted(staging::plan_at(slots, slot), segment, limits)?;
    match write(objects, buffers, slot, point) {
        Ok(()) => {
            staging::set_plan(slots, slot, plan);
            Ok(())
        }
        Err(error) => Err(plans::refused(buffers, error)),
    }
}

/// The checks of the call, all of them those of the loading component: the
/// plan with the segment, or the error as that component gives it.
fn accepted(plan: Option<Plan>, segment: Segment, limits: Limits) -> Result<Plan, CreationError> {
    match loader::validate(plan, Step::Segment(segment), limits) {
        Ok(Accepted::Segment(next)) => Ok(next),
        // The step of a segment gives no other value.
        Ok(_) => Err(CreationError::InvalidState),
        Err(error) => Err(CreationError::Loader(error)),
    }
}

/// The write set of a segment, 1 item: the process slot, for the plan that the
/// caller writes after the write-back at `point`. It changes no count.
fn write(
    objects: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    slot: u32,
    point: FaultPoint,
) -> Result<(), CreationError> {
    let key = WriteKey::Slot(Pool::Process, slot);
    plans::stage(objects, &mut buffers.buffer, key)?;
    let audit = &mut buffers.audit;
    plans::carried(buffers.buffer.commit(objects, audit, point))
}
