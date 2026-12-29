//! The staging record of a process slot, with its cursor and the plan of the
//! image that is staged.
//!
//! Feature: krepi.kernel.root
//!
//! The rows of the tables of the kernel root that this module writes are read
//! and written here, each by its slot number; a slot beyond a table has no row,
//! and a write there changes nothing.

use super::RootBoot;
use crate::address_space::{RootPlan, Space};
use crate::context::Context;
use crate::loader::Plan;
use crate::objects::ObjectRef;
use crate::{AmbiguousIfClone, PROCESSES, SlotTables, THREADS};

#[cfg(test)]
mod tests;

/// The staging record of a process slot: the cursor of the creation in
/// progress and the plan of the image that is staged. The fields are private,
/// so only the entries of this module write a record, and the record is
/// neither `Clone` nor `Copy`.
pub(crate) struct Staging {
    /// The cursor, one that is not active when no creation is in progress.
    cursor: Cursor,
    /// Whether a creation is staged. The mark is a field of its own, so that
    /// an empty record is zero in every byte.
    staged: bool,
    /// The plan of the image of that creation, read only when one is staged.
    plan: Plan,
}

/// The cursor of the boot of the root, from its first write-back to its
/// result: the plan and the bases of the pages, the thread, and the page whose
/// mapping comes next.
#[derive(Clone, Copy)]
pub(super) struct Cursor {
    /// Whether a creation is in progress. The mark is a field of its own, so
    /// that an empty record is zero in every byte.
    active: bool,
    /// The root plan.
    pub(super) plan: RootPlan,
    /// The index of the mapping of the page.
    pub(super) mapping: usize,
    /// The number of the page in that mapping.
    pub(super) page: u64,
    /// The physical base of the private allocation.
    pub(super) private_base: u64,
    /// The physical base of the boot bundle.
    pub(super) bundle_base: u64,
    /// The thread of the root.
    pub(super) thread: ObjectRef,
}

// A staging record is neither `Clone` nor `Copy`: with a copy, two cursors of
// one creation could diverge, and a plan be given twice.
const _: () = <Staging as AmbiguousIfClone<_>>::CHECK;

impl Staging {
    /// The empty record: no creation is staged or in progress. Every field is
    /// 0.
    pub(crate) const EMPTY: Staging = Staging {
        cursor: IDLE,
        staged: false,
        plan: Plan::new(0, 0, 0),
    };

    /// Whether a creation is in progress in the process slot, which has not
    /// given its result.
    pub(crate) fn in_progress(&self) -> bool {
        self.cursor.active
    }
}

/// The cursor of an empty record.
const IDLE: Cursor = Cursor {
    active: false,
    plan: RootPlan::EMPTY,
    mapping: 0,
    page: 0,
    private_base: 0,
    bundle_base: 0,
    thread: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
};

/// The cursor at the first page of the plan.
pub(super) fn first(boot: &RootBoot, thread: ObjectRef) -> Cursor {
    Cursor {
        active: true,
        plan: boot.plan,
        mapping: 0,
        page: 0,
        private_base: boot.private_base,
        bundle_base: boot.bundle_base,
        thread,
    }
}

/// The cursor of the process slot, or none.
pub(super) fn cursor_at(slots: &SlotTables, slot: u32) -> Option<Cursor> {
    let index = slot as usize;
    if index >= PROCESSES {
        return None;
    }
    let cursor = slots.staging[index].cursor;
    if cursor.active { Some(cursor) } else { None }
}

/// Writes the cursor of the process slot.
pub(super) fn set_cursor(slots: &mut SlotTables, slot: u32, cursor: Cursor) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].cursor = cursor;
    }
}

/// Empties the staging record of the process slot.
pub(super) fn clear(slots: &mut SlotTables, slot: u32) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index] = Staging::EMPTY;
    }
}

/// The plan that the process slot has staged, or none. A record that holds a
/// cursor is answered as an empty one.
pub(super) fn plan_at(slots: &SlotTables, slot: u32) -> Option<Plan> {
    let index = slot as usize;
    if index >= PROCESSES {
        return None;
    }
    if slots.staging[index].cursor.active || !slots.staging[index].staged {
        return None;
    }
    Some(slots.staging[index].plan)
}

/// Writes the plan of the creation that the process slot has staged.
pub(super) fn set_plan(slots: &mut SlotTables, slot: u32, plan: Plan) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].plan = plan;
        slots.staging[index].staged = true;
    }
}

/// Writes the process of the thread slot.
pub(super) fn set_process(slots: &mut SlotTables, slot: u32, process: ObjectRef) {
    let index = slot as usize;
    if index < THREADS {
        slots.processes[index] = Some(process);
    }
}

/// Writes the address space of the process slot.
pub(super) fn set_space(slots: &mut SlotTables, slot: u32, space: Space) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.spaces[index] = Some(space);
    }
}

/// Writes the initial context of the thread slot, whose thread starts at
/// `entry` with the stack pointer `top`.
pub(super) fn set_context(slots: &mut SlotTables, slot: u32, entry: u64, top: u64) {
    let index = slot as usize;
    if index < THREADS {
        slots.contexts[index] = Context::new(entry, top);
    }
}
