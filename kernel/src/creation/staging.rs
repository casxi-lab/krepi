//! The staging record of a process slot: its cursor, and what is staged of a
//! child, the request, the plan of its image and the grants.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! The rows of the tables of the kernel root that this module writes are read
//! and written here, each by its slot number; a slot beyond a table has no row,
//! and a write there changes nothing.

use super::{RootBoot, SPAWN_GRANTS};
use crate::address_space::{RootPlan, Space};
use crate::capabilities::Handle;
use crate::context::Context;
use crate::loader::{Plan, Segment};
use crate::objects::{Limits, ObjectRef};
use crate::{AmbiguousIfClone, PROCESSES, SlotTables, THREADS};

#[cfg(test)]
mod tests;

/// The staging record of a process slot: the cursor of the creation in
/// progress, and the request, the plan of the image and the grants of the
/// creation that is staged. The fields are private, so only the entries of this
/// module write a record, and the record is neither `Clone` nor `Copy`.
pub(crate) struct Staging {
    /// The cursor, one that is not active when no creation is in progress.
    cursor: Cursor,
    /// Whether a creation is staged. The mark is a field of its own, so that
    /// an empty record is zero in every byte.
    staged: bool,
    /// The plan of the image of that creation, read only when one is staged.
    plan: Plan,
    /// The request of that creation, read only when one is staged.
    request: Request,
    /// The grants of that creation, read only when one is staged.
    grants: Grants,
}

/// What the registers of `spawn_begin` ask for.
#[derive(Clone, Copy)]
pub(super) struct Request {
    /// The slot of the table of the creator for the capability to the child.
    pub(super) process_slot: u64,
    /// The slot of that table for the capability to the thread of the child.
    pub(super) thread_slot: u64,
    /// The rights of the child to itself, or 0 for no capability.
    pub(super) process_mask: u64,
    /// The rights of the child to its thread, or 0 for no capability.
    pub(super) thread_mask: u64,
    /// The shares of the child.
    pub(super) shares: Limits,
}

/// A capability of the creator that the commit copies to the child.
#[derive(Clone, Copy)]
pub(super) struct Grant {
    /// The handle of the source in the table of the creator.
    pub(super) source: u64,
    /// The rights of the copy, or 0 for no capability.
    pub(super) rights: u64,
    /// The slot of the table of the child.
    pub(super) slot: u64,
}

/// The staged grants, in the order of their calls.
#[derive(Clone, Copy)]
pub(super) struct Grants {
    /// The grants, the first `count` used.
    items: [Grant; SPAWN_GRANTS],
    /// The number of the grants, at most `SPAWN_GRANTS`.
    count: usize,
}

/// The cursor of the boot of the root or of the commit of a child, from its first
/// write-back to its result: the plan and the bases of the pages, the thread, and
/// the page whose plan comes next; and of a commit the child, its entry, the two
/// handles of its result and the frame of the first private page without a mapping
/// plan.
#[derive(Clone, Copy)]
pub(super) struct Cursor {
    /// Whether a creation is in progress. The mark is a field of its own, so
    /// that an empty record is zero in every byte.
    active: bool,
    /// The root plan; that of a child is staged beside the cursor, and this one
    /// empty.
    pub(super) plan: RootPlan,
    /// The index of the mapping of the page, or of the segment of a child, whose
    /// stack comes after its last segment.
    pub(super) mapping: usize,
    /// The number of the page in that mapping.
    pub(super) page: u64,
    /// Whether the copy of the bytes of the file into that page has been given.
    pub(super) copied: bool,
    /// The physical base of the private allocation of the root.
    pub(super) private_base: u64,
    /// The physical base of the boot bundle.
    pub(super) bundle_base: u64,
    /// The new thread.
    pub(super) thread: ObjectRef,
    /// The child, or a reference of zeros at the boot of the root.
    pub(super) child: ObjectRef,
    /// The handles of the creator to the child and to its thread, as the commit
    /// installed them.
    pub(super) handles: [Handle; 2],
    /// The virtual address of the first instruction of the child.
    pub(super) entry: u64,
    /// The physical address of the frame of the first private page of the child
    /// that has no mapping plan yet, or 0 after the last.
    pub(super) frame: u64,
}

impl Cursor {
    /// Whether the creation is the commit of a child. The generation of an object
    /// is not 0, so the reference of zeros names none.
    pub(super) fn is_commit(&self) -> bool {
        self.child.generation != 0
    }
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
        request: NO_REQUEST,
        grants: NO_GRANTS,
    };

    /// Whether a creation is in progress in the process slot, which has not
    /// given its result.
    pub(crate) fn in_progress(&self) -> bool {
        self.cursor.active
    }
}

/// The request of an empty record.
const NO_REQUEST: Request = Request {
    process_slot: 0,
    thread_slot: 0,
    process_mask: 0,
    thread_mask: 0,
    shares: Limits {
        child_processes: 0,
        endpoints: 0,
        notifications: 0,
        committed_pages: 0,
        loaded_pages: 0,
    },
};

/// The place of a grant that is not staged.
const NO_GRANT: Grant = Grant {
    source: 0,
    rights: 0,
    slot: 0,
};

/// The grants of an empty record and of a creation that begins.
pub(super) const NO_GRANTS: Grants = Grants {
    items: [NO_GRANT; SPAWN_GRANTS],
    count: 0,
};

impl Grants {
    /// Whether a grant has the slot of the table of the child.
    pub(super) fn holds(&self, slot: u64) -> bool {
        let mut index = 0;
        while index < self.count && index < SPAWN_GRANTS {
            if self.items[index].slot == slot {
                return true;
            }
            index += 1;
        }
        false
    }

    /// The grant at the place, or one without a right beyond the last.
    pub(super) fn at(&self, index: usize) -> Grant {
        if index < self.count && index < SPAWN_GRANTS {
            self.items[index]
        } else {
            NO_GRANT
        }
    }

    /// The grants with one of these values after them, or none when they are
    /// `SPAWN_GRANTS` already.
    pub(super) fn add(self, source: u64, rights: u64, slot: u64) -> Option<Grants> {
        let count = self.count;
        if count >= SPAWN_GRANTS {
            return None;
        }
        let mut next = self;
        next.items[count] = Grant {
            source,
            rights,
            slot,
        };
        next.count = count + 1;
        Some(next)
    }
}

/// A reference of zeros, which names no object.
const NO_OBJECT: ObjectRef = ObjectRef {
    pool: 0,
    slot: 0,
    generation: 0,
};

/// The cursor of an empty record.
const IDLE: Cursor = Cursor {
    active: false,
    plan: RootPlan::EMPTY,
    mapping: 0,
    page: 0,
    copied: false,
    private_base: 0,
    bundle_base: 0,
    thread: NO_OBJECT,
    child: NO_OBJECT,
    handles: [Handle(0); 2],
    entry: 0,
    frame: 0,
};

/// The cursor of the boot of the root at the first page of the plan.
pub(super) fn first(boot: &RootBoot, thread: ObjectRef) -> Cursor {
    Cursor {
        active: true,
        plan: boot.plan,
        private_base: boot.private_base,
        bundle_base: boot.bundle_base,
        thread,
        ..IDLE
    }
}

/// The cursor of a commit at the first page of the staged plan, before the takes
/// of the frames: the child with its thread, the handles of the creator to the two,
/// the entry, and the physical base of the boot bundle.
pub(super) fn first_of_child(
    child: ObjectRef,
    thread: ObjectRef,
    handles: [Handle; 2],
    entry: u64,
    bundle_base: u64,
) -> Cursor {
    Cursor {
        active: true,
        bundle_base,
        thread,
        child,
        handles,
        entry,
        ..IDLE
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

/// Writes the frame of the cursor of the process slot.
pub(super) fn set_frame(slots: &mut SlotTables, slot: u32, frame: u64) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].cursor.frame = frame;
    }
}

/// Empties the staging record of the process slot.
pub(super) fn clear(slots: &mut SlotTables, slot: u32) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index] = Staging::EMPTY;
    }
}

/// Whether the record of the process slot is empty, as that of a slot beyond the
/// table is: it holds no cursor and nothing is staged.
pub(super) fn is_empty(slots: &SlotTables, slot: u32) -> bool {
    let index = slot as usize;
    if index >= PROCESSES {
        return true;
    }
    !slots.staging[index].cursor.active && !slots.staging[index].staged
}

/// Stages the creation of the request with the plan of its image and without a
/// grant, in the record of the process slot, which holds no cursor. The fields
/// are written one by one, so that no record lies on the stack.
pub(super) fn begin(slots: &mut SlotTables, slot: u32, request: Request, plan: Plan) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].plan = plan;
        slots.staging[index].request = request;
        slots.staging[index].grants = NO_GRANTS;
        slots.staging[index].staged = true;
    }
}

/// The request that the process slot has staged, or none. A record that holds a
/// cursor is answered as an empty one.
pub(super) fn request_at(slots: &SlotTables, slot: u32) -> Option<Request> {
    let index = slot as usize;
    if index >= PROCESSES {
        return None;
    }
    if slots.staging[index].cursor.active || !slots.staging[index].staged {
        return None;
    }
    Some(slots.staging[index].request)
}

/// The grants that the process slot has staged, or none when it has staged no
/// creation. A record that holds a cursor is answered as an empty one.
pub(super) fn grants_at(slots: &SlotTables, slot: u32) -> Option<Grants> {
    let index = slot as usize;
    if index >= PROCESSES {
        return None;
    }
    if slots.staging[index].cursor.active || !slots.staging[index].staged {
        return None;
    }
    Some(slots.staging[index].grants)
}

/// Writes the grants of the creation that the process slot has staged.
pub(super) fn set_grants(slots: &mut SlotTables, slot: u32, grants: Grants) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].grants = grants;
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

/// What the plans of a commit take from the plan of the image that lies beside the
/// cursor of the process slot: the offset of the image in the boot bundle, and the
/// segment at the place, or none beyond the last.
pub(super) fn segment_at(slots: &SlotTables, slot: u32, place: usize) -> (u64, Option<Segment>) {
    let index = slot as usize;
    if index >= PROCESSES {
        return (0, None);
    }
    let plan = slots.staging[index].plan;
    (plan.offset(), plan.segment(place))
}

/// Writes the plan of the creation that the process slot has staged.
pub(super) fn set_plan(slots: &mut SlotTables, slot: u32, plan: Plan) {
    let index = slot as usize;
    if index < PROCESSES {
        slots.staging[index].plan = plan;
        slots.staging[index].staged = true;
    }
}

/// The process of the thread slot, or none for a slot without a thread.
pub(super) fn process_at(slots: &SlotTables, slot: u32) -> Option<ObjectRef> {
    let index = slot as usize;
    if index < THREADS {
        slots.processes[index]
    } else {
        None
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
