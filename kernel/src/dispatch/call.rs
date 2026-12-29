//! The operation of a system call with the values of its arguments.
//!
//! Feature: krepi.kernel.dispatch

/// `dispatch::Call`: an operation of the inventory, `kernel/abi/inventory.toml`,
/// with the values of its argument registers, in their order. The values are
/// those that EL0 passed: the entry of the operation checks them.
// Read by the composition of a transition, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Call {
    /// `yield`, of the scheduler.
    Yield,
    /// `sleep`, of the module `waits`.
    Sleep {
        /// The time at which the thread wakes.
        deadline: u64,
    },
    /// `copy`, of the module `capabilities`.
    Copy {
        /// The handle of the capability.
        source: u64,
        /// The slot of the copy.
        slot: u64,
    },
    /// `derive`, of the module `capabilities`.
    Derive {
        /// The handle of the parent.
        source: u64,
        /// The mask of the rights of the child.
        rights: u64,
        /// The slot of the child.
        slot: u64,
        /// The badge of the child, or 0 for that of the parent.
        badge: u64,
    },
    /// `close`, of the module `capabilities`.
    Close {
        /// The handle of the capability.
        handle: u64,
    },
    /// `revoke`, of the module `capabilities`.
    Revoke {
        /// The handle of the capability whose descendants go.
        handle: u64,
    },
    /// `spawn_segment`, of the module `creation`, whose arguments are the
    /// fields of `loader::Segment`.
    SpawnSegment {
        /// The start of the bytes of the segment in its image.
        offset: u64,
        /// The number of those bytes.
        file_bytes: u64,
        /// The virtual address of the segment.
        address: u64,
        /// The size of the segment in memory, in bytes.
        memory_bytes: u64,
        /// The access of the segment.
        flags: u64,
    },
}
