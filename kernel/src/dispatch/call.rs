//! The operation of a system call with the values of its arguments.
//!
//! Feature: krepi.kernel.dispatch

/// `dispatch::Call`: an operation of the inventory, `kernel/abi/inventory.toml`,
/// with the values of its argument registers, in their order. The values are
/// those that EL0 passed: the entry of the operation checks them.
// The variants have the names of the operations, `call` among them.
#[allow(clippy::enum_variant_names)]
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
    /// `create_endpoint`, of the module `creation`.
    CreateEndpoint {
        /// The handle of the creation right of the caller.
        create: u64,
        /// The handle of the thread to which the endpoint is bound.
        thread: u64,
        /// The slot of the first capability of the endpoint.
        slot: u64,
    },
    /// `create_notification`, of the module `creation`.
    CreateNotification {
        /// The handle of the creation right of the caller.
        create: u64,
        /// The slot of the first capability of the notification.
        slot: u64,
    },
    /// `spawn_begin`, of the module `creation`, which takes the fields of its
    /// packed registers apart.
    SpawnBegin {
        /// The handle of the creation right of the caller.
        create: u64,
        /// The slots of the table of the caller for the capabilities to the child
        /// and to its thread, and the rights of the child to both.
        slots_and_masks: u64,
        /// The shares of the two kinds of pages.
        page_shares: u64,
        /// The shares of the three kinds of objects.
        object_shares: u64,
        /// The index of the image in the directory of the boot bundle.
        image: u64,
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
    /// `spawn_grant`, of the module `creation`.
    SpawnGrant {
        /// The handle of the capability of the caller.
        source: u64,
        /// The mask of the rights of the copy.
        rights: u64,
        /// The slot of the table of the child.
        slot: u64,
    },
    /// `spawn_commit`, of the module `creation`.
    SpawnCommit {
        /// The handle of the creation right of the caller.
        create: u64,
        /// The virtual address of the first instruction of the child.
        entry: u64,
        /// The class of the thread of the child and its ceiling.
        class_and_ceiling: u64,
        /// The ticks of the class control that the thread receives.
        amount_control: u64,
        /// Those of the class interactive.
        amount_interactive: u64,
        /// Those of the class background.
        amount_background: u64,
    },
    /// `spawn_abort`, of the module `creation`.
    SpawnAbort,
    /// `call`, of the module `ipc`.
    Call {
        /// The handle of the endpoint.
        endpoint: u64,
        /// The first word of the message.
        word0: u64,
        /// The second word.
        word1: u64,
        /// The time at which the call ends at the latest, or 0 for none.
        deadline: u64,
        /// The handle of the capability to transfer, or 0 for no transfer.
        source: u64,
        /// The mask of the rights that the receiver gets, with the bit of a move,
        /// or 0 for no transfer.
        rights_and_mode: u64,
    },
    /// `receive`, of the module `ipc`.
    Receive {
        /// The handle of the endpoint.
        endpoint: u64,
        /// The time at which the receive ends at the latest, or 0 for none.
        deadline: u64,
        /// The slot of the reply capability.
        reply_slot: u64,
        /// The slot of a transferred capability.
        transfer_slot: u64,
    },
    /// `reply`, of the module `ipc`.
    Reply {
        /// The handle of the reply capability.
        reply: u64,
        /// The first word of the message.
        word0: u64,
        /// The second word.
        word1: u64,
    },
    /// `signal`, of the module `waits`.
    Signal {
        /// The handle of the notification.
        notification: u64,
        /// The bits that its word takes.
        bits: u64,
    },
    /// `wait`, of the module `waits`.
    Wait {
        /// The handle of the notification.
        notification: u64,
        /// The time at which the wait ends at the latest, or 0 for none.
        deadline: u64,
    },
    /// `wait_set_add`, of the module `waits`.
    WaitSetAdd {
        /// The position of the wait set of the caller.
        position: u64,
        /// The handle of the notification or of the endpoint.
        source: u64,
    },
    /// `wait_set_remove`, of the module `waits`.
    WaitSetRemove {
        /// The position of the wait set of the caller.
        position: u64,
    },
    /// `wait_set_wait`, of the module `waits`.
    WaitSetWait {
        /// The time at which the wait ends at the latest, or 0 for none.
        deadline: u64,
    },
    /// `reserve`, of the module `vm`.
    Reserve {
        /// The address of the region, or 0 for a place that the kernel chooses.
        address: u64,
        /// The pages of the region.
        pages: u64,
    },
    /// `commit`, of the module `vm`.
    Commit {
        /// The address of the first page.
        address: u64,
        /// The number of the pages.
        pages: u64,
    },
    /// `decommit`, of the module `vm`.
    Decommit {
        /// The address of the first page.
        address: u64,
        /// The number of the pages.
        pages: u64,
    },
    /// `mprotect`, of the module `vm`.
    Mprotect {
        /// The address of the first page.
        address: u64,
        /// The number of the pages.
        pages: u64,
        /// The access that the pages get, whose bits are not those of the flags of
        /// a segment.
        protection: u64,
    },
    /// `release`, of the module `vm`.
    Release {
        /// The address of the region.
        address: u64,
    },
    /// `exit`, of the module `lifecycle`.
    Exit {
        /// The exit code.
        code: u64,
    },
    /// `kill`, of the module `lifecycle`.
    Kill {
        /// The handle of the process.
        process: u64,
    },
    /// `query`, of the module `lifecycle`.
    Query {
        /// The handle of the process.
        process: u64,
        /// What the call asks for: 0 for the state, 1 for the fault.
        selector: u64,
    },
    /// `reap`, of the module `lifecycle`.
    Reap {
        /// The handle of the process.
        process: u64,
    },
    /// `watch`, of the module `lifecycle`.
    Watch {
        /// The handle of the process.
        process: u64,
        /// The handle of the notification that its end signals.
        notification: u64,
        /// The bits of the signal.
        bits: u64,
    },
}
