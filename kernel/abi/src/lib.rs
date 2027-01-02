//! The krepi system call ABI.
//!
//! Feature: krepi.kernel.dispatch
//!
//! This crate is the only crate of the kernel workspace that user space may
//! depend on. It holds constants alone. A call is `svc #0` with [`VERSION`] in
//! `x7`, an [`operation`] in `x8`, its arguments from `x0` on and 0 in the rest
//! of `x0` to `x6`. It gives a [`status`] in `x0` and its results from `x1` on.
//! The version, the operations, the statuses, the classes, what is fixed in a new
//! process and the public constants of arguments and results, from [`TRANSFER_MOVE`]
//! to [`FAULT_HAS_ADDRESS`], are those of the inventory,
//! `kernel/abi/inventory.toml`; the other constants are those of the core.

#![no_std]

/// The major version of the ABI.
pub const VERSION: u64 = 1;

/// The start of the image window, at which a program links its image.
pub const IMAGE_BASE: u64 = 0x40_2000_0000;

/// The slot of the table of a new process that holds its capability to itself.
pub const PROCESS_SLOT: u64 = 0;

/// The slot of the table of a new process that holds its capability to its
/// thread.
pub const THREAD_SLOT: u64 = 1;

/// The capabilities that a creation grants its child at most, beside those of
/// the two slots above.
pub const SPAWN_GRANTS: u64 = 4;

/// The most pages of one `COMMIT`, `DECOMMIT` or `MPROTECT`.
pub const MAX_CALL_PAGES: u64 = 512;

/// The bit of `rights_and_mode` of a `CALL` that moves the capability `source`, of
/// which the receiver gets a copy without it. The other bits are the mask of the rights.
pub const TRANSFER_MOVE: u64 = 1 << 32;

/// The positions of the wait set of a thread, from 0.
pub const WAIT_SET_SOURCES: u64 = 4;

/// The most registrations of `WATCH` with a process, one of them for its creator alone.
pub const WATCH_SLOTS: u64 = 4;

/// The selector of a `QUERY` for a `STATE_` value, a `REASON_` value, the exit code and
/// the CPU time in ticks of `CNTVCT_EL0`.
pub const QUERY_STATE: u64 = 0;
/// The selector of a `QUERY` for a `CAUSE_` value, `FAULT_` bits, the bits of `EC` of
/// `ESR_EL1` and the address of the access, each 0 for a process without a fault.
pub const QUERY_FAULT: u64 = 1;

/// The process has not ended.
pub const STATE_ALIVE: u64 = 0;
/// The process has ended, and a `KILL` has still to take back what it has.
pub const STATE_DYING: u64 = 1;
/// The process has ended, and its creator can reap it.
pub const STATE_DEAD: u64 = 2;

/// The process has not ended.
pub const REASON_NONE: u64 = 0;
/// The process called `EXIT`.
pub const REASON_EXITED: u64 = 1;
/// A `KILL` of the process or of its creator ended it.
pub const REASON_KILLED: u64 = 2;
/// A fault of its thread ended the process.
pub const REASON_FAULTED: u64 = 3;

/// An access to data at an address without a mapping.
pub const CAUSE_DATA_TRANSLATION: u64 = 1;
/// An access to data that the mapping does not allow.
pub const CAUSE_DATA_PERMISSION: u64 = 2;
/// The fetch of an instruction at an address without a mapping.
pub const CAUSE_INSTRUCTION_TRANSLATION: u64 = 3;
/// The fetch of an instruction that the mapping does not allow.
pub const CAUSE_INSTRUCTION_PERMISSION: u64 = 4;
/// A misaligned access, program counter or stack pointer.
pub const CAUSE_ALIGNMENT: u64 = 5;
/// An undefined instruction.
pub const CAUSE_UNDEFINED: u64 = 6;
/// An instruction or a register that the kernel keeps from programs.
pub const CAUSE_TRAPPED_ACCESS: u64 = 7;
/// `BRK`.
pub const CAUSE_BREAKPOINT: u64 = 8;
/// Any other exception, or saved registers that the kernel refuses, without bits of `EC`.
pub const CAUSE_OTHER: u64 = 9;

/// The flag of a fault with the bits of `EC`, which can be 0.
pub const FAULT_HAS_CLASS: u64 = 1;
/// The flag of a fault with an address.
pub const FAULT_HAS_ADDRESS: u64 = 2;

/// The numbers of the operations, with their arguments in order.
pub mod operation {
    /// Lets another thread run.
    pub const YIELD: u64 = 0x0001;
    /// Sleeps until the time `deadline`, in ticks of `CNTVCT_EL0`. Its end is a
    /// success, `OK`, and not `TIMED_OUT`.
    pub const SLEEP: u64 = 0x0002;
    /// Copies the capability `source` into the slot `slot`; gives the handle.
    pub const COPY: u64 = 0x0010;
    /// Derives a capability from `source` with the rights of the mask `rights`
    /// into `slot`, with `badge`, or 0 to keep the badge; gives the handle.
    pub const DERIVE: u64 = 0x0011;
    /// Deletes the capability `handle`. The close of a reply capability ends its call.
    pub const CLOSE: u64 = 0x0012;
    /// Withdraws every capability derived from `handle`, and ends the calls and waits
    /// that go through one of them with `REVOKED`.
    pub const REVOKE: u64 = 0x0013;
    /// Creates an endpoint bound to the thread of the capability `thread`, by the
    /// right `create` of the caller to its own process, with its first capability
    /// in `slot`; gives the handle.
    pub const CREATE_ENDPOINT: u64 = 0x0020;
    /// Creates a notification, by `create`, with its first capability in `slot`;
    /// gives the handle.
    pub const CREATE_NOTIFICATION: u64 = 0x0021;
    /// Stages the creation of a child, by `create`: `slots_and_masks`, the slots
    /// of the caller for the child and for its thread, 16 bits each, and the
    /// rights of the child to itself and to its thread, 5 bits each; `page_shares`
    /// of committed pages and of private pages of its image, 32 bits each;
    /// `object_shares` of child processes, endpoints and notifications, 21 bits
    /// each; and `image`, its index in the boot bundle. The fields of a register
    /// are in this order from bit 0 on.
    pub const SPAWN_BEGIN: u64 = 0x0022;
    /// Adds a segment to the staged image: `offset`, `file_bytes`, `address`,
    /// `memory_bytes`, and `flags`, one of [`segment`](super::segment).
    pub const SPAWN_SEGMENT: u64 = 0x0023;
    /// Adds to the staged creation a copy of the capability `source` with the
    /// rights of the mask `rights`, for the slot `slot` of the child.
    pub const SPAWN_GRANT: u64 = 0x0024;
    /// Creates the staged child, by `create`, with a thread that starts at `entry`:
    /// `class_and_ceiling`, the class of the thread and then its ceiling, 8 bits each
    /// from bit 0 on, each one of [`class`](super::class); and `amount_control`,
    /// `amount_interactive` and `amount_background`, the ticks of each class in a
    /// period that the thread of the caller gives it. Gives the handles of the caller
    /// to the child and to its thread.
    pub const SPAWN_COMMIT: u64 = 0x0025;
    /// Discards the staged creation.
    pub const SPAWN_ABORT: u64 = 0x0026;
    /// Calls the endpoint `endpoint` with the words `word0` and `word1` and waits for
    /// the reply until the time `deadline`, 0 for no limit; gives its two words. The
    /// receiver gets the capability `source` with the rights of `rights_and_mode`, a
    /// mask with [`TRANSFER_MOVE`](super::TRANSFER_MOVE) or without it, or none when both
    /// are 0. After `TIMED_OUT`, `PEER_CLOSED` or `REVOKED` it may have got the call.
    pub const CALL: u64 = 0x0030;
    /// Receives a call from the endpoint `endpoint`, which is bound to the calling
    /// thread, until `deadline`, 0 for no limit, with its capabilities in the empty
    /// slots `reply_slot` and `transfer_slot`. Gives the handle of the reply, the badge,
    /// the two words, and the handle of the transferred capability, or 0.
    pub const RECEIVE: u64 = 0x0031;
    /// Replies to the call of the capability `reply`, which goes, with `word0` and
    /// `word1`.
    pub const REPLY: u64 = 0x0032;
    /// Adds the bits `bits`, not 0, to those of the notification `notification`.
    pub const SIGNAL: u64 = 0x0040;
    /// Waits until the notification `notification` has bits, until `deadline`, 0 for no
    /// limit; takes and gives all of them.
    pub const WAIT: u64 = 0x0041;
    /// Registers the notification or the endpoint `source` at `position` of the wait
    /// set of the caller, one of [`WAIT_SET_SOURCES`](super::WAIT_SET_SOURCES).
    pub const WAIT_SET_ADD: u64 = 0x0042;
    /// Ends the registration at `position`.
    pub const WAIT_SET_REMOVE: u64 = 0x0043;
    /// Waits until a source of the wait set has bits or a call, or is gone, until
    /// `deadline`, 0 for no limit. Gives the ready positions, whose bits and calls stay,
    /// and the removed ones, whose registrations have ended: bit `i` is the position `i`.
    pub const WAIT_SET_WAIT: u64 = 0x0044;
    /// Reserves a region of `pages` pages of 4 KiB at `address`, or where the kernel
    /// chooses for the address 0; gives its start. No page of it can be used before it
    /// is committed.
    pub const RESERVE: u64 = 0x0050;
    /// Gives each of the `pages` pages from `address`, all in one region, memory that
    /// can be read and written and holds 0.
    pub const COMMIT: u64 = 0x0051;
    /// Takes the memory of each of the `pages` pages from `address` back, all in one
    /// region, which stays reserved. What they hold is lost.
    pub const DECOMMIT: u64 = 0x0052;
    /// Gives each of the `pages` committed pages from `address`, all in one region, the
    /// access `protection`, bits of [`protection`](super::protection).
    pub const MPROTECT: u64 = 0x0053;
    /// Releases the region that starts at `address`, with the memory of its pages.
    pub const RELEASE: u64 = 0x0054;
    /// Ends the process of the caller with the exit code `code`, of at most 32 bits; that
    /// of the first process halts the system. A success does not return.
    pub const EXIT: u64 = 0x0060;
    /// Ends the process `process`, if it has not ended, and takes back what it has, its
    /// children too. `INVALID_HANDLE`, `OBJECT_GONE` and `REVOKED` can come after a part of
    /// this. It does not return to a caller that it ends, and halts for the first process.
    pub const KILL: u64 = 0x0061;
    /// Gives what `selector`, [`QUERY_STATE`](super::QUERY_STATE) or
    /// [`QUERY_FAULT`](super::QUERY_FAULT), asks of the process `process`.
    pub const QUERY: u64 = 0x0062;
    /// Removes the process `process`, a child of the caller that is
    /// [`STATE_DEAD`](super::STATE_DEAD), and gives its shares back to the caller.
    pub const REAP: u64 = 0x0063;
    /// Adds the bits `bits`, not 0, to those of the notification `notification` once,
    /// when the process `process` ends, or now if it has ended.
    pub const WATCH: u64 = 0x0064;
}

/// The statuses. The value 12 is not used.
pub mod status {
    /// The call has succeeded.
    pub const OK: u64 = 0;
    /// A capability lacks a right, or the caller may not do this.
    pub const PERMISSION_DENIED: u64 = 1;
    /// A handle names no capability of the caller.
    pub const INVALID_HANDLE: u64 = 2;
    /// An argument has a form or a range that the operation refuses, or names
    /// memory outside the regions of the caller, or a register that must be 0 is
    /// not.
    pub const INVALID_ARGUMENT: u64 = 3;
    /// The kernel does not serve the version in `x7`.
    pub const UNSUPPORTED_VERSION: u64 = 4;
    /// The immediate is not 0, or `x8` is the number of no operation.
    pub const UNSUPPORTED_OPERATION: u64 = 5;
    /// A capacity that the callers share is used up, a process has the most watchers, or
    /// a chain of derivations or of loans would be too long.
    pub const NO_CAPACITY: u64 = 6;
    /// The state of an object, a process, a capability, a slot, a reply, a wait set, a staged
    /// image or a page does not allow the operation, or no room for a region is free
    /// where the caller asks for it.
    pub const INVALID_STATE: u64 = 7;
    /// The object of a capability no longer exists.
    pub const OBJECT_GONE: u64 = 8;
    /// The quota of the caller, the cap of its committed pages, its page tables or
    /// its regions are used up, or a class, a ceiling or an amount is above that of
    /// the caller, or the generations of a capability slot, a wait or a reply are
    /// used up. For an end beyond 64 bits the status is [`INVALID_ARGUMENT`].
    pub const OVERFLOW: u64 = 9;
    /// The object of a capability is of another kind.
    pub const WRONG_TYPE: u64 = 10;
    /// The deadline of a wait has passed.
    pub const TIMED_OUT: u64 = 11;
    /// The other side of a call, or the owner of what a wait is on, is gone.
    pub const PEER_CLOSED: u64 = 13;
    /// The call is to the calling thread itself or would close a cycle of calls.
    pub const DEADLOCK: u64 = 14;
    /// A capability that the operation names, or on which its wait rests, was revoked.
    pub const REVOKED: u64 = 15;
}

/// The classes of the threads, from the lowest on.
pub mod class {
    /// The lowest class.
    pub const BACKGROUND: u64 = 0;
    /// The middle class.
    pub const INTERACTIVE: u64 = 1;
    /// The highest class.
    pub const CONTROL: u64 = 2;
}

/// The access of a segment: the flags of an ELF program header. They are not the
/// bits of a [`protection`].
pub mod segment {
    /// Read.
    pub const READ: u64 = 4;
    /// Read and execute.
    pub const READ_EXECUTE: u64 = 5;
    /// Read and write.
    pub const READ_WRITE: u64 = 6;
}

/// The bits of a protection of `MPROTECT`. They are not those of a [`segment`]:
/// read and execute have each other's value.
pub mod protection {
    /// Read, which every protection has.
    pub const READ: u64 = 1;
    /// Write.
    pub const WRITE: u64 = 2;
    /// Execute, which the kernel refuses: with `PERMISSION_DENIED` beside `READ`, and
    /// with `INVALID_ARGUMENT` without it.
    pub const EXECUTE: u64 = 4;
}

/// The rights of a capability, bits of a mask. The kind of the object gives
/// bits 0 and 1 their meaning, so rights of different kinds have one value: in
/// the mask of a notification, [`SEND`](right::SEND) is
/// [`SIGNAL`](right::SIGNAL). The kind also says which of the other bits a
/// capability can have: all three for a process, `GRANT` and `REVOKE` for a
/// thread, an endpoint, a notification and a device grant, and none for the
/// device directory and a reply.
pub mod right {
    /// Query a process, a thread or the device directory, and watch a process.
    pub const OBSERVE: u64 = 1;
    /// Call an endpoint.
    pub const SEND: u64 = 1;
    /// Reply to a call.
    pub const REPLY: u64 = 1;
    /// Signal a notification.
    pub const SIGNAL: u64 = 1;
    /// Map the window of a device grant.
    pub const MAP: u64 = 1;
    /// Kill and reap a process, or bind a thread to an endpoint.
    pub const CONTROL: u64 = 2;
    /// Receive from an endpoint.
    pub const RECEIVE: u64 = 2;
    /// Wait on a notification.
    pub const WAIT: u64 = 2;
    /// Create device grants from the device directory.
    pub const ISSUE: u64 = 2;
    /// Bind and acknowledge the interrupt of a device grant.
    pub const INTERRUPT: u64 = 2;
    /// Copy, derive and transfer the capability.
    pub const GRANT: u64 = 4;
    /// Revoke what is derived from the capability.
    pub const REVOKE: u64 = 8;
    /// Create processes, endpoints and notifications through a process.
    pub const CREATE: u64 = 16;
}
