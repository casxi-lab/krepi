//! The test image of the operations on private memory on QEMU virt: it boots the
//! root program `vm` of the EL0 test harness, which reserves, commits, changes, gives
//! back and releases memory at EL0, as `dispatch` boots its own.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The image boots on a capacity record of its own: that of the board with 288
//! committed pages for the root and at most 256 for each process, so that the cap is
//! the limit that the program meets, and with 8 regions for each process. Its records
//! before the entry to EL0 are those of `root-boot`, and the program ends the case.
//!
//! It has three things beside the other images of its kind, for its program alone. It
//! fills the frames of the page pool with a pattern before it carves them, so a page
//! that reads 0 has been zeroed by the kernel. It takes a user fault that the program
//! has armed, one for each arming and only a data or an instruction fault by the
//! translation or by the access, and gives its cause and its address back; the core
//! gets every other one and halts. And it holds a release up at its first entry, so
//! that a timer interrupt is certain between its first entry and its last:
//!
//! - The hold lasts twice the budget of the thread in a period, counted on the virtual
//!   counter. The core reads the time after it, so it charges the thread with at least
//!   that at the end of the first step. The thread had at most one budget before, and
//!   the first new period in between gives it at most one more; a further one comes only
//!   after a whole period, which is longer than two budgets. So the thread has no
//!   budget left, nor has any other, and the core gives the wait of the CPU for the
//!   next period instead of a return.
//! - The release has 4 steps for 256 pages and enters by the same `SVC` again for each,
//!   so the second entry comes only after a return, and that only after the wait. The
//!   timer alone ends the wait, since no other interrupt is enabled.
//!
//! The number of the interrupts is a counter of the board, which grows only when the
//! CPU has taken one, not when a deadline passes. The image reads it at each entry of
//! the release, before the core gets the entry. The evidence is the difference of the
//! reads at the last entry and at the first: the release still has its last step to
//! make at the former, so no interrupt after its end is in the difference.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
// As in `root-boot`, the functions for a process that an image creates and
// returns to have no caller here.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[allow(dead_code)]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[path = "el0/kernel.rs"]
mod kernel;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[path = "common/stack.rs"]
mod stack;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_qemu_virt::object_table::{DEFAULT_CAPACITIES, Record};

/// The capacity record of the image. The program `vm` holds the limits that the root
/// has with it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const CAPACITIES: Record = Record {
    root_vm_pages: 288,
    vm_page_cap: 256,
    vm_regions: 8,
    ..DEFAULT_CAPACITIES
};

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
