//! The test image of budgets, scheduling, calls and waits on QEMU virt: it boots the
//! root program `budget-schedule` of the EL0 test harness, which creates its children
//! and, with them, checks the schedule, the calls and the waits at EL0, as `dispatch`
//! boots its own.
//!
//! Feature: krepi.kernel.scheduling
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//!
//! The image boots on the capacity record of the board, and its records before the entry
//! to EL0 are those of `root-boot`. By the entries from EL0, which the module `periods`
//! records, it makes the self-checks `exhausted` and `control-reserve` at the end. The
//! header of the program states the others. On the host the image is an empty program.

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
use krepi_qemu_virt::object_table::DEFAULT_CAPACITIES as CAPACITIES;

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
