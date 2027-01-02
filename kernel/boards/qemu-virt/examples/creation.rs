//! The test image of the creation operations on QEMU virt: it boots the root
//! program `creation` of the EL0 test harness, which creates endpoints,
//! notifications and two children at EL0, as `dispatch` boots its own. The boot
//! bundle holds two images for a child, of which the kernel refuses the segments of
//! one. The children report self-checks as the root does, get their start information
//! from it by a call and exit, and the root reaps them.
//!
//! Feature: krepi.kernel.creation
//!
//! The image boots on a capacity record of its own: that of the board with pools
//! of 6 endpoints and 8 notifications, of each of which one slot is the control
//! reserve. So the root reaches its limits, 5 and 7, long before the 254 slots
//! that its boot leaves free in its table, and a creation beyond a limit meets
//! the quota of the root. Its records before the entry to EL0 are those of
//! `root-boot`. The program of the root ends the case.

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

/// The capacity record of the image. The program `creation` holds the limits that
/// the root has with it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const CAPACITIES: Record = Record {
    endpoints: 6,
    notifications: 8,
    reserved_endpoints: 1,
    reserved_notifications: 1,
    ..DEFAULT_CAPACITIES
};

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
