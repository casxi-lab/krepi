//! The test image of exits, kills and death notifications on QEMU virt: it boots the root
//! program `process-end` of the EL0 test harness, as `dispatch` boots its own.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! As `process-faults` it writes the record `CASXI_ENTRY` of a user fault and the self-checks
//! `ended-threads` and `stack-depth`. At each step of a kill by a child it reads a word of the
//! target, and it holds some steps up until other threads have run. It writes the record
//! `CASXI_SETTLE` of the time of a transition that ends many waits. The header of the program
//! states the other self-checks. On the host the image is an empty program.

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
