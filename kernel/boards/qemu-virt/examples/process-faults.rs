//! The test image of the ends of processes on QEMU virt: it boots the root program
//! `process-faults` of the EL0 test harness, as `dispatch` boots its own.
//!
//! Feature: krepi.kernel.process-lifecycle
//! Feature: krepi.kernel.user-execution
//!
//! It writes the record `CASXI_ENTRY` of `el0-processes` for each user fault before the core
//! gets it, arms a software step, changes a saved context and makes the self-checks
//! `ended-threads`, of entries after the end of their process, and `stack-depth`. The header
//! of the program states the others. On the host the image is an empty program.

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
