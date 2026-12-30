//! The test image of the dispatch of the core on QEMU virt: it boots the root
//! program `dispatch` of the EL0 test harness, which makes the operations of
//! the ABI at EL0, as `root-boot` boots its own.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Its records before the entry to EL0 are those of `root-boot`. The module
//! `kernel` counts the entries of each thread by an `SVC` and gives the program, which
//! asks around each call of its table, this number and whether the root still has
//! its value of `TTBR0_EL1`, as the last transition left it.
//! It ends with a user fault, for which the
//! core halts, with the two records of the halt after the last self-check.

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

// The capacity record of the image.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_qemu_virt::object_table::DEFAULT_CAPACITIES as CAPACITIES;

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
