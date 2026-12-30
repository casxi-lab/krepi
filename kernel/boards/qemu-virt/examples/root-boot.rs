//! The test image of the boot of the root on QEMU virt: it boots the root
//! program of the EL0 test harness from the read-only boot bundle of the
//! image and its boot information, and reports the self-checks that the
//! root makes at EL0.
//!
//! Feature: krepi.kernel.user-execution
//! Feature: krepi.kernel.root
//!
//! After its start record, written with the MMU off, the image boots as the
//! module `el0` states, with one private allocation. It installs the per-CPU
//! record, carves the page pool with its metadata, and builds the object table
//! and the capability tables on the carved storage and the kernel root, which
//! is a static of the image, as are the tables that the root borrows and the
//! write-set buffer. It boots the root
//! with the module `root` of the board crate: `creation::boot_root` and
//! `creation::acknowledge` of the core give the plans, and the board crate
//! executes them; the root has ASID 1 and `x0` 0. Before the last plan is
//! acknowledged the code of the boot bundle is published, and for each RX
//! segment of the root the image writes `CASXI_PUBLISH start=0x<16> pages=<n>`
//! with the start of its pages in the bundle and their number. The image then writes
//! `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, with the ASID of the value
//! of `TTBR0_EL1` of the first return, sets the interrupt controller and the
//! timer up and enters EL0 with the module `transition` of the board crate,
//! which starts the scheduler dispatch of the root's thread, makes the first
//! return and executes each result of the dispatch of the core.
//!
//! The root reports through the calls of the harness, which the image serves
//! before the core sees them: a self-check is written as `CASXI_CHECK`, and
//! the core composes the return to the root after the `SVC`. The first is
//! `root-handles`: a derivation with every right passes for its process at `0@1`
//! (bit 0) and for its thread at `1@1` (bit 1), and the root creates an endpoint
//! by the right of the first, bound to the second (bit 2). At the end the
//! image writes its self-check `stack-depth`, that the boot stack held at most
//! 48 KiB, and then `CASXI_RESUMED` and halts. Every other entry from EL0 goes
//! to the dispatch of the core: a timer interrupt, by which the root runs on
//! its budget, and any other, of which a user fault halts the image with
//! `CASXI_DISPATCH_HALT` and `CASXI_HALTED`. The code is in the module
//! `kernel`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
// The core creates the process of this image and the board crate returns to
// it, so the functions of the module for a process that an image creates and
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
