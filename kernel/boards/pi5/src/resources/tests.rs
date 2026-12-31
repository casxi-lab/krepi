//! The host tests of the resources of the Raspberry Pi 5: trees of a Pi 5
//! root built with their RAM, reservations, buses and devices, and the test
//! modules of the kernel resources, of the GIC-400 and the timer with their
//! refused descriptions, of the firmware trees, of the device windows, of
//! the shared readings of the bindings and of the PCIe link to RP1.
//!
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.platform.pi5-pcie

extern crate std;

use super::*;
use krepi_kernel::fdt::Error as FdtError;
use std::{vec, vec::Vec};

mod binding;
pub(crate) mod builder;
mod controller;
mod devices;
mod firmware;
pub(crate) mod kernel;
mod pci;
mod rp1;
pub(crate) use builder::Builder;

/// The address of the tree in the tests of the kernel resources, the fixed
/// address of the prototype's boot configuration: test data, which the board
/// never compares the address of a tree with.
pub(crate) const DTB: u64 = 0x100_0000;

/// The image of the tests, at the address at which the firmware loads it.
pub(crate) const IMAGE: Span = Span {
    start: 0x80000,
    size: 0x20000,
};

/// A builder with the open root of a Pi 5 tree: 2 address and 2 size cells
/// and the root `compatible` of the board.
pub(crate) fn root() -> Builder {
    let mut builder = Builder::default();
    builder.begin("");
    builder.cells("#address-cells", &[2]);
    builder.cells("#size-cells", &[2]);
    builder.property("compatible", b"raspberrypi,5-model-b\0brcm,bcm2712\0");
    builder
}

/// Adds the node `memory@0` with the `reg` cells `values`.
pub(crate) fn ram(builder: &mut Builder, values: &[u32]) {
    builder.begin("memory@0");
    builder.property("device_type", b"memory\0");
    builder.cells("reg", values);
    builder.end();
}

/// Closes the root and returns the bytes of the tree.
pub(crate) fn finish(mut builder: Builder) -> Vec<u8> {
    builder.end();
    builder.finish()
}
