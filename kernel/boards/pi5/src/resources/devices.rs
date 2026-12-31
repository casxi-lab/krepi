//! The register windows of the devices of the Raspberry Pi 5 as the CPU
//! reaches them: bounded, aligned to pages, disjoint from each other and
//! outside the RAM that the boot memory map describes.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! A window here is a description, not a mapping and not the authority to
//! access the device: the board checks the binding of each device before it
//! adds its window, and maps it as `Device` memory itself.

use krepi_kernel::fdt::{MemoryPlan, Span};

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The largest window, 64 KiB.
const MAX_WINDOW: u64 = 0x1_0000;

/// The most windows.
const CAPACITY: usize = 15;

/// Why a window was refused, in the order of the checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceError {
    /// A window of size 0.
    InvalidRange,
    /// A window whose end leaves 64 bits.
    Overflow,
    /// A window whose start or size is not a multiple of 4 KiB.
    Alignment,
    /// A window above 64 KiB.
    DeviceSize,
    /// A window that shares an address with a RAM bank or with a window
    /// already added.
    Overlap,
    /// More windows than the list holds, 15.
    Capacity,
}

/// The windows of the devices, in the order in which they were added: the
/// UART, the distributor of the GIC and its CPU interface first.
#[derive(Clone, Copy, Debug)]
pub struct Devices {
    /// The windows; only the first `count` are in use.
    regions: [Span; CAPACITY],
    /// The number of windows.
    count: usize,
}

impl Devices {
    /// The windows `regions` of the UART, the distributor of the GIC and its
    /// CPU interface, in this order, each added with [`Devices::add`]
    /// against the RAM banks of `memory`.
    pub fn new(regions: [Span; 3], memory: &MemoryPlan) -> Result<Devices, DeviceError> {
        let mut result = Devices {
            regions: [Span { start: 0, size: 0 }; CAPACITY],
            count: 0,
        };
        for span in regions {
            result.add(span, memory)?;
        }
        Ok(result)
    }

    /// Adds the window `span` of a device whose binding the board checked:
    /// a size of 0, `InvalidRange`; an end that leaves 64 bits, `Overflow`;
    /// a start or size off pages, `Alignment`; a size above 64 KiB,
    /// `DeviceSize`; a window that shares an address with a RAM bank of
    /// `memory` or with a window of the list, `Overlap`; a full list,
    /// `Capacity`. A failure leaves the list unchanged.
    pub fn add(&mut self, span: Span, memory: &MemoryPlan) -> Result<(), DeviceError> {
        if self.count == CAPACITY {
            return Err(DeviceError::Capacity);
        }
        if span.size == 0 {
            return Err(DeviceError::InvalidRange);
        }
        if span.start.checked_add(span.size).is_none() {
            return Err(DeviceError::Overflow);
        }
        if !span.start.is_multiple_of(PAGE_SIZE) || !span.size.is_multiple_of(PAGE_SIZE) {
            return Err(DeviceError::Alignment);
        }
        if span.size > MAX_WINDOW {
            return Err(DeviceError::DeviceSize);
        }
        if memory.ram().iter().any(|ram| overlaps(*ram, span))
            || self.regions().iter().any(|other| overlaps(*other, span))
        {
            return Err(DeviceError::Overlap);
        }
        self.regions[self.count] = span;
        self.count += 1;
        Ok(())
    }

    /// The windows, in the order in which they were added.
    pub fn regions(&self) -> &[Span] {
        &self.regions[..self.count]
    }

    /// The window of the UART, the first.
    pub const fn uart(&self) -> Span {
        self.regions[0]
    }
}

/// Whether `a` and `b`, whose ends fit in 64 bits, share an address.
pub(super) fn overlaps(a: Span, b: Span) -> bool {
    a.start < b.start + b.size && b.start < a.start + a.size
}
