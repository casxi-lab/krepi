//! The resources of the Raspberry Pi 5 in the device tree that the firmware
//! hands over: its boot memory, checked against the hand-over profile of
//! the board, the boot memory map of all its RAM, the GIC-400 and the timer,
//! UART10, the register windows of the devices and a page of RAM above
//! 4 GiB, with the PCIe link to RP1 as an addition that the board asks for.
//!
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.platform.pi5-pcie
//!
//! The functions read values and byte slices, never an address: the
//! hand-over forms the slice of the tree and gives its address. They map
//! nothing and grant no allocation: the windows and the page describe
//! memory, and the board maps what it uses. [`Resources::discover`] needs no
//! RP1 in the tree: [`Resources::add_rp1`] checks its binding and adds the
//! windows of its link, and [`Resources::add_inta`] those that a test
//! build needs to take an interrupt of RP1.

pub mod binding;
pub mod controller;
pub mod devices;
pub mod pci;
pub mod rp1;

#[cfg(test)]
pub(crate) mod tests;

use krepi_kernel::fdt::{self, Fdt, MemoryPlan, PlanError, Span};

pub use controller::{Interrupts, PpiTrigger, TimerPpi};
pub use devices::{DeviceError, Devices};
pub use rp1::{Inta, Rp1};

use crate::handover::{self, HAND_OVER, IMAGE_START};

/// The register window of UART10 that the board maps, one page.
pub const UART: Span = Span {
    start: 0x10_7d00_1000,
    size: 0x1000,
};

/// The path of UART10 in the tree.
const UART_PATH: &str = "/soc@107c000000/serial@7d001000";

/// The `reg` of UART10 after translation.
const UART_REG: Span = Span {
    start: 0x10_7d00_1000,
    size: 0x200,
};

// The driver of UART10 reaches it at `UART_BASE` of the crate root, and the
// kernel tables map the window that the tree confirmed: both must name the
// same page.
const _: () = assert!(UART.start == crate::UART_BASE as u64 && UART_REG.start == UART.start);

/// The lowest address of the page of RAM above 4 GiB.
const HIGH_MEMORY: u64 = 0x1_0000_0000;

/// The end of the window of the page of RAM above 4 GiB: the 39 bits of
/// address of the kernel tables.
const HIGH_LIMIT: u64 = 1 << 39;

/// Why the resources were refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// An error of the device tree, of its boot memory or of a binding.
    Fdt(fdt::Error),
    /// An error of the boot memory map.
    Plan(PlanError),
    /// A register window that the list of devices refused.
    Device(DeviceError),
    /// An image that does not start at `0x8_0000`, is empty or ends above
    /// the tree.
    Handoff,
    /// A UART10 that is absent, disabled, of another `compatible` or at
    /// another window.
    Uart,
    /// An error of the binding of RP1 and of the PCIe root complex in front
    /// of it.
    Rp1(fdt::Error),
}

/// The resources of a tree.
#[derive(Debug)]
pub struct Resources {
    /// The boot memory map of all the RAM of the tree, with the image and
    /// then the tree as boot storage.
    pub memory: MemoryPlan,
    /// The register windows of UART10, of the distributor of the GIC-400
    /// and of its CPU interface, and those that [`Resources::add_rp1`] and
    /// [`Resources::add_inta`] add.
    pub devices: Devices,
    /// The first page of RAM from 4 GiB on that the boot memory leaves
    /// available, if there is one.
    pub high_page: Option<Span>,
}

impl Resources {
    /// The resources of `tree`, which the firmware placed at `dtb`, with the
    /// image `image` and its BSS and stack, or the error of the first rule
    /// that it breaks: an image that does not start at `0x8_0000`, is empty
    /// or ends above `dtb`, `Handoff`; the boot memory of
    /// `Fdt::discover_boot_memory` with [`HAND_OVER`]; the boot memory map;
    /// the GIC-400 and the timer of [`controller::discover`]; UART10 absent,
    /// of another `compatible`, disabled, on a disabled bus or at another
    /// window, `Uart`; the windows of the devices; and the search of the
    /// page above 4 GiB. The address of the tree is taken as given: it is
    /// compared with no constant.
    ///
    /// # Panics
    ///
    /// Panics with `high page outside the boot memory map` when the boot
    /// memory map does not leave the page that the boot memory leaves
    /// available, which the rules of the two exclude.
    pub fn discover(tree: Fdt<'_>, dtb: u64, image: Span) -> Result<Resources, Error> {
        if image.start != IMAGE_START || image.size == 0 || image.end().map_err(Error::Fdt)? > dtb {
            return Err(Error::Handoff);
        }
        let found = tree
            .discover_boot_memory(HAND_OVER, dtb, image)
            .map_err(Error::Fdt)?;
        let memory =
            MemoryPlan::all_ram(found.ram(), &[found.image(), found.dtb()], found.reserved())
                .map_err(Error::Plan)?;
        let interrupts = controller::discover(tree).map_err(Error::Fdt)?;
        check_uart(tree)?;
        let devices = Devices::new(
            [UART, interrupts.distributor, interrupts.cpu_interface],
            &memory,
        )
        .map_err(Error::Device)?;
        let high_page = handover::find_available(&found, 0x1000, 0x1000, HIGH_MEMORY, HIGH_LIMIT)
            .map_err(Error::Fdt)?;
        if let Some(page) = high_page {
            assert!(
                memory.is_available(page),
                "high page outside the boot memory map"
            );
        }
        Ok(Resources {
            memory,
            devices,
            high_page,
        })
    }
}

/// UART10 of `tree`: the node at its path, of `compatible` `arm,pl011`,
/// enabled with every ancestor, with one window that translates to the
/// `reg` of UART10; otherwise `Uart`, or the error of the tree.
fn check_uart(tree: Fdt<'_>) -> Result<(), Error> {
    let uart = tree
        .find_node(UART_PATH)
        .map_err(Error::Fdt)?
        .ok_or(Error::Uart)?;
    if !uart
        .property("compatible")
        .unwrap_or(&[])
        .split(|byte| *byte == 0)
        .any(|entry| entry == b"arm,pl011")
    {
        return Err(Error::Uart);
    }
    let mut ancestor = Some(uart);
    while let Some(node) = ancestor {
        if !node.enabled().map_err(Error::Fdt)? {
            return Err(Error::Uart);
        }
        ancestor = node.parent();
    }
    let mut regs = uart.reg().map_err(Error::Fdt)?;
    let reg = regs.next().ok_or(Error::Uart)?;
    let physical = uart.translate_reg(reg).map_err(Error::Fdt)?;
    if physical != UART_REG || regs.next().is_some() {
        return Err(Error::Uart);
    }
    Ok(())
}
