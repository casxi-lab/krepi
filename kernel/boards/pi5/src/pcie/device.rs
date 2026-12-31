//! The access to the registers of the link on the board, and the step of
//! the hand-over that brings it up.
//!
//! Feature: krepi.platform.pi5-pcie

use core::ptr;

use krepi_arch::{cpu, gic};

use krepi_kernel::fdt::Fdt;

use super::{Block, Io, Record, Recovery, Stage, bring_up};
use crate::resources::Resources;
use crate::{LINK_POLLS, handover, uart10};

/// The frequency of the counter, which the 54 MHz crystal of the board
/// drives.
const COUNTER_FREQUENCY: u64 = 54_000_000;

/// The registers at the addresses that the device tree gave.
struct Registers {
    root: u64,
    bridge_reset: u64,
    rescal: u64,
    peripherals: u64,
}

impl Registers {
    /// The address of the register at `offset` of `block`, within the window
    /// of the device.
    fn address(&self, block: Block, offset: u32) -> usize {
        let (base, size) = match block {
            Block::Root => (self.root, 0x9310),
            Block::BridgeReset => (self.bridge_reset, 0x30),
            Block::Rescal => (self.rescal, 0x10),
            Block::Sysinfo => (self.peripherals, 8),
        };
        assert!(
            offset < size && offset.is_multiple_of(4),
            "PCIe register out of bounds"
        );
        (base + u64::from(offset)) as usize
    }
}

impl Io for Registers {
    fn read(&mut self, block: Block, offset: u32) -> u32 {
        let register = ptr::with_exposed_provenance::<u32>(self.address(block, offset));
        // SAFETY: `start` vouches for the windows: the address is that of an
        // aligned register of a device that nothing else uses, reached as
        // Device memory. No register that the steps read acts on a read.
        // `bring_up` reads `Sysinfo` only through its open window, right
        // after it read the link up.
        let value = unsafe { ptr::read_volatile(register) };
        gic::barrier();
        value
    }

    fn write(&mut self, block: Block, offset: u32, value: u32) {
        assert!(block != Block::Sysinfo, "RP1 is only read");
        let register = ptr::with_exposed_provenance_mut::<u32>(self.address(block, offset));
        // SAFETY: as for `read`. A write reaches only a register of the root
        // complex, of its reset and calibration or of the configuration
        // space of RP1. None lets a device reach memory: `bring_up` releases
        // RP1 from its reset only after every inbound window and the bus
        // mastering read back closed, and no later write opens them.
        unsafe { ptr::write_volatile(register, value) };
        gic::barrier();
    }

    fn delay_us(&mut self, micros: u32) -> bool {
        let ticks = u64::from(micros) * (COUNTER_FREQUENCY / 1_000_000);
        let start = cpu::physical_counter();
        let [fixed, per_microsecond] = LINK_POLLS;
        (0..fixed + per_microsecond * micros)
            .any(|_| cpu::physical_counter().wrapping_sub(start) >= ticks)
    }

    fn system_error_pending(&mut self) -> bool {
        gic::barrier();
        cpu::system_error_pending()
    }

    fn stage(&mut self, stage: Stage) {
        uart10::print(format_args!("CASXI_PCIE_STAGE name={stage:?}\n"));
        // The name leaves for the UART before the step accesses the link.
        gic::barrier();
    }

    fn record(&mut self, record: &Record) {
        uart10::print(format_args!("{record}"));
    }
}

/// Brings up the link to RP1 as `tree` describes it, with its windows added
/// to `resources`, and writes its records, those of a failure among them. The
/// call returns after a failure that left RP1 in reset with its windows
/// closed, and the boot goes on without RP1. A call that returns gave RP1 no
/// way to memory at any time and leaves it none.
///
/// # Panics
///
/// Panics with `Pi 5 resources rejected`, after the failure record of the
/// step `rp1` of the hand-over, when the tree does not describe the link of
/// the board, with `PCIe counter frequency` when the counter does not run at
/// 54 MHz, and with `PCIe link not contained` when a failure left the
/// registers as the firmware had them or could not be contained: RP1 may
/// then reach memory.
///
/// # Safety
///
/// It is called once, on the boot CPU at EL1, with every exception masked,
/// the MMU off and no other CPU running, so that the CPU reaches the
/// registers at their physical addresses as Device memory. `tree` is the
/// tree of the board that the firmware handed over, and `resources` its
/// resources.
#[inline(never)]
pub unsafe fn start(resources: &mut Resources, tree: Fdt<'_>) {
    let rp1 = resources.add_rp1(tree);
    let Ok(rp1) = rp1.inspect_err(|error| handover::report("rp1", error)) else {
        panic!("Pi 5 resources rejected")
    };
    assert!(
        cpu::counter_frequency() == COUNTER_FREQUENCY,
        "PCIe counter frequency"
    );
    let mut registers = Registers {
        root: rp1.controller.start,
        bridge_reset: rp1.bridge_reset.start,
        rescal: rp1.rescal.start,
        peripherals: rp1.peripheral.start,
    };
    if let Err(failure) = bring_up(&mut registers) {
        assert!(
            failure.recovery == Recovery::HeldInReset,
            "PCIe link not contained"
        );
    }
}
