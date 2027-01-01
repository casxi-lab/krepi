//! The access to the registers of the link on the board, the step of the
//! hand-over that brings it up, and the registers for a test build that uses
//! RP1 after the hand-over.
//!
//! Feature: krepi.platform.pi5-pcie

use core::ptr;

use krepi_arch::{cpu, gic};

use krepi_kernel::fdt::{Fdt, Span};

use super::{Block, Io, Record, Recovery, Stage, bring_up};
use crate::resources::{Inta, Resources, Rp1};
use crate::{LINK_POLLS, LINK_POLLS_CACHED, handover, uart10};

/// The frequency of the counter, which the 54 MHz crystal of the board
/// drives.
const COUNTER_FREQUENCY: u64 = 54_000_000;

/// The registers at the addresses that the device tree gave.
pub struct Registers {
    link: Rp1,
    /// The windows of RP1 besides its first page, which the default image does
    /// not have.
    inta: Option<Inta>,
    /// The bound of a wait on a counter that stands still, as [`LINK_POLLS`].
    polls: [u32; 2],
}

impl Registers {
    /// The registers for the use of RP1 after the hand-over, of the link that
    /// [`start`] brought up.
    ///
    /// # Safety
    ///
    /// `link` and `inta` are those of the tree of the board, and the lower
    /// kernel set maps the windows that they added to the resources as Device
    /// memory at their physical addresses. The boot CPU alone uses these
    /// registers, through this value and with IRQs masked, but for a write to
    /// a pin that the caller vouches for on its own, and the caches are on.
    pub const unsafe fn new(link: Rp1, inta: Inta) -> Registers {
        Registers {
            link,
            inta: Some(inta),
            polls: LINK_POLLS_CACHED,
        }
    }

    /// The address of the register at `offset` of `block`, within the window
    /// of the device.
    fn address(&self, block: Block, offset: u32) -> usize {
        let window = match (block, &self.inta) {
            (Block::Root, _) => Some(self.link.controller),
            (Block::BridgeReset, _) => Some(self.link.bridge_reset),
            (Block::Rescal, _) => Some(self.link.rescal),
            (Block::Sysinfo, _) => Some(Span {
                size: 8,
                ..self.link.peripheral
            }),
            (_, None) => None,
            (Block::GpioIo, Some(inta)) => Some(inta.gpio[0]),
            (Block::GpioRio, Some(inta)) => Some(inta.gpio[1]),
            (Block::GpioPads, Some(inta)) => Some(inta.gpio[2]),
            (Block::Interrupts, Some(inta)) => Some(inta.interrupts),
        };
        let offset = u64::from(offset);
        match window {
            Some(window) if offset < window.size && offset.is_multiple_of(4) => {
                (window.start + offset) as usize
            }
            _ => panic!("PCIe register out of bounds"),
        }
    }
}

impl Io for Registers {
    fn read(&mut self, block: Block, offset: u32) -> u32 {
        let register = ptr::with_exposed_provenance::<u32>(self.address(block, offset));
        // SAFETY: `start` and `Registers::new` vouch for the windows: the
        // address is that of an aligned register of a device that nothing else
        // uses, reached as Device memory. No register that the steps read acts
        // on a read. The registers of RP1 are read only through their open
        // window, right after the link was read up.
        let value = unsafe { ptr::read_volatile(register) };
        gic::barrier();
        value
    }

    fn write(&mut self, block: Block, offset: u32, value: u32) {
        assert!(block != Block::Sysinfo, "SYSINFO is only read");
        let register = ptr::with_exposed_provenance_mut::<u32>(self.address(block, offset));
        // SAFETY: as for `read`. A write reaches only a register of the root
        // complex, of its reset and calibration, of the configuration space of
        // RP1 or, in a test build, of its pins and interrupts. None lets a
        // device reach memory: `bring_up` releases RP1 from its reset only
        // after every inbound window and the bus mastering read back closed,
        // and no later write opens them.
        unsafe { ptr::write_volatile(register, value) };
        gic::barrier();
    }

    fn delay_us(&mut self, micros: u32) -> bool {
        let ticks = u64::from(micros) * (COUNTER_FREQUENCY / 1_000_000);
        let start = cpu::physical_counter();
        let [fixed, per_microsecond] = self.polls;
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
/// result is the link that is up with its baseline, or none after a failure
/// that left RP1 in reset with its windows closed, after which the boot goes
/// on without RP1. A call that returns gave RP1 no way to memory at any time
/// and leaves it none.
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
pub unsafe fn start(resources: &mut Resources, tree: Fdt<'_>) -> Option<Rp1> {
    let rp1 = resources.add_rp1(tree);
    let Ok(rp1) = rp1.inspect_err(|error| handover::report("rp1", error)) else {
        panic!("Pi 5 resources rejected")
    };
    assert!(
        cpu::counter_frequency() == COUNTER_FREQUENCY,
        "PCIe counter frequency"
    );
    let mut registers = Registers {
        link: rp1,
        inta: None,
        polls: LINK_POLLS,
    };
    let Err(failure) = bring_up(&mut registers) else {
        return Some(rp1);
    };
    assert!(
        failure.recovery == Recovery::HeldInReset,
        "PCIe link not contained"
    );
    None
}
