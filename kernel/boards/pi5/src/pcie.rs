//! The PCIe link of the Raspberry Pi 5 to RP1, the chip behind which the
//! Ethernet, USB and GPIO of the board lie: the internal root complex of
//! the BCM2712 is taken out of reset, its link trained to four lanes at
//! 5 GT/s, RP1 identified, and the addresses that the firmware left in its
//! base address registers and in outbound window 0 cleared.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! [`bring_up`] is plain code over [`Io`], which the host tests run on a
//! model of the registers; `device` is the access to the registers, for
//! the bare-metal target only. The steps, in their order, are those of
//! [`Stage`]. The contract of the component,
//! `docs/domains/boot-platform/pcie-rp1/contract.md`, gives the registers
//! of each step and where their values come from.
//!
//! What it leaves is the hand-over baseline: the link up, every inbound and
//! outbound window closed, no command bit set that decodes an address or
//! lets a device master the bus, and the six base address registers of RP1
//! zero. An inbound window never opens, so RP1 reaches no memory. Two
//! registers of RP1 are read on the way, through a window that opens for
//! them alone.
//!
//! The bridge is reset through the reset controller of the SoC. The reset
//! register that other root complexes of the family have among their own
//! registers is not wired on this one and is never accessed.

mod baseline;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub mod device;
mod endpoint;
mod host;
mod opened;
mod phy;
mod records;
mod registers;
mod sysinfo;

#[cfg(test)]
pub(crate) mod tests;

pub use opened::{Opened, open};

use registers::{
    BRIDGE_MEMORY, BUSES, COMMAND, CONTROL, HARD_DEBUG, ID, INBOUND_WINDOWS, LINK, MISC_CONTROL,
    MSI_BAR, OUTBOUND_BASE_HIGH, OUTBOUND_BASE_LIMIT, OUTBOUND_BUS_HIGH, OUTBOUND_BUS_LOW,
    OUTBOUND_LIMIT_HIGH, RESCAL_START, RESET_BIT, RESET_STATUS, REVISION, STATUS, inbound,
};

/// A window of registers that the link uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Block {
    /// The root complex, with the window on the configuration space.
    Root,
    /// The reset controller of the SoC.
    BridgeReset,
    /// The resistor calibration, which the PCIe and SATA PHYs share.
    Rescal,
    /// The first page of the peripherals of RP1, behind the link.
    Sysinfo,
    /// The first bank of the GPIO controller of RP1: the control and the
    /// interrupts of its pins.
    GpioIo,
    /// The same bank: the levels and the output enables of its pins.
    GpioRio,
    /// The same bank: the pads of its pins.
    GpioPads,
    /// The interrupt registers of RP1.
    Interrupts,
}

/// The steps, in their order; `Contain` follows a step that failed, and
/// [`open`] starts the two before it, after which `Close` follows again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// Reads what the firmware left and checks that it is a link at rest.
    Firmware,
    /// Runs the resistor calibration.
    Calibration,
    /// Resets the bridge and powers the SerDes.
    Reset,
    /// Closes the windows and configures the root complex.
    Host,
    /// Sets the PHY for its 54 MHz reference clock.
    Phy,
    /// Releases the reset of RP1 and waits for the link.
    Training,
    /// Identifies RP1, reads its base address registers and checks their
    /// types.
    Endpoint,
    /// Sets the hand-over baseline and checks it.
    Baseline,
    /// Reads the identity of RP1 in its own registers.
    Sysinfo,
    /// Sets the baseline again and checks it.
    Close,
    /// Opens the window on the peripherals of RP1 again, up to its interrupt
    /// registers.
    Open,
    /// Uses an interrupt of RP1.
    Interrupts,
    /// Holds RP1 in reset and closes the windows after a failure.
    Contain,
}

/// Why a step failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The firmware left something other than a link at rest.
    Handoff,
    /// The counter did not advance within the bound of a wait.
    Timer,
    /// A register did not hold what was written.
    Readback,
    /// The calibration did not finish.
    Calibration,
    /// The PHY did not take a write.
    Mdio,
    /// The link is not up.
    LinkDown,
    /// The link came up with another width or speed.
    LinkProfile,
    /// The device behind the link is not RP1.
    Identity,
    /// A base address register is not of the type and size of RP1.
    BarProfile,
    /// RP1 is not the chip that the board carries.
    Chip,
    /// The hand-over baseline does not hold.
    Baseline,
    /// A message interrupt of RP1 is on, or its capabilities are not those
    /// of RP1.
    MessageInterrupts,
    /// An interrupt source of RP1 is enabled or raised and should not be, or
    /// another one than expected interrupted, or none did.
    Source,
    /// The GIC-400 refused the shared line, or did not read back what was
    /// written; the register read last is then one of RP1.
    InterruptController,
    /// The two pins of a test build are not at rest.
    Pins,
    /// An SError was pending before the first step.
    InheritedSystemError,
    /// An SError became pending in a step.
    SystemError,
}

/// What a failure leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recovery {
    /// No register was written: the state is that of the firmware, which was
    /// not understood.
    Untouched,
    /// RP1 is held in reset with every window closed, as read back, and no
    /// SError is pending.
    HeldInReset,
    /// A part of the containment did not read back, or an SError is pending.
    Failed,
}

/// The register read last before a failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observation {
    /// Its window.
    pub block: Block,
    /// Its offset there.
    pub offset: u32,
    /// What it read.
    pub value: u32,
}

/// A bring-up that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failure {
    /// The step that failed. An SError is noticed at the end of a step and
    /// may stem from an earlier one.
    pub stage: Stage,
    /// Why.
    pub error: Error,
    /// What it leaves.
    pub recovery: Recovery,
    /// The register that it read last, if it read one.
    pub observation: Option<Observation>,
}

/// What the firmware left in the root complex. The values are recorded and,
/// but for the checks of [`Stage::Firmware`], not judged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Firmware {
    /// The reset lines 32 to 63.
    pub reset: u32,
    /// The registers of [`Firmware::OFFSETS`], in that order.
    pub words: [u32; 16],
    /// For each outbound window its bus address, low and high word, its base
    /// and limit, and their high words.
    pub outbound: [[u32; 5]; 4],
    /// For each inbound window the low words of its BAR and of its remap
    /// register.
    pub inbound: [[u32; 2]; 10],
}

impl Firmware {
    /// The registers of the root complex that are recorded one by one. None
    /// of them changes when it is read.
    pub const OFFSETS: [u32; 16] = [
        ID,
        COMMAND,
        0x0008,
        BUSES,
        LINK,
        MISC_CONTROL,
        CONTROL,
        STATUS,
        REVISION,
        HARD_DEBUG,
        BRIDGE_MEMORY,
        MSI_BAR,
        // The I/O and the prefetchable window of the bridge, which no step
        // writes.
        0x001c,
        0x0024,
        0x0028,
        0x002c,
    ];
}

/// The link after its training.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// The reset lines 32 to 63.
    pub reset: u32,
    /// The status of the calibration when it finished.
    pub calibration: u32,
    /// `PCIE_STATUS`.
    pub status: u32,
    /// The PCIe link status: speed in bits 3 to 0, width in bits 9 to 4.
    pub link: u16,
    /// `PCIE_CTRL`.
    pub control: u32,
}

/// The configuration space of RP1 before anything but its command register
/// was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Endpoint {
    /// The device and vendor ID.
    pub id: u32,
    /// The class code and the revision.
    pub class: u32,
    /// The word of the header type.
    pub header: u32,
    /// The command register as written.
    pub command: u16,
    /// The six base address registers.
    pub bars: [u32; 6],
}

/// The identity of RP1 in its own registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sysinfo {
    /// `CHIP_ID`.
    pub chip: u32,
    /// `PLATFORM`.
    pub platform: u32,
    /// The size mask that each base address register returned.
    pub masks: [u32; 6],
}

/// A result of a step, written as soon as it is known, so that a later
/// failure does not lose it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Record {
    /// Of [`Stage::Firmware`].
    Firmware(Firmware),
    /// Of [`Stage::Endpoint`].
    Link(Link),
    /// Of [`Stage::Endpoint`].
    Endpoint(Endpoint),
    /// Of [`Stage::Baseline`] and of [`Stage::Close`]: the check passed.
    Baseline,
    /// Of [`Stage::Sysinfo`].
    Sysinfo(Sysinfo),
    /// Of a step that failed: the step, why, and the register read last.
    Failure(Stage, Error, Option<Observation>),
    /// Of [`Stage::Contain`]: whether every part of it read back, so that RP1
    /// is held in reset with its windows closed, and whether an SError is
    /// pending.
    Containment {
        /// Every part read back.
        held: bool,
        /// An SError is pending.
        system_error: bool,
    },
}

/// The access to the registers. A read or write is one aligned 32-bit
/// access that completes before the next one; a transaction that never
/// returns is beyond every bound here and stops the CPU at the step whose
/// name was written last.
pub trait Io {
    /// Reads the register at `offset` of `block`.
    fn read(&mut self, block: Block, offset: u32) -> u32;
    /// Writes the register at `offset` of `block`.
    fn write(&mut self, block: Block, offset: u32, value: u32);
    /// Waits at least `micros` microseconds; `false` when the counter did
    /// not advance.
    fn delay_us(&mut self, micros: u32) -> bool;
    /// Whether an SError is pending, once the accesses so far completed.
    fn system_error_pending(&mut self) -> bool;
    /// Notes that `stage` starts.
    fn stage(&mut self, stage: Stage);
    /// Notes a result.
    fn record(&mut self, record: &Record);
}

/// One run of the steps.
struct Session<'a, T> {
    io: &'a mut T,
    stage: Stage,
    /// Whether a register was written.
    touched: bool,
    /// Whether the calibration that this run started is still running.
    calibrating: bool,
    last: Option<Observation>,
}

/// Brings the link up and leaves the hand-over baseline. It is called once,
/// from the state that the firmware leaves. A failure before the first
/// write leaves the registers alone; after it, RP1 is held in reset and the
/// windows are closed, as far as the registers still answer.
#[inline(never)]
pub fn bring_up(io: &mut impl Io) -> Result<(), Failure> {
    let mut session = Session::new(io, Stage::Firmware);
    session.run().map_err(|error| session.fail(error))
}

impl<'a, T: Io> Session<'a, T> {
    fn new(io: &'a mut T, stage: Stage) -> Session<'a, T> {
        Session {
            io,
            stage,
            touched: false,
            calibrating: false,
            last: None,
        }
    }

    /// Ends the run in its step after `error`: records it and, once a
    /// register was written, contains the link.
    fn fail(&mut self, error: Error) -> Failure {
        let failure = self.report(error);
        self.recover(failure)
    }

    /// Records `error` with the step and the register read last, before any
    /// other access: one that follows a failure may never return.
    fn report(&mut self, error: Error) -> Failure {
        let failure = Failure {
            stage: self.stage,
            error,
            recovery: Recovery::Untouched,
            observation: self.last,
        };
        let record = Record::Failure(failure.stage, error, failure.observation);
        self.io.record(&record);
        failure
    }

    /// Contains the link once a register was written, and gives `failure` the
    /// outcome.
    fn recover(&mut self, mut failure: Failure) -> Failure {
        if self.touched {
            let held = self.contain().is_ok();
            let system_error = self.io.system_error_pending();
            self.io.record(&Record::Containment { held, system_error });
            failure.recovery = if held && !system_error {
                Recovery::HeldInReset
            } else {
                Recovery::Failed
            };
        }
        failure
    }

    fn run(&mut self) -> Result<(), Error> {
        if self.io.system_error_pending() {
            return Err(Error::InheritedSystemError);
        }
        self.io.stage(self.stage);
        self.delay(1)?;
        self.check_firmware()?;
        self.enter(Stage::Calibration)?;
        self.touched = true;
        let calibration = self.calibrate()?;
        self.enter(Stage::Reset)?;
        self.reset_bridge()?;
        self.enter(Stage::Host)?;
        self.configure_host()?;
        self.enter(Stage::Phy)?;
        self.configure_phy()?;
        self.enter(Stage::Training)?;
        self.train()?;
        self.enter(Stage::Endpoint)?;
        let endpoint = self.identify()?;
        let link = self.read_link(calibration);
        self.io.record(&Record::Link(link));
        self.io.record(&Record::Endpoint(endpoint));
        self.check_bar_types()?;
        self.enter(Stage::Baseline)?;
        self.set_baseline()?;
        self.enter(Stage::Sysinfo)?;
        let sysinfo = self.read_sysinfo()?;
        self.io.record(&Record::Sysinfo(sysinfo));
        self.enter(Stage::Close)?;
        self.set_baseline()?;
        self.check_system_error()
    }

    /// Ends the step and starts `stage`.
    fn enter(&mut self, stage: Stage) -> Result<(), Error> {
        self.check_system_error()?;
        self.stage = stage;
        self.io.stage(stage);
        Ok(())
    }

    fn check_system_error(&mut self) -> Result<(), Error> {
        if self.io.system_error_pending() {
            return Err(Error::SystemError);
        }
        Ok(())
    }

    /// Records what the firmware left and accepts only the internal root
    /// complex with its bridge out of reset, its link down, RP1 in reset and
    /// no calibration under way. The bridge comes first: while it is in
    /// reset, an access to the root complex may never complete.
    fn check_firmware(&mut self) -> Result<(), Error> {
        let reset = self.read_in(Block::BridgeReset, RESET_STATUS);
        if reset & RESET_BIT != 0 {
            return Err(Error::Handoff);
        }
        let mut firmware = Firmware {
            reset,
            words: Firmware::OFFSETS.map(|offset| self.read(offset)),
            outbound: [[0; 5]; 4],
            inbound: [[0; 2]; 10],
        };
        for (window, index) in firmware.outbound.iter_mut().zip(0..) {
            *window = [
                OUTBOUND_BUS_LOW + index * 8,
                OUTBOUND_BUS_HIGH + index * 8,
                OUTBOUND_BASE_LIMIT + index * 4,
                OUTBOUND_BASE_HIGH + index * 8,
                OUTBOUND_LIMIT_HIGH + index * 8,
            ]
            .map(|offset| self.read(offset));
        }
        for (window, index) in firmware.inbound.iter_mut().zip(0..INBOUND_WINDOWS) {
            let (bar, remap) = inbound(index);
            *window = [self.read(bar), self.read(remap)];
        }
        self.io.record(&Record::Firmware(firmware));
        for (offset, mask, bits) in [
            (ID, u32::MAX, 0x2712_14e4),
            (REVISION, u32::MAX, 0x500),
            (STATUS, 0xf0, 0x80),
            (CONTROL, 5, 0),
            (COMMAND, 7, 0),
        ] {
            self.expect(offset, mask, bits)
                .map_err(|_| Error::Handoff)?;
        }
        if self.read_in(Block::Rescal, RESCAL_START) & 1 != 0 {
            return Err(Error::Handoff);
        }
        Ok(())
    }

    fn read_in(&mut self, block: Block, offset: u32) -> u32 {
        let value = self.io.read(block, offset);
        self.last = Some(Observation {
            block,
            offset,
            value,
        });
        value
    }

    fn read(&mut self, offset: u32) -> u32 {
        self.read_in(Block::Root, offset)
    }

    fn write(&mut self, offset: u32, value: u32) {
        self.io.write(Block::Root, offset, value);
    }

    /// Sets the bits `mask` of a register to `bits`, keeps the others and
    /// reads the bits back.
    fn update(&mut self, offset: u32, mask: u32, bits: u32) -> Result<(), Error> {
        let value = (self.read(offset) & !mask) | bits;
        self.write(offset, value);
        self.expect(offset, mask, bits)
    }

    /// As [`Session::update`] for a register whose high half is a status
    /// that clears when written as 1: the high half is written as 0.
    fn update_control(&mut self, offset: u32, mask: u32, bits: u32) -> Result<(), Error> {
        let value = (self.read(offset) & 0xffff & !mask) | bits;
        self.write(offset, value);
        self.expect(offset, mask, bits)
    }

    fn set(&mut self, offset: u32, value: u32) -> Result<(), Error> {
        self.write(offset, value);
        self.expect(offset, u32::MAX, value)
    }

    fn expect(&mut self, offset: u32, mask: u32, bits: u32) -> Result<(), Error> {
        if self.read(offset) & mask == bits {
            Ok(())
        } else {
            Err(Error::Readback)
        }
    }

    fn delay(&mut self, micros: u32) -> Result<(), Error> {
        if self.io.delay_us(micros) {
            Ok(())
        } else {
            Err(Error::Timer)
        }
    }
}
