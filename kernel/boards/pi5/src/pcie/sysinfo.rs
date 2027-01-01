//! The two registers of RP1 that name the chip, read through an outbound
//! window that is open for these reads alone.
//!
//! Feature: krepi.platform.pi5-pcie

use super::endpoint::ENDPOINT_COMMAND;
use super::host::BASE_LIMIT;
use super::registers::{
    BRIDGE_MEMORY, COMMAND, OUTBOUND_BASE_HIGH, OUTBOUND_BASE_LIMIT, OUTBOUND_LIMIT_HIGH,
};
use super::{Block, Error, Io, Session, Sysinfo};

/// The CPU address at which the bus of RP1 appears, as the binding of the
/// device tree requires it; outbound window 0 maps it to bus address 0.
const PERIPHERALS: u64 = 0x1f_0000_0000;

/// The size of each base address register of RP1 in bytes: the MSI-X table,
/// the peripherals and the shared memory.
const BAR_SIZES: [u32; 6] = [0x4000, 0x40_0000, 0x1_0000, 0, 0, 0];

/// Where the reads need them on the bus: the peripherals at 0, and the
/// other two behind them, outside the open window.
pub(super) const BAR_ADDRESSES: [u32; 6] = [0x41_0000, 0, 0x40_0000, 0, 0, 0];

impl<T: Io> Session<'_, T> {
    /// Checks the types and sizes of the base address registers, gives them
    /// addresses, opens the window and reads the two registers. The next
    /// step closes what this one opens.
    pub(super) fn read_sysinfo(&mut self) -> Result<Sysinfo, Error> {
        let mut masks = [0; 6];
        for ((mask, size), index) in masks.iter_mut().zip(BAR_SIZES).zip(0..) {
            *mask = self.bar_mask(index, size.wrapping_neg())?;
        }
        self.set_bars(BAR_ADDRESSES)?;
        self.open_window(0)?;
        self.check_up()?;
        let chip = self.read_in(Block::Sysinfo, 0);
        if chip != 0x2000_1927 {
            return Err(Error::Chip);
        }
        self.check_up()?;
        let platform = self.read_in(Block::Sysinfo, 4);
        // Bit 1 is set for the chip and bit 0 for its FPGA model.
        if platform & 3 != 2 {
            return Err(Error::Chip);
        }
        Ok(Sysinfo {
            chip,
            platform,
            masks,
        })
    }

    /// Opens outbound window 0 for the peripherals from their first MiB to
    /// the MiB `last`, and the memory decoding of the bridge and of RP1; bus
    /// mastering stays off, and what stays closed is checked before the window
    /// is used.
    pub(super) fn open_window(&mut self, last: u32) -> Result<(), Error> {
        let high = (PERIPHERALS >> 32) as u32;
        self.update(OUTBOUND_BASE_HIGH, 0xff, high)?;
        self.update(OUTBOUND_LIMIT_HIGH, 0xff, high)?;
        // The base, 0, in bits 15 to 4 and the limit in bits 31 to 20.
        self.update(OUTBOUND_BASE_LIMIT, BASE_LIMIT, last << 20)?;
        self.update(BRIDGE_MEMORY, BASE_LIMIT, last << 20)?;
        self.update_control(COMMAND, 7, 2)?;
        let command = self.config(ENDPOINT_COMMAND)? as u16;
        self.set_command(command | 2)?;
        self.check_closed(1)
    }
}
