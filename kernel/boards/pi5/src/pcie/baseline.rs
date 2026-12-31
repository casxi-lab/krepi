//! The hand-over baseline: what a driver of an RP1 device finds.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! The firmware may leave any address in the base address registers of RP1
//! and in the windows of the root complex. A closed window or a cleared
//! command bit keeps such an address without effect, and the next user who
//! opens the window would take it over unseen. So the addresses of what a
//! driver opens first, the base address registers and outbound window 0, are
//! zeroed; the contract lists the registers that keep one. The check reads
//! every part again instead of trusting the writes.

use super::endpoint::{BUS_NUMBERS, DECODE_AND_MASTER, ENDPOINT_COMMAND, INTX_DISABLE, SELECTED};
use super::host::{BASE_LIMIT, CLOSED};
use super::phy::{NEGOTIATED, SPEED_AND_WIDTH};
use super::registers::{
    BRIDGE_MEMORY, BUSES, CONFIG_INDEX, CONTROL, LINK, OUTBOUND_BUS_HIGH, OUTBOUND_BUS_LOW,
    RESCAL_START, RESET_BIT, RESET_STATUS, STATUS,
};
use super::{Block, Error, Io, Record, Session};

impl<T: Io> Session<'_, T> {
    /// Closes the windows, turns the decoding of RP1 off, zeroes its base
    /// address registers and the addresses of outbound window 0, closes the
    /// memory window of the bridge, and checks the result.
    pub(super) fn set_baseline(&mut self) -> Result<(), Error> {
        self.close_windows()?;
        let command = self.config(ENDPOINT_COMMAND)? as u16;
        self.set_command(command & !DECODE_AND_MASTER as u16)?;
        self.set_bars([0; 6])?;
        self.set(OUTBOUND_BUS_LOW, 0)?;
        self.set(OUTBOUND_BUS_HIGH, 0)?;
        self.update(BRIDGE_MEMORY, BASE_LIMIT, CLOSED)?;
        self.check_baseline()?;
        self.io.record(&Record::Baseline);
        Ok(())
    }

    /// Checks every part of the baseline. The register that was read last
    /// is the one that breaks it.
    pub(super) fn check_baseline(&mut self) -> Result<(), Error> {
        self.compare_baseline().map_err(|error| match error {
            Error::Readback => Error::Baseline,
            other => other,
        })
    }

    fn compare_baseline(&mut self) -> Result<(), Error> {
        if self.read_in(Block::BridgeReset, RESET_STATUS) & RESET_BIT != 0
            || self.read_in(Block::Rescal, RESCAL_START) & 1 != 0
        {
            return Err(Error::Baseline);
        }
        self.expect(STATUS, 0xf0, 0xb0)?;
        self.expect(CONTROL, 5, 4)?;
        self.expect(LINK, SPEED_AND_WIDTH | 0x103, NEGOTIATED)?;
        self.expect(BUSES, 0xff_ffff, BUS_NUMBERS)?;
        self.expect(CONFIG_INDEX, u32::MAX, SELECTED)?;
        self.check_closed(0)?;
        self.expect(OUTBOUND_BUS_LOW, u32::MAX, 0)?;
        self.expect(OUTBOUND_BUS_HIGH, u32::MAX, 0)?;
        self.expect(BRIDGE_MEMORY, BASE_LIMIT, CLOSED)?;
        let command = self.config(ENDPOINT_COMMAND)?;
        if command & (DECODE_AND_MASTER | INTX_DISABLE) != INTX_DISABLE {
            return Err(Error::Baseline);
        }
        for index in 0..6 {
            if self.bar(index)? != 0 {
                return Err(Error::Baseline);
            }
        }
        Ok(())
    }
}
