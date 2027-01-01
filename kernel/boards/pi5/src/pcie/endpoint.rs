//! The configuration space of RP1, device 0 on the bus behind the link.
//!
//! Feature: krepi.platform.pi5-pcie

use super::registers::{BUSES, CONFIG_DATA, CONFIG_INDEX, STATUS};
use super::{Endpoint, Error, Io, Session};

/// The bus, device and function that [`CONFIG_INDEX`] selects: bus 1.
pub(super) const SELECTED: u32 = 1 << 20;

/// The bus numbers of the root port: secondary and subordinate bus 1.
pub(super) const BUS_NUMBERS: u32 = 0x0001_0100;

/// The command register of the configuration space, and its bits: the
/// decoding of I/O and memory, the bus mastering, and the switch that keeps
/// INTx off.
pub(super) const ENDPOINT_COMMAND: u32 = 0x04;
pub(super) const INTX_DISABLE: u32 = 1 << 10;
pub(super) const DECODE_AND_MASTER: u32 = 7;

/// The first of the six base address registers.
const BARS: u32 = 0x10;

impl<T: Io> Session<'_, T> {
    /// Names the bus behind the link and accepts only an RP1 there, turns
    /// its decoding, bus mastering and INTx off and reads its base address
    /// registers, which nothing wrote before.
    pub(super) fn identify(&mut self) -> Result<Endpoint, Error> {
        self.write(BUSES, BUS_NUMBERS);
        self.expect(BUSES, 0xff_ffff, BUS_NUMBERS)?;
        let id = self.config(0x00)?;
        if id != 0x0001_1de4 {
            return Err(Error::Identity);
        }
        let header = self.config(0x0c)?;
        if (header >> 16) & 0xff != 0 {
            return Err(Error::Identity);
        }
        let kept = self.config(ENDPOINT_COMMAND)? as u16;
        let command = (kept & !DECODE_AND_MASTER as u16) | INTX_DISABLE as u16;
        self.set_command(command)?;
        Ok(Endpoint {
            id,
            class: self.config(0x08)?,
            header,
            command,
            bars: self.bars()?,
        })
    }

    /// Accepts only base address registers whose bits 3 to 0 are 0, those of
    /// 32-bit memory that is not prefetchable, as the three of RP1 are. Each
    /// is read again, so that the register read last is the one refused.
    pub(super) fn check_bar_types(&mut self) -> Result<(), Error> {
        for index in 0..6 {
            if self.bar(index)? & 0xf != 0 {
                return Err(Error::BarProfile);
            }
        }
        Ok(())
    }

    /// Writes the command register; the status above it, whose bits clear
    /// when written as 1, is written as 0.
    pub(super) fn set_command(&mut self, command: u16) -> Result<(), Error> {
        self.write_config(ENDPOINT_COMMAND, u32::from(command))?;
        if self.config(ENDPOINT_COMMAND)? as u16 == command {
            Ok(())
        } else {
            Err(Error::Readback)
        }
    }

    pub(super) fn bars(&mut self) -> Result<[u32; 6], Error> {
        let mut bars = [0; 6];
        for (bar, index) in bars.iter_mut().zip(0..) {
            *bar = self.bar(index)?;
        }
        Ok(bars)
    }

    pub(super) fn bar(&mut self, index: u32) -> Result<u32, Error> {
        self.config(BARS + index * 4)
    }

    pub(super) fn set_bars(&mut self, bars: [u32; 6]) -> Result<(), Error> {
        for (bar, index) in bars.into_iter().zip(0..) {
            self.set_bar(index, bar)?;
        }
        Ok(())
    }

    /// Writes one base address register and reads it back.
    pub(super) fn set_bar(&mut self, index: u32, value: u32) -> Result<(), Error> {
        self.write_config(BARS + index * 4, value)?;
        if self.bar(index)? == value {
            Ok(())
        } else {
            Err(Error::Readback)
        }
    }

    /// The bits of a base address register that hold an address: what it
    /// reads after all ones were written, which must be `expected`. The
    /// register is then left at 0, and as it is when it is refused.
    pub(super) fn bar_mask(&mut self, index: u32, expected: u32) -> Result<u32, Error> {
        self.write_config(BARS + index * 4, u32::MAX)?;
        let mask = self.bar(index)?;
        if mask != expected {
            return Err(Error::BarProfile);
        }
        self.set_bar(index, 0)?;
        Ok(mask)
    }

    pub(super) fn config(&mut self, offset: u32) -> Result<u32, Error> {
        self.select()?;
        Ok(self.read(CONFIG_DATA + offset))
    }

    pub(super) fn write_config(&mut self, offset: u32, value: u32) -> Result<(), Error> {
        self.select()?;
        self.write(CONFIG_DATA + offset, value);
        Ok(())
    }

    /// Selects RP1 before each access, once the link is seen up: with the
    /// link down the access may end in an abort.
    fn select(&mut self) -> Result<(), Error> {
        self.check_up()?;
        self.set(CONFIG_INDEX, SELECTED)
    }

    pub(super) fn check_up(&mut self) -> Result<(), Error> {
        self.expect(STATUS, 0x30, 0x30).map_err(|_| Error::LinkDown)
    }
}
