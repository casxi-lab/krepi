//! The PHY and the training of the link.
//!
//! Feature: krepi.platform.pi5-pcie

use super::registers::{
    CONTROL, HARD_DEBUG, LINK, LINK_CAPABILITY, LINK_CONTROL2, MDIO_ADDRESS, MDIO_DATA,
    PHY_CONTROL15, RESET_BIT, RESET_STATUS, ROOT_CAPABILITY, STATUS,
};
use super::{Block, Error, Io, Link, Session};

/// The registers of the PHY and their values for the 54 MHz reference clock
/// of the board, in the order of the writes. Linux gives the same values
/// without naming them.
const PHY: [(u32, u32); 8] = [
    (0x1f, 0x1600),
    (0x16, 0x50b9),
    (0x17, 0xbda1),
    (0x18, 0x0094),
    (0x19, 0x97b4),
    (0x1b, 0x5030),
    (0x1c, 0x5030),
    (0x1e, 0x0007),
];

/// The bit of [`MDIO_DATA`] that starts a write and clears when it is done.
const MDIO_BUSY: u32 = 1 << 31;

/// The link status of four lanes at 5 GT/s, and its bits.
const NEGOTIATED: u32 = 0x42;
const SPEED_AND_WIDTH: u32 = 0x3ff;

impl<T: Io> Session<'_, T> {
    /// Writes the values of [`PHY`], each within 100 µs.
    pub(super) fn configure_phy(&mut self) -> Result<(), Error> {
        for (register, value) in PHY {
            self.write(MDIO_ADDRESS, register);
            // The read takes the address to the PHY before the value.
            self.read(MDIO_ADDRESS);
            self.write(MDIO_DATA, MDIO_BUSY | value);
            let mut polls = 0;
            while {
                self.delay(10)?;
                self.read(MDIO_DATA) & MDIO_BUSY != 0
            } {
                polls += 1;
                if polls == 10 {
                    return Err(Error::Mdio);
                }
            }
        }
        self.delay(100)?;
        // The period of the 54 MHz clock, 18.52 ns.
        self.update(PHY_CONTROL15, 0xff, 0x12)
    }

    /// Releases the reset of RP1, waits the 100 ms that PCIe asks before the
    /// first configuration access, and then at most 100 ms for the link.
    pub(super) fn train(&mut self) -> Result<(), Error> {
        self.update(LINK_CAPABILITY, 0xf, 2)?;
        self.update_control(LINK_CONTROL2, 0xf, 2)?;
        // The clock request input is not used while the link trains.
        self.update(HARD_DEBUG, 0x31_000a, 0)?;
        self.update(CONTROL, 5, 4)?;
        self.delay(100_000)?;
        for _ in 0..20 {
            if self.read(STATUS) & 0x30 == 0x30 {
                break;
            }
            self.delay(5_000)?;
        }
        self.expect(STATUS, 0xf0, 0xb0)
            .map_err(|_| Error::LinkDown)?;
        self.expect(LINK, SPEED_AND_WIDTH << 16, NEGOTIATED << 16)
            .map_err(|_| Error::LinkProfile)?;
        // The reference clock runs all the time: no L1 substate is reported
        // and the clock request does not gate it.
        self.update(ROOT_CAPABILITY, 0xf8, 2 << 3)?;
        self.update(HARD_DEBUG, 0x31_0002, 0x11_0000)
    }

    /// Reads the link again after the first configuration accesses.
    pub(super) fn check_link(&mut self, calibration: u32) -> Result<Link, Error> {
        let link = Link {
            reset: self.read_in(Block::BridgeReset, RESET_STATUS),
            calibration,
            status: self.read(STATUS),
            control: self.read(CONTROL),
            link: (self.read(LINK) >> 16) as u16,
        };
        if link.reset & RESET_BIT != 0 || link.status & 0xf0 != 0xb0 || link.control & 5 != 4 {
            return Err(Error::LinkDown);
        }
        if u32::from(link.link) & SPEED_AND_WIDTH != NEGOTIATED {
            return Err(Error::LinkProfile);
        }
        Ok(link)
    }
}
