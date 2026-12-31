//! The root complex itself: the reset of its bridge, the resistor
//! calibration, its configuration, the closing of its windows and the
//! containment after a failure.
//!
//! Feature: krepi.platform.pi5-pcie

use super::registers::{
    AXI_CONTROL, AXI_READ_ERROR_DATA, CLASS_CODE, COMMAND, CONFIG_RETRY_TIMEOUT, CONTROL, CONTROL1,
    HARD_DEBUG, INBOUND_WINDOWS, INTERRUPT_MASK_SET, LINK, LINK_CAPABILITY, MISC_CONTROL, MSI_BAR,
    MSI_MASK_SET, OUTBOUND_BASE_HIGH, OUTBOUND_BASE_LIMIT, OUTBOUND_LIMIT_HIGH, OUTBOUND_WINDOWS,
    PHY_CONTROL1, RESCAL_START, RESCAL_STATUS, RESET_BIT, RESET_CLEAR, RESET_SET, RESET_STATUS,
    STATUS, UBUS_CONTROL, UBUS_TIMEOUT, VENDOR_SPECIFIC, inbound,
};
use super::{Block, Error, Io, Session, Stage};

/// The bits of [`OUTBOUND_BASE_LIMIT`] and of the memory window of the
/// bridge that hold the base and the limit, and their value for a window
/// whose base lies above its limit, which passes nothing.
pub(super) const BASE_LIMIT: u32 = 0xfff0_fff0;
pub(super) const CLOSED: u32 = 0xfff0;

impl<T: Io> Session<'_, T> {
    /// Runs the calibration, which takes at most 1 ms, and returns its
    /// status. The status is read before the start bit is cleared: whether
    /// it lasts beyond that is not documented.
    pub(super) fn calibrate(&mut self) -> Result<u32, Error> {
        let start = self.read_in(Block::Rescal, RESCAL_START);
        self.calibrating = true;
        self.io.write(Block::Rescal, RESCAL_START, start | 1);
        if self.read_in(Block::Rescal, RESCAL_START) & 1 == 0 {
            return Err(Error::Readback);
        }
        for _ in 0..10 {
            self.delay(100)?;
            let status = self.read_in(Block::Rescal, RESCAL_STATUS);
            if status & 1 != 0 {
                self.stop_calibration()?;
                return Ok(status);
            }
        }
        Err(Error::Calibration)
    }

    fn stop_calibration(&mut self) -> Result<(), Error> {
        let start = self.read_in(Block::Rescal, RESCAL_START);
        self.io.write(Block::Rescal, RESCAL_START, start & !1);
        if self.read_in(Block::Rescal, RESCAL_START) & 1 != 0 {
            return Err(Error::Readback);
        }
        self.calibrating = false;
        Ok(())
    }

    /// Resets the bridge, keeps RP1 in reset and powers the SerDes.
    pub(super) fn reset_bridge(&mut self) -> Result<(), Error> {
        self.move_reset(true)?;
        self.move_reset(false)?;
        self.update(CONTROL, 5, 0)?;
        self.update(HARD_DEBUG, 1 << 27, 0)?;
        self.delay(100)
    }

    /// Asserts or releases the reset of the bridge and waits for it.
    fn move_reset(&mut self, asserted: bool) -> Result<(), Error> {
        let offset = if asserted { RESET_SET } else { RESET_CLEAR };
        self.io.write(Block::BridgeReset, offset, RESET_BIT);
        self.delay(100)?;
        let status = self.read_in(Block::BridgeReset, RESET_STATUS);
        if (status & RESET_BIT != 0) == asserted {
            Ok(())
        } else {
            Err(Error::Readback)
        }
    }

    /// Closes the windows and configures the root complex.
    pub(super) fn configure_host(&mut self) -> Result<(), Error> {
        self.close_windows()?;
        self.expect(STATUS, 0x80, 0x80)?;
        // Accesses to memory on, reads of an absent device all ones, bursts
        // of 512 bytes, and the two read completion boundary bits.
        self.update(MISC_CONTROL, 0x30_3480, 0x20_3480)?;
        // Four lanes, without the low-power states L0s and L1.
        let width = self.read(LINK_CAPABILITY) & 0x1f0;
        self.update(LINK_CAPABILITY, 0xdf0, 0x40)?;
        if width != 0x40 {
            self.update(PHY_CONTROL1, 1 << 3, 1 << 3)?;
        }
        // The class of a PCI-to-PCI bridge, and little-endian windows.
        self.update(CLASS_CODE, 0xff_ffff, 0x06_0400)?;
        self.update(VENDOR_SPECIFIC, 0xc, 0)?;
        // A failed read returns all ones and no bus error. The bus of the
        // SoC gives up after about 250 ms and the retry of a configuration
        // access after about 240 ms, so that the retry ends first.
        let suppress = (1 << 13) | (1 << 19);
        self.update(UBUS_CONTROL, suppress, suppress)?;
        self.set(AXI_READ_ERROR_DATA, u32::MAX)?;
        self.set(UBUS_TIMEOUT, 0x0b2d_0000)?;
        self.set(CONFIG_RETRY_TIMEOUT, 0x0aba_0000)?;
        // Errata of the BCM2712: the broken forwarding search is off and
        // the fixes are on. The C1 stepping lacks the one of bit 12, which
        // then reads 0, and needs the limit of 15 requests in its place.
        let axi = (self.read(AXI_CONTROL) & !(1 << 7)) | (7 << 11);
        self.write(AXI_CONTROL, axi);
        if self.read(AXI_CONTROL) & (1 << 12) == 0 {
            self.update(AXI_CONTROL, 0x3f, 15)?;
        }
        // No vendor-defined messages, no low-power state and no clock
        // power management on the link.
        self.update(CONTROL1, 1 << 5, 0)?;
        self.update_control(LINK, 0x103, 0)
    }

    /// Clears the command bits of the root port that decode I/O and memory
    /// and master the bus, closes the MSI target and every inbound and
    /// outbound window, and masks the interrupts of the root complex. The
    /// addresses that a closed window holds stay.
    pub(super) fn close_windows(&mut self) -> Result<(), Error> {
        self.update_control(COMMAND, 7, 0)?;
        self.update(MSI_BAR, 1, 0)?;
        for index in 0..INBOUND_WINDOWS {
            let (bar, remap) = inbound(index);
            self.update(bar, 0x1f, 0)?;
            self.update(remap, 1, 0)?;
        }
        for index in 0..OUTBOUND_WINDOWS {
            self.update(OUTBOUND_BASE_HIGH + index * 8, 0xff, 0xff)?;
            self.update(OUTBOUND_LIMIT_HIGH + index * 8, 0xff, 0)?;
            self.update(OUTBOUND_BASE_LIMIT + index * 4, BASE_LIMIT, CLOSED)?;
        }
        self.write(INTERRUPT_MASK_SET, u32::MAX);
        self.write(MSI_MASK_SET, u32::MAX);
        self.check_closed(0)
    }

    /// Checks that nothing reaches memory from the link, and that the
    /// outbound windows from `first` on are closed, with the decoding of
    /// memory off as well when that is all of them.
    pub(super) fn check_closed(&mut self, first: u32) -> Result<(), Error> {
        self.expect(COMMAND, if first == 0 { 7 } else { 5 }, 0)?;
        self.expect(MSI_BAR, 1, 0)?;
        for index in 0..INBOUND_WINDOWS {
            let (bar, remap) = inbound(index);
            self.expect(bar, 0x1f, 0)?;
            self.expect(remap, 1, 0)?;
        }
        for index in first..OUTBOUND_WINDOWS {
            self.expect(OUTBOUND_BASE_HIGH + index * 8, 0xff, 0xff)?;
            self.expect(OUTBOUND_LIMIT_HIGH + index * 8, 0xff, 0)?;
            self.expect(OUTBOUND_BASE_LIMIT + index * 4, BASE_LIMIT, CLOSED)?;
        }
        Ok(())
    }

    /// Holds RP1 in reset, closes the windows and stops the calibration; each
    /// of the three is tried even when another fails, and the windows as far
    /// as the first that does not close. The bridge stays out of reset, as
    /// Linux leaves those of this SoC: the calibration may not answer once the
    /// one that Linux counts as number 1 is off. When the bridge does not come
    /// out of reset, the root complex is not accessed.
    pub(super) fn contain(&mut self) -> Result<(), Error> {
        self.io.stage(Stage::Contain);
        if self.read_in(Block::BridgeReset, RESET_STATUS) & RESET_BIT != 0 {
            self.move_reset(false)?;
        }
        let reset = self.update(CONTROL, 5, 0);
        let windows = self.close_windows();
        let calibration = if self.calibrating {
            self.stop_calibration()
        } else {
            Ok(())
        };
        reset.and(windows).and(calibration)
    }
}
