//! RP1 behind a window that stays open, for one owner: what a test build uses
//! after the hand-over. The default image never opens it.
//!
//! Feature: krepi.platform.pi5-pcie

use super::endpoint::{DECODE_AND_MASTER, ENDPOINT_COMMAND, INTX_DISABLE};
use super::sysinfo::BAR_ADDRESSES;
use super::{Block, Error, Failure, Io, Session, Stage};

/// RP1 with outbound window 0 open on the first 2 MiB of its peripherals and
/// without bus mastering. Each access follows a read of the link up.
pub struct Opened<'a, T>(Session<'a, T>);

/// Checks the baseline that [`super::bring_up`] left, gives RP1 its
/// addresses and opens the window, with INTx off. A failure ends as that of
/// `bring_up`.
#[inline(never)]
pub fn open<T: Io>(io: &mut T) -> Result<Opened<'_, T>, Failure> {
    io.stage(Stage::Open);
    let mut session = Session::new(io, Stage::Open);
    session.touched = true;
    let opened = (session.check_baseline())
        .and_then(|()| session.set_bars(BAR_ADDRESSES))
        .and_then(|()| session.open_window(1))
        .and_then(|()| session.check_system_error());
    match opened {
        Ok(()) => Ok(Opened(session)),
        Err(error) => Err(session.fail(error)),
    }
}

impl<T: Io> Opened<'_, T> {
    /// The access to the registers, which a test changes under way.
    #[cfg(test)]
    pub(crate) fn io(&mut self) -> &mut T {
        self.0.io
    }

    /// Ends the step and starts `stage`.
    pub fn enter(&mut self, stage: Stage) -> Result<(), Error> {
        self.0.enter(stage)
    }

    /// Reads a register of RP1.
    pub fn read(&mut self, block: Block, offset: u32) -> Result<u32, Error> {
        self.0.check_up()?;
        Ok(self.0.read_in(block, offset))
    }

    /// Writes a register of RP1.
    pub fn write(&mut self, block: Block, offset: u32, value: u32) -> Result<(), Error> {
        self.0.check_up()?;
        self.0.io.write(block, offset, value);
        Ok(())
    }

    /// Requires the bits `mask` of a register of RP1 to be `bits`.
    pub fn expect(&mut self, block: Block, offset: u32, mask: u32, bits: u32) -> Result<(), Error> {
        let holds = self.read(block, offset)? & mask == bits;
        holds.then_some(()).ok_or(Error::Readback)
    }

    /// Writes a register of RP1 and reads it back.
    pub fn set(&mut self, block: Block, offset: u32, value: u32) -> Result<(), Error> {
        self.write(block, offset, value)?;
        self.expect(block, offset, u32::MAX, value)
    }

    /// Waits at least `micros` microseconds.
    pub fn delay(&mut self, micros: u32) -> Result<(), Error> {
        self.0.delay(micros)
    }

    /// Reads a word of the configuration space of RP1.
    pub fn config(&mut self, offset: u32) -> Result<u32, Error> {
        self.0.config(offset)
    }

    /// Writes a word of the configuration space of RP1 and reads it back.
    pub fn set_config(&mut self, offset: u32, value: u32) -> Result<(), Error> {
        self.0.write_config(offset, value)?;
        let holds = self.config(offset)? == value;
        holds.then_some(()).ok_or(Error::Readback)
    }

    /// Lets RP1 signal INTx, or keeps it from it, with its decoding of memory
    /// on and its bus mastering off, as they are.
    pub fn signal_intx(&mut self, on: bool) -> Result<(), Error> {
        let command = self.config(ENDPOINT_COMMAND)? & 0xffff & !INTX_DISABLE;
        if command & DECODE_AND_MASTER != 2 {
            return Err(Error::Readback);
        }
        let disabled = if on { 0 } else { INTX_DISABLE };
        self.0.set_command((command | disabled) as u16)
    }

    /// Goes back to the baseline and checks it.
    pub fn close(mut self) -> Result<(), Failure> {
        let closed = (self.enter(Stage::Close))
            .and_then(|()| self.0.set_baseline())
            .and_then(|()| self.0.check_system_error());
        closed.map_err(|error| self.fail(error, |_| {}))
    }

    /// Ends the use of RP1 after `error`: records it with the register read
    /// last, calls `quiet` to stop what the owner runs on RP1, as far as it
    /// answers, holds RP1 in reset and closes the windows.
    pub fn fail(mut self, error: Error, quiet: impl FnOnce(&mut Self)) -> Failure {
        let failure = self.0.report(error);
        quiet(&mut self);
        self.0.recover(failure)
    }
}
