//! The interrupts of RP1 on INTA, the one interrupt line that all of its
//! sources share.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! Every source has a register with its enable bit, and two status words
//! hold the raw state of all of them, whether they are enabled or not. So a
//! source that krepi does not own, such as the Ethernet controller with the
//! number 6, may be raised at any time; [`demultiplex`] masks it. The kernel
//! keeps a copy of the enable bits, since reading the 61 registers at each
//! interrupt would take as many transactions on the link, and holds it
//! against them before the first use and after the last.
//!
//! The code runs on [`Opened`], one owner with its window open. It says
//! nothing of message interrupts, which [`Interrupts::take`] requires to be
//! off, nor of who a source belongs to: the choice between the shared line
//! and messages for the drivers in EL0 is open.

use crate::pcie::{Block, Error, Io, Opened};

#[cfg(test)]
mod tests;

/// The interrupt sources of RP1.
const SOURCES: u32 = 61;

/// The register of source 0; that of source `n` lies `4 n` bytes further, and
/// the aliases that set and that clear its bits 0x800 and 0xc00.
const CONFIG: u32 = 0x008;
const SET: u32 = 0x800;
const CLEAR: u32 = 0xc00;

/// Its bits: the enable; a test that raises the source; the acknowledgement,
/// which clears itself; and whether a level waits for one before it
/// interrupts again.
const ENABLE: u32 = 1 << 0;
const TEST: u32 = 1 << 1;
const ACKNOWLEDGE: u32 = 1 << 2;
const ACKNOWLEDGED_LEVEL: u32 = 1 << 3;

/// The raw state of the sources 0 to 31, and of 32 to 60 in the next word.
const STATUS: u32 = 0x108;

/// The words of the configuration space with the first capability and with
/// the interrupt pin, and the pin INTA in it.
const CAPABILITIES: u32 = 0x34;
const PIN: u32 = 0x3c;
const INTA: u32 = 1 << 8;

/// The capabilities MSI and MSI-X with their enable bits.
const MSI: u32 = 0x05;
const MSI_ENABLE: u32 = 1 << 16;
const MSIX: u32 = 0x11;
const MSIX_ENABLE: u32 = 1 << 31;

/// The sources that interrupt, bit `n` for source `n`: those raised in the
/// status words `raw` whose bit in `enabled` is set.
pub const fn demultiplex(raw: [u32; 2], enabled: u64) -> u64 {
    (raw[0] as u64 | ((raw[1] as u64) << 32)) & enabled
}

/// The interrupts of RP1 for their one owner.
#[derive(Debug)]
pub struct Interrupts {
    /// The copy of the enable bits, bit `n` for source `n`.
    enabled: u64,
}

impl Interrupts {
    /// Takes the interrupts with every source disabled and the message
    /// interrupts off, and then sets RP1 to INTA; INTx itself stays off.
    pub fn take(rp1: &mut Opened<'_, impl Io>) -> Result<Interrupts, Error> {
        check_messages(rp1)?;
        let interrupts = Interrupts { enabled: 0 };
        interrupts.check(rp1)?;
        let pin = rp1.config(PIN)?;
        rp1.set_config(PIN, (pin & !0xff00) | INTA)?;
        Ok(interrupts)
    }

    /// The copy of the enable bits.
    pub fn enabled(&self) -> u64 {
        self.enabled
    }

    /// Requires the enable bits of all sources to be those of the copy, and
    /// no source under test.
    fn check(&self, rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
        for source in 0..SOURCES {
            let enabled = (self.enabled >> source) as u32 & ENABLE;
            if rp1.read(Block::Interrupts, CONFIG + 4 * source)? & (ENABLE | TEST) != enabled {
                return Err(Error::Source);
            }
        }
        Ok(())
    }

    /// Enables `source`, which must not be raised, and lets RP1 signal INTA.
    pub fn enable(&mut self, rp1: &mut Opened<'_, impl Io>, source: u32) -> Result<(), Error> {
        expect_quiet(rp1, source)?;
        let register = CONFIG + 4 * source;
        let bits = ENABLE | ACKNOWLEDGED_LEVEL;
        rp1.expect(Block::Interrupts, register, bits, 0)?;
        // The copy first, so that a failure stops the source.
        self.enabled |= 1 << source;
        rp1.write(Block::Interrupts, SET + register, bits)?;
        rp1.expect(Block::Interrupts, register, TEST | bits, bits)?;
        rp1.signal_intx(true)
    }

    /// The raw status words. Reading them has no effect on a source.
    pub fn raw(&self, rp1: &mut Opened<'_, impl Io>) -> Result<[u32; 2], Error> {
        let low = rp1.read(Block::Interrupts, STATUS)?;
        Ok([low, rp1.read(Block::Interrupts, STATUS + 4)?])
    }

    /// Acknowledges `source` once its device is quiet, so that its next
    /// level interrupts again.
    pub fn acknowledge(&self, rp1: &mut Opened<'_, impl Io>, source: u32) -> Result<(), Error> {
        let register = SET + CONFIG + 4 * source;
        rp1.write(Block::Interrupts, register, ACKNOWLEDGE)?;
        expect_quiet(rp1, source)
    }

    /// Disables `source`, whose device is quiet, keeps RP1 from signalling
    /// INTx, and holds the copy against the registers.
    pub fn disable(&mut self, rp1: &mut Opened<'_, impl Io>, source: u32) -> Result<(), Error> {
        let register = CONFIG + 4 * source;
        rp1.write(Block::Interrupts, SET + register, ACKNOWLEDGE)?;
        let bits = ENABLE | ACKNOWLEDGED_LEVEL;
        rp1.write(Block::Interrupts, CLEAR + register, bits)?;
        rp1.signal_intx(false)?;
        rp1.expect(Block::Interrupts, register, bits, 0)?;
        self.enabled &= !(1 << source);
        expect_quiet(rp1, source)?;
        self.check(rp1)
    }
}

/// Requires `source` not to be raised, in the one status word that holds it.
fn expect_quiet(rp1: &mut Opened<'_, impl Io>, source: u32) -> Result<(), Error> {
    let word = rp1.read(Block::Interrupts, STATUS + 4 * (source / 32))?;
    let quiet = word & (1 << (source % 32)) == 0;
    quiet.then_some(()).ok_or(Error::Source)
}

/// Requires MSI and MSI-X off in the capabilities of RP1, a list that ends
/// and has one MSI-X.
fn check_messages(rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
    let mut next = rp1.config(CAPABILITIES)? & 0xff;
    let mut messages = 0;
    // The words after the header hold at most 48; a longer list has a loop.
    for _ in 0..=48 {
        if next == 0 && messages == 1 {
            return Ok(());
        }
        if next < 0x40 || !next.is_multiple_of(4) {
            break;
        }
        let capability = rp1.config(next)?;
        let enable = match capability & 0xff {
            MSI => MSI_ENABLE,
            MSIX => MSIX_ENABLE,
            _ => 0,
        };
        if capability & enable != 0 {
            break;
        }
        messages += u32::from(capability & 0xff == MSIX);
        next = (capability >> 8) & 0xff;
    }
    Err(Error::MessageInterrupts)
}
