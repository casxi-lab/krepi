//! The two pins of RP1 that a wire on the bench connects through a resistor:
//! GPIO17 drives GPIO27, whose edges raise interrupt source 0. GPIO27 is
//! never an output, so the two never drive against each other. Everything
//! that the module changes it checks before and puts back after.
//!
//! Feature: krepi.platform.pi5-pcie

use core::ptr;

use krepi_arch::gic;
use krepi_kernel::fdt::Span;
use krepi_pi5::pcie::{Block, Error, Io, Opened};

/// The output, the input, and their bits in the registers of the bank.
const PINS: [u32; 2] = [17, 27];
const OUTPUT: u32 = 1 << PINS[0];
const INPUT: u32 = 1 << PINS[1];
const BOTH: u32 = OUTPUT | INPUT;

/// The control register of a pin and its pad.
const CONTROLS: [u32; 2] = [8 * PINS[0] + 4, 8 * PINS[1] + 4];
const PADS: [u32; 2] = [4 * PINS[0] + 4, 4 * PINS[1] + 4];

/// The control register: the time constant of the filter; the function, of
/// which 5 is the RIO and 31 none; the override that turns the output off;
/// the two edges that raise an interrupt; every bit of the interrupts; and
/// the write of 1 that clears an edge that was seen.
const FILTER: u32 = 0xfe0;
const FUNCTION: u32 = 0x1f;
const RIO: u32 = 5;
const OUTPUT_OVERRIDE: u32 = 0x8000;
const EDGES: u32 = 3 << 20;
const EVENTS: u32 = 0x3ff0_0000;
const CLEAR_EDGES: u32 = 1 << 28;

/// The pad: its output off; its input on, with a Schmitt trigger; and a
/// pull-down.
const OUTPUT_OFF: u32 = 1 << 7;
const INPUT_ON: u32 = (1 << 6) | (1 << 1);
const PULL_DOWN: u32 = 1 << 2;

/// The levels that the RIO drives, its output enables and the levels of the
/// pins.
const LEVELS: u32 = 0x0;
const ENABLES: u32 = 0x4;
const READ: u32 = 0x8;

/// The aliases that set and that clear the bits of a register.
const SET: u32 = 0x2000;
const CLEAR: u32 = 0x3000;

/// The pins whose interrupt is routed to each of the two processors of RP1
/// and those forced there, then both for PCIe, and the pins that interrupt
/// through PCIe.
const PROCESSORS: [u32; 4] = [0x104, 0x108, 0x110, 0x114];
const TO_PCIE: u32 = 0x11c;
const FORCED: u32 = 0x120;
const RAISED: u32 = 0x124;

/// The state of the two pins before the use.
pub struct Loopback {
    controls: [u32; 2],
    pads: [u32; 2],
    levels: u32,
}

impl Loopback {
    /// Requires both pins at rest, neither an output nor routed anywhere, at
    /// the voltage of the reset, and nothing in the bank routed to PCIe;
    /// then lets GPIO17 drive low and GPIO27 read it.
    pub fn new(rp1: &mut Opened<'_, impl Io>) -> Result<Loopback, Error> {
        let mut busy = rp1.read(Block::GpioRio, ENABLES)? & BOTH;
        for route in PROCESSORS {
            busy |= rp1.read(Block::GpioIo, route)? & BOTH;
        }
        busy |= rp1.read(Block::GpioIo, TO_PCIE)? | rp1.read(Block::GpioIo, FORCED)?;
        busy |= rp1.read(Block::GpioPads, 0)?;
        let mut found = Loopback {
            controls: [0; 2],
            pads: [0; 2],
            levels: rp1.read(Block::GpioRio, LEVELS)? & BOTH,
        };
        for index in 0..2 {
            let control = rp1.read(Block::GpioIo, CONTROLS[index])?;
            let pad = rp1.read(Block::GpioPads, PADS[index])?;
            busy |= (control & !(FILTER | FUNCTION | OUTPUT_OVERRIDE)) | (pad & !0xff);
            busy |= u32::from(!matches!(control & FUNCTION, RIO | FUNCTION));
            (found.controls[index], found.pads[index]) = (control, pad);
        }
        if busy != 0 {
            return Err(Error::Pins);
        }
        release(rp1)?;
        rp1.write(Block::GpioRio, CLEAR + LEVELS, OUTPUT)?;
        rp1.expect(Block::GpioRio, LEVELS, OUTPUT, 0)?;
        for (register, value) in CONTROLS.into_iter().zip(found.controls) {
            rp1.set(Block::GpioIo, register, (value & FILTER) | RIO)?;
        }
        rp1.set(Block::GpioPads, PADS[0], INPUT_ON | OUTPUT_OFF)?;
        let input = INPUT_ON | OUTPUT_OFF | PULL_DOWN;
        rp1.set(Block::GpioPads, PADS[1], input)?;
        // The level is low and the function set before the output is on, and
        // the pad comes last.
        rp1.write(Block::GpioRio, SET + ENABLES, OUTPUT)?;
        rp1.expect(Block::GpioRio, ENABLES, BOTH, OUTPUT)?;
        rp1.set(Block::GpioPads, PADS[0], INPUT_ON)?;
        rp1.delay(100)?;
        Ok(found)
    }

    /// Routes the edges of GPIO27 to PCIe, without one from before.
    pub fn listen(&self, rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
        let quiet = (self.controls[1] & FILTER) | RIO;
        rp1.set(Block::GpioIo, CONTROLS[1], quiet | EDGES)?;
        rp1.write(Block::GpioIo, SET + CONTROLS[1], CLEAR_EDGES)?;
        rp1.write(Block::GpioIo, SET + TO_PCIE, INPUT)?;
        rp1.expect(Block::GpioIo, TO_PCIE, u32::MAX, INPUT)
    }

    /// Stops the interrupt of GPIO27.
    pub fn ignore(&self, rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
        rp1.write(Block::GpioIo, CLEAR + TO_PCIE, INPUT)?;
        let quiet = (self.controls[1] & FILTER) | RIO;
        rp1.set(Block::GpioIo, CONTROLS[1], quiet)?;
        rp1.write(Block::GpioIo, SET + CONTROLS[1], CLEAR_EDGES)?;
        rp1.expect(Block::GpioIo, TO_PCIE, u32::MAX, 0)?;
        rp1.expect(Block::GpioIo, CONTROLS[1], EVENTS, 0)
    }

    /// Puts both pins back as they were.
    pub fn restore(&self, rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
        release(rp1)?;
        rp1.write(Block::GpioRio, CLEAR + LEVELS, BOTH & !self.levels)?;
        rp1.write(Block::GpioRio, SET + LEVELS, self.levels)?;
        rp1.expect(Block::GpioRio, LEVELS, BOTH, self.levels)?;
        for index in 0..2 {
            rp1.set(Block::GpioIo, CONTROLS[index], self.controls[index])?;
            rp1.set(Block::GpioPads, PADS[index], self.pads[index])?;
        }
        Ok(())
    }
}

/// Turns the output of both pins off, at the pads and at the RIO.
pub fn release(rp1: &mut Opened<'_, impl Io>) -> Result<(), Error> {
    for pad in PADS {
        let value = rp1.read(Block::GpioPads, pad)?;
        rp1.set(Block::GpioPads, pad, value | OUTPUT_OFF)?;
    }
    rp1.write(Block::GpioRio, CLEAR + ENABLES, BOTH)?;
    rp1.expect(Block::GpioRio, ENABLES, BOTH, 0)
}

/// Drives GPIO17 high with one write to the RIO in `window`. It goes past
/// `Opened`, which the dispatch uses as soon as the write is out.
///
/// # Safety
///
/// `window` is the mapped window of the RIO, the link is up with its window
/// open, and nothing else drives the pin.
pub unsafe fn raise(window: Span) {
    let register = (window.start + u64::from(SET + LEVELS)) as usize;
    let register = ptr::with_exposed_provenance_mut::<u32>(register);
    // SAFETY: the caller vouches for the window, which holds the aligned
    // register. The write sets one bit and has no other effect.
    unsafe { ptr::write_volatile(register, OUTPUT) };
    gic::barrier();
}

/// The pins that interrupt through PCIe and the levels of the pins. Reading
/// them changes nothing.
pub fn observe(rp1: &mut Opened<'_, impl Io>) -> Result<[u32; 2], Error> {
    let raised = rp1.read(Block::GpioIo, RAISED)?;
    Ok([raised, rp1.read(Block::GpioRio, READ)?])
}

/// Requires the interrupt of GPIO27 with its level high, and clears it.
pub fn serve(rp1: &mut Opened<'_, impl Io>) -> Result<[u32; 2], Error> {
    let [raised, levels] = observe(rp1)?;
    if raised != INPUT || levels & INPUT == 0 {
        return Err(Error::Source);
    }
    rp1.write(Block::GpioIo, SET + CONTROLS[1], CLEAR_EDGES)?;
    rp1.expect(Block::GpioIo, RAISED, INPUT, 0)?;
    Ok([raised, levels])
}
