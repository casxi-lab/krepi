//! The GICv2 interrupt controller: its distributor and the CPU interface of
//! the executing CPU, at the base addresses that the board gives.
//!
//! Feature: krepi.platform.qemu-virt-boot
//! Feature: krepi.platform.pi5-boot
//! Feature: krepi.platform.pi5-pcie
//!
//! The functions configure one controller for the CPU that executes them,
//! acknowledge its interrupts and end them. They are written for one CPU,
//! which sets the controller up with IRQs masked and acknowledges and ends
//! its interrupts in the dispatch of an exception, with every exception
//! masked, so no two accesses overlap. The registers are reached as Device
//! memory while the MMU is off, and a later MMU setup must keep them mapped
//! with Device attributes. The caller of [`Gic::new`] vouches for the
//! addresses, the memory that reaches them and that one CPU uses them. The
//! module is compiled only for the bare-metal target.
//!
//! [`Gic::init`] reads from `GICD_TYPER` which view of the registers the
//! CPU has, a [`View`]. On a GICv2 without the Security Extensions, as QEMU
//! virt has with `secure=off`, it puts the private interrupts in group 0
//! and enables group 0, which such a GIC signals as IRQs. On a GICv2 with
//! them, as the GIC-400 of the Raspberry Pi 5, EL1 runs Non-secure: the
//! group registers read as zero and ignore writes, so `init` does not write
//! them, bit 0 of the two control registers enables group 1, and only the
//! interrupts that the firmware has put in group 1 are visible. The board
//! of such a GIC relies on its firmware for that; an interrupt of group 0
//! never arrives.

use core::arch::asm;
use core::ptr;

/// The distributor control register `GICD_CTLR`.
const GICD_CTLR: usize = 0x000;
/// The interrupt controller type register `GICD_TYPER`.
const GICD_TYPER: usize = 0x004;
/// The first interrupt group register `GICD_IGROUPR0`.
const GICD_IGROUPR: usize = 0x080;
/// The first interrupt set-enable register `GICD_ISENABLER0`.
const GICD_ISENABLER: usize = 0x100;
/// The first interrupt clear-enable register `GICD_ICENABLER0`.
const GICD_ICENABLER: usize = 0x180;
/// The first interrupt set-pending register `GICD_ISPENDR0`.
const GICD_ISPENDR: usize = 0x200;
/// The first interrupt clear-pending register `GICD_ICPENDR0`.
const GICD_ICPENDR: usize = 0x280;
/// The first interrupt set-active register `GICD_ISACTIVER0`.
const GICD_ISACTIVER: usize = 0x300;
/// The first interrupt priority register `GICD_IPRIORITYR0`.
const GICD_IPRIORITYR: usize = 0x400;
/// The first interrupt processor targets register `GICD_ITARGETSR0`.
const GICD_ITARGETSR: usize = 0x800;
/// The first interrupt configuration register `GICD_ICFGR0`.
const GICD_ICFGR: usize = 0xc00;
/// The CPU interface control register `GICC_CTLR`.
const GICC_CTLR: usize = 0x00;
/// The interrupt priority mask register `GICC_PMR`.
const GICC_PMR: usize = 0x04;
/// The binary point register `GICC_BPR`.
const GICC_BPR: usize = 0x08;
/// The interrupt acknowledge register `GICC_IAR`.
const GICC_IAR: usize = 0x0c;
/// The end of interrupt register `GICC_EOIR`.
const GICC_EOIR: usize = 0x10;

/// The Security Extensions bit of `GICD_TYPER`, `SecurityExtn`, bit 10.
const SECURITY_EXTENSIONS: u32 = 1 << 10;

/// The field of `GICD_TYPER` that gives the implemented interrupts,
/// `ITLinesNumber`, bits 0 to 4: `32 (N + 1)` of them, in `N + 1` words of
/// the enable and active registers.
const IT_LINES: u32 = 0x1f;

/// The first of the special interrupt IDs, 1020 to 1023, which an
/// acknowledge returns when no interrupt can be taken and which take no end
/// of interrupt.
pub const SPECIAL: u32 = 1020;

/// The view of its registers that the executing CPU has of a GICv2, from
/// the `SecurityExtn` bit of `GICD_TYPER`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View {
    /// A GICv2 without the Security Extensions, as QEMU virt has with
    /// `secure=off`: one view, in which group 0 is signalled as IRQs.
    Single,
    /// The Non-secure view of a GICv2 with the Security Extensions, as the
    /// GIC-400 of the Raspberry Pi 5 gives EL1: the group registers read as
    /// zero and ignore writes, bit 0 of the control registers enables group
    /// 1, and the interrupts of group 0 are invisible.
    NonSecure,
}

/// The failure of [`Gic::init`]: an interrupt was active when it looked,
/// with an end of interrupt that only its handler can give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Active {
    /// The lowest active interrupt ID.
    pub intid: u32,
}

/// What the distributor reads back for a private peripheral interrupt of
/// the executing CPU: its enable bit and its priority byte. In the
/// [`View::NonSecure`] view both read as zero for an interrupt of group 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PpiState {
    /// Its bit of `GICD_ISENABLER0`.
    pub enabled: bool,
    /// Its byte of `GICD_IPRIORITYRn`, as the view shows it.
    pub priority: u8,
}

/// Why a step on a shared peripheral interrupt failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpiError {
    /// The interrupt is enabled or active.
    Busy,
    /// The private interrupts do not name the executing CPU as one target.
    Target,
    /// A register did not hold what was written: among others that of an
    /// interrupt that the GIC does not implement, or that the
    /// [`View::NonSecure`] view hides because it is in group 0.
    Readback,
}

/// The interrupt ID in a value of `GICC_IAR`, bits 0 to 9.
pub const fn interrupt_id(iar: u32) -> u32 {
    iar & 0x3ff
}

/// A GICv2: the base addresses of its distributor and of its CPU interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gic {
    /// The base address of the 4 KiB register frame of the distributor.
    distributor: usize,
    /// The base address of the register frame of the CPU interface.
    cpu: usize,
}

impl Gic {
    /// The GICv2 whose distributor and CPU interface have their register
    /// frames at `distributor` and `cpu`.
    ///
    /// # Safety
    ///
    /// `distributor` and `cpu` must be the base addresses of the register
    /// frames of the distributor and of the CPU interface of a GICv2, which
    /// the executing CPU reaches as Device memory: with the MMU off, or
    /// through a mapping with Device attributes. Only one CPU may use the
    /// controller through the value and its copies, and only with IRQs
    /// masked, so that no two of its accesses overlap.
    pub const unsafe fn new(distributor: usize, cpu: usize) -> Gic {
        Gic { distributor, cpu }
    }

    /// Sets the controller up for the executing CPU with no interrupt
    /// enabled and returns the [`View`] that the CPU has of it. It reads
    /// `GICD_TYPER` for the view and the number of implemented interrupts,
    /// and fails with [`Active`], before any write, when an implemented
    /// interrupt that the view shows is active, which it neither ends nor
    /// deactivates. Otherwise it disables the distributor and the CPU
    /// interface and every implemented interrupt that the view shows, the
    /// SGIs where the GIC lets them be disabled. In the [`View::Single`]
    /// view it puts the private interrupts in group 0; in the
    /// [`View::NonSecure`] view the groups are the firmware's. It lets every
    /// priority through the CPU interface with the binary point 0, or the
    /// least that the view allows, and enables the distributor and the CPU
    /// interface again, for group 0 in the one view and group 1 in the
    /// other, the CPU interface with an end of interrupt that drops the
    /// priority and deactivates together. The binary point lets interrupts
    /// of a higher priority preempt; they do not nest because the dispatch
    /// runs with IRQs masked.
    pub fn init(&self) -> Result<View, Active> {
        let typer = read(self.distributor + GICD_TYPER);
        let view = if typer & SECURITY_EXTENSIONS == 0 {
            View::Single
        } else {
            View::NonSecure
        };
        let words = (typer & IT_LINES) as usize + 1;
        for word in 0..words {
            let active = read(self.distributor + GICD_ISACTIVER + 4 * word);
            if active != 0 {
                let intid = 32 * word as u32 + active.trailing_zeros();
                return Err(Active { intid });
            }
        }
        write(self.distributor + GICD_CTLR, 0);
        write(self.cpu + GICC_CTLR, 0);
        for word in 0..words {
            write(self.distributor + GICD_ICENABLER + 4 * word, u32::MAX);
        }
        if view == View::Single {
            write(self.distributor + GICD_IGROUPR, 0);
        }
        write(self.cpu + GICC_PMR, 0xff);
        write(self.cpu + GICC_BPR, 0);
        write(self.distributor + GICD_CTLR, 1);
        write(self.cpu + GICC_CTLR, 1);
        Ok(view)
    }

    /// Enables the private peripheral interrupt `intid`, 16 to 31, of the
    /// executing CPU, level-sensitive with `priority`, after clearing a
    /// pending state that it may have kept.
    ///
    /// # Panics
    ///
    /// Panics when `intid` is not a PPI, before any access.
    pub fn enable_ppi(&self, intid: u32, priority: u8) {
        assert!((16..32).contains(&intid), "a PPI is 16 to 31");
        let bit = 1 << (intid % 32);
        write(self.distributor + GICD_ICPENDR, bit);
        let index = intid as usize;
        let priority_word = self.distributor + GICD_IPRIORITYR + (index & !3);
        let shift = (index % 4) * 8;
        let priorities = read(priority_word) & !(0xff << shift);
        write(priority_word, priorities | (u32::from(priority) << shift));
        let config_word = self.distributor + GICD_ICFGR + (index / 16) * 4;
        let edge = 2 << ((index % 16) * 2);
        write(config_word, read(config_word) & !edge);
        write(self.distributor + GICD_ISENABLER, bit);
    }

    /// Reads back the enable bit and the priority byte of the private
    /// peripheral interrupt `intid`, 16 to 31, of the executing CPU, and
    /// writes nothing.
    ///
    /// # Panics
    ///
    /// Panics when `intid` is not a PPI, before any access.
    pub fn ppi_state(&self, intid: u32) -> PpiState {
        assert!((16..32).contains(&intid), "a PPI is 16 to 31");
        let index = intid as usize;
        let enables = read(self.distributor + GICD_ISENABLER);
        let priorities = read(self.distributor + GICD_IPRIORITYR + (index & !3));
        PpiState {
            enabled: enables & (1 << (intid % 32)) != 0,
            priority: (priorities >> ((index % 4) * 8)) as u8,
        }
    }

    /// Configures the shared peripheral interrupt `intid`, 32 to 1019, whose
    /// source must be quiet: level-sensitive with `priority`, for the
    /// executing CPU alone. It is left disabled and not pending.
    ///
    /// # Panics
    ///
    /// As the three functions after it, panics when `intid` is not an SPI,
    /// before any access.
    pub fn configure_spi(&self, intid: u32, priority: u8) -> Result<(), SpiError> {
        if self.spi_bit(GICD_ISENABLER, intid) || self.spi_bit(GICD_ISACTIVER, intid) {
            return Err(SpiError::Busy);
        }
        // Each target register of a private interrupt names the CPU that
        // reads it, except those of group 0 in the Non-secure view.
        let targets = (0..8).map(|word| read(self.distributor + GICD_ITARGETSR + 4 * word));
        let target = targets.fold(0, |all, word| all | word).to_le_bytes();
        let target = target.into_iter().fold(0, |all, byte| all | byte);
        if target.count_ones() != 1 {
            return Err(SpiError::Target);
        }
        let index = intid as usize;
        let (word, shift) = (index & !3, (index % 4) * 8);
        for (register, byte) in [(GICD_IPRIORITYR, priority), (GICD_ITARGETSR, target)] {
            self.set_field(register + word, 0xff << shift, u32::from(byte) << shift)?;
        }
        let edge = 2 << ((index % 16) * 2);
        self.set_field(GICD_ICFGR + (index / 16) * 4, edge, 0)?;
        self.drain_spi(intid)
    }

    /// Enables the SPI `intid`, which must not be active.
    pub fn enable_spi(&self, intid: u32) -> Result<(), SpiError> {
        if self.spi_bit(GICD_ISACTIVER, intid) {
            return Err(SpiError::Busy);
        }
        self.write_spi(GICD_ISENABLER, GICD_ISENABLER, intid, true)
    }

    /// Disables the SPI `intid`. One that was acknowledged still needs its
    /// end.
    pub fn disable_spi(&self, intid: u32) -> Result<(), SpiError> {
        self.write_spi(GICD_ICENABLER, GICD_ISENABLER, intid, false)
    }

    /// Disables the SPI `intid`, which must not be active, and clears its
    /// pending state, which stays clear when its source is quiet.
    pub fn drain_spi(&self, intid: u32) -> Result<(), SpiError> {
        self.disable_spi(intid)?;
        if self.spi_bit(GICD_ISACTIVER, intid) {
            return Err(SpiError::Busy);
        }
        self.write_spi(GICD_ICPENDR, GICD_ISPENDR, intid, false)
    }

    /// The bit of the SPI `intid` in the registers from `first` on.
    fn spi_bit(&self, first: usize, intid: u32) -> bool {
        assert!((32..SPECIAL).contains(&intid), "an SPI is 32 to 1019");
        let word = read(self.distributor + first + (intid as usize / 32) * 4);
        word & (1 << (intid % 32)) != 0
    }

    /// Writes the bit of the SPI `intid` in the registers from `first` on,
    /// which act on the bits written as 1, and requires it to read `on` in
    /// those from `shown` on.
    fn write_spi(&self, first: usize, shown: usize, intid: u32, on: bool) -> Result<(), SpiError> {
        assert!((32..SPECIAL).contains(&intid), "an SPI is 32 to 1019");
        let word = self.distributor + first + (intid as usize / 32) * 4;
        write(word, 1 << (intid % 32));
        barrier();
        let holds = self.spi_bit(shown, intid) == on;
        holds.then_some(()).ok_or(SpiError::Readback)
    }

    /// Sets the bits `mask` of the distributor register at `offset` to
    /// `bits`, keeps the others and reads the word back.
    fn set_field(&self, offset: usize, mask: u32, bits: u32) -> Result<(), SpiError> {
        let register = self.distributor + offset;
        let value = (read(register) & !mask) | bits;
        write(register, value);
        barrier();
        let holds = read(register) == value;
        holds.then_some(()).ok_or(SpiError::Readback)
    }

    /// Acknowledges the highest-priority pending interrupt: the value of
    /// `GICC_IAR`, whose [`interrupt_id`] is that interrupt or a special ID
    /// from [`SPECIAL`] on.
    pub fn acknowledge(&self) -> u32 {
        read(self.cpu + GICC_IAR)
    }

    /// Ends the interrupt whose acknowledge returned `iar`, with the whole
    /// value, so that the CPU ID of an SGI is kept.
    pub fn end(&self, iar: u32) {
        write(self.cpu + GICC_EOIR, iar);
    }

    /// Disables the interrupt `intid`.
    ///
    /// # Panics
    ///
    /// Panics when `intid` is not below [`SPECIAL`], before any access.
    pub fn disable(&self, intid: u32) {
        assert!(intid < SPECIAL, "an interrupt ID is below 1020");
        let word = self.distributor + GICD_ICENABLER + (intid as usize / 32) * 4;
        write(word, 1 << (intid % 32));
    }
}

/// Completes the memory accesses before it, the writes to the controller
/// and to the timer among them, and synchronizes the context: `DSB SY` and
/// `ISB`.
pub fn barrier() {
    // SAFETY: the barriers touch no memory, the stack or the flags and are
    // available at EL1; the asm is not `nomem`, so that the compiler keeps
    // the accesses before it on their side.
    unsafe { asm!("dsb sy", "isb", options(nostack, preserves_flags)) };
}

fn read(address: usize) -> u32 {
    // SAFETY: `address` is a 4-byte aligned register in the register frames
    // of a GICv2, at an offset below 4 KiB from a base address that the
    // caller of `Gic::new` vouched for, together with the Device memory
    // that reaches it; the enable and active registers of `init` are below
    // the word that `GICD_TYPER` allows, 32 words at most, at 0x37c. As `Gic::new` requires, one CPU accesses the
    // controller, with IRQs masked, so the read races with no other access.
    unsafe { ptr::read_volatile(address as *const u32) }
}

fn write(address: usize, value: u32) {
    // SAFETY: the same aligned, mapped and exclusively used register range as
    // in `read`.
    unsafe { ptr::write_volatile(address as *mut u32, value) }
}
