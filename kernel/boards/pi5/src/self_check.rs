//! The checks of the Raspberry Pi 5 default image: the state that the cold
//! entry found, the identity of the CPU, and, once the MMU and the caches
//! are on, the memory attributes of the control registers and of the
//! translations and the invalidation of the image before the caches.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! Each check of memory gives a mask of failed conditions, 0 when every
//! condition held, which the default image writes in its check record with
//! the values that it read; the evaluation of the values is plain code,
//! which the host tests run, and the reads of the registers, the address
//! translation and the CPU identity check are compiled only for the
//! bare-metal target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::arch::asm;
use core::fmt;

use krepi_kernel::fdt::Span;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_arch::cpu::{self, MIDR_CORTEX_A76, MIDR_PART_MASK};

#[cfg(test)]
mod tests;

/// The bits of `SCTLR_EL2` that must be clear at the entry at EL2, as the
/// cold entry checks them: EE (bit 25), M (bit 0), C (bit 2) and I (bit 12),
/// in this order.
pub const ENTRY_BITS: [u32; 4] = [25, 0, 2, 12];

/// The Normal memory attribute of the kernel tables with the caches on,
/// inner and outer Write-Back with read and write allocation.
pub const NORMAL: u64 = 0xff;

/// The Device memory attribute of the kernel tables, Device-nGnRnE.
pub const DEVICE: u64 = 0x00;

/// The inner shareable encoding of a shareability field.
const INNER_SHAREABLE: u64 = 0b11;

/// The Write-Back read-allocate write-allocate encoding of a cacheability
/// field of `TCR_EL1`.
const WRITE_BACK: u64 = 0b01;

/// The bits of the physical address in `PAR_EL1`, 12 to 47.
const PAR_ADDRESS: u64 = 0x0000_ffff_ffff_f000;

/// A SHA-1 GNU build-id, which it displays as 40 lowercase hexadecimal
/// digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BuildId(pub [u8; 20]);

impl BuildId {
    /// The build-id of the 36 bytes `note`, an ELF note in the byte order
    /// of the image, little-endian: a name size of 4, a descriptor size of
    /// 20, the type `NT_GNU_BUILD_ID`, 3, the name `GNU` with its NUL and
    /// the 20 bytes of the build-id; none for other bytes.
    pub fn from_note(note: &[u8]) -> Option<BuildId> {
        let header: [u8; 16] = *b"\x04\x00\x00\x00\x14\x00\x00\x00\x03\x00\x00\x00GNU\x00";
        if note.len() != 36 || note[..16] != header {
            return None;
        }
        let mut id = [0; 20];
        id.copy_from_slice(&note[16..]);
        Some(BuildId(id))
    }
}

impl fmt::Display for BuildId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// The values of the bits [`ENTRY_BITS`] of `control`, the `SCTLR_EL2` or
/// `SCTLR_EL1` that the cold entry read, each 0 or 1.
pub const fn entry_bits(control: u64) -> [u64; 4] {
    [
        (control >> ENTRY_BITS[0]) & 1,
        (control >> ENTRY_BITS[1]) & 1,
        (control >> ENTRY_BITS[2]) & 1,
        (control >> ENTRY_BITS[3]) & 1,
    ]
}

/// The failed conditions of the control registers with the MMU and the
/// caches on, from `sctlr`, `mair` and `tcr`, the values of `SCTLR_EL1`,
/// `MAIR_EL1` and `TCR_EL1`: bit 0 to 3 set when `SCTLR_EL1` has M, C, I or
/// WXN clear; bit 4 when attribute 1 is not [`NORMAL`] and bit 5 when
/// attribute 0 is not [`DEVICE`]; bit 6 when a cacheability field of the
/// walks of `TTBR0_EL1` or `TTBR1_EL1`, `IRGN0`, `ORGN0`, `IRGN1` or `ORGN1`,
/// is not Write-Back with read and write allocation; bit 7 when `SH0` or
/// `SH1` is not inner shareable.
pub const fn control_failures(sctlr: u64, mair: u64, tcr: u64) -> u64 {
    let mut failures = 0;
    let system: [u32; 4] = [0, 2, 12, 19];
    let mut index = 0;
    while index < system.len() {
        if (sctlr >> system[index]) & 1 == 0 {
            failures |= 1 << index;
        }
        index += 1;
    }
    if (mair >> 8) & 0xff != NORMAL {
        failures |= 1 << 4;
    }
    if mair & 0xff != DEVICE {
        failures |= 1 << 5;
    }
    let cacheability: [u32; 4] = [8, 10, 24, 26];
    let mut index = 0;
    while index < cacheability.len() {
        if (tcr >> cacheability[index]) & 0b11 != WRITE_BACK {
            failures |= 1 << 6;
        }
        index += 1;
    }
    if (tcr >> 12) & 0b11 != INNER_SHAREABLE || (tcr >> 28) & 0b11 != INNER_SHAREABLE {
        failures |= 1 << 7;
    }
    failures
}

/// The failed conditions of the translation `par`, the value of `PAR_EL1`
/// after `AT S1E1R` of `address`: bit 0 set when the translation failed
/// (`PAR_EL1.F`) or gave another physical page than that of `address`, so
/// not the identity of the kernel tables; bit 1 when its attribute, bits 56
/// to 63, is not [`DEVICE`] for a `device` page, or for a page of RAM is not
/// [`NORMAL`] or its shareability, bits 7 and 8, not inner shareable.
pub const fn translation_failures(par: u64, address: u64, device: bool) -> u64 {
    if par & 1 != 0 {
        return 0b11;
    }
    let mut failures = 0;
    if par & PAR_ADDRESS != address & PAR_ADDRESS {
        failures |= 1;
    }
    let attribute = par >> 56;
    let shareability = (par >> 7) & 0b11;
    let attributes = if device {
        attribute == DEVICE
    } else {
        attribute == NORMAL && shareability == INNER_SHAREABLE
    };
    if !attributes {
        failures |= 1 << 1;
    }
    failures
}

/// The value of word `index` of the read-only pattern of the image, of 512
/// words, 4 KiB: distinct words, none 0, that a stale cache line would not
/// hold by chance.
pub const fn pattern(index: usize) -> u64 {
    (index as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x4341_5358_4950_3500
}

/// What the check of the image after the caches came on read: the range
/// that the hand-over invalidated and the range of the link symbols of the
/// image, the data word, the BSS word, the word that the image wrote with
/// the caches off, and whether the read-only pattern read back whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImageReads {
    /// The range that the hand-over invalidated.
    pub invalidated: Span,
    /// `[__text_start, __image_end)`.
    pub linked: Span,
    /// The data word, whose initial value the image holds.
    pub data: u64,
    /// The BSS word, which the cold entry cleared.
    pub bss: u64,
    /// The word that the image wrote with the caches off.
    pub written: u64,
    /// Whether every word of the read-only pattern equals [`pattern`].
    pub pattern: bool,
}

/// The failed conditions of the image with the caches on: bit 0 set when the
/// invalidated range is not the linked range or does not start at the
/// image's address `start`; bit 1 when the data word is not `data`, its
/// initial value; bit 2 when the BSS word is not 0; bit 3 when the written
/// word is not `written`, what the image wrote; bit 4 when the pattern did
/// not read back.
pub const fn image_failures(reads: &ImageReads, start: u64, data: u64, written: u64) -> u64 {
    let mut failures = 0;
    if reads.invalidated.start != reads.linked.start
        || reads.invalidated.size != reads.linked.size
        || reads.invalidated.start != start
    {
        failures |= 1;
    }
    if reads.data != data {
        failures |= 1 << 1;
    }
    if reads.bss != 0 {
        failures |= 1 << 2;
    }
    if reads.written != written {
        failures |= 1 << 3;
    }
    if !reads.pattern {
        failures |= 1 << 4;
    }
    failures
}

/// The identity of the CPU: `MIDR_EL1` and `REVIDR_EL1`.
///
/// # Panics
///
/// Panics with `Cortex-A76 required` unless `MIDR_EL1` names an Arm
/// Cortex-A76 of any variant and revision.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn cpu_identity() -> (u64, u64) {
    let midr = cpu::main_id();
    assert!(
        midr & MIDR_PART_MASK == MIDR_CORTEX_A76,
        "Cortex-A76 required"
    );
    (midr, cpu::revision_id())
}

/// The memory attribute indirection register `MAIR_EL1`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn memory_attributes() -> u64 {
    let value: u64;
    // SAFETY: `MAIR_EL1` is readable at EL1, where the image runs. The read
    // has no side effect and touches no memory, the stack or the condition
    // flags.
    unsafe { asm!("mrs {}, mair_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The translation control register `TCR_EL1`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn translation_control() -> u64 {
    let value: u64;
    // SAFETY: `TCR_EL1` is readable at EL1, where the image runs. The read
    // has no side effect and touches no memory, the stack or the condition
    // flags.
    unsafe { asm!("mrs {}, tcr_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The translation of `address` for a read at EL1 by the current tables,
/// the value of `PAR_EL1` after `AT S1E1R` and `ISB`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn translate(address: u64) -> u64 {
    let value: u64;
    // SAFETY: `AT S1E1R` only translates the address and writes the result
    // into `PAR_EL1`, which nothing else of the image uses; a failed
    // translation sets `PAR_EL1.F` and raises no abort. The `ISB` makes the
    // result visible to the read of `PAR_EL1`. No memory, stack or flag is
    // touched; the asm is not `nomem`, so it stays after the code that set
    // the tables up.
    unsafe {
        asm!(
            "at s1e1r, {address}",
            "isb",
            "mrs {value}, par_el1",
            address = in(reg) address,
            value = out(reg) value,
            options(nostack, preserves_flags)
        )
    };
    value
}
