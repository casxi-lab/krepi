//! The adapter of the address-space component: the entry from EL0 and the
//! return to EL0 of `el0.S`, the EL0 controls, the load of the lower kernel
//! set, the invalidation of the TLB entries of an ASID and the read of the
//! fields that give the width of an ASID.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The rules are those of the contract of the address-space component,
//! `docs/domains/memory/address-space/contract.md`. Vectors 8 and 9 of the
//! exception vectors branch to `__el0_entry` of `el0.S`, which stores the
//! user registers into the saved context of the current thread and calls
//! `el0_dispatch(vector, esr, far)`, an unmangled `extern "C"` function that
//! does not return; an image that enters EL0 defines it, and `el0.S` holds a
//! weak default for the others, which masks every exception and waits
//! forever. [`__el0_return`] loads a saved context and enters EL0. The
//! assembly takes the offsets of the saved context from the constants of
//! `krepi_kernel::context`.
//!
//! The values that the functions write are plain code, which the host
//! tests run; the assembly and the register accesses are compiled only for
//! the bare-metal target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::arch::asm;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_kernel::context::Context;

/// The value of `CNTKCTL_EL1` that [`write_controls`] writes: `EL0VCTEN`,
/// bit 1, so that EL0 reads `CNTVCT_EL0` and `CNTFRQ_EL0`, and every other
/// field 0.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const COUNTER_CONTROL: u64 = 0x2;

/// The value of `PMUSERENR_EL0` that [`write_controls`] writes: every
/// access of EL0 to the performance monitors traps.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const MONITOR_CONTROL: u64 = 0x0;

/// The value of `MDSCR_EL1` that [`write_controls`] writes: `TDCC`, bit 12,
/// so that the debug communications channel traps at EL0, and no breakpoint,
/// watchpoint or software step.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
const DEBUG_CONTROL: u64 = 0x1000;

/// The bits of `SCTLR_EL1` that govern EL0 and that [`write_controls`]
/// clears: `UMA`, `SA0`, `UCT`, `DZE`, `nTWI`, `nTWE`, `E0E` and `UCI`.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const SYSTEM_CONTROL_CLEAR: u64 = 0x0505_c210;

/// The bits of `SCTLR_EL1` that [`write_controls`] sets among those of
/// [`SYSTEM_CONTROL_CLEAR`]: `SA0`, `UCT`, `DZE`, `nTWE` and `UCI`.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const SYSTEM_CONTROL_SET: u64 = 0x0404_c010;

/// The value of `SCTLR_EL1` that [`write_controls`] writes over `current`:
/// the bits of [`SYSTEM_CONTROL_CLEAR`] cleared, those of
/// [`SYSTEM_CONTROL_SET`] set, and every other bit kept.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const fn system_control(current: u64) -> u64 {
    (current & !SYSTEM_CONTROL_CLEAR) | SYSTEM_CONTROL_SET
}

/// The operand of `TLBI ASIDE1` for `asid`: the ASID in bits 48 to 63.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const fn asid_operand(asid: u16) -> u64 {
    (asid as u64) << 48
}

/// `ASIDBits`, bits 4 to 7, of a value of `ID_AA64MMFR0_EL1`.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const fn asid_bits(features: u64) -> u64 {
    (features >> 4) & 0xf
}

/// `AS`, bit 36, of a value of `TCR_EL1`.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const fn asid_size(translation: u64) -> u64 {
    (translation >> 36) & 1
}

/// The entry and the return of `el0.S`, with the offsets of the saved
/// context as their operands.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod routines {
    use krepi_kernel::context;

    core::arch::global_asm!(
        include_str!("el0.S"),
        OFFSET_X = const context::OFFSET_X,
        OFFSET_SP = const context::OFFSET_SP,
        OFFSET_ELR = const context::OFFSET_ELR,
        OFFSET_SPSR = const context::OFFSET_SPSR,
    );
}

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
unsafe extern "C" {
    /// The return to EL0 of `el0.S`: writes `ttbr0` into `TTBR0_EL1` and
    /// executes `ISB`, records `context` as the saved context of the
    /// current thread of the CPU, loads `SP_EL0`, `ELR_EL1` and `SPSR_EL1`
    /// from it, sets `SP_EL1` to `stack_top`, loads `x0` to `x30` from it and
    /// executes `ERET`. It invalidates no TLB entry and does not return.
    ///
    /// # Safety
    ///
    /// Every exception is masked. `context` is the saved context of the
    /// thread that is to run, aligned to 16 bytes and mapped for reads and
    /// writes at EL1 under `ttbr0` as before it, outside the kernel stack
    /// whose frames the call abandons, since the next entry writes below
    /// its top; the entry writes the context through the same pointer, and
    /// no reference to it is used after the call. `ttbr0` is the value that
    /// `Space::ttbr0` gives for the address space of the thread's process,
    /// whose tables map the kernel as the lower kernel set does, with the
    /// executing CPU in the CPU record of that address space. `stack_top`
    /// is the top of the kernel stack of the executing CPU, aligned to 16
    /// bytes, whose frames the call abandons.
    pub fn __el0_return(context: *mut Context, ttbr0: u64, stack_top: u64) -> !;
}

/// Writes the EL0 controls of the executing CPU: `CNTKCTL_EL1`,
/// `PMUSERENR_EL0` and `MDSCR_EL1` whole, with `COUNTER_CONTROL`,
/// `MONITOR_CONTROL` and `DEBUG_CONTROL`, and the eight bits of
/// `SCTLR_EL1` that govern EL0 by `system_control`, then executes `ISB`.
///
/// # Safety
///
/// The executing CPU runs at EL1 and has not entered EL0 yet; it is called
/// once for the CPU, before its first entry to EL0.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn write_controls() {
    let current: u64;
    // SAFETY: `SCTLR_EL1` is readable at EL1; the read has no side effect
    // and touches no memory, the stack or the flags.
    unsafe {
        asm!("mrs {}, sctlr_el1", out(reg) current, options(nomem, nostack, preserves_flags))
    };
    let system = system_control(current);
    // SAFETY: the writes change only what EL0 may access and how its
    // accesses trap, and the bits of `SCTLR_EL1` that govern EL0 alone, no
    // bit that EL1 depends on; the CPU has not entered EL0, as the caller
    // vouches. `ISB` makes them take effect before the CPU enters EL0. The
    // asm touches no memory, the stack or the flags.
    unsafe {
        asm!(
            "msr cntkctl_el1, {counter}",
            "msr pmuserenr_el0, {monitor}",
            "msr mdscr_el1, {debug}",
            "msr sctlr_el1, {system}",
            "isb",
            counter = in(reg) COUNTER_CONTROL,
            monitor = in(reg) MONITOR_CONTROL,
            debug = in(reg) DEBUG_CONTROL,
            system = in(reg) system,
            options(nomem, nostack, preserves_flags)
        )
    };
}

/// Loads the lower kernel set of root `root` into `TTBR0_EL1` with ASID 0
/// and executes `ISB`, for a CPU that has no thread to run.
///
/// # Safety
///
/// Every exception is masked; `root` is the physical address of the root of
/// the lower kernel set, whose plans have been executed to their `Sync`,
/// and which maps the code, the data and the stack of the CPU at the
/// addresses that it uses.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn load_kernel_tables(root: u64) {
    // SAFETY: the lower kernel set maps what the CPU uses at the same
    // addresses as the tables before it, as the caller vouches, so the next
    // instruction and the stack stay mapped; ASID 0 is held by no address
    // space. The asm is not `nomem`, so the accesses of the tables before it
    // stay on their side; it touches no stack or flags.
    unsafe { asm!("msr ttbr0_el1, {}", "isb", in(reg) root, options(nostack, preserves_flags)) };
}

/// Invalidates, on the executing CPU, the TLB entries of the ASID `asid`:
/// `TLBI ASIDE1` with the ASID in bits 48 to 63 of its operand, then
/// `DSB NSH`.
///
/// # Safety
///
/// Every exception is masked, and no CPU holds the root of the address
/// space of `asid` in its `TTBR0_EL1`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn invalidate_asid(asid: u16) {
    // SAFETY: the invalidation removes only cached translations of an
    // address space that no CPU holds, as the caller vouches; `DSB NSH`
    // completes it on this CPU. The asm touches no memory, the stack or the
    // flags.
    unsafe {
        asm!(
            "tlbi aside1, {}",
            "dsb nsh",
            in(reg) asid_operand(asid),
            options(nostack, preserves_flags)
        )
    };
}

/// The two fields that give the ASID capacity on the executing CPU, for
/// `address_space::asid_capacity`: `ASIDBits` of `ID_AA64MMFR0_EL1` and
/// `AS` of `TCR_EL1`.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub fn asid_fields() -> (u64, u64) {
    let (features, translation): (u64, u64);
    // SAFETY: EL1 reads `ID_AA64MMFR0_EL1` unless EL2 traps the read with
    // `HCR_EL2.TID3`, which no entry of krepi sets, and reads `TCR_EL1`. The
    // reads have no side effect and touch no memory, the stack or the flags.
    unsafe {
        asm!(
            "mrs {features}, id_aa64mmfr0_el1",
            "mrs {translation}, tcr_el1",
            features = out(reg) features,
            translation = out(reg) translation,
            options(nomem, nostack, preserves_flags)
        )
    };
    (asid_bits(features), asid_size(translation))
}

#[cfg(test)]
mod tests {
    use super::{asid_bits, asid_operand, asid_size, system_control};

    #[test]
    fn the_controls_write_the_eight_bits_of_el0_and_keep_the_others() {
        // The reset value of the Cortex-A76 of QEMU.
        assert_eq!(system_control(0x30c5_0838), 0x34c4_c838);
        assert_eq!(system_control(0), 0x0404_c010);
        assert_eq!(system_control(u64::MAX), !0x0101_0200);
        assert_eq!(system_control(system_control(0x30c5_0838)), 0x34c4_c838);
    }

    #[test]
    fn the_asid_takes_bits_48_to_63_of_the_operand() {
        assert_eq!(asid_operand(1), 1 << 48);
        assert_eq!(asid_operand(255), 0x00ff_0000_0000_0000);
        assert_eq!(asid_operand(u16::MAX), 0xffff_0000_0000_0000);
    }

    #[test]
    fn the_asid_fields_are_read_from_their_bits() {
        assert_eq!(asid_bits(0x0000_0000_0000_0025), 0b0010);
        assert_eq!(asid_bits(0xffff_ffff_ffff_ff0f), 0);
        assert_eq!(asid_size(1 << 36), 1);
        assert_eq!(asid_size(!(1 << 36)), 0);
    }
}
