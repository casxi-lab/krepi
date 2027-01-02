//! What the test images `el0-processes`, `process-faults` and `process-end` share: the record
//! of an entry from EL0, and, for the first two, the kernel sentinel and a software step of EL0.
//!
//! Feature: krepi.kernel.user-execution

use core::arch::asm;
use krepi_kernel::address_space::{Cause, Exception, classify};
use krepi_qemu_virt::uart;

/// The value of the kernel sentinel.
pub const SENTINEL_VALUE: u64 = 0x5345_4e54_494e_454c;

/// The kernel sentinel, which the lower kernel set maps for EL1 alone.
#[unsafe(export_name = "krepi_test_sentinel")]
static mut SENTINEL_WORD: u64 = SENTINEL_VALUE;

/// The address and the value of the kernel sentinel.
pub fn sentinel() -> [u64; 2] {
    let word = &raw const SENTINEL_WORD;
    // SAFETY: the sentinel is a static of the image, which EL0 cannot write and the image
    // does not.
    let value = unsafe { word.read_volatile() };
    [word.addr() as u64, value]
}

/// The address of the fault record of a user fault, or none, by the table of the contract.
pub fn address(cause: Cause, esr: u64, far: u64) -> Option<u64> {
    match (cause, esr >> 26 & 0x3f) {
        (Cause::DataTranslation | Cause::DataPermission, _)
        | (Cause::InstructionTranslation | Cause::InstructionPermission, _)
        | (Cause::Alignment, 0x24 | 0x22) => Some(far),
        _ => None,
    }
}

/// Writes the record of an entry from EL0, for a user fault with that of the fault.
pub fn record(vector: u64, esr: u64, elr: u64, far: u64) {
    let (exception, cause) = classify(vector, esr).unzip();
    let class = match exception {
        Some(Exception::Svc) => "svc",
        Some(Exception::DataAbort) => "data-abort",
        Some(Exception::InstructionAbort) => "instruction-abort",
        Some(Exception::PcAlignment) => "pc-alignment",
        Some(Exception::SpAlignment) => "sp-alignment",
        Some(Exception::TrappedAccess) => "trapped-access",
        Some(Exception::Breakpoint) => "breakpoint",
        Some(Exception::Unknown) => "unknown",
        Some(Exception::Other) => "other",
        Some(Exception::Irq) => "irq",
        None => "none",
    };
    uart::print(format_args!(
        "CASXI_ENTRY vector={vector} ESR={esr:#018x} ELR={elr:#018x} FAR={far:#018x} class={class}"
    ));
    if let Some(cause) = cause.flatten() {
        let ec = esr >> 26 & 0x3f;
        uart::print(format_args!(" cause={} ec={ec:#04x}", value(cause)));
        match address(cause, esr, far) {
            Some(address) => uart::print(format_args!(" address={address:#018x}")),
            None => uart::print(format_args!(" address=none")),
        }
    }
    uart::print(format_args!("\n"));
}

/// The value of a cause in the user-fault table of the contract.
pub fn value(cause: Cause) -> u64 {
    match cause {
        Cause::DataTranslation => 1,
        Cause::DataPermission => 2,
        Cause::InstructionTranslation => 3,
        Cause::InstructionPermission => 4,
        Cause::Alignment => 5,
        Cause::Undefined => 6,
        Cause::TrappedAccess => 7,
        Cause::Breakpoint => 8,
        Cause::Other => 9,
    }
}

/// Arms a software step of EL0 for the next return to EL0: unlocks the OS Lock and sets
/// `SS`, bit 0, of `MDSCR_EL1`. The value of `MDSCR_EL1` before.
pub fn arm_step() -> u64 {
    let controls: u64;
    // SAFETY: with the OS Lock unlocked and `MDSCR_EL1.SS` set, a return to EL0 with
    // `SPSR.SS` clear takes a software step exception to EL1 before the first instruction
    // at EL0; `KDE` stays clear, so no debug exception is taken at EL1. `ISB` makes the
    // writes take effect before the return. The asm touches no memory, the stack or the
    // flags.
    unsafe {
        asm!("mrs {0}, mdscr_el1", "orr {1}, {0}, #1", "msr oslar_el1, xzr",
            "msr mdscr_el1, {1}", "isb", out(reg) controls, out(reg) _,
            options(nomem, nostack, preserves_flags))
    };
    controls
}

/// Writes `controls`, the value before [`arm_step`], back into `MDSCR_EL1`. The OS Lock
/// stays unlocked, which, with `SS`, `MDE` and `KDE` clear, enables no debug exception.
pub fn disarm_step(controls: u64) {
    // SAFETY: the value is the one that the EL0 controls wrote, with no software step,
    // breakpoint or watchpoint; `ISB` makes it take effect before the next return to EL0.
    // The asm touches no memory, the stack or the flags.
    unsafe {
        asm!("msr mdscr_el1, {}", "isb", in(reg) controls,
            options(nomem, nostack, preserves_flags))
    };
}
