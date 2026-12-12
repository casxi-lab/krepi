//! The saved user context of a thread: the fields that the entry from EL0
//! stores and the return to EL0 loads, with the constants of their offsets.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The rules are those of the component's contract,
//! `docs/domains/boot-platform/context/contract.md`. The module holds, so
//! far, the first 272 bytes of the layout of the contract: the general
//! registers, the stack pointer of EL0 and the return address and status.
//! Their offsets are those of the whole layout, so the assembly of the
//! entry and the return of `krepi_arch::el0`, which takes them from the
//! constants below, does not change when the rest of the layout is added.
//! The module is in layer 1 of the module order of the core and refers to
//! no other module of the core. It follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`).

use core::mem::{align_of, offset_of};

/// The saved user context of one thread, `repr(C)` and aligned to 16 bytes,
/// as the entry from EL0 stores it and the return to EL0 loads it.
#[repr(C, align(16))]
pub struct Context {
    /// `x0` to `x30`, by number.
    pub x: [u64; 31],
    /// `SP_EL0`, the stack pointer of EL0.
    pub sp: u64,
    /// `ELR_EL1`: the address at which the thread resumes at EL0.
    pub elr: u64,
    /// `SPSR_EL1`: the `PSTATE` with which the thread resumes.
    pub spsr: u64,
}

/// The offset of [`Context::x`].
pub const OFFSET_X: usize = 0;
/// The offset of [`Context::sp`].
pub const OFFSET_SP: usize = 248;
/// The offset of [`Context::elr`].
pub const OFFSET_ELR: usize = 256;
/// The offset of [`Context::spsr`].
pub const OFFSET_SPSR: usize = 264;

const _: () = assert!(align_of::<Context>() == 16);
const _: () = assert!(offset_of!(Context, x) == OFFSET_X);
const _: () = assert!(offset_of!(Context, sp) == OFFSET_SP);
const _: () = assert!(offset_of!(Context, elr) == OFFSET_ELR);
const _: () = assert!(offset_of!(Context, spsr) == OFFSET_SPSR);

#[cfg(test)]
mod tests {
    use super::{Context, OFFSET_ELR, OFFSET_SP, OFFSET_SPSR, OFFSET_X};

    #[test]
    fn the_offsets_are_those_of_the_layout_of_the_contract() {
        assert_eq!(
            [OFFSET_X, OFFSET_SP, OFFSET_ELR, OFFSET_SPSR],
            [0, 248, 256, 264]
        );
        assert_eq!(core::mem::align_of::<Context>(), 16);
    }

    #[test]
    fn a_context_is_written_and_read_field_by_field() {
        let mut context = Context {
            x: [0; 31],
            sp: 0,
            elr: 0,
            spsr: 0,
        };
        context.x[30] = 30;
        context.sp = 0x40_0020_0000;
        context.elr = 0x40_0000_1000;
        context.spsr = 0x340;
        assert_eq!(
            (
                context.x[0],
                context.x[30],
                context.sp,
                context.elr,
                context.spsr
            ),
            (0, 30, 0x40_0020_0000, 0x40_0000_1000, 0x340)
        );
    }
}
