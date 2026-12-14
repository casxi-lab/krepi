//! The adapter of the context component: the save and the restore of the
//! FP/SIMD and TLS registers of EL0 in `fpsimd.S`, with the switch of
//! `CPACR_EL1.FPEN` that they need.
//!
//! Feature: krepi.kernel.context
//!
//! The rules are those of the section FP/SIMD and TLS state of the
//! component's contract, `docs/domains/boot-platform/context/contract.md`.
//! `__fpsimd_save` is a routine, which `__el0_entry` of `el0.S` calls with
//! the address of the saved context of the current thread after it stored
//! the general registers and before any Rust code: it stores `q0` to `q31`,
//! FPCR, FPSR and `TPIDR_EL0` into that context, then sets FPEN to `0b00`
//! and executes `ISB`. `__fpsimd_restore` is an assembly macro, which
//! `__el0_return` of `el0.S` expands in place after it loaded `TTBR0_EL1`
//! and before it loads the general registers, so that the return has no
//! call or branch: it sets FPEN to `0b11`, executes `ISB` and loads those
//! registers and `TPIDRRO_EL0` from the saved context that the return
//! loads. Each write of FPEN is a read-modify-write of `CPACR_EL1` that
//! keeps every other field. Neither checks anything or fails, and neither
//! is called from Rust: the return to EL0 relies on its caller for the
//! `validate` of the context, and the kernel, built for a target without
//! FP and SIMD, runs no Rust code while FPEN is `0b11`.
//!
//! This module assembles `fpsimd.S` and then `el0.S` of the adapter of the
//! address-space component, which uses the macro, with the offsets of the
//! saved context, the constants of `krepi_kernel::context`, and the field
//! [`FPEN`] as the operands, so neither file writes an offset as a number.
//! Like the other adapters, the assembly is compiled only for the
//! bare-metal target; the host tests check the constants and the layout
//! that it relies on.

/// `CPACR_EL1.FPEN`, bits 20 and 21: `0b11` traps no FP/SIMD instruction,
/// `0b00` traps those of EL0 and EL1 with the exception class `0x07`.
#[cfg(any(test, all(target_arch = "aarch64", target_os = "none")))]
const FPEN: u64 = 0b11 << 20;

/// The save and the restore of `fpsimd.S`, and the entry and the return of
/// `el0.S`, which call the save and expand the restore, with the offsets of
/// the saved context and [`FPEN`] as their operands.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod routines {
    use krepi_kernel::context;

    core::arch::global_asm!(
        include_str!("fpsimd.S"),
        include_str!("el0.S"),
        OFFSET_X = const context::OFFSET_X,
        OFFSET_SP = const context::OFFSET_SP,
        OFFSET_ELR = const context::OFFSET_ELR,
        OFFSET_SPSR = const context::OFFSET_SPSR,
        OFFSET_TPIDR = const context::OFFSET_TPIDR,
        OFFSET_TPIDRRO = const context::OFFSET_TPIDRRO,
        OFFSET_Q = const context::OFFSET_Q,
        OFFSET_FPCR = const context::OFFSET_FPCR,
        OFFSET_FPSR = const context::OFFSET_FPSR,
        FPEN = const super::FPEN,
    );
}

#[cfg(test)]
mod tests {
    use super::FPEN;
    use krepi_kernel::context::{
        Context, OFFSET_FPCR, OFFSET_FPSR, OFFSET_Q, OFFSET_TPIDR, OFFSET_TPIDRRO,
    };

    #[test]
    fn the_switch_writes_fpen_alone() {
        assert_eq!(FPEN, 0x0030_0000);
        // The read-modify-writes of the save, `BIC`, and of the restore,
        // `ORR`, give FPEN `0b00` and `0b11` and differ from the value read
        // in no other bit.
        for current in [0, u64::MAX, 0x0010_0000, 0x1234_5678_9abc_def0] {
            let (closed, open) = (current & !FPEN, current | FPEN);
            assert_eq!((closed >> 20 & 0b11, open >> 20 & 0b11), (0b00, 0b11));
            assert_eq!((closed ^ current) & !FPEN, 0);
            assert_eq!((open ^ current) & !FPEN, 0);
        }
    }

    #[test]
    fn the_paired_vector_stores_give_the_layout_of_the_context() {
        // Each STP or LDP of the routines moves q(2k) and q(2k + 1) at
        // OFFSET_Q + 32k as two 128-bit little-endian values; the saved
        // context holds q(n) at OFFSET_Q + 16n in the same form.
        let mut context = Context::new(0, 0);
        for (n, q) in context.q.iter_mut().enumerate() {
            *q = 0x0f0e_0d0c_0b0a_0908_0706_0504_0302_0100 ^ (n as u128) << 120;
        }
        (context.fpcr, context.fpsr) = (0x0400_0000, 0x0800_0000);
        (context.tpidr, context.tpidrro) = (0x5450_4944_5230, 0x5450_4944_5252);
        let bytes: &[u8] = {
            let base = (&raw const context).cast::<u8>();
            // SAFETY: the context is a live value of
            // `size_of::<Context>()` bytes, read as bytes while no
            // reference changes it.
            unsafe { core::slice::from_raw_parts(base, size_of::<Context>()) }
        };
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        for pair in 0..16 {
            let at = OFFSET_Q + 32 * pair;
            for (slot, n) in [(at, 2 * pair), (at + 16, 2 * pair + 1)] {
                assert_eq!(bytes[slot..slot + 16], context.q[n].to_le_bytes());
            }
        }
        assert_eq!(word(OFFSET_FPCR), 0x0400_0000);
        assert_eq!(word(OFFSET_FPSR), 0x0800_0000);
        assert_eq!(word(OFFSET_TPIDR), 0x5450_4944_5230);
        assert_eq!(word(OFFSET_TPIDRRO), 0x5450_4944_5252);
    }

    #[test]
    fn the_offsets_fit_the_immediates_of_the_routines() {
        // STP and LDP of Q registers take a multiple of 16 up to 1008; LDR
        // and STR of an X register a multiple of 8 up to 32760.
        assert!(OFFSET_Q.is_multiple_of(16) && OFFSET_Q + 480 <= 1008);
        for offset in [OFFSET_FPCR, OFFSET_FPSR, OFFSET_TPIDR, OFFSET_TPIDRRO] {
            assert!(offset.is_multiple_of(8) && offset <= 32760, "{offset}");
        }
    }
}
