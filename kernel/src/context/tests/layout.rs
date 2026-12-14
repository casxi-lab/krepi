//! The layout of the saved context and the values of the constants of the
//! module, against the tables and the rules of the contract.
//!
//! Feature: krepi.kernel.context

use super::*;
use core::mem::{align_of, offset_of, size_of};

/// Each offset constant equals the Offset column of the layout of the
/// contract and the offset of its field; the size is 816 and the alignment
/// 16, and the fields cover the context without a gap.
#[test]
fn the_offsets_are_those_of_the_layout_of_the_contract() {
    let constants = [
        OFFSET_X,
        OFFSET_SP,
        OFFSET_ELR,
        OFFSET_SPSR,
        OFFSET_TPIDR,
        OFFSET_TPIDRRO,
        OFFSET_Q,
        OFFSET_FPCR,
        OFFSET_FPSR,
    ];
    let table = [0, 248, 256, 264, 272, 280, 288, 800, 808];
    let offsets = [
        offset_of!(Context, x),
        offset_of!(Context, sp),
        offset_of!(Context, elr),
        offset_of!(Context, spsr),
        offset_of!(Context, tpidr),
        offset_of!(Context, tpidrro),
        offset_of!(Context, q),
        offset_of!(Context, fpcr),
        offset_of!(Context, fpsr),
    ];
    assert_eq!(constants, table);
    assert_eq!(offsets, table);
    assert_eq!((size_of::<Context>(), align_of::<Context>()), (816, 16));
    let bytes = [248, 8, 8, 8, 8, 8, 512, 8, 8];
    for (index, length) in bytes.iter().enumerate() {
        let end = table.get(index + 1).copied().unwrap_or(816);
        assert_eq!(table[index] + length, end, "field {index}");
    }
    assert_eq!(size_of::<[u64; 31]>(), 248);
    assert_eq!(size_of::<[u128; 32]>(), 512);
}

/// Each field of a context is written and read on its own, all 128 bits of
/// each vector register among them.
#[test]
fn a_context_is_written_and_read_field_by_field() {
    let mut context = Context::new(0, 0);
    context.x[30] = 30;
    context.sp = 0x40_0020_0000;
    context.elr = 0x40_0000_1000;
    context.spsr = 0x8000_0340;
    context.tpidr = 0x7;
    context.tpidrro = 0x8;
    context.q[31] = 1 << 127 | 1;
    context.fpcr = 0x40_0000;
    context.fpsr = 0x1;
    let mut x = [0; 31];
    x[30] = 30;
    let mut q = [0; 32];
    q[31] = 1 << 127 | 1;
    let expected = (
        x,
        0x40_0020_0000,
        0x40_0000_1000,
        0x8000_0340,
        0x7,
        0x8,
        q,
        0x40_0000,
        0x1,
    );
    assert_eq!(fields(&context), expected);
}

/// `USER_PSTATE` is `0x340`, field by field as the initial context of the
/// contract gives it: M[3:0] `0b0000`, M[4] 0, F and A set, I clear, D set,
/// NZCV and every other bit 0; `NZCV_MASK` holds bits 28 to 31.
#[test]
fn the_pstate_constants_are_those_of_the_contract() {
    let bit = |n: u32| (USER_PSTATE >> n) & 1;
    assert_eq!(USER_PSTATE & 0xf, 0b0000, "M[3:0], EL0 with SP_EL0");
    assert_eq!(bit(4), 0, "M[4], AArch64");
    assert_eq!((bit(6), bit(7), bit(8), bit(9)), (1, 0, 1, 1), "F, I, A, D");
    let named = 0xf | 1 << 4 | 1 << 6 | 1 << 7 | 1 << 8 | 1 << 9;
    assert_eq!(USER_PSTATE & !named, 0, "every other bit");
    assert_eq!(USER_PSTATE, 0x340);
    assert_eq!(NZCV_MASK, (0..4).map(|n| 1 << (28 + n)).sum::<u64>());
    assert_eq!(USER_PSTATE & NZCV_MASK, 0);
}

/// `DEFAULT_FPCR` gives every field of FPCR the value 0: RMode, bits 22
/// and 23, round to nearest with ties to even; FZ, bit 24, FZ16, bit 19,
/// DN, bit 25, and AHP, bit 26; the trap enables IOE, DZE, OFE, UFE, IXE
/// and IDE, bits 8 to 12 and 15; EBF, bit 13; and FIZ, AH and NEP, bits 0
/// to 2. `DEFAULT_FPSR` is 0.
#[test]
fn the_floating_point_defaults_are_those_of_the_contract() {
    let rmode = (DEFAULT_FPCR >> 22) & 0b11;
    let bits = [24, 19, 25, 26, 8, 9, 10, 11, 12, 15, 13, 0, 1, 2];
    assert_eq!(
        (rmode, bits.map(|bit| (DEFAULT_FPCR >> bit) & 1)),
        (0, [0; 14])
    );
    assert_eq!((DEFAULT_FPCR, DEFAULT_FPSR), (0, 0));
}
