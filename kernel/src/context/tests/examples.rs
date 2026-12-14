//! The examples of the feature document `docs/features/kernel/context.md`,
//! one test for each, named by its number.
//!
//! Feature: krepi.kernel.context

use super::*;
use core::mem::{align_of, size_of};

/// Example 1: the saved context is 816 bytes aligned to 16; `q` starts at
/// offset 288 and holds 512 bytes, and `fpcr` and `fpsr` follow at 800 and
/// 808.
#[test]
fn ex1_the_layout_of_the_saved_context() {
    assert_eq!((size_of::<Context>(), align_of::<Context>()), (816, 16));
    assert_eq!((OFFSET_Q, OFFSET_FPCR - OFFSET_Q), (288, 512));
    assert_eq!((OFFSET_FPCR, OFFSET_FPSR), (800, 808));
}

/// Example 2: `Context::new(0x10000000, 0x10004000)` has `elr`
/// `0x10000000`, `sp` `0x10004000`, `spsr` `0x340`, and every other field
/// 0, FPCR and FPSR among them; it passes `validate` with the code range
/// `0x10000000+0x1000` and the stack range `0x10003000+0x1000`.
#[test]
fn ex2_the_initial_context_of_a_thread() {
    let context = Context::new(0x1000_0000, 0x1000_4000);
    let expected = (
        [0; 31],
        0x1000_4000,
        0x1000_0000,
        0x340,
        0,
        0,
        [0; 32],
        0,
        0,
    );
    assert_eq!(fields(&context), expected);
    let bounds = Bounds::new(0x1000_0000, 0x1000, 0x1000_3000, 0x1000);
    assert_eq!(bounds.map(|bounds| context.validate(&bounds)), Ok(Ok(())));
}

/// Example 3: a code range of `0x1000` bytes at `0xfffffffffffff000`
/// ends at $2^{64}$ and is refused with `CodeRange`, before the stack range
/// is checked; `0xffc` bytes there are accepted. This is the rejected input
/// of the feature.
#[test]
fn ex3_a_code_range_that_reaches_the_end_of_64_bits_is_refused() {
    let refused = Bounds::new(0xffff_ffff_ffff_f000, 0x1000, 0x1000_3008, 0);
    assert_eq!(refused.err(), Some(ContextError::CodeRange));
    let accepted = Bounds::new(0xffff_ffff_ffff_f000, 0xffc, 0x1000_3000, 0x1000);
    assert!(accepted.is_ok());
}

/// Example 4: with the code range `0x10000000+0x1000`, a return address of
/// `0x10000ffc`, the last instruction of the range, passes; `0x10001000`
/// is refused with `ProgramCounter`, and `0x10000ffe` too.
#[test]
fn ex4_the_last_instruction_of_the_code_range() {
    let validate = |elr: u64| Context::new(elr, 0x1000_4000).validate(&bounds());
    assert_eq!(validate(0x1000_0ffc), Ok(()));
    assert_eq!(validate(0x1000_1000), Err(ContextError::ProgramCounter));
    assert_eq!(validate(0x1000_0ffe), Err(ContextError::ProgramCounter));
}

/// Example 5: with the stack range `0x10003000+0x1000`, a stack pointer of
/// `0x10004000`, the top of the range, passes; `0x10004010` is refused
/// with `StackPointer`, and `0x10003ff8` too.
#[test]
fn ex5_the_top_of_the_stack_lies_in_the_range() {
    let validate = |sp: u64| Context::new(0x1000_0000, sp).validate(&bounds());
    assert_eq!(validate(0x1000_4000), Ok(()));
    assert_eq!(validate(0x1000_4010), Err(ContextError::StackPointer));
    assert_eq!(validate(0x1000_3ff8), Err(ContextError::StackPointer));
}

/// Example 6: an SPSR of `0xf0000340`, every flag of NZCV set, passes; one
/// of `0x1340`, with `PSTATE.SSBS` set, and one of `0x345`, EL1 with
/// `SP_EL1`, are refused with `Pstate`.
#[test]
fn ex6_nzcv_and_nothing_else() {
    let validate = |spsr: u64| {
        let mut context = initial();
        context.spsr = spsr;
        context.validate(&bounds())
    };
    assert_eq!(validate(0xf000_0340), Ok(()));
    assert_eq!(validate(0x1340), Err(ContextError::Pstate));
    assert_eq!(validate(0x345), Err(ContextError::Pstate));
}

/// Example 7: on the initial context with register $i$ of `x0` to `x30`
/// holding $i + 11$, `set_return_registers` with `0x0`, `0xffffffffffffffff`,
/// `0x8000000000000000`, `0x0`, `0x2a` and `0x0` writes `x0` to `x5` and
/// leaves `x6` `0x11`; with `elr` moved to `0x10001000`,
/// `set_return_values` with `0x1` and `0x2` is refused with
/// `ProgramCounter` and changes nothing.
#[test]
fn ex7_the_results_of_a_call() {
    let mut context = initial();
    for (register, value) in context.x.iter_mut().enumerate() {
        *value = register as u64 + 11;
    }
    let values = [0x0, u64::MAX, 1 << 63, 0x0, 0x2a, 0x0];
    assert_eq!(context.set_return_registers(&bounds(), values), Ok(()));
    assert_eq!(
        context.x[..7],
        [0x0, u64::MAX, 1 << 63, 0x0, 0x2a, 0x0, 0x11]
    );
    context.elr = 0x1000_1000;
    let before = fields(&context);
    let refused = context.set_return_values(&bounds(), 0x1, 0x2);
    assert_eq!(refused, Err(ContextError::ProgramCounter));
    assert_eq!(fields(&context), before);
}
