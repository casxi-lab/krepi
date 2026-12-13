//! The rules of the contract that the frozen vectors leave out: the order
//! of the rules of `Bounds::new` and of `validate` when several fail, each
//! part of rules 1 to 4 at the end of the address space, the fields that
//! `validate` does not read, the arguments of `Context::new`, and the write
//! entries with each error of `validate` and on a context whose every field
//! holds a value of its own.
//!
//! Feature: krepi.kernel.context

use super::*;

/// The highest address, $2^{64} - 1$.
const TOP: u64 = u64::MAX;

/// `Bounds::new` checks rule 1 before rule 2: with both ranges refused it
/// gives `CodeRange`, and with the stack range alone `StackRange`.
#[test]
fn bounds_new_checks_rule_1_before_rule_2() {
    let new =
        |code: (u64, u64), stack: (u64, u64)| Bounds::new(code.0, code.1, stack.0, stack.1).err();
    let bad_code = [(CODE, 0), (CODE + 2, PAGE), (CODE, 2), (TOP - 3, 8)];
    let bad_stack = [(STACK, 0), (STACK + 8, PAGE), (STACK, 8), (TOP - 15, 32)];
    for code in bad_code {
        for stack in bad_stack {
            assert_eq!(new(code, stack), Some(ContextError::CodeRange));
        }
        assert_eq!(new(code, (STACK, PAGE)), Some(ContextError::CodeRange));
    }
    for stack in bad_stack {
        assert_eq!(new((CODE, PAGE), stack), Some(ContextError::StackRange));
    }
    assert_eq!(new((CODE, PAGE), (STACK, PAGE)), None);
}

/// A range whose end is $2^{64}$ does not fit in 64 bits and is refused; a
/// code range that ends 4 bytes below it, and a stack range that ends 16
/// bytes below it, are accepted. The two ranges need not lie apart.
#[test]
fn ranges_end_below_the_top_of_the_address_space() {
    let code_end = Bounds::new(TOP - 0xfff, 0x1000, STACK, PAGE).err();
    assert_eq!(code_end, Some(ContextError::CodeRange));
    assert!(Bounds::new(TOP - 0xfff, 0xffc, STACK, PAGE).is_ok());
    let stack_end = Bounds::new(CODE, PAGE, TOP - 0xfff, 0x1000).err();
    assert_eq!(stack_end, Some(ContextError::StackRange));
    assert!(Bounds::new(CODE, PAGE, TOP - 0xfff, 0xff0).is_ok());
    assert!(Bounds::new(CODE, PAGE, CODE, PAGE).is_ok());
}

/// `validate` checks rule 3, then rule 4, then rule 5: with all three
/// broken it gives `ProgramCounter`, with rules 4 and 5 broken
/// `StackPointer`, and with rule 5 alone `Pstate`.
#[test]
fn validate_checks_rules_3_4_and_5_in_this_order() {
    let broken = |elr: u64, sp: u64, spsr: u64| {
        let mut context = initial();
        (context.elr, context.sp, context.spsr) = (elr, sp, spsr);
        context.validate(&bounds()).err()
    };
    let (pc, sp, pstate) = (CODE + PAGE, STACK + 8, USER_PSTATE | 1);
    let (good_pc, good_sp) = (CODE, STACK + PAGE);
    assert_eq!(broken(pc, sp, pstate), Some(ContextError::ProgramCounter));
    assert_eq!(
        broken(pc, good_sp, pstate),
        Some(ContextError::ProgramCounter)
    );
    assert_eq!(
        broken(pc, sp, USER_PSTATE),
        Some(ContextError::ProgramCounter)
    );
    assert_eq!(
        broken(good_pc, sp, pstate),
        Some(ContextError::StackPointer)
    );
    assert_eq!(broken(good_pc, good_sp, pstate), Some(ContextError::Pstate));
    assert_eq!(broken(good_pc, good_sp, USER_PSTATE), None);
}

/// Rule 3 holds the whole instruction at the return address in the code
/// range: at a code range that ends a word below $2^{64}$, the last word
/// passes, and a return address within 4 bytes of $2^{64}$ fails, since
/// its instruction would end beyond 64 bits. A return address below the
/// code range fails.
#[test]
fn rule_3_holds_the_whole_instruction_in_the_code_range() {
    let bounds = Bounds::new(TOP - 0xfff, 0xffc, STACK, PAGE).expect("rule 1 holds");
    let validate = |elr: u64| Context::new(elr, STACK + PAGE).validate(&bounds).err();
    assert_eq!(validate(TOP - 7), None);
    assert_eq!(validate(TOP - 0xfff), None);
    assert_eq!(validate(TOP - 3), Some(ContextError::ProgramCounter));
    assert_eq!(validate(TOP - 0x1003), Some(ContextError::ProgramCounter));
    assert_eq!(validate(TOP - 5), Some(ContextError::ProgramCounter));
}

/// Rule 4 accepts both ends of the stack range, its top included, also at
/// a stack range that ends 16 bytes below $2^{64}$ and at one that starts
/// at 0; it refuses the aligned address below the range and an address
/// above its top.
#[test]
fn rule_4_accepts_both_ends_of_the_stack_range() {
    let bounds = Bounds::new(CODE, PAGE, TOP - 0xfff, 0xff0).expect("rule 2 holds");
    let validate = |sp: u64| Context::new(CODE, sp).validate(&bounds).err();
    assert_eq!(validate(TOP - 0xfff), None);
    assert_eq!(validate(TOP - 0xf), None);
    assert_eq!(validate(TOP - 0x100f), Some(ContextError::StackPointer));
    assert_eq!(validate(TOP - 0x7), Some(ContextError::StackPointer));
    let low = Bounds::new(CODE, PAGE, 0, 0x10).expect("rule 2 holds");
    assert_eq!(Context::new(CODE, 0).validate(&low), Ok(()));
    assert_eq!(Context::new(CODE, 0x10).validate(&low), Ok(()));
}

/// `validate` reads `elr`, `sp` and `spsr` alone: a context whose general
/// registers, TLS registers, vector registers, FPCR and FPSR hold every
/// bit set passes, as the initial context does, and every bit of NZCV may
/// be set as well.
#[test]
fn validate_reads_no_other_field() {
    let mut context = initial();
    context.x = [TOP; 31];
    (context.tpidr, context.tpidrro) = (TOP, TOP);
    context.q = [u128::MAX; 32];
    (context.fpcr, context.fpsr) = (TOP, TOP);
    context.spsr = USER_PSTATE | NZCV_MASK;
    assert_eq!(context.validate(&bounds()), Ok(()));
}

/// `Context::new` puts its first argument into `elr` and its second into
/// `sp`, and every other field is that of the initial context, whatever
/// the two values are.
#[test]
fn new_takes_the_entry_and_the_stack_pointer_alone() {
    for (entry, sp) in [(0x40_0000_1000, 0x40_0020_0000), (TOP, 0), (0, TOP)] {
        let context = Context::new(entry, sp);
        let mut expected = fields(&initial());
        (expected.1, expected.2) = (sp, entry);
        assert_eq!(fields(&context), expected);
    }
}

/// Each write entry gives the error of the first broken rule of `validate`
/// and changes no field, for each of the three rules.
#[test]
fn a_refused_write_changes_no_field() {
    let cases = [
        (|c: &mut Context| c.elr = CODE + 2) as fn(&mut Context),
        |c| c.sp = STACK - 16,
        |c| c.spsr = USER_PSTATE | 1 << 12,
    ];
    let errors = [
        ContextError::ProgramCounter,
        ContextError::StackPointer,
        ContextError::Pstate,
    ];
    for (breaks, error) in cases.into_iter().zip(errors) {
        let mut before = filled();
        breaks(&mut before);
        let mut context = before;
        assert_eq!(context.set_return_values(&bounds(), 1, 2), Err(error));
        assert_eq!(fields(&context), fields(&before));
        let refused = context.set_return_registers(&bounds(), [9; 6]);
        assert_eq!(refused, Err(error));
        assert_eq!(fields(&context), fields(&before));
    }
}

/// The write entries change their result registers alone: on a context
/// whose every field holds a value of its own, `set_return_values` writes
/// `x0` and `x1` and `set_return_registers` `x0` to `x5`, and the other
/// general registers, `sp`, `elr`, `spsr`, the TLS fields, the vector
/// registers, FPCR and FPSR keep their values.
#[test]
fn the_write_entries_change_their_result_registers_alone() {
    let before = filled();
    let mut context = before;
    let values = [0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5];
    assert_eq!(context.set_return_registers(&bounds(), values), Ok(()));
    let mut expected = fields(&before);
    expected.0[..6].copy_from_slice(&values);
    assert_eq!(fields(&context), expected);
    assert_eq!(context.set_return_values(&bounds(), TOP, 0), Ok(()));
    (expected.0[0], expected.0[1]) = (TOP, 0);
    assert_eq!(fields(&context), expected);
}
