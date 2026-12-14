//! The host tests of the module `context`: the layout of the saved context
//! and the values of its constants, the rules of `Bounds::new` and
//! `Context::validate` with their order, the write of the results of a call,
//! the examples of the feature document and the frozen vectors of the
//! contract.
//!
//! Feature: krepi.kernel.context
//!
//! The expected values come from the contract and its frozen vectors, never
//! from an earlier run. The ranges and the initial context below are those
//! that the contract gives the frozen vectors of the prototype's
//! `src/arch/aarch64/context/tests.rs`, with `CODE`, `STACK` and `PAGE`.

extern crate std;

use super::*;

mod examples;
mod layout;
mod results;
mod rules;

/// The start of the code range of the vectors, `CODE`.
const CODE: u64 = 0x1000_0000;

/// The start of the stack range of the vectors, `STACK`.
const STACK: u64 = 0x1000_3000;

/// A page, `PAGE`: the length of both ranges of the vectors.
const PAGE: u64 = 0x1000;

/// The bounds of the vectors: the code range `0x10000000+0x1000` and the
/// stack range `0x10003000+0x1000`.
fn bounds() -> Bounds {
    Bounds::new(CODE, PAGE, STACK, PAGE).expect("the ranges of the vectors")
}

/// The initial context of the vectors, `Context::new(0x10000000,
/// 0x10004000)`.
fn initial() -> Context {
    Context::new(CODE, STACK + PAGE)
}

/// The fields of a context in the order of the layout, which tests compare
/// bit for bit: `x`, `sp`, `elr`, `spsr`, `tpidr`, `tpidrro`, `q`, `fpcr`
/// and `fpsr`.
type Fields = ([u64; 31], u64, u64, u64, u64, u64, [u128; 32], u64, u64);

/// The fields of `context`.
fn fields(context: &Context) -> Fields {
    (
        context.x,
        context.sp,
        context.elr,
        context.spsr,
        context.tpidr,
        context.tpidrro,
        context.q,
        context.fpcr,
        context.fpsr,
    )
}

/// The initial context of the vectors with a value of its own in every
/// field that `validate` does not read: register $i$ of `x0` to `x30`
/// holds $i + 11$, as in the prototype's tests of the results of a call,
/// `tpidr` `0x1234`, `tpidrro` `0x5678`, every vector register all ones
/// and `fpcr` and `fpsr` nonzero.
fn filled() -> Context {
    let mut context = initial();
    for (register, value) in context.x.iter_mut().enumerate() {
        *value = register as u64 + 11;
    }
    context.tpidr = 0x1234;
    context.tpidrro = 0x5678;
    context.q = [u128::MAX; 32];
    context.fpcr = 0x40_0000;
    context.fpsr = 0x800_0010;
    context
}
