//! The saved user context of a thread: its layout with the constants of the
//! offsets of its fields, the constants of its values and its initial
//! value, the bounds of a thread and the validation of a context against
//! them, and the write of the results of a call into a saved context.
//!
//! Feature: krepi.kernel.context
//!
//! The rules are those of the component's contract,
//! `docs/domains/boot-platform/context/contract.md`. The module is in layer
//! 1 of the module order of the core and refers to no other module of the
//! core. It touches no register and defines no callback for a hardware
//! action: the save and the restore of the registers of EL0 are those of
//! the adapters of `krepi_arch`, whose assembly takes the offsets of the
//! layout from the constants below. `Bounds::new`, `validate` and the two
//! write entries make all their checks before their first write and return
//! one error of [`ContextError`], the first of their order, and nothing
//! else; a refused entry changes nothing.
//!
//! The state of the component, as the contract's state fields classify it:
//!
//! - The saved context of a thread, every field of [`Context`], is
//!   per-thread. While the thread runs, the CPU that runs it owns it, from
//!   the save of an entry from EL0 to the restore of the return; while the
//!   thread is ready, the CPU of the run queue that holds it; while it is
//!   blocked, the object that it waits on, whose completer writes its
//!   results. While the thread executes at EL0, its user state is in the
//!   registers and no code reads the saved context. Its linearization points
//!   are the end of the save of an entry, the end of the write phase of
//!   [`Context::set_return_values`] or [`Context::set_return_registers`] in
//!   the transaction of the completer, and, for a call that is to be executed
//!   again, the write with which the dispatch moves the saved `elr` back to
//!   the `SVC`; a handover between two owners publishes it by the record that
//!   hands the thread over; with one CPU every owner is the executing CPU.
//! - `q0` to `q31`, FPCR, FPSR, `TPIDR_EL0` and `TPIDRRO_EL0` are per-CPU:
//!   from a restore to the next save they hold the values of the thread
//!   that the executing CPU runs, and after a save no code of the kernel
//!   reads them. The `ERET` after the restore is their linearization
//!   point. They are not published: each CPU has its own.
//! - `CPACR_EL1.FPEN` is per-CPU: after the cold entry only the save and the
//!   restore write it, and the `ISB` after each write is its linearization
//!   point. It is not published either.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`). [`Context`] is a `Copy` value of
//! fixed arrays, read and written by field and by constant index;
//! [`Bounds`] keeps its fields private, so only [`Bounds::new`] builds a
//! value and every value keeps the ranges of rules 1 and 2; each rule of
//! the validation is a function of its own that returns `bool`, and an end
//! that may pass 64 bits is checked with `checked_add`.

// The code shapes of the provable subset write `%` where Clippy suggests
// `is_multiple_of`, two comparisons where it suggests
// `RangeInclusive::contains`, and a `match` on `checked_add` where it
// suggests `is_some`: each of those would reach a library function without
// a model.
#![allow(
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    clippy::redundant_pattern_matching
)]

use core::mem::{align_of, offset_of, size_of};

#[cfg(test)]
mod tests;

/// The `PSTATE` of the initial context, `0x340`: M[3:0] `0b0000`, EL0 with
/// `SP_EL0`, and M[4] 0, AArch64; F, bit 6, and A, bit 8, set, so that FIQs
/// and SErrors taken to EL1 are masked at EL0; I, bit 7, clear, so that
/// IRQs reach EL1; D, bit 9, set, which masks no debug exception at EL0;
/// NZCV and every other bit 0.
pub const USER_PSTATE: u64 = 0x340;

/// The bits 28 to 31 of the SPSR, which hold NZCV: the only bits in which
/// the SPSR of a context that [`Context::validate`] accepts may differ from
/// [`USER_PSTATE`].
pub const NZCV_MASK: u64 = 0xf000_0000;

/// The FPCR of a new thread, `0x0000_0000`: every field 0, so RMode
/// `0b00`, round to nearest with ties to even, no flush to zero, NaN
/// operands propagate, the IEEE half-precision format and no trap enabled.
pub const DEFAULT_FPCR: u64 = 0x0000_0000;

/// The FPSR of a new thread, 0: no cumulative exception flag and no
/// saturation flag.
pub const DEFAULT_FPSR: u64 = 0;

/// The saved user context of one thread, `repr(C)` and aligned to 16 bytes,
/// 816 bytes, in the layout of the contract: the value that an entry from
/// EL0 stores and a return to EL0 loads. A context is a value: a copy holds
/// every field of the original, and a later change of one of the two leaves
/// the other unchanged.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub struct Context {
    /// `x0` to `x30`, by number.
    pub x: [u64; 31],
    /// `SP_EL0`, the stack pointer of EL0.
    pub sp: u64,
    /// `ELR_EL1`: the address at which the thread resumes at EL0.
    pub elr: u64,
    /// `SPSR_EL1`: the `PSTATE` with which the thread resumes, NZCV among
    /// it.
    pub spsr: u64,
    /// `TPIDR_EL0`, which EL0 reads and writes.
    pub tpidr: u64,
    /// `TPIDRRO_EL0`, which EL0 reads and only the kernel writes.
    pub tpidrro: u64,
    /// `q0` to `q31`, all 128 bits of each, by number.
    pub q: [u128; 32],
    /// FPCR.
    pub fpcr: u64,
    /// FPSR.
    pub fpsr: u64,
}

/// The offset of [`Context::x`].
pub const OFFSET_X: usize = 0;
/// The offset of [`Context::sp`].
pub const OFFSET_SP: usize = 248;
/// The offset of [`Context::elr`].
pub const OFFSET_ELR: usize = 256;
/// The offset of [`Context::spsr`].
pub const OFFSET_SPSR: usize = 264;
/// The offset of [`Context::tpidr`].
pub const OFFSET_TPIDR: usize = 272;
/// The offset of [`Context::tpidrro`].
pub const OFFSET_TPIDRRO: usize = 280;
/// The offset of [`Context::q`], 512 bytes.
pub const OFFSET_Q: usize = 288;
/// The offset of [`Context::fpcr`].
pub const OFFSET_FPCR: usize = 800;
/// The offset of [`Context::fpsr`].
pub const OFFSET_FPSR: usize = 808;

const _: () = assert!(size_of::<Context>() == 816);
const _: () = assert!(align_of::<Context>() == 16);
const _: () = assert!(offset_of!(Context, x) == OFFSET_X);
const _: () = assert!(offset_of!(Context, sp) == OFFSET_SP);
const _: () = assert!(offset_of!(Context, elr) == OFFSET_ELR);
const _: () = assert!(offset_of!(Context, spsr) == OFFSET_SPSR);
const _: () = assert!(offset_of!(Context, tpidr) == OFFSET_TPIDR);
const _: () = assert!(offset_of!(Context, tpidrro) == OFFSET_TPIDRRO);
const _: () = assert!(offset_of!(Context, q) == OFFSET_Q);
const _: () = assert!(offset_of!(Context, fpcr) == OFFSET_FPCR);
const _: () = assert!(offset_of!(Context, fpsr) == OFFSET_FPSR);

/// The errors of [`Bounds::new`] and [`Context::validate`], each of one
/// rule of the validation, in the order of the rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContextError {
    /// Rule 1: the code range is empty, its start or length is not a
    /// multiple of 4, or its end does not fit in 64 bits.
    CodeRange,
    /// Rule 2: the stack range is empty, its start or length is not a
    /// multiple of 16, or its end does not fit in 64 bits.
    StackRange,
    /// Rule 3: the return address is not a multiple of 4, or the instruction
    /// at it does not lie wholly in the code range.
    ProgramCounter,
    /// Rule 4: the stack pointer is not a multiple of 16, or it lies outside
    /// the stack range with its top included.
    StackPointer,
    /// Rule 5: the SPSR differs from [`USER_PSTATE`] in a bit outside
    /// [`NZCV_MASK`].
    Pstate,
}

/// The bounds of a thread: the code range `[code_start, code_start +
/// code_len)` and the stack range `[stack_start, stack_start + stack_len]`,
/// which the address-space component gives inside the EL0 window of the
/// process, and against which [`Context::validate`] checks a context. The
/// fields are private, so every value comes from [`Bounds::new`] and keeps
/// the ranges of rules 1 and 2.
#[derive(Clone, Copy)]
pub struct Bounds {
    code_start: u64,
    code_len: u64,
    stack_start: u64,
    stack_len: u64,
}

impl Bounds {
    /// The bounds of the code range `code_start` and `code_len` and of the
    /// stack range `stack_start` and `stack_len`: `CodeRange` when rule 1
    /// fails, and otherwise `StackRange` when rule 2 fails. It writes
    /// nothing.
    pub fn new(
        code_start: u64,
        code_len: u64,
        stack_start: u64,
        stack_len: u64,
    ) -> Result<Bounds, ContextError> {
        if !code_range_ok(code_start, code_len) {
            return Err(ContextError::CodeRange);
        }
        if !stack_range_ok(stack_start, stack_len) {
            return Err(ContextError::StackRange);
        }
        Ok(Bounds {
            code_start,
            code_len,
            stack_start,
            stack_len,
        })
    }
}

impl Context {
    /// The initial context of a new thread: `elr` is `entry`, `sp` is `sp`,
    /// the top of its initial stack, `spsr` is [`USER_PSTATE`], `fpcr` is
    /// [`DEFAULT_FPCR`] and `fpsr` [`DEFAULT_FPSR`], and every other field
    /// is 0. It reads nothing but its arguments, so no field comes from
    /// another thread.
    pub fn new(entry: u64, sp: u64) -> Context {
        Context {
            x: [0; 31],
            sp,
            elr: entry,
            spsr: USER_PSTATE,
            tpidr: 0,
            tpidrro: 0,
            q: [0; 32],
            fpcr: DEFAULT_FPCR,
            fpsr: DEFAULT_FPSR,
        }
    }

    /// Checks the context against `bounds` by rules 3, 4 and 5, in this
    /// order: `ProgramCounter`, `StackPointer` or `Pstate` for the first that
    /// fails. It reads `elr`, `sp` and `spsr` alone and writes nothing.
    pub fn validate(&self, bounds: &Bounds) -> Result<(), ContextError> {
        if !pc_ok(bounds, self.elr) {
            return Err(ContextError::ProgramCounter);
        }
        if !sp_ok(bounds, self.sp) {
            return Err(ContextError::StackPointer);
        }
        if !pstate_ok(self.spsr) {
            return Err(ContextError::Pstate);
        }
        Ok(())
    }

    /// Writes `x0` and `x1` of the context, the results of a call, after
    /// [`Context::validate`] with `bounds` passed; when it fails, its error,
    /// and no field changes. No other field changes either way.
    pub fn set_return_values(
        &mut self,
        bounds: &Bounds,
        x0: u64,
        x1: u64,
    ) -> Result<(), ContextError> {
        self.validate(bounds)?;
        self.x[0] = x0;
        self.x[1] = x1;
        Ok(())
    }

    /// Writes the six `values` to the result registers `x0` to `x5` of the
    /// context, in order, after [`Context::validate`] with `bounds` passed;
    /// when it fails, its error, and no field changes. No other field
    /// changes either way.
    pub fn set_return_registers(
        &mut self,
        bounds: &Bounds,
        values: [u64; 6],
    ) -> Result<(), ContextError> {
        self.validate(bounds)?;
        self.x[0] = values[0];
        self.x[1] = values[1];
        self.x[2] = values[2];
        self.x[3] = values[3];
        self.x[4] = values[4];
        self.x[5] = values[5];
        Ok(())
    }
}

/// Rule 1: the code range is not empty, `start` and `len` are multiples of
/// 4, and `start + len` fits in 64 bits.
fn code_range_ok(start: u64, len: u64) -> bool {
    if len == 0 || start % 4 != 0 || len % 4 != 0 {
        return false;
    }
    match start.checked_add(len) {
        Some(_) => true,
        None => false,
    }
}

/// Rule 2: the stack range is not empty, `start` and `len` are multiples of
/// 16, and `start + len` fits in 64 bits.
fn stack_range_ok(start: u64, len: u64) -> bool {
    if len == 0 || start % 16 != 0 || len % 16 != 0 {
        return false;
    }
    match start.checked_add(len) {
        Some(_) => true,
        None => false,
    }
}

/// Rule 3: `elr` is a multiple of 4, and `[elr, elr + 4)` lies in the code
/// range of `bounds`; a return address within 4 bytes of $2^{64}$ fails.
/// The end of the code range fits in 64 bits, since `bounds` meets rule 1.
fn pc_ok(bounds: &Bounds, elr: u64) -> bool {
    if elr % 4 != 0 || elr < bounds.code_start {
        return false;
    }
    match elr.checked_add(4) {
        Some(end) => end <= bounds.code_start + bounds.code_len,
        None => false,
    }
}

/// Rule 4: `sp` is a multiple of 16, and `stack_start <= sp <= stack_start
/// + stack_len`, the top of the stack included. The end of the stack range
/// fits in 64 bits, since `bounds` meets rule 2.
fn sp_ok(bounds: &Bounds, sp: u64) -> bool {
    sp % 16 == 0 && bounds.stack_start <= sp && sp <= bounds.stack_start + bounds.stack_len
}

/// Rule 5: `spsr` equals [`USER_PSTATE`] in every bit outside
/// [`NZCV_MASK`].
fn pstate_ok(spsr: u64) -> bool {
    spsr & !NZCV_MASK == USER_PSTATE & !NZCV_MASK
}
