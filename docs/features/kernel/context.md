---
id: krepi.kernel.context
title: Saved user context
status: implemented
modules:
  - kernel/src/context.rs
  - kernel/arch/src/fpsimd.rs
  - kernel/arch/src/fpsimd.S
tests:
  - kernel/src/context/tests.rs
  - kernel/src/context/tests/examples.rs
  - kernel/src/context/tests/layout.rs
  - kernel/src/context/tests/results.rs
  - kernel/src/context/tests/rules.rs
  - kernel/arch/src/fpsimd.rs
  - user/harness/src/lib.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.Context.Refinement.Validate.contextNew
  - Krepi.Proofs.Context.Refinement.Validate.boundsNew
  - Krepi.Proofs.Context.Refinement.Validate.contextValidate
  - Krepi.Proofs.Context.Refinement.Results.contextSetReturnValues
  - Krepi.Proofs.Context.Refinement.Results.contextSetReturnRegisters
related:
  - krepi.kernel.user-execution
---

# Saved user context

## Summary

The saved user context of a thread is its user state as the kernel holds
it while the thread does not execute at EL0: `x0` to `x30`, `SP_EL0`, the
return address and status in `ELR_EL1` and `SPSR_EL1`, the TLS registers
`TPIDR_EL0` and `TPIDRRO_EL0`, all 128 bits of each of `q0` to `q31`, FPCR
and FPSR, in a fixed layout of 816 bytes that the assembly of the entry
from EL0 and of the return to it shares. The feature gives the initial
context of a new thread, with the default FPCR and FPSR; the bounds of a
thread, its code and stack ranges; the validation of a context against
them, which the return to EL0 runs before it restores a context; and the
write of the results of a call into a saved context.

The saved context is kernel state in EL1, owned by the kernel, one for each
thread; EL0 reads and writes its registers, never the saved context. This
feature does not enter or leave EL0, which the
[user execution](user-execution.md) feature does, and it does not create,
schedule or end threads, which the creation, scheduler and lifecycle
components compose from its entries. The adapter `fpsimd` of the
architecture crate saves the FP/SIMD and TLS registers at every entry from
EL0 and restores them at every return to it, with the switch of
`CPACR_EL1.FPEN`, so every thread at EL0 has FP/SIMD access.

## Interface

The module `context` of the core crate `krepi-kernel` has no ABI operation.
Its entries are those of the component's
[contract](../../domains/boot-platform/context/contract.md#entry-points):

- `Context`, a `Copy` value with a field for each row of the layout, and
  the offset of each field as a constant `OFFSET_<NAME>`, such as
  `OFFSET_ELR`, from which the assembly takes the offsets.
- `USER_PSTATE`, `0x340`; `NZCV_MASK`, `0xf000_0000`; `DEFAULT_FPCR` and
  `DEFAULT_FPSR`, both 0.
- `Context::new(entry, sp)`: the initial context of a new thread.
- `Bounds::new(code_start, code_len, stack_start, stack_len)`: the bounds of
  a thread, with `CodeRange` and `StackRange`.
- `Context::validate(&bounds)`: the check of a context against its bounds,
  with `ProgramCounter`, `StackPointer` and `Pstate`.
- `Context::set_return_values(&bounds, x0, x1)` and
  `Context::set_return_registers(&bounds, values)`: the write of the two or
  six results of a call.

Every entry is `pub`, with the value types that it takes and returns: the
architecture crate takes the offsets, and the test images of the board
crates call the entries for the threads that they create and run, until the
modules of the core above it do; for the root's thread the module `creation`
calls `Context::new`. The test images that run processes at EL0 create each
thread with `Context::new`, write its first argument and the results of
its calls with `set_return_values`, or with `set_return_registers` in the
case of the number that `context-switch` gives a process and of the fault
record that `context-validate` returns to its supervisor, and return to
it only after `validate` has passed with the bounds of the EL0 window.
Every error is one of `ContextError`.

## Semantics

- **Initial context.** `Context::new` gives a context whose `elr` is the
  entry, whose `sp` is the top of the initial stack and whose `spsr` is
  `USER_PSTATE`: EL0 with `SP_EL0` in AArch64, IRQs unmasked, FIQs and
  SErrors masked and D set. FPCR is `DEFAULT_FPCR`, which rounds to nearest
  with ties to even and enables no trap, FPSR is `DEFAULT_FPSR`, and every
  other field is 0, so no field comes from another thread.
- **Bounds.** `Bounds::new` refuses a code range that is empty, not aligned
  to 4 bytes or whose end does not fit in 64 bits with `CodeRange`, and then
  a stack range that is empty, not aligned to 16 bytes or whose end does
  not fit with `StackRange`. The fields of `Bounds` are private, so every
  value meets both rules.
- **Validation.** `validate` refuses, in this order, a return address that
  is not aligned to 4 bytes or whose instruction does not lie wholly in the
  code range with `ProgramCounter`, a stack pointer that is not aligned to
  16 bytes or lies outside the stack range with its top included with
  `StackPointer`, and an SPSR that differs from `USER_PSTATE` in a bit
  outside NZCV with `Pstate`. It reads `elr`, `sp` and `spsr` alone: the
  TLS registers are opaque values that it never dereferences, and the
  vector registers, FPCR and FPSR may hold any value.
- **Results.** `set_return_values` writes `x0` and `x1`, and
  `set_return_registers` writes `x0` to `x5`, after `validate` of the whole
  context has passed; a refused call returns its error and changes no
  field, and no call changes a field other than its result registers.
- **Checks first.** `Context::new`, `Bounds::new` and `validate` write
  nothing, and each entry returns the error of the first rule that fails.
- **Bounds of work.** Every entry makes a fixed number of comparisons and
  writes, with no loop. Nothing is allocated.

## Examples

### ex1: The layout of the saved context

The saved context is 816 bytes, aligned to 16 bytes. `q` starts at offset
288 and holds 512 bytes, 16 for each vector register, and `fpcr` and `fpsr`
follow at 800 and 808.

### ex2: The initial context of a thread

`Context::new(0x10000000, 0x10004000)` has `elr` `0x10000000`, `sp`
`0x10004000`, `spsr` `0x340` and every other field 0, FPCR and FPSR among
them. It passes `validate` with the code range `0x10000000+0x1000` and the
stack range `0x10003000+0x1000`.

### ex3: A code range that reaches the end of 64 bits is refused

A code range of `0x1000` bytes at `0xfffffffffffff000` ends at $2^{64}$, so
`Bounds::new` refuses it with `CodeRange`, before it checks the stack range;
`0xffc` bytes there are accepted. This is the rejected input of the
feature.

### ex4: The last instruction of the code range

With the code range `0x10000000+0x1000`, a return address of `0x10000ffc`,
the last instruction of the range, passes; `0x10001000`, the first byte
after it, and `0x10000ffe`, which is not aligned, are refused with
`ProgramCounter`.

### ex5: The top of the stack lies in the range

With the stack range `0x10003000+0x1000`, a stack pointer of `0x10004000`,
the top of the range, passes; `0x10004010`, above it, and `0x10003ff8`,
which is not aligned, are refused with `StackPointer`.

### ex6: NZCV and nothing else

An SPSR of `0xf0000340`, every flag of NZCV set, passes. One of `0x1340`,
in which a thread left `PSTATE.SSBS` set at EL0, and one of `0x345`, EL1
with `SP_EL1`, are refused with `Pstate`.

### ex7: The results of a call

On the initial context of ex2 with register $i$ of `x0` to `x30` holding
$i + 11$, `set_return_registers` with `0x0`, `0xffffffffffffffff`,
`0x8000000000000000`, `0x0`, `0x2a` and `0x0` writes `x0` to `x5` and
leaves `x6` at `0x11`. With `elr` moved to `0x10001000`, `set_return_values`
with `0x1` and `0x2` is refused with `ProgramCounter` and changes nothing.

## Design

- **A value in layer 1.** The module refers to no other module of the
  core and touches no register: the saved context is a value of fixed
  arrays, and the save and the restore of the registers belong to the
  entry and the return of the architecture crate, which take the offsets
  from the constants of the module.
- **Layout fixed when the code compiles.** Constant assertions fix the
  size, the alignment and every offset, so a change of the layout that the
  constants do not follow fails to build.
- **Bounds as a value.** The code and stack ranges are checked once, by
  `Bounds::new`, and then read by every check of a context; validation and
  the write of results never compute an end that wraps.
- **Check, then execute.** The write entries validate the whole context
  before their first write, so a refused call changes no field.
- **Several CPUs.** The saved context is per-thread state, which one owner
  at a time reads and writes: the CPU that runs the thread, the CPU of the
  run queue that holds it, or the object that it waits on
  ([state fields](../../domains/boot-platform/context/contract.md#state-fields)).
  The FP/SIMD and TLS registers and `CPACR_EL1.FPEN` are per-CPU. With one
  CPU every owner is the executing CPU.
- **Provable shapes.** The module follows the provable Rust subset in the
  code shapes of its
  [proof path](../../domains/boot-platform/context/proof.md#code-shapes):
  each rule is a function that returns `bool`, an end that may pass 64 bits
  is checked with `checked_add` taken apart with `match`, alignment is
  tested with `%`, and the results are written by index with no loop.

## References

- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026: the SIMD and floating-point
  registers, FPCR and FPSR, `SPSR_EL1` and the fields of PSTATE with
  `PSTATE.SSBS`, `ELR_EL1`, `SP_EL0`, `TPIDR_EL0` and `TPIDRRO_EL0`.
- Arm Limited, *Arm Cortex-A76 Core Technical Reference Manual*, revision
  r4p1, 2020: FPCR, whose bits 0 to 18 are RES0, and FEAT_SSBS.

## Implementation

- `kernel/src/context.rs`: `Context` with its offset constants and constant
  assertions, the constants of its values, `ContextError`, `Bounds`,
  `Context::new`, `Bounds::new`, `validate`, `set_return_values` and
  `set_return_registers`, with a function for each rule of the validation.
- `kernel/arch/src/fpsimd.S`: the routine `__fpsimd_save`, which the entry
  from EL0 calls, and the macro `__fpsimd_restore`, which the return to EL0
  expands in place; `kernel/arch/src/fpsimd.rs` assembles them with
  `el0.S`, with the offsets and the field FPEN as constant operands.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: the offsets, the size and the alignment
  against the layout of the contract; the bits of `USER_PSTATE` and of the
  default FPCR; the order of the rules of `Bounds::new` and of `validate`
  when several fail; each rule at a range that ends just below $2^{64}$ and
  at its other ends; a context whose fields other than `elr`, `sp` and
  `spsr` hold every bit set; each write entry with each error, and on a
  context whose every field holds a value of its own; the examples above;
  and the 19 frozen
  [vectors](../../domains/boot-platform/context/contract.md#legacy-test-vectors)
  that have a case of the component, whose outputs the results test writes
  for the comparison with the specification. They establish the rules on
  values in host memory.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  two compile-fail cases below `kernel/compile-fail/`: a struct literal of
  `Bounds` outside the module, which its private fields refuse, and an
  offset constant that differs from the offset of its field, which its
  assertion refuses.
- **QEMU and board.** The cases `root-boot`, `el0-processes`,
  `asid-reuse`, `context-switch` and `context-validate` of
  `cargo xtask qemu-boot` run processes at EL0 whose contexts
  `Context::new` gives, which return to EL0 only when `validate` passes,
  and whose FP/SIMD and TLS registers the adapter saves and restores. In
  `context-switch` two processes find every register of their
  initial context at their first instruction, the second after the first
  ran, and then switch at a call and at the timer interrupt for 64 rounds
  each, comparing at EL0 every register of the saved context, the 128 bits
  of each vector register among them, with values of the round; the image
  checks that `CPACR_EL1.FPEN` is `0b00` at each entry from EL0 and that
  none is an FP/SIMD trap, and ends with the trap of an FP/SIMD instruction
  in its Rust code after an entry from EL0. The case `el1-fp-trap` takes
  that trap after the cold entry. In `context-validate` the image changes
  the saved contexts of three processes at a call, to a return address
  below the code range, a stack pointer that is not a multiple of 16 and a
  PSTATE of EL1h; `validate` refuses each at the return with
  `ProgramCounter`, `StackPointer` and `Pstate`, the image restores none
  of them and ends each process by a user fault, after which no entry
  from EL0 comes from it, and writes its fault record into the saved
  context of a supervisor with `set_return_registers`; the supervisor runs
  on and checks each record, and a control process whose context the
  image leaves returns to EL0 and reaches its next call. No board run
  covers the feature.
- **Proofs.** The proof target `context` of `verification/targets.json`
  has the five functions of the contract's
  [entry table](../../domains/boot-platform/context/contract.md#entry-points)
  as its roots. For each root, a theorem listed in `theorems` states that
  the function returns what the specification gives, for a write entry the
  context after it, or its error in the same order, and that a failure
  writes nothing, for every input of its machine widths, under the premises
  of the [proof path](../../domains/boot-platform/context/proof.md); the
  gate builds and audits them and runs the registered mutants of the
  target, which the proofs reject. The specification of the component and
  its statements are proved, and the results that the host tests write are
  compared line by line with the replay of the specification by
  `cargo xtask formal vectors`. No theorem covers the save and the restore
  of the adapter, which are open obligations.

## Limitations

- No operation composes the entries: of the creation component only the boot
  of the root, which writes the initial context of the root's thread
  with `Context::new`, and `spawn_segment`, which writes none, exist, the
  dispatch component is not implemented, the modules
  `waits` and `ipc` write results with them
  only for composers that do not exist yet, and only the first return of
  the root and the returns that the test images compose run `validate`.
- One CPU: the handover of a saved context between CPUs is not covered.
