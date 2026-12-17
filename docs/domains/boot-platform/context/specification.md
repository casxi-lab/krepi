---
specifications:
  - Krepi.Spec.Context.Basic
  - Krepi.Spec.Context.Validate
  - Krepi.Spec.Context.Results
  - Krepi.Spec.Context.Entry
  - Krepi.Spec.Context.Witnesses
---

# Context specification

The Lean specification of the `context` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable
and public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: the entries of the core make a fixed
number of comparisons, and a run of the model of the adapter is structural
recursion on its list of steps. The modules lie below
[`verification/Krepi/Spec/Context/`](../../../../verification/Krepi/Spec/Context/)
and import Lean core and the earlier modules of the component alone. The
[proof path](proof.md) plans the proof of the code against this
specification, as the planned target `context`.

This page describes the modules of the specification: the saved context
with its layout and constants, the bounds and the validation, and the
results of a call, the core rows 68 to 73 of the
[entry table](contract.md#entry-points); and an abstract model of the save
and the restore of the adapter, row 74, which the assembly is to refine and
which is no part of the target. The component has no shared field: the
saved context is per-thread, and the registers and FPEN are per-CPU
([state fields](contract.md#state-fields)), so no transaction holds a token,
and a completer writes a saved context only while it owns it, a premise of
the [proof path](proof.md#premises). The invariants and the properties are
stated in two modules below
[`verification/Krepi/SpecProperties/Context/`](../../../../verification/Krepi/SpecProperties/Context/),
`Invariants` and `Properties`, which import the specification alone and lie
on the statement side ([Invariants](#invariants), [Properties](#properties)).
Each proposition that a theorem is to prove is a definition there,
registered in
[`verification/statements.json`](../../../../verification/statements.json)
with its theorem below
[`verification/Krepi/Proofs/Context/`](../../../../verification/Krepi/Proofs/Context/),
which proves it
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
The specification tests are stated the same way in `Stp` below
[`verification/Krepi/SpecTests/Context/`](../../../../verification/Krepi/SpecTests/Context/),
with their theorems in `Krepi.Proofs.Context.Stp`
([Specification tests](#specification-tests)). The witnesses that the
specification is not vacuous are proved in `Witnesses`
([Witnesses](#witnesses)), and
[`Krepi.SpecTests.Context.Replay`](../../../../verification/Krepi/SpecTests/Context/Replay.lean)
replays the cases of the
[vector file](../../../../verification/vectors/boot-platform/context.vectors)
through the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

A saved context is a value, `Context`, and the entries of the core return
values: `Bounds.new` an `Except Error Bounds`, `Context.validate` an
`Except Error Unit`, and the two write entries an `Except Error Context`,
the context after the call. A failure is one error and nothing else, so a
refused call changes no field. The model of the adapter is a state `Cpu T`
of one CPU and `T` threads; its save returns the state after it, and its
return an `Except Error (Cpu T)` that fails exactly when `validate` refuses
the context. The save and the restore are the two transitions of the model;
a run of it is a list of `Step`, which adds the steps of the components
between which they sit, and `Cpu.step` gives no state for a step that the
phase does not admit. The modification set of each entry and of each step:

| Entry | Writes |
| --- | --- |
| `Context.new`, `Bounds.new`, `Context.validate` | Nothing: the first two build a value from their arguments alone |
| `Context.setReturnValues` | `x0` and `x1` of the context, after `validate` passed |
| `Context.setReturnRegisters` | `x0` to `x5` of the context, after `validate` passed |
| `Cpu.save`, the step `save` | `q`, `fpcr`, `fpsr` and `tpidr` of the saved context of the current thread; FPEN of `cpacr`; the phase |
| `Cpu.restore`, the step `restore` | The registers of EL0, FPEN of `cpacr`, the phase and the current thread; no saved context |
| The steps `exception` and `eret` of the address-space component | The phase alone: from EL0 into the window of an entry, and from the window of a return to EL0 |
| The step `user` of EL0 | `q`, `fpcr`, `fpsr` and `tpidr` of the registers of EL0, not `tpidrro` |
| The step `results` of a completer | `x0` and the registers after it of the saved context of its thread, one for each value up to `x30` |
| The step `setTpidrro` of the kernel | `tpidrro` of the saved context of its thread |
| The step `create` of the kernel | The saved context of its thread, which becomes `Context.new` of its entry and stack pointer |

Each entry is stated for all of its inputs at their machine widths:

| Value | Lean type | Range |
| --- | --- | --- |
| `x0` to `x30` | `Vector UInt64 31` | Each $[0, 2^{64})$ |
| `sp`, `elr`, `spsr`, `tpidr`, `tpidrro`, `fpcr`, `fpsr` | `UInt64` | $[0, 2^{64})$; every bit of `spsr`, bits 32 to 63 among them |
| `q0` to `q31` | `Vector (BitVec 128) 32` | Each $[0, 2^{128})$, all 128 bits |
| The arguments of `Bounds::new` and the fields of `Bounds` | `UInt64` | $[0, 2^{64})$; every value of `Bounds`, also one that `Bounds::new` refuses |
| The arguments of `Context::new` and of the write entries | `UInt64`; the six values of `set_return_registers` a `Vector UInt64 6` | $[0, 2^{64})$ each |
| `CPACR_EL1` of the model | `UInt64` | Every value; FPEN is bits 20 and 21 |
| The FP/SIMD and TLS registers of EL0 | `UserRegs` | Every value |
| The threads and their saved contexts | `Fin T` and `Vector Context T` | Every `T` and every context |
| A run of the model | `List (Step T)` | Every list |

Inside a definition, arithmetic is on `Nat`, which does not wrap. The end
of a range, `start + len`, is exact (`rangeEnd`): rules 1 and 2 compare it
with $2^{64}$, so a range that would wrap is refused; rules 3 and 4 compare
`elr + 4` and `sp` with the ends on `Nat`, so `validate` reads every value
of `Bounds` without a wrap. Rule 5 compares `spsr` and `USER_PSTATE` outside
`NZCV_MASK` on `UInt64`. The functions are total, so "for every input the
entry returns" holds by construction.

## Model

### Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Context/Basic.lean): the
values that the other modules share. `Context` has the nine fields of the
[layout](contract.md#layout) in its order, and `Context.withResults` is the
write phase of the two write entries: it replaces `x0` and the registers
after it by the given values and keeps every other field. `Error` has the
five variants of `context::ContextError` in the order of the rules that
give them, with `Error.name` for the vectors. `Bounds` holds the start and
the length of the two ranges; the type admits any four values, since the
private fields of the Rust type are a guard of the proof path
([compile-time guards](proof.md#compile-time-guards)), and
`Bounds.WellFormed` states what `Bounds::new` admits. `USER_PSTATE` is
`0x340`, `NZCV_MASK` `0xf000_0000`, `DEFAULT_FPCR` and `DEFAULT_FPSR` 0, and
`Context.new entry sp` the [initial context](contract.md#initial-context).
The layout is a table of `Field`: the offset and the bytes of each field,
the bytes of one of its registers and their number, with `CONTEXT_SIZE` 816
and `CONTEXT_ALIGN` 16; the offset of a field is the value of its constant
`OFFSET_<NAME>`.

### Validate

[`Validate.lean`](../../../../verification/Krepi/Spec/Context/Validate.lean):
the five rules of [validation](contract.md#validation) as checks,
`codeRangeOk`, `stackRangeOk`, `pcOk`, `spOk` and `pstateOk`, and the two
entries that check them. `Bounds.new` checks rule 1 and then rule 2 and
gives the bounds of its four values; `Context.validate` checks rules 3, 4
and 5 in this order and reads `elr`, `sp` and `spsr` alone. Each gives the
error of the first rule that fails.

### Results

[`Results.lean`](../../../../verification/Krepi/Spec/Context/Results.lean):
`Context.setReturnValues` and `Context.setReturnRegisters`, each `validate`
of the whole context with the given bounds and then, only when it passes,
`Context.withResults` of two or six values. The write phase cannot fail.

### Entry

[`Entry.lean`](../../../../verification/Krepi/Spec/Context/Entry.lean): the
model of the adapter `fpsimd`, written from
[FP/SIMD and TLS state](contract.md#fpsimd-and-tls-state). A state `Cpu T`
holds the FP/SIMD and TLS registers of EL0 (`UserRegs`: `q0` to `q31`, FPCR,
FPSR, `TPIDR_EL0` and `TPIDRRO_EL0`), `CPACR_EL1`, the phase, the current
thread and the saved context of each of `T` threads. The phases are EL0,
the FP window of an entry up to the save, EL1 outside the windows, where
Rust code of the kernel runs, and the FP window of a return from the
restore to the `ERET`. FPEN is read with `fpen` and written by the
read-modify-write `withFpen`, which keeps every other bit; `fpTrapsAtEl1`
and `fpTrapsAtEl0` give the four encodings their traps.

- `Cpu.coldEntry` is the state after the cold entry: EL1 outside the
  windows, FPEN `0b00`, and any registers, current thread and saved
  contexts.
- `Cpu.save` stores `q0` to `q31`, FPCR, FPSR and `TPIDR_EL0` into the saved
  context of the current thread, not `TPIDRRO_EL0`, sets FPEN to `0b00` and
  leaves the window (`save-fp`, `save-tls`, `fpen-window`).
- `Cpu.restore t b` runs `validate` of the saved context of thread `t` with
  `b`, and only when it passes sets FPEN to `0b11`, loads the five
  registers of the context and enters the window of the return with `t`
  current (`fpen-window`, `restore-fp`, `restore-tls`).
- `Step` adds the steps that the save and the restore sit between: an
  exception from EL0, the `ERET`, EL0 writing its registers but
  `TPIDRRO_EL0`, and the kernel writing results into a saved context,
  writing its `tpidrro` or giving a thread a new initial context.
  `Cpu.step` admits each only in its phase, and `Cpu.run` runs a list.
  `new-context-clear` is the restore after such a new context, and
  `el1-fp-trap` the invariant `Cpu.FpWindow`.

The general registers, `SP_EL0`, `ELR_EL1` and `SPSR_EL1` of the entry and
the return are the address-space component's and are no registers of the
model. In the model a saved context changes in these fields only by the
steps `results` and `create`: the model does not track that the entry
stores them at every exception, or that the
[dispatch](../../runtime-sdk/dispatch/contract.md#execution-again) moves
the saved `elr` back by 4 for a call that executes again. Those writes
change no register of the model and no field that the restore loads; they
decide only whether `validate` lets a return take place. The states of the
model are those after each `ISB`, with every exception masked.

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Context/Invariants.lean):
the invariants of the values of the component and of the model, a check
that decides each, and 18 statements: that each check decides its
invariant (`Check...`), the establishment of each invariant by the
entries that build its values or by the cold entry, the preservation of
the invariants of the model by the save, by the restore and by every step
of a run, and the well-formedness of the frame after each operation that
changes a saved context. The rules are also stated as propositions on
`Nat` and on the bits, `CodeRule`, `StackRule`, `PcRule`, `SpRule` and
`PstateRule`, apart from the checks. Lines are those of the contract.

| Invariant | Kind | States | Established by | Preserved by | Read by | Decidable |
| --- | --- | --- | --- | --- | --- | --- |
| `Bounds.WellFormed` | Structural, of `Bounds` | The code range meets rule 1 and the stack range rule 2 (lines 183 and 184) | `Bounds::new` (`BoundsNewWellFormed`) | No entry changes bounds | `validate` and the write entries, whose ends then fit 64 bits; a premise of the target | Yes: `Bounds.checkWellFormed` (`CheckBoundsWellFormed`) |
| `Context.WellFormed` | Structural: the well-formedness of the context frame against the bounds of its thread | `elr`, `sp` and `spsr` meet rules 3 to 5 (lines 185 to 187): a frame that a return may restore (lines 195 to 199) | `Context::new` exactly when its entry and stack pointer meet rules 3 and 4 (`NewWellFormed`) | `set_return_values` and `set_return_registers` on success (`SetReturnValuesWellFormed`, `SetReturnRegistersWellFormed`); the save, for every saved context (`SaveWellFormed`); the restore, which changes none (`RestoreWellFormed`) | The return of the model (`RestoreOnlyValidated`) | Yes: `Context.checkWellFormed` (`CheckContextWellFormed`) |
| `Cpu.FpWindow` | Functional, of a CPU: the FP window | FPEN is `0b00` at EL1 outside the FP windows and `0b11` at EL0 and in the windows (lines 43 to 46, 282 and 283) | The cold entry (`ColdEntryFpWindow`) | The save and the restore, which set FPEN for the phase that they enter (`SaveFpWindow`, `RestoreFpWindow`); every step of a run (`StepFpWindow`): the steps `exception` and `eret` move the CPU between EL0 and a window, both with FPEN `0b11`, and the step `user` and the steps of the kernel keep the phase and write no bit of `cpacr` | `InvariantsOnEveryRun` | Yes: `Cpu.checkFpWindow` (`CheckFpWindow`) |
| `Cpu.TlsRo` | Functional, of a CPU: `TPIDRRO_EL0` of the current thread | At EL0 and in the FP windows, from a restore to the next save, `TPIDRRO_EL0` is `tpidrro` of the saved context of the current thread (lines 267 to 269, 336) | The cold entry (`ColdEntryTlsRo`) | The save, after which the saved context holds the register (`SaveTlsRo`), and the restore, which loads it from the context of the thread that it makes current (`RestoreTlsRo`); every step of a run (`StepTlsRo`): EL0 cannot write `TPIDRRO_EL0` (lines 267 to 269), the steps `exception` and `eret` change no register, and the save and the steps of the kernel end at EL1 outside the windows, where the invariant asks nothing | `ReturnRestoresUserState`, `InvariantsOnEveryRun` | Yes: `Cpu.checkTlsRo` (`CheckTlsRo`) |

The initial states are the results of `Context.new` and of `Bounds.new` and
the state of `Cpu.coldEntry`. Each check agrees with its invariant on every
value, so a check at run time can use it.

### Properties

[`Properties.lean`](../../../../verification/Krepi/SpecProperties/Context/Properties.lean):
eight cross-cutting properties, each a registered statement, with the
definitions that they need: `Context.SameBeyond`, the agreement of two
contexts outside the result registers that a write takes; `Step.LeavesThread`,
the steps that neither return to a thread, nor write its `tpidrro`, nor give
it a new context; and `UserRegs.initial`.

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `LayoutContiguous` | The fields lie one after another from offset 0 to 816, a multiple of 16, each with the bytes of its registers and on their size, and the vectors of `Context` hold 31 and 32 registers | [CTX-R01](requirements.md#ctx-r01) | [Layout](contract.md#layout), lines 114 to 124 |
| `InitialContextClear` | The first return of a thread after the kernel gave it `Context::new` loads 0 into the vector and TLS registers and the defaults into FPCR and FPSR, whatever its slot held and whatever steps that leave it alone ran between | [CTX-R02](requirements.md#ctx-r02) | `new-context-clear` (line 286); lines 168 and 169 |
| `BoundsNewExact` | `Bounds::new` gives `CodeRange` when rule 1 fails, otherwise `StackRange` when rule 2 fails, otherwise the bounds of its values | [CTX-R03](requirements.md#ctx-r03) | Rules 1 and 2, lines 189 and 290 to 292 |
| `ValidateExact` | `validate` gives the error of the first of rules 3 to 5 that fails and passes a well-formed frame; it reads `elr`, `sp`, `spsr` and the bounds alone | [CTX-R03](requirements.md#ctx-r03), [CTX-R04](requirements.md#ctx-r04) | Rules 3 to 5, lines 189 to 194 |
| `RestoreOnlyValidated` | A return of the model restores only a well-formed frame, and does not take place with a context that `validate` refuses | [CTX-R04](requirements.md#ctx-r04) | Lines 195 to 199 and 256 to 258 |
| `ResultsWriteOnlyResultRegisters` | Each write entry fails exactly when `validate` fails, with its error and no context, and otherwise writes its values to `x0` and `x1`, or `x0` to `x5`, and keeps every other field | [CTX-R05](requirements.md#ctx-r05) | [Results of a call](contract.md#results-of-a-call), lines 293 to 296 |
| `ReturnRestoresUserState` | A thread at EL0 whose `TPIDRRO_EL0` is that of its saved context takes an exception, is saved and, after steps that leave it alone, results written into its context among them, is returned to: at EL0 again it finds its FP/SIMD and TLS registers bit for bit | [CTX-R06](requirements.md#ctx-r06) | `save-fp`, `save-tls`, `restore-fp` and `restore-tls` (lines 280 to 285); lines 263 to 269 |
| `InvariantsOnEveryRun` | On every run from the cold entry the two invariants of the CPU hold, an FP/SIMD instruction traps at EL1 outside the windows and none traps at EL0, and `CPACR_EL1` keeps every bit outside FPEN | [CTX-R06](requirements.md#ctx-r06), [CTX-R07](requirements.md#ctx-r07) | `fpen-window` and `el1-fp-trap` (lines 282 and 283); line 337 |

### Specification tests

[`Stp.lean`](../../../../verification/Krepi/SpecTests/Context/Stp.lean): for
each requirement, one input that the specification must accept, with the
result that it must give, and one that it must reject, with the error or
outcome that it must give. Each test is a proposition, registered with its
theorem in `Krepi.Proofs.Context.Stp`, the name of the test with a
lower-case first letter, which proves it. Each instantiates the criterion
of its requirement and quotes the words that it instantiates in its
documentation comment. The expected results are literals written from
the requirements and the contract, never computed by the specification.
The criteria of CTX-R04, CTX-R06 and CTX-R07 are runs on QEMU virt; their
tests instantiate them on the model, with two threads on one CPU in the run
`RUN`: thread 0 enters by a call that yields, thread 1 runs and enters by
an interrupt, a result is written to thread 0, and thread 0 returns. The
tests on the model start from states that meet the invariants of the CPU:
`START`, at EL0 with FPEN `0b11` and three other bits of `CPACR_EL1` set,
and `KERNEL`, the state after the cold entry with the registers and the
saved contexts of `START`. Three requirements rule out an outcome rather
than an input, CTX-R01, CTX-R02 and CTX-R06; their rejecting tests take
that outcome on a concrete input, and each fails for a specification that
gave it. A context is a Lean value, so the copy of `cx-04` in the two tests
of CTX-R01 holds of every specification: it states value semantics, and
the layout tells specifications apart.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [CTX-R01](requirements.md#ctx-r01) | Accepted: `LayoutOfContract` | The layout; a copy of the context of `cx-04` | Size 816, alignment 16, the offset and bytes of each row; the copy keeps its vector registers, FPCR and FPSR after the original is cleared |
| [CTX-R01](requirements.md#ctx-r01) | Rejected: `LayoutHasNoOverlap` | The layout; the same copy | No two fields share a byte, `q` is not at 280, and the copy is not the cleared original |
| [CTX-R02](requirements.md#ctx-r02) | Accepted: `InitialContextOfVectors` | `cx-01`; a new context for thread 1 and its return | The initial context, valid in the ranges; the return loads 0 and the defaults |
| [CTX-R02](requirements.md#ctx-r02) | Rejected: `InitialContextInheritsNothing` | `cx-19`: a slot with every `x` `0x1122_3344` and every `q` all ones, then a new context | The new context is not the old one; its return loads zero vector registers |
| [CTX-R03](requirements.md#ctx-r03) | Accepted: `RangesAcceptedAtTheirEnds` | The ranges of the vectors; `elr` at both ends of the code range, `sp` at both ends of the stack range, NZCV all set | `ok` for each |
| [CTX-R03](requirements.md#ctx-r03) | Rejected: `FirstBrokenRuleRefused` | `elr` one instruction past the code range; `sp` 16 past the top; each of the 60 bits outside NZCV; a code range ending at $2^{64}$; two broken rules | `ProgramCounter`, `StackPointer`, `Pstate`, `CodeRange`; the error of the first rule |
| [CTX-R04](requirements.md#ctx-r04) | Accepted: `LegalContextReturns` | The context of `cx-03` for thread 1 | `ok`; the return reaches EL0 with thread 1 |
| [CTX-R04](requirements.md#ctx-r04) | Rejected: `RefusedContextNotRestored` | That context with the PC of `cx-15`, the SP of `cx-14` and SSBS set | `ProgramCounter`, `StackPointer`, `Pstate`; no return takes place |
| [CTX-R05](requirements.md#ctx-r05) | Accepted: `ResultsOfVectors` | `cx-21`; `cx-25`, six values then two | The context with those registers written and every other field kept |
| [CTX-R05](requirements.md#ctx-r05) | Rejected: `RefusedResultsWriteNothing` | `cx-23` and `cx-28`: the saved `elr` moved by a page | `ProgramCounter` and no context from either entry |
| [CTX-R06](requirements.md#ctx-r06) | Accepted: `RegistersAcrossInterleaving` | `RUN` | Thread 0 at EL0 with the registers that it left |
| [CTX-R06](requirements.md#ctx-r06) | Rejected: `NoRegistersOfOtherThread` | `RUN` | Thread 0 does not find the registers of thread 1, and the saved context of thread 1 holds them |
| [CTX-R07](requirements.md#ctx-r07) | Accepted: `FpAtEl0WithoutTrap` | `RUN`, at EL0 after each return | FPEN `0b11`, no trap at EL0 |
| [CTX-R07](requirements.md#ctx-r07) | Rejected: `FpTrapsAtEl1AfterEntry` | `RUN`, after the first entry and save | FPEN `0b00`, a trap at EL1, `CPACR_EL1` `0x3_0001`, otherwise unchanged |

### Witnesses

[`Witnesses.lean`](../../../../verification/Krepi/Spec/Context/Witnesses.lean):
the 21 theorems that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)),
registered under `specifications` in `verification/targets.json` and proved
in the module by `decide +kernel`, with no native decision. For each of the
five functions of the entry table, one input on which it succeeds, with the
value that it gives, and for each error that the contract gives it, one
input on which it fails with that error; a rule of several conditions has
one input for each. The value type with its layout and the constants of
rows 68 and 69 are read through the functions and have no witness of their
own. Three more witnesses state the error orders, and two refute the
variants of the specification that reject or accept every input.

| Function | Success | Errors | Order |
| --- | --- | --- | --- |
| `Context::new` | `newOk` | None: it cannot fail | - |
| `Bounds::new` | `boundsNewOk`: the ranges of the vectors, and two ranges that end below $2^{64}$ | `boundsNewCodeRange`, `boundsNewStackRange`: an empty range, a start and a length off their alignment, an end of $2^{64}$ | `boundsNewCodeBeforeStack` |
| `validate` | `validateOk`: the initial context, the last instruction, the bottom of the stack, NZCV set | `validateProgramCounter`, `validateStackPointer`, `validatePstate`: off alignment, below and past each range, bit 0, SSBS and bit 63 | `validatePcBeforeSp`, `validateSpBeforePstate` |
| `set_return_values` | `setReturnValuesOk` | `setReturnValuesProgramCounter`, `setReturnValuesStackPointer`, `setReturnValuesPstate` | - |
| `set_return_registers` | `setReturnRegistersOk` | `setReturnRegistersProgramCounter`, `setReturnRegistersStackPointer`, `setReturnRegistersPstate` | - |
| The target | `notAlwaysRejecting` | `notAlwaysSucceeding` | - |

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below. Lines are those of the contract; none of the readings changes what
the contract requires.

| Reading | Contract | Basis |
| --- | --- | --- |
| "Fits in 64 bits" is an exact end below $2^{64}$, so a range that ends at $2^{64}$ is refused | Rules 1 and 2, lines 183 and 184 | The largest `u64` is $2^{64} - 1$; `cx-09` and `cx-10` refuse `0xfffffffffffffffc+0x4` and `0xfffffffffffffff0+0x10` |
| `[elr, elr + 4)` lies in the code range when `code_start <= elr` and `elr + 4 <= code_start + code_len` on `Nat`, so a return address 4 below $2^{64}$ is refused | Rule 3, line 185 | `cx-07` refuses `0xfffffffffffffffc` |
| Rule 5 covers every bit of the 64-bit `spsr` outside NZCV, bits 32 to 63 among them | Rule 5, line 187 | The field is 8 bytes (line 119); `cx-06` inverts 60 single bits |
| `validate` is stated for every value of `Bounds`; what `Bounds::new` admits is the invariant `Bounds.WellFormed`, which the private fields keep | Lines 173 to 179; [Entry points](contract.md#entry-points), line 71 | Only `Bounds::new` builds the Rust value ([compile-time guards](proof.md#compile-time-guards)) |
| A write entry returns the context after the call, and a refusal returns the error alone | Lines 221 to 228, 293 to 296 | The Rust entries write their `&mut` argument; a refused call changes no field |
| `set_return_registers` takes its six values as one value of six words, `x0` to `x5` in order | Line 222 | "writes the six values to the result registers" |
| The return of the model is `validate` followed by `__fpsimd_restore`, which runs only when `validate` passed | Lines 256 to 258, 301 and 302 | The restore relies on its caller for that `validate` |
| A window of the model is one phase: the entry's ends at the save and the return's starts at the restore; the kernel writes a saved context only in the phase outside the windows, and EL0 writes every register of the model but `TPIDRRO_EL0` | Lines 43 to 46, 229 to 230, 267 to 269 | "Never while the thread executes at EL0"; `TPIDRRO_EL0` is read-only at EL0 |
| The writes of `CPACR_EL1` keep every bit outside FPEN; `ISB` and the masking of exceptions are not modelled, so a state is one after the `ISB` | Lines 254 and 255, 259 | "A read-modify-write of `CPACR_EL1` that changes no other field" |
| The model starts after the cold entry, with FPEN `0b00` and the CPU at EL1 outside the windows | Line 337 | "After the cold entry, only `__fpsimd_save` and `__fpsimd_restore` write it" |
| A write of results in the model is the step `results`, which writes its values from `x0` on and checks nothing: wider than the two write entries, so what holds of every run holds of the runs whose writes are theirs | Lines 221 to 228 | The entries write `x0` and `x1` or `x0` to `x5`, after `validate` passed |
| `fpTrapsAtEl1` and `fpTrapsAtEl0` read the traps from FPEN alone; that FPEN governs EL0 so needs `HCR_EL2.{E2H, TGE}` other than `{1, 1}` where EL2 exists, a premise of the platform that no statement states | Lines 241 to 249 | QEMU virt has no EL2, and a board that enters at EL2 drops to EL1 with `HCR_EL2.TGE` 0 |

### Vector notation

An input of the vector file is fields separated by single spaces, of which
a case gives those that its call reads, in this order and each once:

- `context=` the saved context of the test: `new(<entry>,<sp>)`, the
  context of `Context::new`, followed by `;` and `<field>=<value>` for each
  field that the test writes, in the order of the test; a field is a name of
  the layout, and the value of `x` or `q` a list;
- `code=` and `stack=` the ranges that the test gives `Bounds::new`, each
  `<start>+<length>`;
- `do=` the earlier calls of the test on the context, each `validate` or a
  write entry, joined by `;`, each on the context that the calls before it
  left; a case without one has none;
- `call=` the call of the case.

A value is `0x` and lowercase hexadecimal digits without a leading zero,
and zero, which the contract's notation also writes as 0, is `0x0`, as in
the other vector files. A list is the values of `x0` to `x30` or of `q0` to
`q31` joined by `,`, where `<value>*<n>` stands for a run of `n` equal
values, `n` at least 2 and in decimal digits without a leading zero, and
the canonical form writes every run of at least 2 equal values so: the
initial `x` is `0x0*31`.

The calls are `new(<entry>,<sp>)`; `validate`, which is `Bounds::new` with
`code=` and `stack=` and then `validate` of the context with the bounds, as
the notation of the contract reads the prototype's validation (line 429), so
`err=CodeRange` and `err=StackRange` are errors of `Bounds::new`;
`set_return_values(<x0>,<x1>)` and `set_return_registers(<x0>,...,<x5>)`,
`Bounds::new` and then the entry; and three calls that read a value of the
tests rather than an entry: `layout` for `cx-02`, `value`, the context as a
value, for `cx-13`, and `copy` for `cx-04`, a copy after which the test sets
the vector registers, FPCR and FPSR of the original to 0. An output is
`ok` followed by its fields or `err=<error>`. `new`, `value` and a write
entry that succeeds give the nine fields of the context, `x=` to `fpsr=`, in
the order of the layout; `validate` gives nothing after `ok`; `layout` gives
`size=` and `align=` and then the offset of each field by its name, in the
order of the layout table, with `q_bytes=` after `q=`, all in decimal, since
they count bytes; `copy` gives the vector registers, FPCR and FPSR of the
original and of the copy, `original.q=` to `copy.fpsr=`.

An input that cannot be read gives `malformed`, as the host tests read the
vector file. An input can be read when it holds exactly the fields that its
call reads, in the order above and each once: `call=` alone for `new` and
`layout`, `context=` and `call=` for `value` and `copy`, and `context=`,
`code=`, `stack=`, `do=` when the case has earlier calls, and `call=` for
`validate` and the write entries; when each value and each count has no
leading zero, each count is at least 2, each value fits in 64 bits or, for
a vector register, in 128, and each list holds the values of its registers
and no more; and when each call has the arguments of its form, `()` being
one empty argument. The input is read whole, the calls of `do=` and of
`call=` among it, before any call is made, so an input that cannot be read
is `malformed` also when `Bounds::new` refuses its ranges.

Each case of `cx-13` writes, from the initial context, every field of its
turn, and reads the context back as a value; the second case of `cx-25`
gives the six-register write as its `do=`.

### Vector disposition

Of the 29 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
19 have cases, 128 in all, and 10 have none.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 15 | `cx-01`, `cx-02`, `cx-04` to `cx-11`, `cx-14`, `cx-15`, `cx-21`, `cx-23`, `cx-25` | Every case is a line of the vector file |
| Replayed in part, 4 | `cx-03`, `cx-13`, `cx-19`, `cx-28` | `cx-03`: `validate` of the saved context, whose capture is the entry's and the save's; `cx-13`: the four contexts of the domain with FP/SIMD, read back; `cx-19`: `Context::new`, equal to that of `cx-01`; `cx-28`: the context with FP/SIMD. The domains without FP/SIMD do not apply ([behaviour changes](contract.md#legacy-test-vectors)) |
| No case, 10 | `cx-12`, `cx-16` to `cx-18`, `cx-20`, `cx-22`, `cx-24`, `cx-26`, `cx-27`, `cx-29` | Their Entry column names no entry of the component; `cx-17` does not apply |

A comment of the vector file names each vector, with the reason for one
without a case and the part of one replayed in part. The replay module
checks with `#guard` at least one case of each vector that has cases, and
inputs that cannot be read, each `malformed`; the whole file is replayed
through the same `replay` by the driver of
`cargo xtask formal vectors`, which compares each output with the output
that the host tests of the implementation, which read the inputs in the
same way, write for the same vector.

## Contract correspondence

Each row of the [entry table](contract.md#entry-points) and the Lean
definitions below `Krepi.Spec.Context` that state it:

| Line | Entries | Lean |
| --- | --- | --- |
| 68 | `context::Context` with its offset constants | `Context`; `Field` with `Field.offset`, `Field.bytes`, `Field.registerBytes`, `Field.registers`; `CONTEXT_SIZE`, `CONTEXT_ALIGN` |
| 69 | `USER_PSTATE`, `NZCV_MASK`, `DEFAULT_FPCR`, `DEFAULT_FPSR` | The constants of the same names |
| 70 | `Context::new` | `Context.new` |
| 71 | `Bounds::new` with `Bounds` and `ContextError` | `Bounds.new` with `codeRangeOk`, `stackRangeOk` and `rangeEnd`; `Bounds`; `Error` |
| 72 | `Context::validate` | `Context.validate` with `pcOk`, `spOk` and `pstateOk` |
| 73 | `set_return_values`, `set_return_registers` | `Context.setReturnValues`, `Context.setReturnRegisters`, with `Context.withResults` |
| 74 | `__fpsimd_save`, `__fpsimd_restore` | `Cpu.save`, `Cpu.restore` of the model, with `Cpu`, `UserRegs`, `Phase`, `fpen`, `withFpen` |

The rules of the contract and the definitions that state them:

| Contract | Lean, below `Krepi.Spec.Context` |
| --- | --- |
| [Terms](contract.md#terms): saved context, bounds, FP window, result registers, completer | `Context`; `Bounds`; `Phase.entryWindow`, `Phase.returnWindow`; `x0` to `x5`, which `Context.setReturnRegisters` writes; the step `Step.results`, wider than the two write entries |
| [Layout](contract.md#layout) | `Field` and its functions, `CONTEXT_SIZE`, `CONTEXT_ALIGN`; a context is a Lean value |
| [Initial context](contract.md#initial-context) | `Context.new`, `USER_PSTATE`, `DEFAULT_FPCR`, `DEFAULT_FPSR`; `Step.create` |
| [Validation](contract.md#validation) | The five checks, `Bounds.new`, `Context.validate`; `NZCV_MASK` |
| [Results of a call](contract.md#results-of-a-call) | `Context.setReturnValues`, `Context.setReturnRegisters`, `Context.withResults` |
| [FP/SIMD and TLS state](contract.md#fpsimd-and-tls-state), with its seven rules | `Cpu.save`, `Cpu.restore`, `Cpu.coldEntry`, `Step`, `Cpu.step`, `Cpu.run`; `FPEN_TRAP`, `FPEN_OPEN`, `fpTrapsAtEl1`, `fpTrapsAtEl0` |
| [Check and execute](contract.md#check-and-execute) | `Bounds.new` and `Context.validate` in the order of their rules; the write entries call `validate` before `Context.withResults`, and a failure returns the error alone |
| [Work bounds](contract.md#work-bounds) | No definition loops; `Cpu.run` folds over its list |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments |
| [State fields](contract.md#state-fields) | The saved contexts of `Cpu`, per thread; its registers and `cpacr`, per CPU; no shared field |

## Requirement correspondence

Each requirement, the definitions that state it, the registered statements
and specification tests that the theorems below `Krepi.Proofs.Context`
prove, and the cases of the vector file. The last column names what no
statement of this specification covers, with the open obligation that
carries it: the refinement of the assembly is the adapter's, an
[open obligation](contract.md#open-obligations) of this component, and the
general registers, the entry from EL0 and the return to it are those of the
[address-space](../../memory/address-space/contract.md#open-obligations)
component.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated |
| --- | --- | --- | --- | --- | --- |
| [CTX-R01](requirements.md#ctx-r01) | `Context`, `Field`, `CONTEXT_SIZE`, `CONTEXT_ALIGN` | `LayoutContiguous` | `LayoutOfContract`, `LayoutHasNoOverlap` | `cx-02`, `cx-04` | That the assembly uses the offsets |
| [CTX-R02](requirements.md#ctx-r02) | `Context.new` and the constants; `Step.create` | `NewWellFormed`, `InitialContextClear` | `InitialContextOfVectors`, `InitialContextInheritsNothing` | `cx-01`, `cx-19` | That the first return loads it on a CPU |
| [CTX-R03](requirements.md#ctx-r03) | `Bounds.new`, `Context.validate` | `BoundsNewExact`, `ValidateExact`, `BoundsNewWellFormed`, `CheckBoundsWellFormed`, `CheckContextWellFormed` | `RangesAcceptedAtTheirEnds`, `FirstBrokenRuleRefused` | `cx-05` to `cx-11`, `cx-14` | - |
| [CTX-R04](requirements.md#ctx-r04) | `Context.validate`; `Cpu.restore` | `ValidateExact`, `RestoreOnlyValidated`, `RestoreWellFormed` | `LegalContextReturns`, `RefusedContextNotRestored` | `cx-03`, `cx-15` | That the return executes no `ERET` |
| [CTX-R05](requirements.md#ctx-r05) | `Context.setReturnValues`, `Context.setReturnRegisters` | `ResultsWriteOnlyResultRegisters`, `SetReturnValuesWellFormed`, `SetReturnRegistersWellFormed` | `ResultsOfVectors`, `RefusedResultsWriteNothing` | `cx-21`, `cx-23`, `cx-25`, `cx-28` | Which results a call writes |
| [CTX-R06](requirements.md#ctx-r06) | `Cpu.save`, `Cpu.restore`, `Cpu.run` | `ReturnRestoresUserState`, `InvariantsOnEveryRun`, `CheckTlsRo`, `ColdEntryTlsRo`, `SaveTlsRo`, `RestoreTlsRo`, `StepTlsRo`, `SaveWellFormed` | `RegistersAcrossInterleaving`, `NoRegistersOfOtherThread` | `cx-13` | The assembly; the general registers, `SP_EL0` and NZCV |
| [CTX-R07](requirements.md#ctx-r07) | `Cpu.FpWindow`, `fpTrapsAtEl1`, `fpTrapsAtEl0` | `InvariantsOnEveryRun`, `CheckFpWindow`, `ColdEntryFpWindow`, `SaveFpWindow`, `RestoreFpWindow`, `StepFpWindow` | `FpAtEl0WithoutTrap`, `FpTrapsAtEl1AfterEntry` | - | The assembly, and that no other code writes `CPACR_EL1` |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and none loops | - | - | - | The time of a step |

### CTX-R01

[CTX-R01](requirements.md#ctx-r01), the layout, is the table of `Field` and
`Context` as a value, which `LayoutContiguous` states contiguous and exact.
The replay answers `cx-02` from the table and `cx-04` from a copy, which
holds of every Lean value and checks the reading and the printing of the
128-bit registers. That the assembly of the save, of the restore and of the
entry and the return reads and writes the fields at these offsets is shown
by the constant assertions of the module and the QEMU test, not by a
theorem; it is carried by the rows `kernel/arch/src/fpsimd.S` of the open
obligations of this component and `kernel/arch/src/el0.S` of those of the
address-space component.

### CTX-R02

[CTX-R02](requirements.md#ctx-r02), the initial context, is `Context.new`
with the four constants, and on the model the step `Step.create` and the
return after it, which `InitialContextClear` states clear. The replay
answers `cx-01` and `cx-19`. The refinement of the restore that loads it is
the row `new-context-clear` of the open obligations; the floating-point
environment that a thread inherits from its creator is set by EL0.

### CTX-R03

[CTX-R03](requirements.md#ctx-r03), the bounds and the validation, is
`Bounds.new` and `Context.validate` with the five rules, which
`BoundsNewExact` and `ValidateExact` state exactly, both ends of each range
and every bit of the SPSR included. The replay answers `cx-05` to `cx-11`
and `cx-14`. Nothing of the requirement is left to another component.

### CTX-R04

[CTX-R04](requirements.md#ctx-r04), no return with a refused context, is the
refusal of `validate`, SSBS set included, and on the model the return that
does not take place (`RestoreOnlyValidated`). The replay answers `cx-03` and
`cx-15`. That the return to EL0 executes no `ERET` with a refused context is
the address-space component's return, carried by its row
`kernel/arch/src/el0.S#return-validate`.

### CTX-R05

[CTX-R05](requirements.md#ctx-r05), the results of a call, is the two write
entries, which `ResultsWriteOnlyResultRegisters` states check first and
write the result registers alone. The replay answers `cx-21`, `cx-23`,
`cx-25` and `cx-28`. Which results each call writes is a rule of the
contract of that call.

### CTX-R06

[CTX-R06](requirements.md#ctx-r06), the user state across entries and
returns, is the save and the restore of the model, which
`ReturnRestoresUserState` states give a thread its FP/SIMD and TLS
registers back across any steps of other threads and any write of results,
with `TPIDRRO_EL0` by the invariant `Cpu.TlsRo`. The replay answers `cx-13`,
whose contexts read back as values. That the assembly refines the model is
carried by the eleven rows of the open obligations of this component; the
general registers, `SP_EL0` and NZCV are saved and loaded by the entry and
the return of the address-space component, carried by its rows
`kernel/arch/src/el0.S#entry-save-general`, `#entry-save-system` and
`#return-load`.

### CTX-R07

[CTX-R07](requirements.md#ctx-r07), software floating point at EL1, is the
invariant `Cpu.FpWindow`, which `InvariantsOnEveryRun` states on every run
from the cold entry with the traps of FPEN. That the assembly refines the
model is carried by the eleven rows of the open obligations of this
component, and that no other code of the kernel writes `CPACR_EL1` by the
review of its writes.

## Dependencies

- Lean core alone: the modules import no library and no specification of
  another component.
- The [address-space](../../memory/address-space/contract.md) component
  gives the ranges of `Bounds::new` and holds the entry from EL0 and the
  return to it, between which the model's steps sit.
- The [boot](../boot/contract.md) component sets FPEN to `0b00` at the cold
  entry, the initial state of the model.
- The vectors come from the prototype tree at the commit of the contract's
  [legacy test vectors](contract.md#legacy-test-vectors).
