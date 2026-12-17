module

public import Krepi.Spec.Context.Results
public import Krepi.Spec.Context.Entry

/-!
# Context: specification tests

The specification tests of the `context` component: for each requirement of
`docs/domains/boot-platform/context/requirements.md`, CTX-R01 to CTX-R07,
one input that the specification must accept, with the result that it must
give, and one that it must reject, with the error or the outcome that it
must give. Each test is a proposition on concrete values, contexts and runs
of the model of the save and the restore, and a theorem below
`Krepi.Proofs.Context.Stp` proves it. Each instantiates the criterion of its
requirement, the sentence of the requirement that begins "The criterion:",
and its docstring quotes the words of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: the layout from its table, the initial context from
`Initial context`, the errors from the rules of `Validation`, the registers
from the rules of `FP/SIMD and TLS state`, and the outputs of the rows of
the frozen vectors. None is computed by the specification. Where the
criterion is that the frozen vectors hold, the test takes the input of a
vector of the requirement's evidence, named in its docstring. A refused
call gives an error and no context, so the context of the caller is the one
from before the call.

The criteria of CTX-R04, CTX-R06 and CTX-R07 are runs on QEMU virt. Their
tests instantiate them on the model: the three illegal contexts of CTX-R04
on `validate` and on the return of the model, which does not take place;
the two interleaving processes of CTX-R06 as two threads of one CPU that
an entry by a call that yields and an entry by an interrupt alternate, with
a result written in between; and the trap of CTX-R07 as the value of FPEN
after an entry. The entry from EL0, the return to it and the general
registers are of the address-space component, which these tests do not
cover. Three requirements have no rejection of their own, since what they
rule out is an outcome and not an input: CTX-R01's layout, CTX-R02's
initial context and CTX-R06's registers. Their rejecting tests take the
outcome that the rule rules out on a concrete input, a field over another,
a register value of a destroyed thread and a register value of the other
thread, and each would fail for a specification that gave it.
-/

@[expose] public section

namespace Krepi.SpecTests.Context

open Krepi.Spec.Context

/-! ## Inputs -/

/-- The bounds of the vectors: the code range `0x1000_0000+0x1000` and the
stack range `0x1000_3000+0x1000`. -/
def BOUNDS : Bounds := ⟨0x1000_0000, 0x1000, 0x1000_3000, 0x1000⟩

/-- The initial context of the vectors, `Context::new(0x1000_0000,
0x1000_4000)`, written field by field from `Initial context`. -/
def INITIAL : Context :=
  ⟨Vector.replicate 31 0, 0x1000_4000, 0x1000_0000, 0x340, 0, 0, Vector.replicate 32 0, 0, 0⟩

/-- All 128 bits of a vector register set. -/
def ONES : BitVec 128 := 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff

/-- The saved context of the vectors of `src/execution/tests/returns.rs`:
the initial context with register $i$ of `x0` to `x30` holding $i + 11$,
every `q` all ones, `tpidr` `0x1234` and `tpidrro` `0x5678`. -/
def LOADED : Context :=
  ⟨#v[11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
      35, 36, 37, 38, 39, 40, 41],
    0x1000_4000, 0x1000_0000, 0x340, 0x1234, 0x5678, Vector.replicate 32 ONES, 0, 0⟩

/-- The six values of `cx-25`. -/
def SIX : Vector UInt64 6 := #v[0, 0xffff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0, 0x2a, 0]

/-- The vector registers of `cx-04`: register $i$ holds
`0x8000_0000_0000_0000` plus $i$ in its high 64 bits and
`0x1000_0000_0000_0000` plus $i$ in its low 64 bits. -/
def LANES : Vector (BitVec 128) 32 :=
  Vector.ofFn fun i =>
    BitVec.ofNat 128 ((0x8000_0000_0000_0000 + i.val) * 2 ^ 64 + 0x1000_0000_0000_0000 + i.val)

/-- The registers of EL0 that thread 0 of the runs leaves at its entry, those
that `cx-13` saves for its domain with FP/SIMD in its first turn: register
$r$ of `q0` to `q31` holding $2^{96} + r$, FPCR `0x40_0000`, FPSR 1,
`TPIDR_EL0` `0x1001` and `TPIDRRO_EL0` `0x1101`. -/
def REGS0 : UserRegs :=
  ⟨Vector.ofFn fun r => BitVec.ofNat 128 (2 ^ 96 + r.val), 0x40_0000, 1, 0x1001, 0x1101⟩

/-- The registers of EL0 that thread 1 of the runs leaves at its entry: every
`q` all ones, FPCR 0, FPSR `0x800_0010`, `TPIDR_EL0` `0x2002` and the
`TPIDRRO_EL0` `0x2101` of its saved context. -/
def REGS1 : UserRegs := ⟨Vector.replicate 32 ONES, 0, 0x800_0010, 0x2002, 0x2101⟩

/-- A CPU on which thread 0 runs at EL0 with `REGS0` and `CPACR_EL1`
`0x33_0001`: FPEN `0b11`, and bits 0, 16 and 17 set outside it, which every
write of FPEN is to keep; the saved context of thread 0 holds its
`TPIDRRO_EL0`, and that of thread 1 is the initial context with `tpidr`
`0x2001` and `tpidrro` `0x2101`. -/
def START : Cpu 2 :=
  { regs := REGS0, cpacr := 0x33_0001, phase := .el0, current := 0,
    saved := #v[{ INITIAL with tpidrro := 0x1101 },
      { INITIAL with tpidr := 0x2001, tpidrro := 0x2101 }] }

/-- `START` at EL1 outside the FP windows, where Rust code of the kernel
runs: FPEN `0b00` and the other bits of `CPACR_EL1` of `START`, `0x3_0001`.
It is the state after the cold entry with the registers, the current thread
and the saved contexts of `START`. -/
def KERNEL : Cpu 2 := { START with cpacr := 0x3_0001, phase := .kernel }

/-- A run of the two threads: thread 0 takes an exception by a call that
yields and is saved, thread 1 is returned to, runs at EL0 and leaves
`REGS1`, takes an exception by a timer interrupt and is saved, the call of
thread 0 gets its result 0 in `x0`, and thread 0 is returned to. -/
def RUN : List (Step 2) :=
  [.exception, .save, .restore 1 BOUNDS, .eret, .user (Vector.replicate 32 ONES) 0 0x800_0010 0x2002,
    .exception, .save, .results 0 [0], .restore 0 BOUNDS, .eret]

/-! ## CTX-R01: layout -/

/-- **CTX-R01, accepted.** Criterion: "the size, the alignment and each
offset equal those of the contract at compile time, and the frozen vectors
of the layout hold", here `cx-02` and `cx-04`: the size 816, the alignment
16 and the offset and bytes of each row of the table of `Layout`; and a copy
of a context with the vector registers of `cx-04`, FPCR `0x40_0000` and
FPSR `0x800_0010` keeps them after the original is cleared. A context is a
Lean value, so the copy holds of every specification: it states the value
semantics that the `Copy` of the Rust type and the layout assertions give,
and the size, the alignment and the table tell specifications apart.
Feature: `krepi.kernel.context`. -/
def LayoutOfContract : Prop :=
  CONTEXT_SIZE = 816 ∧ CONTEXT_ALIGN = 16 ∧
  Field.all.map (fun f => (f.name, f.offset, f.bytes)) =
    [("x", 0, 248), ("sp", 248, 8), ("elr", 256, 8), ("spsr", 264, 8), ("tpidr", 272, 8),
      ("tpidrro", 280, 8), ("q", 288, 512), ("fpcr", 800, 8), ("fpsr", 808, 8)] ∧
  let original := { INITIAL with q := LANES, fpcr := 0x40_0000, fpsr := 0x800_0010 }
  let copy := original
  let cleared := { original with q := Vector.replicate 32 0, fpcr := 0, fpsr := 0 }
  cleared.q = Vector.replicate 32 0 ∧ copy.q = LANES ∧ copy.fpcr = 0x40_0000 ∧ copy.fpsr = 0x800_0010

/-- **CTX-R01, rejected.** Criterion: "each offset equal those of the
contract". The layout has no rejection of its own, since every value of the
fields is a context; this test rejects a field over another: no two fields
of the table share a byte, so that `q` does not start at 280, inside
`tpidrro`; and the copy of `cx-04` does not take the clearing of the
original. The copy, as in `LayoutOfContract`, holds of every specification,
and the table and the offset of `q` tell specifications apart.
Feature: `krepi.kernel.context`. -/
def LayoutHasNoOverlap : Prop :=
  (∀ f ∈ Field.all, ∀ g ∈ Field.all, f ≠ g →
    f.offset + f.bytes ≤ g.offset ∨ g.offset + g.bytes ≤ f.offset) ∧
  Field.q.offset ≠ 280 ∧
  let original := { INITIAL with q := LANES, fpcr := 0x40_0000, fpsr := 0x800_0010 }
  let copy := original
  let cleared := { original with q := Vector.replicate 32 0, fpcr := 0, fpsr := 0 }
  copy.q ≠ cleared.q

/-! ## CTX-R02: initial context -/

/-- **CTX-R02, accepted.** Criterion: "the frozen vectors hold, and on QEMU
virt a new process finds these values in its registers at its first
instruction", here `cx-01`: `Context::new(0x1000_0000, 0x1000_4000)` is the
initial context, valid in the ranges of the vectors; and on the model, the
first return of thread 1 after it was given that context loads 0 into the
vector and TLS registers, `DEFAULT_FPCR` and `DEFAULT_FPSR`.
Feature: `krepi.kernel.context`. -/
def InitialContextOfVectors : Prop :=
  Context.new 0x1000_0000 0x1000_4000 = INITIAL ∧
  (Bounds.new 0x1000_0000 0x1000 0x1000_3000 0x1000).bind (INITIAL.validate ·) = .ok () ∧
  (KERNEL.run [.create 1 0x1000_0000 0x1000_4000, .restore 1 BOUNDS]).map (·.regs) =
    some ⟨Vector.replicate 32 0, 0, 0, 0, 0⟩

/-- **CTX-R02, rejected.** Criterion: "a new process finds these values in its
registers at its first instruction", with the requirement's "No field comes
from another thread, also when the new thread takes the slot of a destroyed
one", here `cx-19`: the slot of thread 1 holds the context of a destroyed
thread, every `x` `0x1122_3344` and every `q` all ones, and the kernel gives
thread 1 a new initial context; its first return loads none of the values
of the destroyed thread, and the context of the new thread is not the old
one.
Feature: `krepi.kernel.context`. -/
def InitialContextInheritsNothing : Prop :=
  let secret := { INITIAL with x := Vector.replicate 31 0x1122_3344, q := Vector.replicate 32 ONES }
  let s : Cpu 2 := { KERNEL with saved := KERNEL.saved.set 1 secret }
  Context.new 0x1000_0000 0x1000_4000 ≠ secret ∧
  (s.run [.create 1 0x1000_0000 0x1000_4000, .restore 1 BOUNDS]).map (·.regs.q) =
    some (Vector.replicate 32 0)

/-! ## CTX-R03: bounds and validation -/

/-- **CTX-R03, accepted.** Criterion: "the frozen vectors hold, among them
both ends of each range", here `cx-07` and `cx-08`: the ranges of the
vectors are bounds; a return address at the first and at the last
instruction of the code range and a stack pointer at the bottom and at the
top of the stack range are valid, and so is every value of NZCV, here all
four flags set (`cx-05`).
Feature: `krepi.kernel.context`. -/
def RangesAcceptedAtTheirEnds : Prop :=
  Bounds.new 0x1000_0000 0x1000 0x1000_3000 0x1000 = .ok BOUNDS ∧
  { INITIAL with elr := 0x1000_0000 }.validate BOUNDS = .ok () ∧
  { INITIAL with elr := 0x1000_0ffc }.validate BOUNDS = .ok () ∧
  { INITIAL with sp := 0x1000_3000 }.validate BOUNDS = .ok () ∧
  { INITIAL with sp := 0x1000_4000 }.validate BOUNDS = .ok () ∧
  { INITIAL with spsr := 0xf000_0340 }.validate BOUNDS = .ok ()

/-- **CTX-R03, rejected.** Criterion: "the frozen vectors hold, among them
both ends of each range and each single bit of the SPSR outside NZCV": a
return address one instruction past the code range (`cx-07`) and a stack
pointer 16 bytes past the top of the stack range (`cx-08`) are refused with
`ProgramCounter` and `StackPointer`; `USER_PSTATE` with any one of its 60
bits outside NZCV inverted is refused with `Pstate` (`cx-06`); a code range
whose end is $2^{64}$ is refused with `CodeRange` (`cx-09`); and where two
rules fail, the first names the error: `ProgramCounter` before
`StackPointer`, and `CodeRange` before `StackRange`.
Feature: `krepi.kernel.context`. -/
def FirstBrokenRuleRefused : Prop :=
  { INITIAL with elr := 0x1000_1000 }.validate BOUNDS = .error .programCounter ∧
  { INITIAL with sp := 0x1000_4010 }.validate BOUNDS = .error .stackPointer ∧
  (∀ i, i < 64 → (i < 28 ∨ 31 < i) →
    { INITIAL with spsr := USER_PSTATE ^^^ UInt64.ofNat (2 ^ i) }.validate BOUNDS = .error .pstate) ∧
  Bounds.new 0xffff_ffff_ffff_fffc 0x4 0x1000_3000 0x1000 = .error .codeRange ∧
  { INITIAL with elr := 0x1000_1000, sp := 0x1000_4010 }.validate BOUNDS = .error .programCounter ∧
  Bounds.new 0x1000_0000 0 0x1000_3008 0x1000 = .error .codeRange

/-! ## CTX-R04: no return with a refused context -/

/-- **CTX-R04, accepted.** Criterion: "three cases each give the saved
context of a thread an illegal PC, SP or PSTATE before its return", whose
legal counterpart is the context that an entry saves in `cx-03`, NZCV
`0b1010` set: it is valid, and the return of the model to thread 1 with it
takes place and reaches EL0.
Feature: `krepi.kernel.context`. -/
def LegalContextReturns : Prop :=
  let c := { INITIAL with sp := 0x1000_3fc0, elr := 0x1000_0080, spsr := 0xa000_0340 }
  c.validate BOUNDS = .ok () ∧
  (({ KERNEL with saved := KERNEL.saved.set 1 c } : Cpu 2).run
      [.restore 1 BOUNDS, .eret]).map (fun s => (s.phase, s.current)) = some (.el0, 1)

/-- **CTX-R04, rejected.** Criterion: "three cases each give the saved
context of a thread an illegal PC, SP or PSTATE before its return, and no
instruction of the thread executes afterwards", with the requirement's "an
SPSR in which the thread left `PSTATE.SSBS` set at EL0": the context of
`LegalContextReturns` with the return address before the code range
(`cx-15`), with the stack pointer not on 16 bytes and above the top of the
stack range (`cx-14`) and with SSBS, bit 12, set are refused with
`ProgramCounter`, `StackPointer` and `Pstate`, and the return of the model
to thread 1 with each does not take place.
Feature: `krepi.kernel.context`. -/
def RefusedContextNotRestored : Prop :=
  let c := { INITIAL with sp := 0x1000_3fc0, elr := 0x1000_0080, spsr := 0xa000_0340 }
  let ret (d : Context) :=
    ({ KERNEL with saved := KERNEL.saved.set 1 d } : Cpu 2).run [.restore 1 BOUNDS]
  { c with elr := 0x0fff_fffc }.validate BOUNDS = .error .programCounter ∧
  { c with sp := 0x1000_4001 }.validate BOUNDS = .error .stackPointer ∧
  { c with spsr := 0xa000_1340 }.validate BOUNDS = .error .pstate ∧
  ret { c with elr := 0x0fff_fffc } = none ∧ ret { c with sp := 0x1000_4001 } = none ∧
  ret { c with spsr := 0xa000_1340 } = none

/-! ## CTX-R05: results of a call -/

/-- **CTX-R05, accepted.** Criterion: "the frozen vectors hold, with every
other field unchanged bit for bit after each write", here `cx-21` and
`cx-25`: `set_return_values` of `0x7` and `0xffff_ffff_ffff_ffe9` and
`set_return_registers` of the six values of `cx-25`, followed by
`set_return_values` of `0x47` and `0x48`, write those registers of the
saved context of the vectors and keep every other field.
Feature: `krepi.kernel.context`. -/
def ResultsOfVectors : Prop :=
  LOADED.setReturnValues BOUNDS 0x7 0xffff_ffff_ffff_ffe9 =
    .ok { LOADED with
      x := #v[0x7, 0xffff_ffff_ffff_ffe9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
        28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] } ∧
  ((LOADED.setReturnRegisters BOUNDS SIX).bind (·.setReturnValues BOUNDS 0x47 0x48)) =
    .ok { LOADED with
      x := #v[0x47, 0x48, 0x8000_0000_0000_0000, 0, 0x2a, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
        27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] }

/-- **CTX-R05, rejected.** Criterion: "every field unchanged after each
refusal", here `cx-23` and `cx-28`: with the saved return address moved by a
page, `set_return_values` and `set_return_registers` are refused with
`ProgramCounter` and give no context, so every field of the caller's
context stays as it was.
Feature: `krepi.kernel.context`. -/
def RefusedResultsWriteNothing : Prop :=
  { LOADED with elr := 0x1000_1000 }.setReturnValues BOUNDS 1 2 = .error .programCounter ∧
  { LOADED with elr := 0x1000_1000 }.setReturnRegisters BOUNDS (Vector.replicate 6 9) =
    .error .programCounter

/-! ## CTX-R06: user state across entries and returns -/

/-- **CTX-R06, accepted.** Criterion: "two processes that interleave by a
system call that yields and by timer interrupts compare, in each of a fixed
number of rounds, every one of these registers with values that they
compute from the round alone, and every comparison holds", on the model:
in `RUN`, thread 0 finds at its return the FP/SIMD and TLS registers
`REGS0` that it left at its entry, all 128 bits of each vector register
among them, although thread 1 ran in between and left `REGS1`, and a result
was written to thread 0; it runs at EL0 again.
Feature: `krepi.kernel.context`. -/
def RegistersAcrossInterleaving : Prop :=
  (START.run RUN).map (fun s => (s.regs, s.current, s.phase)) = some (REGS0, 0, .el0)

/-- **CTX-R06, rejected.** Criterion: "every comparison holds". The rule has
no rejection of its own, since what it rules out is an outcome; this test
rejects the registers of the other thread: at the return of thread 0 in
`RUN` the registers are not `REGS1`, which thread 1 left in the hardware
registers at its entry, and the saved context of thread 1 holds `REGS1`, not
the registers of thread 0.
Feature: `krepi.kernel.context`. -/
def NoRegistersOfOtherThread : Prop :=
  (START.run RUN).map (·.regs) ≠ some REGS1 ∧
  (START.run RUN).map (fun s => (s.saved[1]).user) = some REGS1

/-! ## CTX-R07: software floating point at EL1 -/

/-- **CTX-R07, accepted.** Criterion: "the threads of CTX-R06 execute FP/SIMD
instructions at EL0 without one": in `RUN`, at EL0 after the return to
thread 1 and after the return to thread 0, FPEN is `0b11` and no FP/SIMD
instruction of EL0 traps.
Feature: `krepi.kernel.context`. -/
def FpAtEl0WithoutTrap : Prop :=
  (START.run (RUN.take 4)).map (fun s => (s.phase, fpen s.cpacr, fpTrapsAtEl0 s.cpacr)) =
    some (.el0, 3, false) ∧
  (START.run RUN).map (fun s => (s.phase, fpen s.cpacr, fpTrapsAtEl0 s.cpacr)) = some (.el0, 3, false)

/-- **CTX-R07, rejected.** Criterion: "an FP/SIMD instruction in EL1 code
after an entry from EL0 takes the trap": after the entry and the save of
thread 0 in `RUN`, where Rust code of the kernel runs, FPEN is `0b00`, so an
FP/SIMD instruction at EL1 traps, and no other bit of `CPACR_EL1` has
changed: it is `0x3_0001`, bits 0, 16 and 17 of `START`.
Feature: `krepi.kernel.context`. -/
def FpTrapsAtEl1AfterEntry : Prop :=
  (START.run (RUN.take 2)).map (fun s => (s.phase, fpen s.cpacr, fpTrapsAtEl1 s.cpacr, s.cpacr)) =
    some (.kernel, 0, true, 0x3_0001)

end Krepi.SpecTests.Context
