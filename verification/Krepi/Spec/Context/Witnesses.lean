module

public import Krepi.Spec.Context.Results

/-!
# Context: witnesses

Theorems that witness that the specification of the `context` component is
not vacuous: for every function of the entry table of its contract
(`docs/domains/boot-platform/context/contract.md`), `Context::new`,
`Bounds::new`, `validate`, `set_return_values` and `set_return_registers`,
one input on which it succeeds, with the value that it gives, and for every
error that the contract gives that function, one input on which it fails
with that error. The value type `Context` with its layout and the constants
are read through these functions and have no witness of their own. Every
expected value is a literal worked out from the contract, never computed by
the specification.

Each witness is proved here by `decide +kernel`: the kernel evaluates both
sides. Lean core decides no equality of `Except`, so the module states each
witness as an equation `f x = .ok v` or `f x = .error e` and decides it with
a local instance that compares the constructors and their payloads; the
instance appears in no statement. Where an error has several rules, its
witness is a conjunction with one input for each condition of the rule, an
input that fails with that error and succeeds once that condition is
repaired. The inputs are those of the frozen vectors: the code range
`0x1000_0000+0x1000`, the stack range `0x1000_3000+0x1000` and the initial
context `Context::new(0x1000_0000, 0x1000_4000)`, written field by field.

For each step of the error orders of `Check and execute`, one more witness
gives an input that breaks a rule of that step and the next rule of the same
entry, and states the error of the step: `boundsNewCodeBeforeStack`,
`validatePcBeforeSp` and `validateSpBeforePstate`. The two variants of the
specification that reject every input or accept every input are refuted for
the four functions that can fail by `notAlwaysRejecting` and
`notAlwaysSucceeding`; `Context::new` cannot fail.
-/

@[expose] public section

namespace Krepi.Spec.Context.Witnesses

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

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

/-! ## `Context::new` -/

/-- `Context::new`: the initial context of the vectors. -/
theorem newOk : Context.new 0x1000_0000 0x1000_4000 = INITIAL := by
  decide +kernel

/-! ## `Bounds::new` -/

/-- `Bounds::new`: the ranges of the vectors, and two ranges that end 4 and
16 bytes below $2^{64}$. -/
theorem boundsNewOk :
    Bounds.new 0x1000_0000 0x1000 0x1000_3000 0x1000 = .ok BOUNDS ∧
      Bounds.new 0xffff_ffff_ffff_e000 0x1ffc 0xffff_ffff_ffff_f000 0xff0 =
        .ok ⟨0xffff_ffff_ffff_e000, 0x1ffc, 0xffff_ffff_ffff_f000, 0xff0⟩ := by
  decide +kernel

/-- `Bounds::new`, rule 1: an empty code range, a start and a length that are
not multiples of 4, and a range whose end is $2^{64}$. -/
theorem boundsNewCodeRange :
    Bounds.new 0x1000_0000 0 0x1000_3000 0x1000 = .error .codeRange ∧
      Bounds.new 0x1000_0001 0x1000 0x1000_3000 0x1000 = .error .codeRange ∧
      Bounds.new 0x1000_0000 0x2 0x1000_3000 0x1000 = .error .codeRange ∧
      Bounds.new 0xffff_ffff_ffff_fffc 0x4 0x1000_3000 0x1000 = .error .codeRange := by
  decide +kernel

/-- `Bounds::new`, rule 2: an empty stack range, a start and a length that
are not multiples of 16, and a range whose end is $2^{64}$. -/
theorem boundsNewStackRange :
    Bounds.new 0x1000_0000 0x1000 0x1000_3000 0 = .error .stackRange ∧
      Bounds.new 0x1000_0000 0x1000 0x1000_3008 0x1000 = .error .stackRange ∧
      Bounds.new 0x1000_0000 0x1000 0x1000_3000 0x8 = .error .stackRange ∧
      Bounds.new 0x1000_0000 0x1000 0xffff_ffff_ffff_fff0 0x10 = .error .stackRange := by
  decide +kernel

/-- `Bounds::new`: a code range and a stack range that both fail give
`CodeRange`, rule 1 before rule 2. -/
theorem boundsNewCodeBeforeStack : Bounds.new 0x1000_0000 0 0x1000_3000 0 = .error .codeRange := by
  decide +kernel

/-! ## `validate` -/

/-- `validate`: the initial context; the last instruction of the code range;
the bottom of the stack range; and all four flags of NZCV set, with
arbitrary general, TLS and vector registers. -/
theorem validateOk :
    INITIAL.validate BOUNDS = .ok () ∧
      { INITIAL with elr := 0x1000_0ffc }.validate BOUNDS = .ok () ∧
      { INITIAL with sp := 0x1000_3000 }.validate BOUNDS = .ok () ∧
      { LOADED with spsr := 0xf000_0340, tpidr := 0xffff_ffff_ffff_ffff }.validate BOUNDS = .ok () := by
  decide +kernel

/-- `validate`, rule 3: a return address that is not a multiple of 4, one
below the code range, one whose instruction ends past it, and one whose
instruction would end at $2^{64}$. -/
theorem validateProgramCounter :
    { INITIAL with elr := 0x1000_0002 }.validate BOUNDS = .error .programCounter ∧
      { INITIAL with elr := 0x0fff_fffc }.validate BOUNDS = .error .programCounter ∧
      { INITIAL with elr := 0x1000_1000 }.validate BOUNDS = .error .programCounter ∧
      { INITIAL with elr := 0xffff_ffff_ffff_fffc }.validate BOUNDS = .error .programCounter := by
  decide +kernel

/-- `validate`, rule 4: a stack pointer that is not a multiple of 16, one
below the stack range and one above its top. -/
theorem validateStackPointer :
    { INITIAL with sp := 0x1000_3008 }.validate BOUNDS = .error .stackPointer ∧
      { INITIAL with sp := 0x1000_2ff0 }.validate BOUNDS = .error .stackPointer ∧
      { INITIAL with sp := 0x1000_4010 }.validate BOUNDS = .error .stackPointer := by
  decide +kernel

/-- `validate`, rule 5: an SPSR that differs from `USER_PSTATE` in bit 0, in
`SSBS`, bit 12, and in bit 63. -/
theorem validatePstate :
    { INITIAL with spsr := 0x341 }.validate BOUNDS = .error .pstate ∧
      { INITIAL with spsr := 0x1340 }.validate BOUNDS = .error .pstate ∧
      { INITIAL with spsr := 0x8000_0000_0000_0340 }.validate BOUNDS = .error .pstate := by
  decide +kernel

/-- `validate`: a context whose return address and stack pointer both fail
gives `ProgramCounter`, rule 3 before rule 4. -/
theorem validatePcBeforeSp :
    { INITIAL with elr := 0x1000_1000, sp := 0x1000_4010 }.validate BOUNDS = .error .programCounter := by
  decide +kernel

/-- `validate`: a context whose stack pointer and SPSR both fail gives
`StackPointer`, rule 4 before rule 5. -/
theorem validateSpBeforePstate :
    { INITIAL with sp := 0x1000_4010, spsr := 0x1340 }.validate BOUNDS = .error .stackPointer := by
  decide +kernel

/-! ## `set_return_values` -/

/-- `set_return_values`: `0x7` and `0xffff_ffff_ffff_ffe9` in `x0` and `x1`,
every other field that of the saved context. -/
theorem setReturnValuesOk :
    LOADED.setReturnValues BOUNDS 0x7 0xffff_ffff_ffff_ffe9 =
      .ok { LOADED with
        x := #v[0x7, 0xffff_ffff_ffff_ffe9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
          28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] } := by
  decide +kernel

/-- `set_return_values`: a saved return address moved by a page. -/
theorem setReturnValuesProgramCounter :
    { LOADED with elr := 0x1000_1000 }.setReturnValues BOUNDS 1 2 = .error .programCounter := by
  decide +kernel

/-- `set_return_values`: a saved stack pointer above the top of the stack. -/
theorem setReturnValuesStackPointer :
    { LOADED with sp := 0x1000_4010 }.setReturnValues BOUNDS 1 2 = .error .stackPointer := by
  decide +kernel

/-- `set_return_values`: a saved SPSR with `SSBS` set. -/
theorem setReturnValuesPstate :
    { LOADED with spsr := 0x1340 }.setReturnValues BOUNDS 1 2 = .error .pstate := by
  decide +kernel

/-! ## `set_return_registers` -/

/-- `set_return_registers`: the six values of `cx-25` in `x0` to `x5`, every
other field that of the saved context. -/
theorem setReturnRegistersOk :
    LOADED.setReturnRegisters BOUNDS SIX =
      .ok { LOADED with
        x := #v[0, 0xffff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0, 0x2a, 0, 17, 18, 19, 20, 21, 22, 23,
          24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] } := by
  decide +kernel

/-- `set_return_registers`: a saved return address moved by a page. -/
theorem setReturnRegistersProgramCounter :
    { LOADED with elr := 0x1000_1000 }.setReturnRegisters BOUNDS SIX = .error .programCounter := by
  decide +kernel

/-- `set_return_registers`: a saved stack pointer above the top of the
stack. -/
theorem setReturnRegistersStackPointer :
    { LOADED with sp := 0x1000_4010 }.setReturnRegisters BOUNDS SIX = .error .stackPointer := by
  decide +kernel

/-- `set_return_registers`: a saved SPSR with `SSBS` set. -/
theorem setReturnRegistersPstate :
    { LOADED with spsr := 0x1340 }.setReturnRegisters BOUNDS SIX = .error .pstate := by
  decide +kernel

/-! ## The two variants -/

/-- The variant that rejects every input is refuted: each function that can
fail succeeds on some input. -/
theorem notAlwaysRejecting :
    (∃ cs cl ss sl b, Bounds.new cs cl ss sl = .ok b) ∧
      (∃ (c : Context) (b : Bounds), c.validate b = .ok ()) ∧
      (∃ (c : Context) (b : Bounds) (x0 x1 : UInt64) (c' : Context), c.setReturnValues b x0 x1 = .ok c') ∧
      (∃ (c : Context) (b : Bounds) (vs : Vector UInt64 6) (c' : Context),
        c.setReturnRegisters b vs = .ok c') :=
  ⟨⟨_, _, _, _, _, boundsNewOk.1⟩, ⟨_, _, validateOk.1⟩, ⟨_, _, _, _, _, setReturnValuesOk⟩,
    ⟨_, _, _, _, setReturnRegistersOk⟩⟩

/-- The variant that accepts every input is refuted: each function that can
fail fails on some input. -/
theorem notAlwaysSucceeding :
    (∃ cs cl ss sl e, Bounds.new cs cl ss sl = .error e) ∧
      (∃ (c : Context) (b : Bounds) (e : Error), c.validate b = .error e) ∧
      (∃ (c : Context) (b : Bounds) (x0 x1 : UInt64) (e : Error), c.setReturnValues b x0 x1 = .error e) ∧
      (∃ (c : Context) (b : Bounds) (vs : Vector UInt64 6) (e : Error),
        c.setReturnRegisters b vs = .error e) :=
  ⟨⟨_, _, _, _, _, boundsNewCodeRange.1⟩, ⟨_, _, _, validateProgramCounter.1⟩,
    ⟨_, _, _, _, _, setReturnValuesProgramCounter⟩, ⟨_, _, _, _, setReturnRegistersProgramCounter⟩⟩

end Krepi.Spec.Context.Witnesses
