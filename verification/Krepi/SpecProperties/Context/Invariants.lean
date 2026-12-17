module

public import Krepi.Spec.Context.Results
public import Krepi.Spec.Context.Entry

/-!
# Context: invariants

The invariants of the values of the `context` component and of the model
of the save and the restore, and the statements that the entries establish
and preserve them. The values are the bounds of a thread and its saved
context; the model is a CPU of `Krepi.Spec.Context.Entry`, with its FP/SIMD
and TLS registers, `CPACR_EL1`, its phase and the saved contexts of its
threads.

The invariants are of two kinds:

- **Structural**, each a condition on the fields of a value: the two
  ranges of a `Bounds`, rules 1 and 2 (`Bounds.WellFormed`); and the
  return address, the stack pointer and the SPSR of a saved context against
  the bounds of its thread, rules 3 to 5, the well-formedness of the
  context frame (`Context.WellFormed`).
- **Functional**, what the state of a CPU means: FPEN is `0b11` exactly at
  EL0 and in the FP windows (`Cpu.FpWindow`); and from a restore to the
  next save `TPIDRRO_EL0` holds the field `tpidrro` of the saved context of
  the current thread (`Cpu.TlsRo`).

Each invariant is a proposition with a computable check, `check...`, whose
agreement with it is a statement below, on every value. The statements are
propositions in the namespace `Krepi.SpecProperties.Context` that theorems
below `Krepi.Proofs.Context` prove; they are of four groups: the checks;
the establishment of the invariants by the entries that build their values
and by the cold entry; the preservation of each functional invariant by the
save, by the restore and by every step of a run; and one lemma for each
operation that changes a value with a structural invariant, that it keeps
it, apart from the functional statements. Lines are those of the contract,
`docs/domains/boot-platform/context/contract.md`. The definitions of the
invariants extend the namespace of the specification, so that they read as
fields of its values.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-! ## The rules as propositions -/

/-- Rule 1 of the code range `[start, start + len)` (line 175). -/
def CodeRule (start len : UInt64) : Prop :=
  len.toNat ≠ 0 ∧ start.toNat % 4 = 0 ∧ len.toNat % 4 = 0 ∧ start.toNat + len.toNat < 2 ^ 64

/-- Rule 2 of the stack range `[start, start + len]` (line 176). -/
def StackRule (start len : UInt64) : Prop :=
  len.toNat ≠ 0 ∧ start.toNat % 16 = 0 ∧ len.toNat % 16 = 0 ∧ start.toNat + len.toNat < 2 ^ 64

/-- Rule 3 of a return address `elr` in the code range of `b`: the whole
instruction at it lies in the range (line 177). -/
def PcRule (b : Bounds) (elr : UInt64) : Prop :=
  elr.toNat % 4 = 0 ∧ b.codeStart.toNat ≤ elr.toNat ∧
    elr.toNat + 4 ≤ b.codeStart.toNat + b.codeLen.toNat

/-- Rule 4 of a stack pointer `sp` in the stack range of `b`, its top
included (line 178). -/
def SpRule (b : Bounds) (sp : UInt64) : Prop :=
  sp.toNat % 16 = 0 ∧ b.stackStart.toNat ≤ sp.toNat ∧ sp.toNat ≤ b.stackStart.toNat + b.stackLen.toNat

/-- Rule 5 of an SPSR: each of its 64 bits outside bits 28 to 31, which hold
NZCV, is that of `USER_PSTATE` (line 179). -/
def PstateRule (spsr : UInt64) : Prop :=
  ∀ i, i < 64 → (i < 28 ∨ 31 < i) → spsr.toNat.testBit i = USER_PSTATE.toNat.testBit i

/-! ## Bounds -/

/-- **Structural invariant of `Bounds`.** Its code range meets rule 1 and its
stack range rule 2: both are not empty, on 4 and on 16 bytes, and end within
64 bits (lines 173 to 176). `validate` and the write entries read the ends
of the ranges of such bounds, which therefore fit 64 bits. -/
def Bounds.WellFormed (b : Bounds) : Prop :=
  CodeRule b.codeStart b.codeLen ∧ StackRule b.stackStart b.stackLen

/-- The check of `Bounds.WellFormed`. -/
def Bounds.checkWellFormed (b : Bounds) : Bool :=
  codeRangeOk b.codeStart b.codeLen && stackRangeOk b.stackStart b.stackLen

/-! ## The context frame -/

/-- **Structural invariant of a saved context: the frame is well-formed
against the bounds `b` of its thread.** Its return address, stack pointer and
SPSR meet rules 3, 4 and 5 (lines 177 to 179): the frame is one that a
return to EL0 may restore (lines 187 to 191). The other fields may hold any
value. -/
def Context.WellFormed (c : Context) (b : Bounds) : Prop :=
  PcRule b c.elr ∧ SpRule b c.sp ∧ PstateRule c.spsr

/-- The check of `Context.WellFormed`. -/
def Context.checkWellFormed (c : Context) (b : Bounds) : Bool :=
  pcOk b c.elr && spOk b c.sp && pstateOk c.spsr

/-! ## The state of a CPU -/

/-- **Functional invariant of a CPU: the FP window.** FPEN is `0b11` while a
thread runs at EL0 and in the FP windows of an entry and of a return, and
`0b00` at EL1 outside them, where Rust code of the kernel runs, so that an
FP/SIMD instruction there traps (`fpen-window`, `el1-fp-trap`, lines 274 and
275, with the FP window of lines 43 to 46). -/
def Cpu.FpWindow (s : Cpu T) : Prop :=
  (s.phase = .kernel ∧ fpen s.cpacr = FPEN_TRAP) ∨ (s.phase ≠ .kernel ∧ fpen s.cpacr = FPEN_OPEN)

/-- The check of `Cpu.FpWindow`. -/
def Cpu.checkFpWindow (s : Cpu T) : Bool :=
  match s.phase with
  | .kernel => fpen s.cpacr == FPEN_TRAP
  | _ => fpen s.cpacr == FPEN_OPEN

/-- **Functional invariant of a CPU: `TPIDRRO_EL0` is that of the current
thread.** From a restore to the next save, that is at EL0 and in the two FP
windows, `TPIDRRO_EL0` holds the field `tpidrro` of the saved context of the
current thread: the restore loads it, EL0 cannot write it and the save does
not store it (lines 259 to 261 and 328). At EL1 outside the windows the
kernel may write the field, which the next restore loads. -/
def Cpu.TlsRo (s : Cpu T) : Prop :=
  s.phase ≠ .kernel → s.regs.tpidrro = (s.saved[s.current]).tpidrro

/-- The check of `Cpu.TlsRo`. -/
def Cpu.checkTlsRo (s : Cpu T) : Bool :=
  s.phase == .kernel || s.regs.tpidrro == (s.saved[s.current]).tpidrro

end Krepi.Spec.Context

namespace Krepi.SpecProperties.Context

open Krepi.Spec.Context

/-! ## Checks

Each check agrees with its invariant on every value. -/

/-- `Bounds.checkWellFormed` decides `Bounds.WellFormed`.
Feature: `krepi.kernel.context`. -/
def CheckBoundsWellFormed : Prop := ∀ b : Bounds, b.checkWellFormed = true ↔ b.WellFormed

/-- `Context.checkWellFormed` decides `Context.WellFormed`.
Feature: `krepi.kernel.context`. -/
def CheckContextWellFormed : Prop :=
  ∀ (c : Context) (b : Bounds), c.checkWellFormed b = true ↔ c.WellFormed b

/-- `Cpu.checkFpWindow` decides `Cpu.FpWindow`.
Feature: `krepi.kernel.context`. -/
def CheckFpWindow : Prop := ∀ (T : Nat) (s : Cpu T), s.checkFpWindow = true ↔ s.FpWindow

/-- `Cpu.checkTlsRo` decides `Cpu.TlsRo`.
Feature: `krepi.kernel.context`. -/
def CheckTlsRo : Prop := ∀ (T : Nat) (s : Cpu T), s.checkTlsRo = true ↔ s.TlsRo

/-! ## Establishment

`Bounds::new` builds bounds from unchecked input, so its lemma has no
hypothesis and is also the establishment of the invariant of its result.
`Context::new` builds a frame whose SPSR always meets rule 5, and which is
well-formed exactly when its entry and its stack pointer meet rules 3 and 4.
The cold entry establishes the two invariants of the CPU, before any entry
from EL0. -/

/-- The bounds of `Bounds::new` are well-formed.
Feature: `krepi.kernel.context`. -/
def BoundsNewWellFormed : Prop :=
  ∀ (cs cl ss sl : UInt64) (b : Bounds), Bounds.new cs cl ss sl = .ok b → b.WellFormed

/-- `Context::new(entry, sp)` gives a well-formed frame against `b` exactly
when `entry` meets rule 3 and `sp` rule 4.
Feature: `krepi.kernel.context`. -/
def NewWellFormed : Prop :=
  ∀ (entry sp : UInt64) (b : Bounds), (Context.new entry sp).WellFormed b ↔ PcRule b entry ∧ SpRule b sp

/-- The state after the cold entry keeps the FP window.
Feature: `krepi.kernel.context`. -/
def ColdEntryFpWindow : Prop :=
  ∀ (T : Nat) (regs : UserRegs) (cpacr : UInt64) (current : Fin T) (saved : Vector Context T),
    (Cpu.coldEntry regs cpacr current saved).FpWindow

/-- The state after the cold entry keeps `TPIDRRO_EL0` of the current
thread.
Feature: `krepi.kernel.context`. -/
def ColdEntryTlsRo : Prop :=
  ∀ (T : Nat) (regs : UserRegs) (cpacr : UInt64) (current : Fin T) (saved : Vector Context T),
    (Cpu.coldEntry regs cpacr current saved).TlsRo

/-! ## Preservation

The save and the restore each preserve each functional invariant of the
CPU. The save ends at EL1 outside the FP window, where `Cpu.TlsRo` holds
of every state; its statement takes the state of an entry and states that
the saved context of the current thread then holds the `TPIDRRO_EL0` of
the entry, which the next restore loads again. Every step of a run
preserves them as well: the save and the restore are two of the steps, and
the others are those of the entry and the return of the address-space
component, of EL0 and of the kernel, which `Cpu.step` admits each in its
phase. -/

/-- The save keeps the FP window.
Feature: `krepi.kernel.context`. -/
def SaveFpWindow : Prop := ∀ (T : Nat) (s : Cpu T), s.FpWindow → s.save.FpWindow

/-- The restore keeps the FP window.
Feature: `krepi.kernel.context`. -/
def RestoreFpWindow : Prop :=
  ∀ (T : Nat) (s : Cpu T) (t : Fin T) (b : Bounds) (s' : Cpu T),
    s.FpWindow → s.restore t b = .ok s' → s'.FpWindow

/-- The save at an entry keeps `TPIDRRO_EL0` of the current thread: the
saved context then holds the value of the register, which the save does
not store.
Feature: `krepi.kernel.context`. -/
def SaveTlsRo : Prop :=
  ∀ (T : Nat) (s : Cpu T), s.phase = .entryWindow → s.TlsRo →
    s.save.TlsRo ∧ (s.save.saved[s.current]).tpidrro = s.regs.tpidrro

/-- The restore keeps `TPIDRRO_EL0` of the current thread.
Feature: `krepi.kernel.context`. -/
def RestoreTlsRo : Prop :=
  ∀ (T : Nat) (s : Cpu T) (t : Fin T) (b : Bounds) (s' : Cpu T),
    s.TlsRo → s.restore t b = .ok s' → s'.TlsRo

/-- Every step of a run keeps the FP window: the exception and the `ERET`
move the CPU between EL0 and a window, both with FPEN `0b11`; the save and
the restore set FPEN for the phase that they enter; and EL0 and the steps
of the kernel keep the phase and write no bit of `CPACR_EL1`.
Feature: `krepi.kernel.context`. -/
def StepFpWindow : Prop :=
  ∀ (T : Nat) (s : Cpu T) (st : Step T) (s' : Cpu T),
    s.FpWindow → s.step st = some s' → s'.FpWindow

/-- Every step of a run keeps `TPIDRRO_EL0` of the current thread: EL0
cannot write the register (lines 259 to 261), the exception and the `ERET`
change no register of the model, the restore loads it from the saved
context of the thread that it makes current, and the save and the steps of
the kernel end at EL1 outside the windows, where the invariant asks
nothing.
Feature: `krepi.kernel.context`. -/
def StepTlsRo : Prop :=
  ∀ (T : Nat) (s : Cpu T) (st : Step T) (s' : Cpu T),
    s.TlsRo → s.step st = some s' → s'.TlsRo

/-! ## Well-formedness

One lemma for each operation that changes a saved context or reads one for
a return: a write entry that succeeds gives a well-formed frame, since it
completed `validate` with the same bounds, and the save keeps the frame of
every saved context, since it writes no field that `validate` reads. The
restore changes no saved context, and the context that it loads is a
well-formed frame. `Bounds::new` and `Context::new` are in the group of
establishment; `validate` writes nothing. -/

/-- A context that `set_return_values` gives is a well-formed frame.
Feature: `krepi.kernel.context`. -/
def SetReturnValuesWellFormed : Prop :=
  ∀ (c : Context) (b : Bounds) (x0 x1 : UInt64) (c' : Context),
    c.setReturnValues b x0 x1 = .ok c' → c'.WellFormed b

/-- A context that `set_return_registers` gives is a well-formed frame.
Feature: `krepi.kernel.context`. -/
def SetReturnRegistersWellFormed : Prop :=
  ∀ (c : Context) (b : Bounds) (values : Vector UInt64 6) (c' : Context),
    c.setReturnRegisters b values = .ok c' → c'.WellFormed b

/-- The save keeps the frame of every saved context well-formed.
Feature: `krepi.kernel.context`. -/
def SaveWellFormed : Prop :=
  ∀ (T : Nat) (s : Cpu T) (i : Fin T) (b : Bounds),
    (s.saved[i]).WellFormed b → (s.save.saved[i]).WellFormed b

/-- The restore changes no saved context, and the context that it loads is a
well-formed frame against the bounds that it was given.
Feature: `krepi.kernel.context`. -/
def RestoreWellFormed : Prop :=
  ∀ (T : Nat) (s : Cpu T) (t : Fin T) (b : Bounds) (s' : Cpu T),
    s.restore t b = .ok s' → s'.saved = s.saved ∧ (s'.saved[t]).WellFormed b

end Krepi.SpecProperties.Context
