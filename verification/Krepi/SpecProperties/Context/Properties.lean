module

public import Krepi.SpecProperties.Context.Invariants

/-!
# Context: properties

The cross-cutting properties of the `context` component, each a
proposition that a theorem below `Krepi.Proofs.Context` proves, drawn from
its requirements (`docs/domains/boot-platform/context/requirements.md`):

1. `LayoutContiguous`: the nine fields of the layout lie one after another
   from offset 0 to the size 816, each on its register size and with the
   bytes of its registers, and 816 is a multiple of the alignment 16
   (CTX-R01).
2. `InitialContextClear`: the first return of a thread that the kernel gave
   a new initial context loads 0 into its vector and TLS registers and the
   defaults into FPCR and FPSR, whatever the slot held before (CTX-R02).
3. `BoundsNewExact`: `Bounds::new` gives the bounds of its four values
   exactly when rules 1 and 2 hold, and otherwise the error of the first
   that fails (CTX-R03).
4. `ValidateExact`: `validate` passes exactly a well-formed frame, and
   otherwise gives the error of the first of rules 3 to 5 that fails; it
   reads `elr`, `sp`, `spsr` and the bounds alone (CTX-R03, CTX-R04).
5. `RestoreOnlyValidated`: a return restores only a well-formed frame, and
   a context that `validate` refuses is not restored (CTX-R04).
6. `ResultsWriteOnlyResultRegisters`: the write entries fail exactly when
   `validate` fails, with its error, and otherwise write the given registers
   and no other field (CTX-R05).
7. `ReturnRestoresUserState`: after an entry from EL0 and the next return
   of the thread, it finds its FP/SIMD and TLS registers as it left them,
   whatever other threads ran and whatever results were written in between
   (CTX-R06).
8. `InvariantsOnEveryRun`: on every run from the cold entry both functional
   invariants of the CPU hold, FP/SIMD instructions trap at EL1 outside the
   FP window and do not at EL0, and `CPACR_EL1` keeps every bit outside
   FPEN (CTX-R06, CTX-R07).

The definitions that the properties need extend the namespace of the
specification.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-- Two contexts agree in every field but `x0` to `x(n-1)`. -/
def Context.SameBeyond (c c' : Context) (n : Nat) : Prop :=
  (∀ i (h : i < 31), n ≤ i → c'.x[i] = c.x[i]) ∧ c'.sp = c.sp ∧ c'.elr = c.elr ∧
    c'.spsr = c.spsr ∧ c'.tpidr = c.tpidr ∧ c'.tpidrro = c.tpidrro ∧ c'.q = c.q ∧
    c'.fpcr = c.fpcr ∧ c'.fpsr = c.fpsr

/-- A step that leaves thread `t` alone: it neither returns to `t`, nor
writes the field `tpidrro` of its saved context, nor gives it a new initial
context. Writes of results to `t` are such steps. -/
def Step.LeavesThread (t : Fin T) : Step T → Prop
  | .restore t' _ => t' ≠ t
  | .setTpidrro t' _ => t' ≠ t
  | .create t' _ _ => t' ≠ t
  | _ => True

/-- The registers of EL0 of the initial context: the vector registers and
the TLS registers 0, FPCR `DEFAULT_FPCR` and FPSR `DEFAULT_FPSR`. -/
def UserRegs.initial : UserRegs := ⟨Vector.replicate 32 0, DEFAULT_FPCR, DEFAULT_FPSR, 0, 0⟩

end Krepi.Spec.Context

namespace Krepi.SpecProperties.Context

open Krepi.Spec.Context

/-- **The layout tiles the saved context.** The first field is at offset 0,
each next field starts where the one before it ends, and the last ends at
816, a multiple of the alignment 16, so that no two fields share a byte and
no byte is left over; each field has the bytes of its registers, 31 of 8
bytes for `x` and 32 of 16 bytes for `q`, as many as the fields of a
`Context` hold, and lies on the size of its register.
Feature: `krepi.kernel.context`. -/
def LayoutContiguous : Prop :=
  Field.all.head?.map Field.offset = some 0 ∧
  (∀ p ∈ Field.all.zip Field.all.tail, p.2.offset = p.1.offset + p.1.bytes) ∧
  Field.all.getLast?.map (fun f => f.offset + f.bytes) = some CONTEXT_SIZE ∧
  CONTEXT_SIZE % CONTEXT_ALIGN = 0 ∧
  (∀ f ∈ Field.all, f.bytes = f.registers * f.registerBytes ∧ f.offset % f.registerBytes = 0) ∧
  ∀ c : Context, c.x.toList.length = Field.x.registers ∧ c.q.toList.length = Field.q.registers

/-- **A new thread inherits no register state.** When the kernel gives
thread `t` the initial context of `Context::new`, its first return loads
the registers of that context, 0 in the vector registers and the TLS
registers and the defaults in FPCR and FPSR, whatever the slot of `t` held
before and whatever other threads ran or the kernel wrote of other threads
in between (`new-context-clear`).
Feature: `krepi.kernel.context`. -/
def InitialContextClear : Prop :=
  ∀ (T : Nat) (s s' : Cpu T) (t : Fin T) (entry sp : UInt64) (middle : List (Step T)) (b : Bounds),
    (∀ st ∈ middle, st.LeavesThread t) →
    s.run (.create t entry sp :: middle ++ [.restore t b]) = some s' → s'.regs = UserRegs.initial

/-- **`Bounds::new` is exact.** It gives `CodeRange` when rule 1 fails,
otherwise `StackRange` when rule 2 fails, and otherwise the bounds of its
four values.
Feature: `krepi.kernel.context`. -/
def BoundsNewExact : Prop :=
  ∀ cs cl ss sl : UInt64,
    (¬ CodeRule cs cl → Bounds.new cs cl ss sl = .error .codeRange) ∧
    (CodeRule cs cl → ¬ StackRule ss sl → Bounds.new cs cl ss sl = .error .stackRange) ∧
    (CodeRule cs cl → StackRule ss sl → Bounds.new cs cl ss sl = .ok ⟨cs, cl, ss, sl⟩)

/-- **`validate` is exact.** It gives `ProgramCounter` when rule 3 fails,
otherwise `StackPointer` when rule 4 fails, otherwise `Pstate` when rule 5
fails, and passes a well-formed frame. The rules read `elr`, `sp`, `spsr`
and the bounds, so the result depends on no other field: the general
registers and the TLS registers are opaque values.
Feature: `krepi.kernel.context`. -/
def ValidateExact : Prop :=
  ∀ (c : Context) (b : Bounds),
    (¬ PcRule b c.elr → c.validate b = .error .programCounter) ∧
    (PcRule b c.elr → ¬ SpRule b c.sp → c.validate b = .error .stackPointer) ∧
    (PcRule b c.elr → SpRule b c.sp → ¬ PstateRule c.spsr → c.validate b = .error .pstate) ∧
    (c.WellFormed b → c.validate b = .ok ())

/-- **A refused context is not restored.** A return of thread `t` with the
bounds `b` restores its saved context only when that is a well-formed frame
against `b`, and when `validate` refuses the context the return does not
take place, so the thread does not reach EL0 by it.
Feature: `krepi.kernel.context`. -/
def RestoreOnlyValidated : Prop :=
  ∀ (T : Nat) (s : Cpu T) (t : Fin T) (b : Bounds),
    (∀ s', s.step (.restore t b) = some s' → (s.saved[t]).WellFormed b) ∧
    (∀ e, (s.saved[t]).validate b = .error e → s.step (.restore t b) = none)

/-- **The write entries check first and write only the result registers.**
Each fails exactly when `validate` with its bounds fails, with that error
and no context, so a refused call changes no field; each succeeds when
`validate` passes, and then writes its values to `x0` and `x1`, or `x0` to
`x5`, and keeps every other field.
Feature: `krepi.kernel.context`. -/
def ResultsWriteOnlyResultRegisters : Prop :=
  (∀ (c : Context) (b : Bounds) (x0 x1 : UInt64),
    (∀ e, c.setReturnValues b x0 x1 = .error e ↔ c.validate b = .error e) ∧
    (c.validate b = .ok () → ∃ c', c.setReturnValues b x0 x1 = .ok c') ∧
    ∀ c', c.setReturnValues b x0 x1 = .ok c' → c'.x[0] = x0 ∧ c'.x[1] = x1 ∧ c.SameBeyond c' 2) ∧
  ∀ (c : Context) (b : Bounds) (values : Vector UInt64 6),
    (∀ e, c.setReturnRegisters b values = .error e ↔ c.validate b = .error e) ∧
    (c.validate b = .ok () → ∃ c', c.setReturnRegisters b values = .ok c') ∧
    ∀ c', c.setReturnRegisters b values = .ok c' →
      (∀ i (h : i < 6), c'.x[i]'(by omega) = values[i]) ∧ c.SameBeyond c' 6

/-- **A thread finds its FP/SIMD and TLS registers across an entry and a
return.** A thread that runs at EL0 with the registers `s.regs`, and whose
`TPIDRRO_EL0` is the field of its saved context, as on every run
(`InvariantsOnEveryRun`), takes an exception, is saved, and is returned to
after any steps that leave it alone: other threads run, and results are
written into its saved context. At EL0 again it finds every one of these
registers as it left them, bit for bit.
Feature: `krepi.kernel.context`. -/
def ReturnRestoresUserState : Prop :=
  ∀ (T : Nat) (s s' : Cpu T) (middle : List (Step T)) (b : Bounds),
    s.phase = .el0 → s.TlsRo → (∀ st ∈ middle, st.LeavesThread s.current) →
    s.run ([.exception, .save] ++ middle ++ [.restore s.current b, .eret]) = some s' →
    s'.regs = s.regs ∧ s'.current = s.current ∧ s'.phase = .el0

/-- **No Rust code of the kernel runs with FP/SIMD access.** On every run
from the cold entry, the FP window and `TPIDRRO_EL0` of the current thread
hold; at EL1 outside the FP window an FP/SIMD instruction traps with the
exception class `0x07`, at EL0 none traps; and `CPACR_EL1` keeps every bit
outside FPEN that the cold entry left.
Feature: `krepi.kernel.context`. -/
def InvariantsOnEveryRun : Prop :=
  ∀ (T : Nat) (regs : UserRegs) (cpacr : UInt64) (current : Fin T) (saved : Vector Context T)
    (steps : List (Step T)) (s' : Cpu T),
    (Cpu.coldEntry regs cpacr current saved).run steps = some s' →
    s'.FpWindow ∧ s'.TlsRo ∧ (s'.phase = .kernel → fpTrapsAtEl1 s'.cpacr = true) ∧
    (s'.phase = .el0 → fpTrapsAtEl0 s'.cpacr = false) ∧
    s'.cpacr &&& ~~~FPEN_MASK = cpacr &&& ~~~FPEN_MASK

end Krepi.SpecProperties.Context
