module

public import Krepi.Spec.Dispatch.Syscall
public import Krepi.Spec.Dispatch.Results

/-!
# Dispatch: properties

The cross-cutting properties of the module `dispatch`, each a proposition that a
theorem below `Krepi.Proofs.Dispatch` proves, drawn from its requirements
(`docs/domains/runtime-sdk/dispatch/requirements.md`):

1. `EveryRowReached`: in a well-formed table, each row of the version 1 is reached
   through its number, with any values of its arguments (DISP-R01).
2. `DiagnosticRefused`: a table without a diagnostic row refuses every number of
   the diagnostic range (DISP-R01).
3. `OperationFromNumber`: the operation that a call reaches is that of the row of
   its number, so no other register and no immediate selects one (DISP-R05).
4. `ResultsKeepOthers`: the end of a call writes the status and the results that
   the contract states in `x0` to `x5`, or nothing, and keeps every other field
   of the saved context; execution again moves `elr` alone, back by 4, so the
   thread makes the same call again (DISP-R06, DISP-R08).

The fourth is of the model of the results (`Krepi.Spec.Dispatch.Results`), not of
an entry of the module.
-/

@[expose] public section

namespace Krepi.SpecProperties.Dispatch

open Krepi.Spec.Dispatch
open Krepi.Spec.Context (Context Bounds)

/-- **Every row of the version 1 is reached through its number.** For each row of
a well-formed table with the version 1 and for any values `vs` of its arguments,
one for each register that it uses, some argument registers make the call with
the number of the row reach its operation with the values `vs`. Rows of another
version are refused by the check of the version. -/
def EveryRowReached : Prop :=
  ∀ (α : Type) (t : Table α), t.WellFormed → ∀ row ∈ t, row.version = 1 →
    ∀ vs : List UInt64, vs.length = row.uses.length →
      ∃ args : Vector UInt64 6, syscall t 0 ⟨args, 0, 1, row.number⟩ = .ok ⟨row.operation, vs⟩

/-- **A default image refuses every diagnostic number.** With a table that has no
row in the diagnostic range, a call whose `x8` is a number from `0x8000` to
`0xFFFF` reaches no operation, whatever its immediate and its other registers; with
the immediate 0 and the version 1 it is refused with `UNSUPPORTED_OPERATION`. -/
def DiagnosticRefused : Prop :=
  ∀ (α : Type) (t : Table α) (immediate : UInt16) (r : Registers), t.NoDiagnostic →
    0x8000 ≤ r.x8 → r.x8 ≤ 0xFFFF →
      (syscall t immediate r).isOk = false ∧
        (immediate = 0 → r.x7 = 1 → syscall t immediate r = .error .unsupportedOperation)

/-- **The number alone selects the operation.** A call that a table accepts reaches
the operation of a row of the version 1 with the number of its `x8`, and any other
call that the table accepts with the same `x8` reaches the same operation, whatever
its argument registers hold. The rights that an operation needs are constants of the
operation (`Krepi.Spec.Dispatch.Operations`), so no register selects them either; the
mask of a new capability only adds rights that its source must hold. -/
def OperationFromNumber : Prop :=
  ∀ (α : Type) (t : Table α) (immediate : UInt16) (r : Registers) (c : Call α),
    syscall t immediate r = .ok c →
      (∃ row ∈ t, row.version = 1 ∧ row.number = r.x8 ∧ row.operation = c.operation) ∧
        ∀ (immediate' : UInt16) (r' : Registers) (c' : Call α),
          syscall t immediate' r' = .ok c' → r'.x8 = r.x8 → c'.operation = c.operation

/-- Whether the saved context `c'` equals `c` in every field but `x0` to `x5` and
`elr`: `x6` to `x30`, `sp`, `spsr`, the TLS registers, the vector registers, FPCR
and FPSR. -/
def KeepsOthers (c c' : Context) : Prop :=
  (∀ i (h : i < 31), 6 ≤ i → c'.x[i] = c.x[i]) ∧ c'.sp = c.sp ∧ c'.spsr = c.spsr ∧
    c'.tpidr = c.tpidr ∧ c'.tpidrro = c.tpidrro ∧ c'.q = c.q ∧ c'.fpcr = c.fpcr ∧
    c'.fpsr = c.fpsr

/-- Whether the result registers of the saved context `c` hold the status `status`
in `x0`, the results `rs` from `x1` on, and 0 in each of `x1` to `x5` after
them. -/
def HoldsResults (c : Context) (status : UInt64) (rs : List UInt64) : Prop :=
  c.x[0] = status ∧ ∀ i : Fin 5, c.x[i.val + 1] = rs[i.val]?.getD 0

/-- **The end of a call writes its results and nothing else.** For any code `ok` of
`OK`, bounds and saved context:

- every end keeps every field but `x0` to `x5` and `elr`, and all but execution
  again keep `elr`;
- when `validate` passes the saved context, a success leaves `OK` in `x0`, its
  first five results from `x1` on and 0 after them, and a failure its status in
  `x0` and 0 in `x1` to `x5`; when `validate` refuses it, both leave it as it was;
- a block and no return leave it as it was;
- execution again moves `elr` back by 4 and keeps `x0` to `x5` as well, so the
  thread makes the call with the same registers, those of `x0` to `x8`. -/
def ResultsKeepOthers : Prop :=
  ∀ (ok : UInt64) (b : Bounds) (c : Context),
    (∀ e : Ending, KeepsOthers c (e.apply ok b c) ∧ (e ≠ .again → (e.apply ok b c).elr = c.elr)) ∧
      (c.validate b = .ok () →
        (∀ rs : List UInt64, HoldsResults ((Ending.success rs).apply ok b c) ok rs) ∧
          ∀ status, HoldsResults ((Ending.failure status).apply ok b c) status []) ∧
      (∀ err, c.validate b = .error err →
        (∀ rs, (Ending.success rs).apply ok b c = c) ∧
          ∀ status, (Ending.failure status).apply ok b c = c) ∧
      Ending.blocked.apply ok b c = c ∧ Ending.noReturn.apply ok b c = c ∧
      (Ending.again.apply ok b c).elr = c.elr - 4 ∧
      (∀ i (h : i < 6), (Ending.again.apply ok b c).x[i] = c.x[i]) ∧
      Registers.ofContext (Ending.again.apply ok b c) = Registers.ofContext c ∧
      (∀ i (h : i < 6), (Registers.ofContext c).args[i] = c.x[i]) ∧
      (Registers.ofContext c).x6 = c.x[6] ∧ (Registers.ofContext c).x7 = c.x[7] ∧
      (Registers.ofContext c).x8 = c.x[8]

end Krepi.SpecProperties.Dispatch
