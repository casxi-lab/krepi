module

public import Krepi.Spec.Context.Results
public import Krepi.Spec.Dispatch.Basic

/-!
# Dispatch: the results of a call in the saved context

What the end of a call in its transition leaves in the saved context of the
caller, as `Results` and `Execution again` of the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`) state it. A call ends its
transition in one of five ways (`Ending`):

- a success, with `OK` in `x0`, the results of the operation in the registers
  from `x1` and 0 in each of `x1` to `x5` that the operation does not use;
- a failure, a refusal by the dispatch or by the operation, with the status
  of its error in `x0` and 0 in `x1` to `x5`;
- a block, which writes nothing: the completer of the wait writes the result
  later, in a transaction of its own;
- no return, of a thread that has ended or of a system that halts, which
  writes nothing;
- execution again, which writes no result and moves `elr` back by 4, from the
  address after the `SVC` to the `SVC`.

The results are written with `set_return_registers` of the context component
(`Krepi.Spec.Context.Results`), which writes nothing when the saved context
fails `validate`; the return then ends the process of the thread, which is
not here. Every other field of the saved context stays.

This is a model of the end of a call, not a function of the module: the entry
that writes the results, `dispatch::entry`, composes the entries of other
components and is an open obligation of the contract. No target has this
model for a root, and no code refines it. The numeric values of the statuses,
`OK` among them, belong to the ABI inventory and are arguments here.
-/

@[expose] public section

namespace Krepi.Spec.Dispatch

open Krepi.Spec.Context (Context Bounds)

/-! ## The ends of a call -/

/-- The end of a call in its transition: a success with the results of the
operation, at most five, in the order of the ABI inventory; a failure with
the code of its status; a block; no return; or `Again`. -/
inductive Ending where
  | success (results : List UInt64)
  | failure (status : UInt64)
  | blocked
  | noReturn
  | again
  deriving DecidableEq, Repr, Inhabited

/-- The values of `x0` to `x5` with the status `status` and the results `rs`:
the status in `x0`, the results from `x1`, and 0 in each register after the
last. Results after the fifth have no register and are dropped. -/
def resultRegisters (status : UInt64) (rs : List UInt64) : Vector UInt64 6 :=
  Vector.ofFn fun i => (status :: rs).getD i.val 0

/-- The six result registers that an end of a call writes, with `ok` the code
of `OK`; none for an end that writes no result. -/
def Ending.registers? (ok : UInt64) : Ending → Option (Vector UInt64 6)
  | .success rs => some (resultRegisters ok rs)
  | .failure status => some (resultRegisters status [])
  | .blocked | .noReturn | .again => none

/-- The saved context `c` after the result registers `vs` are written with
`set_return_registers` and the bounds `b`: the context as it was when
`validate` refuses it. -/
def writeResults (b : Bounds) (c : Context) (vs : Vector UInt64 6) : Context :=
  match c.setReturnRegisters b vs with
  | .ok c' => c'
  | .error _ => c

/-- The saved context of the caller after the end `e` of its call, with `ok`
the code of `OK` and `b` the bounds of the EL0 window. The `elr` of an `SVC`
is the address after it, at least 4, so moving it back by 4 does not wrap. -/
def Ending.apply (ok : UInt64) (b : Bounds) (c : Context) (e : Ending) : Context :=
  match e.registers? ok with
  | some vs => writeResults b c vs
  | none => if e = .again then { c with elr := c.elr - 4 } else c

/-! ## The call of a saved context -/

/-- The registers of the call that a saved context holds, `x0` to `x8`: those
that the entry from EL0 saved, and those that the `SVC` finds again when the
thread executes it again. -/
def Registers.ofContext (c : Context) : Registers :=
  ⟨Vector.ofFn fun i => c.x[i.val], c.x[6], c.x[7], c.x[8]⟩

end Krepi.Spec.Dispatch
