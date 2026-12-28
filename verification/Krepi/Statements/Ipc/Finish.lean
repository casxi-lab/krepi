module

public import Krepi.Statements.Ipc.Premises
public import Krepi.Statements.Ipc.FromWaits

/-!
# IPC: the end of a write set

The statement of `IpcCopies::finish`, with which the composer of the entries of
`ipc` ends a write set (`docs/domains/ipc-waits/ipc/contract.md`, Extractability).
It is no entry and has no function of the specification: the statement says for
which state the values that it returns stand. There are two of them:

- `s`, the state that the write set would leave if it were written back, for which
  the copies and the buffer stand;
- `s₀`, the state that the last write-back left, for which the tables stand
  (`Written`). For the write set of a receive it is the state after the calls that
  the receive refused, which it has written back itself.

A write set that passed is written back, and the values stand for `s`, unless the
fault-injection point is armed; one that did not pass, or whose commit fails at the
point, is discarded, and they stand for `s₀`. In every case they are at rest, so the
next write set begins without a change of this one.

**What the composer gives.** The two relations; the bounds of the EL0 window well
formed; and of `s` three conditions on the capabilities state, for the write-back
alone: the commit clears the count of an object slot that is not allocated, so a
state with a count there would not be the one that the tables hold afterwards. That
the buffer fits the object table follows from the relation and the third.

**What is not said.** Nothing is said of copies that stand for no state, such as an
entry that failed after a write would leave; that none does is stated of each entry.
After a write-back it is not said what the audit counters hold, nor that the record of
an object that is not live keeps its value. And `Completion::write` is assumed to
return: what it writes is a statement of the waits component.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (InPlace)

namespace Krepi.Statements.Ipc

/-- The code among `codes` that a write-back passes to `Completion::write` for an
outcome, the value of `x0`: the field of the same name, and for a refused delivery
that of its error. The fields are named here, not by the function of the code that
chooses them. The end of a wait with `Cancelled` leaves no completion, so its code
reaches no context. -/
def codeFor (codes : ipc.Codes) : waits.Outcome → U64
  | .Success _ => codes.success
  | .Timeout => codes.timeout
  | .PeerClosed => codes.peer_closed
  | .Revoked _ _ => codes.revoked
  | .Refused .StaleReference => codes.stale_reference
  | .Refused .LoanDepth => codes.loan_depth
  | .Cancelled => codes.success

/-- The saved contexts `contexts'` after a write-back whose copies hold `completed`,
by the numbers of the thread slots: that of its thread is what `Completion::write`
gives on the one before, with the code of the outcome, and every other is as it was.
A thread slot beyond the contexts has none, and nothing is stated of it. That a
context may refuse the write, and then stays, is in what the function gives. -/
def ContextsWritten (bounds : context.Bounds) (codes : ipc.Codes)
    (completed : Option waits.Completion) (contexts contexts' : Slice context.Context) : Prop :=
  contexts'.val.length = contexts.val.length ∧
    ∀ j x, contexts.val[j]? = some x →
      match completed with
      | none => contexts'.val[j]? = some x
      | some d =>
        if d.thread.slot.val = j then
          ∃ x', waits.records.Completion.write d x bounds (codeFor codes d.outcome) = .ok x' ∧
            contexts'.val[j]? = some x'
        else contexts'.val[j]? = some x

/-- `finish(.., passed, point)`, the end of a write set whose copies and buffer stand
for `s`, over tables that stand for `s₀`:

- it passed and the point is not armed: success; the values stand for `s`, and the
  saved contexts hold the results of the completed wait;
- it passed and the point is armed: the error `InjectedFault`; or it did not pass:
  success. The values stand for `s₀`; the records of this module and of the waits,
  the object table, the audit counters and the saved contexts are as they were, and
  so are the capability tables, the scheduler record and the ledger outside their
  copies.

In every case the buffer and the copies are at rest, and the object table is written
in place.
Feature: `krepi.kernel.ipc`. -/
def Finish : Prop :=
  Usize64 → FromWaits.CompletionWriteReturns →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (T : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s₀ s : State)
    (audit : objects.Audit) (contexts : Slice context.Context) (bounds : context.Bounds)
    (codes : ipc.Codes) (passed : Bool) (point : objects.FaultPoint),
    StateRepr I c w wc q l t ws B s → Caps.StateRepr T t ws B s.caps → Written I w T q l t s₀ →
    s.caps.WellFormed → s.caps.Counted → s.caps.objects.WellFormed → BoundsWellFormed bounds →
    ipc.transaction.IpcCopies.finish c I w wc T q l t ws audit contexts bounds codes passed point
      ⦃ r c' I' w' wc' T' q' l' t' back ws' audit' contexts' =>
      let standsFor := fun (z : State) =>
        StateRepr I' c' w' wc' q' l' t' ws' .empty z ∧ Caps.StateRepr T' t' ws' .empty z.caps
      InPlace t back ∧ AtRest c' wc' T' q' l' ws' ∧
        if passed && !point.armed then
          r = .Ok () ∧ standsFor s ∧ ContextsWritten bounds codes wc.completion contexts contexts'
        else
          r = (if passed then .Err (.Object .InjectedFault) else .Ok ()) ∧ standsFor s₀ ∧
            (I' = I ∧ w' = w ∧ t' = t ∧ audit' = audit ∧ contexts' = contexts) ∧
            Frame T T' q q' l l' ⦄

end Krepi.Statements.Ipc
