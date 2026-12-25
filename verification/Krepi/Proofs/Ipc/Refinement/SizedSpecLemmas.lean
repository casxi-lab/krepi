module

public import Krepi.SpecProperties.BudgetLedger.Invariants
public import Krepi.SpecProperties.Ipc.Invariants
public import Krepi.Statements.Ipc.Representation
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: the lengths of a state, and its two object tables

The statements of the entries take no `State.WellFormed`. What the relation
gives in its place is `Sized`: the lengths of the lists of a state. The ledger
layer reads an object table of its own, which agrees with that of the state on
the thread pool (`ledger_reads`).
-/

@[expose] public section

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Statements.Ipc (ThreadPoolsAgree)

namespace Krepi.Proofs.Ipc.Refinement.SpecLemmas

/-- The lists of the state have the lengths of their pools. -/
structure Sized (s : State) : Prop where
  threads : s.threads.length = s.threadCapacity
  endpoints : s.endpoints.length = s.table.capacity .endpoint
  lent : s.ledger.lentTo.length = s.threadCapacity
  records : s.ledger.state.records.length = s.threadCapacity
  slots : s.ledger.slots = s.threadCapacity

/-- The ledger layer names and resolves threads as the state does. -/
theorem ledger_reads {s : State} (h : ThreadPoolsAgree s.ledger.state.table s.caps.objects) :
    (∀ i, BudgetLedger.threadRef s.ledger.state.table i = s.threadRef i) ∧
      (∀ r, s.ledger.state.table.resolve r .thread = s.table.resolve r .thread) ∧
      s.ledger.slots = s.threadCapacity := by
  obtain ⟨hf, hc, hs⟩ := h
  refine ⟨fun i => ?_, fun r => ?_, hc⟩
  · simp [State.threadRef, State.table, BudgetLedger.threadRef, Objects.ObjectTable.number,
      Objects.ObjectTable.numberNat, hf, hs]
  · unfold Objects.ObjectTable.resolve
    simp only [Objects.Kind.pool?, State.table]
    rw [show s.ledger.state.table.numberNat .thread = s.caps.objects.numberNat .thread by
      simp [Objects.ObjectTable.numberNat, hf], hs]
    rfl

end Krepi.Proofs.Ipc.Refinement.SpecLemmas
