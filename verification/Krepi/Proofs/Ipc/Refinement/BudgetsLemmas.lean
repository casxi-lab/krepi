module

public import Krepi.Proofs.Ipc.LedgerStepLemmas
public import Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.EndSoundLemmas
import Krepi.Proofs.Ipc.OneUserLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
import Krepi.Proofs.Ipc.StepSoundLemmas

/-!
# IPC: the state after a transaction, and its budgets

`after_cases` tells a transaction that is done, whose state after it a write entry gives
(`stepIn_of_next`), from one that is not, which leaves that of `Op.left`: the state
before it, but for the calls that a receive refused (`left_cases`). Both states are sound
(`next_sound`, `left_sound`), and the ledger layer only moves to them (`after_moves`). At rest the record table of the code holds the
records of the state and cleared ones beyond (`records_at_rest`), so what it holds of the
budgets, its caps and its totals are those of the state. `lending_of_closed` joins them
into the conclusion of the statement on lending.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Statements.Ipc
open Krepi.Proofs.BudgetLedger (recordAt_of_le holdingsOf_replicate_cleared)
open Krepi.Proofs.Ipc.ComposedLemmas (Moves endQueued_ledger)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Ipc.LedgerStepLemmas Krepi.Proofs.Ipc.OneUserLemmas
open Krepi.Proofs.Ipc.Refinement.RelationLemmas (amountsOf_inj)
open Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas

namespace Krepi.Proofs.Ipc.Refinement.BudgetsLemmas

variable {own : Homes} {o : Op} {env : Env} {keep : Bool} {point : objects.FaultPoint}
  {x x' : Values} {s s' : State} {a : Answer} {done : Bool}

/-! ## The state after a transaction -/

/-- A transaction is done, with the state of the specification; or it is not, for an error
of the specification, a composer that abandons it or an armed point. -/
theorem after_cases (h : After o keep point s done s') :
    done = true ∧ o.next s = .ok s' ∨ done = false ∧ s' = o.left s ∧
      ∀ next, o.next s = .ok next → (keep && !point.armed) = false := by
  unfold After at h
  cases hn : o.next s with
  | error e =>
    rw [hn] at h
    exact .inr ⟨h.1, h.2.trans (left_of_error hn).symm, fun _ h => by cases h⟩
  | ok next =>
    cases hk : keep && !point.armed <;> rw [hn, hk] at h
    · exact .inr ⟨h.1, h.2, fun _ _ => rfl⟩
    · exact .inl ⟨h.1, h.2 ▸ rfl⟩

/-- The state of the specification is that after a write entry. -/
theorem stepIn_of_next (hG : Given own o env x s) (h : o.next s = .ok s') :
    ∃ e, State.StepIn own e s s' := by
  obtain ⟨-, -, -, hG⟩ := hG
  cases o <;> obtain ⟨⟨_, r⟩, e, rfl⟩ := ipc_map_ok.1 h
  exacts [⟨.call, _, _, _, _, _, _, _, r, hG.1, e⟩, ⟨.receive, _, _, _, _, _, _, _, r, hG.1, e⟩,
    ⟨.reply, _, _, _, _, r, hG, e⟩, ⟨.settle, _, _, _, r, e⟩, ⟨.replyDeleted, _, _, _, r, e⟩,
    ⟨.drainStep, _, _, r, e⟩]

/-- What an entry leaves of the state when its own result is not written back. -/
theorem left_cases (o : Op) (s : State) :
    o.left s = s ∨ ∃ i n, o.left s = s.afterRefusals i n := by
  cases o with
  | receive =>
    unfold Op.left State.left
    dsimp only
    split
    · split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
  | _ => exact .inl rfl

/-- The state of the specification is sound, -/
theorem next_sound (hs : s.Sound own) (hG : Given own o env x s) (h : o.next s = .ok s') :
    s'.Sound own :=
  have ⟨_, h⟩ := stepIn_of_next hG h
  StepSoundLemmas.step_sound hs h

/-- and so is the state that an entry leaves when its own result is not written back. -/
theorem left_sound (hs : s.Sound own) : (o.left s).Sound own := by
  rcases left_cases o s with h | ⟨_, _, h⟩ <;> rw [h]
  exacts [hs, EndSoundLemmas.afterRefusals_sound hs]

private theorem afterRefusals_ledger (i n : Nat) (s : State) :
    (s.afterRefusals i n).ledger = s.ledger := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold State.afterRefusals
    split
    · rfl
    · split
      · rfl
      · rw [ih, endQueued_ledger]

/-- Of the ledger layer a transaction makes moves alone. -/
theorem after_moves (hG : Given own o env x s) (h : After o keep point s done s') :
    Moves s s' := by
  rcases after_cases h with ⟨-, h⟩ | ⟨-, rfl, -⟩
  · obtain ⟨_, h⟩ := stepIn_of_next hG h
    exact stepIn_moves h
  · refine .of_ledger ?_
    rcases left_cases o s with h | ⟨_, _, h⟩ <;> rw [h]
    exact afterRefusals_ledger ..

/-! ## The tables of the ledger at rest -/

/-- Without a copy, the record table holds the records of the state and cleared ones. -/
theorem records_at_rest {l : ledger.Ledger} {t : objects.ObjectTable} {σ : BudgetLedger.State}
    (h : Ledger.StateRepr l t σ) (h0 : l.copies.len.val = 0) :
    l.records.val.map Ledger.recordOf =
      σ.records ++ List.replicate (256 - σ.records.length) .cleared := by
  have hn : l.records.val.length = 256 := l.records.property
  have hc : σ.records.length ≤ 256 := h.length_eq ▸ h.capacity_le
  refine List.ext_getElem (by
    rw [List.length_map, List.length_append, List.length_replicate]; omega) fun i h1 _ => ?_
  have ha : Ledger.atOf l.copies i = 0 := Decidable.byContradiction fun hi =>
    hi (Nat.le_zero.1 (h0 ▸ (h.shaped.2.2 i hi).1))
  have hi := h.record_eq i
  rw [Ledger.readRecord, ite_eq_left ha, List.getD_eq_getElem _ _ h1] at hi
  rw [hi]
  by_cases hl : i < σ.records.length
  · rw [List.getElem_append_left hl]
    exact List.getD_eq_getElem _ _ hl
  · rw [List.getElem_append_right (Nat.le_of_not_lt hl), List.getElem_replicate]
    exact recordAt_of_le (Nat.le_of_not_lt hl)

private theorem reads_of_rests (hR : Rests own x s) :
    x.l.records.val.map Ledger.recordOf = s.ledger.state.records ++
        List.replicate (256 - s.ledger.state.records.length) .cleared ∧
      Ledger.amountsOf x.l.caps = s.ledger.state.ledger.caps ∧
      Ledger.amountsOf x.l.unallocated = s.ledger.state.ledger.unallocated := by
  obtain ⟨hS, -, hA, -⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, -, hu, -⟩ := hA
  have hr := records_at_rest hS.ledger_repr h0
  have hl := hS.ledger_repr.ledger_eq
  exact ⟨hr, congrArg (·.caps) hl,
    hu ▸ congrArg (·.unallocated) hl⟩

/-- What the tables hold of the budgets is what the state holds, and cleared records. -/
theorem budgetsOf_eq (hR : Rests own x s) : budgetsOf x.l = (budgets s.ledger.state ++
    List.replicate (256 - (budgets s.ledger.state).length)
      (.background, .background, BudgetLedger.PerClass.const 0),
    s.ledger.state.ledger.unallocated) := by
  obtain ⟨h1, -, h3⟩ := reads_of_rests hR
  refine Prod.ext ?_ h3
  have h := congrArg (List.map fun r : BudgetLedger.Record => (r.cls, r.ceiling, r.holdings)) h1
  rw [List.map_map, List.map_append, List.map_replicate] at h
  rw [List.length_map]
  exact h

/-- The amounts of a class in the tables add up to its cap. -/
theorem totalOf_eq (hR : Rests own x s) {k : BudgetLedger.Class}
    (hk : k ∈ BudgetLedger.Class.all) :
    totalOf x.l k = ((Ledger.amountsOf x.l.caps).get k).toNat := by
  obtain ⟨h1, h2, h3⟩ := reads_of_rests hR
  have h := congrArg (fun L => (L.map fun r : BudgetLedger.Record => r.holding k).sum) h1
  simp only [List.map_map, List.map_append, List.sum_append, holdingsOf_replicate_cleared,
    Nat.add_zero] at h
  rw [totalOf, h2, h3]
  exact (congrArg (· + _) h).trans (hR.2.2.2.2.1.2.1.1.1 k hk)

/-- The conclusion of the statement on lending, of what a transaction leaves. -/
theorem lending_of_closed (hR : Rests own x s) (hG : Given own o env x s)
    (hc : Closed own o env keep point x s a done x') :
    ∃ s', Rests own x' s' ∧ After o keep point s done s' ∧
      budgetsOf x'.l = budgetsOf x.l ∧ x'.l.caps = x.l.caps ∧
      (∀ k ∈ BudgetLedger.Class.all,
        totalOf x'.l k = ((Ledger.amountsOf x.l.caps).get k).toNat) ∧
      s'.OneUser ∧
      ∀ c < s'.threadCapacity, (s'.replyAt c).call ≠ .delivered →
        ∀ i, (s'.ledger.state.recordAt i).source.all (·.owner.slot.toNat != c) := by
  obtain ⟨-, s', -, hR', hA, -⟩ := hc
  have hm := after_moves hG hA
  have hl := moves_ledger hm
  have hcap : x'.l.caps = x.l.caps := amountsOf_inj (by
    rw [(reads_of_rests hR').2.1, (reads_of_rests hR).2.1, hl])
  obtain ⟨⟨-, -, -, hw⟩, ⟨-, hh, hp, -⟩, ⟨-, -, -, hC, hB, -, hF, -⟩, -⟩ := hR'.2.2.2
  refine ⟨s', hR', hA, ?_, hcap, fun k hk => hcap ▸ totalOf_eq hR' hk,
    one_user hp hh.2.2.2 hF hC hB, fun c h1 h2 => source_owner_delivered hw hp hh.2.2.2 hF h1 h2⟩
  rw [budgetsOf_eq hR', budgetsOf_eq hR, moves_budgets hm, hl]

end Krepi.Proofs.Ipc.Refinement.BudgetsLemmas
