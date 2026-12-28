module

public import Krepi.SpecProperties.Ipc.Composition
public import Krepi.Proofs.Ipc.ComposedLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.LendLemmas
import Krepi.Proofs.BudgetLedger.WithdrawLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.ReplenishLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.ComposedReachableLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas

/-!
# IPC: what the steps keep of the budget ledger

A write entry changes the composed layer of the budget ledger by a sequence of moves
(`stepIn_moves`). Such a sequence keeps every field of the ledger but its class ledgers
(`moves_ledger`), the object table (`moves_table`), the class, the ceiling and the
holdings of every record (`moves_budgets`) and, once the root has booted, the invariants
of the layer (`moves_keeps`); so a sound state has them after the entry, with one thread
pool in both tables (`stepIn_ledger_sound`). A step of another user of the ledger keeps
the same fields of the ledger (`stepBy_ledger`), and with them a period keeps the total
of each class (`period_totals`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.LedgerStepLemmas

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Proofs.BudgetLedger
open Krepi.Proofs.Ipc.ComposedLemmas

variable {own : Homes} {e : WriteEntry} {s s' : State}

/-! ## The moves of a write entry -/

theorem stepIn_moves (h : State.StepIn own e s s') : Moves s s' := by
  cases e with
  | call => obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h; exact call_moves h
  | receive => obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h; exact receive_moves h
  | reply => obtain ⟨_, _, _, _, _, -, h⟩ := h; exact reply_moves h
  | initEndpoint => exact step_moves (op := .initEndpoint) h
  | settle => exact step_moves (op := .settle) h
  | replyDeleted => exact step_moves (op := .replyDeleted) h
  | drainStep => exact step_moves (op := .drainStep) h

/-- The class, the ceiling and the holdings of every record. -/
abbrev budgets (σ : BudgetLedger.State) :
    List (BudgetLedger.Class × BudgetLedger.Class × BudgetLedger.PerClass UInt64) :=
  σ.records.map fun r => (r.cls, r.ceiling, r.holdings)

private theorem budgets_setRecord (σ : BudgetLedger.State) (i : Nat) (r : BudgetLedger.Record)
    (h : (r.cls, r.ceiling, r.holdings) =
      ((σ.recordAt i).cls, (σ.recordAt i).ceiling, (σ.recordAt i).holdings)) :
    budgets (σ.setRecord i r) = budgets σ := by
  by_cases hi : i < σ.records.length
  · rw [budgets, setRecord_records, List.map_set, h, recordAt_of_lt hi,
      ← List.getElem_map (h := by simpa using hi) fun r : BudgetLedger.Record =>
        (r.cls, r.ceiling, r.holdings), List.set_getElem_self]
  · rw [setRecord_of_le (Nat.le_of_not_lt hi)]

private theorem fold_budgets {F : BudgetLedger.State → Nat → Except BudgetLedger.Error
      BudgetLedger.State} (hF : ∀ t j t', F t j = .ok t' → ∃ b w, t.withdraw b = .ok (w, t')) :
    ∀ {L : List Nat} {σ σ' : BudgetLedger.State}, L.foldlM F σ = .ok σ' → budgets σ' = budgets σ
  | [], σ, σ', h => by rw [List.foldlM_nil, exc_pure_ok] at h; rw [h]
  | j :: L, σ, σ', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨b, w, hb⟩ := hF σ j s1 h1
    rw [fold_budgets hF h]
    obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok hb
    · rfl
    · exact budgets_setRecord _ _ _ rfl

/-- A move keeps the object table and the budget of every record. -/
theorem move_table_budgets {c c' : BudgetLedger.Composed} (h : LedgerMove c c') :
    c'.state.table = c.state.table ∧ budgets c'.state = budgets c.state := by
  cases h with
  | deliver a b h =>
    unfold BudgetLedger.Composed.deliver at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rw [exc_pure_ok] at h
    subst h
    obtain ⟨_, _, _, -, -, -, -, -, -, -, rfl⟩ := lend_ok h1
    exact ⟨rfl, budgets_setRecord _ _ _ rfl⟩
  | finish r h =>
    unfold BudgetLedger.Composed.finish at h
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    have hF : ∀ t j t', (do
        let (_, s') ← BudgetLedger.State.withdraw t
          (if j = r.slot.toNat then r else BudgetLedger.threadRef t.table j)
        pure s') = .ok t' → ∃ b w, t.withdraw b = .ok (w, t') := fun t j t' hF => by
      obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
      rw [exc_pure_ok] at he
      subst he
      exact ⟨_, p.1, hp⟩
    exact ⟨(finish_fold_frame h1 hF).2.2, fold_budgets hF h1⟩
  | charge t o since now h =>
    unfold BudgetLedger.Composed.account at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    refine ⟨(charge_frame h1).1, ?_⟩
    obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h1
    exact (budgets_setRecord _ _ _ (by rfl)).trans (budgets_setRecord _ _ _ (by rfl))

/-- Two changes of the class ledgers alone, one after the other. -/
private theorem classes_trans {a b c : BudgetLedger.Ledger}
    (h1 : b = { a with classes := b.classes }) (h2 : c = { b with classes := c.classes }) :
    c = { a with classes := c.classes } := h2.trans (by rw [h1])

private theorem moves_frame {c c' : BudgetLedger.Composed}
    (h : Relation.ReflTransGen LedgerMove c c') :
    c'.state.ledger = { c.state.ledger with classes := c'.state.ledger.classes } ∧
      c'.state.table = c.state.table ∧ budgets c'.state = budgets c.state := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ hm ih =>
    obtain ⟨h1, h2⟩ := move_table_budgets hm
    exact ⟨classes_trans ih.1 (move_frame hm).1, h1.trans ih.2.1, h2.trans ih.2.2⟩

/-- A sequence of moves keeps every field of the ledger but its class ledgers. -/
theorem moves_ledger (h : Moves s s') :
    s'.ledger.state.ledger =
      { s.ledger.state.ledger with classes := s'.ledger.state.ledger.classes } :=
  (moves_frame h).1

/-- A sequence of moves keeps the object table of the ledger layer. -/
theorem moves_table (h : Moves s s') : s'.ledger.state.table = s.ledger.state.table :=
  (moves_frame h).2.1

/-- A sequence of moves keeps the class, the ceiling and the holdings of every record. -/
theorem moves_budgets (h : Moves s s') : budgets s'.ledger.state = budgets s.ledger.state :=
  (moves_frame h).2.2

private theorem loanSteps_keeps {c c' : BudgetLedger.Composed} (h : LoanSteps c c')
    (hw : c.WellFormed) (hh : c.Holds) : c'.WellFormed ∧ c'.Holds := by
  induction h with
  | refl => exact ⟨hw, hh⟩
  | step _ hs ih =>
    rcases hs with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact composedReachable_step_keeps ih.1 ih.2 ⟨_, h⟩

/-- From a booted root, a sequence of moves keeps the invariants of the ledger layer. -/
theorem moves_keeps (hr : s.RootBooted) (hw : s.ledger.WellFormed) (hh : s.ledger.Holds)
    (h : Moves s s') : s'.ledger.WellFormed ∧ s'.ledger.Holds :=
  loanSteps_keeps (h.projects hr).1 hw hh

/-- The conjuncts of `State.Sound` on the ledger layer, after a write entry. -/
theorem stepIn_ledger_sound (hs : s.Sound own) (h : State.StepIn own e s s') :
    s'.ledger.WellFormed ∧ s'.ledger.Holds ∧ s'.ThreadPoolsAgree := by
  obtain ⟨⟨-, -, -, hw⟩, ⟨-, hh, ⟨a1, a2, a3⟩, hr⟩, -⟩ := hs
  have hm := stepIn_moves h
  obtain ⟨hc, hf, ht⟩ := StepFrameLemmas.stepIn_threadsKept h
  obtain ⟨w, i⟩ := moves_keeps hr hw hh hm
  refine ⟨w, i, ?_⟩
  unfold State.ThreadPoolsAgree
  rw [moves_table hm]
  exact ⟨a1.trans hf.symm, a2.trans (congrArg (·.capacity .thread) hc.symm),
    fun i => (a3 i).trans (ht i).symm⟩

/-! ## The other users of the ledger, and a period -/

/-- A `spawn`, a `reap` or an `account` keeps every field of the ledger but its class
ledgers. -/
theorem stepBy_ledger {t : BudgetLedger.Transition} {c c' : BudgetLedger.Composed}
    (ht : t ∈ [BudgetLedger.Transition.spawn, .reap, .account])
    (h : BudgetLedger.Composed.StepBy t c c') :
    c'.state.ledger = { c.state.ledger with classes := c'.state.ledger.classes } := by
  obtain ⟨a, rfl, h⟩ := h
  cases a with
  | spawn =>
    obtain ⟨_, _, _, -, h1, -, rfl⟩ := spawn_apply_ok h
    obtain ⟨-, _, _, -, -, -, rfl⟩ := admit_ok h1
    rfl
  | reap =>
    obtain ⟨_, _, _, _, -, -, -, -, h1, -, rfl⟩ := reap_apply_ok h
    obtain ⟨_, _, -, -, -, rfl⟩ := release_ok h1
    rfl
  | account a =>
    simp only [BudgetLedger.Composed.apply] at h
    split at h
    · rw [Option.some.injEq] at h
      obtain ⟨σ, h1, h⟩ := exc_bind_ok.1 h
      rw [exc_mapError_ok] at h1
      rw [exc_pure_ok] at h
      subst h
      cases a with
      | charge => exact (charge_frame h1).2.2
      | replenish => exact (replenish_frame h1).2.2
    · cases h
  | bootRoot | deliver | finish => simp [BudgetLedger.Action.transition] at ht

/-- Over a period from a sound state the cap of each class stays, the holdings of its
records and its unallocated holding add up to it, and the loans match the sources. -/
theorem period_totals (hs : s.Sound own) (h : Period s s') :
    (∀ k ∈ BudgetLedger.Class.all,
      s'.ledger.state.ledger.cap k = s.ledger.state.ledger.cap k ∧
        s'.ledger.state.holdingsOf k + (s'.ledger.state.ledger.unallocated.get k).toNat =
          s.ledger.state.ledger.cap k) ∧
      s'.ledger.LoansMatch := by
  obtain ⟨⟨-, -, -, hw⟩, ⟨-, hh, -, hr⟩, -⟩ := hs
  have key : (s'.ledger.WellFormed ∧ s'.ledger.Holds) ∧ s'.ledger.state.ledger =
      { s.ledger.state.ledger with classes := s'.ledger.state.ledger.classes } := by
    induction h with
    | refl => exact ⟨⟨hw, hh⟩, rfl⟩
    | ipc _ _ _ h1 ih =>
      obtain ⟨⟨w, i⟩, l⟩ := ih
      have hm := stepIn_moves h1
      exact ⟨moves_keeps (by rw [State.RootBooted, l]; exact hr) w i hm,
        classes_trans l (moves_ledger hm)⟩
    | other _ h1 ih =>
      obtain ⟨⟨w, i⟩, l⟩ := ih
      rcases h1 with h1 | ⟨t, ht, h1⟩
      · rw [h1]; exact ⟨⟨w, i⟩, l⟩
      · obtain ⟨a, -, ha⟩ := id h1
        exact ⟨composedReachable_step_keeps w i ⟨a, ha⟩, classes_trans l (stepBy_ledger ht h1)⟩
  obtain ⟨⟨-, i⟩, l⟩ := key
  have hc : ∀ k, s'.ledger.state.ledger.cap k = s.ledger.state.ledger.cap k := fun k => by
    rw [l]; rfl
  exact ⟨fun k hk => ⟨hc k, (i.1.1 k hk).trans (hc k)⟩, i.2.2.2⟩

end Krepi.Proofs.Ipc.LedgerStepLemmas
