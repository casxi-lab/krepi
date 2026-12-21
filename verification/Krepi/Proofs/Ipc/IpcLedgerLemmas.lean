module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.BudgetLedger.WithdrawLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.LendLemmas
public import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: lemmas about the steps of the composed layer of the budget ledger

The three steps of the composed layer of the budget-ledger component that
the entries of the `ipc` component make, taken apart as the entries call
them, without the enabling of `Composed.apply`:

- `ledgerDeliver_ok`, `ledgerAccount_ok` and `ledgerFinish_ok` (a copy of
  the private `finish_ok` of the budget-ledger proofs, on `Composed.finish`)
  give the state after each step; `ledgerFinish_records` gives that every
  record after a `finish` is the one before or its withdrawal;
  `apply_deliver`, `apply_finish` and `apply_account` give the step that
  `Composed.apply` enables once the root has booted;
- on the state of this component: `withLedger_ok`, `charge_ok`, `block_ok`,
  `requeue_ok` and `withdrawChain_ok` take apart the charge of the
  dispatch, `scheduler::block`, `scheduler::requeue` and the withdrawal of a
  chain.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcLedgerLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (Composed Record MAX_LOAN_DEPTH Accounting Action)
open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne
  withdrawnRecord withdraw_ok withdraw_keeps withdraw_eq recordAt_setRecord resolve_ok
  threadRef_slot length_setRecord sameTable_getD_foldl_set sameTable_getD_map
  sameTable_length_foldl_set)

/-! ## The steps of the composed layer -/

/-- `Composed.apply` enables a delivery once the root has booted. -/
theorem apply_deliver {c : Composed} (hr : c.state.ledger.rootAdmitted = true) (a b : ObjectRef) :
    c.apply (.deliver a b) = some (c.deliver a b) := by
  simp [Composed.apply, hr]

/-- `Composed.apply` enables the end of a call once the root has booted. -/
theorem apply_finish {c : Composed} (hr : c.state.ledger.rootAdmitted = true) (r : ObjectRef) :
    c.apply (.finish r) = some (c.finish r) := by
  simp [Composed.apply, hr]

/-- `Composed.apply` enables an accounting step once the root has booted. -/
theorem apply_account {c : Composed} (hr : c.state.ledger.rootAdmitted = true) (a : Accounting) :
    c.apply (.account a) = some (c.account a) := by
  simp [Composed.apply, hr]

/-- A delivery that succeeds: the loan of the ledger, the lender and the
borrower without a loan, and the loan recorded. -/
theorem ledgerDeliver_ok {c c' : Composed} {a b : ObjectRef} (h : c.deliver a b = .ok c') :
    ∃ s, c.state.lend a b = .ok s ∧ c.lentAt a.slot.toNat = none ∧
      c.lentAt b.slot.toNat = none ∧
      c' = { c with state := s, lentTo := c.lentTo.set a.slot.toNat (some b.slot.toNat) } := by
  unfold Composed.deliver at h
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hc
  rw [exc_pure_ok] at h
  exact ⟨s, h1, hc.1, hc.2, h.symm⟩

/-- A charge of the composed layer that succeeds: the charge of the
ledger. -/
theorem ledgerAccount_ok {c c' : Composed} {t o : ObjectRef} {since now : UInt64}
    (h : c.account (.charge t o since now) = .ok c') :
    ∃ s, c.state.charge t o since now = .ok s ∧ c' = { c with state := s } := by
  unfold Composed.account at h
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  exact ⟨s, h1, (exc_pure_ok.1 h).symm⟩

/-- A charge of the ledger keeps its root flag, its table and the number of
its records. -/
theorem charge_frame {s s' : Krepi.Spec.BudgetLedger.State} {t o : ObjectRef} {since now : UInt64}
    (h : s.charge t o since now = .ok s') :
    s'.ledger.rootAdmitted = s.ledger.rootAdmitted ∧ s'.table = s.table ∧
      s'.records.length = s.records.length := by
  obtain ⟨ti, oi, -, -, rfl⟩ := Krepi.Proofs.BudgetLedger.charge_ok h
  simp

/-- A loan of the ledger keeps its ledger, its table and the number of its
records. -/
theorem lend_frame {s s' : Krepi.Spec.BudgetLedger.State} {a b : ObjectRef}
    (h : s.lend a b = .ok s') :
    s'.ledger = s.ledger ∧ s'.table = s.table ∧ s'.records.length = s.records.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := Krepi.Proofs.BudgetLedger.lend_ok h
  simp

private theorem finish_withdrawn_withdrawn (r : Record) :
    withdrawnRecord (withdrawnRecord r) = withdrawnRecord r := rfl

/-- The record of a slot after the withdrawal of slot `j`. -/
private theorem finish_recordAt_withdrawn (s : Krepi.Spec.BudgetLedger.State) (j x : Nat) :
    (s.setRecord j (withdrawnRecord (s.recordAt j))).recordAt x =
      if x = j then withdrawnRecord (s.recordAt x) else s.recordAt x := by
  rw [recordAt_setRecord]
  by_cases hx : x = j
  · subst hx
    by_cases hl : x < s.records.length
    · simp [hl]
    · simp only [hl, and_false, ↓reduceIte]
      rw [Krepi.Proofs.BudgetLedger.recordAt_of_le (by omega)]
      rfl
  · simp [hx]

/-- A fold of withdrawals of the slots of `L`, each of a reference that
resolves to its slot, keeps the state well-formed and every invariant of the
state, and withdraws the record of each slot of `L`. -/
private theorem finish_fold_holds {F : Krepi.Spec.BudgetLedger.State → Nat →
      Except Krepi.Spec.BudgetLedger.Error Krepi.Spec.BudgetLedger.State} {T : ObjectTable}
    {L : List Nat} {s s' : Krepi.Spec.BudgetLedger.State} (h : L.foldlM F s = .ok s')
    (hF : ∀ t j t', t.table = T → j ∈ L → F t j = .ok t' →
      ∃ b w, t.withdraw b = .ok (w, t') ∧ ∀ i, t.resolve b = .ok i → i = j)
    (ht : s.table = T) (hw : s.WellFormed) (hh : s.Holds) :
    s'.WellFormed ∧ s'.Holds ∧
      ∀ x, s'.recordAt x = if x ∈ L then withdrawnRecord (s.recordAt x) else s.recordAt x := by
  induction L generalizing s with
  | nil =>
    rw [List.foldlM_nil, exc_pure_ok] at h
    subst h
    exact ⟨hw, hh, fun x => by simp⟩
  | cons j L ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s1, h1, h2⟩ := exc_bind_ok.1 h
    obtain ⟨b, w, hb, hbj⟩ := hF s j s1 ht (by simp) h1
    obtain ⟨hw1, hh1⟩ := withdraw_keeps hw hh hb
    obtain ⟨bi, hbi, rfl⟩ := withdraw_eq hh.2.2.1 hb
    obtain rfl := hbj bi hbi
    obtain ⟨hw', hh', hr⟩ :=
      ih h2 (fun t j' t' e1 e2 e3 => hF t j' t' e1 (List.mem_cons_of_mem _ e2) e3) ht hw1 hh1
    refine ⟨hw', hh', fun x => ?_⟩
    rw [hr x, finish_recordAt_withdrawn]
    by_cases hxj : x = bi
    · subst hxj
      by_cases hxL : x ∈ L <;> simp [hxL, finish_withdrawn_withdrawn]
    · by_cases hxL : x ∈ L <;> simp [hxj, hxL]

/-- A fold of withdrawals leaves every record as it was or withdrawn, and
keeps the ledger, the number of records and the table. -/
theorem finish_fold_records {F : Krepi.Spec.BudgetLedger.State → Nat →
      Except Krepi.Spec.BudgetLedger.Error Krepi.Spec.BudgetLedger.State}
    {L : List Nat} {s s' : Krepi.Spec.BudgetLedger.State} (h : L.foldlM F s = .ok s')
    (hF : ∀ t j t', F t j = .ok t' → ∃ b w, t.withdraw b = .ok (w, t')) :
    s'.ledger = s.ledger ∧ s'.records.length = s.records.length ∧ s'.table = s.table ∧
      ∀ x, s'.recordAt x = s.recordAt x ∨ s'.recordAt x = withdrawnRecord (s.recordAt x) := by
  induction L generalizing s with
  | nil =>
    rw [List.foldlM_nil, exc_pure_ok] at h
    subst h
    exact ⟨rfl, rfl, rfl, fun _ => Or.inl rfl⟩
  | cons j L ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨b, w, hb⟩ := hF s j s1 h1
    obtain ⟨e1, e2, e3, e4⟩ := ih h
    have hs1 : s1.ledger = s.ledger ∧ s1.records.length = s.records.length ∧ s1.table = s.table ∧
        ∀ x, s1.recordAt x = s.recordAt x ∨ s1.recordAt x = withdrawnRecord (s.recordAt x) := by
      obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok hb
      · exact ⟨rfl, rfl, rfl, fun _ => Or.inl rfl⟩
      · refine ⟨rfl, length_setRecord _ _ _, rfl, fun x => ?_⟩
        rw [finish_recordAt_withdrawn]
        split <;> simp_all
    refine ⟨e1.trans hs1.1, e2.trans hs1.2.1, e3.trans hs1.2.2.1, fun x => ?_⟩
    rcases e4 x with hx | hx <;> rcases hs1.2.2.2 x with hy | hy <;> rw [hx, hy] <;> simp

/-- The end of a call that succeeds, taken apart (the budget-ledger proofs'
`finish_ok`, on `Composed.finish`): a thread has lent its context to the
receiver; the creators, the ledger, the number of records, the table and the
number of loans are kept; the loan of a slot is forgotten when the slot is in
the chain from the receiver or when it names the receiver; and, where the
chain lies below the number of slots, the state stays well-formed, every
invariant of the state holds, and the record of each slot of the chain is
withdrawn. -/
theorem ledgerFinish_ok {c c' : Composed} {r : ObjectRef} (h : c.finish r = .ok c') :
    (∃ x, c.lentAt x = some r.slot.toNat) ∧ c'.creator = c.creator ∧
      c'.state.ledger = c.state.ledger ∧ c'.state.records.length = c.state.records.length ∧
      c'.state.table = c.state.table ∧ c'.lentTo.length = c.lentTo.length ∧
      (∀ x, c'.lentAt x = if x ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH then none
        else if c.lentAt x = some r.slot.toNat then none else c.lentAt x) ∧
      ((∀ j ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH, j < c.slots) → c.state.WellFormed →
        c.state.Holds → c'.state.WellFormed ∧ c'.state.Holds ∧
          ∀ x, c'.state.recordAt x = if x ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH
            then withdrawnRecord (c.state.recordAt x) else c.state.recordAt x) := by
  unfold Composed.finish at h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hc
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  rw [exc_pure_ok] at h
  subst h
  have hfr := finish_fold_records h1 fun t j t' hF => by
    obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
    rw [exc_pure_ok] at he
    subst he
    exact ⟨_, p.1, hp⟩
  refine ⟨?_, rfl, hfr.1, hfr.2.1, hfr.2.2.1, ?_, fun x => ?_, fun hb hw hh => ?_⟩
  · simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨l, hl, rfl⟩ := hc
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hl
    refine ⟨i, ?_⟩
    rw [Composed.lentAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]
    rfl
  · simp only [sameTable_length_foldl_set, List.length_map]
  · simp only [Composed.lentAt, sameTable_getD_foldl_set]
    rw [sameTable_getD_map _ (by simp)]
    rfl
  · refine finish_fold_holds (T := c.state.table) h1 (fun t j t' ht hj hF => ?_) rfl hw hh
    obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
    rw [exc_pure_ok] at he
    subst he
    refine ⟨_, p.1, hp, fun i hi => ?_⟩
    split at hi
    · rename_i hjr
      rw [(resolve_ok hi).1, hjr]
    · rw [(resolve_ok hi).1, ht]
      exact threadRef_slot (hb j hj)

/-- Every record after the end of a call is the one before or its
withdrawal. -/
theorem ledgerFinish_records {c c' : Composed} {r : ObjectRef} (h : c.finish r = .ok c') (x : Nat) :
    c'.state.recordAt x = c.state.recordAt x ∨
      c'.state.recordAt x = withdrawnRecord (c.state.recordAt x) := by
  unfold Composed.finish at h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  rw [exc_pure_ok] at h
  subst h
  exact (finish_fold_records h1 fun t j t' hF => by
    obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
    rw [exc_pure_ok] at he
    subst he
    exact ⟨_, p.1, hp⟩).2.2.2 x

/-! ## The steps on the state of the component -/

/-- A transition of the composed layer on the state that succeeds. -/
theorem withLedger_ok {s s' : State} {f : Composed → Except Krepi.Spec.BudgetLedger.StepError Composed}
    (h : s.withLedger f = .ok s') : ∃ c, f s.ledger = .ok c ∧ s' = { s with ledger := c } := by
  unfold State.withLedger at h
  split at h
  · rename_i c hc
    exact ⟨c, hc, (Except.ok.inj h).symm⟩
  · exact absurd h (by simp)

/-- The charge of the dispatch `d` that succeeds: a step `account` of the
charge of its thread and its owner. -/
theorem charge_ok {s s' : State} {d : Dispatch} {now : UInt64} (h : s.charge d now = .ok s') :
    ∃ c, s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c ∧
      s' = { s with ledger := c } :=
  withLedger_ok h

/-- `scheduler::block` that succeeds: the charge of the dispatch and its stop
when thread slot `i` is the current thread, then the thread blocked. -/
theorem block_ok {s s' : State} {i : Nat} {now : UInt64} (h : s.block i now = .ok s') :
    ∃ s1 : State, ((∀ d, s.dispatch = some d → d.thread ≠ i) ∧ s1 = s ∨
      ∃ d c, s.dispatch = some d ∧ d.thread = i ∧
        s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c ∧
        s1 = { s with ledger := c, dispatch := none }) ∧
      s' = s1.modifyThread i fun t => { t with run := .blocked } := by
  unfold State.block at h
  simp only at h
  obtain ⟨s1, h1, rfl⟩ := IpcStateLemmas.ipc_map_ok.1 h
  refine ⟨s1, ?_, rfl⟩
  split at h1
  · rename_i d hd
    split at h1
    · rename_i hdi
      obtain ⟨s2, h2, rfl⟩ := IpcStateLemmas.ipc_map_ok.1 h1
      obtain ⟨c, hc, rfl⟩ := charge_ok h2
      exact Or.inr ⟨d, c, hd, by simpa using hdi, hc, rfl⟩
    · rename_i hdi
      exact Or.inl ⟨fun d' hd' => by
        rw [hd, Option.some.injEq] at hd'; subst hd'; simpa using hdi, (Except.ok.inj h1).symm⟩
  · rename_i hd
    exact Or.inl ⟨fun d' hd' => by simp [hd] at hd', (Except.ok.inj h1).symm⟩

/-- `scheduler::requeue` that succeeds: nothing, or, for the current thread
that runs, the charge of its dispatch and the dispatch continued from `now`
on its context. -/
theorem requeue_ok {s s' : State} {i : Nat} {now : UInt64} (h : s.requeue i now = .ok s') :
    s' = s ∨ ∃ d c, s.dispatch = some d ∧ d.thread = i ∧ (s.threadAt i).run = .running ∧
      s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c ∧
      ∃ s1 : State, s1 = { s with ledger := c } ∧
        s' = { s1 with dispatch := some ⟨i, now, s1.contextOwner i⟩ } := by
  unfold State.requeue at h
  split at h
  · rename_i d hd
    split at h
    · rename_i hdi
      simp only [Bool.and_eq_true, beq_iff_eq] at hdi
      obtain ⟨s2, h2, rfl⟩ := IpcStateLemmas.ipc_map_ok.1 h
      obtain ⟨c, hc, rfl⟩ := charge_ok h2
      exact Or.inr ⟨d, c, hd, hdi.1, hdi.2, hc, _, rfl, rfl⟩
    · exact Or.inl (Except.ok.inj h).symm
  · exact Or.inl (Except.ok.inj h).symm

/-- The withdrawal from thread slot `r` that succeeds: nothing when `r` holds
no lent context; otherwise a step `finish` of `r` and the requeue of the
last thread of its chain. -/
theorem withdrawChain_ok {s s' : State} {r : Nat} {now : UInt64}
    (h : s.withdrawChain r now = .ok s') :
    (s.holdsLoan r = false ∧ s' = s) ∨
      ∃ last c, s.holdsLoan r = true ∧
        (s.ledger.chain r MAX_LOAN_DEPTH).getLast? = some last ∧
        s.ledger.finish (s.threadRef r) = .ok c ∧
        ({ s with ledger := c } : State).requeue last now = .ok s' := by
  unfold State.withdrawChain at h
  split at h
  · rename_i last hl
    obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨c, hc, rfl⟩ := withLedger_ok h1
    unfold State.chainOf at hl
    split at hl
    · rename_i hr
      exact Or.inr ⟨last, c, hr, hl, hc, h⟩
    · simp at hl
  · rename_i hl
    refine Or.inl ⟨?_, (Except.ok.inj h).symm⟩
    unfold State.chainOf at hl
    split at hl
    · rename_i hr
      have : MAX_LOAN_DEPTH = 7 + 1 := rfl
      rw [this] at hl
      simp [Composed.chain] at hl
    · simpa using ‹¬s.holdsLoan r = true›

/-- A charge of the composed layer keeps its creators, its loans, the number
of its records and its root flag. -/
theorem account_frame {c c' : Composed} {t o : ObjectRef} {since now : UInt64}
    (h : c.account (.charge t o since now) = .ok c') :
    c'.creator = c.creator ∧ c'.lentTo = c.lentTo ∧
      c'.state.records.length = c.state.records.length ∧
      c'.state.ledger.rootAdmitted = c.state.ledger.rootAdmitted := by
  obtain ⟨st, hst, rfl⟩ := ledgerAccount_ok h
  obtain ⟨h1, -, h3⟩ := charge_frame hst
  exact ⟨rfl, rfl, h3, h1⟩

/-- `scheduler::requeue` writes only the ledger by a charge and the
dispatch of the current thread. -/
theorem requeue_frame {s s' : State} {i : Nat} {now : UInt64} (h : s.requeue i now = .ok s') :
    s'.caps = s.caps ∧ s'.endpoints = s.endpoints ∧ s'.threads = s.threads ∧
      (s'.dispatch = s.dispatch ∨ ∃ d o, s.dispatch = some d ∧ s'.dispatch = some ⟨d.thread, now, o⟩) ∧
      s'.ledger.creator = s.ledger.creator ∧ s'.ledger.lentTo = s.ledger.lentTo ∧
      s'.ledger.state.records.length = s.ledger.state.records.length ∧
      s'.ledger.state.ledger.rootAdmitted = s.ledger.state.ledger.rootAdmitted := by
  rcases requeue_ok h with rfl | ⟨d, c, hd, rfl, -, hc, s1, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := account_frame hc
    exact ⟨rfl, rfl, rfl, Or.inr ⟨d, _, hd, rfl⟩, h1, h2, h3, h4⟩

/-- The withdrawal from thread slot `r` writes only the ledger, by a step
`finish` that only forgets loans and a charge, and the dispatch of the
current thread. -/
theorem withdrawChain_frame {s s' : State} {r : Nat} {now : UInt64}
    (h : s.withdrawChain r now = .ok s') :
    s'.caps = s.caps ∧ s'.endpoints = s.endpoints ∧ s'.threads = s.threads ∧
      (s'.dispatch = s.dispatch ∨ ∃ d o, s.dispatch = some d ∧ s'.dispatch = some ⟨d.thread, now, o⟩) ∧
      s'.ledger.creator = s.ledger.creator ∧ s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length ∧
      s'.ledger.state.ledger.rootAdmitted = s.ledger.state.ledger.rootAdmitted ∧
      ∀ x, s'.ledger.lentAt x = none ∨ s'.ledger.lentAt x = s.ledger.lentAt x := by
  rcases withdrawChain_ok h with ⟨-, rfl⟩ | ⟨last, c, -, -, hf, hq⟩
  · exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, fun _ => Or.inr rfl⟩
  · obtain ⟨-, hcr, hl, hn, -, hll, hlx, -⟩ := ledgerFinish_ok hf
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := requeue_frame hq
    refine ⟨e1, e2, e3, e4, e5.trans hcr, by rw [e6]; exact hll, e7.trans hn,
      by rw [e8]; exact congrArg _ hl, fun x => ?_⟩
    have : s'.ledger.lentAt x = c.lentAt x := by simp only [Composed.lentAt, e6]
    rw [this, hlx x]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

end Krepi.Proofs.Ipc.IpcLedgerLemmas
