module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.WithdrawLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# Budget ledger: the end of a call

`finish` of the composed layer of the `budget-ledger` component, for
general states:

- the chain from a slot: its first slot (`finish_mem_chain_self`), every
  other slot is one to which a slot of the chain has lent its context
  (`finish_chain_pred`), every slot of it has a source when the first has
  one (`finish_chain_source`), and, where the depth of the first slot's
  source and the length of the chain exceed `MAX_LOAN_DEPTH`, the chain
  holds every slot to which a slot of it has lent its context
  (`finish_chain_closed`): the depth grows by one along the chain and is at
  most `MAX_LOAN_DEPTH`;
- a fold of withdrawals keeps the ledger, the number of records and the
  table (`finish_fold_frame`), and, when each withdrawal is of a reference
  that resolves to its slot, keeps the state well-formed and every
  invariant of the state, and withdraws the record of each slot of the list
  (`finish_fold_holds`);
- `finish_ok` takes an end of a call that succeeds apart;
- `finish_step_wellFormed` and `finish_step_keeps` export that the end of a
  call keeps the composed state well-formed and every invariant of the
  composed layer, those of its state included; `finish_stepBy` gives the
  action of a step of the transition `finish`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## The chain from a slot -/

theorem finish_chain_succ_none {c : Composed} {i : Nat} (h : c.lentAt i = none) (n : Nat) :
    c.chain i (n + 1) = [i] := by
  simp [Composed.chain, h]

theorem finish_chain_succ_some {c : Composed} {i j : Nat} (h : c.lentAt i = some j) (n : Nat) :
    c.chain i (n + 1) = i :: c.chain j n := by
  simp [Composed.chain, h]

/-- A chain of at least one slot starts at its slot. -/
theorem finish_mem_chain_self (c : Composed) (i : Nat) {n : Nat} (hn : 0 < n) :
    i ∈ c.chain i n := by
  cases n with
  | zero => omega
  | succ n => cases h : c.lentAt i <;> simp [Composed.chain, h]

/-- Every slot of a chain but its first is one to which a slot of the chain
has lent its context. -/
theorem finish_chain_pred {c : Composed} {y : Nat} :
    ∀ {n i : Nat}, y ∈ c.chain i n →
      y = i ∨ ∃ x ∈ c.chain i n, c.lentAt x = some y := by
  intro n
  induction n with
  | zero => intro i hy; simp [Composed.chain] at hy
  | succ n ih =>
    intro i hy
    cases hl : c.lentAt i with
    | none =>
      rw [finish_chain_succ_none hl] at hy
      exact Or.inl (List.mem_singleton.1 hy)
    | some j =>
      rw [finish_chain_succ_some hl] at hy ⊢
      rcases List.mem_cons.1 hy with hy | hy
      · exact Or.inl hy
      · right
        rcases ih hy with rfl | ⟨x, hx, hxy⟩
        · exact ⟨i, by simp, hl⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- Where the loans match the sources, every slot of the chain from a slot
with a source has a source. -/
theorem finish_chain_source {c : Composed} (hw : c.WellFormed) (hm : c.LoansMatch) {i n y : Nat}
    (hi : (c.state.recordAt i).source ≠ none) (hy : y ∈ c.chain i n) :
    (c.state.recordAt y).source ≠ none := by
  rcases finish_chain_pred hy with rfl | ⟨x, -, hxy⟩
  · exact hi
  · rw [(sameTable_loanOk_some hw hm hxy).2]
    simp

/-- Where the invariants hold, the chain from a slot whose source is deep
enough holds every slot to which a slot of it has lent its context: the
depth grows by one along the chain, and no depth exceeds
`MAX_LOAN_DEPTH`. -/
theorem finish_chain_closed {c : Composed} (hw : c.WellFormed) (hh : c.Holds) :
    ∀ (n i : Nat) (src : Source), (c.state.recordAt i).source = some src →
      MAX_LOAN_DEPTH < src.depth + n →
      ∀ x ∈ c.chain i n, ∀ y, c.lentAt x = some y → y ∈ c.chain i n := by
  intro n
  induction n with
  | zero => intro i src _ _ x hx; simp [Composed.chain] at hx
  | succ n ih =>
    intro i src hs hd x hx y hxy
    cases hl : c.lentAt i with
    | none =>
      rw [finish_chain_succ_none hl] at hx
      rw [List.mem_singleton.1 hx, hl] at hxy
      exact absurd hxy (by simp)
    | some j =>
      have hj := (sameTable_loanOk_some hw hh.2.2.2 hl).2
      simp only [Composed.lentContext, hs] at hj
      rw [finish_chain_succ_some hl] at hx ⊢
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hl, Option.some.injEq] at hxy
        subst hxy
        cases n with
        | zero =>
          have hls := loansShaped_recordAt hh.1.2.2.1 j
          simp only [Record.loanShaped, hj, Bool.and_eq_true, decide_eq_true_eq] at hls
          omega
        | succ m => exact List.mem_cons_of_mem _ (finish_mem_chain_self c j (by omega))
      · exact List.mem_cons_of_mem _
          (ih j ⟨src.owner, src.depth + 1⟩ hj (by simp only; omega) x hx y hxy)

/-! ## The withdrawals -/

private theorem finish_withdrawn_withdrawn (r : Record) :
    withdrawnRecord (withdrawnRecord r) = withdrawnRecord r := rfl

/-- The record of a slot after the withdrawal of slot `j`, whether `j` holds
a record of the list or not. -/
private theorem finish_recordAt_withdrawn (s : State) (j x : Nat) :
    (s.setRecord j (withdrawnRecord (s.recordAt j))).recordAt x =
      if x = j then withdrawnRecord (s.recordAt x) else s.recordAt x := by
  rw [recordAt_setRecord]
  by_cases hx : x = j
  · subst hx
    by_cases hl : x < s.records.length
    · simp [hl]
    · simp only [hl, and_false, ↓reduceIte]
      rw [recordAt_of_le (by omega)]
      rfl
  · simp [hx]

/-- A fold of withdrawals keeps the ledger, the number of records and the
table. -/
theorem finish_fold_frame {F : State → Nat → Except Error State} {L : List Nat} {s s' : State}
    (h : L.foldlM F s = .ok s')
    (hF : ∀ t j t', F t j = .ok t' → ∃ b w, t.withdraw b = .ok (w, t')) :
    s'.ledger = s.ledger ∧ s'.records.length = s.records.length ∧ s'.table = s.table := by
  induction L generalizing s with
  | nil =>
    rw [List.foldlM_nil, exc_pure_ok] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cons j L ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨b, w, hb⟩ := hF s j s1 h1
    obtain ⟨e1, e2, e3⟩ := ih h
    obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := withdraw_ok hb
    · exact ⟨e1, e2, e3⟩
    · exact ⟨e1, by rw [e2, length_setRecord], e3⟩

/-- A fold of withdrawals of the slots of `L`, each of a reference that
resolves to its slot, keeps the state well-formed and every invariant of the
state, and withdraws the record of each slot of `L`. -/
private theorem finish_fold_holds {F : State → Nat → Except Error State} {T : ObjectTable}
    {L : List Nat} {s s' : State} (h : L.foldlM F s = .ok s')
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

/-! ## The transition -/

/-- The end of a call that succeeds, taken apart: a thread has lent its
context to the receiver; the creators, the ledger, the number of records and
the table are kept; the loan entry of a slot is forgotten when the slot is
in the chain from the receiver or when it names the receiver; and, where the
chain lies below the number of slots, the state stays well-formed, every
invariant of the state holds, and the record of each slot of the chain is
withdrawn. -/
private theorem finish_ok {c c' : Composed} {r : ObjectRef}
    (h : c.apply (.finish r) = some (.ok c')) :
    (∃ x, c.lentAt x = some r.slot.toNat) ∧ c'.creator = c.creator ∧
      c'.state.ledger = c.state.ledger ∧ c'.state.records.length = c.state.records.length ∧
      c'.state.table = c.state.table ∧ c'.lentTo.length = c.lentTo.length ∧
      (∀ x, c'.lentAt x = if x ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH then none
        else if c.lentAt x = some r.slot.toNat then none else c.lentAt x) ∧
      ((∀ j ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH, j < c.slots) → c.state.WellFormed →
        c.state.Holds → c'.state.WellFormed ∧ c'.state.Holds ∧
          ∀ x, c'.state.recordAt x = if x ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH
            then withdrawnRecord (c.state.recordAt x) else c.state.recordAt x) := by
  simp only [Composed.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    unfold Composed.finish at h
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rename_i hc
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    have hfr := finish_fold_frame h1 fun t j t' hF => by
      obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
      rw [exc_pure_ok] at he
      subst he
      exact ⟨_, p.1, hp⟩
    refine ⟨?_, rfl, hfr.1, hfr.2.1, hfr.2.2, ?_, fun x => ?_, fun hb hw hh => ?_⟩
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
  · exact absurd h (by simp)

/-- The action of a step of the transition `finish`. -/
theorem finish_stepBy {c c' : Composed} (h : c.StepBy .finish c') :
    ∃ r, c.apply (.finish r) = some (.ok c') := by
  obtain ⟨act, ha, h⟩ := h
  cases act <;> simp only [Action.transition, reduceCtorEq] at ha
  exact ⟨_, h⟩

theorem finish_step_wellFormed {c c' : Composed} {receiver : ObjectRef} :
    c.WellFormed → c.apply (.finish receiver) = some (.ok c') → c'.WellFormed := by
  intro hw h
  obtain ⟨-, hcr, hl, hn, ht, hll, -, -⟩ := finish_ok h
  exact sameTable_wellFormed hw
    (wellFormed_frame hw.1 (by rw [hl]) (by rw [hl]) (by rw [hl]) hn (by rw [ht])) ht
    (by rw [hcr]) hll

/-- The end of a call keeps the loans matching the sources, from what it
writes: the loan entries of the chain and those that name the receiver are
forgotten, and the records of the chain lose their source. -/
private theorem finish_loansMatch {c c' : Composed} {ri : Nat} {C : List Nat}
    (hw : c.WellFormed) (hm : c.LoansMatch) (ht : c'.state.table = c.state.table)
    (hri : ri ∈ C) (hpred : ∀ y ∈ C, y = ri ∨ ∃ x ∈ C, c.lentAt x = some y)
    (hclosed : ∀ x ∈ C, ∀ y, c.lentAt x = some y → y ∈ C)
    (hlent : ∀ x, c'.lentAt x =
      if x ∈ C then none else if c.lentAt x = some ri then none else c.lentAt x)
    (hsrc : ∀ x, (c'.state.recordAt x).source =
      if x ∈ C then none else (c.state.recordAt x).source) :
    c'.LoansMatch := by
  intro i hi
  rw [sameTable_slots ht] at hi
  obtain ⟨-, h2, h3⟩ := hm i hi
  refine ⟨?_, ?_, ?_⟩
  · -- the loan of slot `i`
    unfold Composed.loanOk
    rw [hlent]
    by_cases hiC : i ∈ C
    · simp [hiC]
    · by_cases hir : c.lentAt i = some ri
      · simp [hiC, hir]
      · simp only [hiC, hir, ↓reduceIte]
        cases hx : c.lentAt i with
        | none => rfl
        | some j =>
          obtain ⟨hji, hj⟩ := sameTable_loanOk_some hw hm hx
          have hjC : j ∉ C := by
            intro hjC
            rcases hpred j hjC with rfl | ⟨x, hx', hxj⟩
            · exact hir hx
            · exact hiC (sameTable_lender_unique hw hm hxj hx ▸ hx')
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
          refine ⟨hji, ?_⟩
          rw [hsrc j, sameTable_lentContext ht (by rw [hsrc i]; simp [hiC])]
          simp only [hjC, ↓reduceIte]
          exact hj
  · -- the lenders of slot `i`
    unfold Composed.lendersOf
    rw [sameTable_slots ht, hsrc i]
    by_cases hiC : i ∈ C
    · simp only [hiC, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      refine List.countP_eq_zero.2 fun x _ hx => ?_
      rw [hlent] at hx
      by_cases hxC : x ∈ C
      · simp [hxC] at hx
      · by_cases hxr : c.lentAt x = some ri
        · simp [hxC, hxr] at hx
        · simp only [hxC, hxr, ↓reduceIte, beq_iff_eq] at hx
          rcases hpred i hiC with rfl | ⟨x', hx', hxi⟩
          · exact hxr hx
          · exact hxC (sameTable_lender_unique hw hm hxi hx ▸ hx')
    · simp only [hiC, ↓reduceIte]
      rw [← h2]
      unfold Composed.lendersOf
      refine List.countP_congr fun x _ => ?_
      rw [hlent]
      simp only [beq_iff_eq]
      constructor
      · intro hx
        by_cases hxC : x ∈ C
        · simp [hxC] at hx
        · by_cases hxr : c.lentAt x = some ri
          · simp [hxC, hxr] at hx
          · simpa [hxC, hxr] using hx
      · intro hx
        have hxC : x ∉ C := fun hxC => hiC (hclosed x hxC i hx)
        have hir : i ≠ ri := fun e => hiC (e ▸ hri)
        simp [hxC, hx, hir]
  · -- the owner of the source of slot `i` lives
    by_cases hiC : i ∈ C
    · unfold Composed.sourceLive
      rw [hsrc i]
      simp [hiC]
    · rw [sameTable_sourceLive ht (by rw [hsrc i]; simp [hiC])]
      exact h3

/-- The end of a call keeps the composed state well-formed and every
invariant of the composed layer. -/
theorem finish_step_keeps {c c' : Composed} {receiver : ObjectRef} :
    c.WellFormed → c.Holds → c.apply (.finish receiver) = some (.ok c') →
      c'.WellFormed ∧ c'.Holds := by
  intro hw hh h
  refine ⟨finish_step_wellFormed hw h, ?_⟩
  obtain ⟨⟨x0, hx0⟩, hcr, -, -, ht, -, hlent, hrest⟩ := finish_ok h
  have hm := hh.2.2.2
  obtain ⟨-, hsrc0⟩ := sameTable_loanOk_some hw hm hx0
  have hd0 : 1 ≤ (c.lentContext x0).depth := by
    have hls := loansShaped_recordAt hh.1.2.2.1 receiver.slot.toNat
    simp only [Record.loanShaped, hsrc0, Bool.and_eq_true, decide_eq_true_eq] at hls
    exact hls.1.1.1
  have hclosed := finish_chain_closed hw hh MAX_LOAN_DEPTH _ _ hsrc0 (by omega)
  have hbound : ∀ j ∈ c.chain receiver.slot.toNat MAX_LOAN_DEPTH, j < c.slots := fun j hj => by
    have h1 := sameTable_source_lt (finish_chain_source hw hm (by rw [hsrc0]; simp) hj)
    rw [hw.1.2] at h1
    exact h1
  obtain ⟨-, hhs, hrec⟩ := hrest hbound hw.1 hh.1
  have hsrc : ∀ x, (c'.state.recordAt x).source =
      if x ∈ c.chain receiver.slot.toNat MAX_LOAN_DEPTH then none
      else (c.state.recordAt x).source := fun x => by
    rw [hrec x]
    split <;> rfl
  refine ⟨hhs, ?_, ?_, finish_loansMatch hw hm ht (finish_mem_chain_self _ _ (by decide))
    (fun y hy => finish_chain_pred hy) hclosed hlent hsrc⟩
  · -- every free slot holds nothing
    intro i hi hfree
    rw [sameTable_slots ht] at hi
    rw [sameTable_allocatedAt ht] at hfree
    obtain ⟨h1, h2, h3⟩ := hh.2.1 i hi hfree
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec i, h1]
      split <;> rfl
    · simp only [Composed.creatorAt, hcr]
      exact h2
    · rw [hlent i, h3]
      split <;> simp
  · -- the creators live
    exact sameTable_creatorsLive ht hcr (fun i => by rw [hrec i]; split <;> rfl) hh.2.2.1

/-- A step of the transition `finish` keeps the composed state well-formed. -/
theorem finish_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed)
    (hs : c.StepBy .finish c') : c'.WellFormed := by
  obtain ⟨_, h⟩ := finish_stepBy hs
  exact finish_step_wellFormed hw h

/-- A step of the transition `finish` keeps the composed state well-formed and
every invariant of the composed layer. -/
theorem finish_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (hs : c.StepBy .finish c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, h⟩ := finish_stepBy hs
  exact finish_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
