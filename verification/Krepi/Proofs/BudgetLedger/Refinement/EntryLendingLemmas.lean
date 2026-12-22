module

public import Krepi.Statements.BudgetLedger.Lending
public import Krepi.Proofs.BudgetLedger.Refinement.EntryAdmissionLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the bodies and the entries of a loan

The triples of `lend` and `withdraw`, the entries, and of the functions of the
module `lending` that they call:

- `lent_owner_spec`: the owner whose reference `lend` resolves before its
  body, that of `lentContext`;
- `owner_slot_of_spec`: the slot of that owner, which is that of the lender,
  with no resolution, when the lender has no source;
- `lend_eq`: `State.lend` past the resolutions of the lender and the borrower,
  the checks and the record that it writes;
- `lend_body_spec` (`State.lend`) and `withdraw_body_spec`
  (`State.withdraw`);
- `lend_spec` and `withdraw_spec`, the statements `LedgerLend` and
  `LedgerWithdraw`: the resolutions, the staging of the slot of the borrower
  and the body.

The entry of `lend` resolves the owner whether or not the lender has a source,
and the body reads the result of that resolution only when it has one, which
is when `State.lend` resolves it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger
open Krepi.Statements Krepi.Statements.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas
open Krepi.Proofs.BudgetLedger.Refinement.EntryAdmissionLemmas

namespace Krepi.Proofs.BudgetLedger.Refinement.EntryLendingLemmas

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-! ## `lend` -/

/-- `lent_owner(lender)`: the owner of the context that the lender lends, the
first part of `lentContext` of its record. -/
theorem lent_owner_spec (lender : objects.ObjectRef) (hs : StateRepr l t s) :
    ledger.lending.lent_owner l lender ⦃ o =>
      refOf o = (lentContext (refOf lender) (s.recordAt lender.slot.val)).1 ⦄ := by
  unfold ledger.lending.lent_owner
  step as ⟨r, hr⟩
  step as ⟨o, ho⟩
  exact ho _ (by rw [← hr]; rfl)

/-- `owner_slot_of(source, owner_slot, owner, lender_at)`: with a source the slot of the owner
or the error of its resolution, and without one the slot of the lender. -/
theorem owner_slot_of_spec (source : Option ledger.Source)
    (x : core.result.Result objects.Slot objects.ObjectError) (owner : objects.ObjectRef)
    (lender : U32) (h : Resolved s owner x) :
    ledger.lending.owner_slot_of source x owner lender ⦃ o =>
      Agrees (fun i n => i.val = n) errorOf o
        (if (source.map sourceOf).isSome then s.resolve (refOf owner) else .ok lender.val) ⦄ := by
  unfold ledger.lending.owner_slot_of
  cases source with
  | none => exact (spec_ok _).2 rfl
  | some src =>
    refine spec_mono (slot_of_resolved_spec x owner h) fun o ho => ?_
    cases o with
    | Ok i =>
      obtain ⟨n, hn, -, hi⟩ := agrees_ok_iff.1 ho
      exact agrees_ok_iff.2 ⟨n, hn, hi⟩
    | Err e => exact agrees_err_iff.2 (agrees_err_iff.1 ho)

/-- `State.lend` past the resolutions of the lender and the borrower. -/
theorem lend_eq {a b : Krepi.Spec.Objects.ObjectRef} {li bi : Nat} (ha : s.resolve a = .ok li)
    (hb : s.resolve b = .ok bi) :
    s.lend a b =
      Bind.bind (if (s.recordAt li).source.isSome then s.resolve (lentContext a (s.recordAt li)).1
        else .ok li) fun oi =>
        if (s.recordAt bi).source.isSome || bi == li || bi == oi then .error .outstandingLoan
        else if MAX_LOAN_DEPTH < (lentContext a (s.recordAt li)).2 then .error .loanDepth
        else .ok (s.setRecord bi
          { s.recordAt bi with
            source := some ⟨(lentContext a (s.recordAt li)).1, (lentContext a (s.recordAt li)).2⟩
            effective := borrowedEffective (s.recordAt bi) (s.recordAt li).effective }) := by
  simp only [State.lend, ha, hb, exc_ok_bind]
  generalize lentContext a (s.recordAt li) = p
  obtain ⟨o, d⟩ := p
  by_cases h : (s.recordAt li).source.isSome = true <;>
    simp only [h, Bool.false_eq_true, ite_true, ite_false, exc_pure, exc_throw, exc_ok_bind,
      exc_error_bind]

/-- The body of `lend(lender, borrower)`: `State.lend`, for the result `z` of
the resolution of the owner that `lent_owner` gives. -/
theorem lend_body_spec (lender borrower owner : objects.ObjectRef)
    (x y z : core.result.Result objects.Slot objects.ObjectError) (hs : StateRepr l t s)
    (hx : Resolved s lender x) (hy : Resolved s borrower y)
    (ho : refOf owner = (lentContext (refOf lender) (s.recordAt lender.slot.val)).1)
    (hz : Resolved s owner z) :
    ledger.lending.lend l lender x borrower y z ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.lend (refOf lender) (refOf borrower)).map (·, ())) ∧
        (r = .Ok () → Frame [borrower.slot.val] l l') ⦄ := by
  have hM : ledger.MAX_LOAN_DEPTH.val = 8 := max_loan_depth_val.trans rfl
  unfold ledger.lending.lend
  obtain ⟨c1, c2, hc⟩ | ⟨e, c1, c2⟩ := resolve_slot_cases hs hx
  · obtain ⟨d1, d2, hd⟩ | ⟨e, d1, d2⟩ := resolve_slot_cases hs hy
    · simp only [c1, d1, bind_ok, branch_ok]
      rw [lend_eq c2 d2]
      step as ⟨lent, hlent⟩
      have hsrc : lent.source.map sourceOf = (s.recordAt lender.slot.val).source := by
        rw [← hlent]; rfl
      step as ⟨owner', ho'⟩
      replace ho' := ho' _ hsrc.symm
      replace hz : Resolved s owner' z := by unfold Resolved at hz ⊢; rw [ho', ← ho]; exact hz
      step with owner_slot_of_spec lent.source z owner' lender.slot hz as ⟨o, hO⟩
      rw [hsrc, ho'] at hO
      cases o with
      | Err e =>
        simp only [bind_ok, branch_err, from_residual_err]
        exact fail_spec (by rw [agrees_err_iff.1 hO]; rfl) nofun
      | Ok oi =>
        obtain ⟨n, hn, rfl⟩ := agrees_ok_iff.1 hO
        rw [hn]
        simp only [bind_ok, branch_ok, exc_ok_bind]
        step as ⟨record, hrec⟩
        step as ⟨b, hb⟩
        have hbs : record.source.map sourceOf = (s.recordAt borrower.slot.val).source := by
          rw [← hrec]; rfl
        rw [hbs] at hb
        rw [← hb]
        cases b
        case true =>
          simp only [ite_true]
          exact fail_spec (by rw [ite_eq_left (by simp)]; rfl) nofun
        simp only [Bool.false_eq_true, ite_false, Bool.false_or]
        by_cases h1 : borrower.slot = lender.slot
        · rw [ite_eq_left h1]
          exact fail_spec (by rw [ite_eq_left (by simp [h1])]; rfl) nofun
        by_cases h2 : borrower.slot = oi
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact fail_spec (by rw [ite_eq_left (by simp [h2])]; rfl) nofun
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          exact ⟨fun h => h1 (UScalar.eq_of_val_eq h), fun h => h2 (UScalar.eq_of_val_eq h)⟩)]
        step as ⟨before, hbefore⟩
        have hdepth := hbefore (refOf lender) _ hsrc.symm
        by_cases hge : before ≥ ledger.MAX_LOAN_DEPTH
        · rw [ite_eq_left hge]
          exact fail_spec (by
            rw [ite_eq_left (by rw [hdepth, MAX_LOAN_DEPTH]; scalar_tac)]; rfl) nofun
        · rw [ite_eq_right hge, ite_eq_right (by rw [hdepth, MAX_LOAN_DEPTH]; scalar_tac)]
          step as ⟨i, hi⟩
          step as ⟨c, hcls⟩
          step as ⟨l1, hw, hf⟩
          replace hcls := hcls (recordOf record) rfl rfl
          rw [← recordOf_effective, hlent] at hcls
          rw [← hdepth] at hi
          rw [recordOf_with_loan, hcls, hrec, Option.map_some, sourceOf, ho', hi] at hw
          simp only [Except.map, writes_ok_ok]
          exact ⟨⟨trivial, hw⟩, fun _ => hf⟩
    · simp only [c1, d1, bind_ok, branch_ok, branch_err, from_residual_err]
      exact fail_spec (by simp only [State.lend, c2, d2, exc_ok_bind, exc_error_bind,
        Except.map]) nofun
  · simp only [c1, bind_ok, branch_err, from_residual_err]
    exact fail_spec (by simp only [State.lend, c2, exc_error_bind, Except.map]) nofun

/-- `ledger::lend`: it stages the slot of the borrower alone. -/
theorem lend_spec : LedgerLend := by
  intro hU l t s buffer B lender borrower hs hB
  have ht := hs.table_eq
  unfold ledger.lend
  step with lent_owner_spec lender hs as ⟨owner, ho⟩
  step with resolve_thread_spec lender hs as ⟨x, hx⟩
  step with resolve_thread_spec borrower hs as ⟨y, hy⟩
  step with resolve_thread_spec owner hs as ⟨z, hz⟩
  step as ⟨wk, hk⟩
  step with staged_one hB ht hk hU as ⟨_, buffer', hw⟩
  step with lend_body_spec lender borrower owner x y z hs hx hy ho hz as ⟨r, l', hW, hF⟩
  exact ⟨hW, hw, hF⟩

/-! ## `withdraw` -/

/-- The body of `withdraw(borrower)`: `State.withdraw`, which writes the record
of the borrower when it has a source and otherwise nothing. -/
theorem withdraw_body_spec (borrower : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (hs : StateRepr l t s)
    (hx : Resolved s borrower x) :
    ledger.lending.withdraw l borrower x ⦃ r l' =>
      Writes (StateRepr · t ·) (withdrawalOf · = ·) (errorOf · = ·) l r l'
          ((s.withdraw (refOf borrower)).map Prod.swap) ∧
        (r = .Ok .Withdrawn → Frame [borrower.slot.val] l l') ∧ (r = .Ok .None → l' = l) ⦄ := by
  unfold ledger.lending.withdraw
  obtain ⟨h1, h2, hc⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok]
    simp only [State.withdraw, h2, exc_ok_bind, exc_pure]
    step as ⟨record, hrec⟩
    step as ⟨b, hb⟩
    have hsrc : record.source.map sourceOf = (s.recordAt borrower.slot.val).source := by
      rw [← hrec]; rfl
    rw [hsrc] at hb
    cases hS : (s.recordAt borrower.slot.val).source with
    | none =>
      rw [hS] at hb
      subst hb
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, spec_ok, uncurry'_eq,
        Except.map, Prod.swap, writes_ok_ok]
      exact ⟨⟨rfl, hs⟩, nofun, fun _ => trivial⟩
    | some src =>
      rw [hS] at hb
      subst hb
      simp only [Option.isSome_some, ite_true]
      step as ⟨l', hl', hf⟩
      simp only [Except.map, Prod.swap, writes_ok_ok]
      refine ⟨⟨rfl, ?_⟩, fun _ => hf, nofun⟩
      rw [← hrec]; exact hl'
  · simp only [h1, bind_ok, branch_err, from_residual_err]
    exact fail_spec (by simp only [State.withdraw, h2, exc_error_bind, Except.map]) ⟨nofun, nofun⟩

/-- `ledger::withdraw`: it stages the slot of the borrower, with or without a
source. -/
theorem withdraw_spec : LedgerWithdraw := by
  intro hU l t s buffer B borrower hs hB
  have ht := hs.table_eq
  unfold ledger.withdraw
  step with resolve_thread_spec borrower hs as ⟨x, hx⟩
  step as ⟨wk, hk⟩
  step with staged_one hB ht hk hU as ⟨_, buffer', hw⟩
  step with withdraw_body_spec borrower x hs hx as ⟨r, l', hW, hF, hN⟩
  exact ⟨hW, hw, hF, hN⟩

end Krepi.Proofs.BudgetLedger.Refinement.EntryLendingLemmas
