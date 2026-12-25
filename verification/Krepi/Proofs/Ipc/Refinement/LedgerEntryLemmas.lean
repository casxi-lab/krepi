module

public import Krepi.Spec.Ipc.Call
public import Krepi.Statements.Ipc.Ledger
public import Krepi.Proofs.Ipc.Refinement.LedgerAccountsLemmas
public import Krepi.Proofs.Ipc.Refinement.LedgerCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.StagedLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerValuesLemmas
import Krepi.Proofs.Ipc.Refinement.TryLemmas

/-!
# IPC: refinement of the entries of the ledger

An entry resolves its references, stages its keys and calls its body with the
results of the resolutions, which `Resolved` relates to the state:

- the resolutions (`resolve_slot_cases`: the slot of the reference or one
  error on both sides) and the keys;
- the entries, each after its body: `lend_spec`, `withdraw_spec`,
  `check_loan_depth_spec`, `charge_if_spec` and `available_spec`, the last two
  the statements `LedgerChargeIf` and `LedgerAvailable`;
- for the callers: the entries of the specification on another object table
  that resolves the same threads (`resolve_table`, `*_table`), and the
  room of the copies that `Frame` asks for (`frame_room`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable WriteSet)
open Krepi.Statements Krepi.Statements.Ipc.Ledger
open Krepi.Statements.Ipc.Objects (refOf tableOf keyOf WriteSetRepr)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
open Krepi.Proofs.BudgetLedger

namespace Krepi.Proofs.Ipc.Refinement.LedgerLemmas

/-! ## The equations that `simp` uses here -/

attribute [local simp] no_amounts_eq cleared_eq amountsOf_control amountsOf_interactive
  amountsOf_background classLedgerOf_spent classLedgerOf_stamp recordOf_cls recordOf_ceiling
  recordOf_holdings recordOf_spent recordOf_stamp recordOf_cpu recordOf_source recordOf_effective
  recordOf_pending branch_ok branch_err from_residual_err exc_ok_bind exc_error_bind exc_pure
  exc_throw refOf_pool_toNat refOf_slot_toNat refOf_generation

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-! ## The resolution of a thread -/

/-- The result `x` of `ObjectTable::resolve` on a reference `r` and the kind
thread, as an entry passes it to its body: `ObjectTable.resolve` of the table
of the state. -/
def Resolved (s : State) (r : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) : Prop :=
  Agrees (fun a A => Krepi.Statements.Ipc.Objects.slotOf a = A)
    Krepi.Statements.Ipc.Objects.errorOf x (s.table.resolve (refOf r) .thread)

/-- `ObjectTable::resolve` on the table of a state, for the kind thread. -/
theorem resolve_thread_spec (r : objects.ObjectRef) (hs : StateRepr l t s) :
    objects.table.ObjectTable.resolve t r .Thread ⦃ x => Resolved s r x ⦄ := by
  have h := resolve_spec t r .Thread
  rw [hs.table_eq] at h
  exact h

/-- `slot_of`, for every result of a resolution, those that `resolve` never
gives for the kind thread included: the slot of the reference on a success,
otherwise the error that `Error.ofResolve` gives. -/
theorem slot_of_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) :
    ledger.charging.slot_of x r ⦃ o =>
      match x, o with
      | .Ok _, .Ok i => i = r.slot
      | .Err e, .Err d =>
        errorOf d = Error.ofResolve (Krepi.Statements.Ipc.Objects.errorOf e)
      | _, _ => False ⦄ := by
  unfold ledger.charging.slot_of
  cases x with
  | Ok a => exact (spec_ok _).2 rfl
  | Err e => cases e <;> exact (spec_ok _).2 rfl

/-- `slot_of` on the result of `resolve` for the kind thread: `State.resolve`,
with the slot of the reference. -/
theorem slot_of_resolved_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) (h : Resolved s r x) :
    ledger.charging.slot_of x r ⦃ o =>
      Agrees (fun i n => i = r.slot ∧ i.val = n) errorOf o (s.resolve (refOf r)) ⦄ := by
  refine spec_mono (slot_of_spec x r) fun o ho => ?_
  cases x with
  | Ok a =>
    obtain ⟨A, hA, -⟩ := agrees_ok_iff.1 h
    cases o with
    | Ok i =>
      cases ho
      simp only [State.resolve, hA, agrees_ok_ok, refOf_slot_toNat, and_self]
    | Err d => exact ho.elim
  | Err e =>
    have he := agrees_err_iff.1 h
    cases o with
    | Ok i => exact ho.elim
    | Err d =>
      simp only [State.resolve, he, agrees_err_error]
      exact ho

/-- `resolve` followed by `slot_of`: `State.resolve`; a slot that resolves is
that of the reference, below the capacity and one of the 256 slots. -/
theorem resolve_slot_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) (hs : StateRepr l t s) (h : Resolved s r x) :
    ledger.charging.slot_of x r ⦃ o =>
      Agrees (fun i n => i.val = n) errorOf o (s.resolve (refOf r)) ∧
        ∀ i, o = .Ok i → i = r.slot ∧ i.val < (tableOf t).capacity .thread ∧ i.val < 256 ⦄ := by
  refine spec_mono (slot_of_resolved_spec x r h) fun o ho => ?_
  cases o with
  | Ok i =>
    obtain ⟨n, hn, hi, rfl⟩ := agrees_ok_iff.1 ho
    refine ⟨agrees_ok_iff.2 ⟨_, hn, rfl⟩, fun j hj => ?_⟩
    cases hj
    have hc := (resolve_ok hn).2.1
    rw [← hs.table_eq] at hc
    exact ⟨hi, hc, stateRepr_slot_lt hs hc⟩
  | Err e => exact ⟨agrees_err_iff.2 (agrees_err_iff.1 ho), fun _ hj => nomatch hj⟩

/-- The two cases of a check of a reference in a body: `slot_of` returns the
slot of the reference, below the capacity, and `State.resolve` its number, or
both give one error. -/
theorem resolve_slot_cases {x : core.result.Result objects.Slot objects.ObjectError}
    {r : objects.ObjectRef} (hs : StateRepr l t s) (h : Resolved s r x) :
    (ledger.charging.slot_of x r = ok (.Ok r.slot) ∧
        s.resolve (refOf r) = .ok r.slot.val ∧ r.slot.val < (tableOf t).capacity .thread) ∨
      ∃ e, ledger.charging.slot_of x r = ok (.Err e) ∧
        s.resolve (refOf r) = .error (errorOf e) := by
  obtain ⟨o, ho, ha, hb⟩ := spec_iff.1 (resolve_slot_spec x r hs h)
  cases o with
  | Ok i =>
    obtain ⟨rfl, hc, -⟩ := hb i rfl
    obtain ⟨n, hn, rfl⟩ := agrees_ok_iff.1 ha
    exact .inl ⟨ho, hn, hc⟩
  | Err e => exact .inr ⟨e, ho, agrees_err_iff.1 ha⟩

/-! ## The keys of the items -/

/-- `slot_key`: the key of the slot of the reference. -/
@[step] theorem slot_key_spec (thread : objects.ObjectRef) :
    ledger.copies.slot_key thread ⦃ wk => keyOf wk = itemKey (.slot thread.slot.val) ⦄ := by
  unfold ledger.copies.slot_key
  exact (spec_ok _).2 rfl

/-- `class_key`: the key of the class ledger of the class. -/
@[step] theorem class_key_spec (k : ledger.Class) :
    ledger.copies.class_key k ⦃ wk => keyOf wk = itemKey (.classLedger (classOf k)) ⦄ := by
  unfold ledger.copies.class_key
  have hk : ledger.copies.KEYS.val = 0x4c45_4447_4552_0000 := by unfold ledger.copies.KEYS; rfl
  step with level_spec k as ⟨i, hi, _⟩
  have hl : (classOf k).level < 3 := by cases k <;> decide
  step*
  simp only [keyOf, itemKey]
  rw [i2_post, hk, i1_post, U8.cast_U64_val_eq, hi]

/-- A body that fails returns the ledger as it was: `Writes` for a
specification that fails with the same error, and whatever else the statement
says of a failure. -/
theorem fail_spec {α β : Type} {rel : α → β → Prop} {e : ledger.LedgerError}
    {E : Except Krepi.Spec.BudgetLedger.Error (State × β)}
    {P : core.result.Result α ledger.LedgerError → ledger.Ledger → Prop}
    (h : E = .error (errorOf e)) (hP : P (.Err e) l) :
    (ok (core.result.Result.Err e, l) :
        Result (core.result.Result α ledger.LedgerError × ledger.Ledger)) ⦃ r l' =>
      Writes (StateRepr · t ·) rel (errorOf · = ·) l r l' E ∧ P r l' ⦄ := by
  subst h
  exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, hP⟩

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

/-- `ledger::lend`: it stages the slot of the borrower alone, on an error as
well. -/
theorem lend_spec (hU : Usize64) {buffer : objects.WriteSet} {B : WriteSet}
    (lender borrower : objects.ObjectRef) (hs : StateRepr l t s) (hB : WriteSetRepr buffer B) :
    ledger.lend l t buffer lender borrower ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.lend (refOf lender) (refOf borrower)).map (·, ())) ∧
        Staged buffer buffer' B s.table [itemKey (.slot borrower.slot.val)] ∧
        (r = .Ok () → Frame [borrower.slot.val] l l') ⦄ := by
  unfold ledger.lend
  step with lent_owner_spec lender hs as ⟨owner, ho⟩
  step with resolve_thread_spec lender hs as ⟨x, hx⟩
  step with resolve_thread_spec borrower hs as ⟨y, hy⟩
  step with resolve_thread_spec owner hs as ⟨z, hz⟩
  step as ⟨wk, hk⟩
  step with stage_staged_spec hB hs.table_eq hk hU as ⟨_, buffer', hw⟩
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

/-- `ledger::withdraw`: it stages the slot of the borrower, on an error and
without a source as well. -/
theorem withdraw_spec (hU : Usize64) {buffer : objects.WriteSet} {B : WriteSet}
    (borrower : objects.ObjectRef) (hs : StateRepr l t s) (hB : WriteSetRepr buffer B) :
    ledger.withdraw l t buffer borrower ⦃ r l' buffer' =>
      Writes (StateRepr · t ·) (withdrawalOf · = ·) (errorOf · = ·) l r l'
          ((s.withdraw (refOf borrower)).map Prod.swap) ∧
        Staged buffer buffer' B s.table [itemKey (.slot borrower.slot.val)] ∧
        (r = .Ok .Withdrawn → Frame [borrower.slot.val] l l') ∧ (r = .Ok .None → l' = l) ⦄ := by
  unfold ledger.withdraw
  step with resolve_thread_spec borrower hs as ⟨x, hx⟩
  step as ⟨wk, hk⟩
  step with stage_staged_spec hB hs.table_eq hk hU as ⟨_, buffer', hw⟩
  step with withdraw_body_spec borrower x hs hx as ⟨r, l', hW, hF, hN⟩
  exact ⟨hW, hw, hF, hN⟩

/-! ## `check_loan_depth` -/

/-- The body of `check_loan_depth(lender)`: the error of the resolution, or
`LoanDepth` when the loan that the lender would make is too deep. -/
theorem check_loan_depth_body_spec (lender : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (hs : StateRepr l t s)
    (hx : Resolved s lender x) :
    ledger.lending.check_loan_depth l lender x ⦃ r => Agrees (fun _ _ => True) errorOf r
      ((s.resolve (refOf lender)).bind fun i =>
        if MAX_LOAN_DEPTH < (lentContext (refOf lender) (s.recordAt i)).2 then .error .loanDepth
        else .ok ()) ⦄ := by
  unfold ledger.lending.check_loan_depth
  obtain ⟨h1, h2, -⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, h2, bind_ok, branch_ok, Except.bind]
    step as ⟨record, hrec⟩
    step as ⟨n, hn⟩
    have hd := hn (refOf lender) (s.recordAt lender.slot.val) (by rw [← hrec]; rfl)
    have hM := max_loan_depth_val
    rw [hd]
    split
    · rw [ite_eq_right (by scalar_tac)]
      exact (spec_ok _).2 trivial
    · rw [ite_eq_left (by scalar_tac)]
      exact (spec_ok _).2 rfl
  · simp only [h1, h2, bind_ok, branch_err, from_residual_err, Except.bind, spec_ok,
      agrees_err_error]

/-- `ledger::check_loan_depth`, which writes nothing. -/
theorem check_loan_depth_spec (lender : objects.ObjectRef) (hs : StateRepr l t s) :
    ledger.check_loan_depth l t lender ⦃ r => Agrees (fun _ _ => True) errorOf r
      ((s.resolve (refOf lender)).bind fun i =>
        if MAX_LOAN_DEPTH < (lentContext (refOf lender) (s.recordAt i)).2 then .error .loanDepth
        else .ok ()) ⦄ := by
  unfold ledger.check_loan_depth
  step with resolve_thread_spec lender hs as ⟨x, hx⟩
  exact check_loan_depth_body_spec lender x hs hx

/-! ## `charge_if` -/

/-- The body of `charge`: on resolutions of the thread and of the owner that
stand for those of the state, it gives the state of `State.charge`, or its
error with the ledger unchanged. -/
theorem charge_body_spec (thread owner : objects.ObjectRef)
    (x y : core.result.Result objects.Slot objects.ObjectError) (since now : U64)
    (hs : StateRepr l t s) (hx : Resolved s thread x) (hy : Resolved s owner y)
    (hP : 1 ≤ s.ledger.P) (hn : since.val ≤ now.val)
    (ho : (s.recordAt owner.slot.val).spent.toNat ≤ since.val - s.ledger.E)
    (hc : (s.ledger.classes.get (s.recordAt owner.slot.val).cls).spent.toNat ≤
      since.val - s.ledger.E)
    (hu : (s.recordAt thread.slot.val).cpu.toNat ≤ since.val - s.ledger.E) :
    ledger.charging.charge l thread x owner y since now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.charge (refOf thread) (refOf owner) (word64 since) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [owner.slot.val, thread.slot.val] l l') ⦄ := by
  unfold ledger.charging.charge
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · obtain ⟨h3, h4, hj⟩ | ⟨e, h3, h4⟩ := resolve_slot_cases hs hy
    · simp only [h1, h3, bind_ok, branch_ok]
      simp only [State.charge, h2, h4, exc_ok_bind, exc_pure, word64_toNat]
      step with period_of_spec l as ⟨p, hp⟩
      rw [hs.ledger_eq] at hp
      step as ⟨record, hrec⟩
      have hk : classOf record.class = (s.recordAt owner.slot.val).cls := by rw [← hrec]; rfl
      rw [← hrec] at ho
      step as ⟨r2, hr2⟩
      step as ⟨l1, hl1, hf1⟩
      step as ⟨cl, hcl⟩
      replace hcl : classLedgerOf cl = s.ledger.classes.get (classOf record.class) := hcl
      rw [← hk, ← hcl] at hc
      step as ⟨charged, hch⟩
      step as ⟨l2, hl2, hf2⟩
      replace hl2 : StateRepr l2 t (chargeOwner s owner.slot.val since.val now.val) := by
        rw [hr2, hch, hcl, hk, hrec] at hl2
        exact hl2
      step as ⟨ran, hran⟩
      have hcpu : ran.cpu.val ≤ since.val := by
        have h : (recordOf ran).cpu.toNat ≤ since.val := by
          rw [hran, chargeOwner_cpu]; exact hu.trans (Nat.sub_le _ _)
        rwa [recordOf_cpu, word64_toNat] at h
      step as ⟨i, hiv⟩
      step as ⟨i1, hi1⟩
      step as ⟨l3, hl3, hf3⟩
      simp only [Except.map, writes_ok_ok]
      refine ⟨⟨trivial, ?_⟩, fun _ => frame_two (frame_skip hf1 hf2) hf3⟩
      have hsum : i1.val = (recordOf ran).cpu.toNat + (now.val - since.val) := by
        rw [recordOf_cpu, word64_toNat, hi1, hiv]
      rw [recordOf_with_cpu, word64_of_val hsum, hran] at hl3
      exact hl3
    · simp only [h1, h3, bind_ok, branch_ok, branch_err, from_residual_err, State.charge, h2, h4,
        exc_ok_bind, exc_error_bind, Except.map, spec_ok, uncurry'_eq, writes_err_error]
      exact ⟨⟨trivial, trivial⟩, nofun⟩
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.charge, h2, exc_error_bind,
      Except.map, spec_ok, uncurry'_eq, writes_err_error]
    exact ⟨⟨trivial, trivial⟩, nofun⟩

/-- `references(charge)`: those of the thread and the owner of the charge, and
without one the reference of no object twice. -/
theorem references_eq (run : Option ledger.Charge) :
    ledger.charging.references run = ok (match run with
      | none => (⟨0#u64, 0#u32, 0#u64⟩, ⟨0#u64, 0#u32, 0#u64⟩)
      | some c => (c.thread, c.owner)) := by
  cases run <;> rfl

/-- `keys(charge, key)`: those of the three items of the charge, and without
one the key three times. -/
theorem keys_spec (run : Option ledger.Charge) (key : objects.WriteKey) (hs : StateRepr l t s) :
    ledger.charging.keys l run key ⦃ ks => ks.val.map keyOf = match run with
      | none => [keyOf key, keyOf key, keyOf key]
      | some c => List.map itemKey [.slot c.owner.slot.val,
          .classLedger (s.recordAt c.owner.slot.val).cls, .slot c.thread.slot.val] ⦄ := by
  unfold ledger.charging.keys
  cases run with
  | none => exact (spec_ok _).2 rfl
  | some c =>
    simp only
    step as ⟨wk, hwk⟩
    step with class_of_repr_spec c.owner hs as ⟨k, hk⟩
    step as ⟨wk1, hwk1⟩
    step as ⟨wk2, hwk2⟩
    change [keyOf wk, keyOf wk1, keyOf wk2] = _
    rw [hwk, hwk1, hwk2, hk]
    rfl

/-- The body of `charge_if`: without a charge it does nothing. -/
theorem charge_if_body_spec (run : Option ledger.Charge)
    (x y : core.result.Result objects.Slot objects.ObjectError) (now : U64)
    (hs : StateRepr l t s)
    (h : ∀ c, run = some c → (Resolved s c.thread x ∧ Resolved s c.owner y) ∧
      1 ≤ s.ledger.P ∧ c.since.val ≤ now.val ∧
      (s.recordAt c.owner.slot.val).spent.toNat ≤ c.since.val - s.ledger.E ∧
      (s.ledger.classes.get (s.recordAt c.owner.slot.val).cls).spent.toNat ≤
        c.since.val - s.ledger.E ∧
      (s.recordAt c.thread.slot.val).cpu.toNat ≤ c.since.val - s.ledger.E) :
    ledger.charging.charge_if l run x y now ⦃ r l' =>
      match run with
      | none => r = .Ok () ∧ l' = l
      | some c =>
        Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
            ((s.charge (refOf c.thread) (refOf c.owner) (word64 c.since) (word64 now)).map
              (·, ())) ∧
          (r = .Ok () → Frame [c.owner.slot.val, c.thread.slot.val] l l') ⦄ := by
  unfold ledger.charging.charge_if
  cases run with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some c =>
    obtain ⟨⟨hx, hy⟩, hP, hn, ho, hc, hu⟩ := h c rfl
    exact charge_body_spec c.thread c.owner x y c.since now hs hx hy hP hn ho hc hu

/-- The key at a place of the keys of a charge. -/
theorem index_key {ks : Array objects.WriteKey 3#usize} {K : List Krepi.Spec.Objects.Key}
    (h : ks.val.map keyOf = K) (i : Usize) {k : Krepi.Spec.Objects.Key}
    (hi : K[i.val]? = some k) : Array.index_usize ks i ⦃ wk => keyOf wk = k ⦄ := by
  rw [← h, List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  have hl := (List.getElem?_eq_some_iff.1 hx).1
  step as ⟨wk, hwk⟩
  rw [hwk, ← (List.getElem?_eq_some_iff.1 hx).2]

/-- `ledger::charge_if` refines `State.charge` for a charge, with its three
stagings, and stages the key alone without one. -/
theorem charge_if_spec : Krepi.Statements.Ipc.LedgerChargeIf := by
  intro hU l t s buffer B run key now hs hB h
  have ht := hs.table_eq
  obtain ⟨th, ow, hr, hc⟩ : ∃ th ow, ledger.charging.references run = ok (th, ow) ∧
      ∀ c, run = some c → c.thread = th ∧ c.owner = ow := by
    rw [references_eq]
    cases run with
    | none => exact ⟨_, _, rfl, nofun⟩
    | some c => exact ⟨_, _, rfl, fun _ e => by cases e; exact ⟨rfl, rfl⟩⟩
  unfold ledger.charge_if
  simp only [hr, bind_ok, uncurry_apply_pair]
  step with resolve_thread_spec th hs as ⟨x, hx⟩
  step with resolve_thread_spec ow hs as ⟨y, hy⟩
  step with keys_spec run key hs as ⟨ks, hks⟩
  obtain ⟨k1, k2, k3, hK⟩ : ∃ k1 k2 k3, ks.val.map keyOf = [k1, k2, k3] := by
    rw [hks]; cases run <;> exact ⟨_, _, _, rfl⟩
  step with index_key hK 0#usize (k := k1) rfl as ⟨wk, hwk⟩
  step with stage_staged_spec hB ht hwk hU as ⟨_, b1, hb1⟩
  step with index_key hK 1#usize (k := k2) rfl as ⟨wk1, hwk1⟩
  step with stage_next_spec hB hb1 ht hwk1 hU as ⟨_, b2, hb2⟩
  step with index_key hK 2#usize (k := k3) rfl as ⟨wk2, hwk2⟩
  step with stage_next_spec hB hb2 ht hwk2 hU as ⟨_, b3, hb3⟩
  replace hb3 : Staged buffer b3 B s.table (ks.val.map keyOf) := hK ▸ hb3
  rw [hks] at hb3
  step with charge_if_body_spec run x y now hs (fun c e => ⟨by
    rw [(hc c e).1, (hc c e).2]; exact ⟨hx, hy⟩, h c e⟩) as ⟨r, l', hW⟩
  cases run with
  | none => exact ⟨hW.1, hW.2, by rw [← stageEach_again]; exact hb3.1, hb3.2⟩
  | some c => exact ⟨hW.1, hb3, hW.2⟩

/-! ## `available` -/

/-- The body of `available`: the owner of the context of the thread, the
smaller of the two remaining credits, the end of the period and the effective
class, or the error of the resolution. -/
theorem available_body_spec (thread : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (now : U64) (hs : StateRepr l t s)
    (hx : Resolved s thread x) (hP : 1 ≤ s.ledger.P) (hP' : s.ledger.P < 2 ^ 62)
    (hE : s.ledger.E ≤ now.val) (hn : now.val < 2 ^ 63) :
    ledger.charging.available l thread x now ⦃ r =>
      Agrees (availableOf · = ·) errorOf r (s.available (refOf thread) (word64 now)) ⦄ := by
  unfold ledger.charging.available
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok]
    simp only [State.available, h2, exc_ok_bind, exc_pure, word64_toNat]
    step as ⟨record, hrec⟩
    step as ⟨owner, howner⟩
    have ho := howner (recordOf record) rfl
    have hslot : (contextOwner (refOf thread) (recordOf record)).slot.toNat = owner.slot.val := by
      rw [← ho]; exact word32_toNat _
    step with period_of_spec l as ⟨p, hp⟩
    rw [hs.ledger_eq] at hp
    step as ⟨r1, hr1⟩
    step as ⟨context, hcontext⟩
    step as ⟨cl, hcl⟩
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    step as ⟨q, hq⟩
    step as ⟨m', hm'⟩
    step as ⟨credit, hcredit⟩
    step as ⟨last, hlast⟩
    simp only [agrees_ok_ok]
    rw [← hrec, hslot, ← hr1, ← hcontext, recordOf_cls, ← hcl, ← hc, recordOf_remaining,
      classRemaining_classLedgerOf, ← hb, ← hm, ← hq, ← hm', ← hcredit, ← hlast, ← ho]
    rfl
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.available, h2, exc_error_bind,
      spec_ok, agrees_err_error]

/-- `ledger::available` refines `State.available`. -/
theorem available_spec : Krepi.Statements.Ipc.LedgerAvailable := by
  intro _ l t s thread now hs hP hP' hE hn
  unfold ledger.available
  step with resolve_thread_spec thread hs as ⟨x, hx⟩
  exact available_body_spec thread x now hs hx hP hP' hE hn

/-! ## Another object table

The code resolves on its object table, which the write set in progress has not
changed, and the specification of `ipc` on the table that the write set leaves. -/

/-- The error of a resolution depends on the table by the first pool number
alone. -/
theorem resolve_error_eq {a b : ObjectTable} {r : Krepi.Spec.Objects.ObjectRef}
    {k : Krepi.Spec.Objects.Kind} {e e' : Krepi.Spec.Objects.ObjectError}
    (hf : a.first = b.first) (h : a.resolve r k = .error e) (h' : b.resolve r k = .error e') :
    e = e' := by
  unfold ObjectTable.resolve ObjectTable.numberNat at h h'
  rw [hf] at h
  cases hk : k.pool? with
  | none => rw [hk] at h h'; cases h; cases h'; rfl
  | some p =>
    simp only [hk] at h h'
    by_cases hp : b.first.toNat + p.offset ≠ r.pool.toNat
    · rw [ite_eq_left hp] at h h'
      cases h; cases h'; rfl
    · rw [ite_eq_right hp] at h h'
      have : e = .staleReference := by
        split at h
        · split at h <;> cases h; rfl
        · cases h; rfl
      subst this
      split at h'
      · split at h' <;> cases h'; rfl
      · cases h'; rfl

section Table

variable {S : State} {a : ObjectTable} (x y : Krepi.Spec.Objects.ObjectRef) (since now : UInt64)

/-- Two tables with one first pool number on which the same threads resolve. -/
theorem resolve_table (hf : a.first = S.table.first) (r : Krepi.Spec.Objects.ObjectRef)
    (h : Krepi.Spec.Ipc.isOk (a.resolve r .thread) =
      Krepi.Spec.Ipc.isOk (S.table.resolve r .thread)) :
    ({ S with table := a } : State).resolve r = S.resolve r := by
  unfold State.resolve
  change (match a.resolve r .thread with | .ok _ => _ | .error e => _) = _
  cases h1 : a.resolve r .thread <;> cases h2 : S.table.resolve r .thread
  · rw [resolve_error_eq hf h1 h2]
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h
  · rfl

variable (h : ∀ r, ({ S with table := a } : State).resolve r = S.resolve r)
include h

theorem lend_table : ({ S with table := a } : State).lend x y =
    (S.lend x y).map ({ · with table := a }) := by
  cases h1 : S.resolve x with
  | error e => simp only [State.lend, h, h1, exc_error_bind, Except.map]
  | ok i =>
    cases h2 : S.resolve y with
    | error e => simp only [State.lend, h, h1, h2, exc_ok_bind, exc_error_bind, Except.map]
    | ok j =>
      rw [lend_eq ((h x).trans h1) ((h y).trans h2), lend_eq h1 h2, h]
      simp only [show ∀ n, ({ S with table := a } : State).recordAt n = S.recordAt n from
        fun _ => rfl]
      cases (if (S.recordAt i).source.isSome then S.resolve (lentContext x (S.recordAt i)).1
        else .ok i) with
      | error e => rfl
      | ok o =>
        simp only [exc_ok_bind]
        by_cases hb : ((S.recordAt j).source.isSome || j == i || j == o) = true
        · rw [ite_eq_left hb, ite_eq_left hb]; rfl
        rw [ite_eq_right hb, ite_eq_right hb]
        by_cases hd : MAX_LOAN_DEPTH < (lentContext x (S.recordAt i)).2
        · rw [ite_eq_left hd, ite_eq_left hd]; rfl
        · rw [ite_eq_right hd, ite_eq_right hd]; rfl

theorem withdraw_table : ({ S with table := a } : State).withdraw x =
    (S.withdraw x).map fun p => (p.1, { p.2 with table := a }) := by
  unfold State.withdraw
  rw [h]
  cases S.resolve x with
  | error e => rfl
  | ok i =>
    simp only [exc_ok_bind]
    change (match (S.recordAt i).source with | none => _ | some _ => _) = _
    cases (S.recordAt i).source <;> rfl

theorem charge_table : ({ S with table := a } : State).charge x y since now =
    (S.charge x y since now).map ({ · with table := a }) := by
  unfold State.charge
  rw [h, h]
  cases S.resolve x with
  | error e => rfl
  | ok i => cases S.resolve y <;> rfl

theorem available_table : ({ S with table := a } : State).available x now = S.available x now := by
  unfold State.available
  rw [h]
  cases S.resolve x <;> rfl

end Table

/-! ## The room of the copies -/

/-- The copies have room for the records of `slots` when `K`, of at most 64
keys, holds the key of every slot of a copy and of `slots`: the premise of the
last part of `Frame`. -/
theorem frame_room {c : ledger.Copies} {slots : List Nat} {K : List Krepi.Spec.Objects.Key}
    (h : Shaped c) (hc : ∀ i, atOf c i ≠ 0 → .slot .thread i ∈ K)
    (hs : ∀ i ∈ slots, .slot .thread i ∈ K) (hK : K.length ≤ 64) :
    c.len.val + (slots.filter (atOf c · = 0)).eraseDups.length ≤ 64 := by
  have h1 : ∀ i ∈ (List.range c.len.val).map (slotOf c), atOf c i ≠ 0 := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [h.2.1 j (List.mem_range.1 hj)]
    exact Nat.succ_ne_zero j
  have h2 : ∀ i ∈ (slots.filter (atOf c · = 0)).eraseDups, i ∈ slots ∧ atOf c i = 0 :=
    fun i hi => by simpa using List.mem_eraseDups.1 hi
  have hn : ((List.range c.len.val).map (slotOf c) ++
      (slots.filter (atOf c · = 0)).eraseDups).Nodup := by
    refine List.nodup_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp_of_mem
      fun {i j} hi hj hij he => hij ?_), nodup_eraseDups _, fun i hi j hj he =>
        h1 i hi (he ▸ (h2 j hj).2)⟩
    have e1 := h.2.1 i (List.mem_range.1 hi)
    have e2 := h.2.1 j (List.mem_range.1 hj)
    rw [he] at e1
    omega
  have hm : (((List.range c.len.val).map (slotOf c) ++
      (slots.filter (atOf c · = 0)).eraseDups).map (Krepi.Spec.Objects.Key.slot .thread)).Nodup :=
    List.pairwise_map.2 (hn.imp fun {i j} hij he => hij (by cases he; rfl))
  have hl := hm.length_le_of_subset (l₂ := K) fun k hk => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    exact (List.mem_append.1 hi).elim (fun hi => hc i (h1 i hi)) fun hi => hs i (h2 i hi).1
  simp only [List.length_map, List.length_append, List.length_range] at hl
  exact hl.trans hK

end Krepi.Proofs.Ipc.Refinement.LedgerLemmas
