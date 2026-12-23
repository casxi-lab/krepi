module

public import Krepi.Statements.BudgetLedger.Admission
public import Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas
public import Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the bodies and the entries of an admission

The triples of `admit` and `release`, the entries, and of the functions of
the module `admission` that they call with the results of the resolutions:

- `fail_spec`: a body that fails, with the ledger as it was, for every entry
  of the ledger;
- `admit_root_spec` (`State.admitRoot`), `admit_thread_spec` (`State.admit`)
  and `admit_body_spec`, which chooses between them;
- `release_body_spec` (`State.release`);
- `admit_spec` and `release_spec`, the statements `LedgerAdmit` and
  `LedgerRelease`: the resolutions, the two stagings and the body.

A body reads the records that it uses before it writes one of them, and writes
the slot of the creator or the owner before that of the child. Nothing here takes the two
slots to be different: the second write replaces the first when they are one,
in the code as in the specification, and `Frame` counts the slot once.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger
open Krepi.Statements Krepi.Statements.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas
open Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas

namespace Krepi.Proofs.BudgetLedger.Refinement.EntryAdmissionLemmas

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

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

/-! ## `admit` -/

/-- `admit_root(root, now)`: `State.admitRoot`. -/
theorem admit_root_spec (root : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (now : U64)
    (hs : StateRepr l t s) (hP : 1 ≤ s.ledger.P) (hx : Resolved s root x) :
    ledger.admission.admit_root l root x now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.admitRoot (refOf root) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [root.slot.val] l l') ⦄ := by
  have hl := hs.ledger_eq
  have hroot : l.copies.root = s.ledger.rootAdmitted := by rw [← hl]; rfl
  have hun : amountsOf l.copies.unallocated = s.ledger.unallocated := by rw [← hl]; rfl
  unfold ledger.admission.admit_root
  obtain ⟨h1, h2, hc⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok, hroot]
    cases hr : s.ledger.rootAdmitted
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨p, hp⟩
      rw [hl] at hp
      step as ⟨record, hrec⟩
      step as ⟨l1, hw, hf⟩
      rw [hrec, hun] at hw
      simp only [State.admitRoot, h2, exc_ok_bind, hr, Bool.false_eq_true, ite_false, exc_pure,
        Except.map, writes_ok_ok, word64_toNat]
      exact ⟨⟨trivial, stateRepr_rootAdmitted hw⟩, fun _ => frame_skip hf (frame_rootAdmitted l1)⟩
    · simp only [ite_true]
      exact fail_spec (by simp only [State.admitRoot, h2, exc_ok_bind, hr, ite_true, exc_throw,
        exc_error_bind, Except.map, errorOf]) nofun
  · simp only [h1, bind_ok, branch_err, from_residual_err]
    exact fail_spec (by simp only [State.admitRoot, h2, exc_error_bind, Except.map]) nofun

/-- `admit_thread(creator, child, class, amounts, ceiling, now)`:
`State.admit`. The third check reads the record of the creator as it is, before
it is brought up to date, which leaves its holdings. -/
theorem admit_thread_spec (creator child : objects.ObjectRef)
    (x y : core.result.Result objects.Slot objects.ObjectError) (k : ledger.Class)
    (a : ledger.Amounts) (ceiling : ledger.Class) (now : U64)
    (hs : StateRepr l t s) (hP : 1 ≤ s.ledger.P) (hx : Resolved s creator x)
    (hy : Resolved s child y) :
    ledger.admission.admit_thread l creator x child y k a ceiling now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.admit (refOf creator) (refOf child) (classOf k) (amountsOf a) (classOf ceiling)
            (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [creator.slot.val, child.slot.val] l l') ⦄ := by
  have hl := hs.ledger_eq
  unfold ledger.admission.admit_thread
  step as ⟨b, hb⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact fail_spec (by simp only [State.admit, ← hb, Bool.not_false, ite_true, exc_throw,
      exc_error_bind, Except.map, errorOf]) nofun
  simp only [ite_true]
  obtain ⟨c1, c2, hc⟩ | ⟨e, c1, c2⟩ := resolve_slot_cases hs hx
  · obtain ⟨d1, d2, hd⟩ | ⟨e, d1, d2⟩ := resolve_slot_cases hs hy
    · simp only [c1, d1, bind_ok, branch_ok]
      step as ⟨record, hrec⟩
      step as ⟨b, hh⟩
      replace hh := hh (recordOf record) rfl
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [hrec] at hh
        exact fail_spec (by simp only [State.admit, ← hb, ← hh, c2, d2, exc_ok_bind, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_true, ite_false, exc_throw, exc_error_bind,
          Except.map, errorOf]) nofun
      · simp only [ite_true]
        step as ⟨p, hp⟩
        rw [hl] at hp
        step as ⟨current, hcur⟩
        step with carve_spec _ a (recordOf current) rfl
          (by rw [hcur, amountsHeld_upToDate]; exact hh.symm) as ⟨h, hcarve⟩
        step as ⟨l1, hw1, hf1⟩
        step as ⟨r2, hr2⟩
        step as ⟨l2, hw2, hf2⟩
        rw [hr2, recordOf_with_holdings, hcarve, hcur, hrec] at hw2
        rw [hrec] at hh
        simp only [State.admit, ← hb, ← hh, c2, d2, exc_ok_bind, Bool.not_true, Bool.false_eq_true,
          ite_false, exc_pure, Except.map, writes_ok_ok, word64_toNat]
        exact ⟨⟨trivial, hw2⟩, fun _ => frame_two hf1 hf2⟩
    · simp only [c1, d1, bind_ok, branch_ok, branch_err, from_residual_err]
      exact fail_spec (by simp only [State.admit, ← hb, c2, d2, exc_ok_bind, exc_error_bind,
        Bool.not_true, Bool.false_eq_true, ite_false, Except.map]) nofun
  · simp only [c1, bind_ok, branch_err, from_residual_err]
    exact fail_spec (by simp only [State.admit, ← hb, c2, exc_error_bind, Bool.not_true,
      Bool.false_eq_true, ite_false, Except.map]) nofun

/-- The body of `admit`: the admission of the root for the kernel domain, and
the admission of a thread for a creator. -/
theorem admit_body_spec (admitter : ledger.Admitter) (child : objects.ObjectRef)
    (x y : core.result.Result objects.Slot objects.ObjectError) (k : ledger.Class)
    (a : ledger.Amounts) (ceiling : ledger.Class) (now : U64)
    (hs : StateRepr l t s) (hP : 1 ≤ s.ledger.P) (hx : Resolved s (creatorRef admitter child) x)
    (hy : Resolved s child y) :
    ledger.admission.admit l admitter x child y k a ceiling now ⦃ r l' =>
      match admitter with
      | .Kernel =>
        Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
            ((s.admitRoot (refOf child) (word64 now)).map (·, ())) ∧
          (r = .Ok () → Frame [child.slot.val] l l')
      | .Creator creator =>
        Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
            ((s.admit (refOf creator) (refOf child) (classOf k) (amountsOf a) (classOf ceiling)
              (word64 now)).map (·, ())) ∧
          (r = .Ok () → Frame [creator.slot.val, child.slot.val] l l') ⦄ := by
  unfold ledger.admission.admit
  cases admitter with
  | Kernel => exact admit_root_spec child y now hs hP hy
  | Creator creator => exact admit_thread_spec creator child x y k a ceiling now hs hP hx hy

/-- `ledger::admit`: the kernel domain stages the unallocated holdings, and a
creator its slot, before the slot of the child. -/
theorem admit_spec : LedgerAdmit := by
  intro hU l t s buffer B admitter child k a ceiling now hs hB hP
  have ht := hs.table_eq
  unfold ledger.admit
  step as ⟨creator, hcr⟩
  step with resolve_thread_spec creator hs as ⟨x, hx⟩
  rw [hcr] at hx
  step with resolve_thread_spec child hs as ⟨y, hy⟩
  step as ⟨wk1, hk1⟩
  step with staged_one hB ht hk1 hU as ⟨_, buffer1, hw1⟩
  step as ⟨wk2, hk2⟩
  step with staged_two hB hw1 ht hk2 hU as ⟨_, buffer2, hw2⟩
  step with admit_body_spec admitter child x y k a ceiling now hs hP hx hy as ⟨r, l', h⟩
  cases admitter <;> exact ⟨h.1, hw2, h.2⟩

/-! ## `release` -/

/-- The body of `release(owner, child, now)`: `State.release`. The holdings of
the child are those of its record before the write of the owner's. -/
theorem release_body_spec (owner child : objects.ObjectRef)
    (x y : core.result.Result objects.Slot objects.ObjectError) (now : U64)
    (hs : StateRepr l t s) (hP : 1 ≤ s.ledger.P) (hx : Resolved s owner x)
    (hy : Resolved s child y) :
    ledger.admission.release l owner x child y now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.release (refOf owner) (refOf child) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [owner.slot.val, child.slot.val] l l') ⦄ := by
  have hl := hs.ledger_eq
  unfold ledger.admission.release
  obtain ⟨c1, c2, hc⟩ | ⟨e, c1, c2⟩ := resolve_slot_cases hs hx
  · obtain ⟨d1, d2, hd⟩ | ⟨e, d1, d2⟩ := resolve_slot_cases hs hy
    · simp only [c1, d1, bind_ok, branch_ok]
      step as ⟨released, hrel⟩
      step as ⟨b, hb⟩
      have hsrc : released.source.map sourceOf = (s.recordAt child.slot.val).source := by
        rw [← hrel]; rfl
      rw [hsrc] at hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨p, hp⟩
        rw [hl] at hp
        step as ⟨record, hrec⟩
        step as ⟨current, hcur⟩
        step as ⟨h, hrest⟩
        replace hrest := hrest (recordOf current) (recordOf released) rfl rfl
        step as ⟨l1, hw1, hf1⟩
        step as ⟨l2, hw2, hf2⟩
        rw [cleared_eq, recordOf_with_holdings, hrest, hcur, hrec, hrel] at hw2
        simp only [State.release, c2, d2, exc_ok_bind, ← hb, Bool.false_eq_true, ite_false,
          exc_pure, Except.map, writes_ok_ok, word64_toNat]
        exact ⟨⟨trivial, hw2⟩, fun _ => frame_two hf1 hf2⟩
      · simp only [ite_true]
        exact fail_spec (by simp only [State.release, c2, d2, exc_ok_bind, ← hb, ite_true,
          exc_throw, exc_error_bind, Except.map, errorOf]) nofun
    · simp only [c1, d1, bind_ok, branch_ok, branch_err, from_residual_err]
      exact fail_spec (by simp only [State.release, c2, d2, exc_ok_bind, exc_error_bind,
        Except.map]) nofun
  · simp only [c1, bind_ok, branch_err, from_residual_err]
    exact fail_spec (by simp only [State.release, c2, exc_error_bind, Except.map]) nofun

/-- `ledger::release`: it stages the slot of the owner and then that of the
child. -/
theorem release_spec : LedgerRelease := by
  intro hU l t s buffer B owner child now hs hB hP
  have ht := hs.table_eq
  unfold ledger.release
  step with resolve_thread_spec owner hs as ⟨x, hx⟩
  step with resolve_thread_spec child hs as ⟨y, hy⟩
  step as ⟨wk1, hk1⟩
  step with staged_one hB ht hk1 hU as ⟨_, buffer1, hw1⟩
  step as ⟨wk2, hk2⟩
  step with staged_two hB hw1 ht hk2 hU as ⟨_, buffer2, hw2⟩
  step with release_body_spec owner child x y now hs hP hx hy as ⟨r, l', hW, hF⟩
  exact ⟨hW, hw2, hF⟩

end Krepi.Proofs.BudgetLedger.Refinement.EntryAdmissionLemmas
