module

public import Krepi.Statements.Capabilities.Deletion
public import Krepi.Proofs.Capabilities.Refinement.RemovalLemmas
public import Krepi.Proofs.Capabilities.Refinement.RevocationPlanLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.TeardownLemmas
import Krepi.Proofs.Capabilities.Refinement.LookupLemmas
import Krepi.Proofs.Capabilities.Refinement.PlanSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.TeardownSpecLemmas

/-!
# Capabilities: the revocation and the teardown

`Tables::step`, which makes the deletions of a plan, and the two operations
that call it, with the rest of `revocation.rs`.

- `settle_eq` and `step_eq` give the end of a step and the step on every path:
  the deletions of the four places, each with the error of the one before it,
  the stage of the key of the step and the mark of the target.
- `tables_step_spec`: in a run, the deletions of a plan that `Deletes` follows
  on the state all succeed, and the mark of the target changes after them.
- `revoke_plan_spec` and `teardown_plan_spec` give the plans of the two calls.
- `tables_revoke_spec` proves `TablesRevoke` and `tables_teardown_step_spec`
  proves `TablesTeardownStep`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open KrepiGen.Capabilities.capabilities.revocation (Batch)
open KrepiGen.Capabilities.capabilities.removal (Deletion)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf keyOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (cap_bind_ok not_live_none slots_le
  update_of_not_live)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## A step on every path -/

section Functions

variable (t : objects.ObjectTable) (plan : Checked Batch) (k : objects.WriteKey)
  (T : capabilities.Tables) (ws : objects.WriteSet)

/-- `revocation::settle`: the first error among those of the deletions, of the
call and of the stage, else the mark of the target written, and then whether
the step completes. -/
def settleIn (deleted : Checked Unit) (staged : core.result.Result Unit objects.ObjectError) :
    Checked Bool × objects.WriteSet :=
  match deleted, plan, staged with
  | .Err a, _, _ => (.Err a, ws)
  | .Ok _, .Err a, _ => (.Err a, ws)
  | .Ok _, .Ok _, .Err a => (.Err (ofObject a), ws)
  | .Ok _, .Ok b, .Ok _ =>
    (mapOk (fun _ => b.complete) (writeMark ws b.target b.mark).1,
      (writeMark ws b.target b.mark).2)

theorem settle_eq (deleted : Checked Unit)
    (staged : core.result.Result Unit objects.ObjectError) :
    capabilities.revocation.settle ws plan deleted staged = ok (settleIn plan ws deleted staged) := by
  unfold capabilities.revocation.settle settleIn
  rcases deleted with _ | _ <;> rcases plan with b | _ <;> rcases staged with _ | _ <;>
    simp only [branch_ok, branch_err, from_residual_err, bind_ok, carried_eq, carriedIn, remark_eq]
  rcases writeMark ws b.target b.mark with ⟨_ | _, _⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok, mapOk]

/-- The deletion of place `i` of a plan after the result of those before it. -/
def deletionIn (i : Nat) : Checked Unit → Checked Deletion
  | .Ok _ => mapOk (deletionAt · i) plan
  | .Err a => .Err a

/-- The calls of `Tables::delete` for the places of a list, one after the other. -/
def deletionsIn : List Nat → Checked Unit → capabilities.Tables → objects.WriteSet →
    Result (Checked Unit × capabilities.Tables × objects.WriteSet)
  | [], r, T, ws => ok (r, T, ws)
  | i :: l, r, T, ws =>
    Aeneas.Std.bind (capabilities.Tables.delete T t ws (deletionIn plan i r) k) fun y =>
      deletionsIn l y.1 y.2.1 y.2.2

/-- `Tables::step` with the key `k`. -/
def stepIn : Result (Checked Bool × capabilities.Tables × objects.WriteSet) :=
  Aeneas.Std.bind (deletionsIn t plan k [0, 1, 2, 3] (.Ok ()) T ws) fun y =>
    Aeneas.Std.bind (objects.write_set.WriteSet.stage y.2.2 t k) fun z =>
      ok ((settleIn plan z.2 y.1 z.1).1, y.2.1, (settleIn plan z.2 y.1 z.1).2)

/-- `Tables::step` is `stepIn` with its key, which `key_spec` gives. -/
theorem step_eq {process : U32} (hk : capabilities.revocation.key plan process = ok k) :
    capabilities.Tables.step T t ws plan process = stepIn t plan k T ws := by
  have hd (i : Usize) (j : Nat) (hi : i.val = j) (hj : j < 4) (r : Checked Unit) :
      capabilities.revocation.deletion plan i r = ok (deletionIn plan j r) := by
    subst hi
    exact (deletion_eq plan r hj).trans (by cases r <;> rfl)
  unfold capabilities.Tables.step stepIn
  simp only [hk, hd 0#usize 0 (by simp) (by decide), hd 1#usize 1 (by simp) (by decide),
    hd 2#usize 2 (by simp) (by decide), hd 3#usize 3 (by simp) (by decide), settle_eq, bind_ok,
    deletionsIn, Aeneas.Std.bind_assoc]
  rfl

end Functions

/-! ## A step in a run -/

section Step

variable {t : objects.ObjectTable} {ws₀ ws : objects.WriteSet}
  {L M K : List Krepi.Spec.Objects.Key} {T : capabilities.Tables} {s u : State}
  {ds : List (EntryRef × EntryRef)} {ks keys : List Key} {b : Batch} {k : objects.WriteKey}
  {r : EntryRef} {m : RevocationMark} {c : Bool} {process : U32}

/-- The deletions of a plan that `Deletes` follows: all succeed, and they stage
their items and, where a place has none, the key of the step. -/
theorem run_deletions (hU : Usize64) (hr : RoomFor ws₀ K) (hk : keyOf k ∈ K)
    (hM : ∀ q ∈ M, q ∈ K) (hD : Deletes s ds u ks) : ∀ {l : List Nat} {T : capabilities.Tables}
      {ws : objects.WriteSet} {L : List Krepi.Spec.Objects.Key},
    (l.map fun i => deletionOf (deletionAt b i)) = ds → s.objects.WellFormed →
    (∀ q ∈ ks, itemKey q ∈ M) → (∀ q ∈ L, q ∈ K) → Run t ws₀ L M T ws s →
    ∃ T' ws' L', deletionsIn t (.Ok b) k l (.Ok ()) T ws = ok (.Ok (), T', ws') ∧
      Run t ws₀ L' M T' ws' u ∧
      ∀ q, q = keyOf k ∨ q ∈ L' ↔ q = keyOf k ∨ q ∈ ks.map itemKey ∨ q ∈ L := by
  induction hD with
  | nil s =>
    intro l T ws L hl _ _ _ h
    obtain rfl := List.map_eq_nil_iff.1 hl
    exact ⟨T, ws, L, rfl, h, fun q => or_congr_right (or_iff_right List.not_mem_nil).symm⟩
  | skip hn _ ih =>
    intro l T ws L hl hw hq hL h
    obtain ⟨i, l, rfl, hi, hl⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨ws₁, e₁, h₁⟩ := delete_none hU h hr hL hk hw (d := deletionAt b i)
      ((congrArg (·.1.isNone) hi).trans hn)
    obtain ⟨T', ws', L', e, h', hi⟩ := ih hl hw hq (List.forall_mem_cons.2 ⟨hk, hL⟩) h₁
    refine ⟨T', ws', L', ?_, h', fun q => (hi q).trans ?_⟩
    · rw [← e, deletionsIn, deletionIn, mapOk, e₁, bind_ok]
    · rw [List.mem_cons]; tauto
  | @delete s s₁ u q a e ds ks hl₁ _ hR ha hs _ ih =>
    intro l T ws L hl _ hq hL h
    obtain ⟨i, l, rfl, hi, hl⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨hq₁, hq₂⟩ := List.forall_mem_append.1 hq
    obtain ⟨T₁, ws₁, e₁, h₁⟩ := (delete_spec hU h hr hL hk (fun x hx => hM _ (hq₁ x hx)) hR
      (d := deletionAt b i) ((congrArg Prod.fst hi).trans (removable_ref hR hl₁))
      ((congrArg Prod.snd hi).trans ha)).1 s₁ hs
    replace h₁ := run_congr (changed' := M) h₁ (fun _ => Iff.rfl)
      (List.forall_mem_append.2 ⟨List.forall_mem_map.2 hq₁, fun _ => id⟩)
    obtain ⟨T', ws', L', e, h', hi⟩ := ih hl (remove_keeps hR hs).wf hq₂
      (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x hx => hM _ (hq₁ x hx), hL⟩) h₁
    refine ⟨T', ws', L', ?_, h', fun q => (hi q).trans ?_⟩
    · rw [← e, deletionsIn, deletionIn, mapOk, e₁, bind_ok]
    · rw [List.map_append, List.mem_append, List.mem_append]; tauto

/-- **`Tables::step`** for a plan whose deletions `Deletes` follows on the
state: they all succeed, and the mark of the target, which is live after them,
changes. The keys staged are those of the deletions and the target; `hf` is for
a plan without a target and without a deletion at its first place. -/
theorem tables_step_spec (hU : Usize64) (h : Run t ws₀ [] [] T ws s)
    (hr : RoomFor ws₀ (stagedKeys process.val keys)) (hw : s.objects.WellFormed)
    (hv : BatchVal b ds r m c) (hD : Deletes s ds u ks) (hl : r.isNone = true ∨ u.live r = true)
    (hks : keys = if r.isNone then ks else r.key :: ks)
    (hf : r.isNone = true → (ds.getD 0 (.none, .none)).1.isNone = true →
      ks = [] ∨ .record process.val ∈ ks) :
    ∃ T' ws', capabilities.Tables.step T t ws (.Ok b) process = ok (.Ok c, T', ws') ∧
      Run t ws₀ (stagedKeys process.val keys) (keys.map itemKey) T' ws'
        (u.update r ({ · with revocation := m })) := by
  obtain ⟨k, hk, vk⟩ := spec_iff.mp (key_spec (.Ok b) process)
  simp only [hv.target, hv.at] at vk
  have hM : ∀ q ∈ ks, itemKey q ∈ keys.map itemKey := fun q hq => by
    rw [hks]; split
    exacts [List.mem_map_of_mem hq, List.mem_cons_of_mem _ (List.mem_map_of_mem hq)]
  have hs : ∀ q ∈ keys.map itemKey, q ∈ stagedKeys process.val keys :=
    List.forall_mem_map.2 fun _ => mem_stagedKeys
  have hK : ∀ q, q ∈ stagedKeys process.val keys ↔ q = keyOf k ∨ q ∈ ks.map itemKey := by
    cases hn : r.isNone <;> rw [hn] at hks vk <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hks vk <;> subst hks
    · rw [vk]; exact fun q => List.mem_cons
    · have hm : keyOf k ∈ stagedKeys process.val keys := by
        rw [vk]
        cases hd : (ds.getD 0 (.none, .none)).1.isNone
        · cases ds with
          | nil => cases hd
          | cons d _ => exact mem_stagedKeys (revoke_first_key hD hd)
        · exact process_mem_staged (hf hn hd)
      cases keys with
      | nil => exact fun q => by rw [List.mem_singleton.1 hm]; exact List.mem_cons
      | cons _ _ => exact fun q => (or_iff_right_of_imp fun e => e ▸ hm).symm
  have h4 : ∀ l : List Deletion, l.length = 4 →
      ([0, 1, 2, 3].map fun i => deletionOf (l.getD i Deletion.NONE)) = l.map deletionOf
    | [_, _, _, _], _ => rfl
  obtain ⟨T', ws₁, L, e₁, h₁, hL⟩ := run_deletions hU hr ((hK _).2 (.inl rfl)) hs hD
    ((h4 _ b.deletions.property).trans hv.deletions) hw hM (List.forall_mem_nil _)
    (run_congr h (fun _ => Iff.rfl) (List.forall_mem_nil _))
  simp only [List.not_mem_nil, or_false, ← hK] at hL
  obtain ⟨ws₂, e₂, h₂⟩ := run_stage hU h₁ hr (fun q hq => (hL q).1 (.inr hq)) ((hL _).1 (.inl rfl))
  replace h₂ := run_congr h₂ (fun q => List.mem_cons.trans (hL q)) fun _ => id
  obtain ⟨ws₃, e₃, h₃⟩ := run_remark h₂ b.mark (hv.target ▸ hl) (by
    rw [keyOf_entryKey, hv.target]
    cases hn : r.isNone
    · have hm : itemKey r.key ∈ keys.map itemKey := by rw [hks, hn]; exact List.mem_cons_self
      exact .inr ⟨hs _ hm, hm⟩
    · exact .inl rfl)
  rw [hv.target, hv.mark] at h₃
  exact ⟨T', ws₃, by
    simp only [step_eq t _ k T ws hk, stepIn, e₁, bind_ok, e₂, settleIn, e₃, mapOk, hv.complete], h₃⟩

theorem run_deletions_err (hU : Usize64) (hr : RoomFor ws₀ K) (hk : keyOf k ∈ K)
    (hw : s.objects.WellFormed) (plan : Checked Batch) (a : capabilities.CapabilityError) :
    ∀ (l : List Nat) {ws : objects.WriteSet} {L : List Krepi.Spec.Objects.Key},
      (∀ q ∈ L, q ∈ K) → Run t ws₀ L M T ws s →
      ∃ ws' L', deletionsIn t plan k l (.Err a) T ws = ok (.Err a, T, ws') ∧
        Run t ws₀ L' M T ws' s ∧ ∀ q, q = keyOf k ∨ q ∈ L' ↔ q = keyOf k ∨ q ∈ L
  | [], ws, L, _, h => ⟨ws, L, rfl, h, fun _ => Iff.rfl⟩
  | i :: l, ws, L, hL, h => by
    obtain ⟨ws₁, e₁, h₁⟩ := delete_err hU h hr hL hk hw a
    obtain ⟨ws', L', e, h', hi⟩ := run_deletions_err hU hr hk hw plan a l
      (List.forall_mem_cons.2 ⟨hk, hL⟩) h₁
    refine ⟨ws', L', ?_, h', fun q => (hi q).trans ?_⟩
    · rw [← e, deletionsIn, deletionIn, e₁, bind_ok]
    · rw [List.mem_cons, ← or_assoc, or_self]

/-- `Tables::step` for a refused call gives its error and stages the process slot alone. -/
theorem tables_step_err (hU : Usize64) (h : Run t ws₀ [] [] T ws s) (hr : RoomFor ws₀ K)
    (hp : .slot .process process.val ∈ K) (hw : s.objects.WellFormed)
    (a : capabilities.CapabilityError) :
    ∃ ws', capabilities.Tables.step T t ws (.Err a) process = ok (.Err a, T, ws') ∧
      Run t ws₀ [.slot .process process.val] [] T ws' s := by
  obtain ⟨k, hk, vk⟩ := spec_iff.mp (key_spec (.Err a) process)
  rw [← show keyOf k = .slot .process process.val from vk] at hp ⊢
  obtain ⟨ws₁, L, e₁, h₁, hL⟩ := run_deletions_err hU hr hp hw (.Err a) a [0, 1, 2, 3]
    (List.forall_mem_nil _) h
  simp only [List.not_mem_nil, or_false] at hL
  obtain ⟨ws₂, e₂, h₂⟩ := run_stage hU h₁ hr (fun q hq => (hL q).1 (.inr hq) ▸ hp) hp
  refine ⟨ws₂, ?_, run_congr h₂ (fun q => List.mem_cons.trans ((hL q).trans
    List.mem_singleton.symm)) fun _ => id⟩
  rw [step_eq t _ k T ws hk, stepIn, show deletionsIn t (.Err a) k [0, 1, 2, 3] (.Ok ()) T ws =
    deletionsIn t (.Err a) k [0, 1, 2, 3] (.Err a) T ws from rfl, e₁]
  simp only [bind_ok, e₂, settleIn]

/-- `Tables::step` for the plan of a step of the revocation of the live
reference `r` is `State.revokeStepKeyed`, whatever `c` the plan completes with. -/
theorem run_revokeStep (hU : Usize64) (h : Run t ws₀ [] [] T ws s) (hw : s.WellFormed)
    (hh : s.Holds) (ho : s.objects.WellFormed) (hl : s.live r = true)
    (hv : BatchVal b (stepPlan s r).1
      (if (stepPlan s r).2.start.isNone then r else .none) .clear c) :
    ∃ v keys, s.revokeStepKeyed r = .ok
        (v, if (stepPlan s r).2.start.isNone then .complete else .again, keys) ∧
      (RoomFor ws₀ (stagedKeys process.val keys) →
        ∃ T' ws', capabilities.Tables.step T t ws (.Ok b) process = ok (.Ok c, T', ws') ∧
          Run t ws₀ (stagedKeys process.val keys) (keys.map itemKey) T' ws' v) := by
  obtain ⟨u, ks, hD, hrm, hc, hlu, -⟩ := revoke_step hw hh ho hl 4
  have hk := revokeStepKeyed_of_removeLeaves hrm
  have hne := revoke_isNone_false hl
  rw [hk]
  cases hn : (stepPlan s r).2.start.isNone <;> rw [hn] at hv <;>
    rw [show u.hasChild r = !(stepPlan s r).2.start.isNone by rw [hc, Bool.not_not], hn]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv
    refine ⟨_, _, rfl, fun hr => ?_⟩
    obtain ⟨T', ws', e, h'⟩ := tables_step_spec hU h hr ho hv hD (.inl rfl) rfl fun _ h0 => by
      obtain ⟨q, a, ds, hq, hq'⟩ := planStep_first s r 3 (.inr hn)
      rw [show (stepPlan s r).1 = _ from hq] at h0
      exact absurd (hq'.symm.trans h0) Bool.false_ne_true
    rw [update_of_not_live _ (not_live_none u)] at h'
    exact ⟨T', ws', e, h'⟩
  · exact ⟨_, _, rfl, fun hr => tables_step_spec hU h hr ho hv hD (.inr hlu)
      (by rw [hne]; rfl) fun h0 => absurd (hne.symm.trans h0) Bool.false_ne_true⟩

end Step

/-! ## The plans of the two calls -/

section Plans

variable (hU : Usize64) {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State}
  (h : Reads st ws s)

include hU h

/-- `revocation::revoke`: the error of the lookup; for a marked target the plan
of a step, else nothing for a target without a child and the pending
transition for one with a child. -/
theorem revoke_plan_spec (caller : objects.ObjectRef) (handle : capabilities.Handle) :
    capabilities.revocation.revoke st ws caller handle ⦃ x => Agrees (fun b y =>
      let r := refAt (refOf caller) y.1 y.2.generation
      if y.2.revocation == .removing then
        BatchVal b (stepPlan s r).1 (if (stepPlan s r).2.start.isNone then r else .none) .clear
          (stepPlan s r).2.start.isNone
      else if (firstLive s r).isNone then
        BatchVal b (List.replicate 4 (.none, .none)) .none .clear true
      else BatchVal b (List.replicate 4 (.none, .none)) r .removing false) errorOf x
      (s.resolveHandle (refOf caller) (word64 handle) .revoke) ⦄ := by
  unfold capabilities.revocation.revoke
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (revoke_spec (caller := caller) (h := handle) hU h)
  rw [hx, bind_ok]
  cases x with
  | Err a =>
    rw [agrees_err_iff.mp vx]
    simp only [branch_err, from_residual_err, bind_ok, spec_ok]; exact rfl
  | Ok m =>
    obtain ⟨⟨i, e⟩, hz, -, hm⟩ := agrees_ok_iff.mp vx
    have ht := handleRef_of_resolve hz
    simp only at hm
    rw [hz]
    simp only [branch_ok, reference_of_eq, removing_eq, hm, bind_ok]
    cases hr : e.revocation == .removing
    · obtain ⟨q, hq, vq⟩ := spec_iff.mp (linked_spec hU (handleRef caller handle) h .FirstChild)
      replace vq : entryRefOf q = firstLive s (entryRefOf (handleRef caller handle)) := vq
      rw [ht] at vq
      simp only [hq, is_none_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
      cases hc : (entryRefOf q).isNone <;> refine spec_of_eq rfl (agrees_ok_ok.mpr ?_) <;>
        simp only [hr, ← vq, hc, Bool.false_eq_true, ↓reduceIte]
      exacts [⟨nothing_val.deletions, ht, rfl, rfl⟩, nothing_val]
    · obtain ⟨b, hb, vb⟩ := spec_iff.mp (step_spec hU h (handleRef caller handle))
      rw [ht] at vb
      simp only [hb, bind_ok, ↓reduceIte]
      exact spec_of_eq rfl (agrees_ok_ok.mpr (by simp only [hr, ↓reduceIte]; exact vb))

/-- `revocation::teardown`: a progress beyond the table is refused; else the
plan of a step of the pending revocation of the lowest slot that has one,
which does not complete, or the deletion of the filled entries. -/
theorem teardown_plan_spec (hw : s.WellFormed) (o : objects.ObjectRef) (next : U64) :
    capabilities.revocation.teardown st ws o next ⦃ x => Agrees (fun b _ =>
      match s.pendingTarget? (refOf o) next.val with
      | some i =>
        let r := refAt (refOf o) i (s.view (refOf o) i).generation
        BatchVal b (stepPlan s r).1 (if (stepPlan s r).2.start.isNone then r else .none) .clear
          false
      | none => BatchVal b (planClose s (refOf o) next.val 4 []) .none .clear true) errorOf x
      (if s.slots ≤ next.val then .error .invalidSlot else .ok ()) ⦄ := by
  unfold capabilities.revocation.teardown
  simp only [lift, bind_ok, ge_iff_le, UScalar.le_equiv, U32.cast_U64_val_eq, h.slots]
  by_cases hn : s.slots ≤ next.val <;> simp only [hn, ↓reduceIte]
  · exact spec_of_eq rfl rfl
  have hf : (UScalar.cast .U32 next).val = next.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_not_le hn) (slots_le hw))
      (by decide))
  have hf' : (UScalar.cast .U32 next).val < s.slots := hf ▸ Nat.lt_of_not_le hn
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (pending_target_spec hU h hw o hf')
  rw [hf] at vq
  simp only [hq, is_none_eq, bind_ok]
  cases hp : s.pendingTarget? (refOf o) next.val with
  | none =>
    obtain ⟨b, hb, vb⟩ := spec_iff.mp (closing_spec hU h hw o hf')
    rw [hf] at vb
    rw [hp] at vq
    simp only [show entryRefOf q = .none from vq, hb, bind_ok]
    exact spec_of_eq rfl vb
  | some i =>
    rw [hp] at vq
    replace vq : entryRefOf q = refAt (refOf o) i (s.view (refOf o) i).generation := vq
    have hu := List.find?_some hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    have hl := (TeardownLemmas.view_live hw (teardown_view hw (by rw [Entry.filled, hu.1])).1 hu.1).2
    obtain ⟨b, hb, vb⟩ := spec_iff.mp (step_spec hU h q)
    rw [vq] at vb
    simp only [vq, revoke_isNone_false hl, hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact spec_of_eq rfl ⟨vb.deletions, vb.target, vb.mark, rfl⟩

end Plans

/-! ## `Tables::revoke` -/

/-- `Tables::revoke` proves `TablesRevoke`. -/
theorem tables_revoke_spec : TablesRevoke := by
  intro hU T t ws B s caller handle keys hB hroom hw hh ho
  have hks : keys = s.revokeKeys (refOf caller) (word64 handle) := rfl
  clear_value keys
  have h := run_start hB
  have hr := roomFor_of_room hB.buffer_eq hroom
  obtain ⟨plan, hp, vp⟩ := spec_iff.mp (revoke_plan_spec hU (reads_of_run h) caller handle)
  have hE {y T' ws'} (he : capabilities.Tables.step T t ws plan caller.slot = ok (y, T', ws')) :
      capabilities.Tables.revoke T t ws caller handle =
        ok (mapOk (fun c => if c then .Complete else .Again) y, T', ws') := by
    unfold capabilities.Tables.revoke
    simp only [entries_eq, stored_eq, hp, he, bind_ok, uncurry_apply_pair, revoked_eq]
  cases hz : s.resolveHandle (refOf caller) (word64 handle) .revoke with
  | error y =>
    rw [hz] at vp
    cases plan with
    | Ok _ => exact vp.elim
    | Err a =>
      obtain ⟨ws', he, h'⟩ := tables_step_err hU h hr
        (process_mem_staged (.inl (by rw [hks, State.revokeKeys, hz]))) ho a
      rw [show s.revoke (refOf caller) (word64 handle) = .error y by rw [State.revoke, hz]; rfl]
      exact spec_of_eq (hE he) (wrote_err vp (fun o ho => resolveHandle_error o (ho ▸ hz)) h')
  | ok z =>
    obtain ⟨i, e⟩ := z
    rw [hz] at vp
    cases plan with
    | Err _ => exact vp.elim
    | Ok b =>
    obtain ⟨-, hl, -⟩ := CloseLemmas.target_ok hw hz
    rw [agrees_ok_ok] at vp
    simp only at vp
    rw [show s.revoke (refOf caller) (word64 handle) =
      let r := refAt (refOf caller) i e.generation
      if e.revocation == .removing then s.revokeStep r
      else if s.hasChild r then .ok (s.update r ({ · with revocation := .removing }), .again)
      else .ok (s, .complete) by rw [State.revoke, hz]; rfl]
    rw [State.revokeKeys, hz] at hks
    simp only at hks ⊢
    generalize refAt (refOf caller) i e.generation = r at vp hks hl ⊢
    cases hm : e.revocation == .removing <;> rw [hm] at vp hks <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at vp hks ⊢
    · have hD : Deletes s (List.replicate 4 (.none, .none)) s [] :=
        .skip rfl (.skip rfl (.skip rfl (.skip rfl (.nil s))))
      rw [hasChild_firstLive hl] at hks ⊢
      cases hc : (firstLive s r).isNone <;> rw [hc] at vp hks <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at vp hks ⊢
      · obtain ⟨T', ws', he, h'⟩ := tables_step_spec hU h hr ho vp hD (.inr hl)
          (by rw [revoke_isNone_false hl]; exact hks) fun _ _ => .inl rfl
        exact spec_of_eq (hE he) (wrote_ok (s := s) rfl h')
      · obtain ⟨T', ws', he, h'⟩ := tables_step_spec hU h hr ho vp hD (.inl rfl) hks
          fun _ _ => .inl rfl
        rw [update_of_not_live _ (not_live_none s)] at h'
        exact spec_of_eq (hE he) (wrote_ok (s := s) rfl h')
    · obtain ⟨v, ks, hk, hs⟩ := run_revokeStep hU h (process := caller.slot) hw hh ho hl vp
      rw [hk] at hks
      subst hks
      obtain ⟨T', ws', he, h'⟩ := hs hr
      rw [State.revokeStep, hk]
      refine spec_of_eq (hE he) (wrote_ok (s := s) ?_ h')
      cases (stepPlan s r).2.start.isNone <;> rfl

/-! ## `Tables::teardown_step` -/

/-- The items of the deletions of a step of a teardown: none, or the record of
the table among them. -/
theorem record_mem_closeBatch {o : Krepi.Spec.Objects.ObjectRef} : ∀ (l : List Nat) {s u : State}
    {ks : List Key}, s.closeBatch o l = .ok (u, ks) → ks = [] ∨ .record o.slot.toNat ∈ ks
  | [], _, _, _, h => by cases h; exact .inl rfl
  | i :: l, s, u, ks, h => by
    unfold State.closeBatch at h
    split at h
    · obtain ⟨t, -, h⟩ := cap_bind_ok.1 h
      obtain ⟨⟨v, ks'⟩, h1, h2⟩ := cap_bind_ok.1 h
      cases h2
      rcases record_mem_removeKeys s o.slot.toNat i with h3 | h3
      · rw [h3]; exact record_mem_closeBatch l h1
      · exact .inr (List.mem_append_left _ h3)
    · exact record_mem_closeBatch l h

/-- `Tables::teardown_step` proves `TablesTeardownStep`. -/
theorem tables_teardown_step_spec : TablesTeardownStep := by
  intro hU T t ws B s process next keys hB hroom hw hh ho hcov hown
  have hks : keys = s.teardownKeys (refOf process) (word64 next) := rfl
  clear_value keys
  have h := run_start hB
  have hr := roomFor_of_room hB.buffer_eq hroom
  have hT : T.slots.val = s.slots := (reads_of_run h).slots
  obtain ⟨plan, hp, vp⟩ := spec_iff.mp (teardown_plan_spec hU (reads_of_run h) hw process next)
  have hE {y T' ws'} (he : capabilities.Tables.step T t ws plan process.slot = ok (y, T', ws'))
      (hy : y = .Ok true → next.val + 4 < 2 ^ 64) :
      capabilities.Tables.teardown_step T t ws process next = ok (mapOk (fun c => if c then
        if next.val + 4 < T.slots.val then .Next (scalarOf .U64 (next.val + 4)) else .Complete
        else .Next next) y, T', ws') := by
    unfold capabilities.Tables.teardown_step
    simp only [entries_eq, stored_eq, hp, he, bind_ok, uncurry_apply_pair,
      progress_eq y T.slots next hy]
  rw [State.teardownStep]
  rw [State.teardownKeys] at hks
  by_cases hn : s.slots ≤ next.val <;> simp only [hn, ↓reduceIte] at vp
  · have hk : s.teardownStepKeyed (refOf process) (word64 next) = .error .invalidSlot := by
      unfold State.teardownStepKeyed
      rw [word64_toNat]
      simp only [hn, ↓reduceIte]; rfl
    rw [hk] at hks ⊢
    cases plan with
    | Ok _ => exact vp.elim
    | Err a =>
      obtain ⟨ws', he, h'⟩ := tables_step_err hU h hr (process_mem_staged (.inl hks)) ho a
      exact spec_of_eq (hE he nofun) (wrote_err vp nofun h')
  cases plan with
  | Err _ => exact vp.elim
  | Ok b =>
  rw [agrees_ok_ok] at vp
  cases hi : s.pendingTarget? (refOf process) next.val with
  | some i =>
    rw [hi] at vp
    have hu := List.find?_some hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    obtain ⟨v, ks, hv, hs⟩ := run_revokeStep hU h (process := process.slot) hw hh ho
      (TeardownLemmas.view_live hw (teardown_view hw (by rw [Entry.filled, hu.1])).1 hu.1).2 vp
    have hk : s.teardownStepKeyed (refOf process) (word64 next) =
        .ok (v, .next (word64 next), ks) := by
      unfold State.teardownStepKeyed
      rw [word64_toNat]
      simp only [hn, ↓reduceIte, hi, hv]; rfl
    rw [hk] at hks ⊢
    obtain rfl : keys = ks := hks
    obtain ⟨T', ws', he, h'⟩ := hs hr
    exact spec_of_eq (hE he nofun) (wrote_ok (s := s) rfl h')
  | none =>
    rw [hi] at vp
    obtain ⟨u, ks, hD, hv⟩ := closeBatch_deletes ⟨hw, hh, ho, hcov, hown⟩ (refOf process) next.val
    have hk : s.teardownStepKeyed (refOf process) (word64 next) = .ok (u,
        if next.val + 4 < s.slots then .next (UInt64.ofNat (next.val + 4)) else .complete, ks) := by
      unfold State.teardownStepKeyed
      rw [word64_toNat]
      simp only [hn, ↓reduceIte, hi, hv]; rfl
    rw [hk] at hks ⊢
    obtain rfl : keys = ks := hks
    obtain ⟨T', ws', he, h'⟩ := tables_step_spec hU h hr ho vp hD (.inl rfl) rfl fun _ _ => by
      have := record_mem_closeBatch _ hv
      rwa [refOf_slot_toNat] at this
    rw [update_of_not_live _ (not_live_none u)] at h'
    have h16 := slots_le hw
    refine spec_of_eq (hE he fun _ => by omega) (wrote_ok (s := s) ?_ h')
    rw [hT]
    by_cases hs : next.val + 4 < s.slots <;> simp only [hs, ↓reduceIte]
    · exact congrArg TeardownResult.next (word64_scalarOf _)
    · rfl

end Krepi.Proofs.Capabilities.Refinement
