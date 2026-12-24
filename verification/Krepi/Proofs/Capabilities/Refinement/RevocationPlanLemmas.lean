module

public import Krepi.Proofs.Capabilities.Refinement.ReadsLemmas
public import Krepi.Proofs.Capabilities.Refinement.DeletionSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.TeardownSpecLemmas

/-!
# Capabilities: the plans of a revocation and of a teardown

The functions of `kernel/src/capabilities/revocation.rs` that write nothing.
`DeletionsVal` says that an array of deletions stands for a list of pairs,
each an entry with its nearest live ancestor, and `BatchVal` the same for a
whole plan. The plan of a step of a revocation is `planStep` (`step_spec`),
that of a teardown `planClose` (`closing_spec`), and the target that a
teardown finds is that of `State.pendingTarget?` (`pending_target_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open KrepiGen.Capabilities.capabilities.revocation (Batch Descent NOTHING deletes_loop.body
  left_loop.body lowest_loop.body step_loop.body closing_loop.body pending_target_loop.body)
open KrepiGen.Capabilities.capabilities.removal (Deletion)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf keyOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (not_live_none slots_le)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## What a plan stands for -/

/-- The entry and the ancestor of a deletion. -/
def deletionOf (d : Deletion) : EntryRef × EntryRef :=
  (entryRefOf d.reference, entryRefOf d.ancestor)

/-- The array `a` of deletions stands for the pairs `ds`, place for place. -/
def DeletionsVal (a : Array Deletion 4#usize) (ds : List (EntryRef × EntryRef)) : Prop :=
  a.val.map deletionOf = ds

/-- The plan `b` of a step: its deletions, the entry whose mark it changes or
none, that mark, and whether the step completes. -/
structure BatchVal (b : Batch) (ds : List (EntryRef × EntryRef)) (target : EntryRef)
    (mark : RevocationMark) (complete : Bool) : Prop where
  deletions : DeletionsVal b.deletions ds
  target : entryRefOf b.target = target
  mark : markOf b.mark = mark
  complete : b.complete = complete

/-- The deletion of place `i` of a plan, none beyond its places. -/
def deletionAt (b : Batch) (i : Nat) : Deletion := b.deletions.val.getD i Deletion.NONE

theorem deletionOf_none : deletionOf Deletion.NONE = (.none, .none) := by
  unfold Deletion.NONE
  exact congrArg (fun r => (r, r)) entryRefOf_none

section Plans

variable {b : Batch} {ds : List (EntryRef × EntryRef)}

theorem BatchVal.at {r : EntryRef} {m : RevocationMark} {c : Bool} (h : BatchVal b ds r m c)
    (i : Nat) : deletionOf (deletionAt b i) = ds.getD i (.none, .none) := by
  rw [← show _ = ds from h.deletions, deletionAt, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b.deletions.val[i]? <;> first | exact deletionOf_none | rfl

/-- The plan without a deletion and without a change of a mark. -/
theorem nothing_val : BatchVal NOTHING (List.replicate 4 (.none, .none)) .none .clear true := by
  unfold NOTHING
  refine ⟨?_, entryRefOf_none, rfl, rfl⟩
  show (Array.repeat 4#usize Deletion.NONE).val.map deletionOf = _
  rw [Array.repeat_val, List.map_replicate, deletionOf_none]; rfl

/-- The first `i` places of the plan `b` stand for `ds`; the rest is that of `NOTHING`. -/
def PlannedTo (b : Batch) (ds : List (EntryRef × EntryRef)) (i : Nat) : Prop :=
  ds.length = i ∧ BatchVal b (ds ++ List.replicate (4 - i) (.none, .none)) .none .clear true

theorem PlannedTo.all (h : PlannedTo b ds 4) : BatchVal b ds .none .clear true := by
  have h2 := h.2
  rwa [Nat.sub_self, List.replicate_zero, List.append_nil] at h2

theorem PlannedTo.skip {i : Nat} (h : PlannedTo b ds i) (hi : i < 4) :
    PlannedTo b (ds ++ [(.none, .none)]) (i + 1) := by
  have h2 := h.2
  rw [show 4 - i = 4 - (i + 1) + 1 by omega, List.replicate_succ] at h2
  exact ⟨by rw [List.length_append, h.1]; rfl, by rw [List.append_assoc]; exact h2⟩

theorem PlannedTo.put {i : Usize} (h : PlannedTo b ds i.val) (hi : i.val < 4) (d : Deletion) :
    Array.update b.deletions i d = ok (b.deletions.set i d) ∧
      PlannedTo { b with deletions := b.deletions.set i d } (ds ++ [deletionOf d]) (i.val + 1) := by
  have h2 : b.deletions.val.map deletionOf = _ := h.2.deletions
  rw [show 4 - i.val = 4 - (i.val + 1) + 1 by omega, List.replicate_succ] at h2
  refine ⟨eq_ok_of_spec (Array.update_spec b.deletions i d
    (Nat.lt_of_lt_of_eq hi b.deletions.property.symm)),
    by rw [List.length_append, h.1]; rfl, ?_, h.2.target, h.2.mark, h.2.complete⟩
  show (b.deletions.set i d).val.map deletionOf = _
  rw [Array.set_val_eq, List.map_set, h2, List.set_append_right _ _ (Nat.le_of_eq h.1), h.1,
    Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]

/-! ## The reads of a plan and the results -/

theorem revocation_index (b : Batch) {i : Usize} (hi : i.val < 4) :
    Array.index_usize b.deletions i = ok (deletionAt b i.val) := by
  have hl := Nat.lt_of_lt_of_eq hi b.deletions.property.symm
  rw [index_usize_eq b.deletions i hl, deletionAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]

variable (plan : core.result.Result Batch capabilities.CapabilityError)
  (complete : core.result.Result Bool capabilities.CapabilityError)

/-- `revocation::deletion`: the error before, that of the call, or the deletion of the place. -/
theorem deletion_eq {i : Usize} (before : core.result.Result Unit capabilities.CapabilityError)
    (hi : i.val < 4) : capabilities.revocation.deletion plan i before = ok (match before with
      | .Ok _ => mapOk (deletionAt · i.val) plan
      | .Err e => .Err e) := by
  unfold capabilities.revocation.deletion
  cases before <;> cases plan <;>
    simp only [branch_ok, branch_err, from_residual_err, bind_ok, revocation_index _ hi, mapOk]

/-- `revocation::key`: the entry whose mark changes, the first deleted entry,
or the process slot of the table. -/
theorem key_spec (process : U32) : capabilities.revocation.key plan process ⦃ k =>
    keyOf k = match plan with
      | .Ok b =>
        if (entryRefOf b.target).isNone then
          if (deletionOf (deletionAt b 0)).1.isNone then .slot .process process.val
          else itemKey (deletionOf (deletionAt b 0)).1.key
        else itemKey (entryRefOf b.target).key
      | .Err _ => .slot .process process.val ⦄ := by
  unfold capabilities.revocation.key
  cases plan with
  | Err e => exact spec_of_eq rfl rfl
  | Ok b =>
    have h0 : Array.index_usize b.deletions 0#usize = ok (deletionAt b 0) :=
      revocation_index b (Nat.zero_lt_succ 3)
    simp only [h0, key_or_eq, bind_ok, spec_ok]
    rw [apply_ite keyOf, apply_ite keyOf, keyOf_entryKey, keyOf_entryKey]; rfl

theorem revoked_eq : capabilities.revocation.revoked complete =
    ok (mapOk (fun c => if c then .Complete else .Again) complete) := by
  unfold capabilities.revocation.revoked
  rcases complete with (_ | _) | e <;> simp only [branch_ok, branch_err, from_residual_err,
    bind_ok, mapOk, Bool.false_eq_true, ↓reduceIte]

/-- `revocation::progress`: the slot after a completed step or the end of the
table, and the same slot after a step that goes on. -/
theorem progress_eq (slots : U32) (next : U64) (h : complete = .Ok true → next.val + 4 < 2 ^ 64) :
    capabilities.revocation.progress slots next complete = ok (mapOk (fun c =>
      if c then
        if next.val + 4 < slots.val then .Next (scalarOf .U64 (next.val + 4)) else .Complete
      else .Next next) complete) := by
  unfold capabilities.revocation.progress
  rcases complete with (_ | _) | e
  · simp only [branch_ok, bind_ok, mapOk, Bool.false_eq_true, ↓reduceIte]
  · have h4 : (UScalar.cast .U64 capabilities.REVOKE_BATCH).val = 4 := by
      unfold capabilities.REVOKE_BATCH
      rw [UScalar.cast_val_eq]; rfl
    have hn := h rfl
    obtain ⟨n, hn, vn⟩ := spec_iff.mp (U64.add_spec (x := next)
      (y := UScalar.cast .U64 capabilities.REVOKE_BATCH) (by rw [h4]; scalar_tac))
    rw [h4] at vn
    simp only [branch_ok, bind_ok, lift, ↓reduceIte, hn, UScalar.lt_equiv, U32.cast_U64_val_eq,
      vn, mapOk, ← eq_scalarOf vn]
    split <;> rfl
  · simp only [branch_err, from_residual_err, bind_ok, mapOk]

end Plans

/-! ## Loops that search -/

/-- A loop over the places of `l` that ends at the first item with `p`, by
`f`, and with `d` at the end. -/
theorem revocation_search {α β : Type} {l : List α} {p : α → Bool} {f : α → β} {d : β}
    {body : Usize → Result (ControlFlow Usize β)} (hl : l.length ≤ 16)
    (round : ∀ (i j : Usize) (h : i.val < l.length), i + 1#usize = ok j →
      body i = ok (if p l[i.val] then .done (f l[i.val]) else .cont j))
    (stop : ∀ i : Usize, i.val = l.length → body i = ok (.done d)) :
    loop body 0#usize = ok (((l.find? p).map f).getD d) := by
  refine eq_ok_of_spec ?_
  apply loop.spec_decr_nat (measure := fun i : Usize => l.length - i.val)
    (inv := fun i => i.val ≤ l.length ∧ (l.drop i.val).find? p = l.find? p)
  · rintro i ⟨hi, hp⟩
    rcases Nat.lt_or_eq_of_le hi with h | h
    · obtain ⟨j, hj, vj⟩ := reads_succ (Nat.lt_of_lt_of_le h hl)
      rw [List.drop_eq_getElem_cons h, List.find?_cons, ← vj] at hp
      have hj' : j.val ≤ l.length ∧ l.length - j.val < l.length - i.val := by omega
      rw [round i j h hj, spec_ok]
      cases hx : p l[i.val] <;> rw [hx] at hp
      · exact ⟨⟨hj'.1, hp⟩, hj'.2⟩
      · rw [← hp]; rfl
    · rw [List.drop_eq_nil_of_le (Nat.le_of_eq h.symm)] at hp
      rw [stop i h, spec_ok, ← hp]; rfl
  · exact ⟨Nat.zero_le _, rfl⟩

theorem revocation_batch (i : Usize) : i < capabilities.REVOKE_BATCH ↔ i.val < 4 := by
  unfold capabilities.REVOKE_BATCH
  exact UScalar.lt_equiv i 4#usize

variable {a : Array Deletion 4#usize} {l : List (EntryRef × EntryRef)}

/-- `revocation::deletes`: whether one of the deletions is that of the reference. -/
theorem deletes_eq (h : DeletionsVal a l) (r : capabilities.EntryRef) :
    capabilities.revocation.deletes a r = ok (decide (entryRefOf r ∈ l.map (·.1))) := by
  have hl : a.val.length = 4 := a.property
  unfold capabilities.revocation.deletes capabilities.revocation.deletes_loop
  refine (revocation_search (l := a.val) (f := fun _ => true) (d := false)
    (p := fun d => entryRefOf d.reference == entryRefOf r) (by omega) (fun i j hi hj => ?_)
    fun i hi => ?_).trans (congrArg ok ?_)
  · simp only [deletes_loop.body, revocation_batch, hl ▸ hi, index_usize_eq a i hi,
      same_reference_eq, hj, bind_ok, ↓reduceIte]
    exact (apply_ite ok _ _ _).symm
  · simp only [deletes_loop.body, revocation_batch, hi, hl, Nat.lt_irrefl, ↓reduceIte]
  · rw [← show _ = l from h, List.map_map]
    cases hf : a.val.find? _ with
    | none =>
      refine (decide_eq_false fun hm => ?_).symm
      obtain ⟨d, hd, he⟩ := List.mem_map.1 hm
      exact List.find?_eq_none.1 hf d hd (beq_iff_eq.2 he)
    | some d =>
      have hp := List.find?_some hf
      exact (decide_eq_true (List.mem_map.2
        ⟨d, List.mem_of_find?_eq_some hf, beq_iff_eq.1 hp⟩)).symm

/-- `revocation::left` after a walk: the nearest live ancestor that is not in
`gone`, when the deletions name the live references of `gone`, or none. -/
theorem left_spec {s : State} {P gone : List EntryRef} {w : capabilities.reads.Ancestors}
    (h : AncestorsOf s P w) (hd : DeletionsVal a l)
    (hg : ∀ q, s.live q = true → (q ∈ gone ↔ q ∈ l.map (·.1))) :
    capabilities.revocation.left w a ⦃ r => entryRefOf r = leftOf s P gone ⦄ := by
  have hl : w.live.val.length = 16 := w.live.property
  unfold capabilities.revocation.left capabilities.revocation.left_loop
  refine spec_of_eq (revocation_search (l := w.live.val) (f := id)
    (d := capabilities.EntryRef.NONE) (p := fun q => !decide (entryRefOf q ∈ l.map (·.1)))
    (Nat.le_of_eq hl) (fun i j hi hj => ?_) fun i hi => ?_) ?_
  · simp only [left_loop.body, reads_max_depth, hl ▸ hi, index_usize_eq w.live i hi,
      deletes_eq hd, hj, bind_ok, ↓reduceIte]
    cases decide (entryRefOf w.live.val[i.val] ∈ l.map (·.1)) <;> rfl
  · simp only [left_loop.body, reads_max_depth, hi, hl, Nat.lt_irrefl, ↓reduceIte]
  have hm (p : EntryRef → Bool) : entryRefOf (((w.live.val.find? (p ∘ entryRefOf)).map id).getD
      capabilities.EntryRef.NONE) = ((w.live.val.map entryRefOf).find? p).getD .none := by
    rw [List.find?_map]
    cases w.live.val.find? (p ∘ entryRefOf) <;> first | exact entryRefOf_none | rfl
  have hc : ((P.filter s.live).find? fun q => !decide (q ∈ l.map (·.1))) =
      (P.filter s.live).find? (· ∉ gone) := by
    rw [List.find?_filter, List.find?_filter]
    congr 1; funext q
    cases hq : s.live q
    · simp only [Bool.false_eq_true, false_and]
    · simp only [hg q hq, decide_not]
  refine (hm fun q => !decide (q ∈ l.map (·.1))).trans ?_
  rw [h.live, pad16, List.find?_append, hc, leftOf]
  cases (P.filter s.live).find? (· ∉ gone) with
  | some q => rfl
  | none =>
    rw [Option.none_or]
    cases hr : (List.replicate _ EntryRef.none).find? _ with
    | none => rfl
    | some q => exact List.eq_of_mem_replicate (List.mem_of_find?_eq_some hr)

/-! ## The way to the next leaf -/

/-- Where a search of the code stands, as a value of the specification. -/
def descendingOf (d : Descent) : Descending := ⟨entryRefOf d.start, d.childless⟩

section Reading

variable (hU : Usize64) {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State}
  (h : Reads st ws s)

include hU h

/-- `revocation::above`: the live ancestors of the entry of a reference. -/
@[step] theorem above_spec (r : capabilities.EntryRef) :
    capabilities.revocation.above st ws r ⦃ a =>
      AncestorsOf s (s.entryOf (entryRefOf r)).path a ⦄ := by
  unfold capabilities.revocation.above
  obtain ⟨l, hl, vl⟩ := spec_iff.mp (path_spec hU r h)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU h l)
  rw [hl, bind_ok, ha, spec_ok]
  exact va.of_pad vl

/-- `revocation::lowest`: down the live first children. -/
@[step] theorem lowest_spec (start : capabilities.EntryRef) :
    capabilities.revocation.lowest st ws start ⦃ r =>
      entryRefOf r = lowestFrom s (entryRefOf start) MAX_DEPTH ⦄ := by
  obtain ⟨l, c⟩ := st
  unfold capabilities.revocation.lowest capabilities.revocation.lowest_loop
  apply loop.spec_decr_nat (measure := fun x : capabilities.EntryRef × Usize => 16 - x.2.val)
    (inv := fun x => x.2.val ≤ 16 ∧ lowestFrom s (entryRefOf x.1) (16 - x.2.val) =
      lowestFrom s (entryRefOf start) MAX_DEPTH)
  · rintro ⟨r, i⟩ ⟨hi, hP⟩
    simp only at hi hP
    show spec (lowest_loop.body l c ws r i) _
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · obtain ⟨j, hj, vj⟩ := reads_succ hi
      obtain ⟨q, hq, vq⟩ := spec_iff.mp (linked_spec hU r h .FirstChild)
      have hj' : j.val ≤ 16 ∧ 16 - j.val < 16 - i.val := by omega
      rw [show 16 - i.val = 16 - j.val + 1 by omega, lowestFrom,
        ← show entryRefOf q = firstLive s (entryRefOf r) from vq] at hP
      simp only [lowest_loop.body, reads_max_depth, hi, hq, is_none_eq, hj, bind_ok, ↓reduceIte]
      cases hn : (entryRefOf q).isNone <;> rw [hn] at hP <;>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok] at hP ⊢
      · exact ⟨⟨hj'.1, hP⟩, hj'.2⟩
      · exact hP
    · rw [hi] at hP
      simp only [lowest_loop.body, reads_max_depth, hi, Nat.lt_irrefl, ↓reduceIte, spec_ok]
      exact hP
  · exact ⟨Nat.zero_le _, rfl⟩

/-- `revocation::leaf`: the next leaf from where the search stands. -/
@[step] theorem leaf_spec (d : Descent) : capabilities.revocation.leaf st ws d ⦃ r =>
    entryRefOf r = planLeaf s (descendingOf d) ⦄ := by
  obtain ⟨start, childless⟩ := d
  cases childless
  · exact lowest_spec hU h start
  · exact spec_of_eq rfl rfl

/-- `revocation::after`: where the search goes on after a deletion. -/
@[step] theorem after_spec (target : capabilities.EntryRef) (d : Deletion) :
    capabilities.revocation.after st ws target d ⦃ x => descendingOf x =
      planAfter s (entryRefOf target) (entryRefOf d.reference) (entryRefOf d.ancestor) ⦄ := by
  unfold capabilities.revocation.after planAfter
  obtain ⟨n, hn, vn⟩ := spec_iff.mp (linked_spec hU d.reference h .Next)
  simp only [← show entryRefOf n = nextLive s (entryRefOf d.reference) from vn, hn, is_none_eq,
    same_reference_eq, bind_ok, beq_iff_eq]
  cases (entryRefOf n).isNone
  · exact spec_of_eq rfl rfl
  · by_cases ht : entryRefOf d.ancestor = entryRefOf target <;>
      simp only [ht, ↓reduceIte, spec_ok, descendingOf, entryRefOf_none]

/-! ## A step of a revocation -/

/-- The plan of a step of the revocation of `target`. -/
abbrev stepPlan (s : State) (target : EntryRef) : List (EntryRef × EntryRef) × Descending :=
  planStep s target 4 ⟨firstLive s target, false⟩

/-- `revocation::step`: the deletions of `planStep`, and the target without
its mark once no child of it is left. -/
@[step] theorem step_spec (target : capabilities.EntryRef) :
    capabilities.revocation.step st ws target ⦃ b =>
      BatchVal b (stepPlan s (entryRefOf target)).1
        (if (stepPlan s (entryRefOf target)).2.start.isNone then entryRefOf target else .none)
        .clear (stepPlan s (entryRefOf target)).2.start.isNone ⦄ := by
  obtain ⟨l, c⟩ := st
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (linked_spec hU target h .FirstChild)
  have hl : capabilities.revocation.step_loop l c ws target NOTHING ⟨q, false⟩ 0#usize ⦃ x =>
      BatchVal x.1 (stepPlan s (entryRefOf target)).1 .none .clear true ∧
        descendingOf x.2 = (stepPlan s (entryRefOf target)).2 ⦄ := by
    unfold capabilities.revocation.step_loop stepPlan
    rw [show (⟨firstLive s (entryRefOf target), false⟩ : Descending) = descendingOf ⟨q, false⟩ from
      congrArg (Descending.mk · false) (Eq.symm vq)]
    apply loop.spec_decr_nat (measure := fun x : Batch × Descent × Usize => 4 - x.2.2.val)
      (inv := fun x => x.2.2.val ≤ 4 ∧ ∃ ds, PlannedTo x.1 ds x.2.2.val ∧
        planStep s (entryRefOf target) 4 (descendingOf ⟨q, false⟩) =
          (ds ++ (planStep s (entryRefOf target) (4 - x.2.2.val) (descendingOf x.2.1)).1,
            (planStep s (entryRefOf target) (4 - x.2.2.val) (descendingOf x.2.1)).2))
    · rintro ⟨b, d, i⟩ ⟨hi, ds, hP, hD⟩
      simp only at hi hP hD
      show spec (step_loop.body l c ws target b d i) _
      rcases Nat.lt_or_eq_of_le hi with hi | hi
      · obtain ⟨j, hj, vj⟩ := reads_succ (Nat.lt_trans hi (by decide))
        have hj' : j.val ≤ 4 ∧ 4 - j.val < 4 - i.val := by omega
        rw [show 4 - i.val = 4 - j.val + 1 by omega] at hD
        cases hn : (entryRefOf d.start).isNone with
        | true =>
          have hP' := hP.skip hi
          rw [planStep_isNone s _ _ (d := descendingOf d) hn, ← List.singleton_append,
            ← List.append_assoc] at hD
          rw [← vj] at hP'
          refine spec_of_eq (a := .cont (b, d, j)) ?_ ⟨⟨hj'.1, _, hP', hD⟩, hj'.2⟩
          simp only [step_loop.body, revocation_batch, hi, is_none_eq, hn, hj, bind_ok, ↓reduceIte]
          rfl
        | false =>
          obtain ⟨r, hr, vr⟩ := spec_iff.mp (leaf_spec hU h d)
          obtain ⟨a, ha, va⟩ := spec_iff.mp (above_spec hU h r)
          obtain ⟨m, hm, vm⟩ := spec_iff.mp (nearest_spec va)
          obtain ⟨e, he, ve⟩ := spec_iff.mp (after_spec hU h target ⟨r, m⟩)
          obtain ⟨hu, hP'⟩ := hP.put hi ⟨r, m⟩
          rw [planStep_isSome s _ _ (d := descendingOf d) hn vr vm, ← show descendingOf e =
            planAfter s (entryRefOf target) (entryRefOf r) (entryRefOf m) from ve,
            ← List.singleton_append, ← List.append_assoc] at hD
          rw [← vj] at hP'
          refine spec_of_eq (a := .cont (_, e, j)) ?_ ⟨⟨hj'.1, _, hP', hD⟩, hj'.2⟩
          simp only [step_loop.body, revocation_batch, hi, is_none_eq, hn, hr, ha, hm, hu, he, hj,
            bind_ok, Bool.false_eq_true, ↓reduceIte]
          rfl
      · rw [hi] at hP hD
        simp only [step_loop.body, revocation_batch, hi, Nat.lt_irrefl, ↓reduceIte, spec_ok]
        rw [hD]
        exact ⟨(List.append_nil ds).symm ▸ hP.all, rfl⟩
    · exact ⟨Nat.zero_le _, [], ⟨rfl, nothing_val⟩, rfl⟩
  obtain ⟨⟨b, d⟩, hb, hv, hd⟩ := spec_iff.mp hl
  simp only at hv hd
  unfold capabilities.revocation.step
  simp only [hq, hb, is_none_eq, bind_ok, ← hd, descendingOf]
  show spec (if (entryRefOf d.start).isNone = true then _ else _) _
  cases (entryRefOf d.start).isNone
  · exact spec_of_eq (a := ⟨_, _, _, false⟩) rfl ⟨hv.deletions, hv.target, hv.mark, rfl⟩
  · exact spec_of_eq (a := ⟨_, target, _, _⟩) rfl ⟨hv.deletions, rfl, hv.mark, hv.complete⟩

/-! ## A step of a teardown -/

omit hU h in
/-- The slot of place `i` of a step from the slot `first`. -/
theorem revocation_slot {first : U32} {i : Usize} (hf : first.val < 2 ^ 16) (hi : i.val < 4) :
    ∃ n : U32, first + UScalar.cast .U32 i = ok n ∧ n.val = first.val + i.val := by
  have hc : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide))
  rw [← hc]
  exact spec_iff.mp (U32.add_spec (by rw [hc]; scalar_tac))

omit hU h in
/-- A live reference is one of a plan where it is one of its first places. -/
theorem revocation_gone {q : EntryRef} (hq : s.live q = true) (ds : List (EntryRef × EntryRef))
    (n : Nat) : q ∈ (ds ++ List.replicate n (EntryRef.none, EntryRef.none)).map (·.1) ↔
      q ∈ ds.map (·.1) := by
  rw [List.map_append, List.mem_append, List.map_replicate]
  refine ⟨fun hm => hm.resolve_right fun hn => ?_, Or.inl⟩
  rw [List.eq_of_mem_replicate hn, not_live_none] at hq
  exact Bool.false_ne_true hq

/-- What a step of a teardown has planned after `i` places: `gone` names the
entries that it deletes. -/
def ClosingTo (s : State) (process : Krepi.Spec.Objects.ObjectRef) (first i : Nat) (b : Batch) :
    Prop :=
  ∃ ds gone, PlannedTo b ds i ∧ (∀ q, s.live q = true → (q ∈ gone ↔ q ∈ ds.map (·.1))) ∧
    planClose s process first 4 [] = ds ++ planClose s process (first + i) (4 - i) gone

variable (hw : s.WellFormed) (o : objects.ObjectRef) {first : U32} (hf : first.val < s.slots)

include hw hf

/-- `revocation::closing`: the deletions of `planClose`, with no mark. -/
@[step] theorem closing_spec : capabilities.revocation.closing st ws o first ⦃ b =>
    BatchVal b (planClose s (refOf o) first.val 4 []) .none .clear true ⦄ := by
  obtain ⟨l, c⟩ := st
  have hl : capabilities.revocation.closing_loop l c ws o first NOTHING 0#usize ⦃ b =>
      ClosingTo s (refOf o) first.val 4 b ⦄ := by
    unfold capabilities.revocation.closing_loop
    refine loop_upto (P := ClosingTo s (refOf o) first.val)
      ⟨[], [], ⟨rfl, nothing_val⟩, fun _ _ => Iff.rfl, rfl⟩
      (fun b i hi ⟨ds, gone, hP, hg, hD⟩ => ?_) (fun b i hi _ => ?_)
    · obtain ⟨j, hj, vj⟩ := reads_succ (Nat.lt_trans hi (by decide))
      obtain ⟨n, hs, vs⟩ := revocation_slot (Nat.lt_of_lt_of_le hf (slots_le hw)) hi
      obtain ⟨v, hv, sv⟩ := spec_iff.mp (own_standing_spec hU o n h)
      have hx := filled_eq_state (s.view (refOf o) n.val)
      rw [← sv.state] at hx
      rw [show 4 - i.val = 4 - (i.val + 1) + 1 by omega, ← vs] at hD
      conv_rhs at hD => rw [planClose, hx]
      cases hb : stateFilled (entryStateOf v.state) with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hD
        refine ⟨b, j, ?_, vj, _, gone, hP.skip hi,
          fun q hq => (hg q hq).trans (revocation_gone hq ds 1).symm, ?_⟩
        · simp only [closing_loop.body, revocation_batch, hi, lift, hs, hv, is_filled_eq, hb, hj,
            bind_ok, Bool.false_eq_true, ↓reduceIte]
        · rw [hD, List.append_assoc, vs]; rfl
      | true =>
        rw [hb] at hx
        obtain ⟨-, he, -, hn⟩ := teardown_view hw hx
        simp only [hb, ↓reduceIte] at hD
        have hr : entryRefOf (refIn o n v.generation) =
            refAt (refOf o) n.val (s.view (refOf o) n.val).generation := by
          rw [entryRefOf_refIn, sv.generation]
        have hp : s.entryOf (entryRefOf (refIn o n v.generation)) = s.view (refOf o) n.val := by
          rw [hr]
          show (s.entry? (refOf o).slot.toNat (UInt16.ofNat n.val).toNat).getD default = _
          rw [hn, he]; rfl
        obtain ⟨a, ha, va⟩ := spec_iff.mp (above_spec hU h (refIn o n v.generation))
        rw [hp] at va
        obtain ⟨m, hm, vm⟩ := spec_iff.mp (left_spec va hP.2.deletions
          fun q hq => (hg q hq).trans (revocation_gone hq ds _).symm)
        obtain ⟨hu, hP'⟩ := hP.put hi ⟨refIn o n v.generation, m⟩
        refine ⟨_, j, ?_, vj, _, entryRefOf (refIn o n v.generation) :: gone, hP',
          fun q hq => ?_, ?_⟩
        · simp only [closing_loop.body, revocation_batch, hi, lift, hs, hv, is_filled_eq, hb,
            reference_in_eq, ha, hm, hu, hj, bind_ok, ↓reduceIte]
        · rw [List.mem_cons, List.map_append, List.mem_append, hg q hq]
          exact or_comm.trans (or_congr Iff.rfl List.mem_singleton.symm)
        · rw [hD, List.append_assoc, deletionOf, vm, hr, vs]; rfl
    · simp only [closing_loop.body, revocation_batch, hi, Nat.lt_irrefl, ↓reduceIte]
  obtain ⟨b, hb, ds, gone, hP, -, hD⟩ := spec_iff.mp hl
  refine spec_of_eq hb ?_
  rw [show planClose s (refOf o) first.val 4 [] = ds from hD.trans (List.append_nil ds)]
  exact hP.all

/-- `revocation::pending_target`: the reference of the lowest slot of the step
that is the target of a pending revocation, or none. -/
@[step] theorem pending_target_spec :
    capabilities.revocation.pending_target st ws o first ⦃ r => entryRefOf r =
      ((s.pendingTarget? (refOf o) first.val).map fun i =>
        refAt (refOf o) i (s.view (refOf o) i).generation).getD .none ⦄ := by
  obtain ⟨l, c⟩ := st
  have hx (n : Nat) := ownIn_val (i := n) o (h.entry o.slot.val n)
  have hl := slots_le hw
  have hs : capabilities.revocation.pending_target_loop l c ws o first 0#usize =
      ok ((((List.range' first.val 4).find? fun n =>
        (s.view (refOf o) n).state == .usable && (s.view (refOf o) n).revocation == .removing).map
          fun n => refIn o (scalarOf .U32 n) (ownIn (seenEntry ⟨l, c⟩ ws o.slot.val n) o).generation
        ).getD capabilities.EntryRef.NONE) := by
    unfold capabilities.revocation.pending_target_loop
    refine revocation_search (by rw [List.length_range']; decide) (fun i j hi hj => ?_)
      fun i hi => ?_ <;> rw [List.length_range'] at hi
    · obtain ⟨n, hs, vs⟩ := revocation_slot (Nat.lt_of_lt_of_le hf hl) hi
      simp only [pending_target_loop.body, revocation_batch, hi, lift, hs, own_standing_eq hU,
        standingOf, is_usable_eq, removing_eq, reference_in_eq, hj, bind_ok, ↓reduceIte,
        List.getElem_range', Nat.one_mul, ← vs, ← eq_scalarOf (Eq.refl n.val), (hx _).state,
        (hx _).revocation]
      cases (s.view (refOf o) n.val).state == .usable <;>
        cases (s.view (refOf o) n.val).revocation == .removing <;> rfl
    · simp only [pending_target_loop.body, revocation_batch, hi, Nat.lt_irrefl, ↓reduceIte]
  have hb : ((List.range' first.val 4).find? fun n => (s.view (refOf o) n).state == .usable &&
      (s.view (refOf o) n).revocation == .removing) = s.pendingTarget? (refOf o) first.val := by
    unfold State.pendingTarget? State.batch REVOKE_BATCH
    generalize hk : min 4 (s.slots - first.val) = k
    rw [show List.range' first.val 4 = List.range' first.val k ++
      List.range' (first.val + k) (4 - k) by rw [List.range'_append_1]; congr 1; omega,
      List.find?_append]
    refine (congrArg _ (List.find?_eq_none.2 fun n hn hu => ?_)).trans Option.or_none
    rw [List.mem_range'_1] at hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    have := (teardown_view hw (i := n) (process := refOf o) (by rw [Entry.filled, hu.1])).1
    omega
  refine spec_of_eq hs ?_
  rw [hb]
  cases hn : s.pendingTarget? (refOf o) first.val with
  | none => exact entryRefOf_none
  | some n =>
    have hm := List.mem_range'_1.1 (List.mem_of_find?_eq_some hn)
    show entryRefOf (refIn _ _ _) = refAt _ n _
    rw [entryRefOf_refIn, scalarOf_val (by show n < 2 ^ 32; omega), (hx n).generation]

end Reading

end Krepi.Proofs.Capabilities.Refinement
