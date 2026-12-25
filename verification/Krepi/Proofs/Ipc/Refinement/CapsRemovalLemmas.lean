module

public import Krepi.Proofs.Ipc.Refinement.CapsPlacingLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsRemovalPlanLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the deletion of a capability

- `unlink_eq`, `apply_eq` and `finish_eq` give each function on every path as
  the definitions of its writes, one after the other (`placeThen`). `delete_eq`
  gives `Tables::delete` as `deleteIn`, which stages every key and calls the
  release and the end also after a failure, whose error is then the result;
  `close_eq` gives `Tables::close` as such a deletion.
- `delete_spec`: in a run on a state, a deletion that releases nothing is
  `State.remove`, which succeeds; `delete_none` is a call without a deletion.
  Both go on from any run whose buffer has room.
- `tables_close_reply_spec`: the close of a reply capability.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open capabilities.removal (Deletion Removal)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf poolOf kindOf ownerOf slotOf keyOf)
open Krepi.Proofs.Objects (resolve_ok slot?_eq_some_iff)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (live_iff cap_bind_ok)
open Krepi.Proofs.Capabilities.RemoveLemmas (At)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-! ## The writes on every path -/

theorem removal_uncurry {α β γ : Type} (f : α → β → γ) (x : α × β) :
    uncurry f x = f x.1 x.2 := rfl

/-- The operator `?` between two writes, by the two outcomes of the first. -/
theorem removal_try {y : Written} {F : Checked Unit → objects.WriteSet → Result Written}
    {g : objects.WriteSet → Written} (h1 : ∀ u ws, F (.Ok u) ws = ok (g ws))
    (h2 : ∀ a ws, F (.Err a) ws = ok (.Err a, ws) := by
      intros; simp only [branch_err, from_residual_err, bind_ok]) :
    uncurry F y = ok (placeThen y g) := by
  obtain ⟨_ | _, _⟩ := y
  exacts [h1 _ _, h2 _ _]

section Functions

variable (ws : objects.WriteSet) (n : Removal) (C : capabilities.Changes)
  (plan : Checked (Option Removal)) (released : core.result.Result Unit objects.ObjectError)

/-- What the side before the deleted entry points to after it. -/
def removalHead : capabilities.EntryRef := if (entryRefOf n.first).isNone then n.next else n.first

/-- What the side after the deleted entry points to after it. -/
def removalTail : capabilities.EntryRef :=
  if (entryRefOf n.first).isNone then n.previous else n.last

/-- `removal::unlink`: the links of the siblings, the ancestor in the place of
one that is none, and of the first and the last child. -/
def unlinkIn : Written :=
  placeThen (if (entryRefOf n.previous).isNone
      then writeLink ws n.ancestor .FirstChild (removalHead n)
      else writeLink ws n.previous .Next (removalHead n)) fun ws =>
  placeThen (writeLink ws n.first .Previous n.previous) fun ws =>
  placeThen (writeLink ws n.last .Next n.next) fun ws =>
  if (entryRefOf n.next).isNone then writeLink ws n.ancestor .LastChild (removalTail n)
  else writeLink ws n.next .Previous (removalTail n)

theorem unlink_eq : capabilities.removal.unlink ws n = ok (unlinkIn ws n) := by
  have hi {α : Type} (c : Bool) (a b : α) :
      (if c = true then ok a else ok b) = ok (if c = true then a else b) := by cases c <;> rfl
  unfold capabilities.removal.unlink unlinkIn removalHead removalTail
  simp only [is_none_eq, link_eq, bind_ok, hi]
  cases (entryRefOf n.previous).isNone <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]
    repeat (refine removal_try fun _ _ => ?_; simp only [branch_ok, bind_ok])

/-- `removal::apply`: nothing for no deletion, the error of a refused call or of
the first failed stage, else the credit, the links, the end of the move and the entry emptied. -/
def applyIn (staged : List (core.result.Result Unit objects.ObjectError)) : Written :=
  match plan with
  | .Err a => (.Err a, ws)
  | .Ok none => (.Ok (), ws)
  | .Ok (some n) =>
    placeThen (allStaged staged, ws) fun ws =>
    placeThen (writeCredit ws (tableKey n.reference) .CapabilitySlots) fun ws =>
    placeThen (unlinkIn ws n) fun ws =>
    placeThen (writeLink ws n.source .Moving .NONE) fun ws =>
    writeEntry ws n.reference (deletedIn n.reference)

theorem apply_eq (staged : Slice (core.result.Result Unit objects.ObjectError)) :
    capabilities.removal.apply ws plan staged = ok (applyIn ws plan staged.val) := by
  rcases plan with (_ | n) | a
  · rfl
  · simp only [capabilities.removal.apply, applyIn, all_staged_eq, credit_eq, unlink_eq, link_eq,
      deleted_eq, write_eq, tableKey, bind_ok]
    cases allStaged staged.val with
    | Err a => simp only [branch_err, from_residual_err, bind_ok, placeThen]
    | Ok _ =>
      simp only [branch_ok, bind_ok, placeThen]
      repeat (refine removal_try fun _ _ => ?_; simp only [branch_ok, bind_ok])
  · rfl

/-- The count of the object after the deletion, in the changed counts. -/
def removalCount : Checked Unit × capabilities.Changes :=
  match n.count with
  | none => (.Ok (), C)
  | some c =>
    if placeFor C (poolIn n.kind) n.object.slot < 64 then
      (.Ok (), withCount C (poolIn n.kind) n.object.slot c)
    else (.Err (.Object .WriteSetFull), C)

/-- The credit of the released item to its owner, once `released` succeeded. -/
def removalCredit : Written :=
  match n.release with
  | none => (.Ok (), ws)
  | some item => placeThen (carriedIn released, ws) fun ws => writeCredit ws n.owner item

/-- `removal::finish`: the error of the call before it, nothing for no
deletion, and else the count and the credit of a release. -/
def finishIn (applied : Checked Unit) : Checked Unit × objects.WriteSet × capabilities.Changes :=
  match applied, plan with
  | .Err a, _ => (.Err a, ws, C)
  | .Ok _, .Err a => (.Err a, ws, C)
  | .Ok _, .Ok none => (.Ok (), ws, C)
  | .Ok _, .Ok (some n) =>
    match removalCount n C with
    | (.Err a, C) => (.Err a, ws, C)
    | (.Ok _, C) => ((removalCredit ws n released).1, (removalCredit ws n released).2, C)

theorem finish_eq (applied : Checked Unit) :
    capabilities.removal.finish ws C plan applied released =
      ok (finishIn ws C plan released applied) := by
  unfold capabilities.removal.finish finishIn removalCount removalCredit
  cases applied with
  | Err a => simp only [branch_err, from_residual_err, bind_ok]
  | Ok _ =>
  rcases plan with (_ | ⟨_, _, _, _, _, _, _, k, o, c, item, owner⟩) | a
  · simp only [branch_ok, bind_ok]
  · rcases item with _ | item <;> rcases released with _ | _ <;> rcases c with _ | c <;>
      simp only [branch_ok, branch_err, from_residual_err, bind_ok, object_pool_eq, change_eq,
        carried_eq, carriedIn, credit_eq, removal_uncurry, placeThen]
    all_goals
      by_cases hp : placeFor C (poolIn k) o.slot < 64 <;>
        simp only [hp, ↓reduceIte, branch_ok, branch_err, from_residual_err, bind_ok]
  · simp only [branch_ok, bind_ok]

end Functions

/-! ## `Tables::delete` on every path -/

/-- `Tables::delete` once its plan is known: the stages of the keys, the
writes, the release of the object and the end. -/
def deleteIn (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (plan : Checked (Option Removal)) (other : objects.WriteKey) :
    Result (Checked Unit × capabilities.Tables × objects.WriteSet) :=
  let y := placing_stages t ws (planKeys plan other)
  let z := applyIn y.2 plan y.1
  let r := releasedIn plan z.1
  Aeneas.Std.bind (objects.table.ObjectTable.release t z.2 r.1 r.2) fun x =>
    let u := finishIn x.2 T.changes plan x.1 z.1
    ok (u.1, { T with changes := u.2.2 }, u.2.1)

variable {t : objects.ObjectTable} {ws₀ ws : objects.WriteSet} {B : Krepi.Spec.Objects.WriteSet}
  {staged changed K : List Krepi.Spec.Objects.Key} {T : capabilities.Tables} {s v : State}
  {p i : Nat} {e : Entry} {n : Removal} {d : Deletion} {other : objects.WriteKey}

/-- `Tables::delete` for any deletion or error: `deleteIn` on the plan of the
entry `E` that the call reads, with its object, the owner and the count. -/
theorem delete_eq (hU : Usize64) (hB : StateRepr T t ws B s) (deletion : Checked Deletion)
    (other : objects.WriteKey) :
    ∃ E x y c, EntryVal E (deletingOf s deletion) ∧
      Agrees (slotOf · = ·) Objects.errorOf x
        (s.objects.resolve (refOf E.object) (objectKind (kindOf E.kind))) ∧
      Agrees (slotOf · = ·) Objects.errorOf y
        (s.objects.resolve (refOf (holderIn x)) .process) ∧
      c.val = s.countAt (poolOf (poolIn E.kind)) E.object.slot.val ∧
      capabilities.Tables.delete T t ws deletion other =
        deleteIn T t ws (planIn s deletion E x y c) other := by
  have h := run_start hB
  have hr := reads_of_run h
  obtain ⟨E, hE, vE⟩ := spec_iff.mp (deleting_spec deletion hU hr)
  obtain ⟨x₀, hx₀, vx₀⟩ := spec_iff.mp (resolve_spec t E.object (objectKindIn E.kind))
  rw [kindOf_objectKindIn] at vx₀
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (object_spec ws E.object h.repr vx₀)
  obtain ⟨y₀, hy₀, vy₀⟩ := spec_iff.mp (resolve_spec t (holderIn x) .Process)
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (object_spec (k := .Process) ws (holderIn x) h.repr vy₀)
  obtain ⟨c, hc, vc⟩ := spec_iff.mp (current_spec (p := poolIn E.kind) (i := E.object.slot) T t)
  rw [h.tables.count_eq] at vc
  refine ⟨E, x, y, c, vE, vx, vy, vc, ?_⟩
  unfold capabilities.Tables.delete
  simp only [entries_eq, stored_eq, hE, object_kind_eq, hx₀, hx, object_pool_eq,
    capability_count_eq, hc, holder_eq, hy₀, hy, plan_eq _ _ _ _ hU hr, bind_ok]
  generalize planIn s deletion E x y c = plan
  obtain ⟨a, ha, va⟩ := spec_iff.mp (keys_spec plan other)
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, hk⟩ : ∃ k0 k1 k2 k3 k4 k5 k6 k7 k8 k9,
      planKeys plan other = [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9] := by
    rcases plan with (_ | _) | _ <;> exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  have hi (j : Usize) (hj : j.val < 10 := by decide) : Array.index_usize a j =
      ok ([k0, k1, k2, k3, k4, k5, k6, k7, k8, k9].getD j.val other) := by
    have hl : j.val < a.val.length := by rw [a.property]; exact hj
    rw [index_usize_eq a j hl, ← hk, ← va]
    exact congrArg ok (List.getD_eq_getElem a.val other hl).symm
  have hs (ws : objects.WriteSet) (k : objects.WriteKey) :
      objects.write_set.WriteSet.stage ws t k = ok (placing_stage t ws k) := stage_eq ws t k hU
  simp only [ha, hi 0#usize, hi 1#usize, hi 2#usize, hi 3#usize, hi 4#usize, hi 5#usize,
    hi 6#usize, hi 7#usize, hi 8#usize, hi 9#usize, hs, lift, apply_eq, released_eq, finish_eq,
    bind_ok, removal_uncurry, Array.val_to_slice, Array.make_val, deleteIn, hk, placing_stages]
  rfl

/-! ## The writes in a run -/

/-- The write of a link of the entry of `r` or, for none, of that of `a`. -/
theorem run_either (h : Run t ws₀ staged changed T ws s) {r a o : capabilities.EntryRef}
    (f g : capabilities.entry.EntryLink)
    (hr : (entryRefOf r).isNone = true ∨ s.live (entryRefOf r) = true)
    (ha : (entryRefOf a).isNone = true ∨ s.live (entryRefOf a) = true)
    (kr : (entryRefOf r).isNone = true ∨
      keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed)
    (ka : (entryRefOf a).isNone = true ∨
      keyOf (entryKey a) ∈ staged ∧ keyOf (entryKey a) ∈ changed) :
    ∃ ws', (if (entryRefOf r).isNone then writeLink ws a f o else writeLink ws r g o) =
        (.Ok (), ws') ∧ Run t ws₀ staged changed T ws'
      (if (entryRefOf r).isNone then s.update (entryRefOf a) (relinked f (entryRefOf o))
        else s.update (entryRefOf r) (relinked g (entryRefOf o))) := by
  cases hn : (entryRefOf r).isNone <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact run_link h g hr kr
  · exact run_link h f ha ka

theorem run_unlink (h : Run t ws₀ staged changed T ws s) (hn : (aroundIn n).In s)
    (hk : ∀ r ∈ [n.previous, n.next, n.first, n.last, n.ancestor], (entryRefOf r).isNone = true ∨
      keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) :
    ∃ ws', unlinkIn ws n = (.Ok (), ws') ∧
      Run t ws₀ staged changed T ws' ((aroundIn n).unlink s) := by
  simp only [List.forall_mem_cons] at hk
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := hk
  have hh : entryRefOf (removalHead n) = (aroundIn n).head := apply_ite entryRefOf _ _ _
  have ht : entryRefOf (removalTail n) = (aroundIn n).tail := apply_ite entryRefOf _ _ _
  obtain ⟨ws1, e1, h1⟩ := run_either (r := n.previous) (a := n.ancestor) (o := removalHead n) h
    .FirstChild .Next hn.previous hn.ancestor k1 k5
  rw [hh] at h1
  have i1 := hn.congr (Around.linkHead_live (aroundIn n) s)
  obtain ⟨ws2, e2, h2⟩ := run_link (r := n.first) (other := n.previous) h1 .Previous i1.first k3
  have i2 := i1.congr (Around.linkFirst_live (aroundIn n) _)
  obtain ⟨ws3, e3, h3⟩ := run_link (r := n.last) (other := n.next) h2 .Next i2.last k4
  have i3 := i2.congr (Around.linkLast_live (aroundIn n) _)
  obtain ⟨ws4, e4, h4⟩ := run_either (r := n.next) (a := n.ancestor) (o := removalTail n) h3
    .LastChild .Previous i3.next i3.ancestor k2 k5
  rw [ht] at h4
  exact ⟨ws4, by rw [unlinkIn, e1, placeThen, e2, placeThen, e3, placeThen, e4], h4⟩

/-- The writes of a plan whose keys are staged: the state before the count. -/
theorem run_apply (h : Run t ws₀ staged changed T ws s) (hR : Quiet s p i e)
    (hP : PlanFor s p i e n) (hk : ∀ k ∈ planKeys (.Ok (some n)) other,
      keyOf k ∈ staged ∧ keyOf k ∈ changed)
    {l : List (core.result.Result Unit objects.ObjectError)} (hl : allStaged l = .Ok ()) :
    ∃ ws' v, applyIn ws (.Ok (some n)) l = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws' v ∧
      Credited s v p ∧ s.remove p i = v.dropCount e := by
  obtain ⟨s₁, hc, ht, hcr, hd⟩ := quiet_order hR
  have hN := hR.names
  have hp : n.reference.process.val = p := by
    rw [← word32_toNat, ← entryRefOf_process, hP.reference]; exact hN.1
  have hr (r : capabilities.EntryRef)
      (hm : keyOrTable n.reference r ∈ planKeys (.Ok (some n)) other) :
      (entryRefOf r).isNone ∨ keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed := by
    unfold keyOrTable at hm
    cases hn : (entryRefOf r).isNone with
    | true => exact Or.inl rfl
    | false => rw [hn, ite_eq_right Bool.false_ne_true] at hm; exact Or.inr (hk _ hm)
  have ka := hr n.ancestor (by simp only [planKeys, List.mem_cons, true_or, or_true])
  have hi : (aroundIn n).In s := hP.around ▸ aroundOf_in s (e.ref p i) e
  have hi₁ := hi.congr (CapFrameLemmas.live_of_tables ht)
  have h1 := run_credit h (p := n.reference.process) .CapabilitySlots
    (hk (tableKey n.reference) (by simp only [planKeys, List.mem_cons, true_or, or_true]))
  rw [hp, show s.withRecord p (·.credit (quotaItemOf .CapabilitySlots) 1 .ordinary) = .ok s₁
    from hc] at h1
  obtain ⟨ws1, e1, h1⟩ := h1
  obtain ⟨ws2, e2, h2⟩ := run_unlink h1 hi₁ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨hr _ ?_, hr _ ?_, hr _ ?_, hr _ ?_, ka⟩ <;>
      simp only [planKeys, List.mem_cons, true_or, or_true])
  have hu := Around.unlink_live (aroundIn n) s₁
  have hs : entryRefOf n.source = entryRefOf n.ancestor ∨ entryRefOf n.source = .none := by
    have h5 : s.nearest e.path = entryRefOf n.ancestor := congrArg Around.ancestor hP.around
    have h6 : sourceOf s (e.ref p i) e = entryRefOf n.source := congrArg Around.source hP.around
    rw [← h5, ← h6]; exact sourceOf_cases _ _ _
  obtain ⟨ws3, e3, h3⟩ := run_link (r := n.source) (other := .NONE) h2 .Moving
    (hi₁.congr hu).source (by
      rcases hs with hs | hs
      · rw [keyOf_entryKey, hs, ← keyOf_entryKey]; exact ka
      · rw [hs]; exact Or.inl rfl)
  rw [entryRefOf_none] at h3
  obtain ⟨-, E₀, hE₀, -⟩ := live_iff.mp ((congrFun ((Around.endMove_live (aroundIn n) _).trans
    (hu.trans (CapFrameLemmas.live_of_tables ht))) (e.ref p i)).trans hR.live)
  rw [State.deref?, hN.1, hN.2] at hE₀
  obtain ⟨ws4, e4, h4⟩ := run_write h3 (r := n.reference) (p := p) (i := i)
    (by rw [hP.reference, EntryRef.key, hN.1, hN.2])
    (hk _ (by simp only [planKeys, List.mem_cons, true_or])) hE₀ (deletedIn_val hP.reference)
  exact ⟨ws4, _, by simp only [applyIn, hl, placeThen, tableKey, e1, e2, e3, e4],
    by unfold emptied; rw [hP.around]; exact h4, credited_emptied hcr i e, hd⟩

/-- The release that the code asks of no object is refused. -/
theorem run_nowhere (h : Run t ws₀ staged changed T ws s) (k : objects.ObjectKind)
    (hk : ∀ q, (kindOf k).pool? = some q → s.objects.numberNat q ≠ 0) :
    objects.table.ObjectTable.release t ws nowhere k = ok (.Err .WrongPool, ws) := by
  obtain ⟨B, hB⟩ := h.repr
  refine release_refused t ws nowhere k fun q hq => ?_
  rw [Krepi.Spec.Objects.ObjectTable.numberNat, ← (state_frame hB).2]
  exact hk q hq

/-- The end of a plan whose writes are done: the count of the object. -/
theorem run_finish (h : Run t ws₀ staged changed T ws v) (hR : Quiet s p i e)
    (hP : PlanFor s p i e n) (hk : keyOf (.Slot (poolIn n.kind) n.object.slot) ∈ staged)
    (hc : Credited s v p) (released : core.result.Result Unit objects.ObjectError) :
    ∃ u C, v.dropCount e = .ok u ∧
      finishIn ws T.changes (.Ok (some n)) released (.Ok ()) = (.Ok (), ws, C) ∧
      Run t ws₀ staged changed { T with changes := C } ws u := by
  cases hm : countAfter s e with
  | none =>
    have h0 := Option.map_eq_none_iff.1 (hP.count.trans hm)
    exact ⟨v, T.changes, drop_none hc hm,
      by simp only [finishIn, removalCount, removalCredit, h0, hP.release], h⟩
  | some m =>
    obtain ⟨q, hq, hd⟩ := drop_some hc hm hR.quiet
    obtain ⟨_, sl, hq₁, hr, -⟩ := countAfter_some.1 hm
    obtain ⟨_, hq₂, -, hsl, -⟩ := resolve_ok hr
    cases hq.symm.trans hq₁
    cases hq.symm.trans hq₂
    have hs : e.object.slot.toNat = n.object.slot.val := by rw [← hP.object, refOf_slot_toNat]
    have hi : n.object.slot.val < (v.counts.get q).length := by
      rw [hc.counts, hR.wf.2.2.2.1 q (by cases q <;> decide), ← hs]
      exact (slot?_eq_some_iff.1 hsl).1
    obtain ⟨c, hn, rfl⟩ := Option.map_eq_some_iff.1 (hP.count.trans hm)
    obtain rfl : poolOf (poolIn n.kind) = q := by
      rw [← hP.kind] at hq; cases hk : n.kind <;> rw [hk] at hq <;> cases hq <;> rfl
    obtain ⟨B, h1, hb, h2⟩ := run_changes h
    obtain ⟨h3, h4⟩ := changesShaped_withCount (p := poolIn n.kind) (i := n.object.slot) h1 h2
      (hb ▸ h.held hk)
    refine ⟨_, withCount T.changes (poolIn n.kind) n.object.slot c, hd, by
      simp only [finishIn, removalCount, removalCredit, hn, h3, ↓reduceIte, hP.release], ?_⟩
    rw [hs]
    exact run_setCount h hi rfl (readCount_withCount T t c h3) hb (h4 c)

/-! ## `Tables::delete` in a run -/

/-- `Tables::delete` of a live entry that releases nothing: it succeeds, as `State.remove` does,
with the items of the deletion staged and changed. -/
theorem delete_spec (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (hk : ∀ k ∈ s.removeKeys p i, itemKey k ∈ K)
    (hR : Quiet s p i e) (h1 : entryRefOf d.reference = e.ref p i)
    (h2 : entryRefOf d.ancestor = s.nearest e.path) :
    ∃ u T' ws', s.remove p i = .ok u ∧
      capabilities.Tables.delete T t ws (.Ok d) other = ok (.Ok (), T', ws') ∧
      Run t ws₀ ((s.removeKeys p i).map itemKey ++ staged)
        ((s.removeKeys p i).map itemKey ++ changed) T' ws' u := by
  obtain ⟨B, hB⟩ := h.repr
  obtain ⟨E, x, y, c, vE, vx, -, vc, hd⟩ := delete_eq hU hB (.Ok d) other
  rw [deletingOf_at hR.toAt h1] at vE
  obtain ⟨n, hp, hP⟩ := plan_for (y := y) hR vE h1 h2 vx vc
  have hm (k : objects.WriteKey) (hk : k ∈ planKeys (.Ok (some n)) other) :
      keyOf k ∈ (s.removeKeys p i).map itemKey :=
    (mem_plan_keys other hP hR _).mp (List.mem_map_of_mem hk)
  obtain ⟨ws₁, hst, h'⟩ := run_stages hU hr (planKeys (.Ok (some n)) other) h hs fun k hk' => by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hm k hk')
    exact he ▸ hk a ha
  replace h' := run_congr (staged' := (s.removeKeys p i).map itemKey ++ staged)
    (changed' := (s.removeKeys p i).map itemKey ++ changed) h'
    (fun k => by rw [List.mem_append, List.mem_append, mem_plan_keys other hP hR])
    fun k => List.mem_append_right _
  have hk' : ∀ k ∈ planKeys (.Ok (some n)) other,
      keyOf k ∈ (s.removeKeys p i).map itemKey ++ staged ∧
        keyOf k ∈ (s.removeKeys p i).map itemKey ++ changed :=
    fun k hk => ⟨List.mem_append_left _ (hm k hk), List.mem_append_left _ (hm k hk)⟩
  obtain ⟨hl, hw⟩ := placing_stages_of hU _ hst
  obtain ⟨ws₂, v, e1, h3, hc, hv⟩ := run_apply h' hR hP hk' hl
  have hx := run_nowhere h3 n.kind fun q hq => by
    rw [Krepi.Spec.Objects.ObjectTable.numberNat, hc.frame.1]; exact hR.refused q (hP.kind ▸ hq)
  obtain ⟨u, C, hu, e2, h4⟩ := run_finish h3 hR hP
    (hk' _ (by simp only [planKeys, List.mem_cons, true_or, or_true])).1 hc (.Err .WrongPool)
  exact ⟨u, _, ws₂, hv.trans hu, by
    rw [hd, hp]
    simp only [deleteIn, hw, e1, releasedIn, hP.release, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hx, bind_ok, e2], h4⟩

/-- `Tables::delete` of no deletion or of a call that failed: its error or a success, with `other`
staged as it is and nothing else. -/
theorem delete_none (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (ho : keyOf other ∈ K) {a : Checked Deletion}
    (ha : ∀ d, a = .Ok d → (entryRefOf d.reference).isNone = true) :
    ∃ ws', capabilities.Tables.delete T t ws a other = ok (mapOk (fun _ => ()) a, T, ws') ∧
      Run t ws₀ (keyOf other :: staged) changed T ws' s := by
  obtain ⟨B, hB⟩ := h.repr
  obtain ⟨E, x, y, c, -, -, -, -, he⟩ := delete_eq hU hB a other
  obtain ⟨ws', hst, h'⟩ := run_stages hU hr (List.replicate 10 other) h hs
    fun k hk => List.eq_of_mem_replicate hk ▸ ho
  have hw := (placing_stages_of hU _ hst).2
  have hx := run_nowhere h' .Endpoint fun q hq => by cases hq; exact Nat.succ_ne_zero _
  refine ⟨ws', ?_, run_congr h' (fun k => by
    simp only [List.map_replicate, List.mem_append, List.mem_replicate, List.mem_cons]
    exact or_congr_left (and_iff_right (by decide))) fun _ => id⟩
  rw [he]
  cases a with
  | Err a => simp only [planIn, deleteIn, planKeys, hw, applyIn, releasedIn,
      hx, bind_ok, finishIn, mapOk]
  | Ok d => simp only [planIn, ha d rfl, ↓reduceIte, deleteIn, planKeys, hw,
      applyIn, releasedIn, hx, bind_ok, finishIn, mapOk]

/-! ## `Tables::close` -/

/-- The checks of a close are among those of a lookup. -/
theorem resolve_close_of_lookup {caller : Krepi.Spec.Objects.ObjectRef} {hd : UInt64}
    {k : Krepi.Spec.Objects.Kind} {rights : UInt8}
    {f : Found} (h : s.lookup caller hd k rights = .ok f) :
    ∃ i e, s.resolveHandle caller hd .close = .ok (i, e) ∧ e.kind = k := by
  unfold State.lookup at h
  obtain ⟨⟨i, e⟩, hz, -⟩ := cap_bind_ok.1 h
  refine ⟨i, e, ?_⟩
  rw [resolveHandle_eq] at hz ⊢
  simp only [checksOf, namedChecks, settledChecks, checked, List.cons_append, List.nil_append,
    Checks.lookup, Checks.close, Option.any_some, Option.any_none, Rights.holds, Nat.zero_and,
    BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
    Bool.true_and] at hz ⊢
  grind [exceptOf]

/-- `Tables::close` on every path: the deletion of what its checks give. -/
theorem close_eq (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (caller : objects.ObjectRef) (handle : capabilities.Handle) :
    capabilities.Tables.close T t ws caller handle =
      Aeneas.Std.bind (capabilities.lookup.close ⟨t.capability_tables, T.slots⟩ ws caller handle)
        fun r => capabilities.Tables.delete T t ws r (.Slot .Process caller.slot) := by
  unfold capabilities.Tables.close
  simp only [entries_eq, stored_eq, bind_ok]

/-- The close of a reply capability, whose reference counts for no object: it succeeds, and of
the object table it changes the record of the process of the table alone. -/
theorem tables_close_reply_spec (hU : Usize64) (hB : StateRepr T t ws B s)
    {caller : objects.ObjectRef} {handle : capabilities.Handle} {rights : UInt8} {f : Found}
    (hroom : RoomFor ws ((s.closeKeys (refOf caller) (word64 handle)).map itemKey))
    (hw : s.WellFormed) (hl : s.LinksMatch) (hu : s.UsageCovers)
    (hf : s.lookup (refOf caller) (word64 handle) .reply rights = .ok f) :
    ∃ u, s.close (refOf caller) (word64 handle) = .ok u ∧ Credited s u caller.slot.val ∧
      capabilities.Tables.close T t ws caller handle ⦃ r T' ws' =>
        r = .Ok () ∧ (∃ B', StateRepr T' t ws' B' u) ∧
          Kept ws ws' ((s.closeKeys (refOf caller) (word64 handle)).map itemKey) ∧
          ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨
            k ∈ (s.closeKeys (refOf caller) (word64 handle)).map itemKey ⦄ := by
  obtain ⟨i, e, hz, hk⟩ := resolve_close_of_lookup hf
  obtain ⟨rfl, -, he, hep, hst, -⟩ := CloseLemmas.resolveHandle_ok hz
  rw [refOf_slot_toNat] at he
  have h := run_start hB
  obtain ⟨r, hr, vr⟩ := spec_iff.mp (close_spec (caller := caller) (h := handle) hU
    (reads_of_run h))
  rw [hz] at vr
  cases r with
  | Err _ => exact vr.elim
  | Ok d =>
  obtain ⟨-, h1, h2⟩ := vr
  have hn : countAfter s e = none := by unfold countAfter; rw [hk]; rfl
  have hQ : Quiet s caller.slot.val (Handle.slot (word64 handle)) e :=
    { wf := hw, entry := he, filled := by rw [Entry.filled, hst], links := hl, usage := hu
      quiet := by rw [releasedAfter, hn]; rfl
      refused := fun q hq => by rw [hk] at hq; cases hq }
  have href : entryRefOf d.reference = e.ref caller.slot.val (Handle.slot (word64 handle)) := by
    rw [h1, Entry.ref, refAt, hep, ← refOf_slot_toNat, UInt32.ofNat_toNat]
  have hkeys : s.closeKeys (refOf caller) (word64 handle) =
      s.removeKeys caller.slot.val (Handle.slot (word64 handle)) := by
    rw [State.closeKeys, refOf_slot_toNat]
  rw [hkeys] at hroom ⊢
  obtain ⟨u, T', ws', hu, hd, h'⟩ := delete_spec (other := .Slot .Process caller.slot) hU h hroom
    (List.forall_mem_nil _) (fun k hk => List.mem_map_of_mem hk) hQ href h2
  have hc : Credited s u caller.slot.val := by
    obtain ⟨s₁, -, -, hc, ho⟩ := quiet_order hQ
    replace hc := credited_emptied hc (Handle.slot (word64 handle)) e
    cases hu.symm.trans (ho.trans (drop_none hc hn))
    exact hc
  refine ⟨u, by rw [State.close, hz, ← hu, ← refOf_slot_toNat]; rfl, hc,
    spec_of_eq (by rw [close_eq, hr, bind_ok, hd]) ⟨rfl, h'.repr, ?_, ?_⟩⟩
  · simpa only [List.append_nil] using h'.kept
  · simpa only [List.append_nil] using h'.keys

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
