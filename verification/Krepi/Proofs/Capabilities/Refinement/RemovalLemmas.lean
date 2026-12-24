module

public import Krepi.Statements.Capabilities.Deletion
public import Krepi.Proofs.Capabilities.Refinement.CountsLemmas
public import Krepi.Proofs.Capabilities.Refinement.RemovalPlanLemmas
public import Krepi.Proofs.Capabilities.Refinement.WritingLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.Refinement.LookupLemmas
import Krepi.Proofs.Capabilities.Refinement.PlanSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.TeardownSpecLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Capabilities: the deletion of an entry

The writes of a deletion (`removal.rs`), `Tables::delete`, which the entries
that delete share, and `Tables::close`.

- `unlink_eq`, `apply_eq` and `finish_eq` give each function on every path as
  the definitions of its writes, one after the other (`afterOk`): the first
  that fails ends the function with its error. `delete_eq` gives
  `Tables::delete` as `deleteIn`, which stages every key and calls the release
  and the end also after a failure, whose error is then the result.
- `delete_spec`: in a run on a state, the deletion of a live entry is
  `State.remove`, or it fails, since the process that owns the object is not
  live, before it changes a copy. `delete_none` and `delete_err` are the calls
  without a deletion. All three go on from any run whose buffer has room.
- `tables_close_spec` proves `TablesClose`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open capabilities.removal (Deletion Removal)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf poolOf kindOf ownerOf slotOf keyOf)
open Krepi.Proofs.Objects (resolve_ok slot?_eq_some_iff)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (live_iff)
open Krepi.Proofs.Capabilities.RemoveLemmas (At)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The writes on every path -/

/-- The write `g` on the buffer that the write `y` left, unless `y` failed. -/
def afterOk (y : Written) (g : objects.WriteSet → Written) : Written :=
  match y with
  | (.Ok _, ws) => g ws
  | (.Err a, ws) => (.Err a, ws)

theorem afterOk_ok (u : Unit) (ws : objects.WriteSet) (g : objects.WriteSet → Written) :
    afterOk (.Ok u, ws) g = g ws := rfl

theorem removal_uncurry {α β γ : Type} (f : α → β → γ) (x : α × β) :
    uncurry f x = f x.1 x.2 := rfl

/-- The operator `?` between two writes, by the two outcomes of the first. -/
theorem removal_try {y : Written} {F : Checked Unit → objects.WriteSet → Result Written}
    {g : objects.WriteSet → Written} (h1 : ∀ u ws, F (.Ok u) ws = ok (g ws))
    (h2 : ∀ a ws, F (.Err a) ws = ok (.Err a, ws) := by
      intros; simp only [branch_err, from_residual_err, bind_ok]) :
    uncurry F y = ok (afterOk y g) := by
  obtain ⟨_ | _, _⟩ := y
  · exact h1 _ _
  · exact h2 _ _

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
  afterOk (if (entryRefOf n.previous).isNone
      then writeLink ws n.ancestor .FirstChild (removalHead n)
      else writeLink ws n.previous .Next (removalHead n)) fun ws =>
  afterOk (writeLink ws n.first .Previous n.previous) fun ws =>
  afterOk (writeLink ws n.last .Next n.next) fun ws =>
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
    afterOk (allStaged staged, ws) fun ws =>
    afterOk (writeCredit ws (tableKey n.reference) .CapabilitySlots) fun ws =>
    afterOk (unlinkIn ws n) fun ws =>
    afterOk (writeLink ws n.source .Moving .NONE) fun ws =>
    writeEntry ws n.reference (deletedIn n.reference)

theorem apply_eq (staged : Slice (core.result.Result Unit objects.ObjectError)) :
    capabilities.removal.apply ws plan staged = ok (applyIn ws plan staged.val) := by
  rcases plan with (_ | n) | a
  · rfl
  · simp only [capabilities.removal.apply, applyIn, all_staged_eq, credit_eq, unlink_eq, link_eq,
      deleted_eq, write_eq, tableKey, bind_ok]
    cases allStaged staged.val with
    | Err a => simp only [branch_err, from_residual_err, bind_ok, afterOk]
    | Ok _ =>
      simp only [branch_ok, bind_ok, afterOk_ok]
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
  | some item => afterOk (carriedIn released, ws) fun ws => writeCredit ws n.owner item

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
        carried_eq, carriedIn, credit_eq, removal_uncurry, afterOk]
    all_goals
      by_cases hp : placeFor C (poolIn k) o.slot < 64 <;>
        simp only [hp, ↓reduceIte, branch_ok, branch_err, from_residual_err, bind_ok]
  · simp only [branch_ok, bind_ok]

end Functions

/-! ## `Tables::delete` on every path -/

section Stages

variable (t : objects.ObjectTable)

/-- `WriteSet::stage`: the key held already, no room for it, or added at the end. -/
def removalStage (ws : objects.WriteSet) (k : objects.WriteKey) :
    core.result.Result Unit objects.ObjectError × objects.WriteSet :=
  if keyOf k ∈ keysOf ws then (.Ok (), ws)
  else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws) else (.Ok (), pushItem t ws k)

/-- The stages of the keys one after the other, whatever each gives. -/
def removalStages : objects.WriteSet → List objects.WriteKey →
    List (core.result.Result Unit objects.ObjectError) × objects.WriteSet
  | ws, [] => ([], ws)
  | ws, k :: ks => ((removalStage t ws k).1 :: (removalStages (removalStage t ws k).2 ks).1,
      (removalStages (removalStage t ws k).2 ks).2)

variable {t}

theorem removalStages_of (hU : Usize64) {ks : List objects.WriteKey} :
    ∀ {ws ws' : objects.WriteSet}, Stages t ws ks ws' →
      removalStages t ws ks = (List.replicate ks.length (.Ok ()), ws') := by
  induction ks with
  | nil => intro ws ws' h; rw [show ws' = ws from h]; rfl
  | cons k ks ih =>
    intro ws ws' h
    obtain ⟨u, hu, h⟩ := h
    have hk : removalStage t ws k = (.Ok (), u) :=
      ok.injEq.mp ((stage_eq ws t k hU).symm.trans hu)
    simp only [removalStages, hk, ih h, List.length_cons, List.replicate_succ]

end Stages

/-- `Tables::delete` once its plan is known: the stages of the keys, the
writes, the release of the object and the end. -/
def deleteIn (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (plan : Checked (Option Removal)) (other : objects.WriteKey) :
    Result (Checked Unit × capabilities.Tables × objects.WriteSet) :=
  let y := removalStages t ws (planKeys plan other)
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
      objects.write_set.WriteSet.stage ws t k = ok (removalStage t ws k) := stage_eq ws t k hU
  simp only [ha, hi 0#usize, hi 1#usize, hi 2#usize, hi 3#usize, hi 4#usize, hi 5#usize,
    hi 6#usize, hi 7#usize, hi 8#usize, hi 9#usize, hs, lift, apply_eq, released_eq, finish_eq,
    bind_ok, removal_uncurry, Array.val_to_slice, Array.make_val, deleteIn, hk, removalStages]
  rfl

/-! ## The writes in a run -/

/-- No pool of a table has the number of `nowhere`. -/
theorem nowhere_pool {o : Krepi.Spec.Objects.ObjectTable} (h : o.WellFormed)
    (q : Krepi.Spec.Objects.Pool) : o.numberNat q ≠ nowhere.pool.val := by
  have h1 := h.2.1
  show o.first.toNat + q.offset ≠ 0
  omega

/-- The error of a deletion is not one of the write phase. -/
theorem remove_error (hR : Removable s p i e) {a : CapabilityError}
    (h : s.remove p i = .error a) (o : Krepi.Spec.Objects.ObjectError) : a ≠ .object o := by
  rcases remove_result hR with ⟨u, hu, -⟩ | ⟨item, q, sl, r, b, -, h2, h3⟩
  · rw [hu] at h; cases h
  · rw [h3] at h; cases h; exact resolve_error h2 o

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
  exact ⟨ws4, by rw [unlinkIn, e1, afterOk_ok, e2, afterOk_ok, e3, afterOk_ok, e4], h4⟩

/-- The writes of a plan whose keys are staged: the state before the count. -/
theorem run_apply (h : Run t ws₀ staged changed T ws s) (hR : Removable s p i e)
    (hP : PlanFor s p i e n) (hk : ∀ k ∈ planKeys (.Ok (some n)) other,
      keyOf k ∈ staged ∧ keyOf k ∈ changed)
    {l : List (core.result.Result Unit objects.ObjectError)} (hl : allStaged l = .Ok ()) :
    ∃ ws' v, applyIn ws (.Ok (some n)) l = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws' v ∧
      Credited s v p ∧ s.remove p i = v.dropCount e := by
  obtain ⟨s₁, hc, ht, hcr, hd⟩ := remove_order hR
  have hN := hR.toAt.names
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
    (hu.trans (CapFrameLemmas.live_of_tables ht))) (e.ref p i)).trans hR.toAt.live)
  rw [State.deref?, hN.1, hN.2] at hE₀
  obtain ⟨ws4, e4, h4⟩ := run_write h3 (r := n.reference) (p := p) (i := i)
    (by rw [hP.reference, EntryRef.key, hN.1, hN.2])
    (hk _ (by simp only [planKeys, List.mem_cons, true_or])) hE₀ (deletedIn_val hP.reference)
  exact ⟨ws4, _, by simp only [applyIn, hl, afterOk_ok, tableKey, e1, e2, e3, e4],
    by unfold emptied; rw [hP.around]; exact h4, credited_emptied hcr i e, hd⟩

/-- The release and the end of a plan whose writes are done. -/
theorem run_finish (h : Run t ws₀ staged changed T ws v) (hR : Removable s p i e)
    (hP : PlanFor s p i e n) (hk : ∀ k ∈ planKeys (.Ok (some n)) other,
      keyOf k ∈ staged ∧ keyOf k ∈ changed) (hc : Credited s v p) {u : State}
    (hu : v.dropCount e = .ok u) :
    ∃ x ws₁ ws' C, objects.table.ObjectTable.release t ws (releasedIn (.Ok (some n)) (.Ok ())).1
        (releasedIn (.Ok (some n)) (.Ok ())).2 = ok (x, ws₁) ∧
      finishIn ws₁ T.changes (.Ok (some n)) x (.Ok ()) = (.Ok (), ws', C) ∧
      Run t ws₀ staged changed { T with changes := C } ws' u := by
  have hw := (hc.table hR.table).wf
  have hs : e.object.slot.toNat = n.object.slot.val := by rw [← hP.object, refOf_slot_toNat]
  have hkS := hk (.Slot (poolIn n.kind) n.object.slot)
    (by simp only [planKeys, List.mem_cons, true_or, or_true])
  have hcount {w : State} {ws₁ : objects.WriteSet} (h' : Run t ws₀ staged changed T ws₁ w)
      (hw' : w.counts = s.counts) {m : Nat} {q : Krepi.Spec.Objects.Pool}
      (hm : countAfter s e = some m) (hq : e.kind.pool? = some q) :
      ∃ C, removalCount n T.changes = (.Ok (), C) ∧ Run t ws₀ staged changed
        { T with changes := C } ws₁ (w.setCount q e.object.slot.toNat m) := by
    obtain ⟨_, sl, hq₁, hr, -⟩ := countAfter_some.1 hm
    obtain ⟨_, hq₂, -, hsl, -⟩ := resolve_ok hr
    cases hq.symm.trans hq₂
    have hi : n.object.slot.val < (w.counts.get q).length := by
      rw [hw', hR.wf.2.2.2.1 q (by cases q <;> decide), ← hs]
      exact (slot?_eq_some_iff.1 hsl).1
    obtain ⟨c, hn, rfl⟩ := Option.map_eq_some_iff.1 (hP.count.trans hm)
    obtain rfl := pool_of_kind n.kind (hP.kind ▸ hq)
    obtain ⟨B, h1, hb, h2⟩ := run_changes h'
    obtain ⟨h3, h4⟩ := changesShaped_withCount (p := poolIn n.kind) (i := n.object.slot) h1 h2
      (hb ▸ h'.held hkS.1)
    refine ⟨withCount T.changes (poolIn n.kind) n.object.slot c, by
      simp only [removalCount, hn, h3, ↓reduceIte], ?_⟩
    rw [hs]
    exact run_setCount h' hi rfl (readCount_withCount T t c h3) hb (h4 c)
  have ho := hP.owner
  have hl := hP.release
  cases hn : n.release with
  | none =>
    rw [hn] at hl
    obtain ⟨⟨x, ws₁⟩, hx, -, hws⟩ := spec_iff.mp (run_release_refused h hw (r := nowhere)
      (k := n.kind) fun q _ => nowhere_pool hw q)
    obtain rfl : ws = ws₁ := hws.symm
    rw [show releasedIn (.Ok (some n)) (.Ok ()) = (nowhere, n.kind) by
      simp only [releasedIn, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]]
    cases hm : countAfter s e with
    | none =>
      cases (drop_none hc hm).symm.trans hu
      have h0 := Option.map_eq_none_iff.1 (hP.count.trans hm)
      exact ⟨x, ws, ws, T.changes, hx, by simp only [finishIn, removalCount, removalCredit, h0,
        hn], h⟩
    | some m =>
      obtain ⟨q, hq, hd⟩ := drop_some hc hm hl.symm
      cases hd.symm.trans hu
      obtain ⟨C, e1, h1⟩ := hcount h hc.counts hm hq
      exact ⟨x, ws, ws, C, hx, by simp only [finishIn, e1, removalCredit, hn], h1⟩
  | some item =>
    rw [hn] at ho
    obtain ⟨q, sl, w, hr, hw₁, hlive⟩ := ho
    obtain ⟨hsl, sl', c', hcopy⟩ := release_succeeds hc hr
    have hq : (kindOf n.kind).pool? = some q := by rw [hP.kind]; exact hr.pool
    have hv : v.objects.resolve (refOf n.object) (kindOf n.kind) = .ok sl := by
      rw [hP.object, hP.kind]
      obtain ⟨y, hy⟩ := (hc.resolve _ _).1 _ hr.object
      obtain ⟨_, hq₁, -, hy', -⟩ := resolve_ok hy
      cases hr.pool.symm.trans hq₁
      rw [hy, Option.some.inj (hy'.symm.trans hsl)]
    have hkC := hk (.Counts (poolIn n.kind)) (by
      simp only [planKeys, hn, Option.isSome_some, ↓reduceIte, List.mem_cons, true_or, or_true])
    have hkO := hk n.owner (by simp only [planKeys, List.mem_cons, true_or, or_true])
    obtain rfl := pool_of_kind n.kind hq
    obtain ⟨⟨x, ws₁⟩, hx, rfl, h1⟩ := spec_iff.mp (run_release h hw hq hv
      (by rw [hP.object]; exact hcopy) hkS hkC)
    rw [← hs] at h1
    obtain ⟨C, e2, h2⟩ := hcount h1 hc.counts hr.after.1 hr.pool
    obtain ⟨u', hu', hd⟩ := drop_release hR hc hr hlive hcopy
    cases hd.symm.trans hu
    have h3 : Ends t ws₀ staged changed { T with changes := C } ws₁ (writeCredit ws₁ n.owner item)
        (creditOwner (releasedState v (poolOf (poolIn n.kind)) e.object.slot.toNat sl' c')
          (quotaItemOf item) (ownerOf w)) := by
      rw [hw₁] at hkO ⊢
      cases w with
      | Kernel => exact run_credit_kernel h2 item hkO
      | Process r =>
        have h3 := run_credit h2 item (p := r.slot) hkO
        rw [← refOf_slot_toNat r] at h3
        exact h3
    rw [hu'] at h3
    obtain ⟨ws', e3, h3⟩ := h3
    exact ⟨.Ok (), ws₁, ws', C, by simpa only [releasedIn, hn, Option.isSome_some, ↓reduceIte],
      by simp only [finishIn, e2, removalCredit, hn, carriedIn, afterOk_ok, e3], h3⟩

/-! ## `Tables::delete` in a run -/

/-- No deletion and a refused call: `other` staged as it is, and nothing else. -/
theorem run_undeleted (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (ho : keyOf other ∈ K) (hw : s.objects.WellFormed)
    {plan : Checked (Option Removal)} (hp : plan = .Ok none ∨ ∃ a, plan = .Err a) :
    ∃ ws', deleteIn T t ws plan other = ok (mapOk (fun _ => ()) plan, T, ws') ∧
      Run t ws₀ (keyOf other :: staged) changed T ws' s := by
  obtain ⟨ws', hst, h'⟩ := run_stages hU hr (List.replicate 10 other) h hs
    fun k hk => List.eq_of_mem_replicate hk ▸ ho
  replace h' := run_congr (staged' := keyOf other :: staged) h' (fun k => by
    simp only [List.map_replicate, List.mem_append, List.mem_replicate, List.mem_cons]
    exact or_congr_left (and_iff_right (by decide))) fun _ => id
  obtain ⟨⟨x, _⟩, hx, -, rfl⟩ := spec_iff.mp (run_release_refused h' hw (r := nowhere)
    (k := .Endpoint) fun q _ => nowhere_pool hw q)
  refine ⟨_, ?_, h'⟩
  rcases hp with rfl | ⟨a, rfl⟩ <;>
    simp only [deleteIn, planKeys, removalStages_of hU hst, applyIn, releasedIn, hx, bind_ok,
      finishIn, mapOk]

/-- `Tables::delete` of the live entry `e` of slot `i` of table `p`: where
`State.remove` succeeds, so does the call, with the items of the deletion staged
and changed; else it gives that error, with `other` staged and nothing changed. -/
theorem delete_spec (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (ho : keyOf other ∈ K) (hk : ∀ k ∈ s.removeKeys p i, itemKey k ∈ K)
    (hR : Removable s p i e) (h1 : entryRefOf d.reference = e.ref p i)
    (h2 : entryRefOf d.ancestor = s.nearest e.path) :
    (∀ u, s.remove p i = .ok u →
      ∃ T' ws', capabilities.Tables.delete T t ws (.Ok d) other = ok (.Ok (), T', ws') ∧
        Run t ws₀ ((s.removeKeys p i).map itemKey ++ staged)
          ((s.removeKeys p i).map itemKey ++ changed) T' ws' u) ∧
    ∀ y, s.remove p i = .error y →
      ∃ a ws', capabilities.Tables.delete T t ws (.Ok d) other = ok (.Err a, T, ws') ∧
        errorOf a = y ∧ (∀ o, y ≠ .object o) ∧
        Run t ws₀ (keyOf other :: staged) changed T ws' s := by
  obtain ⟨B, hB⟩ := h.repr
  obtain ⟨E, x, y, c, vE, vx, vy, vc, hd⟩ := delete_eq hU hB (.Ok d) other
  rw [deletingOf_at hR.toAt h1] at vE
  have hrd := reads_of_run h
  obtain ⟨plan, hp, vp⟩ := spec_iff.mp (plan_spec hU hrd hR vE h1 h2 vx vy vc)
  rw [plan_eq _ _ _ _ hU hrd] at hp
  rw [ok.injEq.mp hp] at hd
  rw [hd]
  constructor
  · intro u hu
    rw [hu] at vp
    cases plan with
    | Err a => exact vp.elim
    | Ok o =>
    obtain ⟨n, rfl, hP⟩ := vp
    have hm (k : objects.WriteKey) (hk : k ∈ planKeys (.Ok (some n)) other) :
        keyOf k ∈ (s.removeKeys p i).map itemKey :=
      (mem_plan_keys other hP hR.toAt _).mp (List.mem_map_of_mem hk)
    obtain ⟨ws₁, hst, h'⟩ := run_stages hU hr (planKeys (.Ok (some n)) other) h hs fun k hk' => by
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (hm k hk')
      exact he ▸ hk a ha
    replace h' := run_congr (staged' := (s.removeKeys p i).map itemKey ++ staged)
      (changed' := (s.removeKeys p i).map itemKey ++ changed) h'
      (fun k => by rw [List.mem_append, List.mem_append, mem_plan_keys other hP hR.toAt])
      fun k => List.mem_append_right _
    have hk' : ∀ k ∈ planKeys (.Ok (some n)) other,
        keyOf k ∈ (s.removeKeys p i).map itemKey ++ staged ∧
          keyOf k ∈ (s.removeKeys p i).map itemKey ++ changed :=
      fun k hk => ⟨List.mem_append_left _ (hm k hk), List.mem_append_left _ (hm k hk)⟩
    obtain ⟨ws₂, v, e1, h3, hc, hv⟩ := run_apply h' hR hP hk'
      (l := List.replicate (planKeys (.Ok (some n)) other).length (.Ok ())) rfl
    obtain ⟨x, ws₃, ws₄, C, e2, e3, h4⟩ := run_finish h3 hR hP hk' hc (hv.symm.trans hu)
    exact ⟨_, ws₄, by simp only [deleteIn, removalStages_of hU hst, e1, e2, bind_ok, e3], h4⟩
  · intro y hy
    rw [hy] at vp
    cases plan with
    | Ok o => exact vp.elim
    | Err a =>
      obtain ⟨ws', e1, h'⟩ := run_undeleted hU h hr hs ho hR.table (Or.inr ⟨a, rfl⟩)
      exact ⟨a, ws', e1, vp, remove_error hR hy, h'⟩

/-- `Tables::delete` of no deletion succeeds and stages `other` alone. -/
theorem delete_none (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (ho : keyOf other ∈ K) (hw : s.objects.WellFormed)
    (hd : (entryRefOf d.reference).isNone = true) :
    ∃ ws', capabilities.Tables.delete T t ws (.Ok d) other = ok (.Ok (), T, ws') ∧
      Run t ws₀ (keyOf other :: staged) changed T ws' s := by
  obtain ⟨B, hB⟩ := h.repr
  obtain ⟨E, x, y, c, -, -, -, -, he⟩ := delete_eq hU hB (.Ok d) other
  rw [he, planIn, ite_eq_left hd]
  exact run_undeleted hU h hr hs ho hw (Or.inl rfl)

/-- `Tables::delete` of a call that failed gives its error and stages `other` alone. -/
theorem delete_err (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) (ho : keyOf other ∈ K) (hw : s.objects.WellFormed)
    (a : capabilities.CapabilityError) :
    ∃ ws', capabilities.Tables.delete T t ws (.Err a) other = ok (.Err a, T, ws') ∧
      Run t ws₀ (keyOf other :: staged) changed T ws' s := by
  obtain ⟨B, hB⟩ := h.repr
  obtain ⟨E, x, y, c, -, -, -, -, he⟩ := delete_eq hU hB (.Err a) other
  rw [he, planIn]
  exact run_undeleted hU h hr hs ho hw (Or.inr ⟨a, rfl⟩)

/-! ## `Tables::close` -/

/-- An item of a write set is among the keys that the call stages. -/
theorem mem_stagedKeys {keys : List Key} {k : Key} (h : k ∈ keys) :
    itemKey k ∈ stagedKeys p keys := by
  cases keys
  exacts [absurd h List.not_mem_nil, List.mem_map_of_mem h]

/-- The keys that the deletion of a filled entry stages are its items. -/
theorem stagedKeys_removeKeys (h : At s p i e) (q : Nat) :
    stagedKeys q (s.removeKeys p i) = (s.removeKeys p i).map itemKey := by
  unfold State.removeKeys
  rw [h.entry]
  simp only [h.filled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The deletion of a slot has no items or the record of its table among them. -/
theorem record_mem_removeKeys (s : State) (p i : Nat) :
    s.removeKeys p i = [] ∨ .record p ∈ s.removeKeys p i := by
  unfold State.removeKeys
  repeat' split
  exacts [Or.inl rfl, Or.inr (List.mem_append_right _ List.mem_cons_self), Or.inl rfl]

/-- `Tables::close` proves `TablesClose`. -/
theorem tables_close_spec : TablesClose := by
  intro hU T t ws B s caller handle keys hB hroom hw hl hu ho hcov
  have hks : keys = s.removeKeys caller.slot.val (Handle.slot (word64 handle)) := by
    rw [← refOf_slot_toNat]; rfl
  clear_value keys
  subst hks
  have h := run_start hB
  have hr := roomFor_of_room hB.buffer_eq hroom
  have hp := process_mem_staged (record_mem_removeKeys s caller.slot.val
    (Handle.slot (word64 handle)))
  obtain ⟨r, hr', vr⟩ := spec_iff.mp (close_spec (caller := caller) (h := handle) hU
    (reads_of_run h))
  have hE : capabilities.Tables.close T t ws caller handle =
      capabilities.Tables.delete T t ws r (.Slot .Process caller.slot) := by
    unfold capabilities.Tables.close
    simp only [entries_eq, stored_eq, hr', bind_ok]
  rw [hE]
  cases hz : s.resolveHandle (refOf caller) (word64 handle) .close with
  | error y =>
    have hc : s.close (refOf caller) (word64 handle) = .error y := by rw [State.close, hz]; rfl
    rw [hz] at vr
    cases r with
    | Ok _ => exact vr.elim
    | Err a =>
      obtain ⟨ws', he, h'⟩ := delete_err (other := .Slot .Process caller.slot) hU h hr
        (List.forall_mem_nil _) hp ho a
      rw [hc]
      exact spec_of_eq he (wrote_err vr (fun o ho => resolveHandle_error o (ho ▸ hz)) h')
  | ok z =>
    rw [hz] at vr
    cases r with
    | Err _ => exact vr.elim
    | Ok d =>
      obtain ⟨rfl, h1, h2⟩ := vr
      have hf : (s.view (refOf caller) (Handle.slot (word64 handle))).filled = true := by
        unfold Entry.filled; rw [(CloseLemmas.resolveHandle_ok hz).2.2.2.2.1]
      obtain ⟨-, he, href, -⟩ := teardown_view hw hf
      rw [refOf_slot_toNat] at he href
      have hR : Removable s caller.slot.val (Handle.slot (word64 handle)) _ :=
        ⟨⟨hw, he, hf⟩, hl, hu, ho, Or.inl hcov⟩
      have hdel := delete_spec (other := .Slot .Process caller.slot) hU h hr
        (List.forall_mem_nil _) hp (fun k hk => mem_stagedKeys hk) hR (h1.trans href.symm) h2
      have hc : s.close (refOf caller) (word64 handle) =
          s.remove caller.slot.val (Handle.slot (word64 handle)) := by
        rw [State.close, hz, ← refOf_slot_toNat]; rfl
      rw [hc]
      cases hs : s.remove caller.slot.val (Handle.slot (word64 handle)) with
      | ok u =>
        obtain ⟨T', ws', he, h'⟩ := hdel.1 u hs
        refine spec_of_eq he (wrote_ok (s := s) trivial ?_)
        rw [stagedKeys_removeKeys hR.toAt]
        simpa only [List.append_nil] using h'
      | error y =>
        obtain ⟨a, ws', he, ha, hn, h'⟩ := hdel.2 y hs
        exact spec_of_eq he (wrote_err ha hn h')

end Krepi.Proofs.Capabilities.Refinement
