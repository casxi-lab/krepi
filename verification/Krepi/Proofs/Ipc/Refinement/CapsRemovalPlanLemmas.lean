module

public import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsReadsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas

/-!
# IPC: the plan of the deletion of a capability

The functions of `kernel/src/capabilities/removal.rs` that decide a deletion
before its first write, each with an equation or a triple for every path. The
deletions that the component reaches release no object (`Quiet`), and their
state differs from that of the specification only in the order of the writes
(`quiet_order`). Their plan stands for them (`PlanFor`, `plan_for`), and its
keys are those of the write set (`mem_plan_keys`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open capabilities.removal (Deletion Removal)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf poolOf kindOf slotOf keyOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (live_iff)
open Krepi.Proofs.Capabilities.RemoveLemmas (At)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-- A slot that a reference resolves to, or the error. -/
abbrev SlotRead := core.result.Result objects.Slot objects.ObjectError

/-- A value that the checks of a call give, or their error. -/
abbrev Checked (α : Type) := core.result.Result α capabilities.CapabilityError

variable {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State} {p i : Nat}
  {e : Entry} {d : Deletion} {E : capabilities.Entry} {n : Removal}
  (deletion : Checked Deletion) (plan : Checked (Option Removal)) (k : objects.ObjectKind)
  (x y : SlotRead) (c : U64) (other : objects.WriteKey) (r : capabilities.EntryRef)

/-! ## A deletion that releases nothing -/

/-- What the deletion of the filled entry `e` of slot `i` of table `p` takes when it releases no
object: links that match, a usage that covers the entries of the table, and no pool with the
number 0, that of `nowhere`. -/
structure Quiet (s : State) (p i : Nat) (e : Entry) : Prop extends At s p i e where
  links : s.LinksMatch
  usage : s.UsageCovers
  quiet : releasedAfter s e = none
  refused : ∀ q, e.kind.pool? = some q → s.objects.numberNat q ≠ 0

/-- `remove_order` for such a deletion: the credit, which succeeds, the links, the end of the
move and the entry emptied, and the count. -/
theorem quiet_order (h : Quiet s p i e) :
    ∃ s₁, s.credit p = .ok s₁ ∧ s₁.tables = s.tables ∧ Credited s s₁ p ∧
      s.remove p i = (emptied s p i e s₁).dropCount e := by
  obtain ⟨s₁, h1⟩ := credit_succeeds h.toAt h.usage
  obtain ⟨sl, r, hsl, hr, hs₁⟩ := CapFrameLemmas.credit_ok h1
  have hl : s.live e.lastChild = s.live e.firstChild := by
    have hf := CapTreeLemmas.linkOk_iff.1 (h.links _ h.mem h.filled)
    have hn (q : EntryRef) (hq : q.isNone = true ∨ s.live q = true) : s.live q = !q.isNone := by
      rcases hq with hq | hq
      · simp only [State.live, hq, Bool.not_true, Bool.false_and]
      · rw [hq, (live_iff.1 hq).1, Bool.not_false]
    rw [hn _ hf.lastLive, hn _ hf.firstLive, hf.ends]
  refine ⟨s₁, h1, by rw [hs₁], ⟨⟨sl, r, hsl, hr, by rw [hs₁]⟩, by rw [hs₁]⟩, ?_⟩
  have h2 : s.remove p i = (RemoveLemmas.delState s p i e).credit p >>= (·.dropCount e) := by
    unfold State.remove
    rw [h.entry]
    simp only [h.filled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have h4 : RemoveLemmas.delState s p i e = emptied s p i e s := by
    unfold RemoveLemmas.delState emptied; rw [remove_rmState h.toAt hl]
  have h5 := emptied_with s p i e s (s.objects.setSlot .process p { sl with record := r }) s.counts
  obtain ⟨h6, h7⟩ := emptied_frame s p i e s
  rw [h2, h4, State.credit, State.withRecord, h6, hsl, hs₁, h5]
  simp only [hr]
  rw [← h7]
  rfl

/-! ## The object of the entry and its owner -/

/-- `removal::NOWHERE`: a reference of no pool. -/
def nowhere : objects.ObjectRef := ⟨0#u64, 0#u32, 0#u64⟩

theorem nowhere_eq : capabilities.removal.NOWHERE = nowhere := by
  unfold capabilities.removal.NOWHERE; rfl

/-- The count of an object of kind `k` after a deletion: one less, 0 for the
count 0, and none for a reply and for an object that is not live. -/
def countLeft : Option U64 :=
  match k, x with
  | .Reply, _ => none
  | _, .Ok _ => some (scalarOf .U64 (c.val - 1))
  | _, .Err _ => none

theorem count_after_eq : capabilities.removal.count_after k x c = ok (countLeft k x c) := by
  have hc : (if c = 0#u64 then ok (some 0#u64) else do let i ← c - 1#u64; ok (some i)) =
      ok (some (scalarOf .U64 (c.val - 1))) := by
    by_cases h : c = 0#u64
    · subst h; rfl
    · have hv : c.val ≠ 0 := fun h' => h (UScalar.eq_of_val_eq h')
      obtain ⟨i, hi, vi⟩ := spec_iff.mp (U64.sub_spec (x := c) (y := 1#u64) (by scalar_tac))
      rw [ite_eq_right h, hi, bind_ok, eq_scalarOf (show i.val = c.val - 1 by scalar_tac)]
  cases k <;> cases x <;> first | rfl | exact hc

/-- The item of the release of an object of kind `k` whose count is then
`n`: that of an endpoint or a notification at the count 0. -/
def itemLeft (n : Option U64) : Option objects.QuotaItem :=
  if n = some 0#u64 then itemIn k else none

theorem released_item_eq (n : Option U64) :
    capabilities.removal.released_item k n = ok (itemLeft k n) := by
  unfold capabilities.removal.released_item itemLeft
  cases n with
  | none => simp only [reduceCtorEq, ↓reduceIte]
  | some n => simp only [item_of_eq, Option.some.injEq]; exact (apply_ite ok _ _ _).symm

/-- The owner of a live object. -/
def ownerSeen : Option objects.ObjectOwner :=
  match x with
  | .Ok sl => ownerIn sl.state
  | .Err _ => none

theorem owner_in_eq : capabilities.removal.owner_in x = ok (ownerSeen x) := by
  cases x <;> first | rfl | exact owner_of_eq _

/-- The process that owns a live object, `nowhere` for the kernel domain or no live object. -/
def holderIn : objects.ObjectRef :=
  match ownerSeen x with
  | some (.Process r) => r
  | _ => nowhere

theorem holder_eq : capabilities.removal.holder x = ok (holderIn x) := by
  unfold capabilities.removal.holder holderIn
  rw [owner_in_eq, bind_ok, nowhere_eq]
  generalize ownerSeen x = o
  rcases o with _ | _ | _ <;> rfl

/-- The key of the quota record of an owner. -/
def recordKey : objects.ObjectOwner → objects.WriteKey
  | .Kernel => .Kernel
  | .Process r => .Slot .Process r.slot

/-- The key of the record of the owner of a live object, for a process with
the error of `y`, the result of its reference. -/
def ownerKeyIn : Checked objects.WriteKey :=
  match ownerSeen x, y with
  | none, _ => .Err .StaleReference
  | some (.Process _), .Err a => .Err (ofObject a)
  | some w, _ => .Ok (recordKey w)

theorem owner_key_eq : capabilities.removal.owner_key x y = ok (ownerKeyIn x y) := by
  unfold capabilities.removal.owner_key ownerKeyIn
  rw [owner_in_eq, bind_ok]
  generalize ownerSeen x = o
  rcases o with _ | _ | r <;> cases y <;> first | rfl | simp only [of_object_eq, bind_ok]

/-! ## The plan -/

/-- The entry that a call deletes, a retired one for no deletion and for a refused call. -/
def deletingOf (s : State) : Checked Deletion → Entry
  | .Ok d => if (entryRefOf d.reference).isNone then .cleared .retired 0 0
      else (s.deref? (entryRefOf d.reference)).getD (.cleared .retired 0 0)
  | .Err _ => .cleared .retired 0 0

/-- `removal::source`: the ancestor, for a reservation of a move that the first
reference of its path and the `moving` of the ancestor tie to it. -/
def sourceIn (s : State) (d : Deletion) (E : capabilities.Entry) : capabilities.EntryRef :=
  if entryStateOf E.state = .reservedMove ∧
      entryRefOf (E.path.val.headD .NONE) = entryRefOf d.ancestor ∧
      (if (entryRefOf d.ancestor).isNone then .none
        else s.liveOr (s.entryOf (entryRefOf d.ancestor)).moving) = entryRefOf d.reference
  then d.ancestor else capabilities.EntryRef.NONE

/-- The plan of the deletion `d` of the entry `E` with the key `o` of the
record that a release credits. -/
def removalIn (s : State) (d : Deletion) (E : capabilities.Entry) (x : SlotRead) (c : U64)
    (o : objects.WriteKey) : Removal :=
  { reference := d.reference, previous := liveRef s E.previous, next := liveRef s E.next,
    first := liveRef s E.first_child, last := liveRef s E.last_child, ancestor := d.ancestor,
    source := sourceIn s d E, kind := E.kind, object := E.object, count := countLeft E.kind x c,
    release := itemLeft E.kind (countLeft E.kind x c), owner := o }

/-- `removal::plan`: the error of a refused call, none for no deletion, and
else the plan, unless the owner of an object that it releases has no record. -/
def planIn (s : State) (deletion : Checked Deletion) (E : capabilities.Entry) (x y : SlotRead)
    (c : U64) : Checked (Option Removal) :=
  match deletion with
  | .Err a => .Err a
  | .Ok d =>
    if (entryRefOf d.reference).isNone then .Ok none
    else mapOk (fun o => some (removalIn s d E x c o))
      (if (itemLeft E.kind (countLeft E.kind x c)).isSome then ownerKeyIn x y
        else .Ok (tableKey d.reference))

@[step] theorem deleting_spec (hU : Usize64) (h : Reads st ws s) :
    capabilities.removal.deleting st ws deletion ⦃ E => EntryVal E (deletingOf s deletion) ⦄ := by
  cases deletion with
  | Ok d => exact named_copy_spec hU d.reference h
  | Err a => exact spec_of_eq (cleared_eq .Retired 0#u64 0#u64) (clearedIn_val .Retired 0#u64 0#u64)

theorem deletingOf_at (h : At s p i e) (hr : entryRefOf d.reference = e.ref p i) :
    deletingOf s (.Ok d) = e := by
  rw [deletingOf, hr, (live_iff.mp h.live).1, State.deref?, h.names.1, h.names.2, h.entry]; rfl

theorem source_eq (hU : Usize64) (h : Reads st ws s) :
    capabilities.removal.source st ws d E = ok (sourceIn s d E) := by
  obtain ⟨m, hm, vm⟩ := spec_iff.mp (linked_spec hU d.ancestor h .Moving)
  simp only [linkField] at vm
  unfold capabilities.removal.source sourceIn
  rw [← vm]
  simp only [is_move_eq, index_zero_eq E.path (by decide) capabilities.EntryRef.NONE,
    same_reference_eq, hm, bind_ok, beq_iff_eq]
  by_cases h1 : entryStateOf E.state = .reservedMove <;>
    by_cases h2 : entryRefOf (E.path.val.headD .NONE) = entryRefOf d.ancestor <;>
    by_cases h3 : entryRefOf m = entryRefOf d.reference <;>
    simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte]

theorem plan_eq (hU : Usize64) (h : Reads st ws s) :
    capabilities.removal.plan st ws deletion E x y c = ok (planIn s deletion E x y c) := by
  unfold capabilities.removal.plan planIn
  cases deletion with
  | Err a => rfl
  | Ok d =>
    simp only [is_none_eq, bind_ok, count_after_eq, released_item_eq, owner_key_eq,
      live_or_none_eq hU _ h, source_eq hU h, removalIn]
    cases (entryRefOf d.reference).isNone
    · cases itemLeft E.kind (countLeft E.kind x c) with
      | none => simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, mapOk, tableKey]
      | some item =>
        cases ownerKeyIn x y <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          mapOk, branch_ok, branch_err, bind_ok, from_residual_err]
    · simp only [↓reduceIte]

/-! ## The plan of a live entry -/

/-- The entries around the deleted one as a plan names them. -/
def aroundIn (n : Removal) : Around :=
  ⟨entryRefOf n.previous, entryRefOf n.next, entryRefOf n.first, entryRefOf n.last,
    entryRefOf n.ancestor, entryRefOf n.source⟩

/-- The plan `n` stands for the deletion of the entry `e` of slot `i` of table `p` in `s`, which
releases nothing. -/
structure PlanFor (s : State) (p i : Nat) (e : Entry) (n : Removal) : Prop where
  reference : entryRefOf n.reference = e.ref p i
  around : aroundOf s (e.ref p i) e = aroundIn n
  kind : kindOf n.kind = e.kind
  object : refOf n.object = e.object
  count : n.count.map (·.val) = countAfter s e
  release : n.release = none
  owner : n.owner = tableKey n.reference

variable {x y c}

theorem sourceIn_val (hv : EntryVal E e) (ha : entryRefOf d.ancestor = s.nearest e.path) :
    entryRefOf (sourceIn s d E) = sourceOf s (entryRefOf d.reference) e := by
  unfold sourceIn sourceOf
  rw [apply_ite entryRefOf, entryRefOf_none, entryRefOf_headD, hv.path, headD_pad, hv.state, ha]

theorem countLeft_val (hv : EntryVal E e)
    (hx : Agrees (slotOf · = ·) Objects.errorOf x
      (s.objects.resolve (refOf E.object) (objectKind (kindOf E.kind))))
    (hc : c.val = s.countAt (poolOf (poolIn E.kind)) E.object.slot.val) :
    (countLeft E.kind x c).map (·.val) = countAfter s e := by
  have h1 : (scalarOf .U64 (c.val - 1)).val = c.val - 1 :=
    scalarOf_val (Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.hmax)
  rw [← refOf_slot_toNat, hv.object] at hc
  rw [hv.object] at hx
  unfold countAfter
  rw [← hv.kind]
  generalize E.kind = k at hx hc ⊢
  cases k <;> cases x <;> first
    | rfl
    | exact hx.elim
    | (simp only [kindOf, objectKind] at hx ⊢
       generalize s.objects.resolve e.object _ = R at hx ⊢
       cases R <;> first
         | exact hx.elim | rfl | exact congrArg some (h1.trans (congrArg (· - 1) hc)))

theorem itemLeft_none (hv : EntryVal E e) {n : Option U64} (hn : n.map (·.val) = countAfter s e)
    (hq : releasedAfter s e = none) : itemLeft E.kind n = none := by
  refine ite_eq_right_iff.2 fun h => ?_
  subst h
  rw [releasedAfter, show countAfter s e = some 0 from hn.symm, ite_eq_left rfl, ← hv.kind] at hq
  cases hk : E.kind <;> rw [hk] at hq <;> first | rfl | cases hq

/-- The plan of a deletion that releases nothing, given what the call has read of the object of
the entry, `x`, and of its count, `c`. -/
theorem plan_for (hQ : Quiet s p i e) (hv : EntryVal E e)
    (hr : entryRefOf d.reference = e.ref p i) (ha : entryRefOf d.ancestor = s.nearest e.path)
    (hx : Agrees (slotOf · = ·) Objects.errorOf x
      (s.objects.resolve (refOf E.object) (objectKind (kindOf E.kind))))
    (hc : c.val = s.countAt (poolOf (poolIn E.kind)) E.object.slot.val) :
    ∃ n, planIn s (.Ok d) E x y c = .Ok (some n) ∧ PlanFor s p i e n := by
  have hn := countLeft_val hv hx hc
  have hl := itemLeft_none hv hn hQ.quiet
  refine ⟨removalIn s d E x c (tableKey d.reference), ?_, hr, ?_, hv.kind, hv.object, hn, hl, rfl⟩
  · simp only [planIn, hr, (live_iff.mp hQ.live).1, hl, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, mapOk]
  · simp only [aroundOf, aroundIn, removalIn, entryRefOf_liveRef, sourceIn_val hv ha, hr, ha,
      hv.previous, hv.next, hv.first_child, hv.last_child]

/-! ## The keys -/

/-- The key of the entry that `r` names, that of the process slot of the table
of `t` for none. -/
def keyOrTable (t r : capabilities.EntryRef) : objects.WriteKey :=
  if (entryRefOf r).isNone then tableKey t else entryKey r

/-- `removal::keys`: the ten keys of a plan; `other` alone for no deletion and a refused call. -/
def planKeys : List objects.WriteKey :=
  match plan with
  | .Ok (some n) =>
    [entryKey n.reference, keyOrTable n.reference n.previous, keyOrTable n.reference n.next,
      keyOrTable n.reference n.first, keyOrTable n.reference n.last,
      keyOrTable n.reference n.ancestor, .Slot (poolIn n.kind) n.object.slot, tableKey n.reference,
      if n.release.isSome then .Counts (poolIn n.kind) else tableKey n.reference, n.owner]
  | _ => List.replicate 10 other

@[step] theorem keys_spec : capabilities.removal.keys plan other ⦃ a =>
    a.val = planKeys plan other ⦄ := by
  unfold capabilities.removal.keys planKeys
  rcases plan with (_ | n) | a
  · rw [spec_ok, Array.repeat_val]; rfl
  · simp only [object_pool_eq, entry_key_eq, key_or_eq, bind_ok]
    cases n.release <;> simp only [bind_ok, spec_ok] <;> rfl
  · rw [spec_ok, Array.repeat_val]; rfl

/-- The keys of a plan are those of the write set of the deletion. -/
theorem mem_plan_keys (h : PlanFor s p i e n) (hQ : Quiet s p i e) (k : Krepi.Spec.Objects.Key) :
    k ∈ (planKeys (.Ok (some n)) other).map keyOf ↔ k ∈ (s.removeKeys p i).map itemKey := by
  have hT : keyOf (tableKey n.reference) = itemKey (.record p) := by
    rw [keyOf_tableKey, h.reference, hQ.names.1]
  have hE : keyOf (entryKey n.reference) = itemKey (.entry p i) := by
    rw [keyOf_entryKey, h.reference, EntryRef.key, hQ.names.1, hQ.names.2]
  have hO (r : capabilities.EntryRef) :
      keyOf (keyOrTable n.reference r) = itemKey (keyOr p (entryRefOf r)) := by
    rw [keyOrTable, keyOr, apply_ite keyOf, apply_ite itemKey, hT, keyOf_entryKey]
  have hS : keyOf (.Slot (poolIn n.kind) n.object.slot) =
      itemKey (.object ((objectKind e.kind).pool?.getD .process) e.object.slot.toNat) := by
    rw [← h.kind, ← h.object, refOf_slot_toNat]; cases n.kind <;> rfl
  have hK : (planKeys (.Ok (some n)) other).map keyOf = (deletionKeys s p i e).map itemKey := by
    unfold planKeys deletionKeys
    rw [h.around]
    simp only [h.release, h.owner, releaseKeys_nil hQ.quiet, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, List.map, hT, hE, hO, hS, aroundIn, List.cons_append,
      List.nil_append]
  rw [hK]
  simp only [List.mem_map, mem_removeKeys hQ.toAt]

/-! ## What the writes of a deletion take -/

/-- `removal::released`: the object that the deletion releases and its kind,
and `nowhere` when it releases none or has not been applied. -/
def releasedIn (applied : Checked Unit) : objects.ObjectRef × objects.ObjectKind :=
  match applied, plan with
  | .Ok _, .Ok (some n) => (if n.release.isSome then n.object else nowhere, n.kind)
  | _, _ => (nowhere, .Endpoint)

theorem released_eq (applied : Checked Unit) :
    capabilities.removal.released plan applied = ok (releasedIn plan applied) := by
  unfold capabilities.removal.released releasedIn
  rw [nowhere_eq]
  rcases applied with _ | _ <;>
    rcases plan with (_ | ⟨_, _, _, _, _, _, _, _, _, _, _ | _, _⟩) | _ <;> rfl

/-- `removal::deleted`: the slot after the deletion of the entry that `r`
names, at its next generation, or retired at the largest one. -/
def deletedIn : capabilities.Entry :=
  if r.generation.val < TABLE_GENERATION_MAX then
    clearedIn .Empty (scalarOf .U64 (r.generation.val + 1)) r.epoch
  else clearedIn .Retired r.generation r.epoch

theorem deleted_eq : capabilities.removal.deleted r = ok (deletedIn r) := by
  have hm : r.generation < capabilities.GENERATION_MAX ↔
      r.generation.val < TABLE_GENERATION_MAX := by
    unfold capabilities.GENERATION_MAX
    simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub]
    exact UScalar.lt_equiv _ _
  unfold capabilities.removal.deleted deletedIn
  by_cases h : r.generation.val < TABLE_GENERATION_MAX <;> simp only [hm, h, ↓reduceIte, cleared_eq]
  simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub] at h
  obtain ⟨g, hg, vg⟩ := spec_iff.mp (U64.add_spec (x := r.generation) (y := 1#u64) (by scalar_tac))
  rw [hg, bind_ok, eq_scalarOf (show g.val = r.generation.val + 1 from vg)]

theorem deletedIn_val {r : capabilities.EntryRef} (h : entryRefOf r = e.ref p i) :
    EntryVal (deletedIn r) e.deleted := by
  have hg : word64 r.generation = e.generation := congrArg EntryRef.generation h
  have he : word64 r.epoch = e.epoch := congrArg EntryRef.epoch h
  unfold deletedIn Entry.deleted
  rw [← hg, ← he, word64_toNat]
  by_cases hm : r.generation.val < TABLE_GENERATION_MAX <;> simp only [hm, ↓reduceIte]
  · have h1 := clearedIn_val .Empty (scalarOf .U64 (r.generation.val + 1)) r.epoch
    rwa [word64_scalarOf, UInt64.ofNat_add] at h1
  · exact clearedIn_val .Retired r.generation r.epoch

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
