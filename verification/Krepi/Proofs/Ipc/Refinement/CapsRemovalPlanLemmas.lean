module

public import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsReadsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: the plan of a deletion

The functions of `kernel/src/capabilities/removal.rs` that decide a deletion
before its first write, each with an equation or a triple for every path;
`deleting`, `source` and `plan` where the reads find the entries of a state.

- `PlanFor` says that a plan stands for the deletion of an entry (`aroundOf`,
  `countAfter`, `releasedAfter`), with the record of the owner (`OwnerFor`).
- `plan_spec`: the plan of the deletion of a live entry stands for it, or it
  is an error, the one with which `State.remove` then fails.
- `plan_keys`: the keys of such a plan are those of `deletionKeys`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open capabilities.removal (Deletion Removal)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf poolOf kindOf ownerOf slotOf keyOf)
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

/-- `o` is the key of the record of the owner of the object that a deletion
releases, a live process or the kernel domain, or, without a release, that of
the process of the table of `t`. -/
def OwnerFor (s : State) (e : Entry) (t : capabilities.EntryRef) (o : objects.WriteKey) :
    Option objects.QuotaItem → Prop
  | none => o = tableKey t
  | some item => ∃ q sl w, Releases s e (quotaItemOf item) q sl (ownerOf w) ∧ o = recordKey w ∧
      ∀ r, ownerOf w = .process r → ∃ v, s.objects.resolve r .process = .ok v

/-- The plan `n` stands for the deletion of the entry `e` of slot `i` of table `p` in `s`. -/
structure PlanFor (s : State) (p i : Nat) (e : Entry) (n : Removal) : Prop where
  reference : entryRefOf n.reference = e.ref p i
  around : aroundOf s (e.ref p i) e = aroundIn n
  kind : kindOf n.kind = e.kind
  object : refOf n.object = e.object
  count : n.count.map (·.val) = countAfter s e
  release : n.release.map quotaItemOf = releasedAfter s e
  owner : OwnerFor s e n.reference n.owner n.release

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

theorem itemLeft_val (hv : EntryVal E e) {n : Option U64} (hn : n.map (·.val) = countAfter s e) :
    (itemLeft E.kind n).map quotaItemOf = releasedAfter s e := by
  unfold itemLeft releasedAfter
  rw [← hn, ← hv.kind]
  cases n with
  | none => simp only [reduceCtorEq, ↓reduceIte, Option.map_none]
  | some n =>
    have h0 : n = 0#u64 ↔ n.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [Option.map_some, Option.some.injEq, h0]
    by_cases h : n.val = 0 <;> simp only [h, ↓reduceIte, Option.map_none]
    cases E.kind <;> rfl

/-- The plan of the deletion `d` of the live entry `e` of slot `i` of table
`p`, given what the call has read of its object, `x`, of the process that owns
the object, `y`, and of the count of the object, `c`. -/
theorem plan_spec (hU : Usize64) (h : Reads st ws s) (hR : Removable s p i e) (hv : EntryVal E e)
    (hr : entryRefOf d.reference = e.ref p i) (ha : entryRefOf d.ancestor = s.nearest e.path)
    (hx : Agrees (slotOf · = ·) Objects.errorOf x
      (s.objects.resolve (refOf E.object) (objectKind (kindOf E.kind))))
    (hy : Agrees (slotOf · = ·) Objects.errorOf y
      (s.objects.resolve (refOf (holderIn x)) .process))
    (hc : c.val = s.countAt (poolOf (poolIn E.kind)) E.object.slot.val) :
    capabilities.removal.plan st ws (.Ok d) E x y c ⦃ r =>
      Agrees (fun o _ => ∃ n, o = some n ∧ PlanFor s p i e n) errorOf r (s.remove p i) ⦄ := by
  have hn := countLeft_val hv hx hc
  have hi := itemLeft_val hv hn
  have hP (o : objects.WriteKey)
      (ho : OwnerFor s e d.reference o (itemLeft E.kind (countLeft E.kind x c))) :
      ∃ n, some (removalIn s d E x c o) = some n ∧ PlanFor s p i e n :=
    ⟨_, rfl, hr, by
      simp only [aroundOf, aroundIn, removalIn, entryRefOf_liveRef, sourceIn_val hv ha, hr, ha,
        hv.previous, hv.next, hv.first_child, hv.last_child], hv.kind, hv.object, hn, hi, ho⟩
  refine spec_of_eq (plan_eq _ _ _ _ hU h) ?_
  rw [planIn, hr, (live_iff.mp hR.toAt.live).1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize itemLeft E.kind (countLeft E.kind x c) = l at hP hi ⊢
  cases l with
  | none =>
    rcases remove_result hR with ⟨u, hu, -⟩ | ⟨item, q, sl, r, b, h', -⟩
    · rw [hu]; exact hP _ rfl
    · cases hi.trans h'.after.2
  | some item =>
    obtain ⟨q, sl, w, hw⟩ := releases_of hi.symm
    have hk : objectKind e.kind = e.kind := by rw [hw.kind]; cases q <;> rfl
    rw [hv.object, hv.kind, hk, hw.object] at hx
    cases x with
    | Err a => exact hx.elim
    | Ok a =>
      have ho := hw.owner
      rw [← show slotOf a = sl from hx, owner?_slotOf, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      have hs : ownerSeen (.Ok a) = some o := ho
      have hk (h' : ∀ r, ownerOf o = .process r → ∃ v, s.objects.resolve r .process = .ok v) :
          Agrees (fun o _ => ∃ n, o = some n ∧ PlanFor s p i e n) errorOf
            (.Ok (some (removalIn s d E (.Ok a) c (recordKey o)))) (s.remove p i) := by
        rcases remove_result hR with ⟨u, hu, -⟩ | ⟨item', q', sl', r, b, h1, h2, -⟩
        · rw [hu]; exact hP _ ⟨q, sl, o, hw, rfl, h'⟩
        · cases h1.object.symm.trans hw.object
          obtain ⟨v, hv⟩ := h' r (Option.some.inj (hw.owner.symm.trans h1.owner))
          cases hv.symm.trans h2
      simp only [Option.isSome_some, ↓reduceIte, ownerKeyIn, hs]
      simp only [holderIn, hs] at hy
      cases o with
      | Kernel => exact hk nofun
      | Process r =>
        cases hz : s.objects.resolve (refOf r) .process with
        | ok v =>
          rw [hz] at hy
          cases y with
          | Err b => exact hy.elim
          | Ok b => exact hk fun r' h' => ⟨v, by cases h'; exact hz⟩
        | error b =>
          rw [hz] at hy
          obtain ⟨s₁, -, -, hs₁, hd⟩ := remove_order hR
          rw [hd, drop_dead (credited_emptied hs₁ i e) hw hz]
          cases y with
          | Ok b => exact hy.elim
          | Err b => exact (errorOf_ofObject b).trans (congrArg _ hy)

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

theorem pool_of_kind {q : Krepi.Spec.Objects.Pool} (h : (kindOf k).pool? = some q) :
    poolOf (poolIn k) = q := by
  cases k <;> cases h <;> rfl

/-- The keys of a plan, in their order, are those of the deletion. -/
theorem plan_keys (h : PlanFor s p i e n) (hA : At s p i e) :
    (planKeys (.Ok (some n)) other).map keyOf = (deletionKeys s p i e).map itemKey := by
  have hT : keyOf (tableKey n.reference) = itemKey (.record p) := by
    rw [keyOf_tableKey, h.reference, hA.names.1]
  have hE : keyOf (entryKey n.reference) = itemKey (.entry p i) := by
    rw [keyOf_entryKey, h.reference, EntryRef.key, hA.names.1, hA.names.2]
  have hO (r : capabilities.EntryRef) :
      keyOf (keyOrTable n.reference r) = itemKey (keyOr p (entryRefOf r)) := by
    rw [keyOrTable, keyOr, apply_ite keyOf, apply_ite itemKey, hT, keyOf_entryKey]
  have hS : keyOf (.Slot (poolIn n.kind) n.object.slot) =
      itemKey (.object ((objectKind e.kind).pool?.getD .process) e.object.slot.toNat) := by
    rw [← h.kind, ← h.object, refOf_slot_toNat]; cases n.kind <;> rfl
  have hR : [keyOf (if n.release.isSome then .Counts (poolIn n.kind) else tableKey n.reference),
      keyOf n.owner] = (if s.releaseKeys e = [] then [Key.record p, .record p]
        else s.releaseKeys e).map itemKey := by
    obtain ⟨hr, ho⟩ := And.intro h.release h.owner
    generalize n.release = l at hr ho ⊢
    cases l with
    | none =>
      rw [releaseKeys_nil hr.symm, ite_eq_left rfl, show n.owner = _ from ho]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hT, List.map]
    | some item =>
      obtain ⟨q, sl, w, hw, ho, -⟩ := ho
      have hk : keyOf (recordKey w) = itemKey (ownerKey (ownerOf w)) := by
        cases w <;>
          first | rfl | exact congrArg (Krepi.Spec.Objects.Key.slot _) (refOf_slot_toNat _).symm
      rw [hw.keys, ite_eq_right (List.cons_ne_nil _ _), ho,
        ← pool_of_kind n.kind (q := q) (by rw [h.kind]; exact hw.pool)]
      simp only [Option.isSome_some, ↓reduceIte, hk, List.map_cons, List.map_nil]; rfl
  unfold planKeys deletionKeys
  rw [h.around, List.map_append, ← hR]
  simp only [List.map, hT, hE, hO, hS, aroundIn, List.cons_append, List.nil_append]

/-- The keys of a plan are those of the write set of the deletion. -/
theorem mem_plan_keys (h : PlanFor s p i e n) (hA : At s p i e) (k : Krepi.Spec.Objects.Key) :
    k ∈ (planKeys (.Ok (some n)) other).map keyOf ↔ k ∈ (s.removeKeys p i).map itemKey := by
  rw [plan_keys _ h hA]
  simp only [List.mem_map, mem_removeKeys hA]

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
