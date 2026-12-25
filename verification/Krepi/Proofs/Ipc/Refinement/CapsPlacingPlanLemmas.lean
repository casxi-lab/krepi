module

public import Krepi.Proofs.Capabilities.Refinement.PlanSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsLookupLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas

/-!
# IPC: the plan of a filling in the code

The functions of `placing.rs` that write nothing: the checks of `install` and
`derive`, which give the plan of the new entry, the keys of its write set, and
the checks of a delivery, `check_slot` and `check_depth`.

- `PlanVal` relates a plan of the code to that of the specification, a
  capability and its parent.
- The first theorems hold for any values; the triples `.._spec` agree with the
  checks of the specification under the reads of a state.
- `derivePlan_occupied`: the plan for a receiver whose pool number is not known.
- `keysIn_plan`: the keys are the items `placeItems` of the filling.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf kindOf poolOf slotOf keyOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.PlaceLinkLemmas (prevOf firstOf)
open Krepi.Proofs.Capabilities.CapTableLemmas (live_iff not_live_none)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-- What the checks of a filling give. -/
abbrev Planned := core.result.Result capabilities.placing.Placement capabilities.CapabilityError

/-- The plan `p` of the code stands for the filling of slot `i` of the table of `proc` in `s` with
the capability `y.1` below the parent `y.2`. -/
structure PlanVal (s : State) (proc : ObjectRef) (i : Nat) (p : capabilities.placing.Placement)
    (y : Capability × EntryRef) : Prop where
  reference : entryRefOf p.reference = placeRef s proc i
  entry : EntryVal p.entry (placeEntry s proc i y.1 y.2)
  parent : entryRefOf p.parent = y.2
  sibling : p.sibling = (!y.2.isNone && firstOf s y.2)

/-! ## The checks on values -/

section Values

variable (st : capabilities.reads.Stored) (plan : Planned) (p : U32)

theorem table_slot_eq (slot : U64) : capabilities.placing.table_slot st slot =
    ok (if slot.val < st.slots.val then .Ok (scalarOf .U32 slot.val) else .Err .InvalidSlot) := by
  have h : slot < UScalar.cast .U64 st.slots ↔ slot.val < st.slots.val := by
    rw [UScalar.lt_equiv, U32.cast_U64_val_eq]
  unfold capabilities.placing.table_slot
  rw [lift, bind_ok, lift, bind_ok, cast_eq_scalarOf .U32 slot]
  simp only [h]
  exact (apply_ite ok _ _ _).symm

theorem minted_eq (e : capabilities.Entry) (m : capabilities.Rights) (b : U64) :
    capabilities.placing.minted e m b =
      ok (if word64 b != 0 && !(kindOf e.kind == .endpoint && word64 e.badge == 0 &&
          Rights.holds m.val SEND) then .Err .InvalidBadge
        else .Ok (if word64 b == 0 then e.badge else b)) := by
  have hs : Rights.holds m.val capabilities.Rights.SEND.val = Rights.holds m.val SEND := by
    unfold capabilities.Rights.SEND; rfl
  have hk : kindOf objects.ObjectKind.Endpoint = .endpoint := rfl
  unfold capabilities.placing.minted
  simp only [bne, word64_beq_zero, same_kind_eq, holds_eq, hs, hk, bind_ok]
  by_cases hb : b = 0#u64
  · simp only [hb, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  · by_cases he : e.badge = 0#u64 <;> cases kindOf e.kind == .endpoint <;>
      cases Rights.holds m.val SEND <;>
      simp only [hb, he, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_eq_true]

/-- `child_path`: the parent, then the first 15 references that the walk of its path found. -/
theorem child_path_spec (parent : capabilities.EntryRef) (a : capabilities.reads.Ancestors) :
    capabilities.placing.child_path parent a ⦃ l => l.val = parent :: a.live.val.take 15 ⦄ := by
  have ha : a.live.val.length = 16 := a.live.property
  obtain ⟨_, hp, rfl⟩ := spec_iff.mp (Array.update_spec
    (Array.repeat 16#usize capabilities.EntryRef.NONE) 0#usize parent (by
      show 0 < (Array.repeat 16#usize capabilities.EntryRef.NONE).val.length
      rw [Array.property]; decide))
  unfold capabilities.placing.child_path capabilities.placing.child_path_loop
  simp only [hp, bind_ok]
  apply loop.spec_decr_nat (measure := fun x : Array capabilities.EntryRef 16#usize × Usize =>
      16 - x.2.val)
    (inv := fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 16 ∧
      x.1.val.take x.2.val = parent :: a.live.val.take (x.2.val - 1))
  · rintro ⟨l, i⟩ ⟨h1, hi, hP⟩
    simp only at h1 hi hP
    show spec (capabilities.placing.child_path_loop.body a l i) _
    have hl : l.val.length = 16 := l.property
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · obtain ⟨j, hj, vj, -⟩ := spec_iff.mp (UScalar.sub_spec (x := i) (y := 1#usize) h1)
      replace vj : j.val = i.val - 1 := vj
      obtain ⟨n, hn, vn⟩ := reads_succ hi
      have hr := index_usize_eq a.live j (by omega)
      have hu := eq_ok_of_spec (Array.update_spec l i a.live.val[j.val] (Nat.lt_of_lt_of_eq hi
        hl.symm))
      simp only [capabilities.placing.child_path_loop.body, reads_max_depth, hi, hj, hr, hu, hn,
        bind_ok, ↓reduceIte, spec_ok]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [show n.val - 1 = j.val + 1 by omega, Array.set_val_eq, vn, List.take_add_one,
        List.take_set, List.getElem?_set_self (by omega), List.set_eq_of_length_le
          (List.length_take_le ..), hP, ← vj, List.take_succ_eq_append_getElem (by omega)]
      rfl
    · rw [hi, List.take_of_length_le (Nat.le_of_eq hl)] at hP
      simp only [capabilities.placing.child_path_loop.body, reads_max_depth, hi, Nat.lt_irrefl,
        ↓reduceIte, spec_ok]
      exact hP
  · exact ⟨Nat.le_refl 1, (by decide : 1 ≤ 16), rfl⟩

/-- The keys that a filling stages, in their order; for a refused call its process slot alone. -/
def keysIn : Planned → List objects.WriteKey
  | .Ok y => [entryKey y.reference,
      if (entryRefOf y.parent).isNone then .Slot .Process p else entryKey y.parent,
      if (entryRefOf y.entry.previous).isNone then .Slot .Process p else entryKey y.entry.previous,
      .Slot (poolIn y.entry.kind) y.entry.object.slot, .Slot .Process p]
  | .Err _ => List.replicate 5 (.Slot .Process p)

theorem placing_keys_spec : capabilities.placing.keys plan p ⦃ l => l.val = keysIn p plan ⦄ := by
  cases plan with
  | Ok y =>
    simp only [capabilities.placing.keys, entry_key_eq, key_or_eq, object_pool_eq, bind_ok, spec_ok]
    rfl
  | Err x => exact spec_of_eq rfl (Array.repeat_val ..)

/-- The slot whose count the filling reads; for a refused call the first process slot. -/
def countedIn : Planned → objects.Pool × U32
  | .Ok y => (poolIn y.entry.kind, y.entry.object.slot)
  | .Err _ => (.Process, 0#u32)

theorem placing_counted_eq : capabilities.placing.counted plan = ok (countedIn plan) := by
  cases plan <;> simp only [capabilities.placing.counted, object_pool_eq, bind_ok, countedIn]

end Values

/-! ## The checks in a state -/

section State

variable {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State}
  {caller holder : objects.ObjectRef} {hd : capabilities.Handle} {e : capabilities.Entry}
  {x : core.result.Result objects.Slot objects.ObjectError}

/-- The keys of a filling are those of its items. -/
theorem keysIn_plan {i : Nat} {p : capabilities.placing.Placement} {c : Capability} {P : EntryRef}
    (v : PlanVal s (refOf holder) i p (c, P)) : (keysIn holder.slot (.Ok p)).map keyOf =
      (placeItems s (refOf holder) i c P (poolOf (poolIn p.entry.kind))).map itemKey := by
  have h1 : entryRefOf p.parent = P := v.parent
  have h2 : entryRefOf p.entry.previous = prevOf s P := v.entry.previous
  have h3 : c.object.slot.toNat = p.entry.object.slot.val := by
    rw [← refOf_slot_toNat, v.entry.object]; rfl
  simp only [keysIn, placeItems, placeKeyOr, List.map_cons, List.map_nil, apply_ite keyOf,
    apply_ite itemKey, keyOf_entryKey, v.reference, h1, h2, h3, refOf_slot_toNat]
  rfl

variable (hU : Usize64) (h : Reads st ws s)

include hU h

/-- `free_slot`: the checks of a target slot and the reference that it gets. -/
theorem free_slot_spec (o : objects.ObjectRef) (i : U32) :
    capabilities.placing.free_slot st ws o i ⦃ r =>
      Agrees (fun r _ => entryRefOf r = placeRef s (refOf o) i.val) errorOf r
        (s.checkTarget (refOf o) i.val) ⦄ := by
  obtain ⟨v, hv, vv⟩ := spec_iff.mp (own_standing_spec hU o i h)
  have hr : entryRefOf (refIn o i v.generation) = placeRef s (refOf o) i.val := by
    rw [entryRefOf_refIn, vv.generation]
  unfold capabilities.placing.free_slot State.checkTarget
  simp only [hv, bind_ok, is_filled_eq, filled_eq_state, ← vv.state, lift]
  cases v.state <;> first | exact spec_of_eq rfl hr | exact spec_of_eq rfl rfl

/-- `check_slot`: the number of a target slot, then its checks. -/
theorem check_slot_spec (o : objects.ObjectRef) (slot : U64) :
    capabilities.placing.check_slot st ws o slot ⦃ r => Agrees (fun _ _ => True) errorOf r
      (if s.slots ≤ (word64 slot).toNat then .error .invalidSlot
        else s.checkTarget (refOf o) (word64 slot).toNat) ⦄ := by
  unfold capabilities.placing.check_slot
  simp only [word64_toNat, table_slot_eq, h.slots, bind_ok]
  by_cases hs : slot.val < s.slots
  swap
  · simp only [hs, Nat.le_of_not_lt hs, ↓reduceIte, branch_err, from_residual_err, bind_ok,
      spec_ok]
    rfl
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (free_slot_spec hU h o (scalarOf .U32 slot.val))
  rw [scalarOf_val (Nat.lt_trans (h.slots ▸ hs) st.slots.hmax)] at vy
  simp only [hs, Nat.not_le_of_lt hs, ↓reduceIte, branch_ok, bind_ok, hy]
  rcases y with y | y
  · obtain ⟨_, hc, -⟩ := agrees_ok_iff.mp vy
    simp only [hc, branch_ok, bind_ok, spec_ok]
    exact True.intro
  · rw [agrees_err_iff.mp vy]
    simp only [branch_err, from_residual_err, bind_ok, spec_ok]
    rfl

/-- `check_depth`: whether the entry that a reference names has a live path below the bound. -/
theorem check_depth_eq (r : capabilities.EntryRef) :
    capabilities.placing.check_depth st ws r =
      ok (if ((s.entryOf (entryRefOf r)).path.filter s.live).length < MAX_DEPTH then .Ok ()
        else .Err .DepthExceeded) := by
  obtain ⟨l, hl, vl⟩ := spec_iff.mp (path_spec hU r h)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU h l)
  have hd : a.len < capabilities.MAX_DEPTH ↔
      ((s.entryOf (entryRefOf r)).path.filter s.live).length < MAX_DEPTH := by
    rw [← (va.of_pad vl).len, UScalar.lt_equiv]; unfold capabilities.MAX_DEPTH; rfl
  unfold capabilities.placing.check_depth
  simp only [hl, ha, hd, bind_ok]
  exact (apply_ite ok _ _ _).symm

/-- `child` on a source that the lookup finds: the last checks, and a child of it at the end of the
chain of its children. -/
theorem child_spec (hw : s.WellFormed) {hdl : UInt64} {req si : Nat} {se : Entry}
    (hs : s.resolveHandle (refOf caller) hdl (.source req) = .ok (si, se))
    {parent : capabilities.EntryRef}
    (hp : entryRefOf parent = refAt (refOf caller) si se.generation) (he : EntryVal e se)
    {a : capabilities.reads.Ancestors} (ha : AncestorsOf s se.path a) (i : U32)
    (m : capabilities.Rights) (b : U64) (z : capabilities.EntryState) :
    capabilities.placing.child st ws holder i parent e a m b z ⦃ r =>
      Agrees (PlanVal s (refOf holder) i.val) errorOf r (childPlan s (refOf caller) si se
        (refOf holder) i.val (entryStateOf z) (byte m) (word64 b)) ⦄ := by
  obtain ⟨r, hr, vr⟩ := spec_iff.mp (free_slot_spec hU h holder i)
  have hd : a.len ≥ capabilities.MAX_DEPTH ↔ MAX_DEPTH ≤ (se.path.filter s.live).length := by
    rw [← ha.len, ge_iff_le, UScalar.le_equiv]; unfold capabilities.MAX_DEPTH; rfl
  unfold capabilities.placing.child childPlan
  rw [hr, bind_ok]
  rcases r with r | y
  swap
  · rw [agrees_err_iff.mp vr]
    simp only [branch_err, from_residual_err, bind_ok, spec_ok]
    rfl
  obtain ⟨_, hc, vr⟩ := agrees_ok_iff.mp vr
  obtain ⟨l, hl, vl⟩ := spec_iff.mp (child_path_spec parent a)
  simp only [hc, branch_ok, bind_ok, hd, live_or_none_eq hU _ h, cleared_eq, hl, is_none_eq]
  by_cases hn : MAX_DEPTH ≤ (se.path.filter s.live).length
  · simp only [hn, ↓reduceIte, spec_ok]; rfl
  simp only [hn, ↓reduceIte, spec_ok]
  have hn' : (se.path.filter s.live).length < 16 := Nat.lt_of_not_le hn
  have hv := (DeriveLemmas.source_ok hw hs).2.1
  refine ⟨vr, entryVal_of_fields rfl (congrArg EntryRef.generation vr)
    (congrArg EntryRef.epoch vr) he.kind rfl rfl he.object rfl entryRefOf_none ?_
    (Nat.succ_le_of_lt hn') ?_ entryRefOf_none entryRefOf_none entryRefOf_none, hp, ?_⟩
  · show l.val.map entryRefOf = pad16 (refAt (refOf caller) si se.generation ::
      se.path.filter s.live)
    rw [vl, List.map_cons, List.map_take, ha.live, hp, pad16, pad16, List.take_append,
      List.take_of_length_le (by omega), List.take_replicate, List.length_cons, List.cons_append,
      show min (15 - (se.path.filter s.live).length) (16 - (se.path.filter s.live).length) =
        16 - ((se.path.filter s.live).length + 1) by omega]
  · show entryRefOf (liveRef s e.last_child) = prevOf s (refAt (refOf caller) si se.generation)
    rw [entryRefOf_liveRef, he.last_child, source_prevOf hw hs]
  · show (!(entryRefOf (liveRef s e.first_child)).isNone) = _
    rw [entryRefOf_liveRef, he.first_child, liveOr_isNone, Bool.not_not, source_firstOf hw hs,
      (live_iff.1 hv).1]
    rfl

/-- `install`: the plan of a root entry. -/
theorem install_spec (o : objects.ObjectRef) (slot : U64) (k : objects.ObjectKind)
    (r : objects.ObjectRef) (rights record : U64) (hx : Agrees (slotOf · = ·) Objects.errorOf x
      (s.objects.resolve (refOf r) (objectKind (kindOf k)))) :
    capabilities.placing.install st ws o slot k r x rights record ⦃ y =>
      Agrees (PlanVal s (refOf o) (word64 slot).toNat) errorOf y (installPlan s (refOf o)
        (word64 slot) (kindOf k) (refOf r) (word64 rights) (word64 record)) ⦄ := by
  have hm : (word64 rights != 0 && Rights.holds (kindRights (kindOf k)) rights.val) =
      (Rights.wellFormed rights.val && Rights.holds (kindRights (kindOf k)) rights.val) := by
    have h0 : (word64 rights != 0) = (rights.val != 0) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ← word64_toNat]
      exact not_congr UInt64.toNat_inj.symm
    rw [h0, Rights.wellFormed]
    cases hh : Rights.holds (kindRights (kindOf k)) rights.val
    · rw [Bool.and_false, Bool.and_false]
    · have hle : rights.val ≤ kindRights (kindOf k) := by
        rw [Rights.holds, beq_iff_eq] at hh
        exact hh ▸ Nat.and_le_right
      have h31 : kindRights (kindOf k) ≤ 31 := by cases kindOf k <;> decide
      simp only [show decide (rights.val < 32) = true from decide_eq_true (by omega), Bool.and_true]
  have hz : (record != 0#u64) = !(word64 record == 0) := by
    rw [word64_beq_zero, Bool.eq_iff_iff, bne_iff_ne]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
  have hk : kindOf objects.ObjectKind.Reply = .reply := rfl
  unfold capabilities.placing.install installPlan
  simp only [word64_toNat, hm, well_formed_eq, table_slot_eq, h.slots, bind_ok]
  cases hf : Rights.wellFormed rights.val
  · simp only [Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte, branch_err,
      from_residual_err, bind_ok, spec_ok]
    rfl
  simp only [↓reduceIte, branch_ok, bind_ok, kind_rights_eq, holds_eq, kind_rights_val,
    wellFormed_val hf, Bool.true_and]
  cases Rights.holds (kindRights (kindOf k)) rights.val
  · exact spec_of_eq rfl rfl
  by_cases hs : slot.val < s.slots
  swap
  · simp only [hs, Nat.le_of_not_lt hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, branch_err,
      from_residual_err, bind_ok, spec_ok]
    rfl
  simp only [hs, Nat.not_le_of_lt hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, branch_ok,
    bind_ok, of_object_eq, same_kind_eq, hk]
  rcases x with x | x
  swap
  · rw [agrees_err_iff.mp hx, spec_ok]
    exact errorOf_ofObject x
  obtain ⟨sl, hsl, -⟩ := agrees_ok_iff.mp hx
  obtain ⟨t, ht, vt⟩ := spec_iff.mp (free_slot_spec hU h o (scalarOf .U32 slot.val))
  have hi : (scalarOf .U32 slot.val).val = slot.val :=
    scalarOf_val (Nat.lt_trans (h.slots ▸ hs) st.slots.hmax)
  rw [hi] at vt
  simp only [hsl, ht, bind_ok, hz]
  simp only [bne]
  have hb := Bool.eq_false_or_eq_true (word64 record == 0)
  have hy := Bool.eq_false_or_eq_true (kindOf k == .reply)
  rcases t with t | y
  on_goal 2 => have hc := agrees_err_iff.mp vt
  on_goal 1 =>
    obtain ⟨_, hc, vt⟩ := agrees_ok_iff.mp vt
    have hv : PlanVal s (refOf o) slot.val ⟨t, { clearedIn .Usable t.generation t.epoch with
        kind := k, rights := scalarOf .U8 rights.val, object := r, badge := record },
        capabilities.EntryRef.NONE, false⟩
        (⟨.usable, kindOf k, UInt8.ofNat rights.val, refOf r, word64 record, []⟩, .none) := by
      refine ⟨vt, entryVal_of_fields rfl (congrArg EntryRef.generation vt)
        (congrArg EntryRef.epoch vt) rfl (byte_scalarOf _) rfl rfl rfl entryRefOf_none
        reads_none_path (Nat.zero_le _) ?_ entryRefOf_none entryRefOf_none entryRefOf_none,
        entryRefOf_none, rfl⟩
      show entryRefOf capabilities.EntryRef.NONE = prevOf s .none
      rw [entryRefOf_none, prevOf]
      split <;> simp only [not_live_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rcases hb with hb | hb <;> rcases hy with hy | hy <;>
      simp only [hb, hy, hc, branch_ok, branch_err, from_residual_err, cleared_eq, bind_ok,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, spec_ok] <;>
      first | exact hv | rfl

variable (hw : s.WellFormed)
  (he : EntryVal e (s.view (refOf caller) (Handle.slot (word64 hd))))
  (hx : Agrees (slotOf · = ·) Objects.errorOf x (s.objects.resolve (refOf e.object)
    (objectKind (kindOf e.kind))))

include hw he hx

/-- `derive`: the plan of a derivation and, with the badge 0, of a reservation. -/
theorem derive_spec (rights : U64) (holder : objects.ObjectRef) (slot badge : U64)
    (z : capabilities.EntryState) :
    capabilities.placing.derive st ws caller hd e x rights holder slot badge z ⦃ r =>
      Agrees (PlanVal s (refOf holder) (word64 slot).toNat) errorOf r
        (derivePlan s (refOf caller) (word64 hd) (word64 rights) (refOf holder) (word64 slot)
          (word64 badge) (entryStateOf z)) ⦄ := by
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU h e.path)
  replace va := va.of_pad he.path
  unfold capabilities.placing.derive derivePlan
  simp only [word64_toNat, well_formed_eq, table_slot_eq, h.slots, bind_ok]
  cases hf : Rights.wellFormed rights.val
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err,
      bind_ok, spec_ok]
    rfl
  obtain ⟨y, hy, vy⟩ := spec_iff.mp
    (source_spec (n := scalarOf .U8 rights.val) h.slots he hx va.marked)
  rw [wellFormed_val hf] at vy
  by_cases hs : slot.val < s.slots
  swap
  · simp only [hs, Nat.le_of_not_lt hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, branch_ok,
      branch_err, from_residual_err, bind_ok, spec_ok]
    rfl
  simp only [hs, Nat.not_le_of_lt hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, branch_ok,
    bind_ok, ha, hy, minted_eq, reference_of_eq, wellFormed_val hf, he.kind, he.badge]
  rcases y with y | y
  swap
  · rw [agrees_err_iff.mp vy]
    simp only [branch_err, from_residual_err, bind_ok, spec_ok]
    rfl
  obtain ⟨⟨si, se⟩, hr, hq⟩ := agrees_ok_iff.mp vy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  rw [hr]
  simp only [branch_ok, bind_ok]
  split
  · simp only [branch_err, from_residual_err, bind_ok, spec_ok]
    rfl
  · have hc := child_spec hU h (holder := holder) hw hr (handleRef_of_resolve hr) he va
      (scalarOf .U32 slot.val) (scalarOf .U8 rights.val)
      (if word64 badge == 0 then e.badge else badge) z
    rw [byte_scalarOf, scalarOf_val (Nat.lt_trans (h.slots ▸ hs) st.slots.hmax), apply_ite word64,
      he.badge] at hc
    simp only [branch_ok, bind_ok]
    exact hc

end State

/-! ## The checks of a delivery, and a receiver whose pool number is unknown -/

section Entries

variable {T : capabilities.Tables} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : Krepi.Spec.Objects.WriteSet} {s : State}

/-- `Tables::check_slot`: `InvalidSlot` beyond the tables, or the checks of the target slot. -/
theorem tables_check_slot_spec (hU : Usize64) (hB : StateRepr T t ws B s) (o : objects.ObjectRef)
    (slot : U64) :
    capabilities.Tables.check_slot T t ws o slot ⦃ r => Agrees (fun _ _ => True) errorOf r
      (if s.slots ≤ (word64 slot).toNat then .error .invalidSlot
        else s.checkTarget (refOf o) (word64 slot).toNat) ⦄ := by
  unfold capabilities.Tables.check_slot
  simp only [entries_eq, stored_eq, bind_ok]
  exact check_slot_spec hU (reads_of_run (run_start hB)) o slot

/-- `Tables::check_depth` on any reference. -/
theorem tables_check_depth_eq (hU : Usize64) (hB : StateRepr T t ws B s)
    (r : capabilities.EntryRef) :
    capabilities.Tables.check_depth T t ws r =
      ok (if ((s.entryOf (entryRefOf r)).path.filter s.live).length < MAX_DEPTH then .Ok ()
        else .Err .DepthExceeded) := by
  unfold capabilities.Tables.check_depth
  simp only [entries_eq, stored_eq, bind_ok]
  exact check_depth_eq hU (reads_of_run (run_start hB)) r

/-- `Tables::check_depth` on a source that resolves: the check of the path of its new child. -/
theorem tables_check_depth_spec (hU : Usize64) (hB : StateRepr T t ws B s) (hw : s.WellFormed)
    {caller : ObjectRef} {hd : UInt64} {c : Checks} {si : Nat} {se : Entry}
    (hs : s.resolveHandle caller hd c = .ok (si, se)) {r : capabilities.EntryRef}
    (hr : entryRefOf r = refAt caller si se.generation) :
    capabilities.Tables.check_depth T t ws r ⦃ y =>
      Agrees (fun _ z => z.1 = entryRefOf r) errorOf y (s.newPath caller si se) ⦄ := by
  refine spec_of_eq (tables_check_depth_eq hU hB r) ?_
  have hn : s.newPath caller si se =
      if MAX_DEPTH < (se.path.filter s.live).length + 1 then .error .depthExceeded
      else .ok (refAt caller si se.generation, s.childPath (refAt caller si se.generation) se) :=
    rfl
  rw [hr, (CloseLemmas.target_ok hw hs).2.2.1, hn]
  by_cases hl : (se.path.filter s.live).length < MAX_DEPTH
  · rw [ite_eq_left hl, ite_eq_right (Nat.not_lt.2 hl)]; exact rfl
  · rw [ite_eq_right hl, ite_eq_left (Nat.lt_succ_of_le (Nat.not_lt.1 hl))]; exact rfl

/-- `derivePlan_placing` for a receiver that is live but for its pool number, which no plan and no
filling reads. -/
theorem derivePlan_occupied {caller holder : ObjectRef} {source rights slot badge : UInt64}
    {st : EntryState} {c : Capability} {P : EntryRef} (hw : s.WellFormed) (he : s.EpochsMatch)
    (ho : Occupied s holder) (hst : st = .usable ∨ st = .reservedCopy ∨ st = .reservedMove)
    (h : derivePlan s caller source rights holder slot badge st = .ok (c, P)) :
    Placing s holder slot.toNat c P ∧
      s.reserveKeys caller source holder slot = s.placeKeys holder slot.toNat c P := by
  obtain ⟨sl, hsl, hlv⟩ := ho
  have ha : s.alive { holder with pool := s.objects.first } := by
    refine ⟨sl, ?_⟩
    unfold Krepi.Spec.Objects.ObjectTable.resolve
    simp [Krepi.Spec.Objects.Kind.pool?, Krepi.Spec.Objects.ObjectTable.numberNat,
      Krepi.Spec.Objects.Pool.offset, hsl, hlv]
  obtain ⟨hp, hk⟩ := derivePlan_placing (holder := { holder with pool := s.objects.first }) hw he
    (.inr ha) hst h
  exact ⟨⟨hp.wf, hp.target, hp.state, hp.object,
    hp.parent.imp_right fun ⟨h1, h2, _⟩ => ⟨h1, h2, sl, hsl, hlv⟩⟩, hk⟩

end Entries

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
