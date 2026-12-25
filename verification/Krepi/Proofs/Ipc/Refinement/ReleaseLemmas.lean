module

public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Ipc.Refinement.BufferLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas

/-!
# IPC: the release of an object on the copies of a buffer

- `release_copies_spec`, every path of `ObjectTable::release`: the release of
  the specification, or its error with the buffer unchanged, and what the
  specification does not read: the keys stay at their places, and every copy
  but those of the slot and of the counts of its pool stays as it was, beyond
  the length of the buffer as well (`Released`);
- `release_spec`, the same on a buffer whose copies fit the table;
- `release_refused`, the refusal of a reference whose pool number is not that
  of the pool of the kind, without a premise on the table or the buffer.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Ipc.Caps (keysOf Kept)
open Krepi.Statements.Ipc.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

/-- The result `x` and the buffer `ws'` of a release of the object `r` of kind
`k` on the buffer `ws`, which stands for `B`: those of `ObjectTable.release`,
with the keys of the buffer as they were, and its copies but the two of the
object, also at the places beyond its length, which nothing reads. -/
structure Released (T : ObjectTable) (B : WriteSet) (ws : objects.WriteSet)
    (r : objects.ObjectRef) (k : Kind) (x : core.result.Result Unit objects.ObjectError)
    (ws' : objects.WriteSet) : Prop where
  writes : Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) ws x ws'
    ((T.release B (refOf r) k).map (·, ()))
  len : ws'.len = ws.len
  keys : keysOf ws' = keysOf ws
  array : ws'.keys = ws.keys
  rest : ∀ j, ws.len.val ≤ j → ws'.copies.val[j]? = ws.copies.val[j]?
  kept : ∀ q, k.pool? = some q → Kept ws ws' [.slot q r.slot.val, .counts q]

theorem released_refused {T : ObjectTable} {B : WriteSet} {ws : objects.WriteSet}
    {r : objects.ObjectRef} {k : Kind} {e : objects.ObjectError}
    (h : T.release B (refOf r) k = .error (errorOf e)) : Released T B ws r k (.Err e) ws where
  writes := by rw [h]; exact ⟨rfl, rfl⟩
  len := rfl
  keys := rfl
  array := rfl
  rest _ _ := rfl
  kept _ _ := kept_refl ws _

/-- What a release writes once its checks have passed, as the code computes
it: the slot free at the next generation, or retired at the last, with the
record of 0, and one slot of the counts moved from allocated to free or to
retired. -/
theorem release_outcome {P : Pool} {r : ObjectRef} {copy : objects.Slot} {counts : objects.Counts}
    (hl : (slotOf copy).liveAt r.generation = true) (hd : P ≠ .deviceDirectory)
    (ho : P = .process → (slotOf copy).record.onlyTables = true)
    (hfree : counts.free.val + 1 < 2 ^ 64) (hretired : counts.retired.val + 1 < 2 ^ 64) :
    (∃ n m, U64.checked_add copy.generation 1#u64 = none ∧
      objects.table.less_one counts.allocated = ok n ∧ counts.retired + 1#u64 = ok m ∧
      ObjectTable.releaseCopy P r (slotOf copy) (countsOf counts) =
        .ok (slotOf ⟨.Retired, copy.generation, objects.NO_USAGE⟩,
          countsOf ⟨counts.free, n, m⟩)) ∨
    ∃ g n m, U64.checked_add copy.generation 1#u64 = some g ∧
      objects.table.less_one counts.allocated = ok n ∧ counts.free + 1#u64 = ok m ∧
      ObjectTable.releaseCopy P r (slotOf copy) (countsOf counts) =
        .ok (slotOf ⟨.Free, g, objects.NO_USAGE⟩, countsOf ⟨m, n, counts.retired⟩) := by
  have hg := U64.checked_add_bv_spec copy.generation 1#u64
  have hmax := U64.max_eq
  have h1 : (1#u64).val = 1 := rfl
  obtain ⟨n, hn, hnv⟩ := spec_iff.1 (less_one_spec counts.allocated)
  cases hc : U64.checked_add copy.generation 1#u64 with
  | none =>
    rw [hc] at hg
    dsimp only at hg
    obtain ⟨m, hm, hmv⟩ := spec_iff.1
      (U64.add_spec (x := counts.retired) (y := 1#u64) (by omega))
    refine .inl ⟨n, m, rfl, hn, hm, ?_⟩
    rw [buffer_releaseCopy_retire hl hd ho (by
      simp only [slotOf, word64_toNat, GENERATION_MAX]; omega)]
    simp only [slotOf, stateOf, countsOf, recordOf_no_usage, hnv, hmv, h1]
  | some g =>
    rw [hc] at hg
    dsimp only at hg
    obtain ⟨m, hm, hmv⟩ := spec_iff.1
      (U64.add_spec (x := counts.free) (y := 1#u64) (by omega))
    refine .inr ⟨g, n, m, rfl, hn, hm, ?_⟩
    rw [buffer_releaseCopy_free hl hd ho (by
      simp only [slotOf, word64_toNat, GENERATION_MAX]; omega)]
    have hw : word64 g = word64 copy.generation + 1 := objects_word64_add hg.2.1
    simp only [slotOf, stateOf, countsOf, recordOf_no_usage, hnv, hmv, h1, hw]

/-- The two copies that a release writes. -/
theorem released_write {T : ObjectTable} {B : WriteSet} {ws : objects.WriteSet}
    {r : objects.ObjectRef} {k : Kind} {p : objects.Pool} (hB : WriteSetRepr ws B)
    (hn : B.keys.Nodup) (hk : k.pool? = some (poolOf p)) {s' : objects.Slot} {c' : objects.Counts}
    (h : T.release B (refOf r) k = .ok ((B.update (.slot (poolOf p) r.slot.val)
      (.slot (slotOf s'))).update (.counts (poolOf p)) (.counts (countsOf c')))) :
    Released T B ws r k (.Ok ())
      (putCopy (putCopy ws (.Slot p r.slot) (.Slot s')) (.Counts p) (.Counts c')) where
  writes := by
    have h1 := writeSetRepr_putCopy hB hn (.Slot p r.slot) (.Slot s')
    have hn' := hn
    rw [writeSetRepr_keysOf hB, ← keysOf_putCopy ws (.Slot p r.slot) (.Slot s'),
      ← writeSetRepr_keysOf h1] at hn'
    rw [h]
    exact ⟨trivial, writeSetRepr_putCopy h1 hn' (.Counts p) (.Counts c')⟩
  len := by rw [putCopy_len, putCopy_len]
  keys := by rw [keysOf_putCopy, keysOf_putCopy]
  array := by rw [putCopy_keys, putCopy_keys]
  rest j hj := by
    have h1 : bufferPlace (putCopy ws (.Slot p r.slot) (.Slot s')) (keyOf (.Counts p)) ≠ some j :=
      fun h => by have := (placeOf_lt h).1; rw [putCopy_len] at this; omega
    have h2 : bufferPlace ws (keyOf (.Slot p r.slot)) ≠ some j :=
      fun h => by have := (placeOf_lt h).1; omega
    rw [putCopy_copies, ite_eq_right h1, putCopy_copies, ite_eq_right h2]
  kept q hq := by
    obtain rfl : poolOf p = q := Option.some.inj (hk.symm.trans hq)
    exact kept_trans (kept_mono (kept_putCopy _ _ _) (by simp [keyOf]))
      (kept_mono (kept_putCopy _ _ _) (by simp [keyOf]))

/-- `release_copies` on every path, for a table `T` of the capacities and the
first pool number: the errors in the order of `ObjectTable.release`, a buffer
without one of the two copies among them. -/
theorem release_copies_spec {T : ObjectTable} (c : objects.Capacities) (first : U64)
    (ws : objects.WriteSet) {B : WriteSet} (r : objects.ObjectRef) (k : objects.ObjectKind)
    (hcaps : T.caps = capsOf c) (hf : T.first = word64 first) (hB : WriteSetRepr ws B)
    (hn : B.keys.Nodup)
    (hc : ∀ p n, B.counts? p = some n → n.free + 1 < 2 ^ 64 ∧ n.retired + 1 < 2 ^ 64) :
    objects.table.release_copies c first ws r k ⦃ x ws' =>
      Released T B ws r (kindOf k) x ws' ⦄ := by
  obtain ⟨o, ho, hk⟩ := spec_iff.1 (kind_pool_spec k)
  unfold objects.table.release_copies
  rw [ho, bind_ok]
  cases o with
  | none => exact spec_of_eq rfl (released_refused (buffer_release_noPool hk.symm))
  | some p =>
  have hk' : (kindOf k).pool? = some (poolOf p) := hk.symm
  have hN : T.numberNat (poolOf p) = first.val + (poolOf p).offset := by
    rw [ObjectTable.numberNat, hf, word64_toNat]
  dsimp only
  rw [numbers_eq, bind_ok]
  by_cases hnum : first.val + (poolOf p).offset = r.pool.val
  swap
  · simp only [hnum, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact spec_of_eq rfl (released_refused (buffer_release_wrongNumber hk'
      (by rw [hN, refOf_pool_toNat]; exact hnum)))
  have hN' : T.numberNat (poolOf p) = (refOf r).pool.toNat := by rw [hN, refOf_pool_toNat, hnum]
  obtain ⟨n, hcn, hnv⟩ := spec_iff.1 (capacity_spec c p)
  simp only [hnum, decide_true, ↓reduceIte, hcn, bind_ok]
  have hcap : T.capacity (poolOf p) = n.val := by rw [ObjectTable.capacity, hcaps, hnv]
  by_cases hge : r.slot ≥ n
  · simp only [hge, ↓reduceIte]
    exact spec_of_eq rfl (released_refused (buffer_release_beyond hk' hN'
      (by rw [hcap, refOf_slot_toNat]; exact hge)))
  have hlt : (refOf r).slot.toNat < T.capacity (poolOf p) := by
    rw [hcap, refOf_slot_toNat]; exact Nat.not_le.1 hge
  have hslot : B.slot? (poolOf p) (refOf r).slot.toNat =
      ((heldCopy ws (.slot (poolOf p) r.slot.val)).bind slotOfCopy).map slotOf := by
    rw [refOf_slot_toNat]; exact writeSetRepr_slot? hB p r.slot.val
  have hcounts : B.counts? (poolOf p) =
      ((heldCopy ws (.counts (poolOf p))).bind countsOfCopy).map countsOf :=
    writeSetRepr_counts? hB p
  simp only [hge, ↓reduceIte]
  rcases objects_position_cases ws (.Slot p r.slot) with
    ⟨h1, -, hc1⟩ | ⟨a₁, c₁, h1, hp1, hc1, hi1, hu1⟩ <;>
    simp only [keyOf] at hc1 <;> rw [hc1] at hslot <;> simp only [h1, bind_ok]
  · exact spec_of_eq rfl (released_refused (buffer_release_noSlot hk' hN' hlt hslot))
  rcases objects_position_cases ws (.Counts p) with
    ⟨h2, -, hc2⟩ | ⟨a₂, c₂, h2, hp2, hc2, hi2, hu2⟩ <;>
    simp only [keyOf] at hc2 <;> rw [hc2] at hcounts <;> simp only [h2, bind_ok]
  · exact spec_of_eq rfl (released_refused (buffer_release_noCounts hk' hN' hlt hcounts))
  simp only [Option.bind_some] at hslot hcounts
  simp only [hi1, hi2, bind_ok, slot_copy_eq, counts_copy_eq]
  cases hs1 : slotOfCopy c₁ with
  | none =>
    rw [hs1] at hslot
    exact spec_of_eq rfl (released_refused (buffer_release_noSlot hk' hN' hlt hslot))
  | some copy =>
  rw [hs1] at hslot
  cases hs2 : countsOfCopy c₂ with
  | none =>
    rw [hs2] at hcounts
    exact spec_of_eq rfl (released_refused (buffer_release_noCounts hk' hN' hlt hcounts))
  | some counts =>
  rw [hs2] at hcounts
  have hrel := buffer_release_copy (T := T) (B := B) hk' hN' hlt hslot hcounts
  rw [refOf_slot_toNat] at hrel
  obtain ⟨hfree, hretired⟩ := hc _ _ hcounts
  simp only [live_at_eq, bind_ok]
  by_cases hl : (slotOf copy).liveAt (word64 r.generation) = true
  swap
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    refine spec_of_eq rfl (released_refused ?_)
    rw [hrel,
      buffer_releaseCopy_stale (by simpa only [refOf_generation, Bool.not_eq_true] using hl)]
    rfl
  simp only [hl, ↓reduceIte, same_pool_eq, bind_ok]
  by_cases hd : poolOf p = poolOf .DeviceDirectory
  · simp only [hd, decide_true, ↓reduceIte]
    refine spec_of_eq rfl (released_refused ?_)
    rw [hrel, buffer_releaseCopy_directory hl hd]; rfl
  simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b, hb, hbv⟩ := spec_iff.1 (only_tables_spec copy.record)
  have hput : ∀ s' c',
      { ws with copies := (ws.copies.set a₁ (.Slot s')).set a₂ (.Counts c') } =
        putCopy (putCopy ws (.Slot p r.slot) (.Slot s')) (.Counts p) (.Counts c') := by
    intro s' c'
    have hp : bufferPlace (putCopy ws (.Slot p r.slot) (.Slot s')) (keyOf (.Counts p)) =
        some a₂.val := by rw [bufferPlace, keysOf_putCopy]; exact hp2
    rw [putCopy_eq_set hp, putCopy_eq_set hp1]
  by_cases ho : poolOf p = .process → (slotOf copy).record.onlyTables = true
  swap
  · -- a process slot whose record counts a usage
    obtain ⟨hpr, hu⟩ := Classical.not_imp.1 ho
    have hbf : b = false := by rw [hbv]; exact Bool.eq_false_iff.2 hu
    simp only [show poolOf p = poolOf .Process from hpr, decide_true, ↓reduceIte, hb, hbf, bind_ok,
      Bool.false_eq_true]
    refine spec_of_eq rfl (released_refused ?_)
    rw [hrel, buffer_releaseCopy_busy hl hpr (Bool.eq_false_iff.2 hu)]; rfl
  have hbt : poolOf p = poolOf .Process → b = true := fun h => by rw [hbv]; exact ho h
  rcases release_outcome (r := refOf r) hl hd ho hfree hretired with
    ⟨n, m, h3, h4, h5, hrc⟩ | ⟨g, n, m, h3, h4, h5, hrc⟩ <;>
    rw [hrc] at hrel <;>
    by_cases hpr : poolOf p = poolOf .Process <;>
    simp only [hpr, hbt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hb, bind_ok,
      lift, h3, h4, h5, hu1, hu2, hput] <;>
    exact spec_of_eq rfl (released_write hB hn hk' hrel)

/-- `ObjectTable::release` of a reference of no pool of the kind is refused at once. -/
theorem release_refused (t : objects.ObjectTable) (ws : objects.WriteSet)
    (r : objects.ObjectRef) (k : objects.ObjectKind)
    (h : ∀ p, (kindOf k).pool? = some p → (tableOf t).numberNat p ≠ r.pool.val) :
    objects.table.ObjectTable.release t ws r k = ok (.Err .WrongPool, ws) := by
  obtain ⟨o, ho, hk⟩ := spec_iff.1 (kind_pool_spec k)
  unfold objects.table.ObjectTable.release objects.table.release_copies
  rw [ho, bind_ok]
  cases o with
  | none => rfl
  | some p =>
    have hn := h _ hk.symm
    rw [tableOf_numberNat] at hn
    simp only [numbers_eq, bind_ok, hn, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The counts of a buffer whose copies fit the table. -/
theorem release_counts_lt {T : ObjectTable} {B : WriteSet} (hw : B.WellFormed T) (hf : B.Fits T) :
    ∀ p n, B.counts? p = some n → n.free + 1 < 2 ^ 64 ∧ n.retired + 1 < 2 ^ 64 := by
  intro p n h
  have := buffer_counts_lt hw hf h
  omega

/-- `ObjectTable::release` on a buffer whose copies fit the table. -/
theorem release_spec (t : objects.ObjectTable) (ws : objects.WriteSet) {B : WriteSet}
    (r : objects.ObjectRef) (k : objects.ObjectKind) (hB : WriteSetRepr ws B)
    (hw : B.WellFormed (tableOf t)) (hfit : B.Fits (tableOf t)) :
    objects.table.ObjectTable.release t ws r k ⦃ x ws' =>
      Released (tableOf t) B ws r (kindOf k) x ws' ⦄ := by
  unfold objects.table.ObjectTable.release
  exact release_copies_spec t.capacities t.first ws r k rfl rfl hB hw.2.1
    (release_counts_lt hw hfit)

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
