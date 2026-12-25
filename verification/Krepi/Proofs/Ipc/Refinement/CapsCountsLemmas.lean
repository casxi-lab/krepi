module

public import Krepi.Statements.Ipc.CapabilitiesRepresentation
public import Krepi.Proofs.Ipc.Refinement.CapsWordsLemmas
public import Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.ObjectsStoreLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the counts of capabilities

- The changed counts of a write set: `current_eq` and `change_eq`, and what a
  change leaves (`changesIn_withCount`, `readCount_withCount`,
  `changesShaped_withCount`).
- Their write into the table: `counts_write_spec` and
  `tables_write_counts_spec` for any changed counts, by `CountsWritten`;
  `write_counts_reads`, that the table then holds the counts that the write
  entries read before; and `write_counts_none`, without a changed count.
- At rest, the two relations of the tables are one (`stateRepr_of_stored`,
  `stored_of_empty`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Pool ObjectTable)
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf kindOf poolOf capsOf tableOf InPlace)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-! ## Loops that search -/

private theorem counts_next {x : Usize} (h : x.val < 64) :
    x + 1#usize = ok (scalarOf .Usize (x.val + 1)) ∧
      (scalarOf .Usize (x.val + 1)).val = x.val + 1 := by
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  have h1 : m.val = x.val + 1 := hv
  rw [← eq_scalarOf h1]
  exact ⟨hm, h1⟩

/-- A loop over the places of `l` that answers at the first item with `p`, by
`f`, and with `d` at the end. -/
private theorem counts_search {α β : Type} {l : List α} {p : α → Bool} (hl : l.length ≤ 64)
    {body : Usize → Result (ControlFlow Usize β)} {f : ∀ i : Usize, i.val < l.length → β} {d : β}
    (step : ∀ i (h : i.val < l.length), body i =
      ok (if p l[i.val] then .done (f i h) else .cont (scalarOf .Usize (i.val + 1))))
    (stop : ∀ i : Usize, l.length ≤ i.val → body i = ok (.done d)) {Q : Option Nat → β → Prop}
    (hit : ∀ i h, Q (some i.val) (f i h)) (miss : Q none d) :
    loop body 0#usize ⦃ r => Q (l.findIdx? p) r ⦄ := by
  apply loop.spec_decr_nat (measure := fun (i : Usize) => l.length - i.val)
    (inv := fun (i : Usize) => ∀ j (hj : j < l.length), j < i.val → p l[j] = false)
  · intro i hi
    by_cases h : i.val < l.length
    · rw [step i h]
      cases hp : p l[i.val] with
      | true =>
        refine spec_of_eq (a := .done (f i h)) rfl ?_
        show Q _ _
        rw [findIdx?_some_of h hp hi]
        exact hit i h
      | false =>
        have hv := (counts_next (x := i) (by omega)).2
        refine spec_of_eq (a := .cont _) rfl ⟨fun j hj hji => ?_, by rw [hv]; omega⟩
        rw [hv] at hji
        rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h' | rfl
        · exact hi j hj h'
        · exact hp
    · refine spec_of_eq (stop i (Nat.le_of_not_lt h)) ?_
      show Q _ _
      rw [findIdx?_none_of (Nat.le_of_not_lt h) hi]
      exact miss
  · exact fun _ _ h => absurd h (Nat.not_lt_zero _)

/-! ## The changed counts -/

/-- The changed counts: the first `len` items. -/
def changesIn (C : capabilities.Changes) : List capabilities.Change :=
  C.items.val.take C.len.val

/-- Whether a changed count is that of slot `i` of pool `q`. -/
def isChange (q : Pool) (i : Nat) (c : capabilities.Change) : Bool :=
  poolOf c.pool == q && c.slot.val == i

/-- The place of slot `i` of pool `p`: that of its changed count, and the end
of the changed counts when it has none. -/
def placeFor (C : capabilities.Changes) (p : objects.Pool) (i : U32) : Nat :=
  (changesIn C).findIdx (isChange (poolOf p) i.val)

/-- The count that a write entry reads, by the changed count of the slot. -/
theorem readCount_eq (T : capabilities.Tables) (t : objects.ObjectTable) (q : Pool) (i : Nat) :
    readCount T t q i =
      ((changesIn T.changes).find? (isChange q i)).elim (storedCount t q i) (·.count.val) := by
  rw [readCount, show (changesOf T).find? (fun c => poolOf c.pool == q && c.slot.val == i) =
    (changesIn T.changes).find? (isChange q i) from rfl]
  cases (changesIn T.changes).find? (isChange q i) <;> rfl

theorem names_eq (c : capabilities.Change) (p : objects.Pool) (i : U32) :
    capabilities.counts.names c p i = ok (isChange (poolOf p) i.val c) := by
  unfold capabilities.counts.names
  simp only [pool_number_eq, bind_ok]
  rw [ite_ok_false, ok.injEq, Bool.eq_iff_iff, isChange, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq, beq_iff_eq, pool_number_inj]
  exact and_congr_right fun _ => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

section Change

variable (C : capabilities.Changes) (p : objects.Pool) (i : U32)

theorem changesIn_length : (changesIn C).length = min C.len.val 64 := by
  rw [changesIn, List.length_take, Array.property]; rfl

private theorem counts_index {C : capabilities.Changes} {a : Usize} {c : capabilities.Change}
    (h : (changesIn C)[a.val]? = some c) :
    a.val < C.len.val ∧ a.val < 64 ∧ Array.index_usize C.items a = ok c := by
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hl := h'
  rw [changesIn_length, Nat.lt_min] at hl
  refine ⟨hl.1, hl.2, ?_⟩
  rw [index_usize_eq C.items a (by rw [Array.property]; exact hl.2)]
  simp only [changesIn, List.getElem_take]

/-- `position`: the place of the first changed count of the slot, or none. -/
theorem position_spec : capabilities.counts.position C p i ⦃ o =>
    o.map (·.val) = (changesIn C).findIdx? (isChange (poolOf p) i.val) ⦄ := by
  have hl := changesIn_length C
  unfold capabilities.counts.position capabilities.counts.position_loop
  refine counts_search (f := fun j _ => some j) (d := none) (by omega) (fun j h => ?_)
    (fun j h => ?_) (Q := fun n o => Option.map (·.val) o = n) (fun _ _ => rfl) rfl
  · obtain ⟨h1, h2, hx⟩ := counts_index (List.getElem?_eq_getElem h)
    simp only [capabilities.counts.position_loop.body, write_set_capacity_eq,
      show j < C.len from h1, show j < 64#usize from h2, ↓reduceIte, hx, bind_ok, names_eq,
      (counts_next h2).1]
    cases isChange (poolOf p) i.val (changesIn C)[j.val] <;> rfl
  · simp only [capabilities.counts.position_loop.body, write_set_capacity_eq]
    by_cases h1 : j < C.len
    · simp only [h1, show ¬ j < 64#usize by scalar_tac, ↓reduceIte]
    · simp only [h1, ↓reduceIte]

/-- What `position` finds: nothing, and the place is the end, or the place of a
changed count of the slot. -/
private theorem counts_position :
    (capabilities.counts.position C p i = ok none ∧ placeFor C p i = (changesIn C).length) ∨
    ∃ a m, capabilities.counts.position C p i = ok (some a) ∧ placeFor C p i = a.val ∧
      (changesIn C)[a.val]? = some ⟨p, i, m⟩ := by
  obtain ⟨o, ho, hv⟩ := spec_iff.1 (position_spec C p i)
  cases o with
  | none => exact .inl ⟨ho, List.findIdx?_eq_none_iff_findIdx_eq.1 hv.symm⟩
  | some a =>
    replace hv : (changesIn C).findIdx? (isChange (poolOf p) i.val) = some a.val := hv.symm
    obtain ⟨h, hc, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hv
    refine .inr ⟨a, (changesIn C)[a.val].count, ho,
      (List.findIdx?_eq_some_iff_findIdx_eq.1 hv).2, ?_⟩
    rw [List.getElem?_eq_getElem h]
    generalize (changesIn C)[a.val] = c at hc ⊢
    obtain ⟨q, j, m⟩ := c
    simp only [isChange, Bool.and_eq_true, beq_iff_eq] at hc
    cases poolOf_inj.1 hc.1
    cases UScalar.eq_of_val_eq hc.2
    rfl

/-- `current`: the changed count of the slot, and without one the count of the
table, 0 for none. -/
theorem current_eq (stored : Option U64) : capabilities.counts.current C p i stored =
    ok (((changesIn C).find? (isChange (poolOf p) i.val)).elim (stored.getD 0#u64)
      (·.count)) := by
  have hf : (changesIn C).find? (isChange (poolOf p) i.val) = (changesIn C)[placeFor C p i]? :=
    List.find?_eq_getElem?_findIdx
  unfold capabilities.counts.current
  rcases counts_position C p i with ⟨h, hp⟩ | ⟨a, m, h, hp, hm⟩
  · rw [hf, hp, List.getElem?_eq_none (Nat.le_refl _)]
    simp only [h, bind_ok, Option.elim_none]
    cases stored <;> rfl
  · simp only [h, bind_ok, (counts_index hm).2.2, hf, hp, hm, Option.elim_some]

/-- With the count of the table, `current` is the count that a write entry
reads. -/
theorem current_spec (T : capabilities.Tables) (t : objects.ObjectTable) :
    capabilities.counts.current T.changes p i (countIn t p i.val) ⦃ n =>
      n.val = readCount T t (poolOf p) i.val ⦄ := by
  refine spec_of_eq (current_eq _ _ _ _) ?_
  rw [readCount_eq, ← countIn_elim]
  cases (changesIn T.changes).find? (isChange (poolOf p) i.val) <;> cases countIn t p i.val <;> rfl

/-- The changed counts with the count `n` at the place of slot `i` of pool
`p`, one more when the slot had none. -/
def withCount (n : U64) : capabilities.Changes where
  items := .from (C.items.val.set (placeFor C p i) ⟨p, i, n⟩)
    (by rw [List.length_set]; exact C.items.property)
  len := if placeFor C p i < C.len.val then C.len else scalarOf .Usize (C.len.val + 1)

/-- `change`: the changed count of the slot replaced, a new one at the end, and
`WriteSetFull` with nothing changed when 64 others leave no place. -/
theorem change_eq (n : U64) : capabilities.counts.change C p i n =
    ok (if placeFor C p i < 64 then (.Ok (), withCount C p i n)
      else (.Err (.Object .WriteSetFull), C)) := by
  have hl := changesIn_length C
  unfold capabilities.counts.change
  rcases counts_position C p i with ⟨h, hp⟩ | ⟨a, m, h, hp, hm⟩
  · simp only [h, bind_ok, write_set_capacity_eq]
    by_cases hf : C.len ≥ 64#usize
    · have hf' : 64 ≤ C.len.val := by scalar_tac
      simp only [hf, ↓reduceIte, show ¬ placeFor C p i < 64 by omega]
    · have hf' : C.len.val < 64 := by scalar_tac
      have hq : placeFor C p i = C.len.val := by omega
      have hu := eq_ok_of_spec
        (Array.update_spec C.items C.len ⟨p, i, n⟩ (by simpa using hf'))
      have hw : withCount C p i n =
          ⟨C.items.set C.len ⟨p, i, n⟩, scalarOf .Usize (C.len.val + 1)⟩ := by
        simp only [withCount, hq, Nat.lt_irrefl, ↓reduceIte]; rfl
      simp only [hf, hq, hf', ↓reduceIte, hu, bind_ok, (counts_next hf').1, hw]
  · obtain ⟨hn, h64, hx⟩ := counts_index hm
    have hb : Array.index_mut_usize C.items a = ok (⟨p, i, m⟩, C.items.set a) := by
      rw [Array.index_mut_usize, hx]; exact bind_tc_ok _ _
    have hw : withCount C p i n = { C with items := C.items.set a ⟨p, i, n⟩ } := by
      simp only [withCount, hp, hn, ↓reduceIte]; rfl
    simp only [h, bind_ok, hb, hp, h64, ↓reduceIte, hw]
    rfl

variable {C p i}

/-- After a change the count stands at the place of the slot, and every other
changed count where it stood. -/
theorem changesIn_withCount (n : U64) (h : placeFor C p i < 64) :
    changesIn (withCount C p i n) = (changesIn C).take (placeFor C p i) ++
      ⟨p, i, n⟩ :: (changesIn C).drop (placeFor C p i + 1) := by
  have hk : placeFor C p i ≤ (changesIn C).length := List.findIdx_le_length
  have hc : C.items.val.length = 64 := C.items.property
  rw [changesIn_length] at hk
  obtain ⟨L, hL, h1, h2⟩ : ∃ L, (withCount C p i n).len.val = L ∧ placeFor C p i < L ∧
      L - (placeFor C p i + 1) = C.len.val - (placeFor C p i + 1) := by
    by_cases hc : placeFor C p i < C.len.val
    · exact ⟨_, by simp only [withCount, hc, ↓reduceIte], hc, rfl⟩
    · exact ⟨C.len.val + 1, by simp only [withCount, hc, ↓reduceIte,
        (counts_next (x := C.len) (by omega)).2], by omega, by omega⟩
  have hi : placeFor C p i < (C.items.val.take L).length := by rw [List.length_take]; omega
  have hm : placeFor C p i ≤ C.len.val := by omega
  rw [changesIn, hL, withCount, Array.from_val, List.take_set, List.set_eq_take_append_cons_drop,
    ite_eq_left hi, changesIn, List.take_take, List.take_take, List.drop_take, List.drop_take, h2,
    Nat.min_eq_left (Nat.le_of_lt h1), Nat.min_eq_left hm]

/-- A change without a new item writes over an item of the same slot. -/
private theorem counts_split : placeFor C p i = (changesIn C).length ∨
    ∃ m, (changesIn C).take (placeFor C p i) ++
      ⟨p, i, m⟩ :: (changesIn C).drop (placeFor C p i + 1) = changesIn C := by
  rcases counts_position C p i with ⟨-, h⟩ | ⟨a, m, -, h, hm⟩
  · exact .inl h
  · obtain ⟨h', hx⟩ := List.getElem?_eq_some_iff.1 hm
    exact .inr ⟨m, by rw [h, ← hx, ← List.drop_eq_getElem_cons h', List.take_append_drop]⟩

/-- The changed count of every slot after a change. -/
theorem find_withCount (n : U64) (h : placeFor C p i < 64) (q : Pool) (j : Nat) :
    (changesIn (withCount C p i n)).find? (isChange q j) =
      if q = poolOf p ∧ j = i.val then some ⟨p, i, n⟩
      else (changesIn C).find? (isChange q j) := by
  have hx : ∀ m, isChange q j ⟨p, i, m⟩ = decide (q = poolOf p ∧ j = i.val) := fun m => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [isChange, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  rw [changesIn_withCount n h, List.find?_append, List.find?_cons, hx]
  by_cases hq : q = poolOf p ∧ j = i.val
  · obtain ⟨rfl, rfl⟩ := hq
    have hn : ((changesIn C).take (placeFor C p i)).find? (isChange (poolOf p) i.val) = none := by
      refine List.find?_eq_none.2 fun c hc => ?_
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
      rw [List.length_take, Nat.lt_min] at hm
      rw [List.getElem_take]
      exact Bool.eq_false_iff.1 (List.not_of_lt_findIdx hm.1)
    simp only [hn, and_self, decide_true, Option.none_or, ↓reduceIte]
  · simp only [hq, decide_false, ↓reduceIte]
    rcases counts_split (C := C) (p := p) (i := i) with hk | ⟨m, hk⟩
    · rw [hk, List.take_length, List.drop_eq_nil_of_le (Nat.le_succ _), List.find?_nil,
        Option.or_none]
    · conv_rhs => rw [← hk, List.find?_append, List.find?_cons, hx]
      simp only [hq, decide_false]

/-- What a write entry reads after a change: the new count of the slot, and
every other count as before. -/
theorem readCount_withCount (T : capabilities.Tables) (t : objects.ObjectTable) (n : U64)
    (h : placeFor T.changes p i < 64) (q : Pool) (j : Nat) :
    readCount { T with changes := withCount T.changes p i n } t q j =
      if q = poolOf p ∧ j = i.val then n.val else readCount T t q j := by
  rw [readCount_eq, readCount_eq, find_withCount n h]
  split <;> rfl

/-- The key of the slot of a changed count. -/
private def counts_key (c : capabilities.Change) : Krepi.Spec.Objects.Key :=
  .slot (poolOf c.pool) c.slot.val

/-- Beside a buffer that holds the key of the slot there is a place for a
change, and it keeps the shape of the changed counts. -/
theorem changesShaped_withCount {T : capabilities.Tables} {B : Krepi.Spec.Objects.WriteSet}
    (hs : ChangesShaped T B) (hB : B.keys.length ≤ 64)
    (hk : Krepi.Spec.Objects.Key.slot (poolOf p) i.val ∈ B.keys) :
    placeFor T.changes p i < 64 ∧
      ∀ n, ChangesShaped { T with changes := withCount T.changes p i n } B := by
  obtain ⟨hw, hn, hm⟩ : T.changes.len.val ≤ 64 ∧ ((changesIn T.changes).map counts_key).Nodup ∧
    ∀ k ∈ (changesIn T.changes).map counts_key, k ∈ B.keys := hs
  have hl := changesIn_length T.changes
  suffices h : placeFor T.changes p i < 64 ∧
      ∀ n, ((changesIn (withCount T.changes p i n)).map counts_key).Nodup ∧
        ∀ k ∈ (changesIn (withCount T.changes p i n)).map counts_key, k ∈ B.keys by
    refine ⟨h.1, fun n => ⟨?_, h.2 n⟩⟩
    show (withCount T.changes p i n).len.val ≤ 64
    simp only [withCount]
    split
    · exact hw
    · rw [(counts_next (x := T.changes.len) (by omega)).2]; omega
  rcases counts_split (C := T.changes) (p := p) (i := i) with he | ⟨m, he⟩
  · have hd : (.slot (poolOf p) i.val :: (changesIn T.changes).map counts_key).Nodup := by
      refine List.nodup_cons.2 ⟨fun h => ?_, hn⟩
      obtain ⟨c, hc, hx⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := Krepi.Spec.Objects.Key.slot.inj hx
      have := List.findIdx_eq_length.1 he c hc
      rw [isChange, h1, h2, beq_self_eq_true, beq_self_eq_true] at this
      exact absurd this (by decide)
    have hi : ∀ k ∈ .slot (poolOf p) i.val :: (changesIn T.changes).map counts_key, k ∈ B.keys :=
      List.forall_mem_cons.2 ⟨hk, hm⟩
    have hp := hd.length_le_of_subset hi
    rw [List.length_cons, List.length_map] at hp
    refine ⟨by omega, fun n => ?_⟩
    rw [changesIn_withCount n (by omega), he, List.take_length,
      List.drop_eq_nil_of_le (Nat.le_succ _), List.map_append]
    have hr := List.perm_append_singleton (.slot (poolOf p) i.val)
      ((changesIn T.changes).map counts_key)
    exact ⟨hr.nodup_iff.2 hd, fun k h => hi k (hr.mem_iff.1 h)⟩
  · have hp := congrArg List.length he
    rw [List.length_append, List.length_cons, List.length_take] at hp
    refine ⟨by omega, fun n => ?_⟩
    rw [← he, List.map_append, List.map_cons] at hn hm
    rw [changesIn_withCount n (by omega), List.map_append, List.map_cons]
    exact ⟨hn, hm⟩

end Change

/-! ## The counts written to the table -/

/-- The slots of pool `q` that a table holds. -/
abbrev poolLength (t : objects.ObjectTable) (q : Pool) : Nat :=
  ((tableOf t).pools.get q).slots.length

theorem countIn_isSome (t : objects.ObjectTable) (p : objects.Pool) (i : Nat) :
    (countIn t p i).isSome = decide (i < poolLength t (poolOf p)) := by
  have hs {α : Type} (l : List α) : l[i]?.isSome = decide (i < l.length) := by
    by_cases h : i < l.length
    · rw [List.getElem?_eq_getElem h, decide_eq_true h]; rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), decide_eq_false h]; rfl
  cases p
  case DeviceDirectory =>
    by_cases h : i = 0 <;>
      simp [countIn, poolLength, tableOf, poolOf, Krepi.Spec.Objects.PerPool.get, h]
  all_goals
    simp only [countIn, poolLength, tableOf, poolOf, Krepi.Spec.Objects.PerPool.get,
      Option.isSome_map, List.length_map, hs]

theorem storedCount_beyond (t : objects.ObjectTable) {q : Pool} {i : Nat}
    (h : ¬ i < poolLength t q) : storedCount t q i = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, poolOf p = q := by
    cases q
    exacts [⟨.Process, rfl⟩, ⟨.Thread, rfl⟩, ⟨.Endpoint, rfl⟩, ⟨.Notification, rfl⟩,
      ⟨.DeviceDirectory, rfl⟩, ⟨.DeviceGrant, rfl⟩]
  have hn : countIn t p i = none := by
    rw [← Option.not_isSome_iff_eq_none, countIn_isSome, decide_eq_true_iff]; exact h
  rw [← countIn_elim, hn]; rfl

/-- The table `t'` is `t` with the changed counts `l` written, each to its slot, in their order; a
change of a slot that `t` does not hold writes nothing. -/
structure CountsWritten (t : objects.ObjectTable) (l : List capabilities.Change)
    (t' : objects.ObjectTable) : Prop where
  table : tableOf t' = tableOf t
  capacities : t'.capacities = t.capacities
  entries : t'.capability_tables = t.capability_tables
  count : ∀ q i, storedCount t' q i = if i < poolLength t q then
    (l.reverse.find? (isChange q i)).elim (storedCount t q i) (·.count.val) else 0
  same : l = [] → t' = t

theorem countsWritten_nil (t : objects.ObjectTable) : CountsWritten t [] t where
  table := rfl
  capacities := rfl
  entries := rfl
  count q i := by
    split
    · rfl
    · exact storedCount_beyond t ‹_›
  same _ := rfl

/-- One more count written, as `ObjectTable::set_capability_count` does. -/
theorem countsWritten_snoc {t t₁ t₂ : objects.ObjectTable} {l : List capabilities.Change}
    {c : capabilities.Change} (h : CountsWritten t l t₁) (h1 : tableOf t₂ = tableOf t₁)
    (h2 : t₂.capacities = t₁.capacities) (h3 : t₂.capability_tables = t₁.capability_tables)
    (h4 : ∀ q i, storedCount t₂ q i =
      if q = poolOf c.pool ∧ i = c.slot.val ∧ (countIn t₁ c.pool c.slot.val).isSome then c.count.val
      else storedCount t₁ q i) : CountsWritten t (l ++ [c]) t₂ where
  table := h1.trans h.table
  capacities := h2.trans h.capacities
  entries := h3.trans h.entries
  same hn := absurd hn (by simp)
  count q i := by
    have hl : poolLength t₁ (poolOf c.pool) = poolLength t (poolOf c.pool) := by
      rw [poolLength, h.table]
    rw [h4, countIn_isSome, hl, h.count, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons]
    by_cases hc : isChange q i c = true
    · obtain ⟨rfl, rfl⟩ : poolOf c.pool = q ∧ c.slot.val = i := by
        simpa only [isChange, Bool.and_eq_true, beq_iff_eq] using hc
      simp only [hc, true_and, decide_eq_true_iff, Option.elim_some]
      split <;> rfl
    · have hn : ¬ (q = poolOf c.pool ∧ i = c.slot.val ∧
          decide (c.slot.val < poolLength t (poolOf c.pool)) = true) := fun h' => hc (by
        rw [isChange, h'.1, h'.2.1, beq_self_eq_true, beq_self_eq_true]; rfl)
      simp only [hn, hc, ↓reduceIte]

/-- `write`: every changed count to its slot of the table, in their order. The loop takes the
fields of the table one by one and gives them back as a table of their own. -/
theorem counts_write_spec (C : capabilities.Changes) (t : objects.ObjectTable) :
    capabilities.counts.write C t ⦃ t' back =>
      CountsWritten t (changesIn C) t' ∧ InPlace t back ⦄ := by
  have hl := changesIn_length C
  suffices h : capabilities.counts.write_loop (fun a b c d e f => (a, b, c, d, e, f)) C
      t.capacities t.first t.processes t.threads t.endpoints t.notifications t.device_grants
      t.capability_tables t.directory t.counts t.kernel 0#usize ⦃ r =>
        ∃ t', CountsWritten t (changesIn C) t' ∧ r = (t'.capacities, t'.first, t'.processes,
          t'.threads, t'.endpoints, t'.notifications, t'.device_grants, t'.capability_tables,
          t'.directory, t'.counts, t'.kernel, fun a b c d e f => (a, b, c, d, e, f)) ⦄ by
    obtain ⟨_, hr, t', hw, rfl⟩ := spec_iff.1 h
    unfold capabilities.counts.write
    rw [hr, bind_ok]
    exact spec_of_eq rfl ⟨hw, fun _ => rfl⟩
  unfold capabilities.counts.write_loop
  apply loop.spec_decr_nat (measure := fun x => 64 - x.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => ∃ (t₁ : objects.ObjectTable) (n : Usize), n.val ≤ (changesIn C).length ∧
      CountsWritten t ((changesIn C).take n.val) t₁ ∧ x = (fun a b c d e f => (a, b, c, d, e, f),
        t₁.capacities, t₁.first, t₁.processes, t₁.threads, t₁.endpoints, t₁.notifications,
        t₁.device_grants, t₁.capability_tables, t₁.directory, t₁.counts, t₁.kernel, n))
  · rintro _ ⟨t₁, n, hn, h, rfl⟩
    dsimp only
    unfold capabilities.counts.write_loop.body
    rw [write_set_capacity_eq]
    by_cases hi : n.val < (changesIn C).length
    · obtain ⟨h1, h2, hx⟩ := counts_index (List.getElem?_eq_getElem hi)
      obtain ⟨⟨t₂, b⟩, ht, hb, h3, h4, h5, h6⟩ := spec_iff.1 (set_capability_count_spec t₁
        (changesIn C)[n.val].pool (changesIn C)[n.val].slot (changesIn C)[n.val].count)
      replace hb : ∀ t', b t' = _ := hb
      have hv := (counts_next (x := n) h2).2
      rw [ite_eq_left (show n < C.len from h1), ite_eq_left (show n < 64#usize from h2), hx,
        bind_ok, ht, bind_ok]
      simp only [uncurry_apply_pair, (counts_next (x := n) h2).1, bind_ok, spec_ok, hb]
      refine ⟨⟨t₂, _, by rw [hv]; exact hi, ?_, rfl⟩, by rw [hv]; omega⟩
      rw [hv, List.take_succ_eq_append_getElem hi]
      exact countsWritten_snoc h h3 h4 h5 h6
    · rw [List.take_of_length_le (Nat.le_of_not_lt hi)] at h
      by_cases h1 : n < C.len
      · rw [ite_eq_left h1, ite_eq_right (show ¬ n < 64#usize by scalar_tac)]
        exact (spec_ok _).2 ⟨t₁, h, rfl⟩
      · rw [ite_eq_right h1]
        exact (spec_ok _).2 ⟨t₁, h, rfl⟩
  · exact ⟨t, 0#usize, Nat.zero_le _, countsWritten_nil t, rfl⟩

/-- `Tables::write_counts`: the changed counts written, and none left. -/
theorem tables_write_counts_spec (T : capabilities.Tables) (t : objects.ObjectTable) :
    capabilities.Tables.write_counts T t ⦃ T' t' back =>
      T' = { T with changes := { T.changes with len := 0#usize } } ∧
        CountsWritten t (changesOf T) t' ∧ InPlace t back ⦄ := by
  obtain ⟨⟨t₁, b⟩, h, hw, hb⟩ := spec_iff.1 (counts_write_spec T.changes t)
  replace hb : ∀ t', b t' = _ := hb
  unfold capabilities.Tables.write_counts
  rw [h, bind_ok]
  refine spec_of_eq rfl ⟨rfl, hw, fun t' => ?_⟩
  simp only [hb]

/-- Without a changed count, `write_counts` leaves the tables as they are. -/
theorem write_counts_none {T : capabilities.Tables} (t : objects.ObjectTable)
    (h : T.changes.len.val = 0) : capabilities.Tables.write_counts T t ⦃ T' t' back =>
      T' = T ∧ t' = t ∧ InPlace t back ⦄ := by
  obtain ⟨⟨T', t', b⟩, he, rfl, hw, hb⟩ := spec_iff.1 (tables_write_counts_spec T t)
  refine spec_of_eq he ⟨?_, hw.same (by rw [changesOf, h]; rfl), hb⟩
  rw [← show T.changes.len = 0#usize from UScalar.eq_of_val_eq h]

/-- The counts of the table after `write_counts` are those that a write entry read before. -/
theorem write_counts_reads {T : capabilities.Tables} {t t' : objects.ObjectTable}
    {B : Krepi.Spec.Objects.WriteSet} (h : CountsWritten t (changesOf T) t')
    (hs : ChangesShaped T B) (q : Pool) (i : Nat) :
    storedCount t' q i = if i < poolLength t q then readCount T t q i else 0 := by
  have hu : ∀ c ∈ changesIn T.changes, ∀ d ∈ changesIn T.changes, isChange q i c = true →
      isChange q i d = true → c = d := fun c hc d hd h1 h2 => by
    simp only [isChange, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact List.inj_on_of_nodup_map hs.2.1 hc hd (by rw [h1.1, h1.2, h2.1, h2.2])
  have hf : (changesIn T.changes).reverse.find? (isChange q i) =
      (changesIn T.changes).find? (isChange q i) := by
    cases hf : (changesIn T.changes).find? (isChange q i) with
    | none =>
      rw [List.find?_eq_none] at hf ⊢
      exact fun x hx => hf x (List.mem_reverse.1 hx)
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      cases hg : (changesIn T.changes).reverse.find? (isChange q i) with
      | none =>
        exact absurd (List.find?_some hf) (List.find?_eq_none.1 hg c (List.mem_reverse.2 hc))
      | some d => exact congrArg some (hu d (List.mem_reverse.1 (List.mem_of_find?_eq_some hg)) c hc
          (List.find?_some hg) (List.find?_some hf))
  rw [h.count, readCount_eq, ← hf]
  rfl

/-! ## The relations at rest -/

/-- With an empty buffer and no changed count, tables that stand for a state as
the last write-back left it stand for it as the write entries read it. -/
theorem stateRepr_of_stored {T : capabilities.Tables} {t : objects.ObjectTable} {s : State}
    {ws : objects.WriteSet} (h : Stored T t s) (hw : ws.len.val = 0)
    (hc : T.changes.len.val = 0) : StateRepr T t ws .empty s :=
  { h with
    entry_eq := fun p i => by rw [readEntry, itemsOf, hw]; exact h.entry_eq p i
    count_eq := fun q i => by rw [readCount, changesOf, hc]; exact h.count_eq q i
    buffer_eq := ⟨by rw [hw]; exact Nat.zero_le _, by rw [hw]; rfl⟩
    buffer_shaped := Krepi.Proofs.Objects.empty_wellFormed _
    objects_eq := (Krepi.Proofs.Objects.result_empty _).trans h.objects_eq
    changes_shaped := by
      rw [ChangesShaped, changesOf, hc]
      exact ⟨Nat.zero_le _, List.nodup_nil, fun _ hk => absurd hk List.not_mem_nil⟩ }

/-- Beside an empty buffer there is no changed count. -/
theorem changes_of_empty {T : capabilities.Tables} (h : ChangesShaped T .empty) :
    T.changes.len.val = 0 := by
  have hl := changesIn_length T.changes
  have hn : changesIn T.changes = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc =>
    List.not_mem_nil (h.2.2 _ (List.mem_map_of_mem hc))
  rw [hn, List.length_nil] at hl
  omega

/-- The converse: what stands for a state beside an empty buffer stands for it alone. -/
theorem stored_of_empty {T : capabilities.Tables} {t : objects.ObjectTable} {s : State}
    {ws : objects.WriteSet} (h : StateRepr T t ws .empty s) : Stored T t s := by
  have hi : itemsOf ws = [] := List.map_eq_nil_iff.1 h.buffer_eq.2.symm
  have hc := changes_of_empty h.changes_shaped
  exact { h with
    entry_eq := fun p i => by have := h.entry_eq p i; rwa [readEntry, hi] at this
    count_eq := fun q i => by have := h.count_eq q i; rwa [readCount, changesOf, hc] at this
    objects_eq := (Krepi.Proofs.Objects.result_empty _).symm.trans h.objects_eq }

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
