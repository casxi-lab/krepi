module

public import Krepi.Statements.Capabilities.Tables
public import Krepi.Proofs.Capabilities.Refinement.WordsLemmas
public import Krepi.Proofs.Capabilities.Refinement.ObjectsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Capabilities: the counts of capabilities and the building of the tables

- The changed counts: `current_eq` and `change_eq`, and what a change leaves
  (`changesIn_withCount`, `readCount_withCount`, `changesShaped_withCount`).
- The query of a count: `counted_spec`, `found_eq` and `tables_count_spec`,
  which proves `TablesCount`.
- The building: `new_spec`, the relations of the starting state, and
  `tables_new_spec`, which proves `TablesNew`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Pool ObjectTable)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf kindOf poolOf capsOf tableOf)
open Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Capabilities.Refinement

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

/-! ## The query of a count -/

/-- `counted`: the count of the table when the reference resolves for the
kind, or the error of its resolution. -/
theorem counted_spec (t : objects.ObjectTable) (r : objects.ObjectRef) (k : objects.ObjectKind) :
    capabilities.counted t r k ⦃ x => Agrees (·.val = ·) Objects.errorOf x
      (((tableOf t).resolve (refOf r) (kindOf k)).map fun _ =>
        storedCount t (poolOf (poolIn k)) r.slot.val) ⦄ := by
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (resolve_spec t r k)
  refine spec_of_eq (a := mapOk (fun _ => (countIn t (poolIn k) r.slot.val).getD 0#u64) x) ?_ ?_
  · unfold capabilities.counted
    simp only [hx, bind_ok, object_pool_eq, capability_count_eq, read_eq]
  · rw [← countIn_elim]
    generalize (tableOf t).resolve (refOf r) (kindOf k) = e at ha ⊢
    cases x <;> cases e
    · exact ha.elim
    · cases countIn t (poolIn k) r.slot.val <;> exact rfl
    · exact ha
    · exact ha.elim

/-- The first result that is not the refusal of the pool, with its error as the
entries return it, and `WrongPool` when every pool refuses. -/
def foundIn (l : List (core.result.Result U64 objects.ObjectError)) :
    core.result.Result U64 capabilities.CapabilityError :=
  ((l.find? (!poolRefused ·)).map carriedIn).getD (.Err .WrongPool)

theorem found_eq (results : Array (core.result.Result U64 objects.ObjectError) 6#usize) :
    capabilities.counts.found results = ok (foundIn results.val) := by
  have hl : results.val.length = 6 := results.property
  have hP : capabilities.counts.POOLS = 6#usize := by unfold capabilities.counts.POOLS; rfl
  rw [foundIn, List.find?_eq_bind_findIdx?_getElem?]
  refine eq_ok_of_spec ?_
  unfold capabilities.counts.found capabilities.counts.found_loop
  refine counts_search (f := fun i h => carriedIn results.val[i.val]) (d := .Err .WrongPool)
    (by omega) (fun i h => ?_) (fun i h => ?_)
    (Q := fun n r => r = ((n.bind (results.val[·]?)).map carriedIn).getD (.Err .WrongPool))
    (fun i h => by simp only [Option.bind_some, List.getElem?_eq_getElem h, Option.map_some,
      Option.getD_some]) rfl
  · simp only [capabilities.counts.found_loop.body, hP, show i < 6#usize by scalar_tac,
      ↓reduceIte, index_usize_eq results i h, bind_ok, refuses_pool_eq, answer_eq,
      (counts_next (x := i) (by omega)).1]
    cases poolRefused results.val[i.val] <;> rfl
  · simp only [capabilities.counts.found_loop.body, hP, show ¬ i < 6#usize by scalar_tac,
      ↓reduceIte]

/-- The kind of the objects of a pool, for which `count` asks. -/
private def counts_kind : Pool → objects.ObjectKind
  | .process => .Process
  | .thread => .Thread
  | .endpoint => .Endpoint
  | .notification => .Notification
  | .deviceDirectory => .DeviceDirectory
  | .deviceGrant => .DeviceGrant

/-- The answer of a pool: it refuses exactly the references with another
number. -/
private theorem counts_pool (t : objects.ObjectTable) (r : objects.ObjectRef) (q : Pool) :
    ∃ x, capabilities.counted t r (counts_kind q) = ok x ∧
      (!poolRefused x) = ((tableOf t).numberNat q == (refOf r).pool.toNat) ∧
      Agrees (·.val = ·) Objects.errorOf x
        (((tableOf t).resolve (refOf r) q.kind).map fun _ =>
          storedCount t q (refOf r).slot.toNat) := by
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (counted_spec t r (counts_kind q))
  have hk : kindOf (counts_kind q) = q.kind := by cases q <;> rfl
  have hq : poolOf (poolIn (counts_kind q)) = q := by cases q <;> rfl
  have hp : q.kind.pool? = some q := by cases q <;> rfl
  rw [hk, hq, ← refOf_slot_toNat] at ha
  refine ⟨x, hx, ?_, ha⟩
  rw [ObjectTable.resolve, hp] at ha
  dsimp only at ha
  by_cases hn : (tableOf t).numberNat q = (refOf r).pool.toNat
  · rw [ite_eq_right (not_not_intro hn)] at ha
    rw [hn, beq_self_eq_true]
    cases x with
    | Ok n => rfl
    | Err e =>
      have he : Objects.errorOf e = .staleReference := by
        revert ha
        repeat' split
        all_goals first | exact False.elim | exact id
      rw [poolRefused, he]; rfl
  · rw [ite_eq_left hn] at ha
    rw [beq_eq_false_iff_ne.2 hn]
    cases x with
    | Ok n => exact ha.elim
    | Err e => rw [poolRefused, show Objects.errorOf e = .wrongPool from ha]; rfl

/-- `Tables::count` proves `TablesCount`: it asks the six pools in turn, and
the answer is that of the pool which the reference names. -/
theorem tables_count_spec : TablesCount := by
  intro _ T t s r hs
  obtain ⟨x, hx⟩ := Classical.skolem.1 (counts_pool t r)
  refine spec_of_eq (a := foundIn (Pool.all.map x)) ?_ ?_
  · have h := fun q => (hx q).1
    have h0 := h .process; have h1 := h .thread; have h2 := h .endpoint
    have h3 := h .notification; have h4 := h .deviceDirectory; have h5 := h .deviceGrant
    simp only [counts_kind] at h0 h1 h2 h3 h4 h5
    unfold capabilities.Tables.count
    simp only [h0, h1, h2, h3, h4, h5, bind_ok, found_eq, Array.make_val]
    rfl
  · rw [foundIn, List.find?_map, show (!poolRefused ·) ∘ x = _ from funext fun q => (hx q).2.1,
      State.count, ← hs.objects_eq, ObjectTable.poolOf?]
    cases Pool.all.find? (fun q => (tableOf t).numberNat q == (refOf r).pool.toNat) with
    | none => exact rfl
    | some q =>
      have ha := agrees_carriedIn (hx q).2.2
      simp only [Option.map_some, Option.getD_some, ← hs.count_eq]
      cases hr : (tableOf t).resolve (refOf r) q.kind <;> rw [hr] at ha <;> exact ha

/-! ## The building of the tables -/

/-- `Tables::new`: tables without a changed count and the fresh entry in every
place of a storage of the right size, else `InvalidConfiguration` with the
storage unchanged. -/
theorem new_spec (hU : Usize64) (c : objects.Capacities) (l : Slice objects.CapabilityEntry) :
    capabilities.Tables.new c l ⦃ r l' =>
      if l.val.length = c.processes.val * c.capability_slots.val then
        r = .Ok ⟨c.capability_slots, capabilities.counts.NO_CHANGES⟩ ∧
          l'.val = List.replicate l.val.length (wordsFor .fresh)
      else r = .Err .InvalidConfiguration ∧ l' = l ⦄ := by
  have hl : (UScalar.cast .U64 (Slice.len l)).val = l.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (Slice.len_val l ▸ usize_lt hU (Slice.len l))
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (U64.mul_spec (x := UScalar.cast .U64 c.processes)
    (y := UScalar.cast .U64 c.capability_slots) (by
      have h := Nat.mul_le_mul (Nat.le_sub_one_of_lt (u32_lt c.processes))
        (Nat.le_sub_one_of_lt (u32_lt c.capability_slots))
      rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
      omega))
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at hv
  have hi : UScalar.cast .U64 (Slice.len l) = m ↔
      l.val.length = c.processes.val * c.capability_slots.val := by
    rw [← hl, ← hv]; exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  obtain ⟨l', hw, hf⟩ := spec_iff.1 (write_fresh_spec l)
  unfold capabilities.Tables.new
  simp only [capacities_capability_slots_eq, capacities_processes_eq, lift, bind_ok, hm, hw,
    bne_iff_ne, ne_eq, hi]
  by_cases h : l.val.length = c.processes.val * c.capability_slots.val
  · simp only [eq_true h, not_true_eq_false, ↓reduceIte, spec_ok, uncurry'_pair, true_and]
    exact hf
  · simp only [h, not_false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair, and_self]

/-- An object table with a storage of fresh entries and without a capability
counted stands for the starting state. -/
theorem stored_init {T : capabilities.Tables} {t : objects.ObjectTable}
    (hT : T.slots = t.capacities.capability_slots)
    (hl : t.capability_tables.val = List.replicate
      (t.capacities.processes.val * t.capacities.capability_slots.val) (wordsFor .fresh))
    (h0 : ∀ q i, storedCount t q i = 0) :
    Stored T t (State.init (tableOf t) (List.replicate t.capacities.processes.val
      (List.replicate t.capacities.capability_slots.val .fresh))) where
  slots_eq := hT
  storage_eq := by rw [hl, List.length_replicate]
  tables_eq := List.length_replicate
  table_eq := fun table h => by rw [List.eq_of_mem_replicate h, List.length_replicate]
  entry_eq := fun p i => by
    rw [State.entry?, State.init, storedEntry, hl, List.getD_eq_getElem?_getD]
    generalize t.capacities.capability_slots.val = N
    generalize t.capacities.processes.val = P
    have hj : i < N → (p * N + i < P * N ↔ p < P) := fun hi => by
      refine ⟨fun h => Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ i) h),
        fun h => ?_⟩
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    by_cases hi : i < N <;> by_cases hp : p < P <;>
      simp only [List.getElem?_replicate, hi, hp, hj, ↓reduceIte, Option.getD_some,
        Option.getD_none, List.getElem?_nil] <;>
      first | exact fresh_repr | exact True.intro
  count_eq := fun q i => by
    have hz : ∀ n, (List.replicate n 0).getD i 0 = 0 := fun n => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [h0, State.countAt]
    cases q <;> exact (hz _).symm
  objects_eq := rfl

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

/-- `Tables::new` proves `TablesNew`. -/
theorem tables_new_spec : TablesNew := by
  intro hU c l
  obtain ⟨⟨r, l'⟩, he, hp⟩ := spec_iff.1 (new_spec hU c l)
  have hs : (capsOf c).record.capabilitySlots.toNat = c.capability_slots.val := word32_toNat _
  have hq : (capsOf c).capacity .process = c.processes.val := word32_toNat _
  have hn : Krepi.Spec.Capabilities.Tables.new (capsOf c) l.val.length =
      if l.val.length = c.processes.val * c.capability_slots.val then
        .ok (List.replicate c.processes.val (List.replicate c.capability_slots.val .fresh))
      else .error .invalidConfiguration := by
    simp only [Krepi.Spec.Capabilities.Tables.new, hs, hq, ne_eq, ite_not]
  refine spec_of_eq he ?_
  rw [uncurry'_pair] at hp ⊢
  rw [hn]
  by_cases h : l.val.length = c.processes.val * c.capability_slots.val
  · rw [ite_eq_left h] at hp ⊢
    obtain ⟨rfl, hf⟩ := hp
    refine ⟨fun t ht hl h0 => ?_, fun x hx => by cases hx⟩
    subst ht hl
    have hi := stored_init (T := ⟨t.capacities.capability_slots, capabilities.counts.NO_CHANGES⟩)
      rfl (by rw [← h]; exact hf) h0
    exact ⟨hi, fun ws hw => stateRepr_of_stored hi hw
      (by unfold capabilities.counts.NO_CHANGES; rfl)⟩
  · rw [ite_eq_right h] at hp ⊢
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, fun _ _ => rfl⟩

end Krepi.Proofs.Capabilities.Refinement
