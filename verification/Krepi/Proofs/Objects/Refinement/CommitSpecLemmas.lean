module

public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Objects: lemmas about the commit of a buffer of the specification

Facts of the specification of the `objects` component that the refinement
proof of `WriteSet::commit` uses: the write-back of the entries of a buffer
one at a time, place by place, against the table before the commit. The
module imports no generated definitions and no statement of a target, so it
is built once and not again for every mutant of the code.

- The audit counters: `auditStep` (the counters after the write-back of a
  copy of a slot, read from the two states), `commit_count_slot`
  (`Audit.count` of a slot of the table), `commit_slot?_of_item` and
  `commit_count_result` (a key that the earlier entries do not hold is
  counted against the table before them as against the table after them).
- The entries one at a time: `commit_take_succ` (the entries up to place
  `k + 1`), `commit_nodup_take` (their keys are distinct) and
  `commit_not_mem_take` (the key of place `k` is not among the keys before
  it).
- The copies: `commit_record_zero` (a copy of a slot of a pool other than
  the process pool has the record of 0 when the copies fit the table),
  `commit_find?_append`, `commit_slot?_any_append` (whether a buffer holds
  a copy of a slot that is not allocated, for its entries and one more
  entry with another key), `commit_slot?_single` and
  `commit_slot?_single_other` (the copy of a slot in a buffer of one
  entry).
- Lists: `commit_map_modify` (a list with one item modified, mapped,
  is the mapped list with that item set), `commit_modify_any` (a field
  of the modified item), `commit_modify_eq_set` and `commit_modify_of_le`.
- Tables: `commit_lt_of_slot?` (a slot that the table holds is below the
  capacity of its pool).
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Audit counters -/

/-- The audit counters `a` after the write-back of a copy of a slot of pool
`p` in state `new` over the slot in state `old`: one more occupied slot of
the pool for an allocated copy of a free slot, one more released slot for a
free or retired copy of an allocated one, as `Audit.count` reads them. -/
def auditStep (a : Audit) (p : Pool) (old new : SlotState) : Audit :=
  if freeState old && allocatedState new then
    a.set p { a.get p with occupied := (a.get p).occupied + 1 }
  else if allocatedState old && !allocatedState new then
    a.set p { a.get p with released := (a.get p).released + 1 }
  else a

/-- `Audit.count` of the copy of a slot of the table, from the states of the
slot and its copy. -/
theorem commit_count_slot {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot}
    (h : t.slot? p i = some s) (a : Audit) (s' : Slot) :
    a.count t (.slot p i) (.slot s') = auditStep a p s.state s'.state := by
  simp only [Audit.count, h, auditStep, isFree_eq_freeState, owner?_isSome_eq_allocatedState,
    owner?_isNone_eq_allocatedState]

/-- Two tables with the same item of a slot hold the same slot. -/
theorem commit_slot?_of_item {t t' : ObjectTable} {p : Pool} {i : Nat}
    (h : t.item (.slot p i) = t'.item (.slot p i)) : t.slot? p i = t'.slot? p i := by
  revert h
  simp only [ObjectTable.item]
  cases t.slot? p i <;> cases t'.slot? p i <;> simp

/-- A key that the entries `l` do not hold is counted against the table
after their write-back as against the table before it. -/
theorem commit_count_result {l : List (Key × Copy)} {T : ObjectTable} {k : Key}
    (h : k ∉ l.map (·.1)) (a : Audit) (c : Copy) :
    a.count ((⟨l⟩ : WriteSet).result T) k c = a.count T k c := by
  rcases k with ⟨p, i⟩ | p | _ | _ <;> rcases c with s | n | r | _ <;> try rfl
  have hs := commit_slot?_of_item (item_result_of_not_mem (ws := ⟨l⟩) (t := T) h)
  simp only [Audit.count, hs]

/-! ## The entries one at a time -/

/-- The entries up to place `k + 1`: those up to `k` and the entry of `k`. -/
theorem commit_take_succ {l : List (Key × Copy)} {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

/-- The keys of the first `k` entries of a buffer of distinct keys are
distinct. -/
theorem commit_nodup_take {B : WriteSet} (hn : B.keys.Nodup) (k : Nat) :
    ((B.entries.take k).map (·.1)).Nodup := by
  rw [List.map_take]
  exact (List.take_sublist _ _).nodup hn

/-- The key of place `k` is not among the keys of the places before it. -/
theorem commit_not_mem_take {B : WriteSet} (hn : B.keys.Nodup) {k : Nat}
    (hk : k < B.entries.length) : B.entries[k].1 ∉ (B.entries.take k).map (·.1) := by
  have h := commit_nodup_take hn (k + 1)
  rw [commit_take_succ hk, List.map_append, List.nodup_append] at h
  intro hm
  exact h.2.2 _ hm _ (List.mem_singleton_self _) rfl

/-! ## The copies -/

/-- A copy of a slot of a pool other than the process pool has the record of
0: written back, the copies give a well-formed table, whose slots of that
pool hold no record, and the keys are distinct, so the slot of the result is
the copy. -/
theorem commit_record_zero {B : WriteSet} {T : ObjectTable} (hw : B.WellFormed T)
    (hf : B.Fits T) {p : Pool} {i : Nat} {s : Slot} (he : (Key.slot p i, Copy.slot s) ∈ B.entries)
    (hp : p ≠ .process) : s.record = .zero := by
  have h1 := find?_of_mem hw.2.1 he
  have h2 := item_slot_iff.1 (item_result hw h1)
  rcases (wf_shaped hf h2).2.2 with h | h
  · exact absurd h.1 hp
  · exact h

/-- The copy of a key in the entries `l ++ l'`: its copy in `l`, else its
copy in `l'`. -/
theorem commit_find?_append (l l' : List (Key × Copy)) (k : Key) :
    (⟨l ++ l'⟩ : WriteSet).find? k = ((⟨l⟩ : WriteSet).find? k).or ((⟨l'⟩ : WriteSet).find? k) := by
  simp only [WriteSet.find?, List.find?_append, Option.map_or]

/-- Whether a buffer holds a copy of slot `i` of pool `p` that `f` holds of,
for its entries `l` and one more entry `e` whose key differs from theirs. -/
theorem commit_slot?_any_append {l : List (Key × Copy)} {e : Key × Copy}
    (hn : ((l ++ [e]).map (·.1)).Nodup) (f : Slot → Bool) (p : Pool) (i : Nat) :
    ((⟨l ++ [e]⟩ : WriteSet).slot? p i).any f =
      (((⟨l⟩ : WriteSet).slot? p i).any f || ((⟨[e]⟩ : WriteSet).slot? p i).any f) := by
  rw [List.map_append, List.nodup_append] at hn
  have hf := commit_find?_append l [e] (.slot p i)
  by_cases hm : Key.slot p i ∈ (⟨l⟩ : WriteSet).keys
  · have he : (⟨[e]⟩ : WriteSet).find? (.slot p i) = none := by
      rw [find?_eq_none_iff]
      intro h'
      exact hn.2.2 _ hm _ h' rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (find?_isSome_iff.2 hm)
    rw [hx, Option.some_or] at hf
    simp only [WriteSet.slot?, hf, hx, he, Option.any_none, Bool.or_false]
  · have hl : (⟨l⟩ : WriteSet).find? (.slot p i) = none := find?_eq_none_iff.2 hm
    rw [hl, Option.none_or] at hf
    simp only [WriteSet.slot?, hf, hl, Option.any_none, Bool.false_or]

/-- The copy of a slot in a buffer of one copy of a slot. -/
theorem commit_slot?_single (P : Pool) (I : Nat) (S : Slot) (p : Pool) (i : Nat) :
    (⟨[(.slot P I, .slot S)]⟩ : WriteSet).slot? p i = if P = p ∧ I = i then some S else none := by
  rw [WriteSet.slot?, find?_cons]
  by_cases h : P = p ∧ I = i
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (Key.slot P I = Key.slot p i) := by simpa using h
    simp only [h', ↓reduceIte, h]
    rfl

/-- A buffer of one entry that is not a copy of a slot holds the copy of no
slot. -/
theorem commit_slot?_single_other {e : Key × Copy} (he : ∀ P I S, e ≠ (.slot P I, .slot S))
    (p : Pool) (i : Nat) : (⟨[e]⟩ : WriteSet).slot? p i = none := by
  rw [WriteSet.slot?, find?_cons]
  by_cases h : e.1 = .slot p i
  · rcases e with ⟨k, c⟩
    simp only at h
    subst h
    cases c with
    | slot s => exact absurd rfl (he p i s)
    | _ => simp
  · simp only [h, ↓reduceIte]
    rfl

/-! ## Lists -/

/-- A list with the item of place `i` modified by `f`, mapped by `g`, is the
mapped list with the item of place `i` set to `x`, when `g` of every modified
item is `x`. -/
theorem commit_map_modify {α β : Type} (l : List α) (i : Nat) (f : α → α) (g : α → β) (x : β)
    (hf : ∀ a, g (f a) = x) : (l.modify i f).map g = (l.map g).set i x := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_modify, List.getElem?_set, List.length_map,
    List.getElem?_map]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · rw [List.getElem?_eq_getElem hl]
      simp [hf, hl]
    · rw [List.getElem?_eq_none (by omega)]
      simp [hl]
  · simp [h]

/-- A field `g` of the items of a list with the item of place `i` modified by
`f`, which keeps the field when `b` holds and sets it to `z` otherwise. -/
theorem commit_modify_any {α γ : Type} (l : List α) (i : Nat) (f : α → α) (g : α → γ) (b : Bool)
    (z : γ) (hf : ∀ a, g (f a) = if b then g a else z) (j : Nat) (c : γ)
    (h : (l[j]?).map g = some c) :
    ((l.modify i f)[j]?).map g = some (if i = j ∧ b = false then z else c) := by
  rw [List.getElem?_modify]
  cases hl : l[j]? with
  | none => rw [hl] at h; simp at h
  | some a =>
    rw [hl, Option.map_some, Option.some.injEq] at h
    subst h
    by_cases hij : i = j <;> cases b <;> simp [hij, hf]

/-- A list with the item of place `i` modified, below its length: the list
with that item set to the modified item. -/
theorem commit_modify_eq_set {α : Type} {l : List α} {i : Nat} (f : α → α) (h : i < l.length) :
    l.modify i f = l.set i (f l[i]) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_modify, List.getElem?_set]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

/-- A list with the item of a place at or beyond its length modified: the
list. -/
theorem commit_modify_of_le {α : Type} {l : List α} {i : Nat} (f : α → α) (h : l.length ≤ i) :
    l.modify i f = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_modify]
  by_cases hij : i = j
  · subst hij; rw [List.getElem?_eq_none h]; rfl
  · simp [hij]

/-! ## Slots of a table -/

/-- A slot that the table holds is below the capacity of its pool. -/
theorem commit_lt_of_slot? {t : ObjectTable} {p : Pool} {i : Nat} (h : (t.slot? p i).isSome) :
    i < t.capacity p := by
  unfold ObjectTable.slot? at h
  split at h
  · assumption
  · simp at h

end Krepi.Proofs.Objects.Refinement
