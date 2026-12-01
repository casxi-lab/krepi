module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# Budget ledger: composed states with the same object table

Lemmas about the states of the composed layer that the transitions
`deliver`, `finish` and `account` share: none of them changes the object
table or the creators.

- lists of loan entries: an entry after `set`, after a `map` that keeps
  `none`, and after setting the entries of a list of slots to `none`
  (`sameTable_getD_set`, `sameTable_getD_map`, `sameTable_getD_foldl_set`);
- counts over the thread slots: one slot (`sameTable_countP_range_one`) and
  two different slots (`sameTable_countP_range_two`);
- a slot that a reference resolves to holds a thread
  (`sameTable_resolve_allocated`), a loan entry and a source lie below the
  number of slots (`sameTable_lentAt_lt`, `sameTable_source_lt`), and, where
  the loans match the sources, two threads that have lent their context to
  the same thread are the same thread (`sameTable_lender_unique`);
- the frame: with the same table and the same creators the composed state
  stays well-formed (`sameTable_wellFormed`), and the free slots, the
  creators and the loans keep their rules when the records keep what each
  rule reads (`sameTable_freeCleared`, `sameTable_creatorsLive`,
  `sameTable_loansMatch`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## Lists of loan entries -/

/-- The entry of slot `x` after the entry of slot `j` is set to `v`. -/
theorem sameTable_getD_set (l : List (Option Nat)) (j x : Nat) (v : Option Nat) :
    (l.set j v).getD x none = if x = j ∧ j < l.length then v else l.getD x none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hx : x = j
  · subst hx
    by_cases hl : x < l.length
    · simp [hl]
    · simp [hl]
  · simp [hx, Ne.symm hx]

/-- The entry of slot `x` after a map that keeps `none`. -/
theorem sameTable_getD_map (l : List (Option Nat)) {f : Option Nat → Option Nat}
    (hf : f none = none)
    (x : Nat) : (l.map f).getD x none = f (l.getD x none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[x]? <;> simp [hf]

/-- The entry of slot `x` after the entries of the slots of `L` are set to
`none`. -/
theorem sameTable_getD_foldl_set (L : List Nat) (l : List (Option Nat)) (x : Nat) :
    (L.foldl (fun l j => l.set j none) l).getD x none =
      if x ∈ L then none else l.getD x none := by
  induction L generalizing l with
  | nil => simp
  | cons j L ih =>
    rw [List.foldl_cons, ih, sameTable_getD_set]
    by_cases h1 : x ∈ L
    · simp [h1]
    · by_cases h2 : x = j
      · subst h2
        simp [h1, List.getD_eq_getElem?_getD]
        intro hl
        rw [List.getElem?_eq_none hl]
        rfl
      · simp [h1, h2]

/-- Setting entries to `none` keeps the length. -/
theorem sameTable_length_foldl_set (L : List Nat) (l : List (Option Nat)) :
    (L.foldl (fun l j => l.set j none) l).length = l.length := by
  induction L generalizing l with
  | nil => rfl
  | cons j L ih => rw [List.foldl_cons, ih, List.length_set]

/-! ## Counts over the thread slots -/

/-- Exactly one slot below `n` satisfies `p`. -/
theorem sameTable_countP_range_one {p : Nat → Bool} {n a : Nat} (ha : a < n)
    (hp : ∀ x, p x = true ↔ x = a) : (List.range n).countP p = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases han : a = n
    · subst han
      have h0 : (List.range a).countP p = 0 := List.countP_eq_zero.2 fun x hx hpx => by
        rw [List.mem_range] at hx
        have := (hp x).1 hpx
        omega
      simp [h0, (hp a).2 rfl]
    · have hpn : p n = false := by
        cases h : p n
        · rfl
        · exact absurd ((hp n).1 h).symm han
      rw [ih (by omega), hpn]
      rfl

/-- Two different slots below `n` that satisfy `p` count at least twice. -/
theorem sameTable_countP_range_two {p : Nat → Bool} {n a b : Nat} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hpa : p a = true) (hpb : p b = true) : 2 ≤ (List.range n).countP p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases han : a = n
    · subst han
      have h1 : 0 < (List.range a).countP p :=
        List.countP_pos_iff.2 ⟨b, List.mem_range.2 (by omega), hpb⟩
      simp only [hpa, ite_true]
      omega
    · by_cases hbn : b = n
      · subst hbn
        have h1 : 0 < (List.range b).countP p :=
          List.countP_pos_iff.2 ⟨a, List.mem_range.2 (by omega), hpa⟩
        simp only [hpb, ite_true]
        omega
      · have := ih (by omega) (by omega)
        omega

/-! ## Slots, loans and sources -/

/-- A thread reference that resolves names a slot that holds a thread. -/
theorem sameTable_resolve_allocated {c : Composed} {r : ObjectRef} {i : Nat}
    (h : c.state.resolve r = .ok i) : c.allocatedAt i = true := by
  obtain ⟨-, -, -, sl, hsl, hlive⟩ := resolve_ok h
  simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true] at hlive
  simp [Composed.allocatedAt, hsl, hlive.1]

/-- A slot with a loan entry lies below the number of loan entries. -/
theorem sameTable_lentAt_lt {c : Composed} {i j : Nat} (h : c.lentAt i = some j) :
    i < c.lentTo.length := by
  unfold Composed.lentAt at h
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hi : i < c.lentTo.length
  · exact hi
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)

/-- A slot whose record has a source lies below the number of records. -/
theorem sameTable_source_lt {s : State} {i : Nat} (h : (s.recordAt i).source ≠ none) :
    i < s.records.length := by
  by_cases hi : i < s.records.length
  · exact hi
  · rw [recordAt_of_le (by omega)] at h
    exact absurd rfl h

/-- Where the loans match the sources, the thread to which a thread has lent
its context has the context as its source. -/
theorem sameTable_loanOk_some {c : Composed} (hw : c.WellFormed) (hm : c.LoansMatch) {i j : Nat}
    (h : c.lentAt i = some j) :
    j ≠ i ∧ (c.state.recordAt j).source = some (c.lentContext i) := by
  have hi := sameTable_lentAt_lt h
  rw [hw.2.2] at hi
  have h1 := (hm i hi).1
  simp only [Composed.loanOk, h, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  exact h1

/-- Where the loans match the sources, two threads that have lent their
context to the same thread are the same thread. -/
theorem sameTable_lender_unique {c : Composed} (hw : c.WellFormed) (hm : c.LoansMatch) {a b j : Nat}
    (ha : c.lentAt a = some j) (hb : c.lentAt b = some j) : a = b := by
  have hal := sameTable_lentAt_lt ha
  have hbl := sameTable_lentAt_lt hb
  rw [hw.2.2] at hal hbl
  have hj : j < c.slots := by
    have h1 := (sameTable_loanOk_some hw hm ha).2
    have h2 := sameTable_source_lt (s := c.state) (i := j) (by rw [h1]; simp)
    rw [hw.1.2] at h2
    exact h2
  by_cases hab : a = b
  · exact hab
  · have h2 := sameTable_countP_range_two (p := fun x => c.lentAt x == some j) hal hbl hab
      (by simp [ha]) (by simp [hb])
    have h1 := (hm j hj).2.1
    unfold Composed.lendersOf at h1
    rw [h1] at h2
    split at h2 <;> omega

/-! ## The frame -/

theorem sameTable_allocatedAt {c c' : Composed} (ht : c'.state.table = c.state.table) (i : Nat) :
    c'.allocatedAt i = c.allocatedAt i := by
  simp only [Composed.allocatedAt, ht]

theorem sameTable_slots {c c' : Composed} (ht : c'.state.table = c.state.table) :
    c'.slots = c.slots := by
  simp only [Composed.slots, ht]

/-- With the same table, a well-formed state and as many creators and loan
entries, the composed state stays well-formed. -/
theorem sameTable_wellFormed {c c' : Composed} (hw : c.WellFormed) (hs : c'.state.WellFormed)
    (ht : c'.state.table = c.state.table) (hc : c'.creator.length = c.creator.length)
    (hl : c'.lentTo.length = c.lentTo.length) : c'.WellFormed :=
  ⟨hs, by rw [hc, hw.2.1, sameTable_slots ht], by rw [hl, hw.2.2, sameTable_slots ht]⟩

/-- With the same table, creators and loan entries, and the record of every
free slot unchanged, the free slots still hold nothing. -/
theorem sameTable_freeCleared {c c' : Composed} (ht : c'.state.table = c.state.table)
    (hcr : c'.creator = c.creator) (hl : c'.lentTo = c.lentTo)
    (hr : ∀ i, c.allocatedAt i = false → c'.state.recordAt i = c.state.recordAt i)
    (h : c.FreeCleared) : c'.FreeCleared := by
  intro i hi ha
  rw [sameTable_slots ht] at hi
  rw [sameTable_allocatedAt ht] at ha
  obtain ⟨h1, h2, h3⟩ := h i hi ha
  refine ⟨by rw [hr i ha, h1], ?_, ?_⟩
  · simp only [Composed.creatorAt, hcr] at h2 ⊢
    exact h2
  · simp only [Composed.lentAt, hl] at h3 ⊢
    exact h3

/-- With the same table and creators, and the class of every record
unchanged, the creators stay live. -/
theorem sameTable_creatorsLive {c c' : Composed} (ht : c'.state.table = c.state.table)
    (hcr : c'.creator = c.creator)
    (hcls : ∀ i, (c'.state.recordAt i).cls = (c.state.recordAt i).cls) (h : c.CreatorsLive) :
    c'.CreatorsLive := by
  intro i hi
  rw [sameTable_slots ht] at hi
  have h1 := h i hi
  have hca : c'.creatorAt i = c.creatorAt i := by simp only [Composed.creatorAt, hcr]
  unfold Composed.creatorOk at h1 ⊢
  rw [hca]
  cases hx : c.creatorAt i with
  | none => rfl
  | some j =>
    simp only [hx] at h1 ⊢
    rw [hcls, hcls, sameTable_allocatedAt ht]
    exact h1

/-- With the same table and the same source in every record, the context that
a thread lends is the same. -/
theorem sameTable_lentContext {c c' : Composed} (ht : c'.state.table = c.state.table) {i : Nat}
    (hs : (c'.state.recordAt i).source = (c.state.recordAt i).source) :
    c'.lentContext i = c.lentContext i := by
  simp only [Composed.lentContext, hs, ht]

/-- With the same table and the same source, the owner of the source of a
slot lives in both states or in neither. -/
theorem sameTable_sourceLive {c c' : Composed} (ht : c'.state.table = c.state.table) {i : Nat}
    (hs : (c'.state.recordAt i).source = (c.state.recordAt i).source) :
    c'.sourceLive i = c.sourceLive i := by
  unfold Composed.sourceLive
  rw [hs]
  cases (c.state.recordAt i).source with
  | none => rfl
  | some src => simp only [resolve_of_table ht]

/-- With the same table and loan entries, and the source of every record
unchanged, the loans still match the sources. -/
theorem sameTable_loansMatch {c c' : Composed} (ht : c'.state.table = c.state.table)
    (hl : c'.lentTo = c.lentTo)
    (hs : ∀ i, (c'.state.recordAt i).source = (c.state.recordAt i).source) (h : c.LoansMatch) :
    c'.LoansMatch := by
  intro i hi
  rw [sameTable_slots ht] at hi
  obtain ⟨h1, h2, h3⟩ := h i hi
  have hla : ∀ x, c'.lentAt x = c.lentAt x := fun x => by simp only [Composed.lentAt, hl]
  refine ⟨?_, ?_, by rw [sameTable_sourceLive ht (hs i)]; exact h3⟩
  · unfold Composed.loanOk at h1 ⊢
    rw [hla]
    cases hx : c.lentAt i with
    | none => rfl
    | some j =>
      simp only [hx] at h1 ⊢
      rw [hs j, sameTable_lentContext ht (hs i)]
      exact h1
  · simp only [Composed.lendersOf, hla, sameTable_slots ht, hs] at h2 ⊢
    exact h2

end Krepi.Proofs.BudgetLedger
