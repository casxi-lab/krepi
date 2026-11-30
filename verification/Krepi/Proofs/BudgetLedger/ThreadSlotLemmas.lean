module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Budget ledger: thread slots of the composed layer

Lemmas about the thread slots of the composed layer of the specification of
the `budget-ledger` component, for general states, that the proofs of the
boot of the root, of a creation and of a reap share:

- the creator and loan entries after a write by slot number
  (`threadSlot_getD_set`);
- the occupation and the release of a thread slot taken apart
  (`occupyThread_ok`, `releaseThread_ok`): the slot changes, the other
  thread slots, the capacities and the pool numbers stay;
- the reference of a thread slot, the resolution and the allocation of a
  slot after a change of the table elsewhere (`threadSlot_threadRef_congr`,
  `threadSlot_resolve_congr`, `threadSlot_allocatedAt_congr`), and the
  allocation of a slot that resolves or that is free;
- the well-formedness of the composed layer after a transition that keeps
  the number of slots and the lengths of the two relations
  (`threadSlot_wellFormed`), and the loans after one that keeps the loan
  entries, the sources and the live owners (`threadSlot_loansMatch_frame`);
- `occupy_frame`: the rules of the composition after a transition that
  occupies a free thread slot, writes the record of that slot without a
  source, and keeps the sources and the classes of the other records.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner Slot)

/-! ## Entries by slot number -/

/-- The entry of slot `j` after a write of the entry of slot `i`. -/
theorem threadSlot_getD_set {α : Type} (l : List (Option α)) (i j : Nat) (a : Option α) :
    (l.set i a).getD j none = if j = i ∧ i < l.length then a else l.getD j none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2]
  · simp [h, Ne.symm h]

/-- An entry that is some value lies below the length of the list. -/
theorem threadSlot_lt_of_getD {α : Type} {l : List (Option α)} {j : Nat} {a : α}
    (h : l.getD j none = some a) : j < l.length := by
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hj : j < l.length
  · exact hj
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)] at h
    exact absurd h (by simp)

/-- An entry of the list. -/
theorem threadSlot_mem_of_getD {α : Type} {l : List (Option α)} {j : Nat} {a : α}
    (h : l.getD j none = some a) : some a ∈ l := by
  have hj := threadSlot_lt_of_getD h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
  simp only [Option.getD_some] at h
  rw [← h]
  exact List.getElem_mem hj

/-! ## The occupation and the release of a thread slot -/

/-- The occupation of thread slot `i` that succeeds: the slot was free; it is
allocated for the owner at its generation; the other thread slots, the
capacities and the pool numbers stay; and the reference is that of the slot
at its generation. -/
theorem occupyThread_ok {t t' : ObjectTable} {i : UInt32} {o : Owner} {r : ObjectRef}
    (h : occupyThread t i o = .ok (t', r)) :
    ∃ sl : Slot, t.slot? .thread i.toNat = some sl ∧ sl.isFree = true ∧
      (∀ p, t'.capacity p = t.capacity p) ∧ (∀ p, t'.numberNat p = t.numberNat p) ∧
      (∀ j, j ≠ i.toNat → t'.slot? .thread j = t.slot? .thread j) ∧
      t'.slot? .thread i.toNat = some ⟨.allocated o, sl.generation, sl.record⟩ ∧
      r = ⟨t.number .thread, i, sl.generation⟩ := by
  unfold occupyThread at h
  split at h
  · exact absurd h (by simp)
  rename_i sl hsl
  obtain ⟨⟨sl', c', r'⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨-, hfree, rfl, rfl, rfl⟩ := Objects.occupyCopy_ok h1
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨sl, hsl, hfree, fun p => by simp, fun p => by simp, fun j hj => ?_, ?_, ?_⟩
  · rw [Objects.slot?_setCounts, Objects.slot?_setSlot_ne _ (Or.inr hj)]
  · rw [Objects.slot?_setCounts, Objects.slot?_setSlot_self _ (by simp [hsl])]
    simp
  · simp

/-- The release of the thread slot of `r` that succeeds: the slot was
allocated at the generation of `r`; it holds no thread any more; the other
thread slots, the capacities and the pool numbers stay. -/
theorem releaseThread_ok {t t' : ObjectTable} {r : ObjectRef} (h : releaseThread t r = .ok t') :
    ∃ sl : Slot, t'.slot? .thread r.slot.toNat = some sl ∧ sl.owner? = none ∧
      (∀ p, t'.capacity p = t.capacity p) ∧ (∀ p, t'.numberNat p = t.numberNat p) ∧
      ∀ j, j ≠ r.slot.toNat → t'.slot? .thread j = t.slot? .thread j := by
  unfold releaseThread at h
  split at h
  · exact absurd h (by simp)
  rename_i sl hsl
  obtain ⟨⟨sl', c'⟩, h1, h⟩ := exc_bind_ok.1 h
  have hr := Objects.releaseCopy_ok h1
  simp only [exc_pure_ok] at h
  subst h
  refine ⟨sl', ?_, ?_, fun p => by simp, fun p => by simp, fun j hj => ?_⟩
  · rw [Objects.slot?_setCounts, Objects.slot?_setSlot_self _ (by simp [hsl])]
  · rcases hr.2.2.2 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  · rw [Objects.slot?_setCounts, Objects.slot?_setSlot_ne _ (Or.inr hj)]

/-! ## Thread slots after a change of the table -/

/-- The reference of thread slot `j` reads the pool number and slot `j`. -/
theorem threadSlot_threadRef_congr {t t' : ObjectTable} {j : Nat}
    (hn : t'.numberNat .thread = t.numberNat .thread) (hs : t'.slot? .thread j = t.slot? .thread j) :
    threadRef t' j = threadRef t j := by
  simp only [threadRef, ObjectTable.number, hn, hs]

/-- The resolution of `r` reads the pool number and the slot of `r`. -/
theorem threadSlot_resolve_congr {s s' : State} {r : ObjectRef}
    (hn : s'.table.numberNat .thread = s.table.numberNat .thread)
    (hs : s'.table.slot? .thread r.slot.toNat = s.table.slot? .thread r.slot.toNat) :
    s'.resolve r = s.resolve r := by
  simp only [State.resolve, ObjectTable.resolve, Krepi.Spec.Objects.Kind.pool?, hn, hs]

/-- The allocation of thread slot `j` reads slot `j`. -/
theorem threadSlot_allocatedAt_congr {c c' : Composed} {j : Nat}
    (hs : c'.state.table.slot? .thread j = c.state.table.slot? .thread j) :
    c'.allocatedAt j = c.allocatedAt j := by
  simp only [Composed.allocatedAt, hs]

/-- A slot that a reference resolves to holds a thread. -/
theorem threadSlot_allocatedAt_of_resolve {c : Composed} {r : ObjectRef} {x : Nat}
    (h : c.state.resolve r = .ok x) : c.allocatedAt x = true := by
  obtain ⟨-, -, -, sl, hsl, hl⟩ := resolve_ok h
  simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true] at hl
  simp [Composed.allocatedAt, hsl, hl.1]

/-- A free slot holds no thread. -/
theorem threadSlot_allocatedAt_of_free {c : Composed} {j : Nat} {sl : Slot}
    (hs : c.state.table.slot? .thread j = some sl) (hf : sl.isFree = true) :
    c.allocatedAt j = false := by
  simp [Composed.allocatedAt, hs, Objects.owner?_none_of_isFree hf]

/-- A slot that holds a thread lies below the capacity. -/
theorem threadSlot_lt_of_allocatedAt {c : Composed} {j : Nat} (h : c.allocatedAt j = true) :
    j < c.slots := by
  unfold Composed.allocatedAt at h
  cases hs : c.state.table.slot? .thread j with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some sl => exact (Objects.slot?_eq_some_iff.1 hs).1

/-- A thread slot that the table holds lies below the capacity. -/
theorem threadSlot_lt_of_slot? {c : Composed} {j : Nat} {sl : Slot}
    (hs : c.state.table.slot? .thread j = some sl) : j < c.slots :=
  (Objects.slot?_eq_some_iff.1 hs).1

/-- A slot below the capacity that a reference names, with its slot allocated
at the generation of the reference, is what the reference resolves to. -/
theorem threadSlot_resolve_of_live {s : State} {r : ObjectRef} {sl : Slot}
    (hn : s.table.numberNat .thread = r.pool.toNat) (hs : s.table.slot? .thread r.slot.toNat = some sl)
    (hl : sl.liveAt r.generation = true) : s.resolve r = .ok r.slot.toNat := by
  simp [State.resolve, ObjectTable.resolve, Krepi.Spec.Objects.Kind.pool?, hn, hs, hl]

/-! ## Well-formedness and loans of the composed layer -/

/-- A transition that keeps the number of thread slots and the lengths of
the creator and loan entries, to a well-formed state, keeps the composed
layer well-formed. -/
theorem threadSlot_wellFormed {c c' : Composed} (hw : c.WellFormed) (hs : c'.state.WellFormed)
    (hn : c'.slots = c.slots) (hc : c'.creator.length = c.creator.length)
    (hl : c'.lentTo.length = c.lentTo.length) : c'.WellFormed := by
  refine ⟨hs, ?_, ?_⟩
  · rw [hc, hn]; exact hw.2.1
  · rw [hl, hn]; exact hw.2.2

/-- The number of lenders of a slot reads the number of slots and the loan
entries. -/
theorem threadSlot_lendersOf_congr {c c' : Composed} (hn : c'.slots = c.slots)
    (hl : c'.lentTo = c.lentTo) (j : Nat) : c'.lendersOf j = c.lendersOf j := by
  simp only [Composed.lendersOf, Composed.lentAt, hn, hl]

/-- The loans match the sources after a transition that keeps the number of
slots, the loan entries and every source, keeps the reference of each slot
that has lent its context, and keeps the owner of every source live. -/
theorem threadSlot_loansMatch_frame {c c' : Composed} (h : c.LoansMatch)
    (hn : c'.slots = c.slots) (hl : c'.lentTo = c.lentTo)
    (hsrc : ∀ x, (c'.state.recordAt x).source = (c.state.recordAt x).source)
    (href : ∀ x, (c.lentAt x).isSome = true →
      threadRef c'.state.table x = threadRef c.state.table x)
    (hlive : ∀ j < c.slots, ∀ src, (c.state.recordAt j).source = some src →
      c.sourceLive j = true → c'.sourceLive j = true) :
    c'.LoansMatch := by
  intro j hj
  rw [hn] at hj
  obtain ⟨h1, h2, h3⟩ := h j hj
  have hla : c'.lentAt j = c.lentAt j := by simp only [Composed.lentAt, hl]
  refine ⟨?_, ?_, ?_⟩
  · unfold Composed.loanOk at h1 ⊢
    rw [hla]
    cases hj' : c.lentAt j with
    | none => rfl
    | some x =>
      rw [hj'] at h1
      have hc : c'.lentContext j = c.lentContext j := by
        unfold Composed.lentContext
        rw [hsrc j, href j (by simp [hj'])]
      simp only [hsrc x, hc]
      exact h1
  · rw [threadSlot_lendersOf_congr hn hl, hsrc j]
    exact h2
  · cases hs : (c.state.recordAt j).source with
    | none => simp [Composed.sourceLive, hsrc j, hs]
    | some src => exact hlive j hj src hs h3

/-! ## The occupation of a free thread slot -/

/-- A transition that occupies the free thread slot `i` (at its generation),
writes there a record without a source, keeps the other thread slots, the
pool number, the number of slots and the loan entries, keeps the creator of
every other slot, and keeps the source and the class of every other record,
changing only records of slots that hold a thread: it keeps every free slot
holding nothing, the loans matching the sources, and the creator of every
slot but `i` live. -/
theorem occupy_frame {c c' : Composed} {i : Nat} {sl : Slot} {o : Owner}
    {rec : Krepi.Spec.Objects.QuotaRecord} (hh : c.Holds)
    (hsl : c.state.table.slot? .thread i = some sl) (hfree : sl.isFree = true)
    (hnum : c'.state.table.numberNat .thread = c.state.table.numberNat .thread)
    (hn : c'.slots = c.slots)
    (hne : ∀ j, j ≠ i → c'.state.table.slot? .thread j = c.state.table.slot? .thread j)
    (hself : c'.state.table.slot? .thread i = some ⟨.allocated o, sl.generation, rec⟩)
    (hl : c'.lentTo = c.lentTo) (hcr : ∀ j, j ≠ i → c'.creatorAt j = c.creatorAt j)
    (hsrc_i : (c'.state.recordAt i).source = none)
    (hrec : ∀ j, j ≠ i → (c'.state.recordAt j).source = (c.state.recordAt j).source ∧
      (c'.state.recordAt j).cls = (c.state.recordAt j).cls ∧
      (c.allocatedAt j = false → c'.state.recordAt j = c.state.recordAt j)) :
    c'.FreeCleared ∧ c'.LoansMatch ∧ ∀ j < c'.slots, j ≠ i → c'.creatorOk j = true := by
  have hilt : i < c.slots := (Objects.slot?_eq_some_iff.1 hsl).1
  have hfa : c.allocatedAt i = false := threadSlot_allocatedAt_of_free hsl hfree
  have hia : c'.allocatedAt i = true := by simp [Composed.allocatedAt, hself, Krepi.Spec.Objects.Slot.owner?]
  obtain ⟨hci, -, -⟩ := hh.2.1 i hilt hfa
  have hla : ∀ j, c'.lentAt j = c.lentAt j := fun j => by simp only [Composed.lentAt, hl]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj ha
    rw [hn] at hj
    have hji : j ≠ i := fun e => by subst e; rw [hia] at ha; exact absurd ha (by simp)
    rw [threadSlot_allocatedAt_congr (hne j hji)] at ha
    obtain ⟨h1, h2, h3⟩ := hh.2.1 j hj ha
    exact ⟨((hrec j hji).2.2 ha).trans h1, (hcr j hji).trans h2, (hla j).trans h3⟩
  · refine threadSlot_loansMatch_frame hh.2.2.2 hn hl (fun x => ?_) (fun x _ => ?_) ?_
    · by_cases hx : x = i
      · subst hx; rw [hsrc_i, hci]; rfl
      · exact (hrec x hx).1
    · by_cases hx : x = i
      · subst hx
        simp only [threadRef, ObjectTable.number, hnum, hself, hsl, Option.map_some]
      · exact threadSlot_threadRef_congr hnum (hne x hx)
    · intro j _ src hs hlv
      have hj' : j ≠ i := fun e => by subst e; rw [hci] at hs; exact absurd hs (by simp)
      unfold Composed.sourceLive at hlv ⊢
      rw [(hrec j hj').1, hs]
      rw [hs] at hlv
      dsimp only at hlv ⊢
      cases hx : c.state.resolve src.owner with
      | error e => rw [hx] at hlv; exact absurd hlv (by simp)
      | ok x =>
        have hxi : src.owner.slot.toNat ≠ i := by
          intro e
          obtain ⟨hx1, -, -, sl', hsl', hlive⟩ := resolve_ok hx
          rw [hx1, e, hsl] at hsl'
          cases hsl'
          simp [Krepi.Spec.Objects.Slot.liveAt, Objects.owner?_none_of_isFree hfree] at hlive
        rw [threadSlot_resolve_congr hnum (hne _ hxi), hx]
  · intro j hj hji
    rw [hn] at hj
    have hok := hh.2.2.1 j hj
    unfold Composed.creatorOk at hok ⊢
    rw [hcr j hji]
    cases hcj : c.creatorAt j with
    | none => rfl
    | some x =>
      rw [hcj] at hok
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok ⊢
      obtain ⟨⟨hxj, hxa⟩, hlev⟩ := hok
      have hxi : x ≠ i := fun e => by subst e; rw [hfa] at hxa; exact absurd hxa (by simp)
      refine ⟨⟨hxj, ?_⟩, ?_⟩
      · rw [threadSlot_allocatedAt_congr (hne x hxi)]; exact hxa
      · rw [(hrec j hji).2.1, (hrec x hxi).2.1]; exact hlev

end Krepi.Proofs.BudgetLedger
