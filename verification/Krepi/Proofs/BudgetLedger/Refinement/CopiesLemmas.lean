module

public import Krepi.Statements.BudgetLedger.Representation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the copies of a ledger

The write entries read and write a ledger through its copies. This module
proves the functions of the code that do so on every path, and what a write
means for the state of the specification and for `Frame`:

- reads: `record_at_spec`, `class_in_spec`, `class_at_spec`, `class_of_spec`;
- writes: `set_record_spec` (`RecordWritten`: the record that the code reads
  at each slot, the shape of the copies and `Frame`, in the three cases that
  the copies hold the slot, have room and are full) and `set_class_spec`
  (`LedgerWritten`: a write that reaches no record);
- the state after a write: `stateRepr_setRecord`, `stateRepr_setClass` and
  `stateRepr_rootAdmitted`, the last update of the admission of the root;
- `Frame` of the writes of an entry: `frame_none`, `frame_one`, `frame_two`,
  each from `frame_append`, by which the frames of two parts of an entry
  give that of the whole, and `frame_skip` past a write without a record;
- for the proofs of the entries, the same triples on a ledger that stands
  for a state: `record_at_repr_spec`, `class_at_repr_spec`,
  `class_of_repr_spec`, `set_record_repr_spec`, `set_class_repr_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger
open Krepi.Statements Krepi.Statements.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (tableOf)
open Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas

/-! ## Constants of the code -/

theorem records_eq : ledger.RECORDS = 256#usize := by
  unfold ledger.RECORDS; rfl

theorem stage_eq : ledger.STAGE = 64#usize := by
  unfold ledger.STAGE objects.WRITE_SET_CAPACITY; rfl

/-- The amounts of 0 of the code are 0 for every class. -/
theorem amountsOf_no_amounts : amountsOf ledger.NO_AMOUNTS = PerClass.const 0 := by
  unfold ledger.NO_AMOUNTS; rfl

/-- The cleared record of the code is the cleared record. -/
theorem recordOf_cleared : recordOf ledger.CLEARED = Record.cleared := by
  unfold ledger.CLEARED ledger.NO_AMOUNTS; rfl

/-! ## Reading the copies -/

/-- An item of a list after a write at a place of the list. -/
theorem getD_set {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x : α) (j : Nat) (d : α) :
    (l.set i x).getD j d = if j = i then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

/-- The record of the record table at slot `i`, cleared beyond its 256 slots. -/
def tableAt (l : ledger.Ledger) (i : Nat) : Record :=
  (l.records.val.map recordOf).getD i .cleared

/-- The record of the copy at the place `j`, cleared beyond the 64 places. -/
def copyAt (c : ledger.Copies) (j : Nat) : Record :=
  (c.records.val.map recordOf).getD j .cleared

theorem readRecord_eq (l : ledger.Ledger) (i : Nat) :
    readRecord l i = if atOf l.copies i = 0 then tableAt l i
      else copyAt l.copies (atOf l.copies i - 1) := rfl

theorem atOf_of_lt (c : ledger.Copies) {i : Nat} (h : i < c.at.val.length) :
    atOf c i = (c.at.val[i]).val := by
  simp only [atOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem tableAt_of_lt (l : ledger.Ledger) {i : Nat} (h : i < l.records.val.length) :
    tableAt l i = recordOf l.records.val[i] := by
  simp only [tableAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some]

theorem copyAt_of_lt (c : ledger.Copies) {j : Nat} (h : j < c.records.val.length) :
    copyAt c j = recordOf c.records.val[j] := by
  simp only [copyAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some]

/-- A slot of which the copies hold a record is one of the 256 slots. -/
theorem atOf_lt {c : ledger.Copies} {i : Nat} (h : atOf c i ≠ 0) : i < 256 := by
  refine Decidable.byContradiction fun hi => h ?_
  have hl : c.at.val.length = 256 := by simp
  simp only [atOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega : c.at.val.length ≤ i), Option.getD_none]
  rfl

/-- The code reads the cleared record beyond the 256 slots. -/
theorem readRecord_of_le (l : ledger.Ledger) {i : Nat} (h : 256 ≤ i) :
    readRecord l i = .cleared := by
  have h0 : atOf l.copies i = 0 := by
    refine Decidable.byContradiction fun hn => ?_
    have := atOf_lt hn
    omega
  have hl : (l.records.val.map recordOf).length = 256 := by simp
  rw [readRecord_eq, ite_eq_left h0, tableAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega)]
  rfl

/-- The place of the copy of a slot is one of the 64 places. -/
theorem place_lt {c : ledger.Copies} (h : Shaped c) {i : Nat} (hi : atOf c i ≠ 0) :
    atOf c i - 1 < 64 := by
  have := h.1
  have := (h.2.2 i hi).1
  omega

/-- The entry of `at` that the code reads at an index. -/
theorem atOf_index (c : ledger.Copies) {i : Usize} {x : U8}
    (h : i.val < c.at.val.length) (hx : x = c.at.val[i.val]) : atOf c i.val = x.val := by
  rw [atOf_of_lt c h, hx]

/-- `record_at`: the record that the code reads at the slot, `readRecord`. -/
theorem record_at_spec (l : ledger.Ledger) (slot : U32) (h : Shaped l.copies) :
    ledger.copies.record_at l slot ⦃ r => recordOf r = readRecord l slot.val ⦄ := by
  unfold ledger.copies.record_at
  simp only [records_eq]
  step*
  all_goals
    have hix : index.val = slot.val := by rw [index_post, u32_cast_usize_val]
    try rw [← hix]
  · rw [recordOf_cleared, readRecord_of_le l (by scalar_tac)]
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    rw [readRecord_eq, ha, ite_eq_left (by scalar_tac), tableAt_of_lt l (by scalar_tac), r_post]
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have hp := place_lt h (i := index.val) (by omega)
    have hi1 : i1.val = i.val := by rw [i1_post, U8.cast_Usize_val_eq]
    scalar_tac
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have hp := place_lt h (i := index.val) (by omega)
    have hi1 : i1.val = «at».val - 1 := by rw [i1_post, U8.cast_Usize_val_eq, i_post]
    rw [readRecord_eq, ha, ite_eq_right (by omega), copyAt_of_lt _ (by scalar_tac)]
    simp only [r_post, hi1]

/-! ## `Frame` -/

/-- The number of distinct items of a list that satisfy `p` is that of its
first part and that of the items of its second part outside the first. -/
theorem count_append (p : Nat → Bool) (a b : List Nat) :
    ((a ++ b).filter p).eraseDups.length = (a.filter p).eraseDups.length +
      (b.filter fun x => p x && !a.elem x).eraseDups.length := by
  rw [List.filter_append, List.eraseDups_append, List.length_append, List.removeAll,
    List.filter_filter]
  refine congrArg (fun x => _ + (List.eraseDups x).length) (List.filter_congr fun x _ => ?_)
  cases hp : p x
  · simp
  · rw [Bool.and_true, Bool.true_and]
    refine congrArg _ ?_
    rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_filter]
    simp [hp]

/-- The number of the slots of a list of one slot without a copy. -/
theorem count_one (c : ledger.Copies) (i : Nat) :
    ([i].filter (atOf c · = 0)).eraseDups.length = if atOf c i = 0 then 1 else 0 := by
  by_cases h : atOf c i = 0 <;> simp [h, List.eraseDups_cons]

/-- `Frame` of no write. -/
theorem frame_none (l : ledger.Ledger) : Frame [] l l :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, fun i => by simp⟩⟩

/-- `Frame` of the writes of the slots `a` and then of the slots `b`: that of
the writes of both, whether or not a slot is in both. -/
theorem frame_append {a b : List Nat} {l l' l'' : ledger.Ledger} (h : Frame a l l')
    (h' : Frame b l' l'') : Frame (a ++ b) l l'' := by
  obtain ⟨hc, hu, hr, hk⟩ := h
  obtain ⟨hc', hu', hr', hk'⟩ := h'
  refine ⟨hc'.trans hc, hu'.trans hu, hr'.trans hr, ?_⟩
  simp only at hk hk' ⊢
  rw [count_append]
  intro hle
  obtain ⟨h1, h2, h3⟩ := hk (by omega)
  have hb : (b.filter fun x => decide (atOf l.copies x = 0) && !a.elem x) =
      b.filter (atOf l'.copies · = 0) := by
    refine List.filter_congr fun x _ => ?_
    have := h3 x
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, List.elem_iff]
    tauto
  rw [hb] at hle ⊢
  obtain ⟨h1', h2', h3'⟩ := hk' (by omega)
  refine ⟨h1'.trans h1, by omega, fun i => ?_⟩
  rw [h3' i, h3 i, List.mem_append, or_assoc]

/-- `Frame` past a step that writes no record. -/
theorem frame_skip {a : List Nat} {l l' l'' : ledger.Ledger} (h : Frame a l l')
    (h' : Frame [] l' l'') : Frame a l l'' := by
  simpa only [List.append_nil] using frame_append h h'

/-- `Frame` of a step that changes the ledger, its record table and the
places of its copies in nothing. -/
theorem frame_of_eq {l l' : ledger.Ledger} (hc : l'.classes = l.classes)
    (hu : l'.unallocated = l.unallocated) (hr : l'.root = l.root) (ht : l'.records = l.records)
    (hl : l'.copies.len = l.copies.len) (ha : l'.copies.at = l.copies.at) : Frame [] l l' :=
  ⟨hc, hu, hr, fun _ => ⟨ht, by rw [hl]; rfl, fun i => by simp [atOf, ha]⟩⟩

/-! ## A record written -/

/-- What the write of the record `R` at slot `i` does to a ledger `l` with
shaped copies: the ledger `l'` has shaped copies, the code reads `R` at `i`
below 256 and at every other slot what it read, the ledger that it stands for
is the same, its epoch, period and caps included, and `Frame` holds. -/
structure RecordWritten (i : Nat) (R : Record) (l l' : ledger.Ledger) : Prop where
  shaped : Shaped l'.copies
  read_eq : ∀ j, readRecord l' j = if j = i ∧ i < 256 then R else readRecord l j
  ledger_eq : ledgerOf l' = ledgerOf l
  frame : i < 256 → Frame [i] l l'

section Written

variable {l : ledger.Ledger} (h : Shaped l.copies)
include h

/-- The copies hold the slot: its copy is replaced. -/
theorem written_held {i : Nat} {p : Usize} (hi : atOf l.copies i = p.val + 1)
    (r : ledger.Record) :
    RecordWritten i (recordOf r) l
      { l with copies := { l.copies with records := l.copies.records.set p r } } := by
  have hi0 : atOf l.copies i ≠ 0 := by omega
  have hp : p.val < 64 := by have := place_lt h hi0; omega
  have hc : ∀ q, copyAt { l.copies with records := l.copies.records.set p r } q =
      if q = p.val then recordOf r else copyAt l.copies q := fun q => by
    simp only [copyAt, Array.set_val_eq, List.map_set]
    exact getD_set (by simpa using hp) _ _ _
  refine ⟨h, fun j => ?_, rfl, fun _ => ⟨rfl, rfl, rfl, ?_⟩⟩
  · change (if atOf l.copies j = 0 then tableAt l j else copyAt _ (atOf l.copies j - 1)) = _
    rw [hc, readRecord_eq]
    by_cases hj : j = i
    · subst hj; simp [hi, atOf_lt hi0]
    · by_cases h0 : atOf l.copies j = 0
      · simp [h0, hj]
      · have hne : atOf l.copies j - 1 ≠ p.val := fun he => by
          have e1 := (h.2.2 j h0).2
          have e2 := (h.2.2 i hi0).2
          rw [he] at e1
          rw [hi, Nat.add_sub_cancel] at e2
          exact hj (e1.symm.trans e2)
        simp [h0, hj, hne]
  · simp only [count_one, hi0, ↓reduceIte, Nat.add_zero]
    refine fun _ => ⟨trivial, trivial, fun j => ⟨fun hj => .inl hj, ?_⟩⟩
    rintro (hj | hj)
    · exact hj
    · rw [List.mem_singleton.1 hj]; exact hi0

/-- The copies hold no record of the slot and have room: a copy is added at
the place `len`. -/
theorem written_room {i : Usize} {slot : U32} (hs : slot.val = i.val) (hi : i.val < 256)
    (h0 : atOf l.copies i.val = 0) (hlen : l.copies.len.val < 64) {n : Usize}
    (hn : n.val = l.copies.len.val + 1) {m : U8} (hm : m.val = l.copies.len.val + 1)
    (r : ledger.Record) :
    RecordWritten i.val (recordOf r) l
      { l with copies := { l.copies with
          «at» := l.copies.at.set i m
          slots := l.copies.slots.set l.copies.len slot
          records := l.copies.records.set l.copies.len r
          len := n } } := by
  generalize hc' : ({ l.copies with
    «at» := l.copies.at.set i m
    slots := l.copies.slots.set l.copies.len slot
    records := l.copies.records.set l.copies.len r
    len := n } : ledger.Copies) = c'
  have ha : ∀ j, atOf c' j = if j = i.val then l.copies.len.val + 1 else atOf l.copies j :=
    fun j => by
      subst hc'
      simp only [atOf, Array.set_val_eq]
      rw [getD_set (by simpa using hi)]
      split
      · exact hm
      · rfl
  have hsl : ∀ j, slotOf c' j = if j = l.copies.len.val then i.val else slotOf l.copies j :=
    fun j => by
      subst hc'
      simp only [slotOf, Array.set_val_eq]
      rw [getD_set (by simpa using hlen)]
      split
      · exact hs
      · rfl
  have hc : ∀ q, copyAt c' q = if q = l.copies.len.val then recordOf r else copyAt l.copies q :=
    fun q => by
      subst hc'
      simp only [copyAt, Array.set_val_eq, List.map_set]
      exact getD_set (by simpa using hlen) _ _ _
  have hl : c'.len.val = l.copies.len.val + 1 := by subst hc'; exact hn
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨by simp only [hl]; omega, fun j hj => ?_, fun j hj => ?_⟩, fun j => ?_, ?_,
    fun _ => ⟨rfl, rfl, rfl, ?_⟩⟩
  · simp only [hl] at hj
    simp only [hsl, ha]
    by_cases hj' : j = l.copies.len.val
    · simp [hj']
    · have h2j := h2 j (by omega)
      have hne : slotOf l.copies j ≠ i.val := fun he => by rw [he, h0] at h2j; omega
      simp only [hj', hne, ↓reduceIte, h2j]
  · simp only [ha, hl] at hj ⊢
    by_cases hj' : j = i.val
    · simp [hj', hsl]
    · simp only [hj', ↓reduceIte] at hj ⊢
      have h3j := h3 j hj
      refine ⟨by omega, ?_⟩
      rw [hsl, ite_eq_right (by omega)]
      exact h3j.2
  · change (if atOf c' j = 0 then tableAt l j else copyAt c' (atOf c' j - 1)) = _
    simp only [ha, hc, readRecord_eq]
    by_cases hj' : j = i.val
    · simp [hj', hi]
    · by_cases hj0 : atOf l.copies j = 0
      · simp [hj', hj0]
      · have h3j := h3 j hj0
        have hne : atOf l.copies j - 1 ≠ l.copies.len.val := by omega
        simp [hj', hj0, hne]
  · subst hc'; rfl
  · simp only [count_one, h0, ↓reduceIte]
    refine fun _ => ⟨trivial, hl, fun j => ?_⟩
    rw [ha, List.mem_singleton]
    by_cases hj' : j = i.val <;> simp [hj']

/-- The copies hold no record of the slot and are full: the record table takes
the record. -/
theorem written_full {i : Usize} (hi : i.val < 256) (h0 : atOf l.copies i.val = 0)
    (hlen : ¬ l.copies.len.val < 64) (r : ledger.Record) :
    RecordWritten i.val (recordOf r) l { l with records := l.records.set i r } := by
  refine ⟨h, fun j => ?_, rfl, fun _ => ⟨rfl, rfl, rfl, ?_⟩⟩
  · have ht : ∀ q, tableAt { l with records := l.records.set i r } q =
        if q = i.val then recordOf r else tableAt l q := fun q => by
      simp only [tableAt, Array.set_val_eq, List.map_set]
      exact getD_set (by simpa using hi) _ _ _
    change (if atOf l.copies j = 0 then tableAt _ j else copyAt l.copies (atOf l.copies j - 1)) = _
    rw [ht, readRecord_eq]
    by_cases hj : j = i.val
    · subst hj; simp [h0, hi]
    · simp [hj]
  · simp only [count_one, h0, ↓reduceIte]
    intro hle
    omega

end Written

/-- `set_record`: the record written at the slot, `RecordWritten`; nothing at
or beyond the 256 slots. -/
theorem set_record_spec (l : ledger.Ledger) (slot : U32) (r : ledger.Record)
    (h : Shaped l.copies) :
    ledger.copies.set_record l slot r ⦃ l' => RecordWritten slot.val (recordOf r) l l' ⦄ := by
  unfold ledger.copies.set_record
  simp only [records_eq, stage_eq]
  step*
  all_goals
    have hix : index.val = slot.val := by rw [index_post, u32_cast_usize_val]
    try rw [← hix]
  · have hi : ¬ index.val < 256 := by scalar_tac
    exact ⟨h, fun j => by rw [ite_eq_right (by omega)], rfl, fun hi' => absurd hi' hi⟩
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have hp := place_lt h (i := index.val) (by omega)
    have hi1 : i1.val = i.val := by rw [i1_post, U8.cast_Usize_val_eq]
    scalar_tac
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have hi1 : i1.val = i.val := by rw [i1_post, U8.cast_Usize_val_eq]
    subst a_post
    exact written_held h (by omega) r
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have h0 : «at».val = 0 := by scalar_tac
    have hlen : l.copies.len.val < 64 := by scalar_tac
    have hi1 : i1.val = l.copies.len.val + 1 := by
      rw [i1_post, UScalar.cast_val_eq, i_post]
      exact Nat.mod_eq_of_lt (by simp; omega)
    subst a_post a1_post a2_post
    exact written_room h hix.symm (by scalar_tac) (ha.trans h0) hlen i_post hi1 r
  · have ha := atOf_index l.copies (by scalar_tac) at_post
    have h0 : «at».val = 0 := by scalar_tac
    subst a_post
    exact written_full h (by scalar_tac) (ha.trans h0) (by scalar_tac) r

/-! ## The class ledgers -/

/-- `class_in`: the class ledger of the class. -/
@[step] theorem class_in_spec (c : ledger.Classes) (k : ledger.Class) :
    ledger.copies.class_in c k ⦃ x => classLedgerOf x = (classesOf c).get (classOf k) ⦄ := by
  unfold ledger.copies.class_in
  cases k <;> simp [classesOf, classOf, PerClass.get]

/-- `class_at`: the class ledger of the class among the copies. -/
theorem class_at_spec (l : ledger.Ledger) (k : ledger.Class) :
    ledger.copies.class_at l k ⦃ x =>
      classLedgerOf x = (ledgerOf l).classes.get (classOf k) ⦄ := by
  unfold ledger.copies.class_at
  exact class_in_spec _ _

/-- `class_of`: the class of the record that the code reads at the slot of the
reference. -/
theorem class_of_spec (l : ledger.Ledger) (thread : objects.ObjectRef) (h : Shaped l.copies) :
    ledger.copies.class_of l thread ⦃ k =>
      classOf k = (readRecord l thread.slot.val).cls ⦄ := by
  unfold ledger.copies.class_of
  step with record_at_spec l thread.slot h as ⟨r, hr⟩
  rw [← hr]; rfl

/-- A write that reaches no record: the ledger `l'` stands for `L`, and the
records that the code reads, the shape of the copies and `Frame` are as if
nothing was written. -/
structure LedgerWritten (L : Ledger) (l l' : ledger.Ledger) : Prop where
  shaped : Shaped l.copies → Shaped l'.copies
  read_eq : ∀ i, readRecord l' i = readRecord l i
  ledger_eq : ledgerOf l' = L
  frame : Frame [] l l'

/-- `set_class`: the class ledger of the class replaced among the copies. -/
theorem set_class_spec (l : ledger.Ledger) (k : ledger.Class) (c : ledger.ClassLedger) :
    ledger.copies.set_class l k c ⦃ l' =>
      LedgerWritten ((ledgerOf l).setClass (classOf k) (classLedgerOf c)) l l' ⦄ := by
  unfold ledger.copies.set_class
  cases k <;> rw [spec_ok] <;>
    exact ⟨id, fun _ => rfl, rfl, frame_of_eq rfl rfl rfl rfl rfl rfl⟩

/-- The last update of the admission of the root, which `admit_root` writes in
place: no unallocated holdings, and the root flag set. -/
theorem rootAdmitted_written (l : ledger.Ledger) :
    LedgerWritten { ledgerOf l with unallocated := PerClass.const 0, rootAdmitted := true } l
      { l with copies := { l.copies with unallocated := ledger.NO_AMOUNTS, root := true } } :=
  ⟨id, fun _ => rfl, by rw [← amountsOf_no_amounts]; rfl, frame_of_eq rfl rfl rfl rfl rfl rfl⟩

/-! ## The state after a write -/

section Repr

variable {l l' : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-- The epoch, the period and the caps of the state are those of the code. -/
theorem stateRepr_period (hs : StateRepr l t s) :
    s.ledger.epoch = word64 l.epoch ∧ s.ledger.period = word64 l.period ∧
      s.ledger.caps = amountsOf l.caps := by
  rw [← hs.ledger_eq]; exact ⟨rfl, rfl, rfl⟩

/-- A slot below the capacity of the thread pool of the table is one of the 256
slots. -/
theorem stateRepr_slot_lt (hs : StateRepr l t s) {i : Nat}
    (hi : i < (tableOf t).capacity .thread) : i < 256 :=
  Nat.lt_of_lt_of_le hi (hs.table_eq ▸ hs.capacity_le)

/-- The write of a record at a slot below the capacity is `State.setRecord`. -/
theorem stateRepr_setRecord (hs : StateRepr l t s) {i : Nat} {R : Record}
    (hw : RecordWritten i R l l') (hi : i < (tableOf t).capacity .thread) :
    StateRepr l' t (s.setRecord i R) where
  table_eq := hs.table_eq
  ledger_eq := hw.ledger_eq.trans hs.ledger_eq
  length_eq := (length_setRecord s i R).trans hs.length_eq
  capacity_le := hs.capacity_le
  record_eq j := by
    rw [hw.read_eq, hs.record_eq, recordAt_setRecord, hs.length_eq, ← hs.table_eq]
    simp only [hi, stateRepr_slot_lt hs hi]
  shaped := hw.shaped

/-- A write that reaches no record changes the ledger of the state alone. -/
theorem stateRepr_setLedger (hs : StateRepr l t s) {L : Ledger} (hw : LedgerWritten L l l') :
    StateRepr l' t { s with ledger := L } where
  table_eq := hs.table_eq
  ledger_eq := hw.ledger_eq
  length_eq := hs.length_eq
  capacity_le := hs.capacity_le
  record_eq i := (hw.read_eq i).trans (hs.record_eq i)
  shaped := hw.shaped hs.shaped

/-- The write of a class ledger is `State.setClass`. -/
theorem stateRepr_setClass (hs : StateRepr l t s) {k : Class} {c : ClassLedger}
    (hw : LedgerWritten ((ledgerOf l).setClass k c) l l') : StateRepr l' t (s.setClass k c) := by
  rw [hs.ledger_eq] at hw
  exact stateRepr_setLedger hs hw

/-- The last update of the admission of the root on the state. -/
theorem stateRepr_rootAdmitted (hs : StateRepr l t s) :
    StateRepr
      { l with copies := { l.copies with unallocated := ledger.NO_AMOUNTS, root := true } } t
      { s with ledger :=
        { s.ledger with unallocated := PerClass.const 0, rootAdmitted := true } } := by
  have hw := rootAdmitted_written l
  rw [hs.ledger_eq] at hw
  exact stateRepr_setLedger hs hw

/-- `Frame` of the last update of the admission of the root. -/
theorem frame_rootAdmitted (l : ledger.Ledger) :
    Frame [] l
      { l with copies := { l.copies with unallocated := ledger.NO_AMOUNTS, root := true } } :=
  (rootAdmitted_written l).frame

/-- `Frame` of the write of one record. -/
theorem frame_one {i : Nat} {R : Record} (hw : RecordWritten i R l l') (hi : i < 256) :
    Frame [i] l l' :=
  hw.frame hi

/-- `Frame` of the writes of two records, of two slots or of one. -/
theorem frame_two {i j : Nat} {l'' : ledger.Ledger} (h : Frame [i] l l') (h' : Frame [j] l' l'') :
    Frame [i, j] l l'' :=
  frame_append h h'

/-! ## The triples on a ledger that stands for a state -/

/-- `record_at` on a ledger that stands for `s`: `State.recordAt`. -/
@[step] theorem record_at_repr_spec (slot : U32) (hs : StateRepr l t s) :
    ledger.copies.record_at l slot ⦃ r => recordOf r = s.recordAt slot.val ⦄ :=
  hs.record_eq slot.val ▸ record_at_spec l slot hs.shaped

/-- `class_at` on a ledger that stands for `s`. -/
@[step] theorem class_at_repr_spec (k : ledger.Class) (hs : StateRepr l t s) :
    ledger.copies.class_at l k ⦃ x =>
      classLedgerOf x = s.ledger.classes.get (classOf k) ⦄ :=
  hs.ledger_eq ▸ class_at_spec l k

/-- `class_of` on a ledger that stands for `s`: the class of the record at the
slot of the reference. -/
@[step] theorem class_of_repr_spec (thread : objects.ObjectRef) (hs : StateRepr l t s) :
    ledger.copies.class_of l thread ⦃ k =>
      classOf k = (s.recordAt thread.slot.val).cls ⦄ :=
  hs.record_eq thread.slot.val ▸ class_of_spec l thread hs.shaped

/-- `set_record` on a ledger that stands for `s`, at a slot below the
capacity: `State.setRecord`, with `Frame` of the slot. The capacity is that of
the table of the code, which no write changes, so that `step` finds the
premise after a write as well. -/
@[step] theorem set_record_repr_spec (slot : U32) (r : ledger.Record) (hs : StateRepr l t s)
    (hi : slot.val < (tableOf t).capacity .thread) :
    ledger.copies.set_record l slot r ⦃ l' =>
      StateRepr l' t (s.setRecord slot.val (recordOf r)) ∧ Frame [slot.val] l l' ⦄ :=
  spec_mono (set_record_spec l slot r hs.shaped) fun _ hw =>
    ⟨stateRepr_setRecord hs hw hi, frame_one hw (stateRepr_slot_lt hs hi)⟩

/-- `set_class` on a ledger that stands for `s`: `State.setClass`, with
`Frame` of no slot. -/
@[step] theorem set_class_repr_spec (k : ledger.Class) (c : ledger.ClassLedger)
    (hs : StateRepr l t s) :
    ledger.copies.set_class l k c ⦃ l' =>
      StateRepr l' t (s.setClass (classOf k) (classLedgerOf c)) ∧ Frame [] l l' ⦄ :=
  spec_mono (set_class_spec l k c) fun _ hw => ⟨stateRepr_setClass hs hw, hw.frame⟩

end Repr

end Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas
