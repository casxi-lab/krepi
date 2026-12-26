module

public import Krepi.Proofs.Waits.Refinement.CapsWordsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Waits: the reads of the capability tables

The functions of `kernel/src/capabilities/reads.rs` on the storage of the object table: each has an
equation for any storage, on the words that the read finds (`tableEntry`), and under `TableReads`,
which `Caps.Stored` gives, the value in the state: the view of a process, the entry of a reference
and whether it is live, and whether a live reference of a path is marked.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Waits Krepi.Statements.Waits.Caps
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (not_live_none)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.CopiesLemmas (findSome_any loop_first next_eq read_at)

namespace Krepi.Proofs.Waits.Refinement.CapsLemmas

/-! ## Reading -/

/-- The words of entry `i` of table `p` in the storage. -/
def tableEntry (st : capabilities.reads.Stored) (p i : Nat) : Option objects.CapabilityEntry :=
  if i < st.slots.val then st.entries.val[p * st.slots.val + i]? else none

/-- The storage alone holds the entries of `s`. -/
structure TableReads (st : capabilities.reads.Stored) (s : State) : Prop where
  slots : st.slots.val = s.slots
  entry : ∀ p i, OptionRel EntryRepr (tableEntry st p i) (s.entry? p i)

variable (hU : Usize64) (st : capabilities.reads.Stored) (r : capabilities.EntryRef)
  (o : objects.ObjectRef) (p i : U32)

/-! ## The words of an entry of a table -/

/-- The entry of the words `x` as the process `o` sees it: of an earlier
process, it is empty at generation 1. -/
def seenIn (x : objects.CapabilityEntry) (o : objects.ObjectRef) : capabilities.Entry :=
  if wordAt x.words 2 = o.generation then decodeIn x else clearedIn .Empty 1#u64 o.generation

theorem as_seen_eq (x : objects.CapabilityEntry) :
    capabilities.reads.as_seen x o = ok (seenIn x o) := by
  unfold capabilities.reads.as_seen seenIn
  rw [epoch_eq, bind_ok, decode_eq, cleared_eq]
  exact (apply_ite ok _ _ _).symm

/-- The entry of the words that a read finds, as the process `o` sees it: it
is retired where the read finds none. -/
def ownIn (x : Option objects.CapabilityEntry) (o : objects.ObjectRef) : capabilities.Entry :=
  x.elim (clearedIn .Retired 0#u64 o.generation) (seenIn · o)

section Code

include hU

/-- `reads::index_of`: the place of the words of an entry, none where the storage has none. -/
theorem index_of_cases :
    (capabilities.reads.index_of st p i = ok none ∧ tableEntry st p.val i.val = none) ∨
      ∃ a x, capabilities.reads.index_of st p i = ok (some a) ∧
        a.val = p.val * st.slots.val + i.val ∧ Slice.index_usize st.entries a = ok x ∧
        tableEntry st p.val i.val = some x := by
  have hle := usize_entry_le hU (u32_lt p) (u32_lt st.slots) (u32_lt i)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (Usize.mul_spec (x := UScalar.cast .Usize p)
    (y := UScalar.cast .Usize st.slots) (by rw [u32_cast_usize_val, u32_cast_usize_val]; omega))
  rw [u32_cast_usize_val, u32_cast_usize_val] at va
  obtain ⟨b, hb, vb⟩ := spec_iff.mp (Usize.add_spec (x := a) (y := UScalar.cast .Usize i)
    (by rw [va, u32_cast_usize_val]; exact hle))
  rw [va, u32_cast_usize_val] at vb
  have hs : i ≥ st.slots ↔ ¬ i.val < st.slots.val := Nat.not_lt.symm
  have hl : b < Slice.len st.entries ↔ b.val < st.entries.val.length := by
    rw [UScalar.lt_equiv, Slice.len_val]
  unfold capabilities.reads.index_of tableEntry
  rw [← vb]
  by_cases h1 : i.val < st.slots.val
  · simp only [hs, hl, h1, lift, ha, hb, bind_ok, not_true_eq_false, ↓reduceIte]
    by_cases h2 : b.val < st.entries.val.length
    · refine .inr ⟨b, st.entries.val[b.val], ?_, rfl,
        eq_ok_of_spec (Slice.index_usize_spec _ b h2), List.getElem?_eq_getElem h2⟩
      simp only [h2, ↓reduceIte]
    · exact .inl ⟨by simp only [h2, ↓reduceIte], List.getElem?_eq_none (Nat.not_lt.mp h2)⟩
  · exact .inl ⟨by simp only [hs, h1, not_false_eq_true, ↓reduceIte],
      by simp only [h1, ↓reduceIte]⟩

theorem own_eq :
    capabilities.reads.own st o i = ok (ownIn (tableEntry st o.slot.val i.val) o) := by
  unfold capabilities.reads.own
  rcases index_of_cases hU st o.slot i with ⟨h, hx⟩ | ⟨a, x, h, -, ha, hx⟩
  · simp only [h, hx, bind_ok, cleared_eq, ownIn, Option.elim_none]
  · simp only [h, ha, hx, bind_ok, as_seen_eq, ownIn, Option.elim_some]

theorem standing_of_eq :
    capabilities.reads.standing_of st p i = ok ((tableEntry st p.val i.val).map standingIn) := by
  unfold capabilities.reads.standing_of
  rcases index_of_cases hU st p i with ⟨h, hx⟩ | ⟨a, x, h, -, ha, hx⟩
  · simp only [h, hx, bind_ok, Option.map_none]
  · simp only [h, ha, hx, bind_ok, standing_eq, Option.map_some]

end Code

/-! ## What the words stand for -/

section Values

variable {st} {s : State} {x : Option objects.CapabilityEntry}

/-- The storage of an object table that stands for `s` holds the entries of `s`. -/
theorem tableReads_of_stored {T : capabilities.Tables} {t : objects.ObjectTable}
    (h : Caps.Stored T t s) : TableReads ⟨t.capability_tables, T.slots⟩ s where
  slots := by rw [State.slots, ← h.objects_eq, h.slots_eq]; exact (word32_toNat _).symm
  entry p i := by rw [tableEntry, h.slots_eq]; exact h.entry_eq p i

variable {a : objects.CapabilityEntry} {y : Option Entry}

theorem reads_none (h : OptionRel EntryRepr none y) : y = none := by
  cases y <;> first | rfl | exact h.elim

theorem reads_some (h : OptionRel EntryRepr (some a) y) : ∃ e, y = some e ∧ EntryRepr a e := by
  cases y <;> first | exact ⟨_, rfl, h⟩ | exact h.elim

theorem reads_deref (s : State) (r : capabilities.EntryRef) :
    s.deref? (entryRefOf r) = s.entry? r.process.val r.slot.val := by
  rw [State.deref?, entryRefOf_process, entryRefOf_slot, word32_toNat, word16_toNat]

theorem TableReads.named (h : TableReads st s) (r : capabilities.EntryRef) :
    OptionRel EntryRepr (tableEntry st r.process.val r.slot.val) (s.deref? (entryRefOf r)) := by
  rw [reads_deref]; exact h.entry _ _

/-- What a process sees of the words of an entry is the view of the state. -/
theorem ownIn_val {i : Nat} (h : OptionRel EntryRepr x (s.entry? o.slot.val i)) :
    EntryVal (ownIn x o) (s.view (refOf o) i) := by
  rw [State.view, refOf_slot_toNat, refOf_generation]
  cases x with
  | none => rw [reads_none h]; exact clearedIn_val .Retired 0#u64 o.generation
  | some a =>
    obtain ⟨e, he, hr⟩ := reads_some h
    rw [he]
    show EntryVal (seenIn a o) (if e.epoch == word64 o.generation then e
      else .cleared .empty 1 (word64 o.generation))
    rw [seenIn, ← epoch_repr hr, word64_beq]
    by_cases hg : wordAt a.words 2 = o.generation
    · simp only [hg, decide_true, ↓reduceIte]; exact decodeIn_repr hr
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact clearedIn_val .Empty 1#u64 o.generation

/-- The tests of `State.live` and of the mark on the words of an entry. -/
theorem reads_tests (h : OptionRel EntryRepr x (s.deref? (entryRefOf r))) :
    capabilities.reads.is_live r (x.map standingIn) = ok (s.live (entryRefOf r)) ∧
      capabilities.reads.is_marked (x.map standingIn) =
        ok ((s.deref? (entryRefOf r)).any (·.revocation == .removing)) := by
  rw [is_live_eq, is_marked_eq, State.live]
  cases x with
  | none => simp only [reads_none h, Option.map_none, Option.any_none, and_self]
  | some a =>
    obtain ⟨e, he, hr⟩ := reads_some h
    have hs := standingIn_repr hr
    simp only [he, Option.map_some, Option.any_some, hs.state, hs.epoch, hs.generation,
      hs.revocation, filled_eq_state, and_self]

include hU in
/-- `reads::own` on a storage of which this one entry is known. -/
@[step] theorem own_spec
    (h : OptionRel EntryRepr (tableEntry st o.slot.val i.val) (s.entry? o.slot.val i.val)) :
    capabilities.reads.own st o i ⦃ e => EntryVal e (s.view (refOf o) i.val) ⦄ :=
  spec_of_eq (own_eq hU st o i) (ownIn_val o h)

end Values

/-! ## The walks along a path -/

theorem markedAncestor_pad (s : State) (P : List EntryRef) :
    s.markedAncestor (pad16 P) = s.markedAncestor P := by
  simp only [State.markedAncestor, pad16, List.any_append, List.any_replicate, not_live_none,
    Bool.false_and, ite_self, Bool.or_false]

theorem drop_eq_range {α : Type} (l : List α) (i : Nat) (d : α) :
    l.drop i = (List.range' i (l.length - i)).map fun k => l.getD k d := by
  apply List.ext_getElem (by rw [List.length_drop, List.length_map, List.length_range'])
  intro k h1 _
  rw [List.length_drop] at h1
  rw [List.getElem_drop, List.getElem_map, List.getElem_range', Nat.one_mul,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- A loop that looks along a path for a reference with the property `t`, from the position `i`
on. -/
theorem path_any {body : Usize → Result (ControlFlow Usize Bool)}
    (path : Array capabilities.EntryRef 16#usize) (t : capabilities.EntryRef → Bool)
    (hb : ∀ (i : Usize) (r : capabilities.EntryRef), (i.val < 16 →
        Array.index_usize path i = ok r ∧ i + 1#usize = ok (scalarOf .Usize (i.val + 1))) →
      body i = if i.val < 16 then
        if t r then ok (.done true) else ok (.cont (scalarOf .Usize (i.val + 1)))
      else ok (.done false)) (i : Usize) :
    loop body i = ok ((path.val.drop i.val).any t) := by
  rw [loop_first (n := 16) (by decide) (fun k => if t (path.val.getD k capabilities.EntryRef.NONE)
      then some true else none) false (fun i => ?_) i, findSome_any,
    drop_eq_range path.val i.val capabilities.EntryRef.NONE, List.any_map, path.property]
  · rfl
  · rw [hb i _ fun h => ⟨read_at path rfl h capabilities.EntryRef.NONE, next_eq (by omega)⟩]
    cases t (path.val.getD i.val capabilities.EntryRef.NONE) <;> rfl

section Walks

variable {st} {s : State}

include hU in
/-- `reads::marked` from the position `i` on: whether a live reference of the rest of the path names
a marked entry of the storage. -/
theorem marked_loop_eq (h : TableReads st s) (path : Array capabilities.EntryRef 16#usize)
    (i : Usize) : capabilities.reads.marked_loop st.entries st.slots path i =
      ok (s.markedAncestor ((path.val.drop i.val).map entryRefOf)) := by
  obtain ⟨l, c⟩ := st
  rw [State.markedAncestor, List.any_map]
  refine path_any path (fun r => s.live (entryRefOf r) &&
    (s.deref? (entryRefOf r)).any (·.revocation == .removing)) (fun i r hr => ?_) i
  have hx := standing_of_eq hU ⟨l, c⟩ r.process (UScalar.cast .U32 r.slot)
  rw [U16.cast_U32_val_eq] at hx
  obtain ⟨hL, hM⟩ := reads_tests r (h.named r)
  by_cases hi : i.val < 16
  · simp only [capabilities.reads.marked_loop.body, reads_max_depth, hi, hr hi, hx, hL, hM, lift,
      bind_ok, ↓reduceIte]
    cases s.live (entryRefOf r) <;>
      cases (s.deref? (entryRefOf r)).any (·.revocation == .removing) <;> rfl
  · simp only [capabilities.reads.marked_loop.body, reads_max_depth, hi, ↓reduceIte]

include hU in
theorem marked_eq (h : TableReads st s) (path : Array capabilities.EntryRef 16#usize) :
    capabilities.reads.marked st path = ok (s.markedAncestor (path.val.map entryRefOf)) :=
  marked_loop_eq hU h path 0#usize

end Walks

end Krepi.Proofs.Waits.Refinement.CapsLemmas
