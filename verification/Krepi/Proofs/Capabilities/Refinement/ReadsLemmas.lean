module

public import Krepi.Proofs.Capabilities.Refinement.RunLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.Refinement.CommitSpecLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import all Krepi.Proofs.Capabilities.Refinement.WordsLemmas

/-!
# Capabilities: the reads of the entries

The functions of `kernel/src/capabilities/reads.rs` that read the storage of
the object table, alone or behind the copies of a buffer.

- `index_of_cases` says where the storage holds an entry and what a read of it
  finds, `reads_named` the same for the entry of a reference with the copies
  of a buffer over it.
- Each function of a slot of a table has an equation for any storage and any
  buffer, on the words that the read finds (`tableEntry`, `seenEntry`).
- Under `Reads` or `TableReads` the triples `.._spec` give the values in the
  state: the view of a process, the entry of a reference, its live links.
- The two walks along a path are `marked_spec` and `ancestors_spec`; a path
  and its padding with none read alike (`.._pad`).
- `object_spec`: the slot of an object as the buffer leaves it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectTable WriteSet Pool)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf poolOf kindOf stateOf slotOf tableOf)
open Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas (not_live_none live_iff live_cell)
open Krepi.Proofs.Capabilities.CapTreeLemmas (nearest_eq_head)

namespace Krepi.Proofs.Capabilities.Refinement

variable (hU : Usize64) (st : capabilities.reads.Stored) (ws : objects.WriteSet)
  (r : capabilities.EntryRef) (o : objects.ObjectRef) (p i : U32)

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

/-- The four fields of an entry that tell its standing. -/
def standingOf (e : capabilities.Entry) : capabilities.entry.Standing :=
  ⟨e.state, e.generation, e.epoch, e.revocation⟩

/-- The words that a read of the entry of the reference `r` finds. -/
def namedEntry (st : capabilities.reads.Stored) (ws : objects.WriteSet)
    (r : capabilities.EntryRef) : Option objects.CapabilityEntry :=
  seenEntry st ws r.process.val r.slot.val

section Code

include hU

/-- `reads::index_of`: the place that holds the words of the entry, none beyond
the slots of a table and beyond the storage. -/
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

theorem own_copy_eq :
    capabilities.reads.own_copy st ws o i = ok (ownIn (seenEntry st ws o.slot.val i.val) o) := by
  unfold capabilities.reads.own_copy
  rw [entry_eq, bind_ok, seenEntry]
  cases heldEntry ws o.slot.val i.val with
  | none => exact own_eq hU st o i
  | some x => exact as_seen_eq o x

theorem standing_of_eq :
    capabilities.reads.standing_of st p i = ok ((tableEntry st p.val i.val).map standingIn) := by
  unfold capabilities.reads.standing_of
  rcases index_of_cases hU st p i with ⟨h, hx⟩ | ⟨a, x, h, -, ha, hx⟩
  · simp only [h, hx, bind_ok, Option.map_none]
  · simp only [h, ha, hx, bind_ok, standing_eq, Option.map_some]

theorem standing_copy_eq :
    capabilities.reads.standing_copy st ws p i =
      ok ((seenEntry st ws p.val i.val).map standingIn) := by
  unfold capabilities.reads.standing_copy
  rw [entry_eq, bind_ok, seenEntry]
  cases heldEntry ws p.val i.val with
  | none => exact standing_of_eq hU st p i
  | some x => simp only [standing_eq, bind_ok, Option.some_or, Option.map_some]

/-- `own_standing` gives the standing of the entry that `own_copy` gives. -/
theorem own_standing_eq :
    capabilities.reads.own_standing st ws o i =
      ok (standingOf (ownIn (seenEntry st ws o.slot.val i.val) o)) := by
  unfold capabilities.reads.own_standing
  rw [standing_copy_eq hU, bind_ok]
  cases seenEntry st ws o.slot.val i.val with
  | none => exact clear_eq .Retired 0#u64 o
  | some x =>
    show (if wordAt x.words 2 = o.generation then ok (standingIn x)
      else ok ⟨.Empty, 1#u64, o.generation, .Clear⟩) = ok (standingOf (seenIn x o))
    rw [seenIn]
    by_cases hg : wordAt x.words 2 = o.generation
    · rw [ite_eq_left hg, ite_eq_left hg]; rfl
    · rw [ite_eq_right hg, ite_eq_right hg]; rfl

theorem named_standing_eq :
    capabilities.reads.named_standing st ws r = ok ((namedEntry st ws r).map standingIn) := by
  unfold capabilities.reads.named_standing
  rw [lift, bind_ok, standing_copy_eq hU, U16.cast_U32_val_eq, namedEntry]

end Code

/-! ## What the words stand for -/

section Values

variable {st ws} {s : State} {x : Option objects.CapabilityEntry}

/-- The storage of an object table that stands for `s` with the tables `T`
holds the entries of `s`. -/
theorem tableReads_of_stored {T : capabilities.Tables} {t : objects.ObjectTable}
    (h : Stored T t s) : TableReads ⟨t.capability_tables, T.slots⟩ s where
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

/-- The words that a read of a reference finds stand for its entry. -/
theorem Reads.named (h : Reads st ws s) (r : capabilities.EntryRef) :
    OptionRel EntryRepr (namedEntry st ws r) (s.deref? (entryRefOf r)) := by
  rw [reads_deref]; exact h.entry _ _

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

/-- The tests of `State.live` and of the mark on the words of the entry of a
reference. -/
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

/-- The reference itself when it is live in `s`, and none otherwise. -/
def liveRef (s : State) (r : capabilities.EntryRef) : capabilities.EntryRef :=
  if s.live (entryRefOf r) then r else capabilities.EntryRef.NONE

theorem entryRefOf_liveRef (s : State) (r : capabilities.EntryRef) :
    entryRefOf (liveRef s r) = s.liveOr (entryRefOf r) := by
  rw [liveRef, State.liveOr, apply_ite entryRefOf, entryRefOf_none]

theorem reads_none_path :
    (Array.repeat 16#usize capabilities.EntryRef.NONE).val.map entryRefOf = pad16 [] := by
  rw [Array.repeat_val, List.map_replicate, entryRefOf_none]; rfl

include hU in
/-- `reads::own` on a storage of which this one entry is known. -/
@[step] theorem own_spec
    (h : OptionRel EntryRepr (tableEntry st o.slot.val i.val) (s.entry? o.slot.val i.val)) :
    capabilities.reads.own st o i ⦃ e => EntryVal e (s.view (refOf o) i.val) ⦄ :=
  spec_of_eq (own_eq hU st o i) (ownIn_val o h)

/-! ## The reads behind the copies of a buffer -/

variable (h : Reads st ws s)

include hU h

@[step] theorem own_copy_spec :
    capabilities.reads.own_copy st ws o i ⦃ e => EntryVal e (s.view (refOf o) i.val) ⦄ :=
  spec_of_eq (own_copy_eq hU st ws o i) (ownIn_val o (h.entry _ _))

@[step] theorem own_standing_spec :
    capabilities.reads.own_standing st ws o i ⦃ v => StandingVal v (s.view (refOf o) i.val) ⦄ :=
  spec_of_eq (own_standing_eq hU st ws o i)
    (have hv := ownIn_val (i := i.val) o (h.entry _ _)
    ⟨hv.state, hv.generation, hv.epoch, hv.revocation⟩)

/-- What a read of the entry of a reference finds: the copy of the buffer, or
no copy, and then no place in the storage or one that holds the entry. -/
theorem reads_named :
    (∃ x, heldEntry ws r.process.val r.slot.val = some x ∧
        ∃ e, s.deref? (entryRefOf r) = some e ∧ EntryRepr x e) ∨
      heldEntry ws r.process.val r.slot.val = none ∧
        ((capabilities.reads.index_of st r.process (UScalar.cast .U32 r.slot) = ok none ∧
            s.deref? (entryRefOf r) = none) ∨
          ∃ a x, capabilities.reads.index_of st r.process (UScalar.cast .U32 r.slot) =
              ok (some a) ∧ Slice.index_usize st.entries a = ok x ∧
            ∃ e, s.deref? (entryRefOf r) = some e ∧ EntryRepr x e) := by
  have hn := h.named r
  rw [namedEntry, seenEntry] at hn
  cases hh : heldEntry ws r.process.val r.slot.val with
  | some x =>
    rw [hh] at hn
    exact .inl ⟨x, rfl, reads_some hn⟩
  | none =>
    rw [hh, Option.none_or] at hn
    have hi := index_of_cases hU st r.process (UScalar.cast .U32 r.slot)
    rw [U16.cast_U32_val_eq] at hi
    rcases hi with ⟨hi, hx⟩ | ⟨a, x, hi, -, ha, hx⟩ <;> rw [hx] at hn
    · exact .inr ⟨rfl, .inl ⟨hi, reads_none hn⟩⟩
    · exact .inr ⟨rfl, .inr ⟨a, x, hi, ha, reads_some hn⟩⟩

/-- `reads::named_copy`: the entry of a reference, whatever its generations;
the retired one for a reference none and beyond the tables. -/
@[step] theorem named_copy_spec :
    capabilities.reads.named_copy st ws r ⦃ v => EntryVal v
      (if (entryRefOf r).isNone then .cleared .retired 0 0
        else (s.deref? (entryRefOf r)).getD (.cleared .retired 0 0)) ⦄ := by
  have hc : EntryVal (clearedIn .Retired 0#u64 0#u64) (.cleared .retired 0 0) :=
    clearedIn_val .Retired 0#u64 0#u64
  unfold capabilities.reads.named_copy
  rw [is_none_eq, bind_ok]
  cases (entryRefOf r).isNone
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, entry_eq, U16.cast_U32_val_eq]
    rcases reads_named hU r h with
      ⟨x, hh, e, he, hr⟩ | ⟨hh, ⟨hi, he⟩ | ⟨a, x, hi, ha, e, he, hr⟩⟩
    · simp only [hh, he, decode_eq, spec_ok]; exact decodeIn_repr hr
    · simp only [hh, hi, he, bind_ok, cleared_eq, spec_ok]; exact hc
    · simp only [hh, hi, ha, he, bind_ok, decode_eq, spec_ok]; exact decodeIn_repr hr
  · simp only [↓reduceIte, cleared_eq, spec_ok]; exact hc

/-- `reads::named_copy` for a live reference. -/
theorem named_copy_live (hl : s.live (entryRefOf r) = true) :
    capabilities.reads.named_copy st ws r ⦃ v => EntryVal v (s.entryOf (entryRefOf r)) ⦄ := by
  obtain ⟨e, he, -, -, -, hv⟩ := live_cell hl
  have hn := named_copy_spec hU r h
  rw [(live_iff.mp hl).1, he] at hn
  rw [hv]
  exact hn

/-- `reads::path`: the path of the entry that a reference names, whatever its
generations; all none beyond the tables. -/
@[step] theorem path_spec :
    capabilities.reads.path st ws r ⦃ l =>
      l.val.map entryRefOf = pad16 (s.entryOf (entryRefOf r)).path ⦄ := by
  unfold capabilities.reads.path
  simp only [lift, bind_ok, entry_eq, U16.cast_U32_val_eq, State.entryOf]
  rcases reads_named hU r h with
    ⟨x, hh, e, he, hr⟩ | ⟨hh, ⟨hi, he⟩ | ⟨a, x, hi, ha, e, he, hr⟩⟩
  · simp only [hh, he, path_of_eq, spec_ok]; exact pathAt_repr hr
  · simp only [hh, hi, he, bind_ok, spec_ok]; exact reads_none_path
  · simp only [hh, hi, ha, he, bind_ok, path_of_eq, spec_ok]; exact pathAt_repr hr

theorem live_or_none_eq : capabilities.reads.live_or_none st ws r = ok (liveRef s r) := by
  unfold capabilities.reads.live_or_none liveRef
  rw [named_standing_eq hU, bind_ok, (reads_tests r (h.named r)).1, bind_ok]
  exact (apply_ite ok _ _ _).symm

@[step] theorem live_or_none_spec : capabilities.reads.live_or_none st ws r ⦃ q =>
    entryRefOf q = s.liveOr (entryRefOf r) ⦄ :=
  spec_of_eq (live_or_none_eq hU r h) (entryRefOf_liveRef s r)

/-- `reads::linked`: the live reference in one link of the entry that a
reference names, none for a reference none and beyond the tables. -/
@[step] theorem linked_spec (f : capabilities.entry.EntryLink) :
    capabilities.reads.linked st ws r f ⦃ q => entryRefOf q =
      if (entryRefOf r).isNone then .none
      else s.liveOr (linkField f (s.entryOf (entryRefOf r))) ⦄ := by
  unfold capabilities.reads.linked
  rw [is_none_eq, bind_ok]
  cases (entryRefOf r).isNone
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, entry_eq, U16.cast_U32_val_eq,
      State.entryOf]
    rcases reads_named hU r h with
      ⟨x, hh, e, he, hr⟩ | ⟨hh, ⟨hi, he⟩ | ⟨a, x, hi, ha, e, he, hr⟩⟩
    · simp only [hh, he, link_of_eq, bind_ok, live_or_none_eq hU _ h, spec_ok,
        entryRefOf_liveRef, linkIn_repr hr, Option.getD_some]
    · simp only [hh, hi, he, bind_ok, live_or_none_eq hU _ h, spec_ok, entryRefOf_liveRef,
        entryRefOf_none]
      cases f <;> rfl
    · simp only [hh, hi, ha, he, link_of_eq, bind_ok, live_or_none_eq hU _ h, spec_ok,
        entryRefOf_liveRef, linkIn_repr hr, Option.getD_some]
  · simp only [↓reduceIte, spec_ok, entryRefOf_none]

@[step] theorem state_of_spec :
    capabilities.reads.state_of st ws r ⦃ v => entryStateOf v =
      if s.live (entryRefOf r) then (s.entryOf (entryRefOf r)).state else .empty ⦄ := by
  have hn := h.named r
  have hl := (reads_tests r hn).1
  unfold capabilities.reads.state_of
  rw [named_standing_eq hU, bind_ok]
  cases hx : namedEntry st ws r with
  | none =>
    rw [hx] at hn
    have hd : s.live (entryRefOf r) = false := by
      rw [State.live, reads_none hn, Option.any_none, Bool.and_false]
    simp only [Option.map_none, hd, Bool.false_eq_true, ↓reduceIte, spec_ok, entryStateOf]
  | some x =>
    rw [hx] at hn hl
    obtain ⟨e, he, hr⟩ := reads_some hn
    simp only [Option.map_some] at hl ⊢
    simp only [hl, bind_ok]
    cases s.live (entryRefOf r)
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, entryStateOf]
    · simp only [↓reduceIte, spec_ok, State.entryOf, he]
      exact (standingIn_repr hr).state

end Values

section Pads

variable (s : State) (P : List EntryRef)

theorem filter_live_pad : (pad16 P).filter s.live = P.filter s.live := by
  simp only [pad16, List.filter_append, List.filter_replicate, not_live_none, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]

theorem nearest_pad : s.nearest (pad16 P) = s.nearest P := by
  rw [nearest_eq_head, nearest_eq_head, filter_live_pad]

theorem markedAncestor_pad : s.markedAncestor (pad16 P) = s.markedAncestor P := by
  simp only [State.markedAncestor, pad16, List.any_append, List.any_replicate, not_live_none,
    Bool.false_and, ite_self, Bool.or_false]

theorem headD_pad : (pad16 P).headD .none = P.headD .none := by
  cases P <;> rfl

theorem reads_pad16_snoc {l : List EntryRef} (h : l.length < 16) (q : EntryRef) :
    (pad16 l).set l.length q = pad16 (l ++ [q]) := by
  obtain ⟨k, hk⟩ : ∃ k, 16 - l.length = k + 1 := ⟨15 - l.length, by omega⟩
  have hk' : 16 - (l ++ [q]).length = k := by
    rw [List.length_append, List.length_singleton]; omega
  rw [pad16, pad16, hk, hk', List.replicate_succ, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem reads_marked_snoc (q : EntryRef) : s.markedAncestor (P ++ [q]) =
    (s.markedAncestor P || (s.live q && (s.deref? q).any (·.revocation == .removing))) := by
  simp only [State.markedAncestor, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

end Pads

/-! ## The walks along a path -/

theorem reads_max_depth (i : Usize) : i < capabilities.MAX_DEPTH ↔ i.val < 16 := by
  unfold capabilities.MAX_DEPTH
  exact UScalar.lt_equiv i 16#usize

theorem reads_succ {i : Usize} (h : i.val < 16) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  spec_iff.mp (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

/-- The round `i` of a walk reads the reference `r` and goes on at `j`. -/
theorem reads_round (path : Array capabilities.EntryRef 16#usize) {i : Usize} (hi : i.val < 16) :
    ∃ r j, Array.index_usize path i = ok r ∧ i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      r ∈ path.val ∧ (path.val.take j.val).map entryRefOf =
        (path.val.take i.val).map entryRefOf ++ [entryRefOf r] := by
  have hp : i.val < path.val.length := Nat.lt_of_lt_of_eq hi path.property.symm
  obtain ⟨j, hj, vj⟩ := reads_succ hi
  refine ⟨path.val[i.val], j, index_usize_eq path i hp, hj, vj, List.getElem_mem hp, ?_⟩
  rw [vj, List.take_succ_eq_append_getElem hp, List.map_append, List.map_singleton]

theorem reads_take_all (path : Array capabilities.EntryRef 16#usize) {i : Usize}
    (hi : i.val = 16) : path.val.take i.val = path.val :=
  List.take_of_length_le (by rw [path.property, hi]; exact Nat.le_refl 16)

section Walks

variable {st ws} {s : State}

include hU in
/-- `reads::marked`: whether a live reference of a path names a marked entry
in the storage alone. -/
@[step] theorem marked_spec (h : TableReads st s) (path : Array capabilities.EntryRef 16#usize) :
    capabilities.reads.marked st path ⦃ b =>
      b = s.markedAncestor (path.val.map entryRefOf) ⦄ := by
  obtain ⟨l, c⟩ := st
  unfold capabilities.reads.marked capabilities.reads.marked_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => 16 - i.val) (inv := fun i =>
    i.val ≤ 16 ∧ s.markedAncestor ((path.val.take i.val).map entryRefOf) = false)
  · rintro i ⟨hi, hP⟩
    show spec (capabilities.reads.marked_loop.body l c path i) _
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · obtain ⟨r, j, hr, hj, vj, hm, ht⟩ := reads_round path hi
      have hx := standing_of_eq hU ⟨l, c⟩ r.process (UScalar.cast .U32 r.slot)
      rw [U16.cast_U32_val_eq] at hx
      obtain ⟨hL, hM⟩ := reads_tests r (h.named r)
      have hs := reads_marked_snoc s ((path.val.take i.val).map entryRefOf) (entryRefOf r)
      rw [← ht, hP, Bool.false_or] at hs
      have hb : capabilities.reads.marked_loop.body l c path i = ok
          (if (s.live (entryRefOf r) && (s.deref? (entryRefOf r)).any (·.revocation == .removing))
            then .done true else .cont j) := by
        simp only [capabilities.reads.marked_loop.body, reads_max_depth, hi, hr, hx, hL, hM, hj,
          lift, bind_ok, ↓reduceIte]
        cases s.live (entryRefOf r) <;>
          cases (s.deref? (entryRefOf r)).any (·.revocation == .removing) <;> rfl
      rw [hb, spec_ok]
      cases hv : s.live (entryRefOf r) &&
          (s.deref? (entryRefOf r)).any (·.revocation == .removing) with
      | false =>
        show (j.val ≤ 16 ∧ s.markedAncestor ((path.val.take j.val).map entryRefOf) = false) ∧
          16 - j.val < 16 - i.val
        exact ⟨⟨by omega, hs.trans hv⟩, by omega⟩
      | true =>
        show true = s.markedAncestor (path.val.map entryRefOf)
        exact (List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hm, hv⟩).symm
    · rw [reads_take_all path hi] at hP
      simp only [capabilities.reads.marked_loop.body, reads_max_depth, hi, Nat.lt_irrefl,
        ↓reduceIte, spec_ok, hP]
  · exact ⟨Nat.zero_le _, rfl⟩

variable {P : List EntryRef} {a : capabilities.reads.Ancestors}

/-- A walk finds the same on a path as on its padding. -/
theorem AncestorsOf.of_pad {L : List EntryRef} (h : AncestorsOf s L a) (hL : L = pad16 P) :
    AncestorsOf s P a := by
  subst hL
  have hf := filter_live_pad s P
  exact ⟨by rw [← hf]; exact h.live, by rw [← hf]; exact h.len,
    h.marked.trans (markedAncestor_pad s P)⟩

/-- A reference that is not live adds nothing to what a walk has found. -/
theorem AncestorsOf.skip (h : AncestorsOf s P a) {q : EntryRef} (hq : s.live q = false) :
    AncestorsOf s (P ++ [q]) a := by
  have hf : (P ++ [q]).filter s.live = P.filter s.live := by
    simp only [List.filter_append, List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
  refine ⟨by rw [hf]; exact h.live, by rw [hf]; exact h.len, ?_⟩
  rw [reads_marked_snoc, hq, Bool.false_and, Bool.or_false]
  exact h.marked

/-- A live reference goes to the place after those that a walk has found. -/
theorem AncestorsOf.found {l : Array capabilities.EntryRef 16#usize} {n m : Usize} {b : Bool}
    (h : AncestorsOf s P ⟨l, n, b⟩) (hP : P.length < 16) (hm : m.val = n.val + 1)
    (hr : s.live (entryRefOf r) = true) :
    AncestorsOf s (P ++ [entryRefOf r]) ⟨l.set n r, m,
      b || (s.deref? (entryRefOf r)).any (·.revocation == .removing)⟩ := by
  have hf : (P ++ [entryRefOf r]).filter s.live = P.filter s.live ++ [entryRefOf r] := by
    simp only [List.filter_append, List.filter_cons, hr, ↓reduceIte, List.filter_nil]
  have h1 : l.val.map entryRefOf = pad16 (P.filter s.live) := h.live
  have h2 : n.val = (P.filter s.live).length := h.len
  refine ⟨?_, ?_, ?_⟩
  · show (l.set n r).val.map entryRefOf = _
    rw [Array.set_val_eq, List.map_set, h1, h2,
      reads_pad16_snoc (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hP), hf]
  · rw [hf, List.length_append, ← h2]; exact hm
  · show (b || _) = _
    rw [reads_marked_snoc, hr, Bool.true_and, ← show b = s.markedAncestor P from h.marked]

include hU in
/-- `reads::ancestors`: the walk along a path, with the copies of the buffer. -/
@[step] theorem ancestors_spec (h : Reads st ws s) (path : Array capabilities.EntryRef 16#usize) :
    capabilities.reads.ancestors st ws path ⦃ a =>
      AncestorsOf s (path.val.map entryRefOf) a ⦄ := by
  obtain ⟨l, c⟩ := st
  have hw : capabilities.reads.ancestors_loop l c ws path
      (Array.repeat 16#usize capabilities.EntryRef.NONE) 0#usize false 0#usize ⦃ x =>
        AncestorsOf s (path.val.map entryRefOf) ⟨x.1, x.2.1, x.2.2⟩ ⦄ := by
    unfold capabilities.reads.ancestors_loop
    apply loop.spec_decr_nat
      (measure := fun x : Array capabilities.EntryRef 16#usize × Usize × Bool × Usize =>
        16 - x.2.2.2.val)
      (inv := fun x => x.2.2.2.val ≤ 16 ∧
        AncestorsOf s ((path.val.take x.2.2.2.val).map entryRefOf) ⟨x.1, x.2.1, x.2.2.1⟩)
    · rintro ⟨a, n, b, i⟩ ⟨hi, hP⟩
      simp only at hi hP
      show spec (capabilities.reads.ancestors_loop.body l c ws path a n b i) _
      rcases Nat.lt_or_eq_of_le hi with hi | hi
      · obtain ⟨r, j, hr, hj, vj, -, ht⟩ := reads_round path hi
        have hx := named_standing_eq hU ⟨l, c⟩ ws r
        obtain ⟨hL, hM⟩ := reads_tests r (h.named r)
        have hj' : j.val ≤ 16 ∧ 16 - j.val < 16 - i.val := by omega
        cases hv : s.live (entryRefOf r) with
        | false =>
          have hb : capabilities.reads.ancestors_loop.body l c ws path a n b i =
              ok (.cont (a, n, b, j)) := by
            simp only [capabilities.reads.ancestors_loop.body, reads_max_depth, hi, hr, hx, hL, hv,
              hj, bind_ok, Bool.false_eq_true, ↓reduceIte]
            rfl
          have hk := hP.skip hv
          rw [← ht] at hk; rw [hb, spec_ok]
          exact ⟨⟨hj'.1, hk⟩, hj'.2⟩
        | true =>
          have hlen : ((path.val.take i.val).map entryRefOf).length < 16 := by
            rw [List.length_map, List.length_take]; omega
          have hn : n.val < 16 := Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_of_eq hP.len) (List.length_filter_le _ _)) hlen
          obtain ⟨m, hm, vm⟩ := reads_succ hn
          have hu : Array.update a n r = ok (a.set n r) :=
            eq_ok_of_spec (Array.update_spec a n r (Nat.lt_of_lt_of_eq hn a.property.symm))
          have hor (v : Bool) :
              (if v = true then ok true else ok b : Result Bool) = ok (b || v) := by
            cases v <;> cases b <;> rfl
          have hb : capabilities.reads.ancestors_loop.body l c ws path a n b i =
              ok (.cont (a.set n r, m,
                b || (s.deref? (entryRefOf r)).any (·.revocation == .removing), j)) := by
            simp only [capabilities.reads.ancestors_loop.body, reads_max_depth, hi, hr, hx, hL, hv,
              hM, hu, hm, hj, hor, bind_ok, ↓reduceIte]
            rfl
          have hk := hP.found r hlen vm hv
          rw [← ht] at hk; rw [hb, spec_ok]
          exact ⟨⟨hj'.1, hk⟩, hj'.2⟩
      · rw [reads_take_all path hi] at hP
        simp only [capabilities.reads.ancestors_loop.body, reads_max_depth, hi, Nat.lt_irrefl,
          ↓reduceIte, spec_ok, hP]
    · exact ⟨Nat.zero_le _, ⟨reads_none_path, rfl, rfl⟩⟩
  obtain ⟨⟨a, n, b⟩, hl, hP⟩ := spec_iff.mp hw
  refine spec_of_eq (a := ⟨a, n, b⟩) ?_ hP
  simp only [capabilities.reads.ancestors, hl, bind_ok]
  rfl

/-- `reads::nearest` after a walk is the nearest live ancestor. -/
theorem nearest_spec (h : AncestorsOf s P a) :
    capabilities.reads.nearest a ⦃ q => entryRefOf q = s.nearest P ⦄ := by
  refine spec_of_eq (nearest_eq a) ?_
  rw [entryRefOf_headD, h.live, headD_pad, nearest_eq_head, List.headD_eq_head?_getD]

end Walks

/-! ## The slot of an object -/

/-- `reads::object`: the copy of the slot, live at the generation of the
reference, or what the table gave without a copy; a refused pool stays. -/
def objectIn (x : core.result.Result objects.Slot objects.ObjectError) (ws : objects.WriteSet)
    (o : objects.ObjectRef) (k : objects.ObjectKind) :
    core.result.Result objects.Slot objects.ObjectError :=
  if poolRefused x then x
  else match heldSlot ws (poolIn k) o.slot.val with
    | none => x
    | some c => if (slotOf c).liveAt (word64 o.generation) then .Ok c else .Err .StaleReference

theorem object_eq (x : core.result.Result objects.Slot objects.ObjectError)
    (k : objects.ObjectKind) :
    capabilities.reads.object x ws o k = ok (objectIn x ws o k) := by
  unfold capabilities.reads.object objectIn
  rw [is_wrong_pool_eq, bind_ok]
  cases poolRefused x
  · simp only [Bool.false_eq_true, ↓reduceIte, object_pool_eq, slot_eq, bind_ok]
    cases heldSlot ws (poolIn k) o.slot.val with
    | none => rfl
    | some c =>
      have hl : (slotOf c).liveAt (word64 o.generation) =
          (allocatedState (stateOf c.state) && decide (c.generation = o.generation)) := by
        rw [liveAt_eq, ← word64_beq]; rfl
      simp only [is_allocated_eq, bind_ok, hl]
      cases allocatedState (stateOf c.state) <;> by_cases hg : c.generation = o.generation <;>
        simp only [hg, ↓reduceIte, Bool.true_and, Bool.false_and, decide_true, decide_false,
          Bool.false_eq_true]
  · rfl

theorem reads_result_number (B : WriteSet) (T : ObjectTable) (q : Pool) :
    (B.result T).numberNat q = T.numberNat q := by
  obtain ⟨l⟩ := B
  induction l generalizing T with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, c⟩ := e
    rw [result_cons, ih]
    cases k <;> cases c <;>
      first | rfl | exact numberNat_setSlot _ _ _ _ _

/-- The slots of a table after the write-back of a buffer: those of its
copies, and those of the table elsewhere. -/
theorem reads_result_slot {B : WriteSet} {T : ObjectTable} (hw : B.WellFormed T) (q : Pool)
    (j : Nat) : (B.result T).slot? q j = (B.slot? q j).or (T.slot? q j) := by
  rw [WriteSet.slot?]
  cases hf : B.find? (.slot q j) with
  | none => exact commit_slot?_of_item (t' := T) (item_result_of_not_mem (find?_eq_none_iff.mp hf))
  | some c =>
    have hi := item_result hw hf
    have hc := fits_of_find? hw hf
    cases c with
    | slot x => exact item_slot_iff.mp hi
    | none =>
      have hT : T.slot? q j = none := Option.isNone_iff_eq_none.mp hc
      exact commit_slot?_of_item (t' := T) (hi.trans (by rw [ObjectTable.item, hT]))
    | counts _ => exact Bool.noConfusion hc
    | record _ => exact Bool.noConfusion hc

/-- `reads::object` on what the table gives agrees with the resolution in the
table that the write-back would leave. The premise is `Run.repr`. -/
@[step] theorem object_spec {T : capabilities.Tables} {t : objects.ObjectTable} {s : State}
    {x : core.result.Result objects.Slot objects.ObjectError} {k : objects.ObjectKind}
    (h : ∃ B, StateRepr T t ws B s)
    (hx : Agrees (slotOf · = ·) Objects.errorOf x
      ((tableOf t).resolve (refOf o) (objectKind (kindOf k)))) :
    capabilities.reads.object x ws o k ⦃ y => Agrees (slotOf · = ·) Objects.errorOf y
      (s.objects.resolve (refOf o) (objectKind (kindOf k))) ⦄ := by
  obtain ⟨B, h⟩ := h
  refine spec_of_eq (object_eq ws o x k) ?_
  have hr {e} (he : Agrees (slotOf · = ·) Objects.errorOf x (.error e)) :
      poolRefused x = (e == .wrongPool) := by
    cases x with
    | Ok a => exact he.elim
    | Err a => exact congrArg (· == Krepi.Spec.Objects.ObjectError.wrongPool) he
  rw [objectIn]
  by_cases hvm : kindOf k = .vmRegion
  · have hk : (objectKind (kindOf k)).pool? = none := by rw [hvm]; rfl
    rw [ObjectTable.resolve, hk] at hx ⊢
    rw [hr hx]; exact hx
  have hn := reads_result_number B (tableOf t) (poolOf (poolIn k))
  have hs := reads_result_slot h.buffer_shaped (poolOf (poolIn k)) o.slot.val
  rw [h.objects_eq] at hn hs
  rw [writeSetRepr_slot? h.buffer_eq] at hs
  simp only [ObjectTable.resolve, pool?_objectKind hvm, hn, hs, refOf_slot_toNat] at hx ⊢
  cases heldSlot ws (poolIn k) o.slot.val with
  | none =>
    simp only [ite_self, Option.map_none, Option.none_or]
    exact hx
  | some c =>
    by_cases hp : (tableOf t).numberNat (poolOf (poolIn k)) ≠ (refOf o).pool.toNat
    · rw [ite_eq_left hp] at hx ⊢
      rw [hr hx]; exact hx
    · rw [ite_eq_right hp] at hx ⊢
      have hf : poolRefused x = false := by
        cases x with
        | Ok a => rfl
        | Err a =>
          revert hx
          cases (tableOf t).slot? (poolOf (poolIn k)) o.slot.val with
          | none => exact fun hx => hr hx
          | some b =>
            show Agrees _ _ _ (if b.liveAt (refOf o).generation then _ else _) → _
            cases b.liveAt (refOf o).generation
            · exact fun hx => hr hx
            · exact fun hx => False.elim hx
      by_cases hl : (slotOf c).liveAt (word64 o.generation) = true <;>
        simp only [hf, hl, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some_or,
          refOf_generation] <;> exact rfl

end Krepi.Proofs.Capabilities.Refinement
