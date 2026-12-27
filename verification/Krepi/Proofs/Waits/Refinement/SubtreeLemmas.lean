module

public import Krepi.Proofs.Waits.Refinement.CapsReadsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the subtree of a revocation

`reads::holds`, `reads::in_subtree` and `Tables::in_subtree`: whether a live entry has a reference
among those of its path. `reads_in_subtree_eq` is the equation for any storage and any two
references, on the words that the read finds; `tables_in_subtree_eq` gives the value in the state
for which the storage stands. An empty target is in no path, although the empty references behind
the path of an entry are equal to it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Waits Krepi.Statements.Waits.Caps
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Waits.Refinement.CapsLemmas

/-- `reads::holds` from the position `i` on: whether the rest of the path has the reference. -/
theorem holds_loop_eq (path : Array capabilities.EntryRef 16#usize) (r : capabilities.EntryRef)
    (i : Usize) : capabilities.reads.holds_loop path r i =
      ok (((path.val.drop i.val).map entryRefOf).contains (entryRefOf r)) := by
  rw [List.contains_eq_any_beq, List.any_map]
  refine path_any path (fun q => entryRefOf r == entryRefOf q) (fun i q hq => ?_) i
  by_cases hi : i.val < 16
  · simp only [capabilities.reads.holds_loop.body, reads_max_depth, hi, hq hi, same_reference_eq,
      bind_ok, ↓reduceIte, Bool.beq_comm (a := entryRefOf q)]
  · simp only [capabilities.reads.holds_loop.body, reads_max_depth, hi, ↓reduceIte]

theorem reads_holds_eq (path : Array capabilities.EntryRef 16#usize) (r : capabilities.EntryRef) :
    capabilities.reads.holds path r =
      ok ((path.val.map entryRefOf).contains (entryRefOf r)) :=
  holds_loop_eq path r 0#usize

/-- The empty references behind a path do not count for a reference that is not empty. -/
theorem contains_pad16 {l : List EntryRef} {r : EntryRef} (h : r.isNone = false) :
    (pad16 l).contains r = l.contains r := by
  have hr : r ≠ .none := fun e => by rw [e] at h; exact absurd h (by decide)
  rw [pad16, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_append]
  exact ⟨fun h => h.resolve_right fun h => hr (List.eq_of_mem_replicate h), .inl⟩

section Subtree

variable (hU : Usize64) (g e : capabilities.EntryRef)
include hU

/-- `reads::in_subtree` on any storage: the storage has words at the place of the entry `e`, the
target `g` is not empty, the words are those of the live entry `e`, and their path has `g`. -/
theorem reads_in_subtree_eq (st : capabilities.reads.Stored) :
    capabilities.reads.in_subtree st g e =
      ok ((tableEntry st e.process.val e.slot.val).any fun x => !(entryRefOf g).isNone &&
        ((!(entryRefOf e).isNone && (some (standingIn x)).any fun y =>
          stateFilled (entryStateOf y.state) && word64 y.epoch == (entryRefOf e).epoch &&
            word64 y.generation == (entryRefOf e).generation) &&
          ((pathAt x.words).val.map entryRefOf).contains (entryRefOf g))) := by
  have hi := index_of_cases hU st e.process (UScalar.cast .U32 e.slot)
  rw [U16.cast_U32_val_eq] at hi
  unfold capabilities.reads.in_subtree
  rw [lift, bind_ok]
  rcases hi with ⟨h, hx⟩ | ⟨a, x, h, -, ha, hx⟩
  · rw [h, hx, bind_ok]; rfl
  · simp only [h, hx, ha, bind_ok, is_none_eq, standing_eq, is_live_eq, path_of_eq,
      reads_holds_eq, ite_ok_false, ite_false_ok, Bool.decide_eq_true, Option.any_some]

/-- `Tables::in_subtree` for a storage that stands for `s`: `e` is live, and the reference `g`,
which is not empty, is in the path of its entry. -/
theorem tables_in_subtree_eq {T : capabilities.Tables} {t : objects.ObjectTable} {s : State}
    (h : Caps.Stored T t s) : capabilities.Tables.in_subtree T t g e =
      ok (!(entryRefOf g).isNone && (s.live (entryRefOf e) &&
        (s.deref? (entryRefOf e)).any (·.path.contains (entryRefOf g)))) := by
  have hn := (tableReads_of_stored h).named e
  have hl := (reads_tests e hn).1
  unfold capabilities.Tables.in_subtree
  rw [entries_eq, bind_ok, stored_eq, bind_ok, reads_in_subtree_eq hU]
  generalize tableEntry _ _ _ = y at hn hl
  cases y with
  | none => simp only [reads_none hn, Option.any_none, Bool.and_false]
  | some x =>
    obtain ⟨E, hE, hr⟩ := reads_some hn
    rw [Option.map_some, is_live_eq, ok.injEq] at hl
    rw [Option.any_some, hl, hE, Option.any_some, pathAt_repr hr]
    cases hg : (entryRefOf g).isNone with
    | true => rfl
    | false => rw [contains_pad16 hg]

end Subtree

end Krepi.Proofs.Waits.Refinement.CapsLemmas
