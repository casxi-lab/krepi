module

public import Krepi.Proofs.Waits.Refinement.ShowsLemmas
public import Krepi.Proofs.Waits.Refinement.BesideLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what an entry has written

`Wrote` is the conclusion of the statements of the write entries. `wrote_of_shows` puts it
together from its two halves: the view that the copies read after the entry stands for the state
that the entry leaves (`Shows`), and the copies are beside the buffer in which the keys are staged
(`Beside`). `beside_staged` and `staged_held` give the copies and the keys with which the writes of
an entry begin, and `Wrote.refl` is an entry that writes nothing.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (Key ObjectTable WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (tableOf)
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ShowsLemmas

variable {w : waits.Waits} {wc wc' : waits.WaitCopies} {t : objects.ObjectTable}
  {ws ws' : objects.WriteSet} {B : WriteSet} {s s' : State} {A : ObjectTable}
  {ks keys : List Krepi.Spec.Objects.Key} {V' : View}

/-- An entry that writes nothing. -/
theorem Wrote.refl (h : StateRepr w wc t ws B s) : Wrote w wc wc t ws ws s s [] :=
  ⟨⟨B, h⟩, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩, fun _ _ h => h,
    fun _ => (or_iff_left List.not_mem_nil).symm⟩

/-- The copies that an entry finds, beside the buffer in which its keys are staged. -/
theorem beside_staged (h : StateRepr w wc t ws B s) (hs : Staged ws ws' B A ks) :
    Beside w (stageEach B A ks) (wc.changed = true) wc (viewOf w wc) :=
  ⟨.of_staged h.shaped h.staged h.buffer_eq hs, rfl⟩

/-- With room for the keys the buffer holds each once they are staged. -/
theorem staged_held (hR : Room B ks 0) : ∀ k ∈ ks, k ∈ (stageEach B A ks).keys := fun k hk =>
  ((Room.staged (T := A) (ks' := []) (by rw [List.append_nil]; exact hR)).2 k).2 (.inr hk)

/-- An entry has written the keys `keys` when it has staged them, in whatever order and number, and
its copies are beside the buffer and read a view that stands for the state after it. -/
theorem wrote_of_shows (h₀ : StateRepr w wc t ws B s)
    (h : Shows s.table (viewOf w wc) V' s') (hs : Staged ws ws' B (tableOf t) ks)
    (hb : Beside w (stageEach B (tableOf t) ks) (wc.changed = true) wc' V')
    (hR : Room B keys 0) (hk : ∀ k, k ∈ ks ↔ k ∈ keys) : Wrote w wc wc' t ws ws' s s' keys := by
  obtain ⟨hc, rfl⟩ := hb
  have h' : Shows s'.table (viewOf w wc) (viewOf w wc') s' := by rw [h.table]; exact h
  refine ⟨⟨stageEach B (tableOf t) ks, ?_⟩,
    fun i => ⟨(h.wait i).kept, (h.set i).kept, (h.notice i).kept⟩,
    kept_of_staged h₀.buffer_eq hs, stages_of_staged h₀.buffer_eq hR hs hk⟩
  exact {
    buffer_eq := hs.1
    buffer_shaped := stageEach_wellFormed h₀.buffer_shaped ks
    objects_eq := (stageEach_result _ _ ks).trans (h₀.objects_eq.trans h.table.symm)
    threads_le := h'.threads_le
    threads_len := h'.threads_len
    notifications_le := h'.notices_le
    notifications_len := h'.notices_len
    wait_eq := fun i => (h'.wait i).eq
    entries_packed := fun i => (h'.wait i).packed
    registrations_eq := fun i => (h'.set i).eq
    notification_eq := fun i => (h'.notice i).eq
    deadlines_eq := h'.deadlines
    shaped := hc.shaped
    staged := hc.staged
    ends_staged := fun e => (hc.ends e).elim (fun h => stageEach_sub (h₀.ends_staged h)) id
    stale_sets := fun i => (h'.set i).stale }

end Krepi.Proofs.Waits.Refinement.ShowsLemmas
