module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
public import Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-!
# Capabilities: `Tables::close`

`close` resolves its handle to a usable entry of the table of the caller
(`resolveHandle_ok`, `target_ok`, `close_ok`) and deletes it. It keeps the state
well-formed (`close_wellFormed`) and every functional invariant
(`close_holds`), on a call with its arguments and in the shapes of
`State.Step`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CloseLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-- A usable entry in the view of a process is its entry, at its epoch. -/
theorem view_usable {s : State} {caller : ObjectRef} {i : Nat}
    (h : (s.view caller i).state = .usable) :
    s.entry? caller.slot.toNat i = some (s.view caller i) ∧
      (s.view caller i).epoch = caller.generation := by
  unfold State.view at h ⊢
  cases hx : s.entry? caller.slot.toNat i with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      exact ⟨rfl, by simpa using he⟩
    · cases h

/-- A handle that resolves names a usable entry of the table of the caller, at its
epoch and the generation of the handle, with the rights asked and no move, whose
object resolves when checked and which is unmarked unless continued. -/
theorem resolveHandle_ok {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks} {i : Nat}
    {e : Entry} (h : s.resolveHandle caller hd c = .ok (i, e)) :
    i = Handle.slot hd ∧ i < s.slots ∧ s.entry? caller.slot.toNat i = some e ∧
      e.epoch = caller.generation ∧ e.state = .usable ∧
      e.generation.toNat = Handle.generation hd ∧ Rights.holds e.rights.toNat c.rights = true ∧
      e.moving.isNone = true ∧
      (c.object = true → ∃ sl, s.objects.resolve e.object (objectKind e.kind) = .ok sl) ∧
      (c.continuing = false → e.revocation = .clear) := by
  unfold State.resolveHandle at h
  extract_lets i' e' j7 j6 j5 j4 j3 j2 j1 j0 at h
  split at h
  · exact absurd h (cap_throw_bind_ne _ _ _)
  rename_i h1
  simp only [j0] at h
  split at h
  · exact absurd h (cap_throw_bind_ne _ _ _)
  rename_i h2
  simp only [j1] at h
  split at h
  · exact absurd h (cap_throw_bind_ne _ _ _)
  rename_i h3
  simp only [j2] at h
  split at h
  · exact absurd h (cap_throw_bind_ne _ _ _)
  have h4 : (c.object = true → ∃ sl, s.objects.resolve e'.object (objectKind e'.kind) = .ok sl) ∧
      j4 () = .ok (i, e) := by
    simp only [j3] at h
    split at h
    · split at h
      · exact ⟨fun _ => ⟨_, by assumption⟩, h⟩
      · exact absurd h (cap_throw_bind_ne _ _ _)
    · exact ⟨fun _ => by contradiction, h⟩
  obtain ⟨ho, h4⟩ := h4
  simp only [j4] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  rename_i h5
  simp only [j5] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  rename_i h6
  simp only [j6] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  rename_i h7
  simp only [j7, cap_pure_ok, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  have hs : e'.state = .usable := by simpa using h2
  obtain ⟨hv, hep⟩ := view_usable (s := s) (caller := caller) (i := i') hs
  refine ⟨rfl, by simpa using h1, hv, hep, hs, by simpa using h3, by simpa using h5,
    by simpa using h7, ho, fun hc => ?_⟩
  cases hr : e'.revocation
  · rfl
  · simp [hr, hc] at h6

/-- The target of a resolved handle: live, the usable entry that the caller views, without a move. -/
theorem target_ok {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks} {i : Nat} {e : Entry}
    (hw : s.WellFormed)
    (h : s.resolveHandle caller hd c = .ok (i, e)) :
    i = Handle.slot hd ∧ s.live (refAt caller i e.generation) = true ∧
      s.entryOf (refAt caller i e.generation) = e ∧ s.view caller i = e ∧ e.state = .usable ∧
      e.moving.isNone = true ∧ (refAt caller i e.generation).slot.toNat = i := by
  obtain ⟨hi0, hi, he, hep, hu, -, -, hm, -⟩ := resolveHandle_ok h
  have hs : (refAt caller i e.generation).slot.toNat = i := toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw))
  have hd : s.deref? (refAt caller i e.generation) = some e := by rw [deref?_eq, hs]; exact he
  have hg := (PlaceLemmas.shaped_generation (hw.2.2.2.2 _ (mk_mem_cells.2 he))).1
  refine ⟨hi0, live_iff.2 ⟨?_, e, hd, by unfold Entry.filled; rw [hu], hep, rfl⟩,
    by rw [entryOf_eq, hd]; rfl, by simp [State.view, he, hep], hu, hm, hs⟩
  simp only [refAt, EntryRef.isNone, beq_eq_false_iff_ne, ne_eq]
  intro h0; rw [h0] at hg; simp at hg

theorem close_ok {s s' : State} {caller : ObjectRef} {hd : UInt64}
    (h : s.close caller hd = .ok s') :
    ∃ i e, s.resolveHandle caller hd .close = .ok (i, e) ∧ s.remove caller.slot.toNat i = .ok s' := by
  unfold State.close at h
  rw [cap_bind_ok] at h
  obtain ⟨⟨i, e⟩, h1, h2⟩ := h
  exact ⟨i, e, h1, h2⟩

/-- A call of `close` keeps the state well-formed. -/
theorem closeCall_wellFormed {s s' : State} {caller : ObjectRef} {hd : UInt64}
    (hw : s.WellFormed) (h : s.close caller hd = .ok s') : s'.WellFormed := by
  obtain ⟨_, _, -, h2⟩ := close_ok h
  exact remove_wellFormed hw h2

/-- A call of `close` keeps every functional invariant. -/
theorem closeCall_holds {s s' : State} {caller : ObjectRef} {hd : UInt64}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.close caller hd = .ok s') : s'.Holds := by
  obtain ⟨_, _, -, h2⟩ := close_ok h
  exact remove_holds hw hh h2

/-- `close` keeps the state well-formed (the shape of `CloseWellFormed`). -/
theorem close_wellFormed {s s' : State} (hw : s.WellFormed) (h : State.Step .close s s') :
    s'.WellFormed := by
  obtain ⟨_, _, -, hc⟩ := h
  exact closeCall_wellFormed hw hc

/-- `close` keeps every functional invariant (the shape of the eleven
`Close…` statements). -/
theorem close_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .close s s') : s'.Holds := by
  obtain ⟨_, _, -, hc⟩ := h
  exact closeCall_holds hw hh hc

end Krepi.Proofs.Capabilities.CloseLemmas
