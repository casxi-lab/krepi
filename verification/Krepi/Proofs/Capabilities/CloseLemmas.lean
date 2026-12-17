module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
public import Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-!
# Capabilities: `Tables::close`

`close` resolves its handle to a usable entry of the table of the caller
(`resolveHandle_ok`, `close_ok`) and deletes it. It keeps the state
well-formed (`close_wellFormed`) and every functional invariant
(`close_holds`), in the shapes of `State.Step`; on a call with its arguments,
it removes one filled entry from the table of the caller
(`closeCall_filledIn`) and changes the object table as the deletion does
(`closeCall_objects`).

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
epoch and the generation of the handle, with the rights asked and no move. -/
theorem resolveHandle_ok {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks} {i : Nat}
    {e : Entry} (h : s.resolveHandle caller hd c = .ok (i, e)) :
    i = Handle.slot hd ∧ i < s.slots ∧ s.entry? caller.slot.toNat i = some e ∧
      e.epoch = caller.generation ∧ e.state = .usable ∧
      e.generation.toNat = Handle.generation hd ∧ Rights.holds e.rights.toNat c.rights = true ∧
      e.moving.isNone = true := by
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
  have h4 : j4 () = .ok (i, e) := by
    simp only [j3] at h
    split at h
    · split at h
      · exact h
      · exact absurd h (cap_throw_bind_ne _ _ _)
    · exact h
  simp only [j4] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  rename_i h5
  simp only [j5] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  simp only [j6] at h4
  split at h4
  · exact absurd h4 (cap_throw_bind_ne _ _ _)
  rename_i h7
  simp only [j7, cap_pure_ok, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  have hs : e'.state = .usable := by simpa using h2
  obtain ⟨hv, hep⟩ := view_usable (s := s) (caller := caller) (i := i') hs
  refine ⟨rfl, by simpa using h1, hv, hep, hs, by simpa using h3, by simpa using h5,
    by simpa using h7⟩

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

/-- A call of `close` removes one filled entry from the table of the caller. -/
theorem closeCall_filledIn {s s' : State} {caller : ObjectRef} {hd : UInt64}
    (hw : s.WellFormed) (h : s.close caller hd = .ok s') (q : Nat) :
    s'.filledIn q + (if q = caller.slot.toNat then 1 else 0) = s.filledIn q := by
  obtain ⟨i, e, h1, h2⟩ := close_ok h
  obtain ⟨-, -, he, -, hs, -⟩ := resolveHandle_ok h1
  have := remove_filledIn hw h2 q
  have hf : e.filled = true := by simp [Entry.filled, hs]
  rw [he] at this
  simpa [hf] using this

/-- A call of `close` changes the object table as the deletion of the entry of its
handle: the credit of one capability slot, then `dropCount`. -/
theorem closeCall_objects {s s' : State} {caller : ObjectRef} {hd : UInt64}
    (h : s.close caller hd = .ok s') :
    ∃ i e, s.entry? caller.slot.toNat i = some e ∧ e.state = .usable ∧ ∃ sl r',
      s.objects.slot? .process caller.slot.toNat = some sl ∧
      sl.record.credit .capabilitySlots 1 .ordinary = .ok r' ∧ ∃ t : State,
        t.objects = s.objects.setSlot .process caller.slot.toNat { sl with record := r' } ∧
        t.counts = s.counts ∧ t.dropCount e = .ok s' := by
  obtain ⟨i, e, h1, h2⟩ := close_ok h
  obtain ⟨-, -, he, -, hs, -⟩ := resolveHandle_ok h1
  rcases remove_objects h2 with ⟨-, hn⟩ | ⟨e', he', -, rest⟩
  · rw [he] at hn; simp [Entry.filled, hs] at hn
  · rw [he] at he'; cases he'
    exact ⟨i, e, he, hs, rest⟩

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
