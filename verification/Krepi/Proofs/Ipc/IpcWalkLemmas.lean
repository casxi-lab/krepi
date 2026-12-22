module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: the walk along the call edges

A step of the walk as a proposition (`walkStep_eq_some`); the walk that
ends within `n` steps ends within more (`walkEnds_succ`, `walkEnds_mono_le`);
and a state whose steps are those of another or none, as after the end of
calls, keeps every walk that ends (`walkEnds_mono`) and so `State.Acyclic`
(`acyclic_mono`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcWalkLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)

/-- A step of the walk: from a live thread with a live call, to the bound
thread of the endpoint of its wait. -/
theorem walkStep_eq_some {s : State} {t t' : ObjectRef} :
    s.walkStep t = some t' ↔ s.liveThread t = true ∧ (s.replyAt t.slot.toNat).call ≠ .none ∧
      (s.endpointAt (s.waitAt t.slot.toNat).source.slot.toNat).bound = t' := by
  unfold State.walkStep State.edge? State.callEndpoint?
  by_cases hl : s.liveThread t = true <;>
    by_cases hc : (s.replyAt t.slot.toNat).call = .none <;> simp [hl, hc]

/-- No step from a thread that is not live or has no live call. -/
theorem walkStep_eq_none {s : State} {t : ObjectRef} :
    s.walkStep t = none ↔ s.liveThread t = true → (s.replyAt t.slot.toNat).call = .none := by
  unfold State.walkStep State.edge? State.callEndpoint?
  by_cases hl : s.liveThread t = true <;>
    by_cases hc : (s.replyAt t.slot.toNat).call = .none <;> simp [hl, hc]

/-- A walk that ends within `n` steps ends within `n + 1`. -/
theorem walkEnds_succ {s : State} : ∀ {n : Nat} {t : ObjectRef}, s.walkEnds n t = true →
    s.walkEnds (n + 1) t = true := by
  intro n
  induction n with
  | zero =>
    intro t h
    simp only [State.walkEnds, Option.isNone_iff_eq_none] at h ⊢
    simp [h]
  | succ n ih =>
    intro t h
    simp only [State.walkEnds] at h ⊢
    cases hs : s.walkStep t with
    | none => rfl
    | some t' => rw [hs] at h; exact ih h

/-- A walk that ends within `n` steps ends within any more. -/
theorem walkEnds_mono_le {s : State} {n m : Nat} {t : ObjectRef} (hnm : n ≤ m)
    (h : s.walkEnds n t = true) : s.walkEnds m t = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact walkEnds_succ ih

/-- A state whose every step is a step of `s` or none keeps every walk of `s`
that ends. -/
theorem walkEnds_mono {s s' : State} (hm : ∀ t, s'.walkStep t = none ∨ s'.walkStep t = s.walkStep t) :
    ∀ {n : Nat} {t : ObjectRef}, s.walkEnds n t = true → s'.walkEnds n t = true := by
  intro n
  induction n with
  | zero =>
    intro t h
    simp only [State.walkEnds, Option.isNone_iff_eq_none] at h ⊢
    rcases hm t with h' | h' <;> simp [h', h]
  | succ n ih =>
    intro t h
    simp only [State.walkEnds] at h ⊢
    rcases hm t with h' | h'
    · rw [h']
    · rw [h']
      cases hs : s.walkStep t with
      | none => rfl
      | some t' => rw [hs] at h; exact ih h

/-- A state with the same thread references and capacity, whose every step
is a step of `s` or none, keeps `State.Acyclic`. -/
theorem acyclic_mono {s s' : State} (hc : s'.threadCapacity = s.threadCapacity)
    (hr : s'.threadRef = s.threadRef)
    (hm : ∀ t, s'.walkStep t = none ∨ s'.walkStep t = s.walkStep t) (ha : s.Acyclic) :
    s'.Acyclic := by
  intro i hi
  rw [hc, hr]
  exact walkEnds_mono hm (ha i (hc ▸ hi))

end Krepi.Proofs.Ipc.IpcWalkLemmas
