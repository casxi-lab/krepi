module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
public import Krepi.Proofs.Waits.WaitResultLemmas

/-!
# Waits: the pauses are named

The property `PausesNamed`, one theorem for each of its parts and then the
whole, `pausesNamed`:

- `revoked_none`, `revoked_some`: what the scan of a revocation finds, and the
  completion of the wait that it names;
- `step_pause`: the entries that set and end a pause;
- `unpause_named`, `cancel_leaves`: the ends of a pause.

The scan reads the entries through which a wait goes (`mem_waitEntries`) in
their order (`waitEntries_eq`). Only `step_pause` and `cancel_leaves` have the
functional invariants as a premise.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitPauseLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitEntryLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas Krepi.Proofs.Waits.WaitEndLemmas
open Krepi.Proofs.Waits.WaitStepLemmas Krepi.Proofs.Waits.WaitResultLemmas

variable {s s' : State} {t : ObjectRef} {target x : EntryRef}

/-! ## The scan -/

/-- The entries of a pending wait are read in the order of the scan. -/
theorem waitEntries_eq {i : Nat} (hk : (s.waitAt i).kind ≠ .none) :
    s.waitEntries i = scanOf s i := by
  cases h : (s.waitAt i).kind
  · exact absurd h hk
  all_goals simp [State.waitEntries, scanOf, positions, h]

/-- A wait goes through exactly the entries that the scan reads. -/
theorem mem_waitEntries {i : Nat} : x ∈ s.waitEntries i ↔ GoesThrough s i x := by
  by_cases hk : (s.waitAt i).kind = .none
  · simp [State.waitEntries, GoesThrough, hk]
  · rw [waitEntries_eq hk, scanOf, List.mem_append]
    simp only [GoesThrough, ne_eq, hk, not_false_eq_true, true_and]
    refine or_congr Iff.rfl ?_
    by_cases hs : (s.waitAt i).kind = .waitSet
    · simp only [hs, ↓reduceIte, true_and, List.mem_filterMap, List.mem_range]
      refine exists_congr fun p => and_congr Iff.rfl ?_
      cases s.registrationAt i p <;> simp
    · simp [hs]

/-- `revoked` of a live thread: the first entry of its wait in the subtree of the
target, with the generation of the wait and the positions of a wait set in the
subtree. -/
theorem revoked_ok {v : Option Revocation} (h : s.revoked t target = .ok v) :
    s.resolveThread t = .ok t.slot.toNat ∧
      v = ((s.waitEntries t.slot.toNat).find? (s.inSubtree target)).map fun e =>
        ⟨(s.waitAt t.slot.toNat).generation, e, if (s.waitAt t.slot.toNat).kind == .waitSet then
          s.positionsWith t.slot.toNat (s.inSubtree target ·.entry) else []⟩ := by
  unfold State.revoked at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  exact ⟨hi, (exc_pure_ok.1 h).symm⟩

/-- `revoked` gives none only when no entry of the pending wait lies in the
subtree of the target. -/
theorem revoked_none (h : s.revoked t target = .ok none) (hx : GoesThrough s t.slot.toNat x) :
    s.inSubtree target x = false := by
  have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (revoked_ok h).2.symm) x
    (mem_waitEntries.2 hx)
  simpa using h1

/-- `revoked` gives the first entry of the scan in the subtree and exactly the
positions of a wait set in it, and a completion with `Revoked` ends the wait
and pauses its thread with that entry. -/
theorem revoked_some {v : Revocation} (h : s.revoked t target = .ok (some v)) :
    GoesThrough s t.slot.toNat v.entry ∧
      (∀ p, p ∈ v.positions ↔ (s.waitAt t.slot.toNat).kind = .waitSet ∧ p < WAIT_SET_SOURCES ∧
        (s.registrationAt t.slot.toNat p).any (s.inSubtree target ·.source.entry) = true) ∧
      (scanOf s t.slot.toNat).find? (s.inSubtree target) = some v.entry ∧
      ∃ s', s.complete t v.generation (.revoked v.entry v.positions) = .ok (s', none) ∧
        (s'.waitAt t.slot.toNat).kind = .none ∧
        (s'.waitAt t.slot.toNat).pause = some v.entry := by
  obtain ⟨hr, hv⟩ := revoked_ok h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv.symm
  have hg := mem_waitEntries.1 (List.mem_of_find?_eq_some hy)
  refine ⟨hg, fun p => ?_, by rw [← waitEntries_eq hg.1]; exact hy, ?_⟩
  · by_cases hk : (s.waitAt t.slot.toNat).kind = .waitSet
    · simp only [hk, beq_self_eq_true, ↓reduceIte, true_and]
      exact List.mem_filter.trans (and_congr mem_positions Iff.rfl)
    · simp [hk]
  · have hc := complete_eq hr (s.waitAt t.slot.toNat).generation (.revoked y
      (if (s.waitAt t.slot.toNat).kind == .waitSet then
        s.positionsWith t.slot.toNat (s.inSubtree target ·.entry) else []))
    rw [ite_eq_left (pending_iff.2 ⟨hg.1, rfl⟩)] at hc
    exact ⟨_, hc, (endWait_core hg.1 _ _ _).kind_self, (endWait_core hg.1 _ _ _).pause_self⟩

/-! ## The entries that set and end a pause -/

/-- A step of any write entry sets a pause only by a completion with `Revoked`
that names its entry, and ends one only by an `unpause` that names it or by a
`cancel` of its thread. -/
theorem step_pause {e : WriteEntry} (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s')
    (t : Nat) (x : EntryRef) :
    ((s.waitAt t).pause = some x → (s'.waitAt t).pause = some x ∨
        ∃ r, r.slot.toNat = t ∧ (s.unpause r x = .ok (s', some r) ∨ s.cancel r = .ok s')) ∧
      ((s.waitAt t).pause ≠ some x → (s'.waitAt t).pause = some x →
        e = .complete ∧
          ∃ r g ps, r.slot.toNat = t ∧ s.complete r g (.revoked x ps) = .ok (s', none)) := by
  rcases step_cases hw hs h with q | ⟨u, r, p, gone, q⟩ | ⟨u, k, src, es, d, ws, ds, q⟩
  · rcases q.pause t with h1 | ⟨-, h1, c, hc, h2⟩
    · rw [h1]; exact ⟨.inl, fun h2 h3 => absurd h3 h2⟩
    · refine ⟨fun h3 => .inr ⟨c, hc, ?_⟩, fun _ h3 => by rw [h1] at h3; cases h3⟩
      rcases h2 with h2 | ⟨y, h4, h2⟩
      · exact .inr h2
      · rw [h3] at h4; cases h4; exact .inl h2
  · by_cases ht : t = u
    · subst ht
      rw [q.unpaused, q.pause]
      exact ⟨(nomatch ·), fun _ h2 => q.paused x h2⟩
    · rw [(q.keeps t ht).2.2.2.2.2.1]; exact ⟨.inl, fun h2 h3 => absurd h3 h2⟩
  · rw [beginStep_pause q.toBeginStep]; exact ⟨.inl, fun h2 h3 => absurd h3 h2⟩

/-- An `unpause` that names the entry of the pause ends it and gives the thread,
and one with any other entry changes nothing and gives none. -/
theorem unpause_named {r : Option ObjectRef} (h : s.unpause t x = .ok (s', r)) :
    ((s.waitAt t.slot.toNat).pause = some x →
        (s'.waitAt t.slot.toNat).pause = none ∧ r = some t) ∧
      ((s.waitAt t.slot.toNat).pause ≠ some x → s' = s ∧ r = none) := by
  obtain ⟨-, ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩⟩ := unpause_ok h
  · refine ⟨fun _ => ⟨?_, rfl⟩, fun hn => absurd hp hn⟩
    rw [waitAt_modifyWait, ite_eq_left ⟨rfl, lt_of_pause (by rw [hp]; exact nofun)⟩]
  · exact ⟨fun h1 => absurd h1 hp, fun _ => ⟨rfl, rfl⟩⟩

/-- A `cancel` leaves its thread no pause and no wait but one of the IPC
component. -/
theorem cancel_leaves (hw : s.WellFormed) (hs : s.Holds) (h : s.cancel t = .ok s') :
    (s'.waitAt t.slot.toNat).pause = none ∧
      (s'.waitAt t.slot.toNat).kind ∈ [WaitKind.none, .call, .receive] :=
  ⟨(cancel_step hw hs h).2.1, (cancel_step hw hs h).2.2.1⟩

/-! ## The property -/

/-- `PausesNamed` holds. -/
theorem pausesNamed : PausesNamed :=
  ⟨fun _ _ _ h _ hx => revoked_none h hx,
    fun _ _ _ _ h => revoked_some h,
    fun _ _ _ hw hs h => step_pause hw hs h,
    fun _ _ _ _ _ h => unpause_named h,
    fun _ _ _ hw hs h => cancel_leaves hw hs h⟩

end Krepi.Proofs.Waits.WaitPauseLemmas
