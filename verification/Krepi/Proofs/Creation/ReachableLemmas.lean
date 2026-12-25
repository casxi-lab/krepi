module

public import Krepi.SpecProperties.Creation.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.BootLemmas
import Krepi.Proofs.Creation.CommitLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.InitLemmas
import Krepi.Proofs.Creation.OtherLemmas
import Krepi.Proofs.Creation.StagingLemmas

/-!
# Creation: the invariants of the reachable states

`firstCaps_holds` gives those of the layer of the first capabilities: its four transactions and
every other transition keep them. `reachable_holds` gives those of the component. Each of the nine
entries keeps the eight invariants (`step_holds`), and its projection to the layer is one step of a
transaction, or none (`layer_step`), so a reachable state of the component has a reachable one of
the layer, whose invariants the entries need.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.ReachableLemmas

open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.BootLemmas Krepi.Proofs.Creation.CommitLemmas
open Krepi.Proofs.Creation.CommitStateLemmas Krepi.Proofs.Creation.CreateLemmas
open Krepi.Proofs.Creation.StagingLemmas

/-- The invariants of the layer of the first capabilities hold on its reachable states. -/
theorem firstCaps_holds {c : Composed} (h : FirstCaps.Reachable c) : FirstCaps.Holds c :=
  OtherLemmas.reachable_holds (fun _ _ => BootLayerLemmas.bootRoot_keeps)
    (fun _ _ => CreateLayerLemmas.createEndpoint_step)
    (fun _ _ => CreateLayerLemmas.createNotification_step)
    (fun _ _ => SpawnLemmas.spawnCommit_step) h

variable {s s' : State}

private theorem map_ok {α β ε : Type} {x : Except ε (α × β)} {a : α}
    (h : x.map (·.1) = .ok a) : ∃ b, x = .ok (a, b) := by
  cases x with
  | error e => cases h
  | ok p => cases h; exact ⟨p.2, rfl⟩

/-- An entry is one step of the layer of the first capabilities, or leaves its state as it was. -/
theorem layer_step {e : EntryPoint} (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (h : StepBy e s s') :
    s'.core.caps = s.core.caps ∨ ∃ tr, FirstCaps.StepBy tr s.core.caps s'.core.caps := by
  by_cases he : e ∈ [EntryPoint.spawnBegin, .spawnSegment, .spawnGrant, .spawnAbort, .acknowledge]
  · exact .inl (layers_same he h).1
  obtain ⟨c, rfl, h⟩ := h
  cases c <;> simp only [Call.entry, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self,
    or_false, or_true, not_true, not_false_eq_true] at he <;> obtain ⟨r, h⟩ := map_ok h
  · exact .inr ⟨_, _, rfl, (createEndpoint_projects _ _ _ _ _ _ _ hf hs h).2⟩
  · exact .inr ⟨_, _, rfl, (createNotification_projects _ _ _ _ _ _ hf hs h).2⟩
  · have hp := (spawnCommit_projects _ _ _ _ _ _ _ _ hf hs h).2
    obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.1 hp
    exact .inr ⟨_, _, rfl, ht⟩
  · exact .inr ⟨_, _, rfl, (bootRoot_projects _ _ _ _ _ _ hf hs h).2.2⟩

/-- Each of the nine entries keeps the eight invariants. -/
theorem step_holds {e : EntryPoint} (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (h : StepBy e s s') : s'.Holds := by
  cases e
  · exact createEndpoint_holds hf hs h
  · exact createNotification_holds hf hs h
  · exact spawnBegin_holds hs h
  · exact spawnSegment_holds hs h
  · exact spawnGrant_holds hs h
  · exact spawnCommit_holds hf hs h
  · exact spawnAbort_holds hs h
  · exact acknowledge_holds hs h
  · exact bootRoot_holds hf hs h

/-- The invariants hold on every reachable state, and its layer of the first capabilities is
reachable. -/
theorem reachable_holds (h : Reachable s) : FirstCaps.Reachable s.core.caps ∧ s.Holds := by
  induction h with
  | init h =>
    refine ⟨?_, InitLemmas.initial_holds h⟩
    obtain ⟨ht, hs, -⟩ := h
    exact .init ht hs
  | step _ h ih =>
    have hf := firstCaps_holds ih.1
    refine ⟨?_, step_holds hf ih.2 h⟩
    rcases layer_step hf ih.2 h with e | ⟨tr, e⟩
    · rw [e]; exact ih.1
    · exact .step ih.1 e

end Krepi.Proofs.Creation.ReachableLemmas
