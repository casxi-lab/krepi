module

public import Krepi.SpecProperties.Lifecycle.Invariants
import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
import Krepi.Proofs.Lifecycle.BootLemmas
import Krepi.Proofs.Lifecycle.DestroyLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.OtherLemmas
import Krepi.Proofs.Lifecycle.ReleaseLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants along a run

`reachable_holds` puts together that the first states have the twelve invariants, that each of the
eight entries keeps them from a state that satisfies `State.PartsHold`, and that a step of another
component that meets the requirements keeps them.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReachableLemmas

open Krepi.Spec.Lifecycle
open Krepi.SpecProperties.Lifecycle

/-- **The twelve invariants hold in every state that a run reaches**, as `State.Reachable` says
it. -/
theorem reachable_holds : ReachableHolds := by
  intro s h
  induction h with
  | boot h => exact BootLemmas.boot_holds h
  | @entry _ _ e _ hp h ih =>
    cases e with
    | init => exact InitLemmas.init_holds ih h
    | exit => exact (LeaveLemmas.self_holds ih (.inl h)).2 hp
    | fault => exact (LeaveLemmas.self_holds ih (.inr h)).2 hp
    | kill => exact (DestroyLemmas.kill_holds ih h).2 hp
    | destroyStep => exact (DestroyLemmas.destroyStep_holds ih h).2 hp
    | acknowledge => exact AcknowledgeLemmas.acknowledge_holds ih h
    | reap => exact ReleaseLemmas.reap_holds ih h
    | watch => exact (LeaveLemmas.watch_holds ih h).2 hp
  | other _ _ h ih => exact OtherLemmas.other_holds ih h

end Krepi.Proofs.Lifecycle.ReachableLemmas
