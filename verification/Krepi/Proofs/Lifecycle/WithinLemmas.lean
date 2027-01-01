module

public import Krepi.Proofs.Lifecycle.DestroyLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.ReapStatementLemmas
import Krepi.Proofs.Lifecycle.WritesAcknowledgeLemmas
import Krepi.Proofs.Lifecycle.WritesDrainLemmas
import Krepi.Proofs.Lifecycle.WritesLeaveLemmas
import Krepi.Proofs.Lifecycle.WritesTableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what the entries write

`writes_within` is the whole of `Krepi.SpecProperties.Lifecycle.WritesWithin`, put together from
the clauses that the modules about the entries and the phases prove. `Worked.within` is its part
about a step on one process of a destruction.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WithinLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.ReapLemmas
open Krepi.Proofs.Lifecycle.DestroyLemmas

variable {s s' : State} {w : Nat} {p : ObjectRef} {now : UInt64} {x : Step}

/-- **A step on one process of a destruction writes within `stepWithin`.** -/
theorem Worked.within (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process w = true)
    (h : Worked s s' w now x) : stepWithin s s' w := by
  cases h with
  | leave ha _ h => exact WritesLeaveLemmas.leave_within hs hp ho ha h
  | @advance t q _ hq h =>
    have early := fun h4 => WritesDrainLemmas.drain_within hs hp ho hq h4 h
    have late := fun h6 => WritesDrainLemmas.late_within hs hp ho hq h6 h
    cases q with
    | devices | endpoints _ | bindings _ | notifications _ =>
      exact early (by simp [Progress.stage])
    | table _ => exact WritesTableLemmas.table_within hs hp ho hq h
    | asid _ | tables _ | frames | release | children => exact late (by simp [Progress.stage])
  | @release t u o hd R =>
    have hg : (s.recordAt w).stage = 11 := by rw [Record.stage, hd]
    refine ⟨⟨by rw [R.state], by rw [R.state]⟩, ?_⟩
    rw [ite_eq_left hg]
    intro y hy
    obtain rfl := Option.some.inj (R.found.thread.symm.trans hy)
    exact ReapStatementLemmas.slotsReaped_of_reaped hs R

/-- The end of a process by its own thread, which runs, writes within `stepWithin`. -/
private theorem self_within (hs : s.Holds) (hp : s.PartsHold) {c : Cause}
    (ha : s.alive p = true) (hr : isTheRoot s p = false)
    (h : s.endSelf p c now false = .ok (s', x)) : stepWithin s s' p.slot.toNat := by
  rw [isTheRoot_eq] at hr
  rcases LeaveLemmas.endSelf_ok h with ⟨e | e, -⟩ | ⟨-, -, h⟩
  · exact absurd (hr.symm.trans e) (by decide)
  · exact absurd (e.symm.trans ha) (by decide)
  · simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at ha
    exact WritesLeaveLemmas.leave_within hs hp (processRef_of_live ha.1).2.2 ha.2 h

/-- **Every entry writes within its fields** (`WritesWithin`). -/
theorem writes_within : WritesWithin := by
  refine fun s hs => ⟨fun p o => InitLemmas.init_writes hs p o, fun hp => fun y s' hy h => ?_,
    fun t s' x h => WritesAcknowledgeLemmas.acknowledge_within hs h,
    fun c h now s' hc e => ReapStatementLemmas.reap_writes hs hc.1 e,
    fun c h g bits s' _ e ha => WritesLeaveLemmas.watch_registers hs e ha⟩
  cases y with
  | init _ _ _ | acknowledge _ | reap _ _ _ => exact trivial
  | exit c code now =>
    intro hr
    have h : (s.exit c code now false).map (·.1) = .ok s' := h
    unfold State.exit at h
    split at h
    · cases h
    · obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
      exact self_within hs hp hy.1.1 hr h'
  | fault q r now =>
    intro hr
    obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
    exact self_within hs hp hy.1.1 hr h'
  | kill c hd now =>
    obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
    change if isTheRoot s (objectOf s c.process hd) = true ∨ _ then _ else _
    rw [isTheRoot_eq]
    rcases kill_worked hs hy.2 h' rfl with ⟨e, rfl⟩ | ⟨⟨e, e'⟩, ho, -, W⟩
    · rw [ite_eq_left e]
    · rw [ite_eq_right (not_or.2 ⟨Bool.eq_false_iff.1 e, e'⟩)]
      exact Worked.within hs hp ho W
  | destroyStep q now =>
    obtain ⟨⟨_, x⟩, h', rfl⟩ := ipc_map_ok.1 h
    obtain ⟨ho, -, W⟩ := destroyStep_worked hs hy h'
    exact Worked.within hs hp ho W
  | watch c hd hn bits => exact fun ha => WritesLeaveLemmas.watch_signals hs hp h ha

end Krepi.Proofs.Lifecycle.WithinLemmas
