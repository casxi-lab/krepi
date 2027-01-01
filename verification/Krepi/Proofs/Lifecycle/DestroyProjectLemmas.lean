module

public import Krepi.Proofs.Lifecycle.DestroyLemmas
public import Krepi.SpecProperties.Lifecycle.Align
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Lifecycle.DrainLemmas
import Krepi.Proofs.Lifecycle.FadesLemmas
import Krepi.Proofs.Lifecycle.KernelLemmas
import Krepi.Proofs.Lifecycle.LedgerLemmas
import Krepi.Proofs.Lifecycle.ResetLemmas
import Krepi.Proofs.Lifecycle.TableProjectLemmas
import Krepi.Proofs.Lifecycle.WaitLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the steps of a destruction on the objects

`destroyStep_projects` is the whole of `Krepi.SpecProperties.Lifecycle.DestroyStepProjects` from
one premise, its branch about a step of phase 5 with a pending revocation. `Worked.projects` is
the same about a step on one process: a release in the phases 2 and 4, the deletions of phase 5
(`Krepi.Proofs.Lifecycle.TableProjectLemmas`), the reap of a dead child, and no step otherwise.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.DestroyProjectLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Pool SimpleKind)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.WaitLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.DestroyLemmas

variable {s s' a b : State} {w k : Nat} {now : UInt64} {x : Step}

/-! ## The steps that release nothing, and one release -/

/-- The end of a process leaves the capabilities and the objects. -/
private theorem leave_caps (hs : s.Holds) {c : Cause} (h : s.leave w c now false = .ok s') :
    s'.caps = s.caps := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, t, s1, s2, -, h1, h2, h3⟩ := leave_ok.1 h
  have n1 : Inner s s1 := by
    unfold State.endWait at h1
    split at h1 <;> first
      | exact inner_calls hb hs.1.1.2.2.2.2.2.2.1 (.inl h1)
      | exact inner_waits hb (.inl ⟨t, h1⟩)
  exact (congrArg State.caps (entries_keep (.inr (.inl ⟨_, h3⟩))).1 :).trans
    ((congrArg State.caps (removed_of_ok n1.booked h2).frame :).trans
      (congrArg State.caps n1.frame :))

private theorem releaseSteps_same {sk : SimpleKind} {q : Pool} (h : s'.caps = s.caps) :
    releaseSteps s s' sk q = [] := by
  have e : s'.occupied q = s.occupied q :=
    congrArg (fun c : Capabilities.Composed => fun k =>
      ((c.kernel.table.slot? q k).bind (·.owner?)).isSome) h
  rw [releaseSteps, e, List.filter_eq_nil_iff.2 fun k _ => by simp]
  rfl

/-- The release of the object of an occupied slot is the one step that `releaseSteps` lists. -/
private theorem release_projects {sk : SimpleKind} (hc : a.caps = s.caps)
    (ho : s.occupied sk.pool k = true)
    (h : a.objectStep (.releaseObject (s.refAt sk.pool k) sk .ordinary none false) = .ok b)
    (hb : s'.caps = b.caps) :
    kernelAfter s.caps.kernel (releaseSteps s s' sk sk.pool) = some s'.caps.kernel := by
  have hk := occupied_lt ho
  have f : (fun j => s.occupied sk.pool j && !s'.occupied sk.pool j) = (· == k) :=
    funext fun j => by
      have g := (DrainLemmas.released_of_step h).2.2 sk.pool j
      rw [refAt_slot hk, show a.table = s.table from congrArg (·.kernel.table) hc,
        show b.table = s'.table from (congrArg (·.kernel.table) hb).symm] at g
      unfold State.occupied
      rw [Option.not_isSome]
      exact Eq.trans g (by rw [Bool.eq_iff_iff]; simp)
  obtain ⟨c, -, e, -, -, rfl⟩ := objectStep_ok h
  rw [hc] at e
  rw [releaseSteps, f, List.filter_beq, List.nodup_range.count_of_mem (List.mem_range.2 hk), hb]
  simp only [List.replicate_one, List.map_cons, List.map_nil, kernelAfter, e]
  rfl

/-! ## The steps of a destruction -/

/-- **The steps on the objects of a step on one process of a destruction**, in the form of
`DestroyStepProjects`. The premise is its branch about phase 5 with a pending revocation. -/
theorem Worked.projects (hs : s.Holds) (ho : s.occupied .process w = true)
    (h : Worked s s' w now x)
    (credits : ∀ n, s.stepTable w n now = .ok s' →
      (batchAt s w n).any (·.revocation == .removing) = true →
        kernelAfter s.caps.kernel
          ((takenFrom s s').map (.count · .capabilitySlots 1 .credit false)) =
            some s'.caps.kernel) :
    kernelAfter s.caps.kernel
      (if (s.recordAt w).state = .dead then reapStep s w
      else match (s.recordAt w).progress with
        | some (.endpoints _) => releaseSteps s s' .endpoint .endpoint
        | some (.notifications _) => releaseSteps s s' .notification .notification
        | some (.table next) =>
          if (batchAt s w next).any (·.revocation == .removing) then
            (takenFrom s s').map (.count · .capabilitySlots 1 .credit false)
          else deletionSteps s s' (s.processRef w) (batchAt s w next)
        | _ => []) = some s'.caps.kernel := by
  have idle : s'.caps.kernel = s.caps.kernel → kernelAfter s.caps.kernel [] = some s'.caps.kernel :=
    fun e => congrArg some e.symm
  have same : ∀ {sk q}, s'.caps = s.caps →
      kernelAfter s.caps.kernel (releaseSteps s s' sk q) = some s'.caps.kernel := fun e => by
    rw [releaseSteps_same e]; exact idle (congrArg (·.kernel) e)
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  have calls : ∀ {ep r s1}, s.drainStep ep now = .ok (s1, r) → s1.caps = s.caps := fun h =>
    (congrArg State.caps (inner_calls (t := 0) hb hs.1.1.2.2.2.2.2.2.1
      (.inr (.inl ⟨_, _, h⟩))).frame :)
  have drains : ∀ {d} {s1 s2 : State}, s1.drain d = .ok s2 → s2.caps = s1.caps := fun h =>
    (congrArg State.caps (entries_keep (.inr (.inr (.inr (.inr (.inl ⟨_, _, h⟩)))))).1 :)
  have owned : ∀ {q n c e}, scan n c (s.ownedBy (s.processRef w) q) = some e →
      s.occupied q e = true := fun h =>
    congrArg Option.isSome (beq_iff_eq.1 (scan_some.1 h).2.2.2.1)
  cases h with
  | leave ha _ h =>
    rw [ite_eq_right (by rw [ha]; decide)]
    cases e : (s.recordAt w).progress with
    | none => exact idle (congrArg (·.kernel) (leave_caps hs h))
    | some q => exact absurd (ha.symm.trans (dying_of_progress hs.2.1 ho e)) (by decide)
  | release hd R =>
    obtain ⟨-, _, e, e'⟩ := Capabilities.ComposedKernelLemmas.apply_kernel_ok R.caps
    rw [ite_eq_left hd, reapStep, R.found.thread]
    simp only [Option.toList_some, List.map_cons, List.map_nil, kernelAfter, e]
    rw [e']
  | advance hd hq h =>
    rw [ite_eq_right (by rw [hd]; decide), hq]
    cases h with
    | devices | bindings _ _ | asid _ _ | tables | release _ | dead => exact idle rfl
    | endpoints _ | notifications _ => exact same rfl
    | endpointMore _ h =>
      have e := calls h
      exact same e
    | bindingMore _ _ h | bindingDrained _ _ h => exact idle (congrArg (·.kernel) (calls h))
    | endpointDrained hf h1 h2 h3 =>
      exact release_projects (sk := .endpoint) ((drains h2).trans (calls h1)) (owned hf) h3 rfl
    | notification hf h1 h2 =>
      exact release_projects (sk := .notification) (drains h1) (owned hf) h2 rfl
    | frame h | framesDone h => exact idle ((ResetLemmas.vm_keeps _ _ _).1 _ h)
    | @table n _ h =>
      change kernelAfter _ (if (batchAt s w n).any (·.revocation == .removing) = true then _
        else _) = _
      split
      · exact credits n h ‹_›
      · exact TableProjectLemmas.table_deletes hs ho h (Bool.eq_false_iff.2 ‹_›)

/-- **The steps of a destruction on the objects** (`DestroyStepProjects`), from its branch about a
step of phase 5 with a pending revocation. -/
theorem destroyStep_projects (credits : ∀ {s s' : State} {i : Nat} {n now : UInt64}, s.Holds →
      s.occupied .process i = true → s.stepTable i n now = .ok s' →
        (batchAt s i n).any (·.revocation == .removing) = true →
          kernelAfter s.caps.kernel
            ((takenFrom s s').map (.count · .capabilitySlots 1 .credit false)) =
              some s'.caps.kernel) : DestroyStepProjects := fun _ _ _ _ _ hs hq h =>
  have ⟨ho, _, W⟩ := destroyStep_worked hs hq h
  Worked.projects hs ho W fun _ => credits hs ho

end Krepi.Proofs.Lifecycle.DestroyProjectLemmas
