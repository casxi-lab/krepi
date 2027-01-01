module

public import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what an acknowledgement writes

`acknowledge_within` is the part of `Krepi.SpecProperties.Lifecycle.WritesWithin` about
`acknowledge`: the step that it gives, and the fields that it writes in each of the sub-steps 6a, 6b
and 6c. It follows from the successes of `Acknowledged` and, in 6c, from `frame_ok`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WritesAcknowledgeLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (acknowledgeGives)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Vm.FitsLemmas (withCursor)
open Krepi.Proofs.Vm.ReturnLemmas (revokeNext stepOf)

variable {s s' : State} {i : Nat} {x : Step}

/-- The change of an element of a list is the write of its new value. -/
theorem modify_eq_set {α : Type} {l : List α} (h : i < l.length) (f : α → α) (d : α) :
    l.modify i f = l.set i (f (l.getD i d)) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_modify, List.getElem?_set]
  by_cases e : i = j
  · subst e
    simp [h]
  · simp [e]

/-- **What `acknowledge` writes**: the part of `WritesWithin` about it. -/
theorem acknowledge_within (hs : s.Holds) {target : ObjectRef}
    (h : s.acknowledge target = .ok (s', x)) :
    let w := s.workerOf target
    let y := s.spaceAt w
    x = acknowledgeGives s w ∧ match (s.recordAt w).progress with
      | some (.asid _) => s' = s.setProgress w (.tables false)
      | some (.tables _) => s' = { s.setProgress w .frames with
          spaces := s.spaces.set w { y with leaves := [], tables := 1, reset := true } }
      | _ =>
        { s' with spaces := s.spaces, pool := s.pool, contents := s.contents, caps := s.caps } = s ∧
          (∀ j, j ≠ w → s'.spaceAt j = s.spaceAt j ∧ s'.pool.chainAt j = s.pool.chainAt j) ∧
          s'.spaceAt w = { y with head := { y.head with
            cursor := match y.head.cursor, (s.pool.chainAt w).tail with
              | some (.revoke _ left), f :: _ =>
                if 2 ≤ left then some (.revoke f.frame (left - 1)) else none
              | _, _ => none } } ∧
          s'.caps.state.tables = s.caps.state.tables ∧
          ∀ f ∈ (s.pool.chainAt w).head?, s'.pool.stack = f.frame :: s.pool.stack ∧
            s'.pool.chainAt w = (s.pool.chainAt w).tail ∧
            s'.contents = s.contents.set f.frame 0 := by
  obtain ⟨ho, ha⟩ := acknowledge_ok hs h
  generalize s.workerOf target = i at ho ha ⊢
  dsimp only
  cases ha with
  | asid hp =>
    simp only [acknowledgeGives, hp, and_self]
  | @tables b v hp e =>
    have hi := occupied_lt ho
    have hl : i < s.spaces.length := Nat.lt_of_lt_of_eq hi hs.1.1.2.1.symm
    obtain ⟨-, hv⟩ := Vm.OtherLemmas.other_reset e
    rw [show (s.processRef i).slot.toNat = i from refAt_slot hi] at hv
    subst hv
    simp only [acknowledgeGives, hp, true_and]
    exact congrArg (fun l => { s.setProgress i .frames with spaces := l })
      (modify_eq_set hl _ .empty)
  | @frame v y x hp e hx =>
    obtain ⟨f, k, rest, left, hch, hc, -, hy, hv, hr, sp, others⟩ := frame_ok hs ho hp e
    constructor
    · unfold acknowledgeGives
      rw [hp, hc, hch, List.tail_cons]
      rw [hy] at hx
      cases rest with
      | nil => simpa [revokeNext, stepOf] using hx
      | cons g rest =>
        by_cases h2 : 2 ≤ left <;> simpa [revokeNext, stepOf, h2, Vm.Cursor.plan] using hx
    · simp only [hp]
      refine ⟨rfl, others, ?_, rfl, fun g hg => ?_⟩
      · refine (show (s.putVm v).spaceAt i = _ from sp).trans ?_
        unfold withCursor
        rw [hc, hch, List.tail_cons]
        cases rest <;> simp [revokeNext]
      · rw [hch] at hg ⊢
        obtain rfl : ⟨f, k⟩ = g := Option.some.inj hg
        exact ⟨(congrArg (fun w : Vm.State => w.pool.stack) hv :), hr,
          (congrArg (fun w : Vm.State => w.contents) hv :)⟩

end Krepi.Proofs.Lifecycle.WritesAcknowledgeLemmas
