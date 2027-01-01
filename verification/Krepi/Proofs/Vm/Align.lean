module

public import Krepi.SpecProperties.Vm.Align
import Krepi.Proofs.Vm.ImageLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Krepi.Proofs.Vm.ProjectLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the objects and loading components, and the steps of the others

One theorem for each statement of `Krepi.SpecProperties.Vm.Align`, whose type
is exactly that statement, in the order of that module: each call that
succeeds projects to an exact sequence of steps of the composed layer of the
objects component; a step of another component writes what is its own; the VM
window starts where the images end; and an accepted child keeps the tables of
its first commit.

Every theorem here is proved, from `ProjectLemmas` for the entries,
`OtherLemmas` for the steps of the other components and `ImageLemmas` for the
images. No proof module imports this one; lemmas that several proof modules
share are in modules of their own that hold no registered theorem. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Align

open Krepi.Spec.Vm
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.ImageLemmas Krepi.Proofs.Vm.OtherLemmas Krepi.Proofs.Vm.ProjectLemmas

/-- Proves `CommitProjects`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitProjects : CommitProjects :=
  fun _ _ _ _ _ _ h e => commit_projects h e

/-- Proves `AcknowledgeProjects`. Feature: `krepi.kernel.private-memory`. -/
public theorem acknowledgeProjects : AcknowledgeProjects := by
  intro s s' p step h e
  have := acknowledge_projects h e
  dsimp only
  split at this
  · obtain ⟨hs, k, hk, ha⟩ := this
    simp only [*]
    exact ⟨trivial, _, hk, rfl, by cases k <;> exact ha⟩
  all_goals simp only [*, and_self]

/-- Proves `OthersProject`. Feature: `krepi.kernel.private-memory`. -/
public theorem othersProject : OthersProject :=
  fun _ _ _ hc e => other_projects hc e

/-- Proves `OthersWriteWithin`. Feature: `krepi.kernel.private-memory`. -/
public theorem othersWriteWithin : OthersWriteWithin :=
  others_write_within

/-- Proves `WindowAboveImages`. Feature: `krepi.kernel.private-memory`. -/
public theorem windowAboveImages : WindowAboveImages := by
  refine ⟨rfl, fun plan b l h => ?_⟩
  obtain ⟨top, below⟩ := segments_below h
  refine ⟨top, below, fun a ha => ?_⟩
  have : a < WINDOW.start := Nat.lt_of_lt_of_le ha top
  simp only [WINDOW, VM_START] at this ⊢
  omega

/-- Proves `ChildKeepsTables`. Feature: `krepi.kernel.private-memory`. -/
public theorem childKeepsTables : ChildKeepsTables := by
  intro plan b l kernel h hk
  have two := child_tables h hk
  refine ⟨two, fun s p a n armed ht _ hn e => ?_⟩
  have := (outOfTables_of_commit e).2
  have := newTables_le_two (s.spaceAt p.slot.toNat).head hn
  simp only [TABLES_PER_SPACE] at *
  omega

end Krepi.Proofs.Vm.Align
