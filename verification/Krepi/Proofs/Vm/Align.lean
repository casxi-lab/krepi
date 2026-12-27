module

public import Krepi.SpecProperties.Vm.Align
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the objects and loading components, and the steps of the others

One theorem for each statement of `Krepi.SpecProperties.Vm.Align`, whose type
is exactly that statement, in the order of that module: each call that
succeeds projects to an exact sequence of steps of the composed layer of the
objects component; a step of another component writes what is its own; the VM
window starts where the images end; and an accepted child keeps the tables of
its first commit.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Align

open Krepi.SpecProperties.Vm

/-- Proves `CommitProjects`. -/
public theorem commitProjects : CommitProjects := by
  sorry

/-- Proves `AcknowledgeProjects`. -/
public theorem acknowledgeProjects : AcknowledgeProjects := by
  sorry

/-- Proves `OthersProject`. -/
public theorem othersProject : OthersProject := by
  sorry

/-- Proves `OthersWriteWithin`. -/
public theorem othersWriteWithin : OthersWriteWithin := by
  sorry

/-- Proves `WindowAboveImages`. -/
public theorem windowAboveImages : WindowAboveImages := by
  sorry

/-- Proves `ChildKeepsTables`. -/
public theorem childKeepsTables : ChildKeepsTables := by
  sorry

end Krepi.Proofs.Vm.Align
