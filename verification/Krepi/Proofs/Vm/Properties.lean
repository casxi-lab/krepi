module

public import Krepi.SpecProperties.Vm.Properties
import Krepi.Proofs.Vm.CallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Vm.Properties`, whose
type is exactly that property, in the order of that module: the place of a
reserved region, the zero pages of a commit, the ranges of a decommit and of
an `mprotect`, the return of the frames, the refusal of execution, the steps
of the long operations and the state that a call leaves alone.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Vm.Properties

open Krepi.SpecProperties.Vm

/-- Proves `ReservePlaces`. -/
public theorem reservePlaces : ReservePlaces :=
  CallLemmas.reserve_places

/-- Proves `CommitMapsZeroPages`. -/
public theorem commitMapsZeroPages : CommitMapsZeroPages := by
  sorry

/-- Proves `RangesChangeAsAsked`. -/
public theorem rangesChangeAsAsked : RangesChangeAsAsked := by
  sorry

/-- Proves `FramesReturnZeroed`. -/
public theorem framesReturnZeroed : FramesReturnZeroed :=
  CallLemmas.frames_return_zeroed

/-- Proves `NeverExecutable`. -/
public theorem neverExecutable : NeverExecutable :=
  CallLemmas.never_executable

/-- Proves `LongOperationsComplete`. -/
public theorem longOperationsComplete : LongOperationsComplete := by
  sorry

/-- Proves `WritesWithin`. -/
public theorem writesWithin : WritesWithin :=
  CallLemmas.writes_within

end Krepi.Proofs.Vm.Properties
