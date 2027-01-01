module

public import Krepi.SpecProperties.Vm.Properties
import Krepi.Proofs.Vm.CallLemmas
import Krepi.Proofs.Vm.ClearLemmas
import Krepi.Proofs.Vm.CompleteLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Vm.Properties`, whose
type is exactly that property, in the order of that module: the place of a
reserved region, the zero pages of a commit, the ranges of a decommit and of
an `mprotect`, the return of the frames, the refusal of execution, the steps
of the long operations and the state that a call leaves alone.

Every theorem here is proved: the lemma modules `CallLemmas`, for the
properties of single calls, `RunLemmas` and `ClearLemmas`, for the runs, and
`CompleteLemmas`, for the long operations, hold the proofs. No proof module
imports this one; lemmas that several proof modules share are in modules of
their own that hold no registered theorem. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.Properties

open Krepi.SpecProperties.Vm

/-- Proves `ReservePlaces`. Feature: `krepi.kernel.private-memory`. -/
public theorem reservePlaces : ReservePlaces :=
  CallLemmas.reserve_places

/-- Proves `CommitMapsZeroPages`. Feature: `krepi.kernel.private-memory`. -/
public theorem commitMapsZeroPages : CommitMapsZeroPages :=
  RunLemmas.commit_maps_zero_pages

/-- Proves `RangesChangeAsAsked`. Feature: `krepi.kernel.private-memory`. -/
public theorem rangesChangeAsAsked : RangesChangeAsAsked :=
  ClearLemmas.ranges_change_as_asked

/-- Proves `FramesReturnZeroed`. Feature: `krepi.kernel.private-memory`. -/
public theorem framesReturnZeroed : FramesReturnZeroed :=
  CallLemmas.frames_return_zeroed

/-- Proves `NeverExecutable`. Feature: `krepi.kernel.private-memory`. -/
public theorem neverExecutable : NeverExecutable :=
  CallLemmas.never_executable

/-- Proves `LongOperationsComplete`. Feature: `krepi.kernel.private-memory`. -/
public theorem longOperationsComplete : LongOperationsComplete :=
  CompleteLemmas.long_operations_complete

/-- Proves `WritesWithin`. Feature: `krepi.kernel.private-memory`. -/
public theorem writesWithin : WritesWithin :=
  CallLemmas.writes_within

end Krepi.Proofs.Vm.Properties
