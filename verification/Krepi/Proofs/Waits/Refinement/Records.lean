module

public import Krepi.Statements.Waits.Records
import Krepi.Proofs.Waits.Refinement.BeginsLemmas
import Krepi.Proofs.Waits.Refinement.EndsLemmas
import Krepi.Proofs.Waits.Refinement.SmallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: refinement of the beginning, the delivery and the end of a wait

One theorem for each statement of `Krepi.Statements.Waits.Records`,
whose type is exactly that statement. The proofs are in `BeginsLemmas`,
`SmallLemmas` and `EndsLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Records

open Krepi.Statements.Waits

/-- Proves `Begin`. Feature: `krepi.kernel.waits`. -/
public theorem begin : Begin := EntryLemmas.begin_refines

/-- Proves `Deliver`. Feature: `krepi.kernel.waits`. -/
public theorem deliver : Deliver := EntryLemmas.deliver_refines

/-- Proves `Complete`. Feature: `krepi.kernel.waits`. -/
public theorem complete : Complete := EntryLemmas.complete_refines

/-- Proves `SourceReady`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReady : SourceReady := EntryLemmas.source_ready_refines

end Krepi.Proofs.Waits.Refinement.Records
