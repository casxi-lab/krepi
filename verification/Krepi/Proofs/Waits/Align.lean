module

public import Krepi.SpecProperties.Waits.Align
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Waits.WaitAlignLemmas

/-!
# Waits: proofs of the alignment with the IPC specification

One theorem for each statement of `Krepi.SpecProperties.Waits.Align`, whose
type is exactly that statement, in the order of that module: what `begin`,
`deliver`, `complete` and `source_ready` do to the projection of the wait
records is what the IPC specification writes for them, both decide alike
whether a deadline has passed, and the other entries keep the waits of the IPC
component.

Every theorem here is proved: each restates the lemma of its name in
`Krepi.Proofs.Waits.WaitAlignLemmas`, which takes the entries from what they
write (`Krepi.Proofs.Waits.WaitEntryLemmas`) and as steps
(`Krepi.Proofs.Waits.WaitStepLemmas`). No proof module imports this one;
lemmas that several proof modules share go into modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Waits.Align

open Krepi.SpecProperties.Waits

/-- Proves `BeginAligned`. Feature: `krepi.kernel.waits`. -/
public theorem beginAligned : BeginAligned := WaitAlignLemmas.beginAligned

/-- Proves `DeliverAligned`. Feature: `krepi.kernel.waits`. -/
public theorem deliverAligned : DeliverAligned := WaitAlignLemmas.deliverAligned

/-- Proves `CompleteAligned`. Feature: `krepi.kernel.waits`. -/
public theorem completeAligned : CompleteAligned := WaitAlignLemmas.completeAligned

/-- Proves `SourceReadyAligned`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyAligned : SourceReadyAligned := WaitAlignLemmas.sourceReadyAligned

/-- Proves `DeadlinesAligned`. Feature: `krepi.kernel.waits`. -/
public theorem deadlinesAligned : DeadlinesAligned := WaitAlignLemmas.deadlinesAligned

/-- Proves `OwnEntriesAligned`. Feature: `krepi.kernel.waits`. -/
public theorem ownEntriesAligned : OwnEntriesAligned := WaitAlignLemmas.ownEntriesAligned

end Krepi.Proofs.Waits.Align
