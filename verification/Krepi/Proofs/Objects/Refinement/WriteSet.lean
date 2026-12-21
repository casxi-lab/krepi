module

public import Krepi.Statements.Objects.WriteSet
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.AccessLemmas
import Krepi.Proofs.Objects.Refinement.CommitLemmas
import Krepi.Proofs.Objects.Refinement.StageLemmas

/-!
# Objects: refinement of the write-set buffer

One theorem for each statement of `Krepi.Statements.Objects.WriteSet`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
modules `StageLemmas` (`stage`), `CommitLemmas` (`commit`) and
`AccessLemmas` (`discard`), below `Krepi.Proofs.Objects.Refinement`, and
`verification/statements.json` registers it as `proved`. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.WriteSet

open Krepi.Statements.Objects

/-- Proves `WriteSetStage`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetStage : WriteSetStage :=
  fun h buffer B t key hB => stage_spec buffer B t key hB h

/-- Proves `WriteSetCommit`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetCommit : WriteSetCommit :=
  fun h ws B t audit point hr hw hf => commit_spec ws B t audit point hr hw hf h

/-- Proves `WriteSetDiscard`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetDiscard : WriteSetDiscard := fun _ ws _ => discard_spec ws

end Krepi.Proofs.Objects.Refinement.WriteSet
