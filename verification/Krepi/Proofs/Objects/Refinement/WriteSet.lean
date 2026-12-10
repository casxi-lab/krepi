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

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Objects.Refinement.WriteSet

open Krepi.Statements.Objects

/-- Proves `WriteSetStage`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetStage : WriteSetStage :=
  fun _ buffer B t key hB => stage_spec buffer B t key hB

/-- Proves `WriteSetCommit`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetCommit : WriteSetCommit :=
  fun _ ws B t audit point hr hw hf => commit_spec ws B t audit point hr hw hf

/-- Proves `WriteSetDiscard`. Feature: `krepi.kernel.object-table`. -/
public theorem writeSetDiscard : WriteSetDiscard := fun _ ws _ => discard_spec ws

end Krepi.Proofs.Objects.Refinement.WriteSet
