module

public import Krepi.Statements.Waits.Provided
import Krepi.Proofs.Waits.Refinement.ContextResultsLemmas
import Krepi.Proofs.Waits.Refinement.ProvidedLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the target `ipc` assumes of the waits

One theorem for each statement of `Krepi.Statements.Waits.Provided`,
whose type is exactly that statement. The proofs are in `ProvidedLemmas`
and, for the write of a completion, in `ContextResultsLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Provided

open Krepi.Statements.Waits

/-- Proves `WaitsBegin`. Feature: `krepi.kernel.waits`. -/
public theorem waitsBegin : WaitsBegin := ProvidedLemmas.waits_begin

/-- Proves `WaitsDeliver`. Feature: `krepi.kernel.waits`. -/
public theorem waitsDeliver : WaitsDeliver := ProvidedLemmas.waits_deliver

/-- Proves `WaitsComplete`. Feature: `krepi.kernel.waits`. -/
public theorem waitsComplete : WaitsComplete := ProvidedLemmas.waits_complete

/-- Proves `WaitsSourceReady`. Feature: `krepi.kernel.waits`. -/
public theorem waitsSourceReady : WaitsSourceReady := ProvidedLemmas.waits_source_ready

/-- Proves `CompletionWriteReturns`. Feature: `krepi.kernel.waits`. -/
public theorem completionWriteReturns : CompletionWriteReturns :=
  ContextLemmas.completion_write_returns

end Krepi.Proofs.Waits.Refinement.Provided
