module

public import Krepi.SpecProperties.Creation.Errors
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.BootLemmas
import Krepi.Proofs.Creation.CommitStateLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.StagingRowLemmas

/-!
# Creation: proof of the order of errors

One theorem for the property of `Krepi.SpecProperties.Creation.Errors`, whose
type is exactly that property: each of the nine entries gives an error exactly
when it is that of the first row of its table whose condition holds.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.Errors

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.BootLemmas
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.CreateLemmas
open Krepi.Proofs.Creation.StagingRowLemmas

/-- Proves `ErrorsAsListed`. -/
public theorem errorsAsListed : ErrorsAsListed :=
  fun s hf hs e =>
  ⟨fun p c t i => createEndpoint_errors hf hs p c t i e,
    fun p c i => createNotification_errors hf hs p c i e,
    fun p c m r o i => spawnBegin_errors (hs.1.2.2.1 _ (by simp)) p c m r o i e,
    fun p g => spawnSegment_errors s p g e, fun p g r i => spawnGrant_errors s p g r i e,
    spawnCommit_errors hf hs e, fun p => spawnAbort_errors s p e,
    fun p => acknowledge_errors hs.1.1 hs.2.2.2.2.1.1 p e,
    fun c p n h => bootRoot_errors hf hs c p n h⟩

end Krepi.Proofs.Creation.Errors
