module

public import Krepi.SpecProperties.Creation.AlignIpc
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.EndpointLemmas

/-!
# Creation: proof of the alignment of a new endpoint

One theorem for the statement of `Krepi.SpecProperties.Creation.AlignIpc`, whose
type is exactly that statement: a new endpoint is that of `init_endpoint` of the
IPC component, for the thread that the lookup of `create_endpoint` gave.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.AlignIpc

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.EndpointLemmas

/-- Proves `EndpointAligned`. -/
public theorem endpointAligned : EndpointAligned :=
  endpoint_aligned

end Krepi.Proofs.Creation.AlignIpc
