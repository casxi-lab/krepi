module

public import Krepi.SpecProperties.Creation.AlignIpc
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.EndpointLemmas

/-!
# Creation: proof of the alignment of a new endpoint

One theorem for the statement of `Krepi.SpecProperties.Creation.AlignIpc`, whose
type is exactly that statement: a new endpoint is that of `init_endpoint` of the
IPC component, for the thread that the lookup of `create_endpoint` gave.

The theorem is proved, from the state after `create_endpoint`. No proof module
imports this one; the lemmas are in modules of their own that hold no
registered theorem. Mathlib is imported so that the gate counts the heartbeats
of each theorem. No feature document covers the component, so the theorems name
no feature ID.
-/

namespace Krepi.Proofs.Creation.AlignIpc

open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.EndpointLemmas

/-- Proves `EndpointAligned`. -/
public theorem endpointAligned : EndpointAligned :=
  endpoint_aligned

end Krepi.Proofs.Creation.AlignIpc
