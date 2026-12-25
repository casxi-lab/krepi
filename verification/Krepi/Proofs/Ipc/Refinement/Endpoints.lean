module

public import Krepi.Statements.Ipc.Endpoints
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.EndpointEntryLemmas

/-!
# IPC: refinement of the entries on an endpoint alone

One theorem for each statement of `Krepi.Statements.Ipc.Endpoints`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EndpointEntryLemmas` (below `Krepi.Proofs.Ipc.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is imported
so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Endpoints

open Krepi.Statements.Ipc

/-- Proves `InitEndpoint`. Feature: `krepi.kernel.ipc`. -/
public theorem initEndpoint : InitEndpoint := EntryLemmas.init_endpoint_spec

/-- Proves `CheckReceiver`. Feature: `krepi.kernel.ipc`. -/
public theorem checkReceiver : CheckReceiver := EntryLemmas.check_receiver_spec

/-- Proves `HasCall`. Feature: `krepi.kernel.ipc`. -/
public theorem hasCall : HasCall := EntryLemmas.has_call_spec

end Krepi.Proofs.Ipc.Refinement.Endpoints
