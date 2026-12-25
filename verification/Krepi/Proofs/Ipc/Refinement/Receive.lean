module

public import Krepi.Statements.Ipc.Receive
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.ReceiveEntryLemmas

/-!
# IPC: refinement of the receive

The theorem of the statement of `Krepi.Statements.Ipc.Receive`, whose type is
exactly that statement.

The theorem here is proved, a restatement of a lemma of the helper module
`ReceiveEntryLemmas` (below `Krepi.Proofs.Ipc.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is imported
so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Receive

open Krepi.Statements.Ipc

/-- Proves `Receive`. Feature: `krepi.kernel.ipc`. -/
public theorem receive : Receive := EntryLemmas.receive_spec

end Krepi.Proofs.Ipc.Refinement.Receive
