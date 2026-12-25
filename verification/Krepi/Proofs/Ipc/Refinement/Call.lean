module

public import Krepi.Statements.Ipc.Call
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.CallEntryLemmas

/-!
# IPC: refinement of the call

The theorem of the statement of `Krepi.Statements.Ipc.Call`, whose type is
exactly that statement.

The theorem here is proved, a restatement of a lemma of the helper module
`CallEntryLemmas` (below `Krepi.Proofs.Ipc.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is imported
so that the gate counts the heartbeats of the theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Call

open Krepi.Statements.Ipc

/-- Proves `Call`. Feature: `krepi.kernel.ipc`. -/
public theorem call : Call := EntryLemmas.call_spec

end Krepi.Proofs.Ipc.Refinement.Call
