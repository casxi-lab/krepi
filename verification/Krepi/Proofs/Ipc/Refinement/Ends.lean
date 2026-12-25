module

public import Krepi.Statements.Ipc.Ends
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.EndEntryLemmas

/-!
# IPC: refinement of the entries that end a wait

One theorem for each statement of `Krepi.Statements.Ipc.Ends`,
whose type is exactly that statement.

Every theorem here is proved, each a restatement of a lemma of the helper
module `EndEntryLemmas` (below `Krepi.Proofs.Ipc.Refinement`), and
`verification/statements.json` registers it as `proved`. Mathlib is imported
so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Ends

open Krepi.Statements.Ipc

/-- Proves `Reply`. Feature: `krepi.kernel.ipc`. -/
public theorem reply : Reply := EntryLemmas.reply_spec

/-- Proves `Settle`. Feature: `krepi.kernel.ipc`. -/
public theorem settle : Settle := EntryLemmas.settle_spec

/-- Proves `ReplyDeleted`. Feature: `krepi.kernel.ipc`. -/
public theorem replyDeleted : ReplyDeleted := EntryLemmas.reply_deleted_spec

/-- Proves `DrainStep`. Feature: `krepi.kernel.ipc`. -/
public theorem drainStep : DrainStep := EntryLemmas.drain_step_spec

end Krepi.Proofs.Ipc.Refinement.Ends
