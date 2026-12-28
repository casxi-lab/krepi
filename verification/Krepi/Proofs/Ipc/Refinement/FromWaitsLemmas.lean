module

public import Krepi.Statements.Ipc.Assumptions
public import Krepi.Statements.Ipc.FromWaits
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the statements of the waits as the entries take them

The refinement statements of the entries take five propositions on functions of
the waits from `Krepi.Statements.Ipc.Assumptions`; the statements on the end of
a write set and on a transaction take those of the same names in
`Krepi.Statements.Ipc.FromWaits`. Each of the latter gives its namesake.
-/

@[expose] public section

open Krepi.Statements.Ipc

namespace Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas

theorem waitsBegin_of (h : FromWaits.WaitsBegin) : WaitsBegin := h

theorem waitsDeliver_of (h : FromWaits.WaitsDeliver) : WaitsDeliver := h

theorem waitsComplete_of (h : FromWaits.WaitsComplete) : WaitsComplete := h

theorem waitsSourceReady_of (h : FromWaits.WaitsSourceReady) : WaitsSourceReady := h

theorem completionWriteReturns_of (h : FromWaits.CompletionWriteReturns) :
    CompletionWriteReturns := h

end Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas
