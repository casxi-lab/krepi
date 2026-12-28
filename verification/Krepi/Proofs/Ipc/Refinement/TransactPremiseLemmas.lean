module

public import Krepi.Statements.Ipc.Transactions
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the premises of the entries in a sound state

What the refinement statements of the entries take beside the invariants of
`State.Sound`, from the soundness of the state, from the premise on the party and
from a buffer at rest.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (Kind)
open Krepi.Statements.Ipc

namespace Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas

variable {own : Homes} {s : State}

theorem receiverWaits_of_sound (h : s.Sound own) : ReceiverWaits s := fun i hi r hr => by
  have h1 := h.2.2.1.2.2.1.1 i hi
  simp only [State.receiverWaitsIn, hr, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.2⟩

theorem receiveHeld_of_sound (h : s.Sound own) : ReceiveHeld s := fun r hr hk =>
  (h.2.2.1.2.2.1.2 r hr hk).2

theorem sourcesCurrent_of_sound (h : s.Sound own) : SourcesCurrent s := fun i hi hk =>
  (h.2.2.2.1 i hi hk).1

theorem runs_of_party {p : Party} (h : s.PartyRunsIn own p) : Runs s p :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem sameLive_of_rest {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits}
    {wc : waits.WaitCopies} {q : scheduler.RunQueues} {l : ledger.Ledger}
    {t : objects.ObjectTable} {ws : objects.WriteSet} (h : StateRepr I c w wc q l t ws .empty s)
    (k : Kind) : SameLive t s k := fun r => by
  rw [show Objects.tableOf t = s.table from h.objects_eq]

end Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas
