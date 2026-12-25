module

public import Krepi.Proofs.Ipc.Refinement.StandsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the relation of the state but for the receivers

`Parts` holds every part of `StateRepr` but `PartiesStand`, which a call takes and
gives on its own. The steps of the entries take `Parts` for the state before an
operation of the specification and give it for the state after.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (tableOf)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

/-- The records with their copies, the object table and the buffer stand for the
state, but for what the reply records say of the receivers. -/
structure Parts (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) : Prop where
  buffered : Buffered t ws B
  objects : B.result (tableOf t) = s.caps.objects
  ipcHeld : IpcHeld c B.keys
  waitsHeld : WaitsHeld wc B
  runHeld : RunHeld q B
  ledgerHeld : LedgerHeld l B
  endpoints : EndpointsStand (rawEndpoint I c) s
  threads : ThreadsStand (viewOf I c w wc q) s
  dispatch : DispatchStands q.copies.record.current s
  ledger : LedgerStands l t s

theorem stateRepr_parts {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits}
    {wc : waits.WaitCopies} {q : scheduler.RunQueues} {l : ledger.Ledger}
    {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet} {s : State} :
    StateRepr I c w wc q l t ws B s ↔
      Parts I c w wc q l t ws B s ∧ PartiesStand (rawReply I c) s :=
  stateRepr_iff.trans
    ⟨fun ⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7, h8, h9, h10, h11⟩ =>
      ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩, h9⟩,
    fun ⟨h, h'⟩ => ⟨h.buffered, h.objects, ⟨h.ipcHeld, h.waitsHeld, h.runHeld, h.ledgerHeld⟩,
      h.endpoints, h.threads, h', h.dispatch, h.ledger⟩⟩

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
