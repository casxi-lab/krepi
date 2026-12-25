module

public import Krepi.Statements.Ipc.WriteSets
public import Krepi.Proofs.Ipc.IpcEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.Refinement.TryLemmas

/-!
# IPC: the entries of the specification path by path

The entries as equations that hold on every path, with the checks in the order
in which the code makes them: `call_eq` with `callChecks` and one turn of its
walk (`reaches_sub`); `receive_eq` with `receiveChecks_eq`; `reply_eq`, which
closes the capability before the end of the call, as the code does; and
`settle_eq` and `drainStep_eq` by `endLive`, the end of a wait that they share
with `reply_deleted`.
-/

@[expose] public section

open Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements.Ipc (drained?)
open Krepi.Proofs.Ipc.IpcEntryLemmas (replyTail)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (exc_ok_bind)

namespace Krepi.Proofs.Ipc.Refinement.SpecLemmas

/-! ## `call` -/

/-- The walk with `m` of at most `n` steps made, one turn of the loop of the
code. -/
theorem reaches_sub (s : State) (caller t : ObjectRef) (n m : Nat) :
    s.reaches caller (n - m) t = if m < n then
        match s.walkStep t with
        | none => false
        | some t' => t' == caller || s.reaches caller (n - (m + 1)) t'
      else false := by
  split
  · rw [show n - m = n - (m + 1) + 1 by omega]; rfl
  · rw [show n - m = 0 by omega]; rfl

/-- The checks of `call` in their order: what the lookup of the endpoint gives
and the transfer that the call keeps, or the first error. -/
def callChecks (s : State) (p : Party) (h d : UInt64) (x : Option TransferArg) (sv : Bool)
    (now : UInt64) : Except IpcError (Found × Option QueuedTransfer) :=
  checkTransferForm h x >>= fun _ => s.lookupCall p h x >>= fun (f, src) =>
    let c := p.thread.slot.toNat
    let e := s.endpointAt f.object.slot.toNat
    let blocks := !passed d now && sv
    if (s.replyAt c).generation.toNat == GENERATION_LIMIT then .error .replyExhausted
    else s.checkCycle p.thread e.bound >>= fun _ =>
      if blocks && (s.waitAt c).generation.toNat == GENERATION_LIMIT then
        .error .waitGenerationExhausted
      else s.transferOf p src x >>= fun t =>
        if blocks && e.receiver.isSome && MAX_LOAN_DEPTH < s.loanDepth c p.thread then
          .error .loanDepth
        else .ok (f, t)

/-- `call` as its checks, then the end at once, the delivery or the queue. -/
theorem call_eq (s : State) (p : Party) (h : UInt64) (w : Words) (d : UInt64)
    (x : Option TransferArg) (sv : Bool) (now : UInt64) :
    s.call p h w d x sv now = callChecks s p h d x sv now >>= fun (f, t) =>
      if passed d now then .ok (s, .ended (.status .timeout))
      else if !sv then .ok (s, .ended (.status .peerClosed))
      else match (s.endpointAt f.object.slot.toNat).receiver with
        | some r => s.deliverAtOnce p f r w t d now
        | none => s.queueCall p f w t d now := by
  unfold State.call callChecks
  rcases checkTransferForm h x with _ | _; · rfl
  rcases s.lookupCall p h x with _ | ⟨f, src⟩; · rfl
  simp only [exc_ok_bind]; split; · rfl
  rcases s.checkCycle p.thread (s.endpointAt f.object.slot.toNat).bound with _ | _; · rfl
  simp only [exc_ok_bind]; split; · rfl
  rcases s.transferOf p src x with _ | _; · rfl
  simp only [exc_ok_bind]; split <;> rfl

/-! ## `receive` -/

/-- The checks of `receive` in their order. -/
theorem receiveChecks_eq (s : State) (p : Party) (h rs ts : UInt64) :
    s.receiveChecks p h rs ts =
      if s.caps.slots ≤ rs.toNat || s.caps.slots ≤ ts.toNat then .error .invalidSlot
      else if rs == ts then .error .sameSlot
      else (s.caps.lookupFor p.process h .receive).mapError .ofCapability >>= fun f =>
        if (s.endpointAt f.object.slot.toNat).bound != p.thread then .error .notReceiver
        else if (s.replyAt p.thread.slot.toNat).serving.isSome then .error .replyPending
        else (s.caps.checkTarget p.process rs.toNat).mapError .ofCapability >>= fun _ =>
          (s.caps.checkTarget p.process ts.toNat).mapError .ofCapability >>= fun _ => .ok f := by
  unfold State.receiveChecks
  dsimp only
  split; · rfl
  split; · rfl
  rcases (s.caps.lookupFor p.process h .receive).mapError IpcError.ofCapability with _ | f; · rfl
  simp only [exc_ok_bind]; split; · rfl
  split <;> rfl

/-- `receive` as its checks, then the end at once or the loop over the queue. -/
theorem receive_eq (s : State) (p : Party) (h d rs ts : UInt64) (sv : Bool) (now : UInt64) :
    s.receive p h d rs ts sv now = s.receiveChecks p h rs ts >>= fun f =>
      if !passed d now && sv && s.receiveBlocks f.object.slot.toNat &&
          (s.waitAt p.thread.slot.toNat).generation.toNat == GENERATION_LIMIT then
        .error .waitGenerationExhausted
      else if passed d now then .ok (s, .results (.status .timeout))
      else if !sv then .ok (s, .results (.status .peerClosed))
      else s.takeCall p f d (rs, ts) now s.threadCapacity := by
  unfold State.receive
  rcases s.receiveChecks p h rs ts with _ | _; · rfl
  simp only [exc_ok_bind]; split <;> rfl

/-! ## `reply` -/

/-- The withdrawal from a server reads of the capabilities the references of the
threads alone. -/
theorem withdrawChain_caps {s : State} {a : Krepi.Spec.Capabilities.State}
    (ha : ({ s with caps := a } : State).threadRef = s.threadRef) (r : Nat) (now : UInt64) :
    ({ s with caps := a } : State).withdrawChain r now =
      (s.withdrawChain r now).map fun s1 => { s1 with caps := a } := by
  have hr : ∀ i, Krepi.Spec.BudgetLedger.threadRef a.objects i =
      Krepi.Spec.BudgetLedger.threadRef s.caps.objects i := congrFun ha
  unfold State.withdrawChain
  rw [show ({ s with caps := a } : State).chainOf r = s.chainOf r from rfl]
  rcases (s.chainOf r).getLast? with _ | j; · rfl
  simp only [State.withLedger, State.threadRef, State.table, hr]
  rcases s.ledger.finish _ with _ | l; · rfl
  simp only [exc_ok_bind, State.requeue, State.charge, State.withLedger, State.contextOwner,
    State.threadRef, State.table, State.threadAt, hr]
  rcases s.dispatch with _ | d; · rfl
  by_cases hb : (d.thread == j && (s.threads.getD j .fresh).run == .running) = true
  · simp only [hb, ↓reduceIte]
    rcases l.account _ with _ | _ <;> simp only [Except.map, hr]
  · simp only [hb]; rfl

/-- `reply` after its lookup, in the order of the code: the check of the call,
the close of the capability, and the end of the call on the state without it. -/
theorem reply_eq {s : State} {p : Party} {h : UInt64} {f : Found}
    {a : Krepi.Spec.Capabilities.State} (hf : s.caps.lookupFor p.process h .reply = .ok f)
    (hc : s.caps.close p.process h = .ok a)
    (ha : ({ s with caps := a } : State).threadRef = s.threadRef) (w : Words) (now : UInt64) :
    s.reply p h w now =
      if (s.replyAt f.object.slot.toNat).call == .delivered &&
          (s.replyAt f.object.slot.toNat).generation == f.badge then
        (({ s with caps := a } : State).withdrawChain p.thread.slot.toNat now).map fun s1 =>
          ((replyTail s1 f.object.slot.toNat p.thread.slot.toNat w).enqueue f.object.slot.toNat,
            .status .success)
      else .error .replyGone := by
  unfold State.reply
  simp only [hf, Except.mapError, exc_ok_bind]
  cases (s.replyAt f.object.slot.toNat).call == .delivered &&
    (s.replyAt f.object.slot.toNat).generation == f.badge
  · rfl
  simp only [withdrawChain_caps ha]
  cases hw : s.withdrawChain p.thread.slot.toNat now with
  | error e => rfl
  | ok s1 =>
    show Except.mapError _ (s1.caps.close p.process h) >>= _ = _
    rw [(IpcLedgerLemmas.withdrawChain_frame hw).1, hc]; rfl

/-! ## `settle`, `reply_deleted` and `drain_step` -/

/-- The end of the wait of thread slot `i` by its call: of the queued call, of the
delivered call, or without a call of the receive. -/
def endLive (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) (wake : Bool)
    (now : UInt64) : Except IpcError State :=
  match (s.replyAt i).call with
  | .queued => .ok (s.endQueued i r p wake)
  | .delivered => s.endDelivered i r p wake now
  | .none => .ok (s.endReceive i r p wake)

theorem settle_eq (s : State) (t : ObjectRef) (o : SettleOutcome) (now : UInt64) :
    s.settle t o now = s.resolveThread t >>= fun i =>
      if (s.replyAt i).call = .none ∧ (s.waitAt i).kind ≠ .receive then .ok (s, .none)
      else (endLive s i o.results o.pause o.wakes now).map (·, .settled) := by
  unfold State.settle endLive
  rcases s.resolveThread t with _ | i; · rfl
  simp only [exc_ok_bind]
  cases (s.replyAt i).call
  · by_cases hk : (s.waitAt i).kind = .receive <;> simp [hk, Except.map] <;> rfl
  · rfl
  · cases s.endDelivered i o.results o.pause o.wakes now <;> rfl

/-- A step of the drain ends the wait that `drained?` finds, where a receiver has
no call and the first caller a queued one. -/
theorem drainStep_eq {s : State} {ep : ObjectRef}
    (hr : ∀ r, (s.endpointAt ep.slot.toNat).receiver = some r → (s.replyAt r).call = .none)
    (hq : ∀ c, (s.endpointAt ep.slot.toNat).first = some c → (s.replyAt c).call = .queued)
    (now : UInt64) :
    s.drainStep ep now = s.resolveEndpoint ep >>= fun i =>
      match drained? s ep with
      | some j => (endLive s j (some (.status .peerClosed)) none true now).map (·, .more)
      | none => .ok (s, .drained (s.endpointAt i).bound) := by
  unfold State.drainStep drained? endLive
  cases hi : s.resolveEndpoint ep with
  | error e => rfl
  | ok i =>
  obtain rfl : i = ep.slot.toNat := by
    unfold State.resolveEndpoint at hi; split at hi <;> simp_all
  simp only [exc_ok_bind]
  rcases hv : (s.endpointAt ep.slot.toNat).receiver with _ | r
  · rcases hf : (s.endpointAt ep.slot.toNat).first with _ | c
    · rcases hs : s.servedCall? ep ep.slot.toNat with _ | c
      · rfl
      have hd : (s.replyAt c).call = .delivered := by
        unfold State.servedCall? at hs
        dsimp only at hs
        split at hs
        · split at hs <;> simp_all
        · cases hs
      simp only [hd]
      cases s.endDelivered c (some (.status .peerClosed)) none true now <;> rfl
    · simp only [hq c hf]; rfl
  · simp only [hr r hv]; rfl

end Krepi.Proofs.Ipc.Refinement.SpecLemmas
