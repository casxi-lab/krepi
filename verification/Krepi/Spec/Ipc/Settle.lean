module

public import Krepi.Spec.Ipc.Reply

/-!
# IPC: the settlement of a call and the drain of an endpoint

`ipc::settle` and `ipc::drain_step` of the contract's entry table
(`docs/domains/ipc-waits/ipc/contract.md`), with the rules of
`Settlement of a call`, `Release and peer closure`, `Budget lending` and
`Check and execute`.

`settle(thread, outcome, now)` resolves the thread (`WrongPool`,
`StaleReference`) and settles its live call or its waiting receive with
`Timeout`, `Cancelled` or `Revoked`, the last with the entry that
`waits::revoked` names, and gives `settled`; it gives `none` without a write
when the thread has no live call and does not wait in a receive. A
settlement of a queued call takes it out of the queue of its endpoint and
lends nothing back; of a delivered call, it withdraws the chain, raises the
caller's generation and clears the `serving` of the receiver; of a receive,
it clears the receiver of the endpoint and the slots of the receiver. Each
completes the wait, which writes the results into the saved context except
for `Cancelled` and records the pause for `Revoked`; then, except for
`Cancelled` and `Revoked`, the thread is made ready. The order of several
events of one transition is the composer's: a later settlement finds no live
call or waiting receive and changes nothing.

`drain_step(endpoint, now)` resolves the endpoint (`WrongPool`,
`StaleReference`) and settles one wait on it with `PeerClosed`, the first of
these: the receiver; else the first queued call; else the call that the
bound thread serves when it is a call to this endpoint. It gives `more`
after a settlement, and `drained` with the reference of the bound thread
when none of them remains, writing nothing.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## The end of a receive -/

/-- The end of the receive in which thread slot `r` waits, with the results
`res`, none for `Cancelled`, and the pause `p`: the receiver of its endpoint
cleared, its slots cleared, its wait completed, and the thread ready when
`wake`. -/
def State.endReceive (s : State) (r : Nat) (res : Option Results) (p : Option EntryRef)
    (wake : Bool) : State :=
  let s1 := s.modifyEndpoint (s.waitAt r).source.slot.toNat fun e =>
    if e.receiver == some r then { e with receiver := none } else e
  let s2 := (s1.modifyReply r fun x => { x with slots := none }).complete r res p
  if wake then s2.enqueue r else s2

/-- The keys of the end of a receive: the slots of the receiver and of its
endpoint. -/
def State.endReceiveKeys (s : State) (r : Nat) : List Key :=
  [.thread r, .endpoint (s.waitAt r).source.slot.toNat]

/-! ## `ipc::settle` -/

/-- `ipc::settle(thread, outcome, now)`: the resolution of the thread, then
the settlement of its queued call, its delivered call or its receive with
the outcome, or `none`. -/
def State.settle (s : State) (t : ObjectRef) (o : SettleOutcome) (now : UInt64) :
    Except IpcError (State × SettleResult) := do
  let i ← s.resolveThread t
  match (s.replyAt i).call with
  | .queued => pure (s.endQueued i o.results o.pause o.wakes, .settled)
  | .delivered => do
    let s' ← s.endDelivered i o.results o.pause o.wakes now
    pure (s', .settled)
  | .none =>
    if (s.waitAt i).kind == .receive then pure (s.endReceive i o.results o.pause o.wakes, .settled)
    else pure (s, .none)

/-- The keys of the write set of `settle`: none for a settlement that fails
or gives `none`; otherwise those of the end of the queued call, of the
delivered call or of the receive. -/
def State.settleKeys (s : State) (t : ObjectRef) (o : SettleOutcome) (now : UInt64) : List Key :=
  match s.settle t o now with
  | .ok (_, .settled) =>
    let i := t.slot.toNat
    match (s.replyAt i).call with
    | .queued => s.endQueuedKeys i
    | .delivered => s.endDeliveredKeys i
    | .none => s.endReceiveKeys i
  | _ => []

/-! ## `ipc::drain_step` -/

/-- The call that the bound thread of endpoint slot `i` serves when it is a
delivered call to the endpoint `ep`, and the bound thread is live. -/
def State.servedCall? (s : State) (ep : ObjectRef) (i : Nat) : Option Nat :=
  let b := (s.endpointAt i).bound
  match (s.replyAt b.slot.toNat).serving with
  | some c =>
    if s.liveThread b && (s.replyAt c).call == .delivered && (s.waitAt c).source == ep then some c
    else none
  | none => none

/-- `ipc::drain_step(endpoint, now)`: the resolution of the endpoint, then one
settlement with `PeerClosed` of its receiver, else of its first queued call,
else of the call that its bound thread serves, and `more`; or `drained` with
the bound thread. -/
def State.drainStep (s : State) (ep : ObjectRef) (now : UInt64) :
    Except IpcError (State × DrainResult) := do
  let i ← s.resolveEndpoint ep
  let e := s.endpointAt i
  let pc := some (Results.status .peerClosed)
  match e.receiver, e.first, s.servedCall? ep i with
  | some r, _, _ => pure (s.endReceive r pc none true, .more)
  | none, some c, _ => pure (s.endQueued c pc none true, .more)
  | none, none, some c => do
    let s' ← s.endDelivered c pc none true now
    pure (s', .more)
  | none, none, none => pure (s, .drained e.bound)

/-- The keys of the write set of `drain_step`: those of the one settlement
that it makes, none for `drained`. -/
def State.drainStepKeys (s : State) (ep : ObjectRef) : List Key :=
  let i := ep.slot.toNat
  let e := s.endpointAt i
  match s.resolveEndpoint ep, e.receiver, e.first, s.servedCall? ep i with
  | .ok _, some r, _, _ => s.endReceiveKeys r
  | .ok _, none, some c, _ => s.endQueuedKeys c
  | .ok _, none, none, some c => s.endDeliveredKeys c
  | _, _, _, _ => []

end Krepi.Spec.Ipc
