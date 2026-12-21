module

public import Krepi.Spec.Ipc.Call

/-!
# IPC: the receive and the entries of an endpoint

`ipc::receive`, `ipc::init_endpoint`, `ipc::check_receiver` and
`ipc::has_call` of the contract's entry table
(`docs/domains/ipc-waits/ipc/contract.md`), with the rules of
`Endpoint queues`, `Calls and receives`, `Bound thread`, `Delivery`,
`Capability transfer`, `Budget lending` and `Check and execute`.

`receive(receiver, endpoint, deadline, reply_slot, transfer_slot, served,
now)` makes these checks in this order and returns the first error, writing
nothing:

1. both slots are below `capability_slots` (`InvalidSlot`), and they are
   different slots (`SameSlot`);
2. the lookup of `endpoint` for the kind endpoint with RECEIVE;
3. the receiver is the bound thread of the endpoint (`NotReceiver`);
4. the receiver serves no call (`ReplyPending`);
5. each slot, the reply slot first, holds no capability (`SlotOccupied`) and
   has not retired (`GenerationExhausted` of the capabilities component);
6. when the receive would block, since its deadline has not passed, the
   endpoint is served and no queued call passes the checks of its delivery,
   the receiver's wait generation is below $2^{64} - 1$
   (`GenerationExhausted` of the waits component); to find whether it would
   block, the receive reads the queued calls and makes the checks of their
   deliveries, and writes nothing.

Then a deadline that has passed ends the receive at once with `Timeout` and
an endpoint that is not served with `PeerClosed`, each taking no call and
changing nothing; while the queue holds a call, the receive takes the first:
when the checks of its delivery pass, it is delivered and the receive
returns its results without blocking, its dispatch charged up to the loan by
`scheduler::requeue`; when they fail, the call ends with their error as its
outcome, in a transaction of its own, and the receive takes the next; with
the queue empty, the receive blocks, the receiver of the endpoint, with its
two slots in its reply record. The receive takes at most the thread
capacity of calls; a receive that has taken that many calls without an
empty queue blocks, which the states that the entries reach do not have.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found)

/-! ## The receive -/

/-- The block of the receive of `p` on the endpoint that the lookup `f` gives:
the receiver of the endpoint, its two slots in its reply record, its wait
begun with the capability of the receive, and the receiver blocked. -/
def State.blockReceive (s : State) (p : Party) (f : Found) (deadline : UInt64)
    (slots : UInt64 × UInt64) (now : UInt64) : Except IpcError (State × ReceiveReturn) := do
  let r := p.thread.slot.toNat
  let s0 := s.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := some r }
  let s1 := s0.modifyReply r fun x => { x with slots := some slots }
  let s2 ← (s1.begin r .receive f.object [f.entry] deadline).block r now
  pure (s2, .blocked)

/-- The delivery of the queued call of thread slot `c`, the first of the
queue, to the receive of `p`: out of the queue, the delivery, the source of
its transfer out of the entries of its wait, and `scheduler::requeue` of the
receiver, which runs. -/
def State.deliverQueued (s : State) (p : Party) (f : Found) (c : Nat) (slots : UInt64 × UInt64)
    (now : UInt64) : Except IpcError (State × ReceiveReturn) := do
  let r := p.thread.slot.toNat
  let x := s.replyAt c
  let s0 := s.unlinkQueue f.object.slot.toNat c
  let (s1, res) ← s0.deliver c (s.threadRef c) r p.process slots x.badge x.words x.transfer
  let s2 ← (s1.deliverWait c).requeue r now
  pure (s2, .results res)

/-- The receive takes the first queued call, at most `n` times: it delivers a
call whose checks pass, ends with their error one whose checks fail and takes
the next, and blocks once the queue is empty. -/
def State.takeCall (s : State) (p : Party) (f : Found) (deadline : UInt64)
    (slots : UInt64 × UInt64) (now : UInt64) : Nat → Except IpcError (State × ReceiveReturn)
  | 0 => s.blockReceive p f deadline slots now
  | n + 1 =>
    match (s.endpointAt f.object.slot.toNat).first with
    | none => s.blockReceive p f deadline slots now
    | some c =>
      match s.deliveryChecks c with
      | .ok () => s.deliverQueued p f c slots now
      | .error e =>
        (s.endQueued c (some (.status (.refused e))) none true).takeCall p f deadline slots now n

/-- Checks 1 to 5 of `receive`: the slots, the lookup, the binding, the
served call and the two slots of the receiver's table. It gives what the
lookup gives. -/
def State.receiveChecks (s : State) (p : Party) (endpoint replySlot transferSlot : UInt64) :
    Except IpcError Found := do
  if s.caps.slots ≤ replySlot.toNat || s.caps.slots ≤ transferSlot.toNat then throw .invalidSlot
  if replySlot == transferSlot then throw .sameSlot
  let f ← (s.caps.lookupFor p.process endpoint .receive).mapError .ofCapability
  if (s.endpointAt f.object.slot.toNat).bound != p.thread then throw .notReceiver
  if (s.replyAt p.thread.slot.toNat).serving.isSome then throw .replyPending
  (s.caps.checkTarget p.process replySlot.toNat).mapError .ofCapability
  (s.caps.checkTarget p.process transferSlot.toNat).mapError .ofCapability
  pure f

/-- Whether a receive on endpoint slot `i` would block, its deadline not
passed and the endpoint served: no queued call passes the checks of its
delivery. -/
def State.receiveBlocks (s : State) (i : Nat) : Bool :=
  (s.queue i).all fun c => !isOk (s.deliveryChecks c)

/-- `ipc::receive(receiver, endpoint, deadline, reply_slot, transfer_slot,
served, now)`: the six checks in their order, then the end at once with
`Timeout` or `PeerClosed`, or the calls of the queue taken in their order,
delivered or ended, and the block once the queue is empty. -/
def State.receive (s : State) (p : Party) (endpoint deadline replySlot transferSlot : UInt64)
    (served : Bool) (now : UInt64) : Except IpcError (State × ReceiveReturn) := do
  let f ← s.receiveChecks p endpoint replySlot transferSlot
  if !passed deadline now && served && s.receiveBlocks f.object.slot.toNat &&
      (s.waitAt p.thread.slot.toNat).generation.toNat == GENERATION_LIMIT then
    throw .waitGenerationExhausted
  if passed deadline now then return (s, .results (.status .timeout))
  if !served then return (s, .results (.status .peerClosed))
  s.takeCall p f deadline (replySlot, transferSlot) now s.threadCapacity

/-- The keys of the calls that the receive takes, at most `n`: those of each
call that it ends, then those of the delivery and the charge of its requeue,
or those of its block. -/
def State.takeCallKeys (s : State) (p : Party) (f : Found) (slots : UInt64 × UInt64) :
    Nat → List Key
  | 0 => .thread p.thread.slot.toNat :: .endpoint f.object.slot.toNat :: s.chargeKeys
  | n + 1 =>
    let i := f.object.slot.toNat
    match (s.endpointAt i).first with
    | none => .thread p.thread.slot.toNat :: .endpoint i :: s.chargeKeys
    | some c =>
      match s.deliveryChecks c with
      | .ok () =>
        .endpoint i :: s.endQueuedKeys c ++
          s.deliverKeys c (s.threadRef c) p.thread.slot.toNat p.process slots
            (s.replyAt c).transfer ++ s.chargeKeys
      | .error e =>
        s.endQueuedKeys c ++
          (s.endQueued c (some (.status (.refused e))) none true).takeCallKeys p f slots n

/-- The keys of the write sets of `receive`: none for a receive that fails or
ends at once; otherwise those of the calls that it takes. -/
def State.receiveKeys (s : State) (p : Party) (endpoint deadline replySlot transferSlot : UInt64)
    (served : Bool) (now : UInt64) : List Key :=
  match s.receive p endpoint deadline replySlot transferSlot served now,
      s.receiveChecks p endpoint replySlot transferSlot with
  | .ok _, .ok f =>
    if passed deadline now || !served then []
    else s.takeCallKeys p f (replySlot, transferSlot) s.threadCapacity
  | _, _ => []

/-! ## `init_endpoint`, `check_receiver` and `has_call` -/

/-- `ipc::init_endpoint(endpoint, thread)`: it resolves `thread` (`WrongPool`,
`StaleReference`), and writes the slot of `endpoint` with `bound` the
reference of the thread, an empty queue and no receiver. The creation
component calls it in the write set that occupies the slot of the endpoint,
so its slot is not resolved here; `bound` has no other writer. -/
def State.initEndpoint (s : State) (endpoint thread : ObjectRef) : Except IpcError State := do
  let _ ← s.resolveThread thread
  pure (s.setEndpoint endpoint.slot.toNat ⟨thread, none, none, none⟩)

/-- The keys of `init_endpoint`: the endpoint slot. -/
def initEndpointKeys (endpoint : ObjectRef) : List Key := [.endpoint endpoint.slot.toNat]

/-- `ipc::check_receiver(endpoint, thread)`: it resolves the endpoint
(`WrongPool`, `StaleReference`), and refuses a thread that is not its bound
thread (`NotReceiver`). It writes nothing. -/
def State.checkReceiver (s : State) (endpoint thread : ObjectRef) : Except IpcError Unit := do
  let i ← s.resolveEndpoint endpoint
  if (s.endpointAt i).bound != thread then throw .notReceiver

/-- `ipc::has_call(endpoint)`: it resolves the endpoint (`WrongPool`,
`StaleReference`), and gives whether its queue holds a call. It writes
nothing. -/
def State.hasCall (s : State) (endpoint : ObjectRef) : Except IpcError Bool := do
  let i ← s.resolveEndpoint endpoint
  pure (s.endpointAt i).first.isSome

end Krepi.Spec.Ipc
