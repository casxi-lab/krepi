module

public import Krepi.Spec.Ipc.Walk

/-!
# IPC: the call and the delivery

`ipc::call` of the contract's entry table
(`docs/domains/ipc-waits/ipc/contract.md`), with the rules of
`Calls and receives`, `Delivery`, `Results`, `Calls to oneself and cycles`,
`Badges and sender identity`, `Capability transfer`, `Budget lending` and
`Check and execute`; the delivery of a call, which `call` and `receive`
share; and the end of a queued call, which `receive`, `settle` and
`drain_step` share.

`call(caller, endpoint, words, deadline, transfer, served, now)` makes these
checks in this order and returns the first error, writing nothing:

1. the transfer: its rights mask is well formed (`InvalidRights`), and a move
   does not name as its source the handle of the call itself
   (`SelfTransfer`);
2. the lookups of `endpoint`, for the kind endpoint with SEND, and of the
   source of a transfer, for any kind with GRANT and the requested rights;
   when both fail, the error of the earlier place in the order of errors
   decides, and at the same place that of `endpoint`;
3. the caller's reply generation is below $2^{64} - 1$ (`ReplyExhausted`);
4. `SelfCall` and `Cycle`, the walk of `Krepi.Spec.Ipc.Walk`;
5. when the call would block its caller, since its deadline has not passed
   and the endpoint is served, the caller's wait generation is below
   $2^{64} - 1$ (`GenerationExhausted` of the waits component);
6. the new path of the transferred capability holds at most `MAX_DEPTH`
   references (`DepthExceeded`); and, when the call would be delivered at
   once, the depth of its loan is at most `MAX_LOAN_DEPTH` (`LoanDepth`).

Then a deadline that has passed ends the call at once with `Timeout`, an
endpoint that is not served with `PeerClosed`, each changing nothing; a
receiver that waits takes the call at once, and the caller blocks waiting
for the reply; otherwise the call joins the tail of the queue, `source_ready`
completes the bound thread when it waits on its wait set with the endpoint
registered, and the caller blocks.

**Delivery.** The delivery of the call of C to the receiver R is one
transaction, whose checks are those of `Tables::reserve` for a transfer and
of `ledger::lend` for the loan: it installs the reply capability into R's
reply slot, with the reference of C, REPLY and the generation of C's reply
record; reserves and commits a transfer into R's transfer slot; lends C's
context to R, a step `deliver` of the composed layer of the budget-ledger
component; sets C's reply record to delivered and R's `serving` to C; and
gives R its results. The caller is named by the reference of its thread,
which the delivery takes as the object of the reply capability. A write
entry of another component that fails in the write phase, which the
contract has never happen, gives its error carried.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Entry Found)
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH lentContext)

/-- Whether a result of an entry is not an error. -/
def isOk : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## The checks of a call -/

/-- Check 1: the rights mask of a transfer is well formed (`InvalidRights`),
and a move does not name the handle of the call as its source
(`SelfTransfer`). -/
def checkTransferForm (endpoint : UInt64) : Option TransferArg → Except IpcError Unit
  | none => .ok ()
  | some t =>
    if !Capabilities.Rights.wellFormed t.rights.toNat then .error .invalidRights
    else if t.mode == .move && t.source == endpoint then .error .selfTransfer
    else .ok ()

/-- Check 2: the lookup of `endpoint` for the kind endpoint with SEND, and of
the source of a transfer for any kind with GRANT and the requested rights,
in the caller's table. When both fail, the error of the earlier place
decides, and at the same place that of `endpoint`. It gives what the lookup
of the endpoint gives and the slot and entry of the source. -/
def State.lookupCall (s : State) (p : Party) (endpoint : UInt64) :
    Option TransferArg → Except IpcError (Found × Option (Nat × Entry))
  | none =>
    match s.caps.lookupFor p.process endpoint .call with
    | .ok f => .ok (f, none)
    | .error e => .error (.ofCapability e)
  | some t =>
    match s.caps.lookupFor p.process endpoint .call,
        s.caps.resolveHandle p.process t.source (.source t.rights.toNat) with
    | .ok f, .ok x => .ok (f, some x)
    | .error e, .ok _ => .error (.ofCapability e)
    | .ok _, .error e => .error (.ofCapability e)
    | .error a, .error b => .error ((IpcError.ofCapability a).first (.ofCapability b))

/-- The handle of the entry that an entry reference names, in the table of
its process. -/
def handleOf (r : EntryRef) : UInt64 := Capabilities.Handle.make r.slot.toNat r.generation.toNat

/-- The transfer that a call keeps: the entry reference of its source, which
`newPath` of the capabilities component gives with the check of the depth of
the new path (`DepthExceeded`), the rights and the mode. -/
def State.transferOf (s : State) (p : Party) :
    Option (Nat × Entry) → Option TransferArg → Except IpcError (Option QueuedTransfer)
  | some (si, se), some t =>
    match s.caps.newPath p.process si se with
    | .ok (r, _) => .ok (some ⟨r, t.rights, t.mode⟩)
    | .error e => .error (.ofCapability e)
  | _, _ => .ok none

/-- The depth of the loan of the context of thread slot `c` with the
reference `r` at its delivery (`ledger::lend`, check 3). -/
def State.loanDepth (s : State) (c : Nat) (r : ObjectRef) : Nat :=
  (lentContext r (s.ledger.state.recordAt c)).2

/-! ## The delivery -/

/-- The capability side of a delivery on the capabilities state `caps`, with
the keys of its items: `Tables::install` of the reply capability into the
reply slot of R's process `rp`, with the reference `cr` of C, REPLY and the
reply generation `g`; and for a transfer, `Tables::reserve` from the table
of the process of its source into R's transfer slot and `Tables::commit`. It
gives the handle of the reply capability and of the received capability, 0
without one. -/
def deliverCaps (caps : Capabilities.State) (procOf : EntryRef → ObjectRef) (rp cr : ObjectRef)
    (slots : UInt64 × UInt64) (g : UInt64) (t : Option QueuedTransfer) :
    Except Capabilities.CapabilityError
      (Capabilities.State × UInt64 × UInt64 × List Capabilities.Key) := do
  let (c1, rh) ← caps.install rp slots.1 .reply cr REPLY_RIGHTS g
  let k1 := Capabilities.State.installKeys rp slots.1 .reply cr
  match t with
  | none => pure (c1, rh, 0, k1)
  | some t =>
    let sender := procOf t.source
    let k2 := c1.reserveKeys sender (handleOf t.source) rp slots.2
    let (c2, res) ← c1.reserve sender (handleOf t.source) t.rights t.mode rp slots.2
    let k3 := c2.commitKeys res
    let (c3, th) ← c2.commit res
    pure (c3, rh, th, k1 ++ k2 ++ k3)

/-- The delivery of the call of thread slot `c`, with the thread reference
`cr`, to the receiver in thread slot `r` of the process `rp`, into its reply
and transfer slots, with the badge, the words and the transfer of the call:
the capability side, the loan of C's context to R, C's call delivered and
R's `serving` C. It gives the receiver's results. -/
def State.deliver (s : State) (c : Nat) (cr : ObjectRef) (r : Nat) (rp : ObjectRef)
    (slots : UInt64 × UInt64) (badge : UInt64) (words : Words) (t : Option QueuedTransfer) :
    Except IpcError (State × Results) := do
  let (caps', rh, th, _) ←
    (deliverCaps s.caps s.processOf rp cr slots (s.replyAt c).generation t).mapError .capability
  let s1 ← { s with caps := caps' }.withLedger fun l => l.deliver cr (s.threadRef r)
  let s2 := s1.modifyReply c fun x =>
    { x with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }
  let s3 := s2.modifyReply r fun x => { x with serving := some c, slots := none }
  pure (s3, .received rh badge words th)

/-- The keys of a delivery: the slots of C and R, the items of the
capability side and the slot of R, whose budget record the loan writes. -/
def State.deliverKeys (s : State) (c : Nat) (cr : ObjectRef) (r : Nat) (rp : ObjectRef)
    (slots : UInt64 × UInt64) (t : Option QueuedTransfer) : List Key :=
  .thread c :: .thread r ::
    match deliverCaps s.caps s.processOf rp cr slots (s.replyAt c).generation t with
    | .ok (_, _, _, ks) => ks.map .caps
    | .error _ => []

/-- The checks of the delivery of the queued call of thread slot `c` by a
receive: for a transfer, those of `Tables::reserve` on its source, as
`Lookup` states it with GRANT and the requested rights, and on the depth of
its new path; and the depth of the loan. They write nothing. -/
def State.deliveryChecks (s : State) (c : Nat) : Except IpcError Unit := do
  match (s.replyAt c).transfer with
  | none => pure ()
  | some t =>
    let sender := s.processOf t.source
    match s.caps.resolveHandle sender (handleOf t.source) (.source t.rights.toNat) with
    | .error e => throw (.ofCapability e)
    | .ok (si, se) =>
      match s.caps.newPath sender si se with
      | .error e => throw (.ofCapability e)
      | .ok _ => pure ()
  if MAX_LOAN_DEPTH < s.loanDepth c (s.threadRef c) then throw .loanDepth

/-! ## The end of a queued call -/

/-- The end of the queued call of thread slot `c` with the results `r`, none
for `Cancelled`, and the pause `p`: out of the queue of its endpoint, its
reply record without a call, its wait completed, and the thread ready when
`wake`. It lends nothing and withdraws nothing. -/
def State.endQueued (s : State) (c : Nat) (r : Option Results) (p : Option EntryRef)
    (wake : Bool) : State :=
  let s1 := s.unlinkQueue (s.waitAt c).source.slot.toNat c
  let s2 := s1.modifyReply c fun x =>
    { x with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }
  let s3 := s2.complete c r p
  if wake then s3.enqueue c else s3

/-- The keys of the end of a queued call: its slot, its endpoint and its
neighbours in the queue. -/
def State.endQueuedKeys (s : State) (c : Nat) : List Key :=
  let w := s.waitAt c
  .thread c :: .endpoint w.source.slot.toNat :: (w.prev.toList ++ w.next.toList).map .thread

/-! ## `ipc::call` -/

/-- The delivery of a call at once to the receiver in thread slot `r` that
waits: the delivery, with the slots that R's receive named and R's process,
the process of the entry of its wait; R's receive ended with its results and
R ready; the caller's wait begun, without the source of its transfer; and
the caller blocked. -/
def State.deliverAtOnce (s : State) (p : Party) (f : Found) (r : Nat) (words : Words)
    (t : Option QueuedTransfer) (deadline now : UInt64) :
    Except IpcError (State × CallReturn) := do
  let c := p.thread.slot.toNat
  let rp := ((s.waitAt r).entries.head?.map s.processOf).getD default
  let slots := (s.replyAt r).slots.getD (0, 0)
  let (s1, res) ← s.deliver c p.thread r rp slots f.badge words t
  let s2 := ((s1.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := none }).complete
    r (some res) none).enqueue r
  let s3 := s2.begin c .call f.object [f.entry] deadline
  let s4 ← s3.block c now
  pure (s4, .blocked)

/-- A call that joins the tail of the queue: the caller's reply record with
its badge, words and transfer; its wait begun with the capability of the
call and the source of its transfer; the queue; `source_ready` of the bound
thread; and the caller blocked. -/
def State.queueCall (s : State) (p : Party) (f : Found) (words : Words)
    (t : Option QueuedTransfer) (deadline now : UInt64) :
    Except IpcError (State × CallReturn) := do
  let c := p.thread.slot.toNat
  let i := f.object.slot.toNat
  let s1 := s.modifyReply c fun x =>
    { x with call := .queued, badge := f.badge, words := words, transfer := t }
  let entries := f.entry :: (t.map (·.source)).toList
  let s2 := (s1.begin c .call f.object entries deadline).pushQueue i c
  let s3 := s2.sourceReady f.object (s.endpointAt i).bound.slot.toNat
  let s4 ← s3.block c now
  pure (s4, .blocked)

/-- `ipc::call(caller, endpoint, words, deadline, transfer, served, now)`:
the six checks in their order, then the end at once with `Timeout` or
`PeerClosed`, the delivery at once, or the queue. -/
def State.call (s : State) (p : Party) (endpoint : UInt64) (words : Words) (deadline : UInt64)
    (transfer : Option TransferArg) (served : Bool) (now : UInt64) :
    Except IpcError (State × CallReturn) := do
  checkTransferForm endpoint transfer
  let (f, src) ← s.lookupCall p endpoint transfer
  let c := p.thread.slot.toNat
  if (s.replyAt c).generation.toNat == GENERATION_LIMIT then throw .replyExhausted
  let e := s.endpointAt f.object.slot.toNat
  s.checkCycle p.thread e.bound
  let blocks := !passed deadline now && served
  if blocks && (s.waitAt c).generation.toNat == GENERATION_LIMIT then
    throw .waitGenerationExhausted
  let t ← s.transferOf p src transfer
  if blocks && e.receiver.isSome && MAX_LOAN_DEPTH < s.loanDepth c p.thread then throw .loanDepth
  if passed deadline now then return (s, .ended (.status .timeout))
  if !served then return (s, .ended (.status .peerClosed))
  match e.receiver with
  | some r => s.deliverAtOnce p f r words t deadline now
  | none => s.queueCall p f words t deadline now

/-- The keys of the write set of `call`: none for a call that fails or ends
at once; for a delivery at once, the slots of the caller, of the receiver and
of the endpoint, the items of the delivery and of the charge of the caller's
block; for a call that queues, the slots of the caller, of the endpoint, of
the former last caller of the queue and of the bound thread, and the items
of the charge. -/
def State.callKeys (s : State) (p : Party) (endpoint : UInt64) (words : Words) (deadline : UInt64)
    (transfer : Option TransferArg) (served : Bool) (now : UInt64) : List Key :=
  match s.call p endpoint words deadline transfer served now, s.lookupCall p endpoint transfer with
  | .ok (_, .blocked), .ok (f, src) =>
    let c := p.thread.slot.toNat
    let i := f.object.slot.toNat
    let e := s.endpointAt i
    let t := (s.transferOf p src transfer).toOption.join
    match e.receiver with
    | some r =>
      let rp := ((s.waitAt r).entries.head?.map s.processOf).getD default
      .endpoint i :: s.deliverKeys c p.thread r rp ((s.replyAt r).slots.getD (0, 0)) t ++
        s.chargeKeys
    | none => .thread c :: .endpoint i :: .thread e.bound.slot.toNat :: e.last.toList.map .thread ++
        s.chargeKeys
  | _, _ => []

end Krepi.Spec.Ipc
