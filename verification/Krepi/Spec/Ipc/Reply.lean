module

public import Krepi.Spec.Ipc.Call

/-!
# IPC: the reply, the end of a delivered call and the deletion of a reply
capability

`ipc::reply` and `ipc::reply_deleted` of the contract's entry table
(`docs/domains/ipc-waits/ipc/contract.md`), with the rules of `Replies`,
`Budget lending`, `Settlement of a call` and `Check and execute`, and the end
of a delivered call, which `reply`, `settle`, `reply_deleted` and
`drain_step` share.

**Withdrawal before the wake.** Every end of a delivered call withdraws the
context that the call lent, in the write set that ends it, before it writes
the caller's results and makes the caller ready: when its receiver holds the
context that a thread lent to it, a step `finish` of the composed layer of
the budget-ledger component withdraws the receiver and each thread further
along the delivered calls that holds it, at most `MAX_LOAN_DEPTH`, and
`scheduler::requeue` of the last thread withdrawn charges its dispatch when
it runs; when the receiver has lost that context to the end of a call
upstream, the end withdraws nothing and requeues no thread, and makes no
step of that layer. Every end of a delivered call raises the generation of
the caller's reply record by 1 and clears the `serving` of the receiver.

`reply(replier, reply, words, now)` looks up the handle `reply` for the kind
reply with REPLY, which fails with `StaleReference` once the caller has been
reaped; then it checks that the caller's call is delivered and that the
generation of its reply record equals the badge of the capability
(`ReplyGone`). It then ends the call with the reply, in one write set: the
withdrawal from the replier, the caller's wait completed with the two words,
the generation raised, the reply capability deleted with `Tables::close`,
and the caller made ready.

`reply_deleted(caller, generation, now)`, with the object and the badge of a
deleted reply capability, ends a delivered call whose reply record has that
generation with `PeerClosed`; for a capability that is not live, because its
caller has been reaped or its generation is old, it gives `none` and writes
nothing. It has no error.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)

/-! ## The withdrawal of a chain -/

/-- The threads that the withdrawal from thread slot `r` withdraws, in their
order: `r` and the threads downstream of it in the relation of the composed
layer of the budget-ledger component, at most `MAX_LOAN_DEPTH`; none when
`r` holds no context that a thread lent to it. -/
def State.chainOf (s : State) (r : Nat) : List Nat :=
  if s.holdsLoan r then s.ledger.chain r MAX_LOAN_DEPTH else []

/-- The withdrawal of the context of the call served by thread slot `r`: when
`r` holds a lent context, a step `finish` of the composed layer of the
budget-ledger component and `scheduler::requeue` of the last thread
withdrawn; nothing otherwise. -/
def State.withdrawChain (s : State) (r : Nat) (now : UInt64) : Except IpcError State :=
  match (s.chainOf r).getLast? with
  | some last => do
    let s1 ← s.withLedger fun l => l.finish (s.threadRef r)
    s1.requeue last now
  | none => .ok s

/-- The keys of the withdrawal from thread slot `r`: the slots of the threads
withdrawn and of the lender of `r`, and the items of the charge of a
requeue. -/
def State.withdrawKeys (s : State) (r : Nat) : List Key :=
  match s.chainOf r with
  | [] => []
  | ch => (ch ++ (List.range s.ledger.lentTo.length).filter (s.ledger.lentAt · == some r)).map
      .thread ++ s.chargeKeys

/-! ## The end of a delivered call -/

/-- The thread slot of the server of the delivered call of thread slot `c`:
the bound thread of the endpoint of its wait, the only thread that receives
from it. -/
def State.serverOf (s : State) (c : Nat) : Nat :=
  (s.endpointAt (s.waitAt c).source.slot.toNat).bound.slot.toNat

/-- The end of the delivered call of thread slot `c` with the results `r`,
none for `Cancelled`, and the pause `p`: the withdrawal from its server; the
generation of its reply record raised by 1 and no call; the `serving` of the
server cleared; its wait completed; and the caller ready when `wake`. -/
def State.endDelivered (s : State) (c : Nat) (r : Option Results) (p : Option EntryRef)
    (wake : Bool) (now : UInt64) : Except IpcError State := do
  let v := s.serverOf c
  let s1 ← s.withdrawChain v now
  let s2 := s1.modifyReply c fun x => { x with generation := x.generation + 1, call := .none }
  let s3 := s2.modifyReply v fun x => if x.serving == some c then { x with serving := none } else x
  let s4 := s3.complete c r p
  pure (if wake then s4.enqueue c else s4)

/-- The keys of the end of a delivered call: the slots of the caller and the
server, and the items of the withdrawal. -/
def State.endDeliveredKeys (s : State) (c : Nat) : List Key :=
  .thread c :: .thread (s.serverOf c) :: s.withdrawKeys (s.serverOf c)

/-! ## `ipc::reply` -/

/-- `ipc::reply(replier, reply, words, now)`: the lookup of the reply
capability, the state and generation of the caller's call (`ReplyGone`),
then the end of the call with the reply and the close of the capability. It
gives the replier's results, success without values. -/
def State.reply (s : State) (p : Party) (h : UInt64) (words : Words) (now : UInt64) :
    Except IpcError (State × Results) := do
  let f ← (s.caps.lookupFor p.process h .reply).mapError .ofCapability
  let c := f.object.slot.toNat
  let x := s.replyAt c
  if !(x.call == .delivered && x.generation == f.badge) then throw .replyGone
  let r := p.thread.slot.toNat
  let s1 ← s.withdrawChain r now
  let s2 := (s1.complete c (some (.replied words)) none).modifyReply c fun x =>
    { x with generation := x.generation + 1, call := .none }
  let s3 := s2.modifyReply r fun x => { x with serving := none }
  let caps' ← (s3.caps.close p.process h).mapError .capability
  pure (({ s3 with caps := caps' } : State).enqueue c, .status .success)

/-- The keys of the write set of `reply`: none for a reply that fails;
otherwise the slots of the replier and of the caller, the items of the
withdrawal and of the close of the reply capability. -/
def State.replyKeys (s : State) (p : Party) (h : UInt64) (words : Words) (now : UInt64) :
    List Key :=
  match s.reply p h words now, s.caps.lookupFor p.process h .reply with
  | .ok _, .ok f =>
    .thread p.thread.slot.toNat :: .thread f.object.slot.toNat ::
      s.withdrawKeys p.thread.slot.toNat ++ (s.caps.closeKeys p.process h).map .caps
  | _, _ => []

/-! ## `ipc::reply_deleted` -/

/-- `ipc::reply_deleted(caller, generation, now)`: for a live caller whose call
is delivered with that generation, the end of the call with `PeerClosed` and
`settled`; `none` without a write otherwise. -/
def State.replyDeleted (s : State) (caller : ObjectRef) (g : UInt64) (now : UInt64) :
    Except IpcError (State × SettleResult) :=
  match s.resolveThread caller with
  | .error _ => .ok (s, .none)
  | .ok c =>
    let x := s.replyAt c
    if x.call == .delivered && x.generation == g then
      (s.endDelivered c (some (.status .peerClosed)) none true now).map (·, .settled)
    else .ok (s, .none)

/-- The keys of `reply_deleted`: none, or those of the end of the delivered
call. -/
def State.replyDeletedKeys (s : State) (caller : ObjectRef) (g : UInt64) (now : UInt64) :
    List Key :=
  match s.replyDeleted caller g now with
  | .ok (_, .settled) => s.endDeliveredKeys caller.slot.toNat
  | _ => []

end Krepi.Spec.Ipc
