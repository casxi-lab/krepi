module

public import Krepi.Spec.Ipc.Receive
public import Krepi.Spec.Ipc.Settle

/-!
# IPC: the shared fields as transactions that hold a token

The three shared rows of the contract's `State fields`
(`docs/domains/ipc-waits/ipc/contract.md`):

- the `bound` of each endpoint, read-only after the creation of the
  endpoint, under the token of the endpoint, which the creation holds in the
  write set that occupies its slot and so in `init_endpoint`;
- the queue, `first` and `last`, and the `receiver` of each endpoint, under
  the token of the endpoint, which every call, receive, settlement and drain
  step on it holds;
- the `serving` of the reply record of each thread, under the token of the
  thread slot of the server, which the delivery that sets it and the end of
  the call that clears it hold, with the token of the endpoint of the call.

The other fields of the reply record are per-thread: the CPU that runs the
thread owns them, and while the thread waits in a call or a receive the
token of the endpoint of its wait covers them, which every access to the
record then holds. So a settlement, a reply and a drain step, which read and
write the record of a waiting thread, hold the token of its endpoint. The
items of the other components, the capability tables, the object table, the
budget records and the waits and scheduling states, are covered by their
own tokens, which their specifications state (`Krepi.Spec.Objects.Tokens`,
`Krepi.Spec.Capabilities.Tokens`, `Krepi.Spec.BudgetLedger.Tokens`).

Every entry is here a transaction that takes, during its checks, the tokens
of the keys that it names and releases them after its write-back. A
transaction whose tokens do not cover one of its keys is not enabled and
gives none. With one CPU the executing CPU holds every token,
`Tokens.executing`, so every transaction is the entry itself.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)

/-! ## Tokens -/

/-- A token of a shared field: that of endpoint slot `i`, or that of the
thread slot `i` of a server. -/
inductive TokenKey where
  | endpoint (i : Nat)
  | server (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds: the endpoint slots and the thread
slots of servers. -/
structure Tokens where
  endpoint : Nat → Bool
  server : Nat → Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, fun _ => true⟩

/-- The tokens of a transaction that holds none. -/
def Tokens.empty : Tokens := ⟨fun _ => false, fun _ => false⟩

/-- Whether the tokens cover a key. -/
def Tokens.covers (tok : Tokens) : TokenKey → Bool
  | .endpoint i => tok.endpoint i
  | .server i => tok.server i

/-- A transaction under tokens: the result of the entry when the tokens cover
every key that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (keys : List TokenKey) (result : α) : Option α :=
  if keys.all tok.covers then some result else none

/-! ## The tokens of the entries -/

/-- The tokens of the end of the wait of thread slot `i`: the endpoint of its
wait and, for a delivered call, the thread slot of its server. -/
def State.waitTokens (s : State) (i : Nat) : List TokenKey :=
  .endpoint (s.waitAt i).source.slot.toNat ::
    if (s.replyAt i).call == .delivered then [.server (s.serverOf i)] else []

/-- The tokens of `call`: the endpoint that its lookup gives and, for a
delivery at once, the thread slot of the receiver; none when the lookup
fails. -/
def State.callTokens (s : State) (p : Party) (endpoint : UInt64) (transfer : Option TransferArg) :
    List TokenKey :=
  match s.lookupCall p endpoint transfer with
  | .ok (f, _) =>
    let i := f.object.slot.toNat
    .endpoint i :: ((s.endpointAt i).receiver.map .server).toList
  | .error _ => []

/-- The tokens of `receive`: the endpoint that its lookup gives and the
thread slot of the receiver, the server of a delivery; none when the lookup
fails. -/
def State.receiveTokens (s : State) (p : Party) (endpoint : UInt64) : List TokenKey :=
  match s.caps.lookupFor p.process endpoint .receive with
  | .ok f => [.endpoint f.object.slot.toNat, .server p.thread.slot.toNat]
  | .error _ => []

/-- The tokens of `reply`: the endpoint of the wait of the caller that its
lookup names and the thread slot of the replier; none when the lookup
fails. -/
def State.replyTokens (s : State) (p : Party) (h : UInt64) : List TokenKey :=
  match s.caps.lookupFor p.process h .reply with
  | .ok f => [.endpoint (s.waitAt f.object.slot.toNat).source.slot.toNat,
      .server p.thread.slot.toNat]
  | .error _ => []

/-! ## The entries under tokens -/

/-- `init_endpoint` under tokens: the token of the endpoint. -/
def State.initEndpointUnder (tok : Tokens) (s : State) (endpoint thread : ObjectRef) :
    Option (Except IpcError State) :=
  tok.hold [.endpoint endpoint.slot.toNat] (s.initEndpoint endpoint thread)

/-- `call` under tokens. -/
def State.callUnder (tok : Tokens) (s : State) (p : Party) (endpoint : UInt64) (words : Words)
    (deadline : UInt64) (transfer : Option TransferArg) (served : Bool) (now : UInt64) :
    Option (Except IpcError (State × CallReturn)) :=
  tok.hold (s.callTokens p endpoint transfer) (s.call p endpoint words deadline transfer served now)

/-- `receive` under tokens. -/
def State.receiveUnder (tok : Tokens) (s : State) (p : Party)
    (endpoint deadline replySlot transferSlot : UInt64) (served : Bool) (now : UInt64) :
    Option (Except IpcError (State × ReceiveReturn)) :=
  tok.hold (s.receiveTokens p endpoint)
    (s.receive p endpoint deadline replySlot transferSlot served now)

/-- `reply` under tokens. -/
def State.replyUnder (tok : Tokens) (s : State) (p : Party) (h : UInt64) (words : Words)
    (now : UInt64) : Option (Except IpcError (State × Results)) :=
  tok.hold (s.replyTokens p h) (s.reply p h words now)

/-- `settle` under tokens: those of the end of the wait of the thread. -/
def State.settleUnder (tok : Tokens) (s : State) (t : ObjectRef) (o : SettleOutcome)
    (now : UInt64) : Option (Except IpcError (State × SettleResult)) :=
  tok.hold (s.waitTokens t.slot.toNat) (s.settle t o now)

/-- `reply_deleted` under tokens: those of the end of the wait of the
caller. -/
def State.replyDeletedUnder (tok : Tokens) (s : State) (caller : ObjectRef) (g now : UInt64) :
    Option (Except IpcError (State × SettleResult)) :=
  tok.hold (s.waitTokens caller.slot.toNat) (s.replyDeleted caller g now)

/-- `drain_step` under tokens: the token of the endpoint and that of the slot
of its bound thread, the server of a call that the step may end. -/
def State.drainStepUnder (tok : Tokens) (s : State) (ep : ObjectRef) (now : UInt64) :
    Option (Except IpcError (State × DrainResult)) :=
  tok.hold [.endpoint ep.slot.toNat, .server (s.endpointAt ep.slot.toNat).bound.slot.toNat]
    (s.drainStep ep now)

/-- `check_receiver` under tokens: the token of the endpoint. -/
def State.checkReceiverUnder (tok : Tokens) (s : State) (endpoint thread : ObjectRef) :
    Option (Except IpcError Unit) :=
  tok.hold [.endpoint endpoint.slot.toNat] (s.checkReceiver endpoint thread)

/-- `has_call` under tokens: the token of the endpoint. -/
def State.hasCallUnder (tok : Tokens) (s : State) (endpoint : ObjectRef) :
    Option (Except IpcError Bool) :=
  tok.hold [.endpoint endpoint.slot.toNat] (s.hasCall endpoint)

end Krepi.Spec.Ipc

/-! ## Witnesses

Theorems that witness that the transactions under tokens neither always run
nor never run: with the tokens of the executing CPU, `settle` and
`drain_step` are the entries themselves, on every state and every input;
without the tokens of their keys, they are not enabled. -/

namespace Krepi.Spec.Ipc.TokenWitnesses

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)

/-- With every token, `settle` and `drain_step` under tokens are the
entries. -/
theorem executingEnables (s : State) (t ep : ObjectRef) (o : SettleOutcome) (now : UInt64) :
    s.settleUnder Tokens.executing t o now = some (s.settle t o now) ∧
      s.drainStepUnder Tokens.executing ep now = some (s.drainStep ep now) :=
  ⟨ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl), rfl⟩

/-- Without the token of the endpoint, `settle` and `drain_step` are not
enabled. -/
theorem missingTokenDisables (s : State) (t ep : ObjectRef) (o : SettleOutcome)
    (now : UInt64) :
    s.settleUnder Tokens.empty t o now = none ∧ s.drainStepUnder Tokens.empty ep now = none :=
  ⟨rfl, rfl⟩

end Krepi.Spec.Ipc.TokenWitnesses
