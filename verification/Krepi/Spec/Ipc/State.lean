module

public import Krepi.Spec.Ipc.Basic
public import Krepi.Spec.Capabilities.Transfer

/-!
# IPC: endpoints, reply records, the state and its local abstraction

The fields of an endpoint slot (`Endpoint queues`) and of the reply record of
each thread (`Replies`), the state on which the entries of the component act,
the keys of the items that the write entries change (`Check and execute`),
the queue of an endpoint, and the functions of the waits and scheduler
components that the entries call, written on a local abstraction of their
state.

The state is that of this component composed with the state of the
capabilities component, whose object table is the one on which every
reference resolves and whose capability tables hold the handles of the
entries, and with the state of the composed layer of the budget-ledger
component, its ledger, its records by thread slot and its two relations,
the creator of each thread and the thread to which each thread has lent its
context. The object table of that layer holds the thread pool that its
transitions occupy and release; that it agrees with the thread pool of the
object table of the capabilities state is an invariant of the composition,
not a definition here. The specifications of these two components are
imported and not changed.

**Local abstraction.** Beside the fields of this component, each thread slot
holds a projection of the state of the waits and scheduler components on
this component, only of the fields that the entries read or write: the wait
record of the thread with its kind, its endpoint, its entries, its
generation, its deadline, its pause and its links in the queue of an
endpoint; the result registers of its saved context, as the completion of a
wait writes them; and its scheduling state, running, ready or blocked. The
state holds the dispatch of the executing CPU: the thread that runs, the
start of its dispatch and the owner of the context at its start, the
parameters of the charge of its stop. These fields are the projection of the
state of the waits and scheduler components on this component; the order of
the operations of different components within a transition and the
quiescence of the kernel are not in it. The functions `waits::begin`,
`waits::deliver`, `waits::complete` and `waits::source_ready`, and
`scheduler::block`, `scheduler::enqueue` and `scheduler::requeue`, are
written on this projection below; the deadline table, the run queues, the
wait sets beyond whether the bound thread waits on its wait set with an
endpoint registered, and the reports of their completions are not modelled.
A wait of the waits component that is not of this page, on a notification or
a sleep, is the kind `other`.

A list of slots is an input as its type admits it: a slot number beyond its
length holds the cleared endpoint or the fresh thread slot, and a write
there changes nothing; on the states that `State.init` builds every list
holds the capacity of its pool. The entries take the references of threads
and endpoints, and read and write their slots by the slot numbers of those
references.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.BudgetLedger (Class)

/-! ## Endpoints and reply records -/

/-- The fields of this component in the slot of an endpoint
(`Endpoint queues`): the reference of the bound thread, the first and the
last thread of the queue of calls, and the receiver, the bound thread while
it waits in a receive. Threads are named by their thread slots. -/
structure Endpoint where
  bound : ObjectRef
  first : Option Nat
  last : Option Nat
  receiver : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The endpoint fields of a slot that `init_endpoint` has not written. -/
def Endpoint.cleared : Endpoint := ⟨⟨0, 0, 0⟩, none, none, none⟩

/-- `ipc::ReplyRecord`: the reply record of a thread with the fields of
`Replies`: the generation of its replies, from 1; the state of its call; the
badge, the words and the transfer of a queued call; the reply slot and the
transfer slot while it waits in a receive; and the caller whose delivered
call it serves, by thread slot. -/
structure ReplyRecord where
  generation : UInt64
  call : CallState
  badge : UInt64
  words : Words
  transfer : Option QueuedTransfer
  slots : Option (UInt64 × UInt64)
  serving : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The reply record of a new thread: generation 1 and no call (`Replies`,
Reuse of a thread slot). -/
def ReplyRecord.fresh : ReplyRecord := ⟨1, .none, 0, ⟨0, 0⟩, none, none, none⟩

/-! ## The local abstraction of waits and scheduling -/

/-- The kind of the wait of a thread, as this component reads it: none, a
call, a receive, a wait on its wait set with the endpoints registered in it,
or another wait of the waits component, on a notification or a sleep. -/
inductive WaitKind where
  | none
  | call
  | receive
  | waitSet (endpoints : List ObjectRef)
  | other
  deriving DecidableEq, Repr, Inhabited

/-- The wait record of a thread, the fields that this component reads or
writes: the kind; the endpoint of a call or a receive; the entry references
through which it waits; the generation of its last wait that blocked; the
deadline, 0 for none; the entry whose removal ends a pause by revocation; and
its links in the queue of an endpoint, by thread slot. -/
structure WaitRecord where
  kind : WaitKind
  source : ObjectRef
  entries : List EntryRef
  generation : UInt64
  deadline : UInt64
  pause : Option EntryRef
  prev : Option Nat
  next : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The wait record of a new thread: no wait, the generation 0, the deadline
0 and no pause. -/
def WaitRecord.fresh : WaitRecord := ⟨.none, ⟨0, 0, 0⟩, [], 0, 0, none, none, none⟩

/-- The scheduling state of a thread, as this component reads it: running,
the current thread; ready; or blocked, which here also stands for a thread
that the scheduler has not admitted or has removed. -/
inductive RunState where
  | running
  | ready
  | blocked
  deriving DecidableEq, Repr, Inhabited

/-- The dispatch of the executing CPU: the thread slot of the current thread,
the start of its dispatch or of its last charge, and the owner of the
context of the dispatch, the parameters of `ledger::charge` at its stop. -/
structure Dispatch where
  thread : Nat
  since : UInt64
  owner : ObjectRef
  deriving DecidableEq, Repr, Inhabited

/-- A thread slot as this component sees it: its reply record, the projection
of its wait record and of its scheduling state, and the result registers of
its saved context, none until a completion of this component writes them. -/
structure ThreadSlot where
  reply : ReplyRecord
  wait : WaitRecord
  run : RunState
  results : Option Results
  deriving DecidableEq, Repr, Inhabited

/-- A thread slot as a new thread has it. -/
def ThreadSlot.fresh : ThreadSlot := ⟨.fresh, .fresh, .blocked, none⟩

/-! ## The state -/

/-- The state of the component: the state of the capabilities component with
its object table, the state of the composed layer of the budget-ledger
component, the endpoint fields of each endpoint slot and the thread slots by
slot number, and the dispatch of the executing CPU, none while no thread
runs. -/
structure State where
  caps : Capabilities.State
  ledger : BudgetLedger.Composed
  endpoints : List Endpoint
  threads : List ThreadSlot
  dispatch : Option Dispatch
  deriving DecidableEq, Repr, Inhabited

/-- The object table on which the references resolve. -/
def State.table (s : State) : ObjectTable := s.caps.objects

/-- The thread capacity of the capacity record. -/
def State.threadCapacity (s : State) : Nat := s.table.capacity .thread

/-- The endpoint fields of endpoint slot `i`. -/
def State.endpointAt (s : State) (i : Nat) : Endpoint := s.endpoints.getD i .cleared

/-- Thread slot `i`. -/
def State.threadAt (s : State) (i : Nat) : ThreadSlot := s.threads.getD i .fresh

/-- The reply record of thread slot `i`. -/
def State.replyAt (s : State) (i : Nat) : ReplyRecord := (s.threadAt i).reply

/-- The wait record of thread slot `i`. -/
def State.waitAt (s : State) (i : Nat) : WaitRecord := (s.threadAt i).wait

/-- The state with endpoint slot `i` replaced by `e`. -/
def State.setEndpoint (s : State) (i : Nat) (e : Endpoint) : State :=
  { s with endpoints := s.endpoints.set i e }

/-- The state with endpoint slot `i` changed by `f`. -/
def State.modifyEndpoint (s : State) (i : Nat) (f : Endpoint → Endpoint) : State :=
  s.setEndpoint i (f (s.endpointAt i))

/-- The state with thread slot `i` changed by `f`. -/
def State.modifyThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) : State :=
  { s with threads := s.threads.set i (f (s.threadAt i)) }

/-- The state with the reply record of thread slot `i` changed by `f`. -/
def State.modifyReply (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) : State :=
  s.modifyThread i fun t => { t with reply := f t.reply }

/-- The state with the wait record of thread slot `i` changed by `f`. -/
def State.modifyWait (s : State) (i : Nat) (f : WaitRecord → WaitRecord) : State :=
  s.modifyThread i fun t => { t with wait := f t.wait }

/-- The reference of thread slot `i` at the generation of its slot. -/
def State.threadRef (s : State) (i : Nat) : ObjectRef := BudgetLedger.threadRef s.table i

/-- The reference of the process that an entry reference names: the process
pool, its process slot and the generation of its process. -/
def State.processOf (s : State) (e : EntryRef) : ObjectRef :=
  ⟨s.table.number .process, e.process, e.epoch⟩

/-- The resolution of a thread reference: its slot number, or the error of
`resolve` of the objects component, `WrongPool` or `StaleReference`. -/
def State.resolveThread (s : State) (r : ObjectRef) : Except IpcError Nat :=
  match s.table.resolve r .thread with
  | .ok _ => .ok r.slot.toNat
  | .error e => .error (.ofObject e)

/-- The resolution of an endpoint reference: its slot number, or the error of
`resolve` of the objects component. -/
def State.resolveEndpoint (s : State) (r : ObjectRef) : Except IpcError Nat :=
  match s.table.resolve r .endpoint with
  | .ok _ => .ok r.slot.toNat
  | .error e => .error (.ofObject e)

/-- Whether a thread reference is live. -/
def State.liveThread (s : State) (r : ObjectRef) : Bool :=
  match s.table.resolve r .thread with
  | .ok _ => true
  | .error _ => false

/-- The owner of the context of thread slot `i`: the owner of its source, or
the thread itself without one (the budget-ledger contract, Terms). -/
def State.contextOwner (s : State) (i : Nat) : ObjectRef :=
  match (s.ledger.state.recordAt i).source with
  | some src => src.owner
  | none => s.threadRef i

/-- Whether thread slot `i` holds a context that a thread has lent to it, in
the relation of the composed layer of the budget-ledger component. -/
def State.holdsLoan (s : State) (i : Nat) : Bool := s.ledger.lentTo.any (· == some i)

/-- The state after `ObjectTable::new`, `Tables::new` and the boot of the
composed layer of the budget-ledger component: every endpoint slot cleared
and every thread slot fresh, no dispatch. -/
def State.init (caps : Capabilities.State) (ledger : BudgetLedger.Composed) : State :=
  ⟨caps, ledger, List.replicate (caps.objects.capacity .endpoint) .cleared,
    List.replicate (caps.objects.capacity .thread) .fresh, none⟩

/-! ## The queue of an endpoint -/

/-- The threads of a queue from thread slot `i`, following the `next` links,
at most `n`. -/
def State.queueFrom (s : State) : Nat → Option Nat → List Nat
  | 0, _ => []
  | _, none => []
  | n + 1, some i => i :: s.queueFrom n (s.waitAt i).next

/-- The queue of calls of endpoint slot `i`, in its order, at most the thread
capacity. -/
def State.queue (s : State) (i : Nat) : List Nat :=
  s.queueFrom s.threadCapacity (s.endpointAt i).first

/-- The thread slot `c` at the tail of the queue of endpoint slot `i`: its
links, the `next` of the former last thread, and the `first` and `last` of
the endpoint (`Endpoint queues`, Queue of calls). -/
def State.pushQueue (s : State) (i c : Nat) : State :=
  let e := s.endpointAt i
  let s1 := match e.last with
    | some l => s.modifyWait l fun w => { w with next := some c }
    | none => s
  let s2 := s1.modifyWait c fun w => { w with prev := e.last, next := none }
  s2.setEndpoint i
    { e with first := if e.last.isNone then some c else e.first, last := some c }

/-- The thread slot `c` taken out of the queue of endpoint slot `i`, wherever
it is: the links of its neighbours, or the `first` or `last` of the endpoint,
and its own links cleared. -/
def State.unlinkQueue (s : State) (i c : Nat) : State :=
  let w := s.waitAt c
  let s1 := match w.prev with
    | some p => s.modifyWait p fun x => { x with next := w.next }
    | none => s.modifyEndpoint i fun e => { e with first := w.next }
  let s2 := match w.next with
    | some n => s1.modifyWait n fun x => { x with prev := w.prev }
    | none => s1.modifyEndpoint i fun e => { e with last := w.prev }
  s2.modifyWait c fun x => { x with prev := none, next := none }

/-! ## Keys of the items that the write entries change -/

/-- The items of a write set (`Check and execute`): a thread slot, which
holds the reply record, the wait record, the scheduling state, the result
registers and the budget record of its thread, with its loan in the relation
of the budget-ledger layer; an endpoint slot; the scheduler record, which
holds the dispatch; the class ledger of a class; and an item of the
capabilities component. -/
inductive Key where
  | thread (i : Nat)
  | endpoint (i : Nat)
  | dispatch
  | classLedger (k : Class)
  | caps (k : Capabilities.Key)
  deriving DecidableEq, Repr, Inhabited

/-- The items of the capabilities component among `keys`. -/
def Key.capsKeys (keys : List Key) : List Capabilities.Key :=
  keys.filterMap fun
    | .caps k => some k
    | _ => none

/-- The items of the budget-ledger component among `keys`: the thread slots
and the class ledgers. -/
def Key.ledgerKeys (keys : List Key) : List BudgetLedger.Key :=
  keys.filterMap fun
    | .thread i => some (.slot i)
    | .classLedger k => some (.classLedger k)
    | _ => none

/-- Whether `s'` equals `s` outside the items of `keys`: the state of the
capabilities component outside its items; the state of the budget-ledger
component outside its items, with its object table; the creator relation;
the loan of every thread slot outside `keys`; the number of endpoint and
thread slots; every endpoint slot and thread slot outside `keys`; and the
dispatch unless the scheduler record is among them. -/
def State.SameOutside (keys : List Key) (s s' : State) : Prop :=
  Capabilities.State.SameOutside (Key.capsKeys keys) s.caps s'.caps ∧
    BudgetLedger.State.SameOutside (Key.ledgerKeys keys) s.ledger.state s'.ledger.state ∧
    s'.ledger.creator = s.ledger.creator ∧ s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
    (∀ i, Key.thread i ∉ keys → s'.ledger.lentAt i = s.ledger.lentAt i) ∧
    s'.endpoints.length = s.endpoints.length ∧ s'.threads.length = s.threads.length ∧
    (∀ i, Key.endpoint i ∉ keys → s'.endpointAt i = s.endpointAt i) ∧
    (∀ i, Key.thread i ∉ keys → s'.threadAt i = s.threadAt i) ∧
    (Key.dispatch ∉ keys → s'.dispatch = s.dispatch)

/-! ## The functions of the waits component -/

/-- `waits::begin` for thread slot `i`: the wait of the kind with its
endpoint, its entries and its deadline, at the next generation, without a
pause or links (the waits contract, Wait records, Beginning). Its check of
the generation is the entry's. -/
def State.begin (s : State) (i : Nat) (k : WaitKind) (src : ObjectRef) (entries : List EntryRef)
    (deadline : UInt64) : State :=
  s.modifyWait i fun w =>
    { w with kind := k, source := src, entries := entries, generation := w.generation + 1,
             deadline := deadline, pause := none, prev := none, next := none }

/-- `waits::deliver` for thread slot `i`: the source of the transfer of its
queued call removed from its entries, which keep the capability of the
call. -/
def State.deliverWait (s : State) (i : Nat) : State :=
  s.modifyWait i fun w => { w with entries := w.entries.take 1 }

/-- `waits::complete` for thread slot `i`: its wait ended, out of every
queue, with the result registers `r` written into its saved context, none
for `Cancelled`, and the pause `p` recorded, for `Revoked`. Its check of the
generation is the composer's; this component completes only a wait that it
finds pending. -/
def State.complete (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) : State :=
  s.modifyThread i fun t =>
    { t with wait := { t.wait with kind := .none, pause := p, prev := none, next := none },
             results := r.orElse fun _ => t.results }

/-- `scheduler::enqueue` of thread slot `i`: ready. -/
def State.enqueue (s : State) (i : Nat) : State :=
  s.modifyThread i fun t => { t with run := .ready }

/-- `waits::source_ready` with the endpoint `ep` and the bound thread `b`,
with `scheduler::enqueue` of the thread that it gives: when `b` waits on its
wait set with `ep` registered, its wait completed and the thread ready;
nothing otherwise. The report of the completion is the waits component's. -/
def State.sourceReady (s : State) (ep : ObjectRef) (b : Nat) : State :=
  match (s.waitAt b).kind with
  | .waitSet eps =>
    if eps.contains ep then
      (s.modifyWait b fun w => { w with kind := .none, prev := none, next := none }).enqueue b
    else s
  | _ => s

/-! ## The functions of the scheduler that charge -/

/-- A transition of the composed layer of the budget-ledger component on the
state: its error carried. -/
def State.withLedger (s : State)
    (f : BudgetLedger.Composed → Except BudgetLedger.StepError BudgetLedger.Composed) :
    Except IpcError State :=
  match f s.ledger with
  | .ok c => .ok { s with ledger := c }
  | .error e => .error (.ledger e)

/-- The charge of the dispatch `d` up to `now`, `ledger::charge(thread,
owner, since, now)`: a step `account` of the composed layer of the
budget-ledger component. -/
def State.charge (s : State) (d : Dispatch) (now : UInt64) : Except IpcError State :=
  s.withLedger fun c => c.account (.charge (s.threadRef d.thread) d.owner d.since now)

/-- `scheduler::block(now)` of thread slot `i`, the current thread: the stop
of its dispatch, charged, and the thread blocked. A thread that is not the
current one is only blocked. -/
def State.block (s : State) (i : Nat) (now : UInt64) : Except IpcError State :=
  let stop : Except IpcError State :=
    match s.dispatch with
    | some d =>
      if d.thread == i then (s.charge d now).map fun s' => { s' with dispatch := none }
      else .ok s
    | none => .ok s
  stop.map fun s1 => s1.modifyThread i fun t => { t with run := .blocked }

/-- `scheduler::requeue(thread, now)` of thread slot `i` after a loan or a
withdrawal changed its context: for the current thread, the charge of its
dispatch up to `now` and the dispatch continued from `now` on its new
context; a ready thread moves to the queue of its new effective class, which
is not modelled, and charges nothing; a blocked thread is not requeued. -/
def State.requeue (s : State) (i : Nat) (now : UInt64) : Except IpcError State :=
  match s.dispatch with
  | some d =>
    if d.thread == i && (s.threadAt i).run == .running then
      (s.charge d now).map fun s1 => { s1 with dispatch := some ⟨i, now, s1.contextOwner i⟩ }
    else .ok s
  | none => .ok s

/-- The keys of a charge of the dispatch: the scheduler record, the thread
slot of the current thread and of the owner of its context, and the class
ledger of the class of the owner. -/
def State.chargeKeys (s : State) : List Key :=
  match s.dispatch with
  | some d =>
    [.dispatch, .thread d.thread, .thread d.owner.slot.toNat,
      .classLedger (s.ledger.state.recordAt d.owner.slot.toNat).cls]
  | none => [.dispatch]

end Krepi.Spec.Ipc
