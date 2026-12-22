module

public import Krepi.Spec.Waits.Align
public import Krepi.Spec.Capabilities.Revoke
public import Krepi.SpecTests.Ipc.Builder

/-!
# Waits: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors
of the `waits` component, built as the contract's `Legacy test vectors` section
writes them (`docs/domains/ipc-waits/waits/contract.md`, Notation and
Fixtures). Many of its rows drive calls and receives beside the waits of that
page, so the tests drive both specifications at once: `Joint` is a state of
this component with a state of the IPC component, which holds the budget
ledger, the endpoints and the scheduling state of the threads as well, over one
state of the capabilities component.

**The two parts of a step.** An entry of this component writes the waits part;
the projection of the records of the waits of this page (`State.ipcWait`) then
goes into the IPC part, the thread that the entry gives is made ready there
with `enqueue`, and the caller that it blocks is blocked there with `block`,
which charges its dispatch. An entry of the IPC component writes the IPC part;
`Joint.follow` then makes on the waits part the calls that the IPC contract
composes into that entry, `complete` for each wait that it ended, `deliver` for
a queued call that it delivered, `begin` for a wait that it began and
`source_ready` for a call that it queued, and writes the links of the queued
calls, which are that component's. Every step ends with the check that both
parts hold one state of the capabilities component and that the IPC part holds
the projection of every wait record (`State.Aligned`); a step after which they
do not gives `misaligned`, so no test passes on two parts that disagree. The
projection never writes the record of a call or of a receive, so for those the
check compares what two specifications computed.

**The composers.** The steps of a case that are not entries are compositions
that the contract gives to its composers: `expire`, the loop of the dispatch at
the start of a transition; `kill`, the part of a kill in the waits of a
thread, with the end of its dispatch; `releaseNotification` and
`releaseEndpoint`, the drains before a release and the release; `revokeBy`, one
call of `revoke` with the scan and the settlements of a pending transition or
the ends of the pauses of a step; and `reap` and `respawn`, the teardown of a
table with the release of the slots of its process and thread, and a new
process and thread in them. The writes of the other components are those of the
builder of the IPC tests.

A fixture of threads T1 to Tn has the root's thread in thread slot 0 and each
other thread in the slot of its number, the thread of the process of the
process slot of the same number, admitted by the root at 0. The object table,
its pool numbers 1 to 6 in the order of `Pool` and the layers are those of the
builder of the IPC tests, with the endpoint slots and the notification slots
that the fixture names. Every saved context holds 5 in each general register
and passes `validate`.
-/

@[expose] public section

namespace Krepi.SpecTests.Waits

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef ObjectTable Record Capacities Storage Pool)
open Krepi.Spec.Waits
open Krepi.Spec.Capabilities (EntryRef RevokeResult)
open Krepi.Spec.BudgetLedger (Class PerClass)

/-! ## The joint state -/

/-- A state of this component and a state of the IPC component, over the same
state of the capabilities component. -/
structure Joint where
  waits : State
  ipc : Ipc.State
  deriving DecidableEq, Repr, Inhabited

/-- What stops a step: an error of an entry of either component, or two parts
that disagree after it. -/
inductive StepError where
  | waits (e : WaitsError)
  | ipc (e : Ipc.IpcError)
  | misaligned
  deriving DecidableEq, Repr, Inhabited

/-- An error of an operation that composes entries of both components. -/
def StepError.ofComposed : ComposedError → StepError
  | .waits e => .waits e
  | .ipc e => .ipc e

/-- The slots of the thread pool. -/
def Joint.slots (s : Joint) : List Nat := List.range s.waits.threads.length

/-- The state with the capabilities state `c` in both parts. -/
def Joint.setCaps (s : Joint) (c : Capabilities.State) : Joint :=
  ⟨{ s.waits with caps := c }, { s.ipc with caps := c }⟩

/-- The state with the value `a` when both parts hold one capabilities state
and the IPC part holds the projection of every wait record. -/
def Joint.checked (s : Joint) (a : α) : Except StepError (Joint × α) :=
  if s.waits.caps == s.ipc.caps && decide (s.waits.Aligned s.ipc) then .ok (s, a)
  else .error .misaligned

/-- Whether a kind is that of a wait of the IPC component. -/
def isIpc (k : WaitKind) : Bool := k == .call || k == .receive

/-- The threads whose wait is pending in `s` and has ended in `s'`. -/
def Joint.ended (s s' : Joint) : List Nat :=
  s.slots.filter fun t => (s.waits.waitAt t).kind != .none && (s'.waits.waitAt t).kind == .none

/-! ## Entries of this component -/

/-- The projection of the records of the waits of this page written into the
IPC part: of every thread that waits in no call or receive in either part. -/
def Joint.project (s : Joint) : Joint :=
  { s with ipc := s.slots.foldl (fun i t =>
      let there := match (s.ipc.waitAt t).kind with
        | .call | .receive => true
        | _ => false
      if there || isIpc (s.waits.waitAt t).kind then i
      else i.modifyWait t fun _ => s.waits.ipcWait t) s.ipc }

/-- The effect of an entry of this component that gives `r`: its state, the
projection of its records and the thread that `ready` names made ready. -/
def Joint.own (s : Joint) (r : Except WaitsError (State × α)) (ready : α → Option ObjectRef) :
    Except StepError (Joint × α) := do
  let (w, a) ← r.mapError .waits
  let s1 := ({ s with waits := w } : Joint).project
  let i := match ready a with
    | some t => s1.ipc.enqueue t.slot.toNat
    | none => s1.ipc
  ({ s1 with ipc := i } : Joint).checked a

/-! ## Entries of the IPC component -/

/-- The outcome that the IPC component passes to `complete` with the results
that it writes. -/
def outcomeOf (r : Ipc.Results) : Outcome :=
  match r.x0 with
  | .success => .success (.registers r.x1 r.x2 r.x3 r.x4 r.x5)
  | .timeout => .timeout
  | .peerClosed => .peerClosed
  | .refused .loanDepth => .refused .loanDepth
  | .refused _ => .refused .staleReference
  | .revoked => .revoked default []

/-- The links of every queued call as the IPC state `i` has them, which that
component writes into the records. -/
def linkCalls (w : State) (i : Ipc.State) : State :=
  (List.range w.threads.length).foldl (fun w t =>
    if (w.waitAt t).kind == .call then
      w.modifyWait t fun x => { x with queue := ⟨(i.waitAt t).prev, (i.waitAt t).next⟩ }
    else w) w

/-- The calls of this component's entries that an entry of the IPC component
composes, on the waits part, when it goes from the IPC part to `i` at `now`:
`complete` for each call or receive that it ended, with the results that it
wrote, with `Revoked` and the pause that it recorded, or with `Cancelled` for
a thread that it left blocked without one; `deliver` for each queued call that
it delivered; `begin` for each wait that it began, with the endpoint, the
entries and the deadline of its record; and `source_ready` for each call that
it queued, with the bound thread of its endpoint. -/
def Joint.follow (s : Joint) (i : Ipc.State) (now : UInt64) : Except StepError Joint := do
  let ts := s.slots
  let w := linkCalls { s.waits with caps := i.caps } i
  let ended := ts.filter fun t => isIpc (w.waitAt t).kind && (i.waitAt t).kind == .none
  let w ← ended.foldlM (fun w t => do
    let o := match (i.waitAt t).pause with
      | some e => Outcome.revoked e []
      | none =>
        if (i.threadAt t).run == .ready then outcomeOf ((i.threadAt t).results.getD default)
        else .cancelled
    pure (← (w.complete (w.threadRef t) (w.waitAt t).generation o).mapError .waits).1) w
  let delivered := ts.filter fun t =>
    (s.ipc.replyAt t).call == .queued && (i.replyAt t).call == .delivered
  let w ← delivered.foldlM (fun w t => (w.deliver (w.threadRef t)).mapError .waits) w
  let begun := ts.filter fun t => (i.waitAt t).generation != (s.ipc.waitAt t).generation
  let w ← begun.foldlM (fun w t => do
    let x := i.waitAt t
    let k := if x.kind == .call then IpcWait.call else .receive
    (w.begin (w.threadRef t) k x.source (x.entries.headD default) x.entries[1]? x.deadline
      now).mapError .waits) w
  let queued := begun.filter fun t => (i.replyAt t).call == .queued
  let w ← queued.foldlM (fun w t => do
    let ep := (i.waitAt t).source
    pure (← (w.sourceReady ep (i.endpointAt ep.slot.toNat).bound).mapError .waits).1)
      (linkCalls w i)
  pure ⟨w, i⟩

/-- The effect of an entry of the IPC component at `now` that gives `r`. -/
def Joint.compose (s : Joint) (now : UInt64) (r : Except Ipc.IpcError (Ipc.State × α)) :
    Except StepError (Joint × α) := do
  let (i, a) ← r.mapError .ipc
  (← s.follow i now).checked a

/-- The effect of a write of the other components, on the IPC part, which holds
their states. -/
def Joint.other (s : Joint) (r : Except Ipc.IpcError (Ipc.State × α)) :
    Except StepError (Joint × α) := do
  let (i, a) ← r.mapError .ipc
  (Joint.mk { s.waits with caps := i.caps } i).checked a

/-! ## Entries by a thread -/

/-- The thread of thread slot `i` with its process. -/
def party (s : Joint) (i : Nat) : Party := ⟨s.waits.threadRef i, Ipc.processRef s.ipc i⟩

/-- Thread slot `i` the current thread from `now`, unless it is already. -/
def Joint.runAt (s : Joint) (i : Nat) (now : UInt64) : Joint :=
  { s with ipc := Ipc.runAt s.ipc i now }

/-- `scheduler::block` of thread slot `i` at `now` when its call blocks. -/
def blockCaller (i : Nat) (now : UInt64) :
    Joint × WaitReturn → Except StepError (Joint × WaitReturn)
  | (s, .blocked) => do
    pure ({ s with ipc := ← (s.ipc.block i now).mapError .ipc }, .blocked)
  | x => .ok x

/-- `signal` by thread slot `i` through `h`, which first makes it the current
thread. -/
def signalBy (s : Joint) (i : Nat) (h bits now : UInt64) :
    Except StepError (Joint × Option ObjectRef) :=
  let s := s.runAt i now
  s.own (s.waits.signal (.handle (party s i) h) bits) id

/-- `signal` of the notification `n` by the kernel. -/
def kernelSignal (s : Joint) (n : ObjectRef) (bits : UInt64) :
    Except StepError (Joint × Option ObjectRef) :=
  s.own (s.waits.signal (.reference n) bits) id

/-- `wait` by thread slot `i` through `h` at `now`. -/
def waitBy (s : Joint) (i : Nat) (h deadline now : UInt64) :
    Except StepError (Joint × WaitReturn) := do
  let s := s.runAt i now
  blockCaller i now (← s.own (s.waits.wait (party s i) h deadline now) fun _ => none)

/-- `sleep` by thread slot `i` at `now`. -/
def sleepBy (s : Joint) (i : Nat) (deadline now : UInt64) :
    Except StepError (Joint × WaitReturn) := do
  let s := s.runAt i now
  blockCaller i now (← s.own (s.waits.sleep (party s i) deadline now) fun _ => none)

/-- The operation `wait_set_add` by thread slot `i`, with `check_receiver` on the
IPC part for an endpoint. -/
def addSourceBy (s : Joint) (i : Nat) (position h : UInt64) : Except StepError (Joint × Unit) := do
  let w ← (s.waits.addSource s.ipc (party s i) position h).mapError .ofComposed
  s.own (.ok (w, ())) fun _ => none

/-- `wait_set_remove` by thread slot `i`. -/
def removeSourceBy (s : Joint) (i : Nat) (position : UInt64) : Except StepError (Joint × Unit) :=
  s.own ((s.waits.waitSetRemove (party s i) position).map (·, ())) fun _ => none

/-- The operation `wait_set_wait` by thread slot `i` at `now`: `sources`, for each
endpoint that it gives `has_call` on the IPC part, then the entry with the
answers. -/
def waitSetWaitBy (s : Joint) (i : Nat) (deadline now : UInt64) :
    Except StepError (Joint × WaitReturn) := do
  let s := s.runAt i now
  let queued ← (s.waits.sources (party s i)).mapM fun
    | some ep => (s.ipc.hasCall ep).mapError .ipc
    | none => pure false
  blockCaller i now
    (← s.own (s.waits.waitSetWait (party s i) deadline queued now) fun _ => none)

/-- `call` by thread slot `i` through `h` at `now`. -/
def callBy (s : Joint) (i : Nat) (h w0 w1 deadline now : UInt64)
    (t : Option Ipc.TransferArg := none) : Except StepError (Joint × Ipc.CallReturn) :=
  s.compose now (Ipc.callBy s.ipc i h ⟨w0, w1⟩ deadline now t)

/-- `receive` by thread slot `i` through `h` at `now`, into the reply slot 4 and
the transfer slot 5. -/
def receiveBy (s : Joint) (i : Nat) (h deadline now : UInt64) :
    Except StepError (Joint × Ipc.ReceiveReturn) :=
  s.compose now (Ipc.receiveBy s.ipc i h deadline 4 5 now)

/-- `reply` by thread slot `i` through `h` at `now`. -/
def replyBy (s : Joint) (i : Nat) (h w0 w1 now : UInt64) : Except StepError (Joint × Ipc.Results) :=
  s.compose now (Ipc.replyBy s.ipc i h ⟨w0, w1⟩ now)

/-! ## The composers -/

/-- The end of the wait of the thread `t` of generation `g` with the outcome
`o`: `complete` for a wait of this page, and for a wait of the IPC component
`ipc::settle` with `o'`. -/
def settleWait (s : Joint) (t : ObjectRef) (g : UInt64) (o : Outcome) (o' : Ipc.SettleOutcome)
    (now : UInt64) : Except StepError Joint :=
  if isIpc (s.waits.waitAt t.slot.toNat).kind then
    (s.compose now (s.ipc.settle t o' now)).map (·.1)
  else (s.own (s.waits.complete t g o) id).map (·.1)

/-- The expiry at `now`, at most `n` settlements: the threads whose waits it
ends, in their order. -/
def expireFrom (s : Joint) (now : UInt64) : Nat → Except StepError (Joint × List Nat)
  | 0 => .ok (s, [])
  | n + 1 =>
    match s.waits.firstDeadline with
    | some e =>
      if passed e.deadline now then do
        let (s, ts) ← expireFrom (← settleWait s e.thread e.generation e.outcome .timeout now) now n
        pure (s, e.thread.slot.toNat :: ts)
      else .ok (s, [])
    | none => .ok (s, [])

/-- The expiry at `now` at the start of a transition (`Deadlines and sleep`,
Expiry first). -/
def expire (s : Joint) (now : UInt64) :
    Except StepError (Joint × List Nat) := expireFrom s now s.slots.length

/-- The kill of the thread of thread slot `i` at `now`: `cancel`, or
`ipc::settle` with `Cancelled` for a wait of the IPC component, and the stop of
its dispatch with `scheduler::remove`; with whether the kill ended a wait or a
pause. -/
def kill (s : Joint) (i : Nat) (now : UInt64) : Except StepError (Joint × Bool) := do
  let r := s.waits.threadRef i
  let s1 ← if isIpc (s.waits.waitAt i).kind then
      (s.compose now (s.ipc.settle r .cancelled now)).map (·.1)
    else (s.own ((s.waits.cancel r).map (·, ())) fun _ => none).map (·.1)
  let p ← (s1.ipc.block i now).mapError .ipc
  pure ({ s1 with ipc := p }, s1.waits != s.waits)

/-- The calls of `drain` until it gives none, at most `n`: the threads whose
waits they end, in their order. -/
def drainAll (s : Joint) (target : DrainTarget) : Nat → Except StepError (Joint × List Nat)
  | 0 => .ok (s, [])
  | n + 1 => do
    match ← s.own (s.waits.drain target) id with
    | (s, some t) =>
      let (s, ts) ← drainAll s target n
      pure (s, t.slot.toNat :: ts)
    | (s, none) => pure (s, [])

/-- The release of the notification `n` by the destruction of its owner: its
drain, then its slot released and its fields cleared. -/
def releaseNotification (s : Joint) (n : ObjectRef) : Except StepError (Joint × List Nat) := do
  let (s, ts) ← drainAll s (.notification n) (s.slots.length + 1)
  let t ← (Ipc.release s.ipc.caps.objects .notification n).mapError .ipc
  let s := s.setCaps ({ s.ipc.caps with objects := t }.setCount .notification n.slot.toNat 0)
  ({ s with waits := s.waits.modifyNotification n.slot.toNat fun _ => .cleared }).checked ts

/-- The steps `ipc::drain_step` of the endpoint `ep` at `now`, at most `n`, and
the drain of its bound thread after `drained`: the threads whose waits they
end, in their order. -/
def drainEndpoint (s : Joint) (ep : ObjectRef) (now : UInt64) :
    Nat → Except StepError (Joint × List Nat)
  | 0 => .ok (s, [])
  | n + 1 => do
    match ← s.compose now (s.ipc.drainStep ep now) with
    | (s1, .more) =>
      let (s2, ts) ← drainEndpoint s1 ep now n
      pure (s2, s.ended s1 ++ ts)
    | (s1, .drained b) => drainAll s1 (.endpoint ep b) 2

/-- The release of the endpoint `ep` at `now` by the destruction of its owner:
its drains, then its slot released. -/
def releaseEndpoint (s : Joint) (ep : ObjectRef) (now : UInt64) :
    Except StepError (Joint × List Nat) := do
  let (s, ts) ← drainEndpoint s ep now (s.slots.length + 2)
  s.other ((Ipc.releaseEndpoint s.ipc ep).map (·, ts))

/-- The entry references of the capabilities that the state `c` holds and the
state `c'` does not, table by table. -/
def removedEntries (c c' : Capabilities.State) : List EntryRef :=
  (List.range c.tables.length).flatMap fun p =>
    (List.range c.slots).filterMap fun j => do
      let e ← c.entry? p j
      let r : EntryRef := ⟨UInt32.ofNat p, e.epoch, UInt16.ofNat j, e.generation⟩
      if e.filled && !c'.live r then some r else none

/-- `unpause` for the thread of the process of each capability of `rs`, those
that a step removes: the threads that it makes ready. -/
def unpauseAll (s : Joint) (rs : List EntryRef) : Except StepError (Joint × List Nat) :=
  rs.foldlM (fun (s, ts) r => do
    let i := r.process.toNat
    if s.ipc.liveThread (s.waits.threadRef i) then
      let (s, t) ← s.own (s.waits.unpause (s.waits.threadRef i) r) id
      pure (s, ts ++ t.toList.map (·.slot.toNat))
    else pure (s, ts)) (s, [])

/-- The scan of a revocation of `target` that has become pending: for each live
thread in the order of the slots, the settlement of its wait when `revoked`
names it; the threads settled. -/
def scan (s : Joint) (target : EntryRef) (now : UInt64) : Except StepError (Joint × List Nat) :=
  s.slots.foldlM (fun (s, ts) i =>
    let t := s.waits.threadRef i
    match s.waits.revoked t target with
    | .ok (some v) => do
      pure (← settleWait s t v.generation v.outcome (.revoked v.entry) now, ts ++ [i])
    | _ => .ok (s, ts)) (s, [])

/-- One call of `revoke` of `h` by thread slot `i` at `now`: for the pending
transition, the settlements of the scan; for a step, the ends of the pauses that
name a capability that it removes; the threads settled or made ready. -/
def revokeBy (s : Joint) (i : Nat) (h now : UInt64) :
    Except StepError (Joint × RevokeResult × List Nat) := do
  let s := s.runAt i now
  let p := Ipc.processRef s.ipc i
  let c := s.waits.caps
  let e := c.view p (Capabilities.Handle.slot h)
  let (c', v) ← (c.revoke p h).mapError fun e => .waits (.ofCapability e)
  let s1 := s.setCaps c'
  let (s2, ts) ← if v == .again && e.revocation != .removing then
      scan s1 (Capabilities.refAt p (Capabilities.Handle.slot h) e.generation) now
    else unpauseAll s1 (removedEntries c c')
  pure (s2, v, ts)

/-- The stop of the current dispatch at `now`, charged, its thread ready. -/
def stop (s : Joint) (now : UInt64) : Except StepError (Joint × Unit) := do
  match s.ipc.dispatch with
  | some d =>
    let i ← (s.ipc.charge d now).mapError .ipc
    pure ({ s with ipc := { i.enqueue d.thread with dispatch := none } }, ())
  | none => pure (s, ())

/-- The wait generation of thread slot `i` set to `g`, as a test sets it. -/
def setGeneration (s : Joint) (i : Nat) (g : UInt64) : Joint :=
  ({ s with waits := s.waits.modifyWait i fun w => { w with generation := g } } : Joint).project

/-- The saved context of every thread: 5 in each general register, its entry
and its stack in the EL0 window. -/
def savedContext : Context.Context :=
  { Context.Context.new 0x4000001000 0x4000200000 with x := Vector.replicate 31 5 }

/-- The EL0 window of every thread. -/
def BOUNDS : Context.Bounds := ⟨0x4000000000, 0x4000000000, 0x4000000000, 0x4000000000⟩

/-- A new thread in thread slot `i`: a fresh slot with its saved context. -/
def newThread (w : State) (i : Nat) : State :=
  w.modifyThread i fun _ => { ThreadSlot.fresh with context := savedContext }

/-- The reap of the process of process slot `i` and its thread at `now`, after
its kill: the teardown of its table, with the ends of the pauses that name a
capability that it removes, and the release of both slots, that of the thread
fresh. -/
def reap (s : Joint) (i : Nat) (now : UInt64) : Except StepError (Joint × Unit) := do
  let c := s.waits.caps
  let (s, _) ← ({ s with waits := newThread s.waits i } : Joint).other
    ((Ipc.reap s.ipc i now).map (·, ()))
  let (s, _) ← unpauseAll s (removedEntries c s.waits.caps)
  s.checked ()

/-- A new process and its thread in the slots `i` that a reap left. -/
def respawn (s : Joint) (i : Nat) :
    Except StepError (Joint × Unit) := s.other ((Ipc.respawn s.ipc i).map (·, ()))

/-! ## Fixtures -/

/-- The admission of a thread: its class, its amounts and its ceiling. -/
structure Admission where
  cls : Class
  amounts : PerClass UInt64
  ceiling : Class
  deriving DecidableEq, Repr, Inhabited

/-- A thread of the class interactive with the budget `n` and the ceiling
interactive. -/
def interactive (n : UInt64) : Admission := ⟨.interactive, ⟨0, n, 0⟩, .interactive⟩

/-- The fixture of the threads that `as` admits, with the caps `caps` of the
ledger `period=100 margin=10 epoch=0`, `endpoints` endpoint slots,
`notifications` notification slots and `slots` capability slots, or an error of
its construction. -/
def build (caps : PerClass UInt64) (as : List Admission) (endpoints notifications slots : Nat) :
    Except StepError Joint := do
  let n := UInt32.ofNat (as.length + 1)
  let r : Record := ⟨n, n, UInt32.ofNat endpoints, UInt32.ofNat notifications, 1,
    UInt32.ofNat slots, 1, 0, 0, 0, 0, 0⟩
  let c := Ipc.capsOf r
  let t ← (ObjectTable.new c 1 ⟨n.toNat, n.toNat, endpoints, notifications, 1⟩).mapError
    fun e => .ipc (.object e)
  let l ← (BudgetLedger.Ledger.new ⟨100, caps.control, caps.interactive, caps.background, 10⟩
    1000000 0).mapError fun e => .ipc (.ledger (.ledger e))
  let l ← as.zipIdx.foldlM (fun l (a, i) =>
      (Ipc.ledgerStep l (.spawn Ipc.ROOT (UInt32.ofNat (i + 1))
        (.process ⟨1, UInt32.ofNat (i + 1), 1⟩) a.cls a.amounts a.ceiling 0)).mapError .ipc)
    (← (Ipc.ledgerStep (BudgetLedger.Composed.init t l) (.bootRoot 0 0)).mapError .ipc)
  let objects ← (List.range as.length).foldlM (fun t i =>
    ((Ipc.occupy t .process (i + 1)).mapError .ipc).map (·.1)) l.state.table
  let tables ← (Capabilities.Tables.new c (n.toNat * slots)).mapError
    fun e => .ipc (.capability e)
  let caps := Capabilities.State.init objects tables
  let w := (List.range n.toNat).foldl newThread (State.init caps BOUNDS)
  pure (← (Joint.mk w (Ipc.State.init caps l)).checked ()).1

/-- The creation of a notification owned by the process of process slot `owner`
in the lowest free notification slot, its fields cleared. -/
def addNotification (s : Joint) (owner : Nat) : Except StepError (Joint × ObjectRef) := do
  let t := s.waits.table
  let some i := t.lowestFree .notification 0 (t.capacity .notification)
    | throw (.ipc (.object .poolExhausted))
  let (t', r) ← (Ipc.occupy t .notification i (.process (Ipc.processRef s.ipc owner))).mapError .ipc
  (s.setCaps { s.waits.caps with objects := t' }).checked r

/-- The creation of an endpoint owned by the process of process slot `i` with
its thread bound. -/
def addEndpoint (s : Joint) (i : Nat) :
    Except StepError (Joint × ObjectRef) := s.other (Ipc.addEndpoint s.ipc i i)

/-- A capability of the kind `k` to `r` with the rights `rights` in slot `slot`
of the table of the process of process slot `p`. -/
def install (s : Joint) (p slot : Nat) (k : Objects.Kind) (r : ObjectRef) (rights : Nat) :
    Except StepError (Joint × UInt64) := s.other (Ipc.install s.ipc p slot k r rights)

/-- `Tables::derive` by the process of process slot `p` from `src` with the
rights `rights` and the badge `badge` into slot `slot`. -/
def derive (s : Joint) (p : Nat) (src rights slot badge : UInt64) :
    Except StepError (Joint × UInt64) :=
  s.other (Ipc.derive s.ipc p src rights slot badge)

/-- A copy of `src` of the process of process slot `p` with `rights` in slot
`slot` of the table of the process of process slot `q`. -/
def send (s : Joint) (p : Nat) (src rights : UInt64) (q slot : Nat) :
    Except StepError (Joint × UInt64) := s.other (Ipc.send s.ipc p src rights q slot)

/-- The handle `<slot>@<generation>`. -/
def h (i g : Nat) : UInt64 := Capabilities.Handle.make i g

/-- The threads of the slots 1 to `n`, each with a notification and an endpoint
that its process owns and that binds it, both in the pool slot below its number:
in its table, `0@1` its notification with SIGNAL and WAIT, `1@1` its endpoint
with RECEIVE, and `2@1` the endpoint of the next thread, that of T1 after Tn,
with SEND and the badge `badge`, derived from the capability with SEND and
GRANT and without a badge at `3@1`. -/
def ring (s : Joint) (n : Nat) (badge : UInt64) : Except StepError Joint := do
  let s ← (List.range n).foldlM (fun s i => do
    let (s, _) ← addNotification s (i + 1)
    pure (← addEndpoint s (i + 1)).1) s
  (List.range n).foldlM (fun s i => do
    let ref (p : UInt64) (j : Nat) : ObjectRef := ⟨p, UInt32.ofNat j, 1⟩
    let (s, _) ← install s (i + 1) 0 .notification (ref 4 i) 3
    let (s, _) ← install s (i + 1) 1 .endpoint (ref 3 i) 2
    let (s, src) ← install s (i + 1) 3 .endpoint (ref 3 ((i + 1) % n)) 5
    pure (← derive s (i + 1) src 1 2 badge).1) s

/-- The waits fixture (`src/waits/tests/`): the threads T0 to T3 in the slots 1
to 4 with their notifications N0 to N3 and endpoints E0 to E3 (`ring`), the
badge of a call 9. -/
def waitsFixture : Except StepError Joint := do
  ring (← build ⟨20, 50, 20⟩ (List.replicate 4 (interactive 4)) 4 4 12) 4 9

/-- The budget fixture (`budgets.rs`): the threads T0 to T2 in the slots 1 to 3,
T0 in control with 20, T1 and T2 in background with 10 each and the ceiling
control, with the notifications, endpoints and capabilities of `ring`. -/
def budgetFixture : Except StepError Joint := do
  let served : Admission := ⟨.background, ⟨0, 0, 10⟩, .control⟩
  ring (← build ⟨20, 50, 20⟩ [⟨.control, ⟨20, 0, 0⟩, .control⟩, served, served] 3 3 12) 3 9

/-- The transfer fixture (`transfers.rs`): the waits fixture, where T0 holds
`6@1` to the thread T2 with every right and `7@1` to E1 with SEND and the badge
17. -/
def transferFixture : Except StepError Joint := do
  let (s, _) ← install (← waitsFixture) 1 6 .thread ⟨2, 3, 1⟩ 15
  pure (← derive s 1 (h 3 1) 1 7 17).1

/-- The notification, object, execution and model fixtures: the threads T and U
in the slots 1 and 2, with the notifications N and N2 and an endpoint E bound
to U, all of the process of U, not of T, which waits on N; in T's table, `0@1`
to N with SIGNAL and WAIT and `1@1` to E with SEND; in U's, `0@1` to N2 with
SIGNAL and WAIT, `1@1` to E with RECEIVE and `2@1` to N with every right. -/
def pairFixture : Except StepError Joint := do
  let (s, n) ← addNotification (← build ⟨20, 50, 20⟩ [interactive 20, interactive 20] 1 2 12) 2
  let (s, n2) ← addNotification s 2
  let (s, e) ← addEndpoint s 2
  let (s, _) ← install s 1 0 .notification n 3
  let (s, _) ← install s 1 1 .endpoint e 1
  let (s, _) ← install s 2 0 .notification n2 3
  let (s, _) ← install s 2 2 .notification n 15
  pure (← install s 2 1 .endpoint e 2).1

/-- The fixture of `src/waits/tests/execution.rs`: the threads H and Q in the
slots 1 and 2, in interactive with 40 each under the caps 5/80/5, and a
notification N, `0@1` of H with WAIT. -/
def dispatchFixture : Except StepError Joint := do
  let (s, n) ← addNotification (← build ⟨5, 80, 5⟩ [interactive 40, interactive 40] 1 1 12) 2
  pure (← install s 1 0 .notification n 2).1

/-- The ABI fixture of notifications (`src/abi/notification/`): the threads R
and P in the slots 1 and 2; in R's table, `0@1` to N with WAIT and `1@1` to R
with every right; in P's, `2@1` to N with every right. -/
def abiNotificationFixture : Except StepError Joint := do
  let (s, n) ← addNotification (← build ⟨20, 50, 20⟩ [interactive 4, interactive 4] 1 2 12) 2
  let (s, _) ← install s 1 0 .notification n 2
  let (s, _) ← install s 1 1 .thread ⟨2, 1, 1⟩ 15
  pure (← install s 2 2 .notification n 15).1

/-- The ABI fixture of waits (`src/abi/waits/`): the threads T0 to T2 in the
slots 1 to 3, a notification N and the endpoints E0 to E2 bound to them; in
T0's table, `0@1` to N with WAIT, `2@1` to E1 with SEND and the badge 77 and
`1@1` to E0 with RECEIVE; in T1's, `1@1` to E1 with RECEIVE; and in T2's, `0@1`
to N with every right. -/
def abiWaitsFixture : Except StepError Joint := do
  let s ← build ⟨20, 50, 20⟩ (List.replicate 3 (interactive 4)) 3 2 12
  let (s, n) ← addNotification s 3
  let s ← [1, 2, 3].foldlM (fun s i => (addEndpoint s i).map (·.1)) s
  let (s, _) ← install s 1 0 .notification n 2
  let (s, _) ← install s 1 1 .endpoint ⟨3, 0, 1⟩ 2
  let (s, src) ← install s 1 3 .endpoint ⟨3, 1, 1⟩ 5
  let (s, _) ← derive s 1 src 1 2 77
  let (s, _) ← install s 2 1 .endpoint ⟨3, 1, 1⟩ 2
  pure (← install s 3 0 .notification n 15).1

end Krepi.SpecTests.Waits
