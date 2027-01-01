module

public import Krepi.Spec.Lifecycle.Witnesses.Steps
public import Krepi.SpecProperties.Lifecycle.Invariants
public import Krepi.Spec.Creation.Boot
public import Krepi.SpecTests.Objects.Builder
public meta import Krepi.Spec.Lifecycle.Witnesses.Steps
public meta import Krepi.SpecProperties.Lifecycle.Invariants
public meta import Krepi.Spec.Creation.Boot
public meta import Krepi.SpecTests.Objects.Builder

/-!
# Lifecycle: the builder of the specification tests

The runs of the specification tests and of the replay of the vectors of the `lifecycle`
component, with the states that they start from and the checks that every step of them passes.

**A run** (`Machine`) goes from state to state by steps (`Act`), each with its output (`Out`):

- the entries of this component, each call alone or, for `kill`, `destroy_step` and
  `acknowledge`, with the calls that take it to its result: a kill is called again after each
  `Again`, and every plan is acknowledged as executed. A creation is `State.commit`, the commit
  that calls `init`;
- the steps of the components that share the state: the creation of an endpoint and of a
  notification, the operations of the capabilities component, the calls and the waits, the expiry
  of the deadlines, the pages that a process maps and what it writes into them, and a staged
  creation. Each writes both copies of a wait record, as the operations of those components do;
- the dispatch of the thread that calls an operation, at the time of the call, when another one
  or none runs.

A run keeps every step that has changed the state, with the states before and after it, and
`Machine.sound` decides of each what the statements of the component take as a premise: before an
entry its own premises (`State.Permits`), and for every other step the seven requirements of
`State.OtherStep`; after each, the twelve invariants (`State.Holds`), which hold the eighth
requirement, and the premise on the calls and the waits (`State.PartsHold`). The two conjunctions
are beyond the default `synthInstance.maxSize`, so `invariants` and `parts` decide their members
one by one, and `holds_sound` and `partsHold_sound` give the conjunctions back.

**The fixtures** are those of the contract (`Legacy test vectors`), run from the state before the
boot. The page pool has 32 free frames, the root 19 private pages, and the time of the boot is 0.
P has the class and the ceiling interactive and the amounts 0, 20 and 10 of the creation fixture.
The other children take what that leaves: Q has 0, 10 and 5, and Q1 to Q4, and C and O of the
dispatch fixture, have 0, 5 and 2 each, since the root holds 20, 50 and 20 and keeps its own.

**The state of the creation component.** `compose` puts a state of this component together from one
of the creation component, and `project` takes the fields of the creation component back, for the
cases of its vectors that need the kill and the reap of a process.
-/

@[expose] public section

namespace Krepi.SpecTests.Lifecycle

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef Pool Limits)
open Krepi.Spec.BudgetLedger (PerClass)
open Krepi.Spec.Lifecycle
open Krepi.Spec.Lifecycle.Witnesses

/-! ## The premise and the invariants, decided -/

/-- The parts of `State.PartsHold`, each decided by itself, in their order: the thirteen of the
IPC component, the nine of the waits component, and the four on both. -/
def parts (s : State) : List Bool :=
  let i := s.ipc
  let w := s.waits
  [decide i.WellFormed, decide (i.HomesDistinct s.homeAt), decide i.QueuesLinked,
    decide (i.ReceiversWaitIn s.homeAt), decide i.CallsWait, decide i.WaitsBlock,
    decide i.ServingMatches, decide i.LoansFollowCalls, decide i.Acyclic,
    decide (i.RepliesHeldIn s.homeAt), decide (i.InFlightHeld s.homeAt), decide i.TransfersListed,
    decide i.ServersLive, decide w.WellFormed, decide w.WaiterQueuesLinked,
    decide w.DirectQueuesLinked, decide w.DeadlinesLinked, decide w.RegistrationsLinked,
    decide w.KindsMatch, decide w.SourcesDistinct, decide w.DirectWaitsOnZero,
    decide w.PausesSettled, decide s.RecordsAligned, decide s.NoneThroughMarked,
    decide s.WaitEntriesHeld, decide s.DispatchOwned]

/-- Whether the premise on the calls and the waits holds. -/
def partsHold (s : State) : Bool := (parts s).all id

theorem partsHold_sound {s : State} (h : partsHold s = true) : s.PartsHold := by
  simp only [partsHold, parts, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, c1, c2, c3, c4⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c1, c2, c3, c4⟩

/-- The members of `State.LayersHold`, each decided by itself, in their order: the four of the
layer of the first capabilities, the two of the objects component and of the budget ledger, the
eleven of the VM component, that the root is booted and admitted, and that no process has a
control usage of child processes. -/
def layers (s : State) : List Bool :=
  let v := s.vm
  [decide (Creation.FirstCaps.FirstCapsHold s.caps), decide (Creation.FirstCaps.SlotsExact s.caps),
    decide (Creation.FirstCaps.SlotLimits s.caps), decide (Creation.FirstCaps.OrdinaryOnly s.caps),
    decide s.caps.kernel.WellFormed, decide s.caps.kernel.Holds, decide s.ledger.WellFormed,
    decide s.ledger.Holds, decide v.WellFormed, decide v.RegionsDisjoint, decide v.OneHolder,
    decide v.FreeFramesZero, decide v.LeavesHeld, decide v.CommittedMapped, decide v.CountsExact,
    decide v.UsageCounted, decide v.TablesCounted, decide v.PendingSwept, decide v.CursorSettled,
    decide (s.caps.kernel.booted = true), decide (s.ledger.state.ledger.rootAdmitted = true),
    decide (∀ i < s.table.capacity .process, ((s.table.slot? .process i).all fun slot =>
      (slot.record.get .childProcesses).control == 0) = true)]

theorem layers_sound {s : State} (h : (layers s).all id = true) : s.LayersHold := by
  simp only [layers, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, b1, b2, c1, c2, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, e1, e2,
    e3⟩ := h
  exact ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩, e1,
    e2, e3⟩

/-- The twelve invariants, each decided by itself, in the order of `State.Holds`. -/
def invariants (s : State) : List Bool :=
  [decide s.WellFormed, decide s.ReasonMatches, decide s.WatchesDistinct, decide s.ChildrenLinked,
    decide s.OwnersAcyclic, decide s.ThreadsRemoved, decide s.Swept, decide s.RootAlive,
    decide s.SpacesMatch, decide s.PlansSettled, decide s.ThreadsPaired, (layers s).all id]

/-- Whether the twelve invariants hold. -/
def holds (s : State) : Bool := (invariants s).all id

theorem holds_sound {s : State} (h : holds s = true) : s.Holds := by
  simp only [holds, invariants, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, layers_sound a12⟩

/-! ## A run -/

/-- What a step of a run is: a call of an entry of this component, or a step of another
component. -/
inductive Origin where
  | entry (c : Call)
  | other
  deriving DecidableEq, Repr

/-- A step that has succeeded, with the states before and after it. -/
structure Visit where
  origin : Origin
  before : State
  after : State
  deriving DecidableEq, Repr

instance (s : State) (c : Call) : Decidable (s.Permits c) :=
  match c with
  | .init .. => inferInstance
  | .exit .. => inferInstance
  | .fault .. => inferInstance
  | .kill .. => inferInstance
  | .destroyStep .. => inferInstance
  | .acknowledge .. => inferInstance
  | .reap .. => inferInstance
  | .watch .. => inferInstance

/-- Whether the premises of a step hold and its state after is one of which the statements
speak. A call that changes nothing needs no premise. -/
def Visit.sound (v : Visit) : Bool :=
  v.before == v.after ||
    ((match v.origin with
      | .entry c => decide (v.before.Permits c)
      | .other => v.before.otherAllowed v.after) && holds v.after && partsHold v.after)

/-- A run: the state, that before the last call, the time, and the steps so far, the last one
first. -/
structure Machine where
  state : State
  prior : State
  now : UInt64
  visits : List Visit
  deriving DecidableEq, Repr, Inhabited

/-- The run that starts from the state `s`, at the time of its last dispatch. -/
def Machine.of (s : State) : Machine := ⟨s, s, (s.dispatch.map (·.since)).getD 0, []⟩

/-- Whether every step of a run is sound. -/
def Machine.sound (m : Machine) : Bool := m.visits.all Visit.sound

/-- What a step gives: what the entries of this component give, an error of theirs among it, and
for `query` its result; the error of a step of another component, by its name; a result without a
value; a handle, or the two of a creation; the results of a wait, or that it blocks; and the
threads whose waits an expiry has ended. -/
inductive Out where
  | step (x : Step)
  | refused (e : Error)
  | status (x : Status)
  | failed (name : String)
  | done
  | handle (h : UInt64)
  | handles (process thread : UInt64)
  | results (r : Waits.Results)
  | blocks
  | settled (threads : List ObjectRef)
  deriving DecidableEq, Repr

/-- A step of a test. -/
abbrev Act := Machine → Machine × Out

/-- The run after the steps `l`, with the output of each. -/
def Machine.run (m : Machine) (l : List Act) : Machine × List Out :=
  l.foldl (fun (m, outs) act => let (m, o) := act m; (m, outs ++ [o])) (m, [])

/-- `n` times the step `a`, with the output of the last one. -/
def times (n : Nat) (a : Act) : Act :=
  (List.range n).foldl (fun before _ m => a (before m).1) (·, .done)

/-- The run after the step `o` to the state `s`. -/
def Machine.next (m : Machine) (o : Origin) (s : State) : Machine :=
  { m with state := s, visits := ⟨o, m.state, s⟩ :: m.visits }

/-- The run at the time `now` with the caller `c` as the current thread, dispatched when it is
not. -/
def Machine.bring (m : Machine) (c : Ipc.Party) (now : UInt64) : Machine :=
  let t := c.thread.slot.toNat
  let m := { m with now }
  if m.state.isCurrent t then m else m.next .other (dispatch m.state t now)

/-- The call `c` of an entry, which gives `r`; `out` is its output. -/
def Machine.enter (m : Machine) (c : Call) (r : Except Error (State × α)) (out : α → Out) :
    Machine × Out :=
  let m := { m with prior := m.state }
  match r with
  | .ok (s, a) => (m.next (.entry c) s, out a)
  | .error e => (m, .refused e)

/-- A step of another component, which gives `r`, or an error by its name. -/
def Machine.other (m : Machine) (r : Except String (State × Out)) : Machine × Out :=
  let m := { m with prior := m.state }
  match r with
  | .ok (s, o) => (m.next .other s, o)
  | .error e => (m, .failed e)

/-! ## The entries of this component -/

/-- The most calls that a test makes to end an operation. -/
def MOST : Nat := 256

/-- The step `once` again after each `Again`, at most `n` times. -/
def again (once : Act) : Nat → Act
  | 0 => fun m => (m, .step .again)
  | n + 1 => fun m =>
    match once m with
    | (m, .step .again) => again once n m
    | r => r

/-- The `acknowledge` of a plan of the destruction of `target`. -/
def acknowledge (target : ObjectRef) : Act := fun m =>
  m.enter (.acknowledge target) (m.state.acknowledge target) .step

/-- The `acknowledge` of each plan after a step of the destruction of `target`, at most `n`. -/
def settled (target : ObjectRef) : Nat → Machine × Out → Machine × Out
  | n + 1, (m, .step (.plan _)) => settled target n (acknowledge target m)
  | _, r => r

/-- The caller of an entry that ends its own process: dispatched while it is alive. -/
def ending (c : Ipc.Party) (now : UInt64) (m : Machine) : Machine :=
  if m.state.alive c.process then m.bring c now else { m with now }

/-- `exit`. -/
def exit (c : Ipc.Party) (code now : UInt64) : Act := fun m =>
  let m := ending c now m
  m.enter (.exit c code now) (m.state.exit c code now false) .step

/-- `fault`, of the process of `c`. -/
def fault (c : Ipc.Party) (r : FaultRecord) (now : UInt64) : Act := fun m =>
  let m := ending c now m
  m.enter (.fault c.process r now) (m.state.fault c.process r now false) .step

/-- The object of the handle `h` of `c` for a kill. -/
def victim (m : Machine) (c : Ipc.Party) (h : UInt64) : ObjectRef :=
  (m.state.lookup c.process h .kill).toOption.getD ⟨0, 0, 0⟩

/-- One call of `kill`; one with the plans that it gives; the calls up to the first plan, which is
held; and all of them, up to the result. -/
def killOnce (c : Ipc.Party) (h now : UInt64) : Act := fun m =>
  let m := m.bring c now
  m.enter (.kill c h now) (m.state.kill c h now false) .step
@[inherit_doc killOnce] def killStep (c : Ipc.Party) (h now : UInt64) : Act := fun m =>
  settled (victim m c h) MOST (killOnce c h now m)
@[inherit_doc killOnce] def killHeld (c : Ipc.Party) (h now : UInt64) : Act :=
  again (killOnce c h now) MOST
@[inherit_doc killOnce] def kill (c : Ipc.Party) (h now : UInt64) : Act :=
  again (killStep c h now) MOST

/-- One call of `destroy_step`, and all of them, with their plans, up to the result. -/
def destroyOnce (target : ObjectRef) (now : UInt64) : Act := fun m =>
  let m := { m with now }
  m.enter (.destroyStep target now) (m.state.destroyStep target now false) .step
@[inherit_doc destroyOnce] def destroy (target : ObjectRef) (now : UInt64) : Act :=
  again (fun m => settled target MOST (destroyOnce target now m)) MOST

/-- `reap`. -/
def reap (c : Ipc.Party) (h now : UInt64) : Act := fun m =>
  let m := m.bring c now
  m.enter (.reap c h now) ((m.state.reap c h now false).map (·, ())) fun _ => .done

/-- `watch`. -/
def watch (c : Ipc.Party) (process notification bits now : UInt64) : Act := fun m =>
  let m := m.bring c now
  m.enter (.watch c process notification bits)
    ((m.state.watch c process notification bits false).map (·, ())) fun _ => .done

/-- `query`, which writes nothing: also while a plan is held. -/
def query (c : Ipc.Party) (h selector : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  ({ m with prior := m.state }, match m.state.query c h selector with
    | .ok x => .status x
    | .error e => .refused e)

/-- The creation of a child by the commit `a`. An error is that of the shares, which the creation
component checks against the quota of `c` before it chooses a slot, or else that of the occupation
and of the first capabilities. -/
def spawn (c : Ipc.Party) (a : Commit) : Act := fun m =>
  let m := m.bring c m.now
  let quota := m.state.table.resolve c.process .process >>= fun slot =>
    Objects.SplitItem.all.forM (slot.record.checkShare a.spawn.shares)
  match quota, m.state.commit c a m.now,
      Creation.FirstCaps.spawnCommit m.state.caps c.process a.spawn with
  | .error e, _, _ => m.other (.error e.name)
  | _, .error _, .error e => m.other (.error e.name)
  | _, r, _ => m.enter (.init c a m.now) r fun new => .handles new.process new.threadHandle

/-! ## The steps of other components -/

/-- The dispatch of the thread of `c`. -/
def turnTo (c : Ipc.Party) (now : UInt64) : Act := fun m => (m.bring c now, .done)

/-- An operation of the capabilities component. -/
def onTables (m : Machine) (r : Except Capabilities.CapabilityError (Capabilities.State × α))
    (out : α → Out) : Machine × Out :=
  m.other ((r.map fun (c, a) => (m.state.putCaps (m.state.caps.after c), out a)).mapError (·.name))

/-- `derive`, without a badge; `close`; and `revoke`, called again after each `Again`. They write
the capabilities alone, so `revoked` ends no wait: no test uses it where a thread waits through a
capability that it removes. -/
def derived (c : Ipc.Party) (h rights slot : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  onTables m (m.state.caps.state.derive c.process h rights slot 0) .handle
@[inherit_doc derived] def closing (c : Ipc.Party) (h : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  onTables m ((m.state.caps.state.close c.process h).map (·, ())) fun _ => .done
@[inherit_doc derived] def revoked (c : Ipc.Party) (h : UInt64) : Act :=
  again (fun m =>
    let m := m.bring c m.now
    onTables m (m.state.caps.state.revoke c.process h) fun
      | .again => .step .again
      | .complete => .done) MOST

/-- A copy of the capability `h` of the process `p` with the rights `rights` in slot `slot` of the
table of `q`, as a transfer leaves it. -/
def send (p : ObjectRef) (h rights : UInt64) (q : ObjectRef) (slot : UInt64) : Act := fun m =>
  onTables m (do
    let (c, r) ← m.state.caps.state.reserve p h rights .copy q slot
    pure ((← c.commit r).1, ())) fun _ => .done

/-- The creation of a notification, and of an endpoint with the thread of the handle `thread` as
its bound one, by the capability `create` of the caller to a process. Two checks of the creation of
an endpoint are not made, since no test needs them: that the process is that of the caller, and that
the process of the bound thread is alive. -/
def createNotification (c : Ipc.Party) (create slot : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  let caps := m.state.caps
  m.other <| match caps.state.lookupFor c.process create .create,
      Creation.FirstCaps.createObject caps c.process .notification slot with
    | .error e, _ | .ok _, .error e => .error e.name
    | .ok _, .ok (caps, _, h) => .ok ({ m.state with caps }, .handle h)
@[inherit_doc createNotification] def createEndpoint (c : Ipc.Party)
    (create thread slot : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  let s := m.state
  m.other do
    let _ ← (s.caps.state.lookupFor c.process create .create).mapError (·.name)
    let t ← (s.caps.state.lookupFor c.process thread .bindReceiver).mapError (·.name)
    let (caps, r, h) ←
      (Creation.FirstCaps.createObject s.caps c.process .endpoint slot).mapError (·.name)
    let s := { s with caps }
    let i ← (s.ipc.initEndpoint r t.object).mapError (·.name)
    pure (s.putIpc i, .handle h)

/-- The state after a wait of `c` begins and blocks, with the record `w` of the waits component, or
returns at once, by what the entry gives. -/
def waiting (s : State) (c : Ipc.Party) (now : UInt64)
    (r : Except Waits.WaitsError (Waits.State × Waits.WaitReturn)) : Except String (State × Out) :=
  let t := c.thread.slot.toNat
  match r with
  | .error e => .error e.name
  | .ok (w, .results x) => .ok (s.putWaits w, .results x)
  | .ok (w, .blocked) =>
    (((s.afterWaits w t).remove t now).map fun s => (s, Out.blocks)).mapError (·.name)

/-- The caller of an operation of the waits component. -/
def waiter (c : Ipc.Party) : Waits.Party := ⟨c.thread, c.process⟩

/-- `wait`, `sleep`, `wait_set_add` and `wait_set_wait`, which asks each endpoint of the wait set
whether a call is queued. -/
def wait (c : Ipc.Party) (h deadline now : UInt64) : Act := fun m =>
  let m := m.bring c now
  m.other (waiting m.state c now (m.state.waits.wait (waiter c) h deadline now))
@[inherit_doc wait] def sleep (c : Ipc.Party) (deadline now : UInt64) : Act := fun m =>
  let m := m.bring c now
  m.other (waiting m.state c now (m.state.waits.sleep (waiter c) deadline now))
@[inherit_doc wait] def waitSetAdd (c : Ipc.Party) (position h : UInt64) : Act := fun m =>
  let m := m.bring c m.now
  let s := m.state
  m.other <| match s.waits.addSource s.ipc (waiter c) position h with
    | .ok w => .ok (s.putWaits w, .done)
    | .error (.waits e) => .error e.name
    | .error (.ipc e) => .error e.name
@[inherit_doc wait] def waitSetWait (c : Ipc.Party) (deadline now : UInt64) : Act := fun m =>
  let m := m.bring c now
  let s := m.state
  let queued := (s.waits.sources (waiter c)).map fun ep =>
    ep.any fun ep => (s.ipc.hasCall ep).toOption == some true
  m.other (waiting s c now (s.waits.waitSetWait (waiter c) deadline queued now))

/-- `signal`, and the readiness of the thread whose wait it ends. -/
def signal (c : Ipc.Party) (h bits now : UInt64) : Act := fun m =>
  let m := m.bring c now
  let s := m.state
  m.other <| match s.waits.signal (.handle (waiter c) h) bits with
    | .error e => .error e.name
    | .ok r => ((s.afterCompletion (.ok r)).map fun (s, _) => (s, Out.done)).mapError (·.name)

/-- The expiry at `now`: the end of each wait of the waits component whose deadline has passed, in
the order of the deadline table, one step each; `expireFrom` is at most `n` of them, after those of
the threads `l`. No test lets the deadline of a call or of a receive pass. -/
def expireFrom : Nat → List ObjectRef → Act
  | 0, l => fun m => (m, .settled l)
  | n + 1, l => fun m =>
    match m.state.waits.expireOne m.now with
    | none => (m, .settled l)
    | some (w, t) =>
      match m.other (((m.state.afterCompletion (.ok (w, t))).map fun (s, _) =>
          (s, Out.done)).mapError (·.name)) with
      | (m, .done) => expireFrom n (l ++ t.toList) m
      | r => r
@[inherit_doc expireFrom] def expire (now : UInt64) : Act := fun m =>
  expireFrom m.state.threads.length [] { m with now }

/-- The state after a call or a receive of `c` that blocks and leaves the IPC state `i`: the wait
begun in the record of the waits component as well. -/
def begun (s : State) (i : Ipc.State) (c : Ipc.Party) (k : Waits.IpcWait) (now : UInt64) :
    Except String (State × Out) :=
  let r := i.waitAt c.thread.slot.toNat
  match s.waits.begin c.thread k r.source (r.entries.headD .none) none r.deadline now with
  | .ok w => .ok ((s.putIpc i).putWaits (linkCalls w i), .blocks)
  | .error e => .error e.name

/-- `call`, without a transfer or a deadline, which ends at once when the endpoint is not served and
otherwise joins its queue; and `receive`, without a deadline, which takes a queued call, with the
reply capability in slot `slot`, or blocks. No test calls an endpoint at which a receiver waits. -/
def calling (c : Ipc.Party) (h now : UInt64) : Act := fun m =>
  let m := m.bring c now
  let s := m.state
  let served := (s.caps.state.lookupFor c.process h .call).toOption.any (s.served ·.object)
  m.other <| match s.ipc.call c h ⟨1, 2⟩ 0 none served now with
    | .ok (i, .blocked) => begun s i c .call now
    | .ok (i, .ended _) => .ok (s.putIpc i, .results (.only .peerClosed))
    | .error e => .error e.name
@[inherit_doc calling] def receiving (c : Ipc.Party) (h slot now : UInt64) : Act := fun m =>
  let m := m.bring c now
  let s := m.state
  m.other <| match s.ipc.receive c h 0 slot (slot + 1) true now with
    | .ok (i, .blocked) => begun s i c .receive now
    | .ok (i, .results _) =>
      let s := s.putCaps (s.caps.after i.caps)
      .ok ((s.putIpc i).putWaits (linkCalls s.waits i), .done)
    | .error e => .error e.name

/-- The first address of the VM window. -/
def WINDOW : UInt64 := 0x4040000000

/-- `n` pages of a region of their own at the start of the VM window of the process `p`, reserved
and committed, every plan with its `acknowledge`: one step, since no other transition is between
them; and the byte `b` written into each of the `n` pages. -/
def pages (p : ObjectRef) (n : Nat) : Act := fun m =>
  let rec go : Nat → Except Vm.Error (Vm.State × Vm.Step) → Except Vm.Error Vm.State
    | n + 1, .ok (v, .plan _) => go n (v.acknowledge p)
    | _, r => r.map (·.1)
  m.other (((do
    let (v, _) ← m.state.vm.reserve p WINDOW (.ofNat n) false
    go n (v.commit p WINDOW (.ofNat n) false)).map fun v => (m.state.putVm v, Out.done)).mapError
      fun (e : Vm.Error) => e.name)
@[inherit_doc pages] def fill (p : ObjectRef) (n b : Nat) : Act := fun m =>
  m.other (((List.range n).foldlM (fun (v : Vm.State) k =>
    v.other (.write p (WINDOW.toNat / 4096 + k) b)) m.state.vm).elim (.error "InvalidState")
      fun v => .ok (m.state.putVm v, .done))

/-- A creation that the process `p` has staged and not committed. -/
def stage (p : ObjectRef) : Act := fun m =>
  m.other (.ok ({ m.state with staged := m.state.staged.set p.slot.toNat true }, .done))

/-! ## The fixtures -/

/-- The run from the boot of the root at the time 0, with its thread dispatched, for `n` process
slots, tables of `slots` slots and a page pool of `frames` frames; the root has 19 private pages.
`root` is the root with its thread. -/
def start (n slots : Nat) (frames : UInt32 := 32) : Machine :=
  let record := { CAPS.record with processes := .ofNat n, capabilitySlots := .ofNat slots }
  let c := { CAPS with record }
  let s := State.before (after (Objects.ObjectTable.new c 1 ⟨n, 8, 8, 8, 1⟩))
    (after (Capabilities.Tables.new c (n * slots)))
    (after (BudgetLedger.Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 0))
    { F.config with poolPages := frames } 0x40000000 F.bounds
  .of (dispatch (after (s.boot { FIRST with pages := 19 } 0)) 7 0)
@[inherit_doc start] def root (n : Nat) : Ipc.Party := ⟨RT, ⟨1, .ofNat (n - 1), 1⟩⟩

/-- The commit of a child with the shares of P, but for `n` notifications, and the amounts 0, `i`
and `b`, its capabilities in the slots `slot` and `slot + 1` of its creator. -/
def newborn (slot n i b : UInt64) : Commit := child slot ⟨0, 0, n, 16, 2⟩ 2 ⟨0, i, b⟩

/-- The process with its thread in the process slot and the thread slot `i`, at generation `g`. -/
def inSlot (i : UInt32) (g : UInt64 := 1) : Ipc.Party := ⟨⟨2, i, g⟩, ⟨1, i, g⟩⟩

/-- The steps to each fixture, by its name, from the boot of the root on. P is always created
first, so its slots are 0 and its capabilities are in R[2] and R[3]. In `abi` the capability of P
to itself has OBSERVE alone, the table of O is empty, and C has only its two grants. -/
def fixtures : List (String × Machine) :=
  let r := root 4
  let p (n : Nat) := spawn (root n) (newborn 2 0 20 10)
  let notification (n : Nat) := createNotification (root n) (handle 0) 4
  let observer (i : UInt32) : List Act :=
    [spawn (root 8) (newborn (3 + 2 * i.toUInt64) 1 5 2),
      createNotification (inSlot i) (handle 0) 2,
      send (root 8).process (handle 2) 1 (inSlot i).process 3]
  let with_ (a : Commit) (process thread : UInt64) (grants : List Creation.Grant) :=
    { a with spawn := { a.spawn with processMask := process, threadMask := thread, grants } }
  [("root", start 4 16, [notification 4]), ("child", start 4 16, [p 4]),
    ("notified", start 4 16, [p 4, notification 4]),
    ("peer", start 4 16, [p 4, notification 4, spawn r (newborn 5 1 10 5),
      createNotification byQ (handle 0) 2, turnTo r 0]),
    ("single", start 2 16, [p 2]),
    ("crowd", start 8 16,
      [p 8, notification 8] ++ [1, 2, 3, 4].flatMap observer ++ [turnTo (root 8) 0]),
    ("abi", start 4 8, [spawn r (with_ (newborn 2 0 20 10) 1 0 []),
      spawn r (with_ (newborn 4 0 5 2) 0 0 [⟨handle 2, 31, 2⟩, ⟨handle 3, 15, 3⟩]),
      spawn r (with_ (newborn 6 0 5 2) 0 0 [])])].map
    fun (name, m, l) => (name, (m.run l).1)

/-! ## The state of the creation component -/

/-- The state of this component on which the kill and the reap of P run, from the state `c` of the
creation component at the time 1000, which has no call and no wait: the processes with their links,
one that is not alive dead by a kill; the endpoints with their bound threads; the thread of the
root dispatched, and the other ones with an alive process ready; a page pool with the free frames
of `c`, and beside them those that the quota records count; and the VM fields of processes whose
images are not mapped. `staged` says of each process slot whether it has a staged creation. -/
def compose (c : Creation.Core) (staged : List Bool) : State :=
  let t := c.table
  let used := (List.range (t.capacity .process)).map fun i =>
    match t.slot? .process i with
    | some x => (x.owner?, (x.record.get .loadedPages).used)
    | none => (none, 0)
  let kept := used.map fun (o, n) => if o == some .kernel then 0 else n
  let frames := c.freeFrames + kept.sum
  let pool := (kept.zipIdx).foldl (fun (p : Vm.Pool) (n, i) =>
    n.repeat (fun p => (p.take i .loaded).elim p (·.2)) p) (.new 0x40000000 frames kept.length)
  { caps := c.caps, ledger := c.ledger
    processes := (c.links.zip (c.alive.zip used)).map fun (l, alive, o, _) =>
      { Record.new with
        state := if alive then .alive else .dead
        reason := if alive || o.isNone then none else some .killed
        firstChild := l.first, lastChild := l.last, previousSibling := l.previous
        nextSibling := l.next }
    homes := c.processOf
    endpoints := c.bound.map fun b => b.elim .cleared fun t => ⟨t, none, none, none⟩
    threads := (c.ready.zipIdx).map fun (ready, i) =>
      { Ipc.ThreadSlot.fresh with
        run := if i == RT.slot.toNat then .running else if ready then .ready else .blocked }
    dispatch := some ⟨RT.slot.toNat, 1000, RT⟩
    notifications := List.replicate (t.capacity .notification) .cleared
    waiting := c.contexts.map fun x =>
      x.elim .fresh fun context => { Waits.ThreadSlot.fresh with context }
    deadlines := .none, bounds := F.bounds
    config := { F.config with poolPages := .ofNat frames }
    pool, contents := List.replicate frames 0
    spaces := (used.zip kept).map fun ((o, n), k) => if o.isNone then .empty else space (n - k)
    asids := c.asids.map fun a => ⟨a.held, a.generation⟩
    addressSpaces := c.spaces.map (·.map fun x => ⟨x.asid, x.generation⟩), staged }

/-- The state `c` of the creation component with its fields as the state `s` has them; the thread
of the root is ready there, and no dispatch is noted. -/
def project (c : Creation.Core) (s : State) : Creation.Core :=
  { c with
    caps := s.caps, ledger := s.ledger
    links := s.processes.map fun r =>
      ⟨r.firstChild, r.lastChild, r.previousSibling, r.nextSibling⟩
    alive := s.processes.map (·.state == .alive), processOf := s.homes
    bound := (List.range s.endpoints.length).map fun i =>
      if s.occupied .endpoint i then some (s.ipc.endpointAt i).bound else none
    ready := s.threads.map (·.run != .blocked)
    asids := s.asids.map fun a => ⟨a.held, a.generation⟩
    spaces := s.addressSpaces.map (·.map fun x => ⟨x.asid, x.generation⟩)
    freeFrames := s.pool.free
    contexts := (List.range s.waiting.length).map fun t =>
      if s.occupied .thread t then some (s.waits.threadAt t).context else none }

/-! ## The premise of a creation -/

/-- `F` before the creations of Q and of M. -/
def early : State :=
  let threads : Objects.PoolState :=
    ⟨[slotOf R, freeSlot, freeSlot, freeSlot, freeSlot, freeSlot, freeSlot, kernelSlot], ⟨6, 2, 0⟩⟩
  { F with
    caps.kernel.table.pools.process :=
      ⟨[slotOf R (quotaP 2 2), freeSlot, freeSlot,
        kernelSlot { quotaR 1 0 5 112 62 with items.notifications := ⟨8, 1, 0⟩ }], ⟨2, 2, 0⟩⟩
    caps.kernel.table.pools.thread := threads
    caps.kernel.table.pools.notification := pool8 [slotOf R] 1
    caps.kernel.audit := ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨2, 0, 2⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨5, 0, 3⟩]
    caps.tables := (F.caps.tables.set 1 (table16 [])).set 3
      (table16 [cap .process R, cap .thread RT, cap .process P ⟨0, 1, 0, 1⟩,
        cap .thread S ⟨0, 1, 1, 1⟩, cap .notification N])
    caps.counts := ⟨[2, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 1], F.caps.counts.endpoint,
      [1, 0, 0, 0, 0, 0, 0, 0], [0], [0]⟩
    ledger.state.records := (F.ledger.state.records.set 1 .cleared).set 7
      ⟨.control, .control, ⟨20, 30, 10⟩, 0, 0, 0, none, .control, 0⟩
    ledger.state.table.pools.thread := threads
    ledger.creator := F.ledger.creator.set 1 none
    processes :=
      [.new, .cleared, .cleared, { Record.new with firstChild := some 0, lastChild := some 0 }]
    homes := F.homes.set 1 none
    threads := F.threads.set 1 .fresh
    waiting := F.waiting.set 1 .fresh
    pool := ⟨0x40000000, 8, [2, 3, 4, 5, 6, 7], [[⟨1, .loaded⟩, ⟨0, .loaded⟩], [], [], []]⟩
    spaces := F.spaces.set 1 .empty
    asids := F.asids.set 2 ⟨false, 0⟩
    addressSpaces := F.addressSpaces.set 1 none }

/-- `early` after the commit of Q by R, one step that ends with `init`. -/
def born : State := got (early.commit byR (child 5 ⟨0, 0, 1, 16, 2⟩ 2 ⟨0, 10, 5⟩) 0)

/-- **The premise of `init` can be met.** The twelve invariants hold, and no plan is in flight,
before the commit of Q and after it, as one step with the occupation of its slots, its
capabilities, its pages, `homes` and its ASID; and the records and the chains are then those of
`F`. Between the occupation and `init`, with the records from before, Q is a child that no chain
holds. -/
theorem initPremiseHolds :
    (early.Holds ∧ early.Permits (.init byR (child 5 ⟨0, 0, 1, 16, 2⟩ 2 ⟨0, 10, 5⟩) 0)) ∧
      (born.Holds ∧ born.Quiet) ∧
      (born.processes, born.homes, born.asids, born.addressSpaces) =
        (F.processes, F.homes, F.asids, F.addressSpaces) ∧
      ¬ { born with processes := early.processes }.ChildrenLinked :=
  ⟨⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-! ## The parts of the premise and the eighth requirement, told apart -/

/-- The numbers, from 1 on, of what does not hold in a list. -/
def missing (l : List Bool) : List Nat :=
  (l.zipIdx 1).filterMap fun (b, i) => if b then none else some i

/-- `F` with S waiting on N, through a copy of the capability of R in P[2]. -/
def onN : State :=
  let s := turn (give F R (handle 4) 2 P 2) 0
  block s byP 0 (s.waits.wait ⟨S, P⟩ (handle 2) 0 0)

/-- The state with the wait record of the thread in slot `t` changed in both views, and with its
slot in the IPC view, or in that of the waits component, changed alone. -/
def rewait (s : State) (t : Nat) (f : Waits.WaitRecord → Waits.WaitRecord) : State :=
  s.afterWaits (s.waits.modifyWait t f) t
@[inherit_doc rewait] def reslot (s : State) (t : Nat) (f : Ipc.ThreadSlot → Ipc.ThreadSlot) :
    State :=
  { s with threads := s.threads.modify t f }

/-- `F` with M in the first positions of the wait set of the thread of Q, one for each links of
`l`. -/
def registered (l : List Waits.Links) : State :=
  { F with waiting := F.waiting.modify 1 fun w =>
      { w with registrations := (l.map fun x => some ⟨⟨.notification, M, ⟨1, 1, 2, 1⟩⟩, x⟩) ++
          w.registrations.drop l.length } }

/-- States that no entry leaves, one for each part of the premise in their order, which that part
alone tells from a state that meets it. -/
def tampered : List State :=
  [{ F with endpoints := F.endpoints ++ [.cleared] },
    { F with homes := F.homes.set 1 (some P) },
    { dying with endpoints := dying.endpoints.set 0 ⟨S, some 1, none, none⟩ },
    { family S with endpoints := F.endpoints.set 0 ⟨S, none, none, some 0⟩ },
    reslot dying 1 ({ · with reply.generation := .ofNat Ipc.GENERATION_LIMIT }),
    reslot dying 1 ({ · with run := .ready }),
    reslot F 0 ({ · with reply.serving := some 1 }),
    { F with ledger.lentTo := F.ledger.lentTo.set 0 (some 7) },
    { dying with endpoints := dying.endpoints.set 0 ⟨QT, some 1, some 1, none⟩ },
    { F with caps.tables := F.caps.tables.modify 1 (·.set 4 { cap .reply S with badge := 1 }) },
    rewait dying 1 ({ · with entries := [⟨0, 1, 2, 1⟩] }),
    reslot dying 1 ({ · with reply.transfer := some ⟨⟨1, 1, 0, 1⟩, 1, .copy⟩ }),
    { lent with endpoints := lent.endpoints.set 0 ⟨⟨2, 1, 2⟩, none, none, none⟩ },
    { F with notifications := F.notifications ++ [.cleared] },
    { F with notifications := F.notifications.set 0 ⟨0, ⟨some 0, some 0⟩, .none⟩ },
    { onN with notifications := onN.notifications.set 0 ⟨0, ⟨some 0, some 0⟩, .none⟩ },
    { F with deadlines := ⟨some 0, some 0⟩ },
    registered [⟨some 0, none⟩],
    rewait F 0 ({ · with kind := .sleep }),
    registered [.none, .none],
    { onN with notifications := onN.notifications.set 0 ⟨5, ⟨some 0, some 0⟩, ⟨some 0, some 0⟩⟩ },
    rewait onN 0 ({ · with pause := some ⟨0, 1, 2, 1⟩ }),
    { F with waiting := F.waiting.modify 0 ({ · with wait.pause := some ⟨0, 1, 0, 1⟩ }) },
    revoke onN R (handle 4),
    rewait onN 0 ({ · with entries := [⟨0, 1, 0, 1⟩] }),
    { F with dispatch := some ⟨7, 0, ⟨2, 7, 2⟩⟩ }]

/-- **Each part of the premise can hold and can fail.** All of them hold of `F`, of the states
before and after the witnesses of the entries, and of one with a wait; and of each state of
`tampered` the one in its place fails, and no other. -/
def partsHoldDistinguish : Bool :=
  [F, born, watched, got (watched.exit byP 4294967295 20 false), faulted .breakpoint, kills F 1 0,
      kills F 15 0, dying, descended, inFlight 9, inFlight 10, inFlight 11, observed 2, notified,
      exited, dead, reaped, onN, lent].all partsHold &&
    tampered.map (fun s => missing (parts s)) == (List.range' 1 26).map ([·])

/-- The parts of the eighth requirement: the layers of the first capabilities, of the objects
component, of the budget ledger and of the VM component; that the two thread pools agree; and that
the root is booted and admitted, without a control usage of child processes. -/
def sound (s : State) : List Bool :=
  let l := layers s
  [(l.take 4).all id, ((l.drop 4).take 2).all id, ((l.drop 6).take 2).all id,
    ((l.drop 8).take 11).all id, decide s.PoolsAgree, (l.drop 19).all id]

/-- **The eighth requirement can hold and can fail.** It holds before and after the creation of a
notification, a derivation and a dispatch. From `F`, of which it holds, one change for each part
breaks that part: the creation of a notification by the objects component alone, which counts a
capability slot and fills none; an abstract count of a slot without a process; a holding that no
class has; a frame that neither is free nor has a holder; and the generation of a free thread slot
in one of the two pools. A root that is not admitted breaks the ledger as well. -/
theorem otherLayersDistinguish :
    [F, notification F R 7, derive F R (handle 2) 1 7, turn F 1].all
        (fun s => missing (sound s) == []) = true ∧
      [{ F with caps.kernel := after (F.caps.kernel.create R .notification .ordinary false) },
          { F with caps.kernel.held := F.caps.kernel.held.set 2 ⟨1, 0, 0⟩ },
          { F with ledger.state.records := F.ledger.state.records.set 0 (interactive 25 10) },
          { F with pool.stack := [5, 6, 7] },
          { F with ledger.state.table.pools.thread.slots :=
              F.ledger.state.table.pools.thread.slots.set 5 (freeSlot 2) },
          { F with ledger.state.ledger.rootAdmitted := false }].map (fun s => missing (sound s)) =
        [[1], [2], [3], [4], [5], [3, 6]] := by
  decide +kernel

/-! ## The checks of the module -/

#guard partsHoldDistinguish
#guard fixtures.all (·.2.sound)
#guard fixtures.map (fun (_, m) => (m.state.vm.pool.free, m.state.homes.countP (·.isSome))) ==
  [(32, 1), (30, 2), (30, 2), (28, 3), (30, 2), (22, 6), (26, 4)]

end Krepi.SpecTests.Lifecycle
