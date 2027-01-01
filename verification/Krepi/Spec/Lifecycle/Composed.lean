module

public import Krepi.Spec.Lifecycle.Destroy
public import Krepi.Spec.Lifecycle.Acknowledge
public import Krepi.Spec.Lifecycle.Reap
public import Krepi.Spec.Lifecycle.Observe
public import Krepi.Spec.Creation.FirstCaps

/-!
# Lifecycle: the boot, the calls and the steps of other components

The transitions of the state, on which the invariants of the component are stated: the
boot of the root, which gives the first states; the calls of the eight entries that write
the state (`Call`), each with the premises that its composer guarantees; and the steps of
other components, as what this component requires of them (`State.OtherStep`). A call that
fails changes nothing, so it is no transition, and a fault-injection point only makes a
call fail.

**The commit of a creation.** `init` is called in the write set of `spawn_commit` and in
that of the boot of the root, after the occupation of the slots of the new process
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `States and exit reasons`).
Between the two the new slot has an owner and stands in no chain, a state that no other
entry sees and in which the invariants of this component do not hold. So the call of
`init` is here the whole commit, `State.commit`, in one step with the plans that follow
it, on what the checks of the creation component have fixed (`Commit`): the occupation of
the slots, with the first capabilities and the initial ones, each filling an entry of a
table (`Krepi.Spec.Creation.FirstCaps`); the admission of the new thread to the budget
ledger, after the requeue of the creator; the space of the process in the VM component
with its private pages, charged by the occupation and taken here; the process of the
thread, the ASID and the address space; the thread, ready with its initial context; and
`init`. The tables and the leaves of the image are steps of the creation component on the
space of the child (`Krepi.Spec.Vm.Composed`, `tables`, `copy` and `mapLoaded`), which
come after the commit here. The boot is the same for the root, with its limits, which the
kernel domain owns.

**The steps of other components.** Between two calls the other components take steps of
their own: a creation of an endpoint or a notification, a change of a capability table, a
call, a receive, a wait, a signal or a timeout, an operation on a region, a dispatch of
another thread. They are not listed: that list is the composition of the whole kernel. A
step is any change of the state that meets seven requirements, each of which its component
or the dispatch guarantees by its rules and an invariant or a bound of this component
rests on. `State.otherAllowed` decides them on two states, so that a step of another
component in a test can be checked against them. Two of them are a part of the invariant
that rests on them, stated of the state after the step: that a slot without a notification
is cleared, and, in the eighth (`State.OtherStepSound`, with the invariants), that the two
thread pools agree. For these the statement about the step of another component adds
nothing to the requirement, which that component has to meet.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (Capacities ObjectRef ObjectTable Owner Pool Storage)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.BudgetLedger (Class PerClass)

/-! ## A new process -/

/-- What the checks of a commit have fixed (the creation contract, `Child processes`): the
slots, masks, shares, private pages and grants of its transaction on the object table and
the capability tables; the class and the ceiling of the new thread and its amounts; and
its first instruction and the end of its initial stack. -/
structure Commit where
  spawn : Creation.FirstCaps.Spawn
  cls : Class
  ceiling : Class
  amounts : PerClass UInt64
  entry : UInt64
  stack : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `Asids::choose`: the index of the lowest ASID that is free and whose generation is
below the last. -/
def State.chooseAsid (s : State) : Except Error Nat :=
  match s.asids.findIdx? fun a => !a.held && a.generation.toNat < 2 ^ 64 - 1 with
  | some i => .ok i
  | none => .error (.broken .addressSpace)

/-- `Pool::take` of one private page of the process `p`. -/
def State.takePage (s : State) (p : ObjectRef) : Except Error State :=
  match s.vm.take p with
  | .ok (v, _) => .ok (s.putVm v)
  | .error _ => .error (.broken .vm)

/-- The rows of the new process `p` of `owner` and of its thread `t`, whose slots the
layers have just occupied: its space in the VM component, `space`, with its private pages
taken from the pool; its ASID at the next generation, and its address space; `p` as the
process of `t`; `t` ready, with the context of its first instruction and its stack; and
`init`. -/
def State.start (s : State) (p t : ObjectRef) (owner : Owner) (space : Vm.Space)
    (entry stack : UInt64) : Except Error State := do
  let a ← s.chooseAsid
  let generation := (s.asids.getD a default).generation + 1
  let i := p.slot.toNat
  let j := t.slot.toNat
  let s1 := { s with
    spaces := s.spaces.set i space
    asids := s.asids.set a ⟨true, generation⟩
    addressSpaces := s.addressSpaces.set i (some ⟨a + 1, generation⟩)
    homes := s.homes.set j (some p)
    threads := s.threads.set j { Ipc.ThreadSlot.fresh with run := .ready }
    waiting := s.waiting.set j { Waits.ThreadSlot.fresh with context := .new entry stack } }
  let s2 ← (List.range space.untaken).foldlM (fun s _ => s.takePage p) s1
  pure (s2.init p owner)

/-- The commit of a child process by `creator` at the time `now`, with its plans: the
state, and the references of the child and of its thread with the handles of the creator
to them. The staging record of the creator, from which the commit came, is empty after
it. -/
def State.commit (s : State) (creator : Ipc.Party) (a : Commit) (now : UInt64) :
    Except Error (State × Creation.FirstCaps.Spawned) := do
  let r := creator.process
  let s1 ← s.requeueOwner r now
  let (caps, new) ← (Creation.FirstCaps.spawnCommit s1.caps r a.spawn).mapError fun _ =>
    .broken .capabilities
  let ledger ← (s1.ledger.spawn creator.thread new.thread.slot (.process r) a.cls a.amounts
    a.ceiling now).mapError fun _ => .broken .budgetLedger
  let space := Vm.Space.created (.spawn r a.spawn.shares a.spawn.pages 0 false)
  let s2 ← { s1 with caps, ledger }.start new.child new.thread (.process r) space a.entry a.stack
  pure ({ s2 with staged := s2.staged.set r.slot.toNat false }, new)

/-! ## The boot of the root -/

/-- The state before the boot of the root: the object table `t`, the capability tables and
the ledger as the entries of the boot build them, the configuration of the VM component
with its pool from the frame at `base`, whose frames are zero, the bounds of the EL0
window, and no process. -/
def State.before (t : ObjectTable) (tables : List (List Capabilities.Entry))
    (l : BudgetLedger.Ledger) (config : Vm.Config) (base : UInt64) (bounds : Context.Bounds) :
    State :=
  let processes := t.capacity .process
  let threads := t.capacity .thread
  let caps := Capabilities.Composed.init t tables
  let vm := Vm.State.init caps.kernel config base (List.replicate config.poolPages.toNat 0)
  { caps, ledger := .init t l
    processes := List.replicate processes .cleared
    homes := List.replicate threads none
    endpoints := List.replicate (t.capacity .endpoint) .cleared
    threads := List.replicate threads .fresh
    dispatch := none
    notifications := List.replicate (t.capacity .notification) .cleared
    waiting := List.replicate threads .fresh
    deadlines := .none
    bounds, config, pool := vm.pool, contents := vm.contents, spaces := vm.spaces
    asids := List.replicate processes ⟨false, 0⟩
    addressSpaces := List.replicate processes none
    staged := List.replicate processes false }

/-- What fixes the root at the boot: its limit of private pages of loaded images, its
private pages, which are no frames of the page pool, its first instruction and the end of
its initial stack. Its limit of committed pages is that of the `Config`. -/
structure Root where
  loaded : UInt64
  pages : UInt64
  entry : UInt64
  stack : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The boot of the root at the time `now`, with its plans. -/
def State.boot (s : State) (a : Root) (now : UInt64) : Except Error State := do
  let committed := s.config.rootVmPages.toUInt64
  let (caps, root, thread) ←
    (Creation.FirstCaps.bootRoot s.caps committed a.loaded a.pages).mapError fun _ =>
      .broken .capabilities
  let ledger ← (s.ledger.bootRoot thread.slot now).mapError fun _ => .broken .budgetLedger
  { s with caps, ledger }.start root thread .kernel
    (.created (.bootRoot committed a.loaded a.pages 0 false)) a.entry a.stack

/-- The first states: that after the boot of the root, from a state before it as the
entries of the boot build it for any capacities, storage, parameters and time, with any
`Config` that `check_config` gives, any start of the pool within the physical addresses
and any bounds of the EL0 window. -/
inductive State.Booted : State → Prop
  | new {capacities : Capacities} {first : UInt64} {storage : Storage} {t : ObjectTable}
      {n : Nat} {tables : List (List Capabilities.Entry)} {p : BudgetLedger.Parameters}
      {f epoch : UInt64} {l : BudgetLedger.Ledger} {record : List UInt8} {config : Vm.Config}
      {base : UInt64} {bounds : Context.Bounds} {a : Root} {now : UInt64} {s : State} :
      ObjectTable.new capacities first storage = .ok t →
      Capabilities.Tables.new capacities n = .ok tables →
      BudgetLedger.Ledger.new p f epoch = .ok l →
      Vm.checkConfig record capacities.record.processes = .ok config →
      base.toNat % PageTables.PAGE_SIZE = 0 →
      base.toNat + PageTables.PAGE_SIZE * config.poolPages.toNat ≤ 2 ^ PageTables.MAX_BITS →
      (State.before t tables l config base bounds).boot a now = .ok s → State.Booted s

/-! ## The calls of the entries -/

/-- The eight entries that write the state. -/
inductive EntryPoint where
  | init
  | exit
  | fault
  | kill
  | destroyStep
  | acknowledge
  | reap
  | watch
  deriving DecidableEq, Repr, Inhabited

/-- A call of one of them, with its arguments and no fault-injection point; that of `init`
is the commit that calls it. -/
inductive Call where
  | init (creator : Ipc.Party) (a : Commit) (now : UInt64)
  | exit (caller : Ipc.Party) (code now : UInt64)
  | fault (process : ObjectRef) (record : FaultRecord) (now : UInt64)
  | kill (caller : Ipc.Party) (process now : UInt64)
  | destroyStep (target : ObjectRef) (now : UInt64)
  | acknowledge (target : ObjectRef)
  | reap (caller : Ipc.Party) (process now : UInt64)
  | watch (caller : Ipc.Party) (process notification bits : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- The entry of a call. -/
def Call.entry : Call → EntryPoint
  | .init .. => .init
  | .exit .. => .exit
  | .fault .. => .fault
  | .kill .. => .kill
  | .destroyStep .. => .destroyStep
  | .acknowledge .. => .acknowledge
  | .reap .. => .reap
  | .watch .. => .watch

/-- The process `p` with the current thread, as the dispatch passes it to `fault`. -/
def State.current (s : State) (p : ObjectRef) : Ipc.Party :=
  ⟨(s.dispatch.map (s.threadRef ·.thread)).getD ⟨0, 0, 0⟩, p⟩

/-- The premises of a call that the dispatch guarantees: the caller of an operation, the
process of a user fault and the creator of a process run, and between two transitions no
plan is in flight. `destroy_step` has no caller of its own, and `acknowledge` follows a
plan. -/
abbrev State.Permits (s : State) : Call → Prop
  | .init c .. | .exit c .. | .kill c .. | .reap c .. | .watch c .. => s.Running c ∧ s.Quiet
  | .fault p .. => s.Running (s.current p) ∧ s.Quiet
  | .destroyStep .. => s.Quiet
  | .acknowledge _ => True

/-- The state after a call, without what it gives, or its error. -/
def State.call (s : State) : Call → Except Error State
  | .init c a t => (s.commit c a t).map (·.1)
  | .exit c x t => (s.exit c x t false).map (·.1)
  | .fault p r t => (s.fault p r t false).map (·.1)
  | .kill c h t => (s.kill c h t false).map (·.1)
  | .destroyStep p t => (s.destroyStep p t false).map (·.1)
  | .acknowledge p => (s.acknowledge p).map (·.1)
  | .reap c h t => s.reap c h t false
  | .watch c h n b => s.watch c h n b false

/-- A successful call of the entry `e` from `s` to `s'`, with any arguments that satisfy
its premises. -/
def State.StepBy (e : EntryPoint) (s s' : State) : Prop :=
  ∃ c : Call, c.entry = e ∧ s.Permits c ∧ s.call c = .ok s'

/-! ## What the requirements read -/

/-- The generation of slot `i` of pool `q`. -/
def State.generationAt (s : State) (q : Pool) (i : Nat) : UInt64 := (s.refAt q i).generation

/-- Whether process slot `i` holds a process that is alive. -/
def State.aliveAt (s : State) (i : Nat) : Bool := s.alive (s.processRef i)

/-- Whether an endpoint is served (the IPC contract, `Terms`): it is live, its owner is
alive, and so is the process of its bound thread. -/
def State.served (s : State) (ep : ObjectRef) : Bool :=
  let bound := (s.ipc.endpointAt ep.slot.toNat).bound
  Waits.isOk (s.table.resolve ep .endpoint) &&
    (match s.ownerAt .endpoint ep.slot.toNat with
      | some (.process o) => s.alive o
      | some .kernel | none => false) &&
    s.threadRef bound.slot.toNat == bound && s.schedulable bound.slot.toNat

/-- The reference of the entry in slot `j` of the table of process slot `i`, while it is
filled. -/
def State.capabilityAt (s : State) (i j : Nat) : Option EntryRef :=
  let e := s.caps.state.view (s.processRef i) j
  if e.filled then some (e.ref i j) else none

/-- The number of the capabilities below the entry in slot `j` of the table of process
slot `i` while a revocation of it is pending, those that its steps remove. -/
def State.pendingAt (s : State) (i j : Nat) : Option Nat :=
  let e := s.caps.state.view (s.processRef i) j
  if e.filled && e.revocation == .removing then
    some (s.caps.tables.map fun t =>
      (t.filter fun x => x.filled && x.path.contains (e.ref i j)).length).sum
  else none

/-- Whether a step has kept an optional value or taken it away: it is the one from before,
or none. -/
def keptOrNone [BEq α] (after before : Option α) : Bool := after.isNone || after == before

/-! ## The requirements of a step of another component -/

/-- The first requirement: the fields of this component, `homes`, the ASIDs and the address
spaces are not touched, and no slot of a process or of a thread is occupied, released or
given another owner or generation, nor a thread another creator: a new process comes only
with the commit of its creation, and one goes only with its reap. No tables of a process
are reset, which its own destruction alone does (`Destruction`, sub-step 6b). The slots of
every pool stay as many as they are. -/
abbrev State.KeepsProcesses (s s' : State) : Prop :=
  s'.processes = s.processes ∧ s'.homes = s.homes ∧ s'.asids = s.asids ∧
    s'.addressSpaces = s.addressSpaces ∧ s'.table.caps = s.table.caps ∧
    s'.table.first = s.table.first ∧ s'.ledger.creator = s.ledger.creator ∧
    (∀ q ∈ [Pool.process, .thread], ∀ i < s.table.capacity q,
      s'.generationAt q i = s.generationAt q i ∧ s'.ownerAt q i = s.ownerAt q i) ∧
    (∀ i < s.table.capacity .process, (s'.spaceAt i).reset = (s.spaceAt i).reset) ∧
    s'.spaces.length = s.spaces.length ∧ s'.staged.length = s.staged.length ∧
    s'.endpoints.length = s.endpoints.length ∧ s'.threads.length = s.threads.length ∧
    s'.notifications.length = s.notifications.length ∧ s'.waiting.length = s.waiting.length

/-- Whether process slot `i` gets nothing new in the step from `s` to `s'`: no endpoint or
notification that its process did not own before; no capability; no pending revocation in
its table, and none of a pending one a further descendant; no page, its space and its
frames staying as they are; and nothing staged. -/
abbrev State.NothingNew (s s' : State) (i : Nat) : Prop :=
  (∀ q ∈ [Pool.endpoint, .notification], ∀ k < s.table.capacity q,
    s'.ownedBy (s.processRef i) q k = true →
      s.ownedBy (s.processRef i) q k = true ∧ s'.generationAt q k = s.generationAt q k) ∧
    (∀ j < s.caps.state.slots,
      keptOrNone (s'.capabilityAt i j) (s.capabilityAt i j) = true ∧
        (s'.pendingAt i j).all (fun n => (s.pendingAt i j).any (n ≤ ·)) = true) ∧
    s'.spaceAt i = s.spaceAt i ∧ s'.pool.chainAt i = s.pool.chainAt i ∧
    (s'.staged.getD i false = true → s.staged.getD i false = true)

/-- What a slot gets is decided by itself; the search for an instance of the requirement
below does not go that deep. -/
instance (s s' : State) (i : Nat) : Decidable (s.NothingNew s' i) := inferInstance

/-- The second: a process that has left Alive, and a slot without a process, gets nothing
new (`Destruction`, Nothing new). Its children and its registrations are covered by the
first requirement. That a pending revocation gets no further descendant is a rule of the
capabilities component, whose entries refuse a marked subtree. -/
abbrev State.LeftGetNothing (s s' : State) : Prop :=
  ∀ i < s.table.capacity .process, s.aliveAt i = false → s.NothingNew s' i

/-- The third: an endpoint that is not served, since its owner or the process of its bound
thread has left Alive, gets no call into its queue, no receiver and no delivery. The calls
and the receiver that it has may end. -/
abbrev State.UnservedGetNoWait (s s' : State) : Prop :=
  (∀ k < s.endpoints.length, s'.served (s'.refAt .endpoint k) = false →
    ((s.ipc.endpointAt k).first = none → (s'.ipc.endpointAt k).first = none) ∧
      keptOrNone (s'.ipc.endpointAt k).receiver (s.ipc.endpointAt k).receiver = true) ∧
    ∀ t < s.threads.length, inCall (s'.ipc.waitAt t).kind = true →
      s'.served (s'.ipc.waitAt t).source = false →
        (s'.ipc.waitAt t).source = (s.ipc.waitAt t).source ∧
          (s'.ipc.waitAt t).generation = (s.ipc.waitAt t).generation ∧
          (s'.ipc.waitAt t).kind = (s.ipc.waitAt t).kind ∧
          ((s'.ipc.replyAt t).call = .delivered → (s.ipc.replyAt t).call = .delivered)

/-- The fourth: a thread that an endpoint binds anew is live, and its process is alive. An
endpoint binds anew when it is new in its slot, whatever the slot still holds of an earlier
one, or when its bound thread is another. -/
abbrev State.BindsAlive (s s' : State) : Prop :=
  ∀ k < s.endpoints.length, (s'.ownerAt .endpoint k).isSome = true →
    (s.ownerAt .endpoint k = none ∨ s'.generationAt .endpoint k ≠ s.generationAt .endpoint k ∨
      (s'.ipc.endpointAt k).bound ≠ (s.ipc.endpointAt k).bound) →
      let bound := (s'.ipc.endpointAt k).bound
      s'.threadRef bound.slot.toNat = bound ∧ s'.schedulable bound.slot.toNat = true

/-- Whether thread slot `t` stays out of the scheduler and of every wait in the step from `s`
to `s'`: its thread is not made ready and not chosen to run; its wait record stays, so that
it begins no call, receive, other wait or pause; it becomes the receiver of no endpoint and
joins no queue of calls; and it gets no call to serve and no context, lent to it or of its
own lent on. The call that it serves, and with it the context that it borrows, may end. -/
abbrev State.StaysOut (s s' : State) (t : Nat) : Prop :=
  ((s'.ipc.threadAt t).run = (s.ipc.threadAt t).run ∧ s'.isCurrent t = s.isCurrent t ∧
      s'.waits.waitAt t = s.waits.waitAt t ∧ s'.ipc.waitAt t = s.ipc.waitAt t ∧
      (s'.ipc.replyAt t).call = (s.ipc.replyAt t).call) ∧
    (∀ k < s.endpoints.length,
      ((s'.ipc.endpointAt k).receiver = some t → (s.ipc.endpointAt k).receiver = some t) ∧
        (t ∈ s'.ipc.queue k → t ∈ s.ipc.queue k)) ∧
    keptOrNone (s'.ipc.replyAt t).serving (s.ipc.replyAt t).serving = true ∧
    keptOrNone (s'.ledger.state.recordAt t).source (s.ledger.state.recordAt t).source = true ∧
    keptOrNone (s'.ledger.lentAt t) (s.ledger.lentAt t) = true

/-- As for `State.NothingNew`. -/
instance (s s' : State) (t : Nat) : Decidable (s.StaysOut s' t) := inferInstance

/-- The fifth: a thread that is removed, or a slot without a thread, stays out of the
scheduler and of every wait. -/
abbrev State.RemovedStayOut (s s' : State) : Prop :=
  ∀ t < s.threads.length, s.schedulable t = false → s.StaysOut s' t

/-- The sixth: a notification slot without a notification holds the cleared fields, also
one whose notification the step has released, and the generation of a slot does not
fall. -/
abbrev State.KeepsNotifications (s s' : State) : Prop :=
  ∀ k < s.notifications.length,
    ((s'.ownerAt .notification k).isNone = true → s'.waits.notificationAt k = .cleared) ∧
      (s.generationAt .notification k).toNat ≤ (s'.generationAt .notification k).toNat

/-- The seventh: no plan is in flight and no creation is in its takes, before the step and
after it. -/
abbrev State.StaysQuiet (s s' : State) : Prop := s.Quiet ∧ s'.Quiet

/-- A step of another component from `s` to `s'`: a change that meets the seven
requirements. That the four layers below keep their own invariants, and the two thread
pools agree, is an eighth, stated with the invariants of this component since it reads
theirs. -/
abbrev State.OtherStep (s s' : State) : Prop :=
  s.KeepsProcesses s' ∧ s.LeftGetNothing s' ∧ s.UnservedGetNoWait s' ∧ s.BindsAlive s' ∧
    s.RemovedStayOut s' ∧ s.KeepsNotifications s' ∧ s.StaysQuiet s'

/-- Whether a change of the state meets the seven requirements, each decided by itself. -/
def State.otherAllowed (s s' : State) : Bool :=
  decide (s.KeepsProcesses s') && decide (s.LeftGetNothing s') &&
    decide (s.UnservedGetNoWait s') && decide (s.BindsAlive s') && decide (s.RemovedStayOut s') &&
    decide (s.KeepsNotifications s') && decide (s.StaysQuiet s')

end Krepi.Spec.Lifecycle
