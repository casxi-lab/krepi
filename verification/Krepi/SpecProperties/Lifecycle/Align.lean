module

public import Krepi.SpecProperties.Lifecycle.Invariants

/-!
# Lifecycle: the alignment with the objects and the budget ledger

The entries of this component take steps of two layers that their own components compose and prove
invariants of: that of the objects component (`Krepi.Spec.Objects.Kernel.apply`), inside the layer
of the first capabilities, and that of the budget-ledger component
(`Krepi.Spec.BudgetLedger.Composed.apply`). Seven statements say which steps, exactly and in their
order, as a list that `kernelAfter` or `ledgerAfter` walks from the state before to the state after
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Reaping`, `Destruction`, `Kill`):

- on the objects, `ReapProjects`, `DestroyStepProjects`, `AcknowledgeProjects` and `OthersProject`,
  the last of which says too that `init` alone, `watch`, `acknowledge` and a `kill` of a dead
  process or of the root take no step of the ledger;
- on the ledger, `ReapProjectsLedger`, `LeaveProjectsLedger` and `DestroyStepProjectsLedger`. The
  last two are written by event: for each delivered call that a step ends, the withdrawal of the
  context that its server still borrows, with the charge of the current thread when it is the last
  from which the context is taken; and the charge of the current thread when it is removed. The
  three say too what the dispatch is after the step.

So the conservation of limits, usages and holdings that these layers prove of their steps holds
along the entries of this one. None of the statements takes `State.PartsHold`. They do not say in
which order the steps of different processes come.
-/

@[expose] public section

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef Pool)

/-! ## Walking a layer -/

/-- The state of the objects component after steps, none when one is not enabled or fails. -/
def kernelAfter (k : Objects.Kernel) : List Objects.Action → Option Objects.Kernel
  | [] => some k
  | a :: as =>
    match k.apply a with
    | some (.ok k') => kernelAfter k' as
    | _ => none

/-- The state of the ledger after steps, none when one is not enabled or fails. -/
def ledgerAfter (l : BudgetLedger.Composed) :
    List BudgetLedger.Action → Option BudgetLedger.Composed
  | [] => some l
  | a :: as =>
    match l.apply a with
    | some (.ok l') => ledgerAfter l' as
    | _ => none

/-! ## The steps of the objects component -/

/-- The step that reaps the process of slot `i` with its thread, credited in the ordinary class. -/
def reapStep (s : State) (i : Nat) : List Objects.Action :=
  (s.threadOf (s.processRef i)).toList.map fun t =>
    .reap (s.processRef i) (s.threadRef t) .ordinary false

/-- The steps that release the objects of the pool of the kind `kind` that `s` holds and `s'` does
not, none of them at a last capability. -/
def releaseSteps (s s' : State) (kind : Objects.SimpleKind) (q : Pool) : List Objects.Action :=
  ((List.range (s.table.capacity q)).filter fun k => s.occupied q k && !s'.occupied q k).map
    fun k => .releaseObject (s.refAt q k) kind .ordinary none false

/-- The step for the deletion of a capability `e` of the table of the process `p`, after which the
capabilities `rest` are deleted in the same step of the teardown: the release of its endpoint or
notification, whose slot of a pool `s'` no longer holds it, when none of `rest` is to the same
object; and otherwise the credit of one capability slot. -/
def deletionStep (s s' : State) (p : ObjectRef) (e : Capabilities.Entry)
    (rest : List Capabilities.Entry) : Objects.Action :=
  let k := e.object.slot.toNat
  let gone (q : Pool) := s.refAt q k == e.object && s.occupied q k && !s'.occupied q k &&
    !rest.any (fun x => x.kind == e.kind && x.object == e.object)
  match e.kind with
  | .endpoint =>
    if gone .endpoint then .releaseObject e.object .endpoint .ordinary (some p) false
    else .count p .capabilitySlots 1 .credit false
  | .notification =>
    if gone .notification then .releaseObject e.object .notification .ordinary (some p) false
    else .count p .capabilitySlots 1 .credit false
  | _ => .count p .capabilitySlots 1 .credit false

/-- The steps for the deletions of the capabilities of a list, one after the other. -/
def deletionSteps (s s' : State) (p : ObjectRef) : List Capabilities.Entry → List Objects.Action
  | [] => []
  | e :: rest => deletionStep s s' p e rest :: deletionSteps s s' p rest

/-- The filled entries of the 4 slots from `next` on of the table of the process of slot `i`. -/
def batchAt (s : State) (i : Nat) (next : UInt64) : List Capabilities.Entry :=
  ((List.range' next.toNat 4).filterMap fun j => s.caps.state.entry? i j).filter fun e =>
    e.filled && e.epoch == s.generationAt .process i

/-- The capabilities that `s` holds and `s'` does not, by the process whose table held each. -/
def takenFrom (s s' : State) : List ObjectRef :=
  (List.range (s.table.capacity .process)).flatMap fun p =>
    (List.range s.caps.state.slots).filterMap fun j => do
      let e ← s.caps.state.entry? p j
      let e' ← s'.caps.state.entry? p j
      if e.filled && !(e'.filled && e'.generation == e.generation) then some (s.processRef p)
      else none

/-- **A reap is one step** (`Reaping`). A successful `reap` is the step `reap` of the objects
component for the target and its thread, credited in the ordinary class; and with the tables and the
counts the same step of the composed layer of the capabilities component. -/
def ReapProjects : Prop :=
  ∀ (s s' : State) (c : Ipc.Party) (h now : UInt64), s.Holds → s.Permits (.reap c h now) →
    s.reap c h now false = .ok s' →
      ∃ p, s.lookup c.process h .reap = .ok p ∧
        kernelAfter s.caps.kernel (reapStep s p.slot.toNat) = some s'.caps.kernel ∧
        (reapStep s p.slot.toNat).map (fun a => s.caps.apply (.kernel a)) = [some (.ok s'.caps)]

/-- **The steps of a destruction on the objects** (`Destruction`; `Children`). A
successful `destroy_step` takes these steps, by the process that it reaches:

- one that releases the endpoint in phase 2, or the notification in phase 4, whose release the step
  makes, without a holder; none when the step releases nothing;
- in phase 5, without a pending revocation in the 4 slots of the step, one for each capability that
  they hold, in the order of the slots (`deletionSteps`); with one, the credit of one capability
  slot to the process of each capability that the step of the revocation removes, whose object the
  target of the revocation still names;
- the step `reap` for a dead child;
- and none in the phases 1, 3, 6 and 8, nor for a child that leaves Alive. -/
def DestroyStepProjects : Prop :=
  ∀ (s s' : State) (target : ObjectRef) (now : UInt64) (step : Step), s.Holds → s.Quiet →
    s.destroyStep target now false = .ok (s', step) →
      let i := s.workerOf target
      let p := s.processRef i
      let r := s.recordAt i
      kernelAfter s.caps.kernel
        (if r.state = .dead then reapStep s i
        else match r.progress with
          | some (.endpoints _) => releaseSteps s s' .endpoint .endpoint
          | some (.notifications _) => releaseSteps s s' .notification .notification
          | some (.table next) =>
            if (batchAt s i next).any (·.revocation == .removing) then
              (takenFrom s s').map (.count · .capabilitySlots 1 .credit false)
            else deletionSteps s s' p (batchAt s i next)
          | _ => []) = some s'.caps.kernel

/-- **The steps of an acknowledgement on the objects** (`Destruction`, 6c). A successful
`acknowledge` in 6c is the credit of one page to the process that it reaches, of the item that
counts the first frame of its chain: that of the private pages of loaded images, or that of the
committed pages. In 6a and 6b it is no step. -/
def AcknowledgeProjects : Prop :=
  ∀ (s s' : State) (target : ObjectRef) (step : Step), s.Holds →
    s.acknowledge target = .ok (s', step) →
      let i := s.workerOf target
      kernelAfter s.caps.kernel
        (if (s.recordAt i).progress = some .frames then
          (s.pool.chainAt i).head?.toList.map fun f => .count (s.processRef i)
            (match f.kind with | .loaded => .loadedPages | .committed => .committedPages) 1 .credit
              false
        else []) = some s'.caps.kernel

/-- **The other calls are no step** (`Check and execute`). `init` alone, `exit`, `fault`, a `kill`
of an alive or of a dead process and `watch` leave the layer of the capabilities component, and in
it the state of the objects component, as it was. And `init`, `watch`, `acknowledge` and a `kill` of
a dead process or of the root leave the ledger and the dispatch as they were. The commit of a
creation, which calls `init`, takes steps of both layers, which none of these statements says:
`Krepi.SpecProperties.Lifecycle.InitMatchesCreation` does. -/
def OthersProject : Prop :=
  ∀ s : State, s.Holds →
    (∀ (p : ObjectRef) (owner : Objects.Owner),
      (s.init p owner).caps = s.caps ∧ (s.init p owner).ledger = s.ledger ∧
        (s.init p owner).dispatch = s.dispatch) ∧
    (∀ s', State.StepBy .exit s s' ∨ State.StepBy .fault s s' → s'.caps = s.caps) ∧
    (∀ (c : Ipc.Party) (h now : UInt64) (s' : State) (step : Step), s.Permits (.kill c h now) →
      s.kill c h now false = .ok (s', step) → ∀ p, s.lookup c.process h .kill = .ok p →
        ((s.recordAt p.slot.toNat).state ≠ .dying → s'.caps = s.caps) ∧
          ((s.recordAt p.slot.toNat).state = .dead ∨ s.isRoot p = true →
            s'.ledger = s.ledger ∧ s'.dispatch = s.dispatch)) ∧
    (∀ s', State.StepBy .watch s s' →
      s'.caps = s.caps ∧ s'.ledger = s.ledger ∧ s'.dispatch = s.dispatch) ∧
    ∀ s', State.StepBy .acknowledge s s' → s'.ledger = s.ledger ∧ s'.dispatch = s.dispatch

/-! ## The steps of the budget ledger -/

/-- The thread slot `t` and the thread slots downstream of it, to each of which the one before has
lent its context, at most `n`. -/
def lentFrom (s : State) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, t => t :: ((s.ledger.lentAt t).map (lentFrom s n)).getD []

/-- The steps for the end of the delivered call of thread slot `c` at the time `now`: none when its
server, the thread bound to the endpoint of the call, runs on no context of another; otherwise the
withdrawal from the server, one step for all the threads downstream of it, at most 8, and then, when
the last of them is the current thread and is running, the charge of its dispatch. -/
def endSteps (s : State) (c : Nat) (now : UInt64) : List BudgetLedger.Action :=
  let v := (s.ipc.endpointAt (s.ipc.waitAt c).source.slot.toNat).bound.slot.toNat
  if s.ledger.lentTo.any (· == some v) then
    .finish (s.threadRef v) :: (s.dispatch.toList.filter fun d =>
      (lentFrom s 8 v).getLast? == some d.thread && (s.ipc.threadAt d.thread).run == .running).map
        fun d => .account (.charge (s.threadRef d.thread) d.owner d.since now)
  else []

/-- The dispatch after a call from `s` to `s'` that takes the steps `l` of the ledger at the time
`now` and does not remove the current thread: when one of them is a charge, it continues from `now`
on the context that the current thread has after the call (the scheduler contract, `Run queues`,
Requeue); otherwise it is as it was. -/
def dispatchAfter (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) :
    Option Ipc.Dispatch :=
  let charged := l.any fun
    | .account _ => true
    | _ => false
  s.dispatch.map fun d =>
    if charged then ⟨d.thread, now, s'.ipc.contextOwner d.thread⟩ else d

/-- The delivered calls that a step from `s` to `s'` ends, by the thread slots of their callers. -/
def endedCalls (s s' : State) : List Nat :=
  (List.range (s.table.capacity .thread)).filter fun c =>
    (s.ipc.replyAt c).call == .delivered && (s'.ipc.replyAt c).call == .none

/-- The delivered calls that the drain of a step of phase 2 or 3 from `s` to `s'` for the process of
slot `i` ends. The endpoint `k` that decides is the one that the step drains, at which it leaves the
cursor, and not the source of a call that ends. While a call is in its queue the drain ends the
first of these as one that has lent nothing, whatever its reply record says, so the list is empty.
From a state that satisfies `State.PartsHold` a queue holds queued calls alone, so a step that ends
one of them ends no delivered call, and the list is that of `endedCalls` in every case. -/
def servedEnds (s s' : State) (i : Nat) : List Nat :=
  match (s'.recordAt i).progress with
  | some (.endpoints k) | some (.bindings k) =>
    if (s.ipc.endpointAt k).first = none then endedCalls s s' else []
  | _ => []

/-- The steps for the removal of the thread of slot `t` at the time `now`, by a step from `s` to
`s'`: those for the end of its own delivered call, when the step ends it; and, when it is the
current thread, the charge of its dispatch, which a charge at that end has begun again at `now` on
its own context. -/
def leaveSteps (s s' : State) (t : Nat) (now : UInt64) : List BudgetLedger.Action :=
  let ends := (endedCalls s s').flatMap (endSteps s · now)
  ends ++ (s.dispatch.toList.filter (·.thread == t)).map fun d =>
    if ends.length = 2 then .account (.charge (s.threadRef t) (s.threadRef t) now now)
    else .account (.charge (s.threadRef t) d.owner d.since now)

/-- The steps for the live reply capabilities of `l`, which a step deletes one after the other from
`s` on: those for the end of the call that each answers, in the state that the one before leaves. -/
def replySteps (now : UInt64) : State → List (ObjectRef × UInt64) → List BudgetLedger.Action
  | _, [] => []
  | s, (caller, generation) :: rest =>
    match s.replyDeleted caller generation now with
    | .ok s' => (endedCalls s s').flatMap (endSteps s · now) ++ replySteps now s' rest
    | .error _ => []

/-- **A reap is one step of the ledger, after a charge or alone** (`Reaping`). A successful `reap`
at the time `now` is, when the current thread runs on the context of the thread of the caller, the
charge of its dispatch to that thread and then the reap of the thread of the target; and otherwise
the reap alone. The dispatch continues, after a charge from `now` (`dispatchAfter`). -/
def ReapProjectsLedger : Prop :=
  ∀ (s s' : State) (c : Ipc.Party) (h now : UInt64), s.Holds → s.Permits (.reap c h now) →
    s.reap c h now false = .ok s' →
      ∃ p, s.lookup c.process h .reap = .ok p ∧ ∃ t ∈ s.threadOf p,
        let charged := s.dispatch.toList.filter (·.owner == c.thread)
        let l : List BudgetLedger.Action := charged.map (fun d =>
            .account (.charge (s.threadRef d.thread) d.owner d.since now)) ++
          [.reap (s.threadRef t) now]
        ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now

/-- **The steps of the ledger when a process leaves Alive** (`Exit`; `Faults`; `Kill`). A successful
call at the time `now` by which the process of slot `i` leaves Alive, whose thread is that of slot
`t`, takes the steps of `leaveSteps`: the withdrawal and the charge for the end of its delivered
call, when that ends; and one charge when it is the current thread, whether it runs on its own
context or on another's. So the removal of another thread is by itself no step, and nor is a death
notification. The dispatch ends when it is that of the thread, and otherwise continues, after a
charge from `now` (`dispatchAfter`; `Kill`, The server of the killed caller). -/
def LeaveProjectsLedger : Prop :=
  ∀ (s s' : State) (x : Call) (now : UInt64) (i t : Nat), s.Holds → s.Permits x →
    (match x with
      | .exit _ _ t | .fault _ _ t | .kill _ _ t | .destroyStep _ t => t = now
      | _ => False) →
      s.call x = .ok s' → i < s.table.capacity .process → (s.recordAt i).state = .alive →
        (s'.recordAt i).state ≠ .alive → s.threadOf (s.processRef i) = some t →
          ledgerAfter s.ledger (leaveSteps s s' t now) = some s'.ledger ∧
            s'.dispatch = if s.dispatch.any (·.thread == t) then none
              else dispatchAfter s s' (leaveSteps s s' t now) now

/-- **The steps of a destruction on the ledger** (`Destruction`; `Children`). A
successful `destroy_step` at the time `now` that reaches a process that is not alive takes these
steps:

- in the phases 2 and 3 those for the end of the delivered call that the step ends, if it ends one
  (`servedEnds`, `endSteps`);
- in phase 5, without a pending revocation in the 4 slots of the step, those for the live reply
  capabilities that it deletes (`replySteps`), and with one none;
- for a dead child the reap of its thread alone;
- and none in the phases 1, 4, 6 and 8.

The dispatch continues, after a charge from `now` (`dispatchAfter`). -/
def DestroyStepProjectsLedger : Prop :=
  ∀ (s s' : State) (target : ObjectRef) (now : UInt64) (step : Step), s.Holds → s.Quiet →
    s.destroyStep target now false = .ok (s', step) →
      let i := s.workerOf target
      let r := s.recordAt i
      r.state ≠ .alive →
        let l : List BudgetLedger.Action :=
          if r.state = .dead then
            (s.threadOf (s.processRef i)).toList.map fun t => .reap (s.threadRef t) now
          else match r.progress with
            | some (.endpoints _) | some (.bindings _) =>
              (servedEnds s s' i).flatMap (endSteps s · now)
            | some (.table next) =>
              if (batchAt s i next).any (·.revocation == .removing) then []
              else replySteps now (s.putCaps s'.caps) (((batchAt s i next).filter
                (·.kind == .reply)).map fun e => (e.object, e.badge))
            | _ => []
        ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now

end Krepi.SpecProperties.Lifecycle
