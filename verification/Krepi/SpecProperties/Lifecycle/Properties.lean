module

public import Krepi.SpecProperties.Lifecycle.Errors

/-!
# Lifecycle: properties of the entries

Seven properties of the entries of the component, beside the order of its errors
(`Krepi.SpecProperties.Lifecycle.Errors`)
(`docs/domains/objects-capabilities/lifecycle/contract.md`):

1. `FirstCauseDecides`: an exit, a fault and a kill of an alive process write the reason, the code
   and the fault record of their cause, and no later call changes them (`States and exit reasons`,
   First to arrive).
2. `DeathSignalledOnce`: that call signals each registered notification that is still there once, in
   the order of the positions, and no other call signals but a `watch` that comes too late
   (`Death notifications`).
3. `ReapAtDead`: a reap succeeds exactly for the owner of a dead process, whatever still refers to
   it, and returns its limits and the holdings of its thread (`Reaping`).
4. `DestructionCompletes`: every step of a destruction leaves fewer steps to make, at most those of
   the formula of the contract, and an uninterrupted kill ends (`Destruction`; `Work bounds`).
5. `ChildrenInOrder`: phase 7 works from the first child down, and a parent is dead after its
   children (`Children`).
6. `ReclaimInOrder`: the phases come one after the other, the pages return after the invalidation of
   the ASID and the reset of the tables, the ASID after the pages, and an object after its drain;
   and each step of a scan goes on from its cursor, in the order of the slots (`Destruction`).
7. `WritesWithin`: what each entry may write, by field and value, and which waits it may end, with
   what outcome (`Check and execute`).

The statements take the invariants of the component as their premise. `DestructionCompletes`, and
`WritesWithin` for the entries that end waits, take `State.PartsHold` besides, and say so where they
do. The expected values are written from the contract. The definitions below read a state, but for
`signalAll`, which repeats the `signal` of the waits component with `State.afterCompletion`,
`afterPlans`, `killAndSettle` and `killsFrom`, which repeat calls of `acknowledge` and `kill`,
`drainedBefore` and `scanWithin`, which repeat `State.drain`, `State.drainStep` and the `drain_step`
of the IPC component, and `ReclaimInOrder` and `stepWithin`, which take the cursor and the tables of
phase 5 from the step of the capabilities component.
`FirstCauseDecides` compares the kill of a dying process with `destroy_step`, and
`DeathSignalledOnce` a call with the same one without a registration. A defect of one of these
shows on both sides of a statement that uses it.
-/

@[expose] public section

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Item ObjectRef Owner Pool SplitItem)

/-! ## 1. The first cause -/

/-- The record of a process that has left Alive for a cause, from its record `r` while it was alive:
dying in phase 1, with the reason, the code and the fault record of the cause, and with none of the
four registrations. -/
def leftFor (r : Record) (reason : Reason) (code : UInt32) (fault : Option FaultRecord) : Record :=
  { r with state := .dying, reason := some reason, code, fault
           watches := [none, none, none, none], progress := some .devices }

/-- Whether the object of slot `i` of the pool `q` in `s` is still in its slot in `s'`. -/
def staysIn (s s' : State) (q : Pool) (i : Nat) : Prop :=
  s.occupied q i = true ∧ s'.occupied q i = true ∧ s'.generationAt q i = s.generationAt q i

/-- **The first cause decides** (`States and exit reasons`, First to arrive; `Exit`; `Faults`;
`Kill`).

- An `exit` with a code below $2^{32}$ by an alive process other than the root leaves it with the
  reason Exited and that code, and a `fault` with the reason Faulted, the code 0 and the record that
  it passes; neither returns to the thread. A `kill` of an alive process other than the root leaves
  it with the reason Killed, the code 0 and no record; it does not return to a caller that kills
  itself, and otherwise it gives `Again`. A `kill` of a dying process is one `destroy_step` of it,
  in the state and in what it gives (`Kill`, The call).
- A process that has left Alive never returns to it, and no call of an entry changes its reason, its
  code or its fault record, until it is reaped.
- A `kill` of a dead process succeeds and changes nothing; and an `exit` with such a code or a
  `fault` of a process that is not alive, or with a reference that is not live, changes nothing and
  does not return. -/
def FirstCauseDecides : Prop :=
  ∀ s : State, s.Holds →
    (∀ (c : Ipc.Party) (code now : UInt64) (s' : State) (step : Step),
      s.Permits (.exit c code now) → isTheRoot s c.process = false →
        s.exit c code now false = .ok (s', step) →
          let i := c.process.slot.toNat
          s'.recordAt i = leftFor (s.recordAt i) .exited (UInt32.ofNat code.toNat) none ∧
            step = .noReturn) ∧
    (∀ (p : ObjectRef) (record : FaultRecord) (now : UInt64) (s' : State) (step : Step),
      s.Permits (.fault p record now) → isTheRoot s p = false →
        s.fault p record now false = .ok (s', step) →
          let i := p.slot.toNat
          s'.recordAt i = leftFor (s.recordAt i) .faulted 0 (some record) ∧ step = .noReturn) ∧
    (∀ (c : Ipc.Party) (h now : UInt64) (s' : State) (step : Step), s.Permits (.kill c h now) →
      s.kill c h now false = .ok (s', step) →
        let p := objectOf s c.process h
        let i := p.slot.toNat
        ((s.recordAt i).state = .alive → isTheRoot s p = false →
          s'.recordAt i = leftFor (s.recordAt i) .killed 0 none ∧
            step = if p = c.process then .noReturn else .again) ∧
          ((s.recordAt i).state = .dying → s.destroyStep p now false = .ok (s', step)) ∧
          ((s.recordAt i).state = .dead → s' = s ∧ step = .done)) ∧
    (∀ (e : EntryPoint) (s' : State), State.StepBy e s s' → ∀ i < s.table.capacity .process,
      staysIn s s' .process i → (s.recordAt i).state ≠ .alive →
        (s'.recordAt i).state ≠ .alive ∧ (s'.recordAt i).reason = (s.recordAt i).reason ∧
          (s'.recordAt i).code = (s.recordAt i).code ∧
          (s'.recordAt i).fault = (s.recordAt i).fault) ∧
    ∀ (p : ObjectRef) (now : UInt64) (armed : Bool),
      (named s .process p && (s.recordAt p.slot.toNat).state == .alive) = false →
        (∀ (t : ObjectRef) (code : UInt64), code.toNat < 0x100000000 →
          s.exit ⟨t, p⟩ code now armed = .ok (s, .noReturn)) ∧
          ∀ record : FaultRecord, s.fault p record now armed = .ok (s, .noReturn)

/-! ## 2. The death notifications -/

/-- The registrations of a record whose notifications are still there, in the order of the
positions. -/
def liveRegistrations (s : State) (r : Record) : List Registration :=
  (r.watches.filterMap id).filter fun w => named s .notification w.notification

/-- The state after one signal for each of the registrations, one after the other: a `signal` of
the waits component by the kernel, and the thread that it completes ready. -/
def signalAll (s : State) (l : List Registration) : Except Error State :=
  l.foldlM (fun s w =>
    (s.afterCompletion (s.waits.signal (.reference w.notification) w.bits)).map (·.1)) s

/-- The state in which the process of slot `i` has no registration. -/
def unwatched (s : State) (i : Nat) : State :=
  s.modifyRecord i ({ · with watches := [none, none, none, none] })

/-- Whether thread slot `t` holds a thread that waits directly on the notification of slot `k`, is
in the waiter queue of no other notification, is neither in the queue of an endpoint nor its
receiver, and is in no call. -/
def waitsOnlyOn (s : State) (t k : Nat) : Prop :=
  let w := s.waits.waitAt t
  s.occupied .thread t = true ∧ w.kind = .notification ∧ w.source = some (s.refAt .notification k) ∧
    (s.ipc.replyAt t).call = .none ∧
    (∀ j < s.table.capacity .notification, j ≠ k → t ∉ s.waits.queue (.waiters j)) ∧
    ∀ j < s.table.capacity .endpoint, (s.ipc.endpointAt j).receiver ≠ some t ∧ t ∉ s.ipc.queue j

/-- Whether nothing is signalled from `s` to `s'`: every notification that stays keeps its word, and
a thread that waits directly on one of them, and on nothing else, waits on, but for the thread of
the slot `leaving`, if one is named, whose process the call ends. -/
def nothingSignalled (s s' : State) (leaving : Option Nat) : Prop :=
  ∀ k < s.table.capacity .notification, staysIn s s' .notification k →
    (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word ∧
      ∀ t < s.table.capacity .thread, some t ≠ leaving → waitsOnlyOn s t k →
        (s'.waits.waitAt t).kind = .notification ∧
          (s'.waits.waitAt t).generation = (s.waits.waitAt t).generation

/-- **A death is signalled once** (`Death notifications`, its five rules).

- The call by which a process leaves Alive does what it does for the same process without a
  registration, which signals nothing: a notification on which the thread of the process waited
  keeps its word too (`Kill`, The outcome of the wait). Then it signals, one after the other in the
  order of the positions, each registered notification that is still there, with the bits of its
  registration. So it signals nothing for a registration whose notification is gone, nor to a later
  notification of its slot. That no registration is left is in `FirstCauseDecides` and, for a child
  that the destruction of its owner reaches, in `ChildrenInOrder`.
- A `watch` of a process that is not alive signals the notification with the bits, and does nothing
  else.
- No other call signals: that of a creation, a later step or kill, an `acknowledge`, a reap and a
  `watch` that registers. -/
def DeathSignalledOnce : Prop :=
  ∀ (s s' : State) (x : Call), s.Holds → s.Permits x → s.call x = .ok s' →
    (∀ i < s.table.capacity .process, (s.recordAt i).state = .alive →
      (s'.recordAt i).state ≠ .alive →
        ∃ s1, (unwatched s i).call x = .ok s1 ∧
          nothingSignalled s s1 (s.threadOf (s.processRef i)) ∧
            signalAll s1 (liveRegistrations s (s.recordAt i)) = .ok s') ∧
    match x with
    | .watch c process notification bits =>
      if (s.recordAt (objectOf s c.process process).slot.toNat).state = .alive then
        nothingSignalled s s' none
      else signalAll s [⟨objectOf s c.process notification, bits⟩] = .ok s'
    | _ => (∀ i < s.table.capacity .process, (s.recordAt i).state = .alive →
        (s'.recordAt i).state = .alive) → nothingSignalled s s' none

/-! ## 3. The reap -/

/-- The quota record in process slot `i`. -/
def quotaAt (s : State) (i : Nat) : Objects.QuotaRecord :=
  ((s.table.slot? .process i).map (·.record)).getD .zero

/-- **A reap at Dead** (`Reaping`).

- `reap` succeeds exactly when the handle names a process with CONTROL that passes the lookup, the
  process of the caller is the owner of that process, and it is dead. How many capabilities, bound
  endpoints or other references still name it or its thread is asked nowhere.
- What the split of the creation took returns, as sums: each of the five split limits of the owner
  grows by that of the process, its usage of child processes falls by one, and every other limit and
  usage stays; and each class of the thread of the owner holds what it held and what the thread of
  the process held.
- One process slot and one thread slot are allocated less. The process leaves the chain of its
  owner, whose other children keep their order. No capability is touched, and neither the process
  nor its thread is named by its reference any more, so a `query` that succeeded for the process
  gives `StaleReference` with the same handle. That every other lookup does follows with
  `ErrorsAsListed`. -/
def ReapAtDead : Prop :=
  ∀ (s : State) (c : Ipc.Party) (h now : UInt64), s.Holds → s.Permits (.reap c h now) →
    let p := objectOf s c.process h
    let i := p.slot.toNat
    let o := c.process.slot.toNat
    ((∃ s', s.reap c h now false = .ok s') ↔ firstBroken (processRows s c.process h 2) = none ∧
      s.ownerAt .process i = some (.process c.process) ∧ (s.recordAt i).state = .dead) ∧
    ∀ s', s.reap c h now false = .ok s' →
      (∀ x ∈ Item.all,
        ((quotaAt s' o).get x).limit.toNat = ((quotaAt s o).get x).limit.toNat +
            (if x ∈ SplitItem.all.map (·.item) then ((quotaAt s i).get x).limit.toNat else 0) ∧
          ((quotaAt s' o).get x).used + (if x = .childProcesses then 1 else 0) =
            ((quotaAt s o).get x).used) ∧
      (∀ t ∈ s.threadOf p, ∀ u ∈ s.threadOf c.process,
        (∀ k ∈ BudgetLedger.Class.all, (s'.ledger.state.recordAt u).holding k =
          (s.ledger.state.recordAt u).holding k + (s.ledger.state.recordAt t).holding k) ∧
          named s' .thread (s.threadRef t) = false) ∧
      (∀ q ∈ [Pool.process, .thread], s'.table.allocatedIn q + 1 = s.table.allocatedIn q) ∧
      s'.childrenAt o = (s.childrenAt o).filter (· ≠ i) ∧
      s'.caps.tables = s.caps.tables ∧ named s' .process p = false ∧
      ∀ (q : Ipc.Party) (g : UInt64) (status : Status), objectOf s q.process g = p →
        s.query q g 0 = .ok status → s'.query q g 0 = .error .staleReference

/-! ## 4. The steps of a destruction -/

/-- $\lceil n / size \rceil$. -/
def batches (size n : Nat) : Nat := (n + (size - 1)) / size

/-- The cursor of the scan of phase `n`, 2 to 5, of a record: that of its progress in that phase,
and 0 before it. -/
def cursorOf (r : Record) (n : Nat) : Nat :=
  if r.stage = n then
    match r.progress with
    | some (.endpoints c) | some (.bindings c) | some (.notifications c) => c
    | some (.table next) => next.toNat
    | _ => 0
  else 0

/-- The steps of phase `n` that find nothing to end, for a scan of `size` slots a step over
`capacity`: at least the one that begins the next phase; none once the phase is over. -/
def scansLeft (r : Record) (n size capacity : Nat) : Nat :=
  if n < r.stage then 0 else max 1 (batches size (capacity - cursorOf r n))

/-- The threads that wait in a call or a receive on the endpoint of slot `k`. -/
def waitersAt (s : State) (k : Nat) : Nat :=
  (List.range (s.table.capacity .thread)).countP fun t =>
    ((s.ipc.waitAt t).kind == .call || (s.ipc.waitAt t).kind == .receive) &&
      (s.ipc.waitAt t).source == s.refAt .endpoint k

/-- The endpoints that the process of slot `i` owns, by slot. -/
def ownEndpoints (s : State) (i : Nat) : List Nat :=
  (List.range (s.table.capacity .endpoint)).filter (s.owns (s.processRef i) .endpoint)

/-- The endpoints that others own and whose bound thread is that of the process of slot `i`. -/
def boundEndpoints (s : State) (i : Nat) : List Nat :=
  (List.range (s.table.capacity .endpoint)).filter fun k =>
    s.occupied .endpoint k && !s.owns (s.processRef i) .endpoint k &&
      (s.threadOf (s.processRef i)).any fun t => (s.ipc.endpointAt k).bound == s.threadRef t

/-- The notifications that the process of slot `i` owns. -/
def ownNotifications (s : State) (i : Nat) : List Nat :=
  (List.range (s.table.capacity .notification)).filter (s.owns (s.processRef i) .notification)

/-- The steps of the pending revocations that the teardown of the table of the process of slot `i`
meets: for each entry that is marked, one for every 4 capabilities below it, and at least one. -/
def pendingSteps (s : State) (i : Nat) : Nat :=
  ((List.range s.caps.state.slots).map fun j =>
    ((s.pendingAt i j).map fun n => max 1 (batches 4 n)).getD 0).sum

/-- The steps that the destruction of the process of slot `i` alone still takes, each with the
acknowledgements of its plans, phase 0 with them for an alive process: by its stage, what is left of
each phase. An endpoint takes one step for each thread that waits on it and one more, the step of 6a
or 6b is made once its plan has been given, and 6c takes one step for every 64 frames and a last
one. -/
def ownSteps (s : State) (i : Nat) : Nat :=
  let r := s.recordAt i
  let g := r.stage
  let ends (n : Nat) (l : List Nat) := ((l.filter (!r.passed n ·)).map (waitersAt s · + 1)).sum
  let once (b : Bool) := if b then 1 else 0
  if g = 11 then 0
  else
    once (g = 0) + once (g ≤ 1) +
      (scansLeft r 2 64 (s.table.capacity .endpoint) + ends 2 (ownEndpoints s i)) +
      (scansLeft r 3 64 (s.table.capacity .endpoint) + ends 3 (boundEndpoints s i)) +
      (scansLeft r 4 64 (s.table.capacity .notification) +
        ((ownNotifications s i).filter (!r.passed 4 ·)).length) +
      (scansLeft r 5 4 s.caps.state.slots + if g ≤ 5 then pendingSteps s i else 0) +
      once (g ≤ 6 && r.progress != some (.asid true)) +
      once (g ≤ 7 && r.progress != some (.tables true)) +
      (if g ≤ 8 then batches 64 (s.pool.chainAt i).length + 1 else 0) + once (g ≤ 9) + 1

/-- The descendants of the process of slot `i`, each before its own, at most `n` generations. -/
def descendantsFrom (s : State) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i => (s.childrenAt i).flatMap fun j => j :: descendantsFrom s n j

/-- The descendants of the process of slot `i`. -/
def descendants (s : State) (i : Nat) : List Nat :=
  descendantsFrom s (s.table.capacity .process) i

/-- **The measure.** The steps that the destruction of the process of slot `i` still takes: its own,
and for each descendant its own and its reap. -/
def stepsLeft (s : State) (i : Nat) : Nat :=
  ownSteps s i + ((descendants s i).map (ownSteps s · + 1)).sum

/-- The formula of the contract for the process of slot `i` (`Work bounds`, The long operation):
$s_1 + 2 \lceil e / S \rceil + (o_e + b)(t + 1) + \lceil n / S \rceil + o_n + \lceil c / 4 \rceil +
r + \lceil m / 64 \rceil + 5$, with $s_1 = 1$ and $S = 64$. -/
def stepBound (s : State) (i : Nat) : Nat :=
  let cap := s.table.capacity
  1 + 2 * batches 64 (cap .endpoint) +
    ((ownEndpoints s i).length + (boundEndpoints s i).length) * (cap .thread + 1) +
    batches 64 (cap .notification) + (ownNotifications s i).length + batches 4 s.caps.state.slots +
    pendingSteps s i + batches 64 (s.pool.chainAt i).length + 5

/-- A result of a step for `target` after its plans, at most `n`, have been executed and
acknowledged. -/
def afterPlans (target : ObjectRef) : Nat → State × Step → Except Error (State × Step)
  | n + 1, (s, .plan _) => do afterPlans target n (← s.acknowledge target)
  | _, x => .ok x

/-- One call of `kill` with its plans, of which a step gives at most 64 one after the other. -/
def killAndSettle (c : Ipc.Party) (h now : UInt64) (s : State) : Except Error (State × Step) := do
  afterPlans (objectOf s c.process h) 64 (← s.kill c h now false)

/-- The state after `n` calls of `kill` with their plans and nothing in between, the call `k` at the
time `now k`. -/
def killsFrom (s : State) (c : Ipc.Party) (h : UInt64) (now : Nat → UInt64) :
    Nat → Except Error State
  | 0 => .ok s
  | n + 1 => do pure (← killAndSettle c h (now n) (← killsFrom s c h now n)).1

/-- **A destruction completes** (`Destruction`; `Work bounds`, The long operation; `Kill`).

- From a state that satisfies `State.PartsHold` and has no plan in flight, `destroy_step` for a
  dying target succeeds, and so do the acknowledgements of its plans, at most 64; then no plan is in
  flight, and the steps left (`stepsLeft`) are fewer.
- The steps left of a process are at most those of the formula of the contract, and for each
  descendant those of the formula for it and two, its phase 0 and its reap; phase 0 comes before
  them for an alive process.
- A `kill` that passes its checks, of a process that is not the root and by a caller that is neither
  it nor a descendant of it, makes it dead within the steps left when it is repeated, with nothing
  in between, provided that every state between two calls satisfies `State.PartsHold`. That the
  premise holds along the way is not a part of the statement.
- While no descendant of a dying process is alive, a step of another component that meets the
  requirements does not make its steps left more. An alive descendant can still create objects and
  children, so then they can grow. -/
def DestructionCompletes : Prop :=
  (∀ (s : State) (target : ObjectRef) (now : UInt64), s.Holds → s.PartsHold → s.Quiet →
    named s .process target = true → (s.recordAt target.slot.toNat).state = .dying →
      ∃ x y, s.destroyStep target now false = .ok x ∧ afterPlans target 64 x = .ok y ∧
        (∀ plan, y.2 ≠ .plan plan) ∧ y.1.Quiet ∧
          stepsLeft y.1 target.slot.toNat < stepsLeft s target.slot.toNat) ∧
  (∀ (s : State) (i : Nat), s.Holds → s.occupied .process i = true →
    stepsLeft s i ≤ (if (s.recordAt i).state = .alive then 1 else 0) + stepBound s i +
      ((descendants s i).map (stepBound s · + 2)).sum) ∧
  (∀ (s : State) (c : Ipc.Party) (h : UInt64) (now : Nat → UInt64), s.Holds →
    s.Permits (.kill c h (now 0)) → firstBroken (processRows s c.process h 2) = none →
      let p := objectOf s c.process h
      let i := p.slot.toNat
      isTheRoot s p = false → c.process.slot.toNat ∉ i :: descendants s i →
        (∀ n s', killsFrom s c h now n = .ok s' → s'.PartsHold) →
          ∃ n ≤ stepsLeft s i, ∃ s', killsFrom s c h now n = .ok s' ∧
            named s' .process p = true ∧ (s'.recordAt i).state = .dead) ∧
  ∀ (s s' : State) (i : Nat), s.Holds → s.OtherStepSound s' → s.occupied .process i = true →
    (s.recordAt i).state = .dying → (∀ j ∈ descendants s i, (s.recordAt j).state ≠ .alive) →
      stepsLeft s' i ≤ stepsLeft s i

/-! ## 5. The children -/

/-- **The children come in order** (`Children`).

- After a creation the chain of each process that stays is as it was, or has at its end the new
  process, which that process owns; that the chain of the creator has it is `InitChildrenLinked`.
  Every other call takes from each chain the processes that it reaps, and leaves the rest in their
  order. So a chain is in the order of creation.
- In phase 7 the target `t` of a step reaches the process `w` of the first child of the first child
  and so on (`State.workerOf`). When `w` is alive, it leaves Alive with the reason Killed, and the
  step gives that the calling thread does not return when it is the thread of `w`, and otherwise
  `Again`. When `w` is dead, the step reaps it, so its reason was the one that it had, and gives
  `Again`. When `w` is in phase 7, it has no child, and it is dead after the step, which ends the
  operation when `w` is the target. In each case every other process keeps its state.
- So no process is dead with a child: when a step makes `w` dead, its chain is empty. -/
def ChildrenInOrder : Prop :=
  (∀ (e : EntryPoint) (s s' : State), s.Holds → State.StepBy e s s' →
    ∀ o < s.table.capacity .process, staysIn s s' .process o →
      let rest := (s.childrenAt o).filter (s'.occupied .process ·)
      if e = .init then s'.childrenAt o = s.childrenAt o ∨
        ∃ j, s.occupied .process j = false ∧ s'.owns (s.processRef o) .process j = true ∧
          s'.childrenAt o = s.childrenAt o ++ [j]
      else s'.childrenAt o = rest) ∧
  ∀ (s s' : State) (target : ObjectRef) (now : UInt64) (step : Step), s.Holds → s.Quiet →
    s.destroyStep target now false = .ok (s', step) →
      let w := s.workerOf target
      let r := s.recordAt w
      (∀ j < s.table.capacity .process, j ≠ w → (s'.recordAt j).state = (s.recordAt j).state) ∧
        (r.state = .alive → s'.recordAt w = leftFor r .killed 0 none ∧
          step = if s.dispatch.any (fun d => s.homeAt d.thread == some (s.processRef w)) then
            .noReturn else .again) ∧
        (r.state = .dead → s'.occupied .process w = false ∧ step = .again) ∧
        ((r.progress = some .children ∨ (s'.recordAt w).state = .dead ∧ r.state = .dying) →
          s.childrenAt w = [] ∧ s'.recordAt w = { r with state := .dead, progress := none } ∧
            step = if w = target.slot.toNat then .done else .again)

/-! ## 6. The order of the reclaim -/

/-- What a step of the dying process of slot `i` gives in the phases 1 to 6: the release plan of its
ASID in 6a, the reset plan of its tables in use in 6b, the zero plan of the first frame of its chain
in 6c while there is one, and otherwise `Again`. -/
def stepGives (s : State) (i : Nat) : Step :=
  match (s.recordAt i).progress with
  | some (.asid _) => .plan (.release (((s.addressSpaces.getD i none).map (·.asid)).getD 0))
  | some (.tables _) => .plan (.reset (s.spaceAt i).tables)
  | some .frames =>
    match s.pool.chainAt i with
    | held :: _ => .plan (.zero held.frame)
    | [] => .again
  | _ => .again

/-- Whether the release of the object in slot `k` of the pool `q`, by a step from `s` to `s'` of the
dying process of slot `w` in phase 2 or 4, keeps the order of the scan (`Destruction`, The scan): no
lower slot holds an object that the process owns, every other slot of the pool stays occupied or
free as it was, and the cursor stands at the next slot. -/
def releasedInOrder (s s' : State) (w : Nat) (q : Pool) (k : Nat) : Prop :=
  s.owns (s.processRef w) q k = true ∧
    (∀ j < k, s.owns (s.processRef w) q j = false) ∧
    (∀ j < s.table.capacity q, j ≠ k → s'.occupied q j = s.occupied q j) ∧
    cursorOf (s'.recordAt w) (s.recordAt w).stage = k + 1

/-- Whether the drain of the waits on `target` from `s1` leaves the waits of `s'`, and has gone on
until `waits::drain` gives none. -/
def drainedBefore (s1 s' : State) (target : Waits.DrainTarget) : Prop :=
  ∃ s2, s1.drain target = .ok s2 ∧ (s2.waits.drain target).map (·.2) = .ok none ∧
    s'.waiting = s2.waiting ∧ s'.threads = s2.threads

/-- The first object that a step of the phases 2 to 4 of the dying process of slot `w` finds
(`Destruction`, The scan): the lowest slot from the cursor on that holds an object of the phase,
within 64 slots. -/
def scanStop (s : State) (w : Nat) : Option Nat :=
  let r := s.recordAt w
  let c := cursorOf r r.stage
  (match r.stage with
    | 2 => ownEndpoints s w
    | 3 => boundEndpoints s w
    | 4 => ownNotifications s w
    | _ => []).find? fun k => c ≤ k && k < c + 64

/-- The progress after a step of the phases 1 to 4 that finds no object: the cursor behind the 64
slots that it has examined, or the start of the next phase, whose cursor is 0, when they reach the
end of the pool. -/
def scanNext (s : State) (w : Nat) : Progress :=
  let r := s.recordAt w
  let c := cursorOf r r.stage + 64
  match r.stage with
  | 2 => if c < s.table.capacity .endpoint then .endpoints c else .bindings 0
  | 3 => if c < s.table.capacity .endpoint then .bindings c else .notifications 0
  | 4 => if c < s.table.capacity .notification then .notifications c else .table 0
  | _ => .endpoints 0

/-- What a step from `s` to `s'` of the dying process of slot `w` does in the phases 1 to 4. When it
finds no object (`scanStop`), it writes the progress alone (`scanNext`). At an endpoint it makes the
one `ipc::drain_step` that the IPC component gives there: while that gives `more`, the cursor stays
at the endpoint; and once it gives `drained`, phase 3 moves the cursor behind the endpoint, and
phase 2 releases it. A notification is released at once. Each release follows the drain of the waits
on the object. -/
def scanWithin (s s' : State) (w : Nat) (now : UInt64) : Prop :=
  let r := s.recordAt w
  let ends (i : Ipc.State) (p : Progress) : Prop := s'.caps = s.caps ∧ s'.threads = i.threads ∧
    s'.endpoints = i.endpoints ∧ s'.recordAt w = { r with progress := some p }
  match scanStop s w with
  | none => s' = s.setProgress w (scanNext s w)
  | some k =>
    if r.stage = 4 then s'.occupied .notification k = false ∧
      releasedInOrder s s' w .notification k ∧
        drainedBefore s s' (.notification (s.refAt .notification k))
    else match s.ipc.drainStep (s.refAt .endpoint k) now with
      | .ok (i, .more) => ends i (if r.stage = 2 then .endpoints k else .bindings k)
      | .ok (i, .drained bound) =>
        if r.stage = 3 then ends i (.bindings (k + 1))
        else s'.occupied .endpoint k = false ∧ releasedInOrder s s' w .endpoint k ∧
          ∃ s1, s.drainStep (s.refAt .endpoint k) now = .ok (s1, .drained bound) ∧
            drainedBefore s1 s' (.endpoint (s.refAt .endpoint k) bound)
      | .error _ => False

/-- **What a process held is reclaimed in order** (`Destruction`, Order, The scan, Acknowledgement).

- The stage of a process never falls until its reap, and rises by one at most in a call, so no phase
  and no sub-step is left out; that of 6a and of 6b rises by `acknowledge` alone. A step of the
  phases 1 to 6 gives what its sub-step asks for (`stepGives`).
- A frame leaves the chain of a process only by `acknowledge` in 6c, the first of its chain, after
  the acknowledgements of the release plan of its ASID and of the reset of its tables; the address
  space of a process changes only in 6d, when it holds no frame and its usages of committed and
  loaded pages are 0, and then its ASID is free at the same generation and every other one is as it
  was.
- A step of the phases 1 to 4 is that of the scan (`scanWithin`): it stops at the first object of
  its phase within 64 slots. It releases an endpoint only when `ipc::drain_step` has given
  `drained`, and after `waits::drain` with its bound thread has given none, and a notification only
  after `waits::drain` has given none; so the threads that these calls end wait no more. A release
  is that of one object, which the process owns, and none is made while a lower slot of the pool
  holds another one of it (`releasedInOrder`).
- A step of phase 5 leaves the cursor where `Tables::teardown_step` leaves it, and begins 6a once
  that is complete. -/
def ReclaimInOrder : Prop :=
  (∀ (e : EntryPoint) (s s' : State) (i : Nat), s.Holds → State.StepBy e s s' →
    i < s.table.capacity .process → staysIn s s' .process i →
      let g := (s.recordAt i).stage
      let g' := (s'.recordAt i).stage
      (g ≤ g' ∧ g' ≤ g + 1) ∧ ((g = 6 ∨ g = 7) → e ≠ .acknowledge → g' = g) ∧
        (s'.pool.chainAt i ≠ s.pool.chainAt i → e = .acknowledge ∧ g = 8 ∧
          s'.pool.chainAt i = (s.pool.chainAt i).tail) ∧
        (s'.addressSpaces.getD i none ≠ s.addressSpaces.getD i none →
          (g = 9 ∧ g' = 10) ∧ s.pool.chainAt i = [] ∧ s.usageAt i .committedPages = 0 ∧
            s.usageAt i .loadedPages = 0 ∧ s'.addressSpaces.getD i none = none ∧
            ∀ x ∈ s.addressSpaces.getD i none,
              s'.asids = s.asids.set (x.asid - 1) ⟨false, x.generation⟩)) ∧
  ∀ (s s' : State) (target : ObjectRef) (now : UInt64) (step : Step), s.Holds → s.Quiet →
    s.destroyStep target now false = .ok (s', step) →
      let w := s.workerOf target
      let g := (s.recordAt w).stage
      (1 ≤ g → g ≤ 9 → step = stepGives s w) ∧
        (1 ≤ g → g ≤ 4 → scanWithin s s' w now) ∧
        (g = 5 → (s.caps.state.teardownStep (s.processRef w)
          (UInt64.ofNat (cursorOf (s.recordAt w) g))).map (fun x => some (match x.2 with
            | .next n => Progress.table n
            | .complete => .asid false)) = .ok (s'.recordAt w).progress)

/-! ## 7. What the entries write -/

/-- A record without its four links in the chains of children. -/
def unchained (r : Record) : Record :=
  { r with firstChild := none, lastChild := none, previousSibling := none, nextSibling := none }

/-- Whether process slot `i` holds in `s'` the pages, the address space and the mark of a staged
creation that it holds in `s`. -/
def sameSpace (s s' : State) (i : Nat) : Prop :=
  s'.spaceAt i = s.spaceAt i ∧ s'.pool.chainAt i = s.pool.chainAt i ∧
    s'.addressSpaces.getD i none = s.addressSpaces.getD i none ∧
    s'.staged.getD i false = s.staged.getD i false

/-- Whether the process of slot `i`, which was dead with its thread in slot `t`, is gone from `s` to
`s'`. Its record is cleared, and so are its space, what it had staged, the process of the thread and
the wait record of the thread, which are those of a slot that nothing has used. So is the slot of
the thread in the IPC component, but that a thread slot that retires, at the generation of the
thread that it held last, keeps the generation of its replies. Every other record keeps all but its
links; and what other slots hold of pages, address spaces, homes and waits stays, with the
endpoints, the notifications and the ASIDs. -/
def slotsReaped (s s' : State) (i t : Nat) : Prop :=
  let retired := s'.threadRef t = s.threadRef t
  (s'.recordAt i = .cleared ∧ s'.spaceAt i = .empty ∧ s'.staged.getD i false = false) ∧
    (∀ j, j ≠ i → unchained (s'.recordAt j) = unchained (s.recordAt j) ∧ sameSpace s s' j) ∧
    s'.homes = s.homes.set t none ∧ s'.waiting = s.waiting.set t .fresh ∧
    s'.ipc.threadAt t = { Ipc.ThreadSlot.fresh with reply := { Ipc.ReplyRecord.fresh with
      generation := if retired then (s.ipc.replyAt t).generation else 1 } } ∧
    (∀ u, u ≠ t → s'.ipc.threadAt u = s.ipc.threadAt u) ∧
    s'.endpoints = s.endpoints ∧ s'.notifications = s.notifications ∧ s'.deadlines = s.deadlines ∧
    s'.asids = s.asids ∧ s'.pool.stack = s.pool.stack ∧ s'.contents = s.contents ∧
    s'.caps.tables = s.caps.tables

/-- What a call that ends waits may do to the thread of slot `u`, whose process it does not end:

- no wait and no pause begins, and of its wait record nothing else changes but its links in the
  queues; so the generation stays, by which a later completion is refused. The two copies of the
  record agree;
- the thread is ready when its wait or its pause has ended, and otherwise keeps its scheduling
  state. Its saved context stays, and so do the sources registered in its wait set, but for those
  that go when its wait on the set ends;
- while no wait of it ends, its result registers and its reply record stay, but for the call that it
  serves. When its wait ends it has no call, and the generation of its replies rises by 1 if the
  call was delivered (the IPC contract, `Replies`, After the end of a call);
- it serves the call that it served, unless that call has ended;
- its pause ends exactly when the capability in the table of its own process that the pause names is
  deleted. -/
def threadWithin (s s' : State) (u : Nat) : Prop :=
  let w := s.waits.waitAt u
  let w' := s'.waits.waitAt u
  let r := s.ipc.replyAt u
  let r' := s'.ipc.replyAt u
  ((w'.kind = .none ∨ w'.kind = w.kind) ∧ (w.pause = none → w'.pause = none) ∧
      { w' with kind := w.kind, pause := w.pause, queue := w.queue, direct := w.direct
                deadlines := w.deadlines } = w) ∧
    s'.ipc.waitAt u = s'.waits.ipcWait u ∧
    (s'.ipc.threadAt u).run = (if w'.kind = w.kind ∧ w'.pause = w.pause then (s.ipc.threadAt u).run
      else .ready) ∧
    (s'.waits.threadAt u).context = (s.waits.threadAt u).context ∧
    (∀ i < Waits.WAIT_SET_SOURCES, (s'.waits.registrationAt u i).map (·.source) =
        (s.waits.registrationAt u i).map (·.source) ∨
      w.kind = .waitSet ∧ w'.kind = .none ∧ s'.waits.registrationAt u i = none) ∧
    (if w'.kind = w.kind then (s'.waits.threadAt u).results = (s.waits.threadAt u).results ∧
        { r' with serving := r.serving } = r
      else r'.call = .none ∧
        r'.generation = if r.call = .delivered then r.generation + 1 else r.generation) ∧
    r'.serving = r.serving.filter (fun c => (s'.ipc.replyAt c).call == .delivered) ∧
    ∀ e ∈ w.pause,
      (s.homeAt u).any (fun p => p.slot == e.process && p.generation == e.epoch) = true →
      if s.caps.state.live e = true ∧ s'.caps.state.live e = false then w'.pause = none
      else w'.pause = some e

/-- Whether a step that acts on the process of slot `w` may end the wait of the thread of slot `u`,
whose process it does not end (`Destruction`, the phases of its table), by the stage of the process:
in phase 0 a wait on a notification that a registration of the process names; in phase 2 a call or a
receive on an endpoint that it owns, and in phase 3 on one that others own and whose bound thread is
its thread; in phase 4 a wait on a notification that it owns; in the phases 0, 2 and 4 also a wait
on a wait set that holds such an object; and in phase 5 a delivered call of which the table of the
process holds the live reply capability. In every other phase none. -/
def mayEnd (s : State) (w u : Nat) : Bool :=
  let x := s.waits.waitAt u
  let r := s.ipc.replyAt u
  let among (q : Pool) (l : List Nat) (o : ObjectRef) : Bool := l.any fun k => s.refAt q k == o
  let inSet (q : Pool) (l : List Nat) : Bool := x.kind == .waitSet &&
    (List.range Waits.WAIT_SET_SOURCES).any fun i =>
      (s.waits.registrationAt u i).any fun y => among q l y.source.object
  let calls (l : List Nat) : Bool :=
    (x.kind == .call || x.kind == .receive) && x.source.any (among .endpoint l)
  let direct (l : List Nat) : Bool :=
    x.kind == .notification && x.source.any (among .notification l)
  let registered := (List.range (s.table.capacity .notification)).filter fun k =>
    (liveRegistrations s (s.recordAt w)).any fun y => y.notification == s.refAt .notification k
  match (s.recordAt w).stage with
  | 0 => direct registered || inSet .notification registered
  | 2 => calls (ownEndpoints s w) || inSet .endpoint (ownEndpoints s w)
  | 3 => calls (boundEndpoints s w)
  | 4 => direct (ownNotifications s w) || inSet .notification (ownNotifications s w)
  | 5 => x.kind == .call && r.call == .delivered && (List.range s.caps.state.slots).any fun j =>
      let e := s.caps.state.view (s.processRef w) j
      e.filled && e.kind == .reply && e.object == s.threadRef u && e.badge == r.generation
  | _ => false

/-- What holds when a step from `s` to `s'` on the process of slot `w` ends the wait of the thread
of slot `u`: it is one that the step may end (`mayEnd`); and in the phases 2 to 5 its outcome is
`PeerClosed` (`Destruction`, While a process is dying), in the form of the wait, and the result
registers of a thread whose saved context `validate` refuses stay as they were (the waits contract,
`Wait records`, The result registers). The report of a wait on a wait set is that of the drain
(`drainedBefore`). -/
def endsWithin (s s' : State) (w u : Nat) : Prop :=
  let g := (s.recordAt w).stage
  let x := s.waits.threadAt u
  let x' := s'.waits.threadAt u
  x.wait.kind ≠ .none → x'.wait.kind = .none → mayEnd s w u = true ∧
    (2 ≤ g → g ≤ 5 → x.wait.kind ≠ .waitSet →
      x'.results = if Waits.isOk (x.context.validate s.bounds) then
        some ⟨x.wait.form, Waits.Results.only .peerClosed⟩ else x.results)

/-- Whether every queue of `s'` is the one of `s` without the threads whose wait has ended, in its
order: the waiter queue and the direct queue of each notification, the deadline table, and the calls
and the receiver of each endpoint. So a thread that waits no more is in none of them, and one that
waits on keeps its place (the waits contract, `Wait records`, Completion; the IPC contract,
`Endpoint queues`). Every queue is still linked, as the two components have it: each of its threads
names the one before it, and the queue records its last one, so the next wait that begins and the
next one that ends find their neighbours. -/
def queuesWithin (s s' : State) : Prop :=
  let waitsOn (u : Nat) : Bool := (s'.waits.waitAt u).kind == (s.waits.waitAt u).kind
  s'.waits.queue .deadlines = (s.waits.queue .deadlines).filter waitsOn ∧
    (∀ k < s.table.capacity .notification,
      s'.waits.queue (.waiters k) = (s.waits.queue (.waiters k)).filter waitsOn ∧
        s'.waits.queue (.direct k) = (s.waits.queue (.direct k)).filter waitsOn) ∧
    (∀ k < s.table.capacity .endpoint, s'.ipc.queue k = (s.ipc.queue k).filter waitsOn ∧
      (s'.ipc.endpointAt k).receiver = (s.ipc.endpointAt k).receiver.filter waitsOn) ∧
    s'.waits.WaiterQueuesLinked ∧ s'.waits.DirectQueuesLinked ∧ s'.waits.DeadlinesLinked ∧
    s'.ipc.QueuesLinked

/-- What a step on the process of slot `w`, which is not dead, may do to its own thread, of slot
`t`. The wait and the pause of the thread end with phase 0 (`State.ThreadsRemoved`), without a
result: its result registers, its saved context, the sources of its wait set and the rest of its
wait record but the links stay (the waits contract, `Cancellation`). Phase 0 also ends its call,
with the generation of its replies raised by 1 if the call was delivered (the IPC contract,
`Replies`, After the end of a call); a later step leaves its reply record but for the call that it
serves. It serves that call until the call has ended, which the drains of the phases 2 and 3 do. -/
def ownWithin (s s' : State) (w t : Nat) : Prop :=
  let x := s.waits.threadAt t
  let x' := s'.waits.threadAt t
  let r := s.ipc.replyAt t
  let r' := s'.ipc.replyAt t
  { x'.wait with kind := x.wait.kind, pause := x.wait.pause, queue := x.wait.queue
                 direct := x.wait.direct, deadlines := x.wait.deadlines } = x.wait ∧
    x'.context = x.context ∧ x'.results = x.results ∧
    (∀ i < Waits.WAIT_SET_SOURCES, (s'.waits.registrationAt t i).map (·.source) =
      (s.waits.registrationAt t i).map (·.source)) ∧
    (if (s.recordAt w).stage = 0 then r'.call = .none ∧
        r'.generation = if r.call = .delivered then r.generation + 1 else r.generation
      else { r' with serving := r.serving } = r) ∧
    r'.serving = r.serving.filter (fun c => (s'.ipc.replyAt c).call == .delivered)

/-- What `exit`, `fault`, `kill` and `destroy_step` may write from `s` to `s'` when they act on the
process of slot `w`, the one that they end or the one that the descent reaches (`Destruction`, the
write sets of its table):

- no input changes. Unless the process was dead, every other record stays as it was, with the pages,
  the address space and the staged creation of its slot, and the homes stay; when it was dead, its
  slots are cleared (`slotsReaped`);
- the object table, the quota records and the capability tables stay while it was alive and in the
  phases 1, 3, 6 and 8. In the phases 2 and 4 the capability tables stay, and in phase 5 they are
  those that `Tables::teardown_step` gives; what the object table and the quota records get in these
  three phases is in `Krepi.SpecProperties.Lifecycle.DestroyStepProjects`;
- the slot of an endpoint that a step releases reads as cleared (the IPC contract,
  `Extractability`), and every other endpoint keeps its bound thread. The ASIDs change in 6d alone,
  and the space of the process in 6c alone, where the step writes the VM head: the cursor of the
  first zero plan, or `Regions::new()` once the chain is empty (the VM contract, `Revocation at
  process destruction`);
- the steps of the phases 1, 6 and 8 leave the threads, the waits, the endpoints, the notifications
  and the deadlines;
- every queue is the one from before without the threads whose wait has ended (`queuesWithin`);
- its own thread is within `ownWithin`; every other thread is within `threadWithin`, and a wait of
  it that ends is within `endsWithin`. -/
def stepWithin (s s' : State) (w : Nat) : Prop :=
  let g := (s.recordAt w).stage
  (s'.config = s.config ∧ s'.bounds = s.bounds) ∧
    (if g = 11 then ∀ t ∈ s.threadOf (s.processRef w), slotsReaped s s' w t
    else (∀ j, j ≠ w → s'.recordAt j = s.recordAt j ∧ sameSpace s s' j) ∧ s'.homes = s.homes ∧
      s'.staged = s.staged ∧ s'.contents = s.contents ∧ s'.pool = s.pool ∧
      (g ≠ 8 → s'.spaceAt w = s.spaceAt w) ∧
      (g = 8 → s'.spaceAt w = { s.spaceAt w with head := match s.pool.chainAt w with
        | [] => .new
        | f :: _ => { (s.spaceAt w).head with cursor := some (.revoke f.frame 64) } }) ∧
      (g ≠ 9 → s'.asids = s.asids) ∧
      (g ≠ 5 → s'.caps.tables = s.caps.tables) ∧
      (g = 5 → (s.caps.state.teardownStep (s.processRef w)
        (UInt64.ofNat (cursorOf (s.recordAt w) g))).map (·.1.tables) = .ok s'.caps.tables) ∧
      (g ∉ [2, 4, 5] → s'.caps = s.caps) ∧
      (∀ k < s.table.capacity .endpoint, s.occupied .endpoint k = true →
        s'.occupied .endpoint k = false → s'.ipc.endpointAt k = .cleared) ∧
      (∀ k < s.table.capacity .endpoint, s'.occupied .endpoint k = true →
        (s'.ipc.endpointAt k).bound = (s.ipc.endpointAt k).bound) ∧
      queuesWithin s s' ∧
      (g = 1 ∨ 6 ≤ g → s'.threads = s.threads ∧ s'.waiting = s.waiting ∧
        s'.endpoints = s.endpoints ∧ s'.notifications = s.notifications ∧
        s'.deadlines = s.deadlines) ∧
      (∀ t ∈ s.threadOf (s.processRef w), ownWithin s s' w t) ∧
      ∀ u < s.table.capacity .thread, s.homeAt u ≠ some (s.processRef w) →
        threadWithin s s' u ∧ endsWithin s s' w u)

/-- The registrations of a record after a `watch` with the notification `n` and `bits` by the owner
of the process, `byOwner`, or by another. The bits join those of the position that holds `n`.
Without one, position 0 takes the registration when it is free and the caller is the owner, and
otherwise the first free one of the positions 1 to 3; so another process never fills position 0. -/
def registered (s : State) (r : Record) (n : ObjectRef) (bits : UInt64) (byOwner : Bool) :
    List (Option Registration) :=
  let held := fun j => ((r.watches[j]?).join).any (·.notification == n)
  match [0, 1, 2, 3].find? held with
  | some j => r.watches.modify j (·.map fun w => { w with bits := w.bits ||| bits })
  | none =>
    let places := if byOwner then [0, 1, 2, 3] else [1, 2, 3]
    match places.find? (positionFree s r) with
    | some j => r.watches.set j (some ⟨n, bits⟩)
    | none => r.watches

/-- What an acknowledgement in the process of slot `w` gives (`Destruction`, Acknowledgement):
`Again` in 6a and in 6b; and in 6c the zero plan of the second frame of its chain, which is then the
first, while the step, of 64 frames at most, has one left, and otherwise `Again`. -/
def acknowledgeGives (s : State) (w : Nat) : Step :=
  match (s.recordAt w).progress, (s.spaceAt w).head.cursor, (s.pool.chainAt w).tail with
  | some .frames, some (.revoke _ left), f :: _ =>
    if 2 ≤ left then .plan (.zero f.frame) else .again
  | _, _, _ => .again

/-- **Every entry writes within its fields** (`Check and execute`, with the write sets of the rule
sections).

- `init` writes the records alone: that of the new process, with the last child of its owner before
  it, and the links of the owner and of that last child. For an owner that is a process this is said
  of a state in which the slot of the new process is still free and the owner is there. A commit
  calls `init` after the occupation, which writes no record; what the commit writes is in
  `Krepi.SpecProperties.Lifecycle.InitMatchesCreation`.
- `exit` and `fault` act on the process of the caller, or of the fault, and `kill` and
  `destroy_step` on the process that the descent from their target reaches: from a state that
  satisfies `State.PartsHold`, each writes within `stepWithin`, and `kill` nothing for the root and
  for a dead target. That `exit` and `fault` write nothing for the root is in `ErrorsAsListed`, and
  that they write nothing for a process that is not alive in `FirstCauseDecides`.
- `acknowledge` writes, in the process that its descent reaches, the progress in 6a; the progress
  and the space without its tables in 6b; and in 6c the cursor of the head of its space, which then
  names the next frame of the step with one plan less, or is empty, the first frame of its chain
  with its bytes, and the state of the objects component, whose change, the credit of one page, is
  in `Krepi.SpecProperties.Lifecycle.AcknowledgeProjects`. It leaves everything else, the
  capability tables among them, and gives what `acknowledgeGives` says.
- `reap` clears the slots of the target and of its thread (`slotsReaped`); the current thread stays.
- `watch` of an alive target writes its registrations alone (`registered`), and of another target
  the notifications and the waits, so no field of this component. The latter is said from a state
  that satisfies `State.PartsHold`. -/
def WritesWithin : Prop :=
  ∀ s : State, s.Holds →
    (∀ (p : ObjectRef) (owner : Owner),
      let s' := s.init p owner
      let i := p.slot.toNat
      { s' with processes := s.processes } = s ∧ s'.processes.length = s.processes.length ∧
        match owner with
        | .kernel => s'.processes = s.processes.set i .new
        | .process o =>
          let last := (s.recordAt o.slot.toNat).lastChild
          i < s.processes.length → s.occupied .process i = false →
            s.occupied .process o.slot.toNat = true →
              s'.recordAt i = { Record.new with previousSibling := last } ∧
                (∀ j, j ≠ i → unchained (s'.recordAt j) = unchained (s.recordAt j) ∧
                  (j ≠ o.slot.toNat → some j ≠ last → s'.recordAt j = s.recordAt j)) ∧
                (s'.recordAt o.slot.toNat).lastChild = some i) ∧
    (s.PartsHold →
      (∀ (x : Call) (s' : State), s.Permits x → s.call x = .ok s' →
        match x with
        | .exit c _ _ => isTheRoot s c.process = false → stepWithin s s' c.process.slot.toNat
        | .fault p _ _ => isTheRoot s p = false → stepWithin s s' p.slot.toNat
        | .kill c h _ =>
          let p := objectOf s c.process h
          if isTheRoot s p = true ∨ (s.recordAt p.slot.toNat).state = .dead then s' = s
          else stepWithin s s' (s.workerOf p)
        | .destroyStep p _ => stepWithin s s' (s.workerOf p)
        | .watch c h _ _ =>
          (s.recordAt (objectOf s c.process h).slot.toNat).state ≠ .alive →
            s'.caps = s.caps ∧ s'.ledger = s.ledger ∧ s'.processes = s.processes ∧
              s'.homes = s.homes ∧ s'.endpoints = s.endpoints ∧ s'.dispatch = s.dispatch ∧
              s'.vm = s.vm ∧ s'.asids = s.asids ∧ s'.addressSpaces = s.addressSpaces ∧
              s'.staged = s.staged ∧ ∀ u < s.table.capacity .thread, threadWithin s s' u
        | .init .. | .acknowledge _ | .reap .. => True)) ∧
    (∀ (target : ObjectRef) (s' : State) (step : Step), s.acknowledge target = .ok (s', step) →
      let w := s.workerOf target
      let x := s.spaceAt w
      step = acknowledgeGives s w ∧ match (s.recordAt w).progress with
      | some (.asid _) => s' = s.setProgress w (.tables false)
      | some (.tables _) => s' = { s.setProgress w .frames with
          spaces := s.spaces.set w { x with leaves := [], tables := 1, reset := true } }
      | _ =>
        { s' with spaces := s.spaces, pool := s.pool, contents := s.contents, caps := s.caps } = s ∧
          (∀ j, j ≠ w → s'.spaceAt j = s.spaceAt j ∧ s'.pool.chainAt j = s.pool.chainAt j) ∧
          s'.spaceAt w = { x with head := { x.head with
            cursor := match x.head.cursor, (s.pool.chainAt w).tail with
              | some (.revoke _ left), f :: _ =>
                if 2 ≤ left then some (.revoke f.frame (left - 1)) else none
              | _, _ => none } } ∧
          s'.caps.state.tables = s.caps.state.tables ∧
          ∀ f ∈ (s.pool.chainAt w).head?, s'.pool.stack = f.frame :: s.pool.stack ∧
            s'.pool.chainAt w = (s.pool.chainAt w).tail ∧ s'.contents = s.contents.set f.frame 0) ∧
    (∀ (c : Ipc.Party) (h now : UInt64) (s' : State), s.Permits (.reap c h now) →
      s.reap c h now false = .ok s' →
        let p := objectOf s c.process h
        (∀ t ∈ s.threadOf p, slotsReaped s s' p.slot.toNat t) ∧ s'.config = s.config ∧
          s'.bounds = s.bounds ∧ s'.addressSpaces = s.addressSpaces ∧
          s'.dispatch.map (·.thread) = s.dispatch.map (·.thread)) ∧
    ∀ (c : Ipc.Party) (h g bits : UInt64) (s' : State), s.Permits (.watch c h g bits) →
      s.watch c h g bits false = .ok s' →
        let i := (objectOf s c.process h).slot.toNat
        let r := s.recordAt i
        r.state = .alive → s' = { s with processes := s.processes.set i { r with
          watches := registered s r (objectOf s c.process g) bits
            (s.ownerAt .process i == some (.process c.process)) } }

end Krepi.SpecProperties.Lifecycle
