module

public import Krepi.Spec.Lifecycle.Composed
public import Krepi.SpecProperties.Lifecycle.Parts
public import Krepi.SpecProperties.Creation.FirstCaps
public import Krepi.SpecProperties.BudgetLedger.Invariants
public import Krepi.SpecProperties.Vm.Invariants

/-!
# Lifecycle: invariants

The twelve invariants of the component on its state (`Krepi.Spec.Lifecycle.State`), and their
planned proofs: establishment by the boot of the root, preservation by each of the eight entries
that write and by a step of another component, and the states that they reach together
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `States and exit reasons`,
`Destruction`, `Children`, `Reaping`, `Death notifications`).

- **Structural**: every list has the length of its pool, a slot without a process or without a
  notification holds the cleared fields, and the numbers that a record holds name slots
  (`State.WellFormed`).
- **Functional**: the state of a process and its reason, code, fault record and progress match
  (`State.ReasonMatches`); the registrations with one target name different notifications
  (`State.WatchesDistinct`); the children of a process are linked (`State.ChildrenLinked`), and the
  owners lead to the kernel domain (`State.OwnersAcyclic`); the thread of a process that has left
  Alive is removed (`State.ThreadsRemoved`); what the phases of a destruction have passed is gone
  (`State.Swept`); the root is alive (`State.RootAlive`); a process holds its ASID until 6d
  (`State.SpacesMatch`); the plans of a process that has left Alive belong to its sub-step
  (`State.PlansSettled`); each process has one thread (`State.ThreadsPaired`); and the four layers
  below keep their own invariants (`State.LayersHold`).

**The premises of the statements.** The preservation by an entry takes the twelve on the state
before, and what the dispatch guarantees (`State.Permits`). Fifteen statements take
`State.PartsHold` besides, the invariants of the IPC and waits components: those of `exit`, `fault`,
`kill`, `destroy_step` and `watch` for `WellFormed`, `ThreadsRemoved` and `Swept`, since what these
say of a notification, a thread or an endpoint follows a wait that another component ends. That an
entry keeps `State.PartsHold` is stated nowhere, and it does not follow from the twelve and
`State.PartsHold` alone (`Krepi.SpecProperties.Lifecycle.Parts`); so the states of `State.Reachable`
are those that a run reaches while it holds.

**Steps of other components.** `State.OtherStep` has the seven requirements that read the fields of
this component. The eighth is here: the step itself keeps the invariants of the four layers and the
agreement of the two thread pools (`State.OtherStepSound`). So there is a statement for each
invariant but `LayersHold`.

**What is not said.** That a registered notification is live: it may be released first. That the
owner of a process is alive: a dying owner ends its children in phase 7. That a slot that a phase
has passed is free: another process may occupy it. That no capability to a dead or reaped process is
left: its lookup fails.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (Item ObjectRef Owner Pool)

/-! ## Reading a state -/

/-- Whether slot `i` of pool `q` holds an object. -/
def State.occupied (s : State) (q : Pool) (i : Nat) : Bool := (s.ownerAt q i).isSome

/-- Whether the object table records the process `p` as the owner of the object in slot `i` of the
pool `q`. It is written apart from the predicate of the entries, for the statements about them. -/
def State.owns (s : State) (p : ObjectRef) (q : Pool) (i : Nat) : Bool :=
  s.ownerAt q i == some (.process p)

/-- The stage at which a progress stands: 1 to 5 for the phases 1 to 5, 6 to 9 for the sub-steps 6a
to 6d, and 10 for phase 7. -/
def Progress.stage : Progress → Nat
  | .devices => 1
  | .endpoints _ => 2
  | .bindings _ => 3
  | .notifications _ => 4
  | .table _ => 5
  | .asid _ => 6
  | .tables _ => 7
  | .frames => 8
  | .release => 9
  | .children => 10

/-- The stage of a process: 0 while it is alive, that of its progress while it is dying, and 11 once
it is dead. -/
def Record.stage (r : Record) : Nat :=
  match r.state with
  | .alive => 0
  | .dying => (r.progress.map (·.stage)).getD 0
  | .dead => 11

/-- Whether the cursor of a progress has passed the slot `k` of what its phase scans, which phases 2
to 5 do. -/
def Progress.beyond (k : Nat) : Progress → Bool
  | .endpoints c | .bindings c | .notifications c => k < c
  | .table next => k < next.toNat
  | .devices | .asid _ | .tables _ | .frames | .release | .children => false

/-- Whether the destruction of a process has passed the slot `k` of what phase `n`, 2 to 5, scans:
the phase is over, or its cursor is beyond the slot. -/
def Record.passed (r : Record) (n k : Nat) : Bool :=
  n < r.stage || (r.stage == n && r.progress.any (·.beyond k))

/-- The process on which a step whose target is in process slot `i` acts (`Children`, Phase 7), by
at most `n` steps down: from a process in phase 7 to its first child, as long as there is one. It is
written apart from the descent of the entries, for the statements about them. -/
def State.workerFrom (s : State) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i =>
    match (s.recordAt i).progress, (s.recordAt i).firstChild with
    | some .children, some c => s.workerFrom n c
    | _, _ => i

/-- The process on which a step for the target `p` acts, by its slot: `p` itself but in phase 7. -/
def State.workerOf (s : State) (p : ObjectRef) : Nat :=
  s.workerFrom (s.table.capacity .process) p.slot.toNat

/-! ## Structural invariant -/

/-- Whether a registration names a slot of the notification pool at a generation that a notification
can have, with a bit. -/
def State.registrationShaped (s : State) (w : Registration) : Bool :=
  w.notification.pool == s.table.number .notification &&
    w.notification.slot.toNat < s.table.capacity .notification && w.notification.generation != 0 &&
    w.bits != 0

/-- Whether the cursor of a progress is within what its phase scans: at most the capacity of the
pool in phases 2 to 4, where the step that finds the cursor at the end begins the next phase, and a
slot of the table in phase 5, whose last step is that of its last slots. -/
def State.cursorWithin (s : State) : Progress → Bool
  | .endpoints c | .bindings c => c ≤ s.table.capacity .endpoint
  | .notifications c => c ≤ s.table.capacity .notification
  | .table next => next.toNat < s.caps.state.slots
  | .devices | .asid _ | .tables _ | .frames | .release | .children => true

/-- Whether a record is shaped: `WATCH_SLOTS` positions for registrations, each free or with a
shaped one; a cursor within its pool; and links that name process slots. -/
def State.recordShaped (s : State) (r : Record) : Bool :=
  r.watches.length == WATCH_SLOTS && r.watches.all (·.all s.registrationShaped) &&
    r.progress.all s.cursorWithin &&
    [r.firstChild, r.lastChild, r.previousSibling, r.nextSibling].all
      (·.all (· < s.table.capacity .process))

/-- **Structural invariant** (`State fields`; `Destruction`, Progress; `Death notifications`). Every
list of the state has the length of its pool, and that of the ASIDs the process capacity. Every
record is shaped. A slot without a process holds the cleared record and nothing staged, and one
without a notification the cleared fields, so no waiter and no bit of an earlier one. The reference
that an endpoint binds is of the thread pool.

Established by the boot (`BootWellFormed`); preserved by every entry, the registrations written
with a live notification and bits that are not 0, the cursors by the scans that end at the capacity,
and the slots of a reap and of a release cleared; read by the statements that follow a slot by its
number, and by the drain of an endpoint, whose check of the bound thread fails for a reference of
another pool alone. Boot check: yes. -/
abbrev State.WellFormed (s : State) : Prop :=
  let t := s.table
  (s.processes.length = t.capacity .process ∧ s.spaces.length = t.capacity .process ∧
    s.asids.length = t.capacity .process ∧ s.addressSpaces.length = t.capacity .process ∧
    s.staged.length = t.capacity .process ∧ s.homes.length = t.capacity .thread ∧
    s.threads.length = t.capacity .thread ∧ s.waiting.length = t.capacity .thread ∧
    s.endpoints.length = t.capacity .endpoint ∧
    s.notifications.length = t.capacity .notification) ∧
  (∀ r ∈ s.processes, s.recordShaped r = true) ∧
  (∀ i < t.capacity .process, s.occupied .process i = false →
    s.recordAt i = .cleared ∧ s.staged.getD i false = false) ∧
  (∀ k < t.capacity .notification, s.occupied .notification k = false →
    s.waits.notificationAt k = .cleared) ∧
  ∀ k < t.capacity .endpoint, s.occupied .endpoint k = true →
    (s.ipc.endpointAt k).bound.pool = t.number .thread

/-! ## The state of a process -/

/-- Whether the fields of the record of a process match its state: an alive process has no reason,
the code 0, no fault record and no progress; one that has left Alive has a reason, and no
registration; the code is 0 but for an exit, and only a fault has a record; and exactly a dying
process has a progress. -/
def Record.matched (r : Record) : Bool :=
  (r.state == .alive) == r.reason.isNone && (r.state == .dying) == r.progress.isSome &&
    (r.reason == some .exited || r.code == 0) &&
    (r.reason == some .faulted) == r.fault.isSome &&
    (r.state == .alive || r.watches == noWatches)

/-- **The reason matches the state** (`States and exit reasons`, First to arrive). The record of
every process is matched (`Record.matched`): the reason, the code and the fault record are those of
the cause that ended it, and none while it is alive.

Established by the boot, whose root is alive (`BootReasonMatches`); preserved by phase 0, which
writes the three fields and takes the registrations in one write set, by `watch`, which registers
with an alive process alone, and by the last step of a destruction, which empties the progress; read
by `query`, and by the refusals of `reap` and `destroy_step`. Boot check: yes. -/
abbrev State.ReasonMatches (s : State) : Prop :=
  ∀ i < s.table.capacity .process, s.occupied .process i = true → (s.recordAt i).matched = true

/-- **Registrations name different notifications** (`Death notifications`, `watch`). No two
registrations with one target have the same reference, those of a notification that is gone among
them; and the generation of each is at most that of its slot now, so a later notification of the
slot has another reference than any registration made before it.

Established by the boot, without a registration (`BootWatchesDistinct`); preserved by `watch`, which
adds the bits to the registration of the same reference before it takes a free position; read by
phase 0, which signals each registered notification once. Boot check: yes. -/
abbrev State.WatchesDistinct (s : State) : Prop :=
  ∀ r ∈ s.processes, (r.watches.filterMap (·.map (·.notification))).Nodup ∧
    ∀ w ∈ r.watches.filterMap id, w.notification.generation.toNat ≤
      (s.generationAt .notification w.notification.slot.toNat).toNat

/-! ## The processes and their owners -/

/-- The process slots from `i` on, each the next sibling of the one before, at most `n`. -/
def State.siblingsFrom (s : State) : Option Nat → Nat → List Nat
  | some i, n + 1 => i :: s.siblingsFrom (s.recordAt i).nextSibling n
  | _, _ => []

/-- The children of the process of slot `i` by its links, from its first child on, at most as many
as the process slots. -/
def State.childrenAt (s : State) (i : Nat) : List Nat :=
  s.siblingsFrom (s.recordAt i).firstChild (s.table.capacity .process)

/-- Whether the links of process slot `i` match: the children by its links are the processes that
its process owns, each once; the previous sibling of each is the one before it, and the last is the
last child and has no next sibling; and a process of the kernel domain has no sibling. -/
def State.linked (s : State) (i : Nat) : Bool :=
  let r := s.recordAt i
  let children := s.childrenAt i
  decide children.Nodup &&
    (List.range (s.table.capacity .process)).all (fun j =>
      children.contains j == s.owns (s.processRef i) .process j) &&
    children.map (s.recordAt · |>.previousSibling) == (none :: children.map some).dropLast &&
    children.getLast? == r.lastChild &&
    r.lastChild.all (fun j => (s.recordAt j).nextSibling.isNone) &&
    (s.ownerAt .process i != some .kernel || (r.previousSibling.isNone && r.nextSibling.isNone))

/-- **The children are linked** (`Children`, The chain). The links of every process match
(`State.linked`): the chain of its children, in both directions, holds exactly the processes that it
owns, dying and dead ones among them. It does not say that the chain is in the order of their
creation, which the entries keep and no state shows.

Established by the boot, with one process (`BootChildrenLinked`); preserved by a creation, which
links the child last, and by the reap, which takes one process out of the chain; read by the descent
of a step of phase 7, and by phase 8, for which an empty chain means that no child is left. Boot
check: yes. -/
abbrev State.ChildrenLinked (s : State) : Prop :=
  ∀ i < s.table.capacity .process, s.occupied .process i = true → s.linked i = true

/-- Whether the walk from process slot `i` along the owners, each a live process, reaches one of the
kernel domain within `n` processes. -/
def State.reachesKernel (s : State) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    match s.ownerAt .process i with
    | some .kernel => true
    | some (.process o) => s.live o && s.reachesKernel n o.slot.toNat
    | none => false

/-- **The owners lead to the kernel domain** (`Children`, Bound). From every process the walk along
its owners reaches a process of the kernel domain within as many processes as the pool has slots, so
no process is its own ancestor; and one process has the kernel domain as its owner, the root.

Established by the boot (`BootOwnersAcyclic`); preserved by a creation, whose child has no child
yet, and by a reap, whose process has none left; read by the descent, which then ends at a process
without a child to go on to. Boot check: yes. -/
abbrev State.OwnersAcyclic (s : State) : Prop :=
  (∀ i < s.table.capacity .process, s.occupied .process i = true →
    s.reachesKernel (s.table.capacity .process) i = true) ∧
    ((List.range (s.table.capacity .process)).filter fun i =>
      s.ownerAt .process i == some .kernel).length = 1

/-- **The root is alive** (`The root`). A process of the kernel domain is alive.

Established by the boot (`BootRootAlive`); preserved by every entry, since `exit`, `fault` and
`kill` halt before a write for the root, `destroy_step` takes a dying target, and the descent goes
to owned processes alone; read by the reap, whose owner is a live process, and by the end of a wait
of the root. Boot check: yes. -/
abbrev State.RootAlive (s : State) : Prop :=
  ∀ i < s.table.capacity .process, s.ownerAt .process i = some .kernel →
    (s.recordAt i).state = .alive

/-! ## The threads -/

/-- Whether thread slot `t` holds a thread that has left every scheduler and wait structure: it is
blocked and not the current thread; it has no wait and no pause in either component and no call in
progress; and it is the receiver of no endpoint and in no queue of calls. -/
def State.removed (s : State) (t : Nat) : Bool :=
  let w := s.waits.waitAt t
  let x := s.ipc.waitAt t
  (s.ipc.threadAt t).run == .blocked && !s.isCurrent t && w.kind == .none && w.pause.isNone &&
    x.kind == .none && x.pause.isNone && (s.ipc.replyAt t).call == .none &&
    (List.range (s.table.capacity .endpoint)).all fun k =>
      (s.ipc.endpointAt k).receiver != some t && !(s.ipc.queue k).contains t

/-- **The threads of the processes that have left Alive are removed** (`States and exit reasons`,
The thread; `Kill`). The thread of a process that is not alive is removed (`State.removed`), so it
never runs again and nothing wakes it. It may still serve a call, and hold the context lent with it,
until a drain of phase 2 or 3 ends that call, and at the latest until phase 5 is over
(`State.Swept`).

Established by the boot, whose one thread is that of the root, alive (`BootThreadsRemoved`);
preserved by phase 0, which ends the wait of the thread and removes it in the write set that leaves
Alive; read by 6a, whose address space is then loaded on no CPU, and by `reap`, which may release
the slot. Boot check: yes. -/
abbrev State.ThreadsRemoved (s : State) : Prop :=
  ∀ t < s.table.capacity .thread, ∀ p ∈ s.homeAt t, s.alive p = false → s.removed t = true

/-- Whether the thread of slot `t` is paired: a slot without a thread names no process; the process
of a thread is live and has the owner of the thread, its thread is that of no other slot, and the
creator of the thread is the thread of that owner, none for the kernel domain. -/
def State.paired (s : State) (t : Nat) : Bool :=
  match s.homeAt t with
  | none => !s.occupied .thread t
  | some p =>
    let owner := s.ownerAt .process p.slot.toNat
    s.occupied .thread t && s.live p && s.ownerAt .thread t == owner && s.threadOf p == some t &&
      s.ledger.creatorAt t ==
        match owner with
        | some (.process o) => s.threadOf o
        | some .kernel | none => none

/-- **One thread pool.** The object table of the budget ledger and that of this component have the
same thread pool: its number, its capacity and its slots, their generations and owners with them. A
slot beyond the capacity is asked of neither. -/
abbrev State.PoolsAgree (s : State) : Prop :=
  s.ledger.state.table.first = s.table.first ∧
    s.ledger.state.table.capacity .thread = s.table.capacity .thread ∧
    ∀ i < s.table.capacity .thread, s.ledger.state.table.slot? .thread i = s.table.slot? .thread i

/-- **Threads are paired with processes** (`Terms`, Process and thread; `Reaping`). Every thread is
paired (`State.paired`), every process has a thread, and both layers hold one thread pool. The owner
of a thread is the process that created it, so a process is found from its thread, and the thread
from its process, by `homes` alone.

Established by the boot (`BootThreadsPaired`); preserved by a creation, which occupies a process
slot and a thread slot with one owner, and by a reap, which releases the two; read by every entry
that looks for the thread of a process, and by the release of the thread slot in both layers. Boot
check: yes. -/
abbrev State.ThreadsPaired (s : State) : Prop :=
  (∀ t < s.table.capacity .thread, s.paired t = true) ∧
    (∀ i < s.table.capacity .process, s.occupied .process i = true →
      (s.threadOf (s.processRef i)).isSome = true) ∧
    s.PoolsAgree

/-! ## The destruction -/

/-- Whether endpoint slot `k` is drained: it has no receiver and an empty queue, and no thread waits
in a call delivered through its endpoint. -/
def State.drainedAt (s : State) (k : Nat) : Bool :=
  (s.ipc.endpointAt k).receiver.isNone && (s.ipc.endpointAt k).first.isNone &&
    (List.range (s.table.capacity .thread)).all fun t =>
      !((s.ipc.waitAt t).kind == .call && (s.ipc.replyAt t).call == .delivered &&
        (s.ipc.waitAt t).source == s.refAt .endpoint k)

/-- The usage of an item that the record of process slot `i` counts, ordinary and control. -/
def State.usageAt (s : State) (i : Nat) (x : Item) : Nat :=
  (s.table.slot? .process i).elim 0 fun slot => (slot.record.get x).used

/-- Whether what the phases 2 to 5 of the destruction of the process of slot `i` have passed is
gone: no endpoint and no notification of a passed slot is its own; an endpoint of a passed slot that
binds its thread is drained; and a passed slot of its table is not filled. -/
abbrev State.scansSwept (s : State) (i : Nat) : Prop :=
  let p := s.processRef i
  let r := s.recordAt i
  (∀ k < s.table.capacity .endpoint, r.passed 2 k = true → s.owns p .endpoint k = false) ∧
    (∀ k < s.table.capacity .endpoint, r.passed 3 k = true → s.occupied .endpoint k = true →
      ∀ t ∈ s.threadOf p, (s.ipc.endpointAt k).bound = s.threadRef t → s.drainedAt k = true) ∧
    (∀ k < s.table.capacity .notification, r.passed 4 k = true →
      s.owns p .notification k = false) ∧
    ∀ j < s.caps.state.slots, r.passed 5 j = true → (s.caps.state.view p j).filled = false

/-- Whether what the later stages have ended is gone: from 6a on the thread of the process serves no
call and runs on no context of another; from 6d on the process holds no frame, and its VM head is
that of a new process; and once it is dead it has no child and no usage but its page tables, and its
thread has no loan and has created no thread. -/
abbrev State.stagesSwept (s : State) (i : Nat) : Prop :=
  let r := s.recordAt i
  (6 ≤ r.stage → ∀ t ∈ s.threadOf (s.processRef i),
    (s.ipc.replyAt t).serving = none ∧ (s.ledger.state.recordAt t).source = none) ∧
    (9 ≤ r.stage → s.pool.chainAt i = [] ∧ (s.spaceAt i).head = .new) ∧
    (r.stage = 11 → r.firstChild = none ∧ (∀ x ∈ Item.all, x ≠ .pageTables → s.usageAt i x = 0) ∧
      ∀ t ∈ s.threadOf (s.processRef i), s.ledger.lentAt t = none ∧
        ∀ u < s.table.capacity .thread, s.ledger.creatorAt u ≠ some t)

/-- Each of the two is decided by itself; the search for an instance of the invariant below does not
go that deep. -/
instance (s : State) (i : Nat) : Decidable (s.scansSwept i) := inferInstance
@[inherit_doc State.scansSwept]
instance (s : State) (i : Nat) : Decidable (s.stagesSwept i) := inferInstance

/-- **What a destruction has passed is gone** (`Destruction`, While a process is dying and Nothing
new; `Reaping`, The gate). For every process, by the stage of its destruction: `State.scansSwept`
for the phases that scan a pool or the table, and `State.stagesSwept` for the later ones. Every part
says that nothing there is the process's own, never that a slot is free, since another process may
occupy a slot that a phase has passed.

Established by the boot, whose process is alive (`BootSwept`); preserved by the steps, each of which
passes a slot that it has emptied, and by the requirements on the steps of others, which give a
process that has left Alive nothing new; read by the reap, which finds every usage but that of the
page tables at 0, and no loan, and by the measure of a destruction. Boot check: yes. -/
abbrev State.Swept (s : State) : Prop :=
  ∀ i < s.table.capacity .process, s.occupied .process i = true → s.scansSwept i ∧ s.stagesSwept i

/-- Whether process slot `i` has the address space that its stage asks for: until 6d is over one
whose ASID is held at the generation of its token and is that of no slot below `i`, and afterwards,
and in a slot without a process, none. -/
def State.spaceMatched (s : State) (i : Nat) : Bool :=
  match s.addressSpaces.getD i none with
  | some x => s.occupied .process i && (s.recordAt i).stage < 10 && 1 ≤ x.asid &&
      s.asids[x.asid - 1]? == some ⟨true, x.generation⟩ &&
      (s.addressSpaces.take i).all (·.all (·.asid != x.asid))
  | none => !s.occupied .process i || 10 ≤ (s.recordAt i).stage

/-- **The address spaces match the stages** (`Destruction`, 6a and 6d). Every process slot has the
address space that its stage asks for (`State.spaceMatched`), and an ASID is held only by one of
them.

Established by the boot (`BootSpacesMatch`); preserved by a creation, which takes a free ASID, and
by 6d, which frees the ASID and clears the record of the address space together; read by 6a and 6d,
whose release plan and release find the ASID held. Boot check: yes. -/
abbrev State.SpacesMatch (s : State) : Prop :=
  (∀ i < s.table.capacity .process, s.spaceMatched i = true) ∧
    ∀ a < s.asids.length, (s.asids[a]?).any (·.held) = true →
      ∃ i < s.table.capacity .process, (s.addressSpaces.getD i none).any (·.asid == a + 1) = true

/-- **The plans are settled** (`Destruction`, Acknowledgement and 6c). The tables of a process are
reset exactly from the stage of 6c on, so from the acknowledgement of 6b; and for a process that has
left Alive the VM head holds a cursor only in 6c, whose zero plans it counts, and no page that a
creation charged is still to be taken. That the plans of 6a and 6b are given in their own sub-steps
alone is in the type of the progress.

Established by the boot (`BootPlansSettled`); preserved by the steps and by `acknowledge`, each of
which changes the flag, the reset and the cursor of its own sub-step, and by phase 0, which begins
between two transitions, when no plan is in flight; read by `acknowledge`, whose reset asks for
tables that are not yet reset and whose return of a frame asks for the cursor of a revocation. Boot
check: yes. -/
abbrev State.PlansSettled (s : State) : Prop :=
  ∀ i < s.table.capacity .process, s.occupied .process i = true →
    (s.spaceAt i).reset = decide (8 ≤ (s.recordAt i).stage) ∧
      ((s.recordAt i).state ≠ .alive → (s.spaceAt i).untaken = 0 ∧
        ((s.spaceAt i).head.inFlight = true → (s.recordAt i).progress = some .frames))

/-! ## The layers below -/

/-- **The layers below hold.** The invariants of the layer of the first capabilities, with those of
the capabilities component, hold of its state; so do those of the composed layer of the objects
component, of the budget ledger and of the VM component of theirs. The root is booted in the objects
layer and admitted in the ledger. And no process has a control usage of child processes, since every
creation charges its creator in the ordinary class and the root alone, whose owner is the kernel
domain, is charged to the reserve; so a reap finds the usage of a child where it credits it.

Established by the boot (`BootLayersHold`); preserved by the entries, each of which takes only steps
of these layers; required of the steps of other components (`State.OtherStepSound`); read by the
release of a process, by the credits of a teardown and by the revocation of the frames. Boot check:
yes. -/
abbrev State.LayersHold (s : State) : Prop :=
  Creation.FirstCaps.Holds s.caps ∧ (s.caps.kernel.WellFormed ∧ s.caps.kernel.Holds) ∧
    (s.ledger.WellFormed ∧ s.ledger.Holds) ∧ s.vm.Holds ∧
    s.caps.kernel.booted = true ∧ s.ledger.state.ledger.rootAdmitted = true ∧
    ∀ i < s.table.capacity .process,
      ((s.table.slot? .process i).all fun slot => (slot.record.get .childProcesses).control == 0) =
        true

/-! ## Together -/

/-- The twelve invariants together. -/
def State.Holds (s : State) : Prop :=
  s.WellFormed ∧ s.ReasonMatches ∧ s.WatchesDistinct ∧ s.ChildrenLinked ∧ s.OwnersAcyclic ∧
    s.ThreadsRemoved ∧ s.Swept ∧ s.RootAlive ∧ s.SpacesMatch ∧ s.PlansSettled ∧ s.ThreadsPaired ∧
    s.LayersHold

/-- A step of another component from `s` to `s'` that meets the seven requirements of
`State.OtherStep` and the eighth: the state after it has the invariants of the four layers below,
and one thread pool in both layers. -/
def State.OtherStepSound (s s' : State) : Prop := s.OtherStep s' ∧ s'.LayersHold ∧ s'.PoolsAgree

/-- The states that a run reaches from the boot of the root while the premises hold: each step, a
call of an entry with what the dispatch guarantees of it or a step of another component, starts from
a state that satisfies `State.PartsHold`; nothing is asked of the state after it. All but
`acknowledge` begin without a plan in flight, by `State.Permits` and by the seventh requirement. So
a statement about these states is conditional: it does not say that the premise holds in every state
that the kernel reaches. -/
inductive State.Reachable : State → Prop
  | boot {s : State} : State.Booted s → State.Reachable s
  | entry {s s' : State} {e : EntryPoint} :
      State.Reachable s → s.PartsHold → State.StepBy e s s' → State.Reachable s'
  | other {s s' : State} :
      State.Reachable s → s.PartsHold → s.OtherStepSound s' → State.Reachable s'

end Krepi.Spec.Lifecycle

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec.Lifecycle

/-! ## Establishment

The first states, those after the boot of the root (`State.Booted`), for any capacities, storage,
`Config`, page pool and parameters that the entries of the boot accept. -/

/-- The first states are well-formed. -/
def BootWellFormed : Prop := ∀ s : State, State.Booted s → s.WellFormed

/-- In the first states the root has no reason and no progress. -/
def BootReasonMatches : Prop := ∀ s : State, State.Booted s → s.ReasonMatches

/-- In the first states no process has a registration. -/
def BootWatchesDistinct : Prop := ∀ s : State, State.Booted s → s.WatchesDistinct

/-- In the first states the root has no child. -/
def BootChildrenLinked : Prop := ∀ s : State, State.Booted s → s.ChildrenLinked

/-- In the first states the root is the one process, and the kernel domain owns it. -/
def BootOwnersAcyclic : Prop := ∀ s : State, State.Booted s → s.OwnersAcyclic

/-- In the first states every process is alive, so no thread has to be removed. -/
def BootThreadsRemoved : Prop := ∀ s : State, State.Booted s → s.ThreadsRemoved

/-- In the first states no destruction has begun. -/
def BootSwept : Prop := ∀ s : State, State.Booted s → s.Swept

/-- In the first states the root is alive. -/
def BootRootAlive : Prop := ∀ s : State, State.Booted s → s.RootAlive

/-- In the first states the root has the one held ASID. -/
def BootSpacesMatch : Prop := ∀ s : State, State.Booted s → s.SpacesMatch

/-- In the first states the tables of the root are not reset. -/
def BootPlansSettled : Prop := ∀ s : State, State.Booted s → s.PlansSettled

/-- In the first states the root has the one thread, in both layers. -/
def BootThreadsPaired : Prop := ∀ s : State, State.Booted s → s.ThreadsPaired

/-- In the first states the invariants of the four layers below hold. -/
def BootLayersHold : Prop := ∀ s : State, State.Booted s → s.LayersHold

/-- The first states satisfy the premise on the IPC and waits components: no thread waits, no call
is in progress, and there is no dispatch. -/
def BootPartsHold : Prop := ∀ s : State, State.Booted s → s.PartsHold

/-! ## Preservation

A successful call of each entry that writes, with any arguments that its premises allow
(`State.StepBy`), on a state where the twelve invariants hold, keeps each of the twelve. The fifteen
statements with `State.PartsHold` are named at the head of this module. -/

/-! ### The creation of a process

The step is the whole commit: the slots of the process and of its thread, its pages, its ASID and
its record by `init` change together. -/

/-- `init`, with the commit of the creation that calls it, keeps the state well-formed. -/
def InitWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.WellFormed

/-- `init`, with the commit of the creation that calls it, keeps the record of every process matched
with its state. -/
def InitReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.ReasonMatches

/-- `init`, with the commit of the creation that calls it, keeps the registrations with each target
of different notifications. -/
def InitWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.WatchesDistinct

/-- `init`, with the commit of the creation that calls it, keeps the children of every process
linked. -/
def InitChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.ChildrenLinked

/-- `init`, with the commit of the creation that calls it, keeps the owners of every process leading
to the one of the kernel domain. -/
def InitOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.OwnersAcyclic

/-- `init`, with the commit of the creation that calls it, keeps the thread of every process that is
not alive removed. -/
def InitThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.ThreadsRemoved

/-- `init`, with the commit of the creation that calls it, keeps what each destruction has passed
gone. -/
def InitSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.Swept

/-- `init`, with the commit of the creation that calls it, keeps the root alive. -/
def InitRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.RootAlive

/-- `init`, with the commit of the creation that calls it, keeps the address spaces matched with the
stages of their processes. -/
def InitSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.SpacesMatch

/-- `init`, with the commit of the creation that calls it, keeps the resets and the cursors in their
sub-steps. -/
def InitPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.PlansSettled

/-- `init`, with the commit of the creation that calls it, keeps each thread paired with its
process, in one thread pool. -/
def InitThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.ThreadsPaired

/-- `init`, with the commit of the creation that calls it, keeps the invariants of the four layers
below. -/
def InitLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .init s s' → s'.LayersHold

/-! ### `exit`

Phase 0 for the process of the caller, with the reason Exited and the code; a halt for the root. -/

/-- `exit` keeps the state well-formed, from a state that satisfies `State.PartsHold`. -/
def ExitWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .exit s s' → s'.WellFormed

/-- `exit` keeps the record of every process matched with its state. -/
def ExitReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.ReasonMatches

/-- `exit` keeps the registrations with each target of different notifications. -/
def ExitWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.WatchesDistinct

/-- `exit` keeps the children of every process linked. -/
def ExitChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.ChildrenLinked

/-- `exit` keeps the owners of every process leading to the one of the kernel domain. -/
def ExitOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.OwnersAcyclic

/-- `exit` keeps the thread of every process that is not alive removed, from a state that satisfies
`State.PartsHold`. -/
def ExitThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .exit s s' → s'.ThreadsRemoved

/-- `exit` keeps what each destruction has passed gone, from a state that satisfies
`State.PartsHold`. -/
def ExitSwept : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .exit s s' → s'.Swept

/-- `exit` keeps the root alive. -/
def ExitRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.RootAlive

/-- `exit` keeps the address spaces matched with the stages of their processes. -/
def ExitSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.SpacesMatch

/-- `exit` keeps the resets and the cursors in their sub-steps. -/
def ExitPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.PlansSettled

/-- `exit` keeps each thread paired with its process, in one thread pool. -/
def ExitThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.ThreadsPaired

/-- `exit` keeps the invariants of the four layers below. -/
def ExitLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .exit s s' → s'.LayersHold

/-! ### `fault`

Phase 0 for the process of the current thread, with the reason Faulted and the record; a halt for
the root, and no change when the process is not alive. -/

/-- `fault` keeps the state well-formed, from a state that satisfies `State.PartsHold`. -/
def FaultWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .fault s s' → s'.WellFormed

/-- `fault` keeps the record of every process matched with its state. -/
def FaultReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.ReasonMatches

/-- `fault` keeps the registrations with each target of different notifications. -/
def FaultWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.WatchesDistinct

/-- `fault` keeps the children of every process linked. -/
def FaultChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.ChildrenLinked

/-- `fault` keeps the owners of every process leading to the one of the kernel domain. -/
def FaultOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.OwnersAcyclic

/-- `fault` keeps the thread of every process that is not alive removed, from a state that satisfies
`State.PartsHold`. -/
def FaultThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .fault s s' → s'.ThreadsRemoved

/-- `fault` keeps what each destruction has passed gone, from a state that satisfies
`State.PartsHold`. -/
def FaultSwept : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .fault s s' → s'.Swept

/-- `fault` keeps the root alive. -/
def FaultRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.RootAlive

/-- `fault` keeps the address spaces matched with the stages of their processes. -/
def FaultSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.SpacesMatch

/-- `fault` keeps the resets and the cursors in their sub-steps. -/
def FaultPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.PlansSettled

/-- `fault` keeps each thread paired with its process, in one thread pool. -/
def FaultThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.ThreadsPaired

/-- `fault` keeps the invariants of the four layers below. -/
def FaultLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .fault s s' → s'.LayersHold

/-! ### `kill`

Phase 0 for an alive target, a step of the destruction of a dying one, and nothing for a dead one or
the root. -/

/-- `kill` keeps the state well-formed, from a state that satisfies `State.PartsHold`. -/
def KillWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .kill s s' → s'.WellFormed

/-- `kill` keeps the record of every process matched with its state. -/
def KillReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.ReasonMatches

/-- `kill` keeps the registrations with each target of different notifications. -/
def KillWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.WatchesDistinct

/-- `kill` keeps the children of every process linked. -/
def KillChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.ChildrenLinked

/-- `kill` keeps the owners of every process leading to the one of the kernel domain. -/
def KillOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.OwnersAcyclic

/-- `kill` keeps the thread of every process that is not alive removed, from a state that satisfies
`State.PartsHold`. -/
def KillThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .kill s s' → s'.ThreadsRemoved

/-- `kill` keeps what each destruction has passed gone, from a state that satisfies
`State.PartsHold`. -/
def KillSwept : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .kill s s' → s'.Swept

/-- `kill` keeps the root alive. -/
def KillRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.RootAlive

/-- `kill` keeps the address spaces matched with the stages of their processes. -/
def KillSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.SpacesMatch

/-- `kill` keeps the resets and the cursors in their sub-steps. -/
def KillPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.PlansSettled

/-- `kill` keeps each thread paired with its process, in one thread pool. -/
def KillThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.ThreadsPaired

/-- `kill` keeps the invariants of the four layers below. -/
def KillLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .kill s s' → s'.LayersHold

/-! ### `destroy_step`

One step of the process that the descent from the target reaches. -/

/-- `destroy_step` keeps the state well-formed, from a state that satisfies `State.PartsHold`. -/
def DestroyStepWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .destroyStep s s' → s'.WellFormed

/-- `destroy_step` keeps the record of every process matched with its state. -/
def DestroyStepReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.ReasonMatches

/-- `destroy_step` keeps the registrations with each target of different notifications. -/
def DestroyStepWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.WatchesDistinct

/-- `destroy_step` keeps the children of every process linked. -/
def DestroyStepChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.ChildrenLinked

/-- `destroy_step` keeps the owners of every process leading to the one of the kernel domain. -/
def DestroyStepOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.OwnersAcyclic

/-- `destroy_step` keeps the thread of every process that is not alive removed, from a state that
satisfies `State.PartsHold`. -/
def DestroyStepThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .destroyStep s s' → s'.ThreadsRemoved

/-- `destroy_step` keeps what each destruction has passed gone, from a state that satisfies
`State.PartsHold`. -/
def DestroyStepSwept : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .destroyStep s s' → s'.Swept

/-- `destroy_step` keeps the root alive. -/
def DestroyStepRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.RootAlive

/-- `destroy_step` keeps the address spaces matched with the stages of their processes. -/
def DestroyStepSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.SpacesMatch

/-- `destroy_step` keeps the resets and the cursors in their sub-steps. -/
def DestroyStepPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.PlansSettled

/-- `destroy_step` keeps each thread paired with its process, in one thread pool. -/
def DestroyStepThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.ThreadsPaired

/-- `destroy_step` keeps the invariants of the four layers below. -/
def DestroyStepLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .destroyStep s s' → s'.LayersHold

/-! ### `acknowledge`

The effect of an executed plan of 6a, 6b or 6c, with other plans in flight or without. -/

/-- `acknowledge` keeps the state well-formed. -/
def AcknowledgeWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.WellFormed

/-- `acknowledge` keeps the record of every process matched with its state. -/
def AcknowledgeReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.ReasonMatches

/-- `acknowledge` keeps the registrations with each target of different notifications. -/
def AcknowledgeWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.WatchesDistinct

/-- `acknowledge` keeps the children of every process linked. -/
def AcknowledgeChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.ChildrenLinked

/-- `acknowledge` keeps the owners of every process leading to the one of the kernel domain. -/
def AcknowledgeOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.OwnersAcyclic

/-- `acknowledge` keeps the thread of every process that is not alive removed. -/
def AcknowledgeThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.ThreadsRemoved

/-- `acknowledge` keeps what each destruction has passed gone. -/
def AcknowledgeSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.Swept

/-- `acknowledge` keeps the root alive. -/
def AcknowledgeRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.RootAlive

/-- `acknowledge` keeps the address spaces matched with the stages of their processes. -/
def AcknowledgeSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.SpacesMatch

/-- `acknowledge` keeps the resets and the cursors in their sub-steps. -/
def AcknowledgePlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.PlansSettled

/-- `acknowledge` keeps each thread paired with its process, in one thread pool. -/
def AcknowledgeThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.ThreadsPaired

/-- `acknowledge` keeps the invariants of the four layers below. -/
def AcknowledgeLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.LayersHold

/-! ### `reap`

The release of a dead process and of its thread, with their slots in every list. -/

/-- `reap` keeps the state well-formed. -/
def ReapWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.WellFormed

/-- `reap` keeps the record of every process matched with its state. -/
def ReapReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.ReasonMatches

/-- `reap` keeps the registrations with each target of different notifications. -/
def ReapWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.WatchesDistinct

/-- `reap` keeps the children of every process linked. -/
def ReapChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.ChildrenLinked

/-- `reap` keeps the owners of every process leading to the one of the kernel domain. -/
def ReapOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.OwnersAcyclic

/-- `reap` keeps the thread of every process that is not alive removed. -/
def ReapThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.ThreadsRemoved

/-- `reap` keeps what each destruction has passed gone. -/
def ReapSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.Swept

/-- `reap` keeps the root alive. -/
def ReapRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.RootAlive

/-- `reap` keeps the address spaces matched with the stages of their processes. -/
def ReapSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.SpacesMatch

/-- `reap` keeps the resets and the cursors in their sub-steps. -/
def ReapPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.PlansSettled

/-- `reap` keeps each thread paired with its process, in one thread pool. -/
def ReapThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.ThreadsPaired

/-- `reap` keeps the invariants of the four layers below. -/
def ReapLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reap s s' → s'.LayersHold

/-! ### `watch`

A registration with an alive target, or a signal at once for one that has left Alive. -/

/-- `watch` keeps the state well-formed, from a state that satisfies `State.PartsHold`. -/
def WatchWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .watch s s' → s'.WellFormed

/-- `watch` keeps the record of every process matched with its state. -/
def WatchReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.ReasonMatches

/-- `watch` keeps the registrations with each target of different notifications. -/
def WatchWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.WatchesDistinct

/-- `watch` keeps the children of every process linked. -/
def WatchChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.ChildrenLinked

/-- `watch` keeps the owners of every process leading to the one of the kernel domain. -/
def WatchOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.OwnersAcyclic

/-- `watch` keeps the thread of every process that is not alive removed, from a state that satisfies
`State.PartsHold`. -/
def WatchThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .watch s s' → s'.ThreadsRemoved

/-- `watch` keeps what each destruction has passed gone, from a state that satisfies
`State.PartsHold`. -/
def WatchSwept : Prop :=
  ∀ s s' : State, s.Holds → s.PartsHold → State.StepBy .watch s s' → s'.Swept

/-- `watch` keeps the root alive. -/
def WatchRootAlive : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.RootAlive

/-- `watch` keeps the address spaces matched with the stages of their processes. -/
def WatchSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.SpacesMatch

/-- `watch` keeps the resets and the cursors in their sub-steps. -/
def WatchPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.PlansSettled

/-- `watch` keeps each thread paired with its process, in one thread pool. -/
def WatchThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.ThreadsPaired

/-- `watch` keeps the invariants of the four layers below. -/
def WatchLayersHold : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .watch s s' → s'.LayersHold

/-! ## The steps of other components

A step of another component that meets the eight requirements (`State.OtherStepSound`) keeps each
invariant but `LayersHold`, which is one of the requirements. The requirements are asked of the
other components: that their steps meet them is no part of these statements. -/

/-- A step of another component that meets the requirements keeps the state well-formed. -/
def OtherWellFormed : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.WellFormed

/-- A step of another component that meets the requirements keeps the record of every process
matched with its state. -/
def OtherReasonMatches : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.ReasonMatches

/-- A step of another component that meets the requirements keeps the registrations with each target
of different notifications. -/
def OtherWatchesDistinct : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.WatchesDistinct

/-- A step of another component that meets the requirements keeps the children of every process
linked. -/
def OtherChildrenLinked : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.ChildrenLinked

/-- A step of another component that meets the requirements keeps the owners of every process
leading to the one of the kernel domain. -/
def OtherOwnersAcyclic : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.OwnersAcyclic

/-- A step of another component that meets the requirements keeps the thread of every process that
is not alive removed. -/
def OtherThreadsRemoved : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.ThreadsRemoved

/-- A step of another component that meets the requirements keeps what each destruction has passed
gone. -/
def OtherSwept : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.Swept

/-- A step of another component that meets the requirements keeps the root alive. -/
def OtherRootAlive : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.RootAlive

/-- A step of another component that meets the requirements keeps the address spaces matched with
the stages of their processes. -/
def OtherSpacesMatch : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.SpacesMatch

/-- A step of another component that meets the requirements keeps the resets and the cursors in
their sub-steps. -/
def OtherPlansSettled : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.PlansSettled

/-- A step of another component that meets the requirements keeps each thread paired with its
process, in one thread pool. -/
def OtherThreadsPaired : Prop :=
  ∀ s s' : State, s.Holds → s.OtherStepSound s' → s'.ThreadsPaired

/-! ## The states that a run reaches -/

/-- **The invariants hold in every state that a run reaches** while `State.PartsHold` holds of the
states that it leaves and no plan is in flight where the dispatch guarantees it (`State.Reachable`).
The statement is conditional: that these premises hold all along a run is for the proofs of the
composition of the components. -/
def ReachableHolds : Prop := ∀ s : State, State.Reachable s → s.Holds

end Krepi.SpecProperties.Lifecycle
