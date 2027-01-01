module

public import Krepi.Spec.Lifecycle.Basic
public import Krepi.Spec.Capabilities.Composed
public import Krepi.Spec.BudgetLedger.Composed
public import Krepi.Spec.Ipc.State
public import Krepi.Spec.Waits.State
public import Krepi.Spec.Vm.State

/-!
# Lifecycle: the state

The fields of a process of this component (`States and exit reasons`; `Destruction`,
Progress) and the state on which its entries act
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `State fields`).

**One copy and its views.** An entry of this component composes entries of six others.
Their specifications are imported and not changed, and their functions are called on their
own states: the state here holds each field once, `State.ipc`, `State.waits` and
`State.vm` put the state of a component together from it, and `State.putIpc`,
`State.putWaits` and `State.putVm` write back what a function of that component changed.
The state holds:

- `caps` and `ledger`, the composed layers of the capabilities component, with that of the
  objects component, its object table and the quota records, and of the budget-ledger
  component;
- `processes`, the record of each process slot, `Record`, the fields of this page; and
  `homes`, the process of the thread of each thread slot, which a creation writes and the
  reap clears. The owner of a thread slot is the process that created the thread, never
  the process of the thread, so an entry finds the thread of a process by `homes` alone;
- `endpoints`, `threads` and `dispatch`, the fields of the IPC component beside the first
  two;
- `notifications`, `waiting`, `deadlines` and `bounds`, those of the waits component, with
  the saved context of each thread;
- `config`, `pool`, `contents` and `spaces`, those of the VM component.

**What is held twice.** Three things have a copy in two of these components. The wait
record of a thread is in `threads`, as the IPC component reads it, and in `waiting`; the
functions of `Krepi.Spec.Lifecycle.Sync` change both. The result registers of a thread are
in both as well: those of `waiting` are the ones that its saved context holds, since a
completion writes none there when `validate` refuses the context, and those of `threads`
are read by no entry here. The thread pool is in the object table and in the table of
`ledger`, whose slots a creation and a reap change together.

**Local abstractions.** Two parts stand for fields of components that have no
specification to view, or whose specification is of another layer:

- `asids` and `addressSpaces`, the slots of the ASID allocator and the record `Space` of
  the address space of each process, without the CPUs that it records: the address-space
  component, which has no specification. The creation component holds the same two, and
  the statements of the alignment say how a creation writes them;
- `staged`, whether the staging record of the creation component of a process slot holds
  anything: the reap clears the record and reads nothing of it.

The device grants of a process are not in the state: the steps of phase 1 are those of a
process that uses none (`Destruction`, phase 1).

A list has one element for each slot of its pool, or for each ASID; a number beyond its
length reads as the cleared element, and a write there changes nothing.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef ObjectTable Owner Pool)

/-! ## The progress of a destruction -/

/-- `lifecycle::Progress`, where the destruction of a process stands (`Destruction`,
Progress): its phase, 1 to 7, with the cursor of a scan in phases 2 to 4, the next slot of
its table in phase 5, and in phase 6 the sub-step with whether its plan has been given.
Phase 8 is the name of the step that finds the chain of children empty, which no progress
holds, and the zero plan of 6c in flight is the cursor of the VM head. -/
inductive Progress where
  /-- Phase 1, the device grants. -/
  | devices
  /-- Phase 2, the endpoints that the process owns. -/
  | endpoints (cursor : Nat)
  /-- Phase 3, the endpoints of others whose bound thread is its thread. -/
  | bindings (cursor : Nat)
  /-- Phase 4, the notifications that it owns. -/
  | notifications (cursor : Nat)
  /-- Phase 5, its capability table. -/
  | table (next : UInt64)
  /-- Sub-step 6a, the invalidation of its ASID. -/
  | asid (inFlight : Bool)
  /-- Sub-step 6b, the reset of its lower tables. -/
  | tables (inFlight : Bool)
  /-- Sub-step 6c, its frames. -/
  | frames
  /-- Sub-step 6d, the release of its ASID and of its address space. -/
  | release
  /-- Phase 7, its children. -/
  | children
  deriving DecidableEq, Repr, Inhabited

/-- Whether a progress says that a plan of 6a or 6b has been given and not
acknowledged. -/
def Progress.inFlight : Progress → Bool
  | .asid inFlight | .tables inFlight => inFlight
  | .devices | .endpoints _ | .bindings _ | .notifications _ | .table _ | .frames | .release
  | .children => false

/-! ## The record of a process -/

/-- A registration for a death notification (`Terms`, Registration): the reference of the
notification and its bits, which are not 0. -/
structure Registration where
  notification : ObjectRef
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `lifecycle::Record`, the fields of this page in a process slot, in the order of the
field table of `States and exit reasons`. The links of the chains of children name
processes by their slots. -/
structure Record where
  state : ProcessState
  reason : Option Reason
  code : UInt32
  fault : Option FaultRecord
  watches : List (Option Registration)
  progress : Option Progress
  firstChild : Option Nat
  lastChild : Option Nat
  previousSibling : Option Nat
  nextSibling : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- No registration in any of the `WATCH_SLOTS` positions. -/
def noWatches : List (Option Registration) := List.replicate WATCH_SLOTS none

/-- The record that `init` writes for a new process: Alive, without a reason, a
registration, a progress, a child or a neighbour. -/
def Record.new : Record := ⟨.alive, none, 0, none, noWatches, none, none, none, none, none⟩

/-- The record of a slot that holds no process, as the reap leaves it. It says Dead, so
that no slot without a process reads as Alive. -/
def Record.cleared : Record := { Record.new with state := .dead }

/-! ## The local abstractions -/

/-- A slot of the ASID allocator: whether the ASID is held, and its generation, 0 until
its first take. The slot of index `i` is that of ASID `i + 1`. -/
structure AsidSlot where
  held : Bool
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `address_space::Space`, the record of the address space of a process: its ASID with
the generation of its token. -/
structure AddressSpace where
  asid : Nat
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## The state -/

/-- The state of the component. -/
structure State where
  caps : Capabilities.Composed
  ledger : BudgetLedger.Composed
  processes : List Record
  homes : List (Option ObjectRef)
  endpoints : List Ipc.Endpoint
  threads : List Ipc.ThreadSlot
  dispatch : Option Ipc.Dispatch
  notifications : List Waits.Notification
  waiting : List Waits.ThreadSlot
  deadlines : Waits.Ends
  bounds : Context.Bounds
  config : Vm.Config
  pool : Vm.Pool
  contents : List Nat
  spaces : List Vm.Space
  asids : List AsidSlot
  addressSpaces : List (Option AddressSpace)
  staged : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- The object table. -/
def State.table (s : State) : ObjectTable := s.caps.kernel.table

/-- The state of the IPC component. -/
def State.ipc (s : State) : Ipc.State :=
  ⟨s.caps.state, s.ledger, s.endpoints, s.threads, s.dispatch⟩

/-- The state after a function of the IPC component that leaves `i`. The functions of that
component that this one calls change no field of the capabilities component. -/
def State.putIpc (s : State) (i : Ipc.State) : State :=
  { s with ledger := i.ledger, endpoints := i.endpoints, threads := i.threads
           dispatch := i.dispatch }

/-- The state of the waits component. -/
def State.waits (s : State) : Waits.State :=
  ⟨s.caps.state, s.notifications, s.waiting, s.deadlines, s.bounds⟩

/-- The state after a function of the waits component that leaves `w`. The functions of
that component that this one calls change no field of the capabilities component and not
the bounds. -/
def State.putWaits (s : State) (w : Waits.State) : State :=
  { s with notifications := w.notifications, waiting := w.threads, deadlines := w.deadlines }

/-- The state of the VM component. -/
def State.vm (s : State) : Vm.State :=
  ⟨s.caps.kernel, s.config, s.pool, s.contents, s.spaces⟩

/-- The state after a function of the VM component that leaves `v`. Its kernel state is
that of the composed layer of the objects component, so it is written back whole, its
abstract counts included. -/
def State.putVm (s : State) (v : Vm.State) : State :=
  { s with caps := { s.caps with kernel := v.kernel }, pool := v.pool, contents := v.contents
           spaces := v.spaces }

/-- Whether the slot `i` of the pool `q` holds an object in `t` and none in `t'`. -/
def releasedAt (t t' : ObjectTable) (q : Pool) (i : Nat) : Bool :=
  ((t.slot? q i).bind (·.owner?)).isSome && ((t'.slot? q i).bind (·.owner?)).isNone

/-- The state with the composed layer of the capabilities component replaced by `c`, and
the fields of the IPC and waits components of each endpoint and notification that `c` has
released cleared, as the slots without one have them: a release of an endpoint or of a
notification comes with a step of phase 2 or 4, with the deletion of its last capability
in phase 5, or with that of a revocation there. -/
def State.putCaps (s : State) (c : Capabilities.Composed) : State :=
  { s with
    caps := c
    endpoints := s.endpoints.mapIdx fun i e =>
      if releasedAt s.table c.kernel.table .endpoint i then .cleared else e
    notifications := s.notifications.mapIdx fun i n =>
      if releasedAt s.table c.kernel.table .notification i then .cleared else n }

/-- A step of the composed layer of the objects component, which an entry of this
component takes in the ordinary class: the state after it, or an error when the layer
refuses the step or does not admit it. -/
def State.objectStep (s : State) (a : Objects.Action) : Except Error State :=
  match s.caps.apply (.kernel a) with
  | some (.ok c) => .ok (s.putCaps c)
  | some (.error _) => .error (.broken .objects)
  | none => .error (.broken .capabilities)

/-! ## The slots of a process -/

/-- The record of process slot `i`. -/
def State.recordAt (s : State) (i : Nat) : Record := s.processes.getD i .cleared

/-- The state with the record of process slot `i` changed by `f`. -/
def State.modifyRecord (s : State) (i : Nat) (f : Record → Record) : State :=
  { s with processes := s.processes.modify i f }

/-- The state with the progress `p` in process slot `i`. -/
def State.setProgress (s : State) (i : Nat) (p : Progress) : State :=
  s.modifyRecord i ({ · with progress := some p })

/-- The reference of slot `i` of pool `q` at the generation of the slot. -/
def State.refAt (s : State) (q : Pool) (i : Nat) : ObjectRef :=
  ⟨s.table.number q, UInt32.ofNat i, ((s.table.slot? q i).map (·.generation)).getD 0⟩

/-- The reference of process slot `i` at the generation of its slot. -/
def State.processRef (s : State) (i : Nat) : ObjectRef := s.refAt .process i

/-- The owner of the object in slot `i` of pool `q`, none for a slot without one. -/
def State.ownerAt (s : State) (q : Pool) (i : Nat) : Option Owner :=
  (s.table.slot? q i).bind (·.owner?)

/-- Whether `p` is the live reference of a process. -/
def State.live (s : State) (p : ObjectRef) : Bool := Waits.isOk (s.table.resolve p .process)

/-- Whether `p` is the live reference of a process whose state is Alive. -/
def State.alive (s : State) (p : ObjectRef) : Bool :=
  s.live p && (s.recordAt p.slot.toNat).state == .alive

/-- Whether `p` is the live reference of the root, the process that the kernel domain owns
(`Terms`, Owner). -/
def State.isRoot (s : State) (p : ObjectRef) : Bool :=
  s.live p && s.ownerAt .process p.slot.toNat == some .kernel

/-- The VM fields of process slot `i`. -/
def State.spaceAt (s : State) (i : Nat) : Vm.Space := s.spaces.getD i .empty

/-- Whether a plan is in flight for the process of slot `i` (`Destruction`,
Acknowledgement): one of 6a or 6b while its progress says so, and one of the VM component,
among them a zero plan of 6c, while its VM head holds a cursor. -/
def State.inFlight (s : State) (i : Nat) : Bool :=
  (s.recordAt i).progress.any (·.inFlight) || (s.spaceAt i).head.inFlight

/-! ## The thread of a process -/

/-- The reference of thread slot `t` at the generation of its slot. -/
def State.threadRef (s : State) (t : Nat) : ObjectRef := BudgetLedger.threadRef s.table t

/-- The process of the thread of slot `t`, none for a slot without a thread. -/
def State.homeAt (s : State) (t : Nat) : Option ObjectRef := s.homes.getD t none

/-- The thread of the process `p`, by its slot: the one whose process is `p` (`Terms`,
Process and thread). -/
def State.threadOf (s : State) (p : ObjectRef) : Option Nat := s.homes.findIdx? (· == some p)

/-- Whether the thread of slot `t` is the current thread. -/
def State.isCurrent (s : State) (t : Nat) : Bool := s.dispatch.any (·.thread == t)

/-! ## The premises of the entries

The entries do not check what their composers guarantee. The statements take it as a
premise, by these names; both read the fields of the slots alone, so a state decides them. -/

/-- The caller `c` runs: its thread is the current thread and is running, and its process
is that of the thread and is alive. The dispatch guarantees it of the thread and the
process that it passes to an operation, and of the process that it passes to `fault`. The
entries take the process from the caller and find its thread by `homes`; the commit of a
creation alone reads the reference `c.thread`, for the admission of the new thread to the
ledger, and this premise makes it that thread. -/
abbrev State.Running (s : State) (c : Ipc.Party) : Prop :=
  s.alive c.process = true ∧ s.dispatch.any (fun d => c.thread == s.threadRef d.thread &&
    s.homeAt d.thread == some c.process && (s.ipc.threadAt d.thread).run == .running) = true

/-- No plan is in flight and no creation is in its takes: no progress holds a plan that
has been given, no VM head holds a cursor, and every private page that a creation has
charged is taken. The dispatch guarantees it between two transitions, since a transition
executes and acknowledges each plan that it is given. It is a premise of every entry that
writes the state but `acknowledge`, which follows a plan, and of the steps of other
components; the entries that only read do not take it. -/
abbrev State.Quiet (s : State) : Prop :=
  (∀ r ∈ s.processes, r.progress.any (·.inFlight) = false) ∧
    ∀ x ∈ s.spaces, x.head.inFlight = false ∧ x.untaken = 0

end Krepi.Spec.Lifecycle
