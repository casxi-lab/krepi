module

public import Krepi.Spec.Waits.Tokens
public import Krepi.Spec.Ipc.State
public import Krepi.Spec.Ipc.Receive

/-!
# Waits: the alignment with the IPC specification

The projection of the wait records of this component on the local abstraction
that the specification of the `ipc` component reads and writes
(`Krepi.Spec.Ipc.State`), and the operation `wait_set_add` for an endpoint,
which the dispatch composes from entries of both components
(`docs/domains/ipc-waits/waits/contract.md`, `Wait sets`, Add).

The IPC specification holds a wait record of its own in each thread slot, with
the fields of a call and of a receive and, of the other waits, only their
kind: a wait on a wait set with the endpoints registered in it, and `other`
for a wait on a notification and for a sleep. `State.ipcWait` is that record
of a thread of this specification, and `State.Aligned` says that an IPC state
holds it for every thread. The projection holds the wait record alone: the
results that a completion writes, the readiness of threads and the order of
the operations of different components within a transition are not in it. The
IPC specification is imported and not changed.

The links of the projection are the `queue` links of the record, which for a
call are its links in the queue of its endpoint; those of a direct waiter are
in the waiter queue of a notification, which that component does not see, so
they are none there. The IPC component writes the links of a queued call: it
takes the call out of the queue of its endpoint in the transaction that ends
the wait, before `complete`, so a completion here leaves the links as they are
and is the completion there for a call that has left that queue.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)

/-! ## The projection -/

/-- The kind of the wait of thread slot `t` as the IPC specification has it: a
wait on a wait set names its registered endpoints in the order of their
positions, and a wait on a notification and a sleep are `other`. -/
def State.ipcKind (s : State) (t : Nat) : Ipc.WaitKind :=
  match (s.waitAt t).kind with
  | .none => .none
  | .call => .call
  | .receive => .receive
  | .waitSet => .waitSet <| (s.positionsWith t (·.kind == .endpoint)).filterMap fun p =>
      (s.registrationAt t p).map (·.source.object)
  | .notification | .sleep => .other

/-- The wait record of thread slot `t` as the IPC specification has it. A
source of none is the reference of a fresh record there. -/
def State.ipcWait (s : State) (t : Nat) : Ipc.WaitRecord :=
  let w := s.waitAt t
  let l := if w.kind == .notification then Links.none else w.queue
  { kind := s.ipcKind t, source := w.source.getD ⟨0, 0, 0⟩, entries := w.entries,
    generation := w.generation, deadline := w.deadline, pause := w.pause, prev := l.prev,
    next := l.next }

/-- Whether the IPC state `i` holds the projection of the wait record of every
thread slot of `s`. -/
abbrev State.Aligned (s : State) (i : Ipc.State) : Prop :=
  i.threads.length = s.threads.length ∧ ∀ t < s.threads.length, i.waitAt t = s.ipcWait t

/-! ## The operation `wait_set_add` -/

/-- An error of an operation that composes entries of both components. -/
inductive ComposedError where
  | waits (e : WaitsError)
  | ipc (e : Ipc.IpcError)
  deriving DecidableEq, Repr, Inhabited

/-- The operation `wait_set_add(position, handle)` as the dispatch composes it:
`check_source`; for an endpoint, `ipc::check_receiver` with the thread of the
caller (`NotReceiver`); then `wait_set_add`. The IPC state `i` holds the
endpoints. -/
def State.addSource (s : State) (i : Ipc.State) (p : Party) (position h : UInt64) :
    Except ComposedError State := do
  let x ← (s.checkSource p position h).mapError .waits
  if x.kind == .endpoint then (i.checkReceiver x.object p.thread).mapError .ipc
  (s.waitSetAdd p position x).mapError .waits

end Krepi.Spec.Waits

/-! ## Witnesses

The registration of an endpoint through the composed operation: its bound
thread registers it, and another thread with RECEIVE on it is refused, before
the check of its own registrations. The table holds the threads A and B in
thread slots 0 and 1, their processes in process slots 0 and 1 and the
endpoint E, bound to A; the tables of both processes hold E with RECEIVE at
slot 0. -/

namespace Krepi.Spec.Waits.Align

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef ObjectTable Record Capacities Pool)
open Krepi.Spec.Capabilities (EntryRef)

/-- The threads A and B, their processes and the endpoint E. -/
def A : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc A] def B : ObjectRef := ⟨2, 1, 1⟩
@[inherit_doc A] def PA : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc A] def PB : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc A] def E : ObjectRef := ⟨3, 0, 1⟩

/-- The handle `0@1`. -/
def H0 : UInt64 := 65536

/-- The capacities: two processes, two threads, one slot of every other pool
and four slots in each capability table. -/
def CAPS : Capacities := ⟨⟨2, 2, 1, 1, 1, 4, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩

/-- A value of an entry that succeeds, or the default value. -/
def valueOf [Inhabited α] (r : Except ε α) : α := r.toOption.getD default

/-- The error of an entry that fails, none for one that succeeds. -/
def errorOf : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- Slot `i` of pool `p` occupied for the kernel domain, or the table as it
was. -/
def occupy (t : ObjectTable) (p : Pool) (i : Nat) : ObjectTable :=
  match (t.slot? p i).map fun x => t.occupyCopy p i .kernel x (t.counts p) with
  | some (.ok (x, c, _)) => (t.setSlot p i x).setCounts p c
  | _ => t

/-- The capabilities state with the capabilities to E installed. -/
def caps0 : Capabilities.State :=
  let t := [(Pool.process, 0), (.process, 1), (.thread, 0), (.thread, 1), (.endpoint, 0)].foldl
    (fun t (p, i) => occupy t p i) (valueOf (ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 1⟩))
  let c := Capabilities.State.init t (valueOf (Capabilities.Tables.new CAPS 8))
  let inst (c : Capabilities.State) (p : ObjectRef) : Capabilities.State :=
    (valueOf (c.install p 0 .endpoint E 2 0)).1
  inst (inst c PA) PB

/-- The state of this component, and the IPC state with E bound to A. -/
def waits0 : State := State.init caps0 default
@[inherit_doc waits0] def ipc0 : Ipc.State :=
  valueOf ((Ipc.State.init caps0 default).initEndpoint E A)

/-- The source E through the capability of B, and `waits0` with it registered
by B at position 0. -/
def sourceB : Source := ⟨.endpoint, E, ⟨1, 1, 0, 1⟩⟩
@[inherit_doc sourceB] def registeredB : State :=
  waits0.setRegistration 1 0 (some ⟨sourceB, .none⟩)

/-- A registers E at position 2 through its handle `0@1`: the registration
names E as an endpoint and the entry of the capability, and is in no
queue. -/
theorem endpointSourceAdded :
    (valueOf (waits0.addSource ipc0 ⟨A, PA⟩ 2 H0)).registrationAt 0 2 =
      some ⟨⟨.endpoint, E, ⟨0, 1, 0, 1⟩⟩, .none⟩ := by
  decide +kernel

/-- B, which is not bound to E, is refused with `NotReceiver`, also with E
already registered at another position, where the check of the caller comes
before `DuplicateSource`. -/
theorem endpointSourceNotReceiver :
    errorOf (waits0.addSource ipc0 ⟨B, PB⟩ 2 H0) = some (.ipc .notReceiver) ∧
      errorOf (registeredB.addSource ipc0 ⟨B, PB⟩ 2 H0) = some (.ipc .notReceiver) ∧
      errorOf (registeredB.waitSetAdd ⟨B, PB⟩ 2 sourceB) = some .duplicateSource := by
  decide +kernel

end Krepi.Spec.Waits.Align
