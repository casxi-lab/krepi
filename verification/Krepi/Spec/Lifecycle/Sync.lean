module

public import Krepi.Spec.Lifecycle.State
public import Krepi.Spec.Ipc.Settle
public import Krepi.Spec.Waits.Align

/-!
# Lifecycle: the entries of the IPC and waits components, on both wait records

The settlements, drains, cancellations and signals that the entries of this component
compose (`docs/domains/objects-capabilities/lifecycle/contract.md`, `Kill`, `Destruction`
and `Death notifications`), each a function of the IPC or of the waits component on its
own state, with the write that keeps the wait record of the other in step. The state holds
the wait record of each thread twice (`Krepi.Spec.Lifecycle.State`), as the specifications
of the two components have it, and `Krepi.Spec.Waits.State.Aligned` says that the two
agree. Every wait that an entry of this component ends, it ends by a function here, which
changes both. What else touches a thread is outside: the removal and the requeue call the
IPC component and change no wait record, and a creation and a reap write the two records of
a thread slot themselves.

**After an entry of the IPC component** (`State.afterIpc`): `ipc::settle`,
`ipc::drain_step` and `ipc::reply_deleted` end a call or a receive, and take a queued call
out of its queue. The links of the calls that stay are copied first, those of the
neighbours of the ended call among them, and then `waits::complete` ends the same wait in
the record of the waits component, with its generation and the outcome. In the other order
the copy would find the ended call no longer waiting and leave it the links of a queue
that it has left. Whether the thread is ready is written by the IPC function.

**After an entry of the waits component** (`State.afterWaits`): `waits::cancel`,
`waits::signal`, `waits::drain` and `waits::unpause` end the wait or the pause of at most
one thread, and the projection of its record, `Krepi.Spec.Waits.State.ipcWait`, is written
into the record of the IPC component. The records of the other threads are not written:
such an entry changes of them only their links in the queues of a notification, in the
positions of a wait set and in the deadline table, which the IPC component does not see.
The thread that the entry gives is then made ready (`State.wake`).

The result registers are those of the waits component; the IPC functions write a copy that
no entry reads, and it stays as they leave it.

A thread is made ready only while its process is alive. The scheduler refuses the enqueue
of a thread that it has removed, and so does each function here: a queue that still holds
the thread of a process that has left Alive, or a slot without a thread, gives
`Error.broken`, and no state in which that thread is ready.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## The readiness of a thread -/

/-- Whether the scheduler has thread slot `t` admitted and not removed: its thread is that
of a process that is alive, since phase 0 removes the thread in the transaction that
leaves Alive (`States and exit reasons`, The thread). -/
def State.schedulable (s : State) (t : Nat) : Bool := (s.homeAt t).any s.alive

/-- `scheduler::enqueue` of the thread of slot `t`, whose wait or pause has ended: ready,
or an error when the scheduler has removed it. -/
def State.wake (s : State) (t : Nat) : Except Error State :=
  if s.schedulable t then .ok (s.putIpc (s.ipc.enqueue t)) else .error (.broken .scheduler)

/-! ## The entries of the IPC component -/

/-- Whether a kind is that of a wait of the IPC component, a call or a receive. -/
def inCall : Ipc.WaitKind → Bool
  | .call | .receive => true
  | .none | .waitSet _ | .other => false

/-- The waits state `w` with the links of each thread that waits in a call as the IPC
state `i` has them, which writes them into the wait records. -/
def linkCalls (w : Waits.State) (i : Ipc.State) : Waits.State :=
  { w with threads := w.threads.mapIdx fun t x =>
      if x.wait.kind == .call then
        { x with wait := { x.wait with queue := ⟨(i.waitAt t).prev, (i.waitAt t).next⟩ } }
      else x }

/-- The threads whose call or receive an entry of the IPC component that leaves `i` has
ended, by slot. -/
def State.endedBy (s : State) (i : Ipc.State) : List Nat :=
  (List.range s.threads.length).filter fun t =>
    inCall (s.ipc.waitAt t).kind && !inCall (i.waitAt t).kind

/-- The state after an entry of the IPC component that gives `r` and ends each wait with
the outcome `o`: the links of the calls copied, `waits::complete` for each wait that it
ended, and the error of the scheduler when it made ready a thread that is removed. -/
def State.afterIpc (s : State) (r : Except Ipc.IpcError (Ipc.State × α)) (o : Waits.Outcome) :
    Except Error (State × α) := do
  let (i, a) ← r.mapError fun _ => .broken .ipc
  let ended := s.endedBy i
  if o.wakes && !ended.all s.schedulable then throw (.broken .scheduler)
  let w ← ended.foldlM (fun w t =>
    ((w.complete (w.threadRef t) (w.waitAt t).generation o).map (·.1)).mapError
      fun _ => .broken .waits) (linkCalls s.waits i)
  pure ((s.putIpc i).putWaits w, a)

/-- `ipc::settle` with `Cancelled` of the thread of slot `t`, whose process leaves Alive:
its queued or delivered call or its receive ended, a delivered call with the withdrawal of
the chain of its loan. The thread is not made ready. -/
def State.settle (s : State) (t : Nat) (now : UInt64) : Except Error State :=
  (s.afterIpc (s.ipc.settle (s.threadRef t) .cancelled now) .cancelled).map (·.1)

/-- One `ipc::drain_step` of the endpoint `ep`: a wait on it ended with `PeerClosed` and
its thread ready, or `drained` with the bound thread. -/
def State.drainStep (s : State) (ep : ObjectRef) (now : UInt64) :
    Except Error (State × Ipc.DrainResult) :=
  s.afterIpc (s.ipc.drainStep ep now) .peerClosed

/-- `ipc::reply_deleted` for a deleted reply capability with the object `caller` and the
badge `generation`: the call that it answers ended with `PeerClosed`, and no change for a
capability that is not live. -/
def State.replyDeleted (s : State) (caller : ObjectRef) (generation now : UInt64) :
    Except Error State :=
  (s.afterIpc (s.ipc.replyDeleted caller generation now) .peerClosed).map (·.1)

/-! ## The entries of the waits component -/

/-- The state after an entry of the waits component that leaves `w` and ends the wait or
the pause of thread slot `t` alone: the projection of its record in the IPC component. -/
def State.afterWaits (s : State) (w : Waits.State) (t : Nat) : State :=
  let s' := s.putWaits w
  s'.putIpc (s'.ipc.modifyWait t fun _ => w.ipcWait t)

/-- `waits::cancel` of the thread of slot `t`, whose process leaves Alive: its wait on a
notification, on its wait set or in a sleep ended without a result, or its pause cleared.
The thread is not made ready. -/
def State.cancel (s : State) (t : Nat) : Except Error State := do
  let w ← (s.waits.cancel (s.threadRef t)).mapError fun _ => .broken .waits
  pure (s.afterWaits w t)

/-- The state after an entry of the waits component that gives `r`, its state and the
thread to make ready, if any, by its slot. Here `none` says that the record of no thread
changed, so none is written into the IPC component. An end of a wait with `Revoked`, whose
thread is paused, or with `Cancelled`, whose thread never runs again, gives `none` as well
although a record changed: it takes `State.afterWaits`. -/
def State.afterCompletion (s : State)
    (r : Except Waits.WaitsError (Waits.State × Option ObjectRef)) :
    Except Error (State × Option Nat) := do
  match ← r.mapError fun _ => .broken .waits with
  | (w, none) => pure (s.putWaits w, none)
  | (w, some t) => do
    let s' ← (s.afterWaits w t.slot.toNat).wake t.slot.toNat
    pure (s', some t.slot.toNat)

/-- `waits::signal` of the notification `n` by the kernel with `bits`, and
`scheduler::enqueue` for the thread that it completes: one death notification (`Death
notifications`, The signals). -/
def State.signal (s : State) (n : ObjectRef) (bits : UInt64) : Except Error State :=
  (s.afterCompletion (s.waits.signal (.reference n) bits)).map (·.1)

/-- `waits::unpause` of the thread of slot `t` for the removed entry `e`, and
`scheduler::enqueue` when its pause named it. -/
def State.unpause (s : State) (t : Nat) (e : EntryRef) : Except Error State :=
  (s.afterCompletion (s.waits.unpause (s.threadRef t) e)).map (·.1)

/-- The calls of `waits::drain` until it gives none, at most `n`; a queue that does not
end within them is an error. -/
def State.drainFrom (s : State) (target : Waits.DrainTarget) : Nat → Except Error State
  | 0 => .error (.broken .waits)
  | n + 1 => do
    match ← s.afterCompletion (s.waits.drain target) with
    | (s', some _) => s'.drainFrom target n
    | (s', none) => pure s'

/-- `waits::drain` of an object until it gives none, each with `scheduler::enqueue` for
the thread whose wait it ends: at most one call for each thread, and the one that gives
none. -/
def State.drain (s : State) (target : Waits.DrainTarget) : Except Error State :=
  s.drainFrom target (s.table.capacity .thread + 1)

end Krepi.Spec.Lifecycle
