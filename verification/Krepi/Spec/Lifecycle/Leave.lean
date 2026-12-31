module

public import Krepi.Spec.Lifecycle.Checks
public import Krepi.Spec.Lifecycle.Sync

/-!
# Lifecycle: leaving Alive

Phase 0 of a destruction, the death notifications that follow it, and the two entries that
make nothing more, `exit` and `fault`
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `States and exit reasons`,
`Exit`, `Faults`, `Kill`, `Destruction`, phase 0, and `Death notifications`).

Phase 0 is one transaction: it ends the wait of the thread of the process as its state
asks, removes the thread from scheduling and writes the record. The thread is the one that
`homes` gives. A call or a receive ends through the IPC component, which withdraws the
loans of a delivered call and charges a dispatch that runs on them; every other wait, and
a pause, through the waits component; neither makes the thread ready. The removal is
`scheduler::block` of the IPC specification, which stands for the scheduler: it charges
the dispatch of the current thread and leaves the CPU without one, and it only blocks
another thread. That a removed thread is not made ready again is checked where a thread is
made ready (`Krepi.Spec.Lifecycle.Sync`).

The death notifications come after the write-back, one transaction for each registration
that the transaction took, in the order of the positions. A registration whose
notification is no longer live gives none. An injected fault takes the place of a call
that would succeed, so it leaves the state unchanged and no notification signalled.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef)

/-! ## Phase 0 -/

/-- The end of what the thread of slot `t` waits for (`Kill`, The thread of the target):
`ipc::settle` with `Cancelled` for a call or a receive, and `waits::cancel` for every
other wait and for a pause, which changes nothing for a thread that has neither. -/
def State.endWait (s : State) (t : Nat) (now : UInt64) : Except Error State :=
  match (s.waits.waitAt t).kind with
  | .call | .receive => s.settle t now
  | .none | .notification | .waitSet | .sleep => s.cancel t

/-- `scheduler::remove` of the thread of slot `t` at the time `now`: for the current
thread, the charge and the end of its dispatch; and the thread is not ready. -/
def State.remove (s : State) (t : Nat) (now : UInt64) : Except Error State :=
  match s.ipc.block t now with
  | .ok i => .ok (s.putIpc i)
  | .error _ => .error (.broken .scheduler)

/-- The record of a process that leaves Alive for `cause`: Dying, with the reason, the
code and the fault record of the cause, without a registration, and with the progress at
phase 1. -/
def Record.leave (r : Record) (cause : Cause) : Record :=
  { r with
    state := .dying
    reason := some cause.reason
    code := cause.code
    fault := cause.record
    watches := noWatches
    progress := some .devices }

/-- The transaction of phase 0 for the process of slot `i`, whose thread is that of slot
`t`: the end of the wait of the thread, its removal, and the record. -/
def State.phase0 (s : State) (i t : Nat) (cause : Cause) (now : UInt64) : Except Error State := do
  let s1 ← s.endWait t now
  let s2 ← s1.remove t now
  pure (s2.modifyRecord i (·.leave cause))

/-! ## The death notifications -/

/-- Whether `n` is the live reference of a notification. -/
def State.liveNotification (s : State) (n : ObjectRef) : Bool :=
  Waits.isOk (s.table.resolve n .notification)

/-- The death notification of one position of the registrations (`Death notifications`,
The signals): the signal of its notification with its bits, and nothing for a position
without a registration or whose notification is no longer live. -/
def State.notifyOne (s : State) (w : Option Registration) : Except Error State :=
  match w with
  | some r => if s.liveNotification r.notification then s.signal r.notification r.bits else .ok s
  | none => .ok s

/-- The death notifications of the registrations `taken`, in the order of the
positions. -/
def State.notify (s : State) (taken : List (Option Registration)) : Except Error State :=
  taken.foldlM State.notifyOne s

/-- The process of slot `i` leaves Alive for `cause`: phase 0, then the death
notifications of the registrations that it cleared. An injected fault gives
`InjectedFault` where both would succeed. -/
def State.leave (s : State) (i : Nat) (cause : Cause) (now : UInt64) (armed : Bool) :
    Except Error State := do
  let t ← s.thread (s.processRef i)
  let s1 ← s.phase0 i t cause now
  let s2 ← s1.notify (s.recordAt i).watches
  inject armed
  pure s2

/-- The process of slot `i` leaves Alive by a kill or by the destruction of its owner, and
what the step gives: that the calling thread does not return when it is the thread of that
process, and otherwise `Again` (`Kill`; `Children`, The caller). -/
def State.killed (s : State) (i : Nat) (now : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  let t ← s.thread (s.processRef i)
  let s' ← s.leave i .kill now armed
  pure (s', if s.isCurrent t then .noReturn else .again)

/-! ## `exit` and `fault` -/

/-- The end of the process `p` by its own thread, for `cause`: the halt for the root,
without a change (`The root`); the process leaves Alive when it is alive; and no change
otherwise. In the last two cases the thread does not return. -/
def State.endSelf (s : State) (p : ObjectRef) (cause : Cause) (now : UInt64) (armed : Bool) :
    Except Error (State × Step) :=
  if s.isRoot p then .ok (s, .halt)
  else if s.alive p then (s.leave p.slot.toNat cause now armed).map (·, .noReturn)
  else .ok (s, .noReturn)

/-- `lifecycle::exit(caller, code, now)`: it checks that `code` is at most `EXIT_CODE_MAX`
(`InvalidExitCode`), and then ends the process of the caller with the reason Exited and
the code (`Exit`). -/
def State.exit (s : State) (caller : Ipc.Party) (code now : UInt64) (armed : Bool) :
    Except Error (State × Step) :=
  if EXIT_CODE_MAX < code.toNat then .error .invalidExitCode
  else s.endSelf caller.process (.exit code.toUInt32) now armed

/-- `lifecycle::fault(process, record, now)`: it ends the process of the current thread
with the reason Faulted and its fault record (`Faults`). It checks nothing: of a reference
that is not live or of a process that is not alive it changes nothing. -/
def State.fault (s : State) (process : ObjectRef) (record : FaultRecord) (now : UInt64)
    (armed : Bool) : Except Error (State × Step) :=
  s.endSelf process (.fault record) now armed

end Krepi.Spec.Lifecycle
