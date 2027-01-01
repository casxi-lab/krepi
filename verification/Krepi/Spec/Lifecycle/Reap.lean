module

public import Krepi.Spec.Lifecycle.Checks
public import Krepi.Spec.Ipc.State

/-!
# Lifecycle: the reap

The operation `reap` and the reap of a dead child by its dying owner in phase 7
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Reaping`; `Children`, Phase
7).

**The effect.** A reap releases the process slot and the thread slot of a dead process in
the object table, with the merge of its limits into its owner and the credit of one child
process, and the holdings of its thread in the budget ledger, to the thread of the owner;
unlinks the process from the chain of its owner; and clears the rows of the two slots. The
composed layers of the two components take one step each. The thread is the one that
`homes` gives, never another one with the same owner: the layer of the objects component
compares the owners alone, so it would take the thread of a sibling.

**The rows.** The contract has the reap clear the record of the process, its staging
record, the process of the thread and the saved context of the thread. It writes no record
of the IPC and the waits component, whose references then name an earlier generation of
the slot and read as those of a new thread. This specification has no such reading, so it
writes the rows of these two components as those of a new thread, and those of the VM
component as those of a slot without a process. One value stays: a thread slot that
retires keeps its generation, so the references to the reaped thread still name it, and
the generation of its replies stays with them, above every badge that a reply capability
to it bears.

**The requeue.** The operation first charges the current dispatch, when that runs on the
context of the thread of the owner, whose holdings the release changes. In phase 7 the
thread of the owner has been removed and its loans withdrawn, so no dispatch runs on its
context and there is no requeue.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef)

/-! ## The chain of the owner -/

/-- The unlinking of process slot `i` from the chain of the children of process slot
`owner`: its neighbours linked to each other, and at an end of the chain the end of the
owner moved to the neighbour that remains. -/
def State.unlink (s : State) (i owner : Nat) : State :=
  let r := s.recordAt i
  let s := match r.previousSibling with
    | some j => s.modifyRecord j ({ · with nextSibling := r.nextSibling })
    | none => s.modifyRecord owner ({ · with firstChild := r.nextSibling })
  match r.nextSibling with
  | some j => s.modifyRecord j ({ · with previousSibling := r.previousSibling })
  | none => s.modifyRecord owner ({ · with lastChild := r.previousSibling })

/-! ## The rows of the two slots -/

/-- The IPC fields of thread slot `t` after the release of the thread `thread`: those of a
new thread, with the generation of the replies kept in a slot that has retired, which
still bears the generation of `thread`. -/
def State.releasedThread (s : State) (t : Nat) (thread : ObjectRef) : Ipc.ThreadSlot :=
  if s.threadRef t == thread then
    { Ipc.ThreadSlot.fresh with
      reply := { Ipc.ReplyRecord.fresh with generation := (s.ipc.replyAt t).generation } }
  else .fresh

/-- The state with the rows of process slot `i` and of thread slot `t` cleared, after the
release of the two slots, of which the second held `thread`. -/
def State.clearRows (s : State) (i t : Nat) (thread : ObjectRef) : State :=
  { s with
    processes := s.processes.set i .cleared
    staged := s.staged.set i false
    spaces := s.spaces.set i .empty
    homes := s.homes.set t none
    threads := s.threads.set t (s.releasedThread t thread)
    waiting := s.waiting.set t .fresh }

/-! ## The reap -/

/-- The reap of the dead process of slot `i` at the time `now`, by the process of slot
`owner`, which owns it, without a check: the steps of the composed layers of the objects
component, with the credit in the ordinary class, and of the budget ledger, the unlinking,
and the rows cleared. It is the whole of the reap of phase 7. -/
def State.release (s : State) (i owner : Nat) (now : UInt64) : Except Error State := do
  let t ← s.thread (s.processRef i)
  let thread := s.threadRef t
  let s1 ← s.objectStep (.reap (s.processRef i) thread .ordinary false)
  let l ← (s.ledger.reap thread now).mapError fun _ => .broken .budgetLedger
  pure (({ s1 with ledger := l }.unlink i owner).clearRows i t thread)

/-- `scheduler::requeue` of the current thread at the time `now`, when its dispatch runs
on the context of the thread of the process `owner`: the charge of the dispatch up to
`now`, before the release that changes the holdings of that thread. -/
def State.requeueOwner (s : State) (owner : ObjectRef) (now : UInt64) : Except Error State := do
  let o ← s.thread owner
  match s.dispatch with
  | some d =>
    if d.owner == s.threadRef o then
      (s.ipc.requeue d.thread now).map s.putIpc |>.mapError fun _ => .broken .ipc
    else pure s
  | none => pure s

/-- `lifecycle::reap(caller, process, now)`: it looks up `process` for the kind process
with CONTROL (the errors of the lookup), and checks that the process of the caller is the
owner of the target (`NotOwner`), whatever its state, and that the target is dead
(`InvalidState`); then, in one write set, the requeue and the reap. An injected fault
gives `InjectedFault` where it would succeed. -/
def State.reap (s : State) (caller : Ipc.Party) (process now : UInt64) (armed : Bool) :
    Except Error State := do
  let target ← s.lookup caller.process process .reap
  let i := target.slot.toNat
  if s.ownerAt .process i ≠ some (.process caller.process) then throw .notOwner
  if (s.recordAt i).state ≠ .dead then throw .invalidState
  let s1 ← s.requeueOwner caller.process now
  let s2 ← s1.release i caller.process.slot.toNat now
  inject armed
  pure s2

end Krepi.Spec.Lifecycle
