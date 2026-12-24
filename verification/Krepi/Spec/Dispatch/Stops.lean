module

public import Krepi.Spec.BudgetLedger.Composed

/-!
# Dispatch: the stops of a scheduler dispatch and the budget ledger

The part of a transition that decides whether the current thread keeps its
scheduler dispatch, with the charge of a dispatch that stops: the stops
`preempt`, `yield_now` and `block`, which the composer calls, and step 1 of
`compose_return` up to `choose`. The rules are those of `The return` and
`Operations` of the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`) and of `Stops`,
`Preemption` and `Errors` of the scheduler contract
(`docs/domains/scheduling/scheduler/contract.md`):

- a stop charges the interval from the start of the dispatch to `now` to the
  owner of the context that the dispatch had at its start, with
  `ledger::charge`, whatever its reason and however short the interval;
- after every stop the CPU has no dispatch and the reschedule flag is clear;
- each stop needs a dispatch, and `preempt` one whose deadline is not later
  than `now`, or the reschedule flag (`InvalidState`); a refused stop changes
  nothing;
- at a return, a dispatch that has reached its deadline, or whose flag is
  set, is stopped with `preempt`; any other dispatch continues with its
  start, its deadline and its context, and is not charged.

The charge is the transition `account` of the composed layer of the
budget-ledger component (`Krepi.Spec.BudgetLedger.Composed`), on the state
of that layer; the specification of that component is imported and not
changed. `choose` is a step of the environment here: the thread, the owner
of its context and the deadline that it gives are any values, and it
charges nothing.

This is a model, not a function of the module: `dispatch::entry` and
`dispatch::compose_return` compose the entries of other components and are
open obligations of the contract, so no target has this model for a root and
no code refines it. The run queues, the time slices, the readiness of
threads and the timer are not in it. The other charges of a dispatch are not
here: the specification of the IPC component states those of `requeue` and of
the block of a `call` and of a `receive`, and the stop by `remove` belongs to
the lifecycle component.
-/

@[expose] public section

namespace Krepi.Spec.Dispatch

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.BudgetLedger (Composed StepError)

/-! ## The state of a CPU -/

/-- A scheduler dispatch: the thread that runs; the owner of the context that
the thread had at the start, to which the interval is charged; the start,
which `requeue` moves to the time of its own charge; and the deadline. -/
structure SchedulerDispatch where
  thread : ObjectRef
  owner : ObjectRef
  start : UInt64
  deadline : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The state of the model for one CPU: the state of the composed layer of the
budget ledger, the scheduler dispatch of the CPU, none on an idle CPU, and
the reschedule flag. -/
structure Cpu where
  ledger : Composed
  current : Option SchedulerDispatch
  reschedule : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An error of a stop or of `choose`: `InvalidState` of the scheduler, or the
error of the charge. -/
inductive StopError where
  | invalidState
  | ledger (e : StepError)
  deriving DecidableEq, Repr, Inhabited

/-! ## The stops -/

/-- The end of the dispatch `d` at `now`, which every stop makes: its interval
charged by one step `account` of the composed layer, no dispatch left and
the flag clear. -/
def Cpu.endDispatch (c : Cpu) (d : SchedulerDispatch) (now : UInt64) : Except StopError Cpu :=
  match c.ledger.account (.charge d.thread d.owner d.start now) with
  | .ok l => .ok ⟨l, none, false⟩
  | .error e => .error (.ledger e)

/-- Whether the dispatch `d` is to stop at `now`: its deadline is not later
than `now`, or the reschedule flag is set. -/
def Cpu.mustStop (c : Cpu) (d : SchedulerDispatch) (now : UInt64) : Bool :=
  d.deadline ≤ now || c.reschedule

/-- `scheduler::preempt(now)`: the stop of a dispatch that has reached its
deadline or whose flag is set. -/
def Cpu.preempt (c : Cpu) (now : UInt64) : Except StopError Cpu :=
  match c.current with
  | none => .error .invalidState
  | some d => if c.mustStop d now then c.endDispatch d now else .error .invalidState

/-- `scheduler::yield_now(now)`, the operation `yield`: the stop of the
dispatch at the request of its thread. -/
def Cpu.yieldNow (c : Cpu) (now : UInt64) : Except StopError Cpu :=
  match c.current with
  | none => .error .invalidState
  | some d => c.endDispatch d now

/-- `scheduler::block(now)`: the stop of the dispatch of a thread that blocks,
in a wait on a notification, a sleep or a wait on a wait set. The effects of
`yield_now` and `block` differ only in the scheduling state of the thread,
which is not in this model. -/
def Cpu.block (c : Cpu) (now : UInt64) : Except StopError Cpu :=
  match c.current with
  | none => .error .invalidState
  | some d => c.endDispatch d now

/-- The three stops that the dispatch composes. -/
inductive Stop where
  | preempt
  | yieldNow
  | block
  deriving DecidableEq, Repr, Inhabited

/-- The stop `k` at `now`. -/
def Cpu.stop (c : Cpu) (k : Stop) (now : UInt64) : Except StopError Cpu :=
  match k with
  | .preempt => c.preempt now
  | .yieldNow => c.yieldNow now
  | .block => c.block now

/-! ## The return -/

/-- Step 1 of `compose_return(root, cpu, now)` up to `choose`: a dispatch that
is to stop is stopped with `preempt`; any other continues, and nothing
changes; with no dispatch nothing changes either, and the composer calls
`choose`. -/
def Cpu.stopOrContinue (c : Cpu) (now : UInt64) : Except StopError Cpu :=
  match c.current with
  | none => .ok c
  | some d => if c.mustStop d now then c.preempt now else .ok c

/-- `scheduler::choose` as a step of the environment: on a CPU with no
dispatch, the dispatch of `thread` from `now` on the context of `owner` with
the deadline `deadline`, any values; `InvalidState` while a dispatch
runs. -/
def Cpu.choose (c : Cpu) (thread owner : ObjectRef) (deadline now : UInt64) :
    Except StopError Cpu :=
  match c.current with
  | none => .ok { c with current := some ⟨thread, owner, now, deadline⟩ }
  | some _ => .error .invalidState

end Krepi.Spec.Dispatch
