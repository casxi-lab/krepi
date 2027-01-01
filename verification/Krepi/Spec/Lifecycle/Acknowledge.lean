module

public import Krepi.Spec.Lifecycle.Checks
public import Krepi.Spec.Vm.Acknowledge
public import Krepi.Spec.Vm.Composed

/-!
# Lifecycle: the acknowledgement of a plan

The entry `acknowledge` (`docs/domains/objects-capabilities/lifecycle/contract.md`,
`Destruction`, Acknowledgement). It takes the target of the kill and finds the working
process by the same descent as the step that gave the plan, which no transition separates
from it. The plan in flight is that of the sub-step in the progress of the working
process, and its execution shows in the state here:

- the release plan of 6a changes no field of the state: the TLB entries of the ASID are
  not in it;
- the reset plan of 6b empties the lower tables of the process, which is the step `reset`
  of the composed layer of the VM component. That layer takes the plan as executed, so the
  step is here and not with the step of 6b that gives the plan;
- a zero plan of 6c returns its frame to the pool, by `vm::acknowledge` of the working
  process, which gives the next zero plan or the end of the step.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef)

/-- `vm::acknowledge` of the process of slot `i`: the state after the frame of the plan is
free, and the next zero plan or `Again`. -/
def State.acknowledgeFrame (s : State) (i : Nat) : Except Error (State × Step) :=
  match s.vm.acknowledge (s.processRef i) with
  | .ok (v, .plan (.zero frame)) => .ok (s.putVm v, .plan (.zero frame))
  | .ok (v, .again) => .ok (s.putVm v, .again)
  | .ok (_, .plan (.unmap _)) | .ok (_, .plan (.map _ _ _)) | .ok (_, .done) | .error _ =>
    .error (.broken .vm)

/-- `lifecycle::acknowledge(target)`: it checks the target (`WrongPool`,
`StaleReference`), that it is dying, and that a plan of the working process below it is in
flight (`InvalidState`), and gives the next step: after the release plan of 6a and after
the reset plan of 6b, `Again`, with the next sub-step in the progress, and after a zero
plan of 6c what `vm::acknowledge` gives. It has no fault-injection point, since it follows
a plan that has been executed. -/
def State.acknowledge (s : State) (target : ObjectRef) : Except Error (State × Step) := do
  let i := (← s.descend (← s.dying target)).process
  if !s.inFlight i then throw .invalidState
  match (s.recordAt i).progress with
  | some (.asid _) => pure (s.setProgress i (.tables false), .again)
  | some (.tables _) =>
    match s.vm.other (.reset (s.processRef i)) with
    | some v => pure ((s.putVm v).setProgress i .frames, .again)
    | none => throw (.broken .vm)
  | some .frames => s.acknowledgeFrame i
  | none | some .devices | some (.endpoints _) | some (.bindings _) | some (.notifications _)
  | some (.table _) | some .release | some .children => throw .invalidState

end Krepi.Spec.Lifecycle
