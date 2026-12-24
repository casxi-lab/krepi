module

public import Krepi.Spec.Dispatch.Stops

/-!
# Dispatch: the alignment of the stops with the budget ledger

The specification of the budget ledger leaves to the components that compose its
entries the alignment of their transactions with its composed layer
(`Krepi.Spec.BudgetLedger.Composed`): each projects to a finite sequence of its
transitions. Three propositions, which theorems below `Krepi.Proofs.Dispatch`
prove, state it for the stops of a scheduler dispatch that the dispatch composes
(`Krepi.Spec.Dispatch.Stops`), whose state holds a state of that layer:

1. `StopProjects`: a stop is exactly one step `account`, the charge of its
   dispatch, from any reachable state of the layer;
2. `ContinueProjects`: a dispatch that continues, a stop that is refused and
   `choose` make no step;
3. `StopReachable`: after each of them the ledger is a reachable state of the
   layer again.

They are statements about a model that no code refines, and count neither among
the obligations of the target nor among the cross-cutting properties.
-/

@[expose] public section

namespace Krepi.SpecProperties.Dispatch

open Krepi.Spec.Dispatch
open Krepi.Spec.BudgetLedger (Composed)
open Krepi.Spec.Objects (ObjectRef)

/-- Whether `preempt` may stop the dispatch `d` of the CPU `c` at `now`: its
deadline is not later than `now`, or the reschedule flag is set. -/
def Due (c : Cpu) (d : SchedulerDispatch) (now : UInt64) : Prop :=
  d.deadline ≤ now ∨ c.reschedule = true

/-- **Each stop is one charge.** On a CPU that runs the dispatch `d`, with a
reachable ledger, a stop at `now`, `preempt` only when the dispatch is due,
succeeds exactly when the layer takes the step `account` with the charge of the
thread of `d` on the owner of its context from its start to `now`. The state
after it holds the ledger after that one step, no dispatch and a clear flag.
When the ledger refuses the charge, the stop gives that error. A return stops a
dispatch that is due as `preempt` does. A ledger that is not reachable could
accept the charge while the layer admits no step, before the boot of the
root. -/
def StopProjects : Prop :=
  ∀ (c : Cpu) (d : SchedulerDispatch) (now : UInt64), Composed.Reachable c.ledger →
    c.current = some d →
      (∀ k : Stop, (k = .preempt → Due c d now) →
        (∀ c' : Cpu, c.stop k now = .ok c' ↔
            c.ledger.apply (.account (.charge d.thread d.owner d.start now)) =
              some (.ok c'.ledger) ∧ c'.current = none ∧ c'.reschedule = false) ∧
          ∀ e, c.ledger.account (.charge d.thread d.owner d.start now) = .error e →
            c.stop k now = .error (.ledger e)) ∧
        (Due c d now → c.stopOrContinue now = c.stop .preempt now)

/-- **Nothing is charged without a stop.** On any CPU: a return with no dispatch, or
with one that is not due, changes nothing, the start of the dispatch included; a
stop without a dispatch, and `preempt` of one that is not due, give `InvalidState`
and no state; and `choose` starts the dispatch that it is given at `now` on an idle
CPU, and leaves the ledger and the flag, and is refused while a dispatch runs. -/
def ContinueProjects : Prop :=
  ∀ (c : Cpu) (now : UInt64),
    (c.current = none → c.stopOrContinue now = .ok c ∧
        ∀ k : Stop, c.stop k now = .error .invalidState) ∧
      (∀ d, c.current = some d → ¬ Due c d now →
        c.stopOrContinue now = .ok c ∧ c.stop .preempt now = .error .invalidState) ∧
      ∀ thread owner deadline,
        (c.current = none → c.choose thread owner deadline now =
            .ok ⟨c.ledger, some ⟨thread, owner, now, deadline⟩, c.reschedule⟩) ∧
          (c.current ≠ none → c.choose thread owner deadline now = .error .invalidState)

/-- **The ledger stays reachable.** From a CPU whose ledger is a reachable state of
the composed layer, a stop, a return and `choose` that succeed leave one whose
ledger is reachable, so the invariants that hold on every reachable state of the
layer hold after them. -/
def StopReachable : Prop :=
  ∀ (c : Cpu) (now : UInt64), Composed.Reachable c.ledger →
    (∀ (k : Stop) (c' : Cpu), c.stop k now = .ok c' → Composed.Reachable c'.ledger) ∧
      (∀ c' : Cpu, c.stopOrContinue now = .ok c' → Composed.Reachable c'.ledger) ∧
      ∀ (thread owner : ObjectRef) (deadline : UInt64) (c' : Cpu),
        c.choose thread owner deadline now = .ok c' → Composed.Reachable c'.ledger

end Krepi.SpecProperties.Dispatch
