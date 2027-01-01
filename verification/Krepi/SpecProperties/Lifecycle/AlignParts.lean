module

public import Krepi.SpecProperties.Lifecycle.Invariants
public import Krepi.SpecProperties.Lifecycle.Parts

/-!
# Lifecycle: the alignment of the views

The state of this component holds each field once, and the views `State.ipc`, `State.waits` and
`State.vm` hand it to the functions of three other components, whose results are written back
without the fields that they are said not to change (`Krepi.Spec.Lifecycle.State`). Two statements
close what these views leave open (`docs/domains/objects-capabilities/lifecycle/contract.md`, `State
fields`):

- `HomesMatchPools`: `homes`, the process of each thread, matches the thread pool of the object
  table and that of the budget ledger, the two that a creation and a reap change together, and gives
  each process one thread, as the IPC component asks of the processes of its threads; and a reap, by
  the entry or in phase 7, takes its thread out of all three;
- `PartsKeepCaps`: the functions of the IPC and waits components that this one calls leave the state
  of the capabilities component as it was, which is why `State.putIpc` and `State.putWaits` drop it;
  those of the VM component leave the state of the objects component, but the return of a frame,
  which is one credit of one page.
-/

@[expose] public section

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)

/-! ## The processes of the threads -/

/-- Whether thread slot `t` holds a thread in the object table, in the ledger and in `homes`, or in
none of them, with one reference in both tables. -/
def slotAgrees (s : State) (t : Nat) : Prop :=
  s.ledger.allocatedAt t = s.occupied .thread t ∧
    BudgetLedger.threadRef s.ledger.state.table t = s.threadRef t ∧
    (s.homeAt t).isSome = s.occupied .thread t

/-- **The homes match the thread pools** (`Terms`, Process and thread; `Reaping`).

- In every state that keeps the invariants each thread slot agrees (`slotAgrees`), and the
  capacities of the two pools are equal; each thread is that of a live process, every live process
  is that of one thread; and the threads have distinct processes in the sense of the IPC component
  (`HomesDistinct`).
- After a successful `reap`, and after a step of phase 7 that reaps a dead child, the slot of the
  thread of the process that is gone holds no thread in either pool and in `homes`, and every slot
  agrees. -/
def HomesMatchPools : Prop :=
  (∀ s : State, s.Holds →
    (∀ t < s.table.capacity .thread, slotAgrees s t ∧ ∀ p ∈ s.homeAt t, s.live p = true) ∧
      s.ledger.state.table.capacity .thread = s.table.capacity .thread ∧
      (∀ p : ObjectRef, s.live p = true → ∃ t < s.table.capacity .thread, s.homeAt t = some p ∧
        ∀ u < s.table.capacity .thread, s.homeAt u = some p → u = t) ∧
      s.ipc.HomesDistinct s.homeAt) ∧
  ∀ (s s' : State) (i t : Nat), s.Holds → State.StepBy .reap s s' ∨ State.StepBy .destroyStep s s' →
    s.occupied .process i = true → s'.occupied .process i = false →
      s.threadOf (s.processRef i) = some t →
        (s'.occupied .thread t = false ∧ s'.ledger.allocatedAt t = false ∧ s'.homeAt t = none) ∧
          ∀ u < s'.table.capacity .thread, slotAgrees s' u

/-! ## The functions of the parts -/

/-- **The parts keep the capabilities** (`State fields`).

- `ipc::settle`, `ipc::drain_step`, `ipc::reply_deleted` and the entries of the scheduler that this
  component calls on the IPC view, when they succeed, leave the state of the capabilities component
  as it was.
- So do `waits::complete`, `cancel`, `signal`, `drain` and `unpause`, and they leave the bounds of
  the window of a saved context.
- `vm::revoke_step` and the reset of the tables of a process leave the state of the objects
  component; and `vm::acknowledge` of a zero plan of a revocation is the step that credits one page,
  of the item that counts the frame. -/
def PartsKeepCaps : Prop :=
  (∀ i i' : Ipc.State,
    (∀ t o now r, i.settle t o now = .ok (i', r) → i'.caps = i.caps) ∧
      (∀ endpoint now r, i.drainStep endpoint now = .ok (i', r) → i'.caps = i.caps) ∧
      (∀ caller generation now r, i.replyDeleted caller generation now = .ok (i', r) →
        i'.caps = i.caps) ∧
      (∀ t now, i.block t now = .ok i' → i'.caps = i.caps) ∧
      (∀ t now, i.requeue t now = .ok i' → i'.caps = i.caps) ∧
      ∀ t, (i.enqueue t).caps = i.caps) ∧
  (∀ w w' : Waits.State,
    (∀ t g o r, w.complete t g o = .ok (w', r) → w'.caps = w.caps ∧ w'.bounds = w.bounds) ∧
      (∀ t, w.cancel t = .ok w' → w'.caps = w.caps ∧ w'.bounds = w.bounds) ∧
      (∀ target bits r, w.signal target bits = .ok (w', r) →
        w'.caps = w.caps ∧ w'.bounds = w.bounds) ∧
      (∀ target r, w.drain target = .ok (w', r) → w'.caps = w.caps ∧ w'.bounds = w.bounds) ∧
      ∀ t e r, w.unpause t e = .ok (w', r) → w'.caps = w.caps ∧ w'.bounds = w.bounds) ∧
  ∀ (v v' : Vm.State) (p : ObjectRef),
    (∀ step, v.revokeStep p = .ok (v', step) → v'.kernel = v.kernel) ∧
      (v.other (.reset p) = some v' → v'.kernel = v.kernel) ∧
      ∀ frame left step, (v.spaceAt p.slot.toNat).head.cursor = some (.revoke frame left) →
        v.kernel.booted = true → v.acknowledge p = .ok (v', step) →
          ∃ kind, v.pool.kindOf p.slot.toNat frame = some kind ∧
            v.kernel.apply (.count p (match kind with
              | .loaded => .loadedPages
              | .committed => .committedPages) 1 .credit false) = some (.ok v'.kernel)

end Krepi.SpecProperties.Lifecycle
