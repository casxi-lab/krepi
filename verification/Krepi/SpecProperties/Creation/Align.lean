module

public import Krepi.SpecProperties.Creation.Errors

/-!
# Creation: the alignment with the composed layers of two components

The transactions of the component, projected to the composed layer of the objects
component (`Krepi.Spec.Objects.Kernel`), to the layer of the first capabilities of this
component (`Krepi.Spec.Creation.FirstCaps`), which holds the tables and the counts beside
the state of the former, and to the composed layer of the budget-ledger component
(`Krepi.Spec.BudgetLedger.Composed`)
(`docs/domains/objects-capabilities/creation/contract.md`, `Quotas and admission`; the
contracts of the two components, `Metadata quotas` and `Admission and release`). The
projection of a state is its state of that layer, a field of the state of this
component. Each statement is about a call that succeeds, and gives its projection as the
exact sequence of steps with their arguments; a call that is refused gives no state:

- on the objects side, the creation of an endpoint and of a notification are one step
  `create` each, the commit one step `spawn` and the boot one step `bootRoot`, with the
  number of the first and initial capabilities that the transaction installs; every other
  entry is no step;
- in the layer of the first capabilities each of these four is one step of its own kind,
  with the arguments of the call and of what is staged;
- on the side of the ledger, the commit is a step `account`, the charge of the dispatch up
  to `now`, when the creator's thread owns the context of the dispatch, and then one step
  `spawn`; the boot is one step `bootRoot`, and every other entry no step.

So what the two components state of the reachable states of their layers, the
conservation of usages, limits and holdings among it, holds of the states that this
component reaches; and what the layer of the first capabilities states of a step from a
state that keeps its invariants holds of each of the four from every such state, whether
the nine entries reach it or not.
-/

@[expose] public section

namespace Krepi.SpecProperties.Creation

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.BudgetLedger (Action)
open Krepi.Spec.Objects (ObjectRef)

/-! ## The layer of the objects component and that of the first capabilities -/

/-- **A new endpoint is one creation.** `create_endpoint` projects to the step `create` of an
endpoint by its caller, in the ordinary class; with the tables and the counts it is the step of the
layer of the first capabilities that installs the first capability into `slot`. -/
def CreateEndpointProjects : Prop :=
  ∀ (s s' : State) (caller : ObjectRef) (create thread slot h : UInt64),
    FirstCaps.Holds s.core.caps → s.Holds →
      s.createEndpoint caller create thread slot false = .ok (s', h) →
        s.core.caps.kernel.apply (.create caller .endpoint .ordinary false) =
            some (.ok s'.core.caps.kernel) ∧
          FirstCaps.apply s.core.caps (.createEndpoint caller slot) = some (.ok s'.core.caps)

/-- **A new notification is one creation.** `create_notification` projects to the step `create` of
a notification by its caller, in the ordinary class; with the tables and the counts it is the step
of the layer of the first capabilities that installs the first capability into `slot`. -/
def CreateNotificationProjects : Prop :=
  ∀ (s s' : State) (caller : ObjectRef) (create slot h : UInt64),
    FirstCaps.Holds s.core.caps → s.Holds →
      s.createNotification caller create slot false = .ok (s', h) →
        s.core.caps.kernel.apply (.create caller .notification .ordinary false) =
            some (.ok s'.core.caps.kernel) ∧
          FirstCaps.apply s.core.caps (.createNotification caller slot) = some (.ok s'.core.caps)

/-- The private pages of what is staged: those of its RW segments and of the initial stack. -/
def privatePages (s : State) (t : Staged) : Nat :=
  Loader.privatePagesOf t.plan.segments + s.limits.imageStackPages.toNat

/-- **A commit is one spawn.** `spawn_commit` projects to the step `spawn` by the creator, with the
staged shares, the private pages of the image and the number of the initial capabilities of the
child: one for each mask that is not 0, and one for each grant; and with the tables and the counts
it is the commit of the layer of the first capabilities, with the slots, the masks, the shares, the
private pages and the grants that are staged. -/
def SpawnCommitProjects : Prop :=
  ∀ (s s' : State) (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments)
    (now : UInt64) (step : Step), FirstCaps.Holds s.core.caps → s.Holds →
      s.spawnCommit decode creator thread a now false = .ok (s', step) →
        (stagedBy s creator).bind (fun t =>
            let given := (if t.request.processMask = 0 then 0 else 1) +
              (if t.request.threadMask = 0 then 0 else 1) + t.grants.length
            s.core.caps.kernel.apply (.spawn creator t.request.shares
              (UInt64.ofNat (privatePages s t)) (UInt64.ofNat given) false)) =
            some (.ok s'.core.caps.kernel) ∧
          (stagedBy s creator).bind (fun t =>
            let r := t.request
            FirstCaps.apply s.core.caps (.spawnCommit creator ⟨r.processSlot, r.threadSlot,
              r.processMask, r.threadMask, r.shares, UInt64.ofNat (privatePages s t), t.grants⟩)) =
            some (.ok s'.core.caps)

/-- **The boot of the root is one step.** `boot_root` projects to the step `bootRoot` with the
limit of committed pages of the call, that of private pages of the loading part, the private pages
of the plan of the root, which are within that limit, and two capabilities; and with the tables and
the counts to the boot of the layer of the first capabilities, with the same three amounts. -/
def BootRootProjects : Prop :=
  ∀ (s s' : State) (committed : UInt64) (plan : RootPlan) (now : UInt64) (step : Step),
    FirstCaps.Holds s.core.caps → s.Holds →
      s.bootRoot committed plan now false = .ok (s', step) →
        rootPages plan ≤ s.limits.rootPrivatePages.toNat ∧
          s.core.caps.kernel.apply (.bootRoot committed s.limits.rootPrivatePages.toUInt64
            (UInt64.ofNat (rootPages plan)) 2 false) = some (.ok s'.core.caps.kernel) ∧
          FirstCaps.apply s.core.caps (.bootRoot committed s.limits.rootPrivatePages.toUInt64
            (UInt64.ofNat (rootPages plan))) = some (.ok s'.core.caps)

/-- **The other entries are no step.** The staging operations and `acknowledge` leave the state of
the objects component as it was: a staged creation occupies no slot and charges nothing. -/
def OthersProject : Prop :=
  ∀ e ∈ [EntryPoint.spawnBegin, .spawnSegment, .spawnGrant, .spawnAbort, .acknowledge],
    ∀ s s' : State, StepBy e s s' → s'.core.caps.kernel = s.core.caps.kernel

/-! ## The layer of the budget-ledger component -/

/-- The state of the ledger after steps, none when one is not enabled or fails. -/
def ledgerAfter (l : BudgetLedger.Composed) :
    List Action → Option BudgetLedger.Composed
  | [] => some l
  | a :: as => match l.apply a with
    | some (.ok l') => ledgerAfter l' as
    | _ => none

/-- **A commit is at most one charge and one spawn.** When the thread of the creator owns the
context of the dispatch, the first step is the charge of the current thread to that owner from the
start of the dispatch to `now`, and the dispatch continues from `now`; the last step is the spawn by
the thread of the creator of a thread in the lowest free slot of the ordinary range, owned by the
creator, with the class, the amounts and the ceiling of the call. -/
def SpawnCommitProjectsLedger : Prop :=
  ∀ (s s' : State) (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments)
    (now : UInt64) (step : Step), FirstCaps.Holds s.core.caps → s.Holds →
      s.core.CreatorRuns creator thread →
        s.spawnCommit decode creator thread a now false = .ok (s', step) →
          let owned := s.core.dispatch.filter (·.owner == thread)
          let spawn := do
            let slot ← (s.core.table.choose (s.core.table.number .thread) .ordinary).toOption
            let cls ← decode (UInt64.ofNat (a.classAndCeiling.toNat % 256))
            let ceiling ← decode (UInt64.ofNat (a.classAndCeiling.toNat / 256))
            pure (Action.spawn thread slot (.process creator) cls a.amounts ceiling now)
          let charge := owned.map fun d => Action.account (.charge d.thread d.owner d.since now)
          spawn.bind (fun x => ledgerAfter s.core.ledger (charge.toList ++ [x])) =
            some s'.core.ledger ∧
          s'.core.dispatch = if owned.isSome then owned.map ({ · with since := now })
            else s.core.dispatch

/-- **The boot of the root is one step of the ledger.** `boot_root` projects to the step `bootRoot`
of the thread slot that an allocation in the control class takes, at `now`. -/
def BootRootProjectsLedger : Prop :=
  ∀ (s s' : State) (committed : UInt64) (plan : RootPlan) (now : UInt64) (step : Step),
    FirstCaps.Holds s.core.caps → s.Holds →
      s.bootRoot committed plan now false = .ok (s', step) →
        (s.core.table.choose (s.core.table.number .thread) .control).toOption.bind
            (fun slot => ledgerAfter s.core.ledger [.bootRoot slot now]) = some s'.core.ledger ∧
          s'.core.dispatch = s.core.dispatch

/-- **The other entries are no step of the ledger.** The creation of an endpoint or a notification,
the staging operations and `acknowledge` leave the ledger, the budget records and the dispatch as
they were. -/
def OthersProjectLedger : Prop :=
  ∀ e ∈ [EntryPoint.createEndpoint, .createNotification, .spawnBegin, .spawnSegment, .spawnGrant,
      .spawnAbort, .acknowledge],
    ∀ s s' : State, StepBy e s s' →
      s'.core.ledger = s.core.ledger ∧ s'.core.dispatch = s.core.dispatch

end Krepi.SpecProperties.Creation
