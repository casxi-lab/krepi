module

public import Krepi.Spec.Ipc.Tokens

/-!
# IPC: the alignment with the composed layer of the budget ledger

The effect of the transactions of this component on the state of the
composed layer of the budget-ledger component (`Krepi.Spec.BudgetLedger`):
its ledger, its records by thread slot, the thread pool of its object table
and its two relations, the creator of each thread and the thread to which
each thread has lent its context. That layer states the transitions that the
composers of the kernel make on these items; the specification of each
composer is to align with them: the projection of each of its transactions
is a finite sequence of those transitions, none for a transaction that
changes none of these items, from the projection of the state before the
transaction to that of the state after its write-back.

**Projection.** The projection of a state of this component is its state of
that layer, which the entries change only by its transitions. The transitions
that the entries of this component make are three
(`docs/domains/ipc-waits/ipc/contract.md`, Budget lending; Delivery; the
budget-ledger contract, Lending):

- a delivery is a step `deliver` of the caller to the receiver, the loan of
  `ledger::lend`;
- the end of a delivered call whose receiver holds the context that the call
  lent is a step `finish` of the receiver, the withdrawals of
  `ledger::withdraw` along the chain; when the receiver has lost that context
  to the end of a call upstream, the end makes no step, and no `finish` that
  would give `noLoan`;
- the charge of the dispatch that `scheduler::block` stops and that
  `scheduler::requeue` continues on a new context is a step `account` of
  `ledger::charge`.

In their order within a transaction: a call delivered at once makes `deliver`
and then the `account` of the block of its caller; a call that queues makes
the `account` of the block of its caller; a receive that blocks makes the
`account` of its block, and one that takes a call makes `deliver` and then
the `account` of its requeue; a reply makes `finish` and then the `account`
of the requeue of the replier; a settlement or a drain step of a delivered
call makes `finish`, and then `account` when the last thread withdrawn runs.
A call or a receive that ends at once, the end of a queued call or a
receive, and the end of each queued call whose delivery a receive refuses,
each a transaction of its own, make none. The steps of the projection are
taken with the enabling of that layer, `Composed.apply`, which enables them
once the root has booted.

The statements that each transaction of a write entry projects to such a
sequence are in `Krepi.SpecProperties.Ipc.Invariants`; the witnesses below
show the sequence of each form on one state each. The layer is not an entry
of the formal target of the component, and no code refines it here.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

/-! ## Projection -/

/-- A step of the composed layer of the budget-ledger component that a
transaction of this component projects to: `deliver`, `finish` or
`account`, as that layer enables it. -/
def LoanStep (c c' : BudgetLedger.Composed) : Prop :=
  (∃ lender borrower, c.apply (.deliver lender borrower) = some (.ok c')) ∨
    (∃ receiver, c.apply (.finish receiver) = some (.ok c')) ∨
    ∃ a, c.apply (.account a) = some (.ok c')

/-- A finite sequence of such steps, none included. -/
inductive LoanSteps : BudgetLedger.Composed → BudgetLedger.Composed → Prop
  | refl (c : BudgetLedger.Composed) : LoanSteps c c
  | step {c c' c'' : BudgetLedger.Composed} : LoanSteps c c' → LoanStep c' c'' → LoanSteps c c''

/-- The projection of a state: its state of the composed layer of the
budget-ledger component. -/
def State.project (s : State) : BudgetLedger.Composed := s.ledger

/-- The projection of a transaction from `s` to `s'` is a finite sequence of
steps `deliver`, `finish` and `account`, none included. -/
def Projects (s s' : State) : Prop := LoanSteps s.project s'.project

/-- The transitions `as` of the composed layer of the budget-ledger component
from `c`, in their order, as that layer enables them: the state after the
last, or the first that fails or is not enabled. -/
def applyAll (c : BudgetLedger.Composed) :
    List BudgetLedger.Action → Option (Except BudgetLedger.StepError BudgetLedger.Composed)
  | [] => some (.ok c)
  | a :: as =>
    match c.apply a with
    | some (.ok c') => applyAll c' as
    | r => r

/-- Whether a transaction succeeds and its projection is the state that the
transitions of `steps` reach from the projection of `s`. -/
def projectsTo (s : State) (r : Except IpcError (State × α)) (steps : List BudgetLedger.Action) :
    Bool :=
  match r, applyAll s.project steps with
  | .ok (s', _), some (.ok c) => s'.project == c
  | _, _ => false

end Krepi.Spec.Ipc

/-! ## Witnesses

Theorems that witness each form of the projection on one state: for each, a
transaction and the sequence of steps of the composed layer of the
budget-ledger component that its projection is, with the effect on this
component that decides the form. The object table is that of a record with
`processes=4 threads=4 endpoints=3 notifications=1 device_grants=1
capability_slots=4 vm_regions=1` and no reserve, one table pool of 1 page and
one CPU, built with the first pool number 1, so that the pools have the
numbers 1 to 6 in the order of `Pool`; the ledger is
`period=100 caps=20/50/20 margin=10 epoch=0`, from the parameters in
microseconds at 1,000,000 Hz. The composed layer of the budget ledger boots
the root in thread slot 0 and creates A, B and C in thread slots 1 to 3,
each interactive with the amounts 0/10/0 and the ceiling interactive; the
process slots 1 to 3 hold the processes of A, B and C and the endpoint slots
0 to 2 the endpoints E0, bound to B, E1, bound to C, and E2, bound to A. A's
table holds E0 at slot 0 and E2 at slot 1, B's E0 at slot 0 and E1 at slot
1, C's E1 at slot 0, each with every right. Every expected value is a
literal worked out from the contracts, never computed by the specification.
Each witness is proved by `decide +kernel`. -/

namespace Krepi.Spec.Ipc.ComposedWitnesses

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Record Capacities Pool Owner)
open Krepi.Spec.BudgetLedger (Ledger Parameters Action Accounting)

/-- The object part of the capacity record of the witnesses. -/
def RECORD : Record := ⟨4, 4, 3, 1, 1, 4, 1, 0, 0, 0, 0, 0⟩

/-- The capacities of `RECORD`, with one table pool of 1 page and one CPU. -/
def CAPS : Capacities := ⟨RECORD, 1, 1⟩

/-- The table that `ObjectTable::new` builds for `CAPS` with the first pool
number 1, or the default table if it refused. -/
def table0 : ObjectTable :=
  match ObjectTable.new CAPS 1 ⟨4, 4, 3, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The ledger that `Ledger::new` builds at 1,000,000 Hz at the time 0, or
the default ledger if it refused. -/
def ledger0 : Ledger :=
  match Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 0 with
  | .ok l => l
  | .error _ => default

/-- The root's thread R and the threads A, B and C, in thread slots 0 to 3. -/
def R : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc R] def A : ObjectRef := ⟨2, 1, 1⟩
@[inherit_doc R] def B : ObjectRef := ⟨2, 2, 1⟩
@[inherit_doc R] def C : ObjectRef := ⟨2, 3, 1⟩

/-- The processes of A, B and C, in process slots 1 to 3. -/
def PA : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc PA] def PB : ObjectRef := ⟨1, 2, 1⟩
@[inherit_doc PA] def PC : ObjectRef := ⟨1, 3, 1⟩

/-- The endpoints E0, E1 and E2, in endpoint slots 0 to 2. -/
def E0 : ObjectRef := ⟨3, 0, 1⟩
@[inherit_doc E0] def E1 : ObjectRef := ⟨3, 1, 1⟩
@[inherit_doc E0] def E2 : ObjectRef := ⟨3, 2, 1⟩

/-- The threads with their processes. -/
def pA : Party := ⟨A, PA⟩
@[inherit_doc pA] def pB : Party := ⟨B, PB⟩
@[inherit_doc pA] def pC : Party := ⟨C, PC⟩

/-- The handles `0@1` and `1@1`. -/
def H0 : UInt64 := 65536
@[inherit_doc H0] def H1 : UInt64 := 65537

/-- The state of a transition that succeeds, or the default state. -/
def stateOf (r : Option (Except ε α)) (f : α → β) [Inhabited β] : β :=
  match r with
  | some (.ok x) => f x
  | _ => default

/-- The composed layer of the budget ledger after the boot of the root and
the creation of A, B and C. -/
def ledgerBuilt : BudgetLedger.Composed :=
  let c0 := BudgetLedger.Composed.init table0 ledger0
  let c1 := stateOf (c0.apply (.bootRoot 0 0)) id
  let spawn (c : BudgetLedger.Composed) (i : UInt32) : BudgetLedger.Composed :=
    stateOf (c.apply (.spawn R i (.process ⟨1, i, 1⟩) .interactive ⟨0, 10, 0⟩ .interactive 0))
      id
  spawn (spawn (spawn c1 1) 2) 3

/-- Slot `i` of pool `p` of the table occupied for the kernel domain, or the
table as it was. -/
def occupy (t : ObjectTable) (p : Pool) (i : Nat) : ObjectTable :=
  match t.slot? p i with
  | some sl =>
    match t.occupyCopy p i .kernel sl (t.counts p) with
    | .ok (sl', c', _) => (t.setSlot p i sl').setCounts p c'
    | .error _ => t
  | none => t

/-- The object table of the witnesses: that of the composed layer of the
budget ledger, with its thread pool, and the process slots 1 to 3 and the
endpoint slots 0 to 2 occupied. -/
def objects0 : ObjectTable :=
  [(Pool.process, 1), (.process, 2), (.process, 3), (.endpoint, 0), (.endpoint, 1),
    (.endpoint, 2)].foldl (fun t (p, i) => occupy t p i) ledgerBuilt.state.table

/-- The capabilities state with the six capabilities installed. -/
def caps0 : Capabilities.State :=
  let c0 : Capabilities.State :=
    ⟨objects0, stateOf (some (Capabilities.Tables.new CAPS 16)) id,
      Capabilities.zeroCounts objects0⟩
  let inst (c : Capabilities.State) (p : ObjectRef) (slot : UInt64) (e : ObjectRef) :
      Capabilities.State := stateOf (some (c.install p slot .endpoint e 15 0)) (·.1)
  inst (inst (inst (inst (inst c0 PA 0 E0) PA 1 E2) PB 0 E0) PB 1 E1) PC 0 E1

/-- The state of the witnesses: the endpoints initialized, and no thread
running. -/
def base : State :=
  let s := State.init caps0 ledgerBuilt
  stateOf (some ((s.initEndpoint E0 B) >>= (·.initEndpoint E1 C) >>= (·.initEndpoint E2 A))) id

/-- Thread slot `i` made the current thread from the time `since`, the
dispatch of its context; a current thread that still runs becomes ready.
This stands for the scheduler's choice, which is not an entry of this
component. -/
def run (s : State) (i : Nat) (since : UInt64) : State :=
  let s1 := match s.dispatch with
    | some d => if (s.threadAt d.thread).run == RunState.running then s.enqueue d.thread else s
    | none => s
  { (s1.modifyThread i fun t => { t with run := .running }) with
    dispatch := some ⟨i, since, s1.contextOwner i⟩ }

/-- The state after a transaction that succeeds, or the default state. -/
def after (r : Except IpcError (State × α)) : State :=
  match r with
  | .ok (s, _) => s
  | .error _ => default

/-! ### States -/

/-- B runs from 1 and receives on E0 at 2, with the reply slot 2 and the
transfer slot 3: the queue is empty, so it blocks. -/
def bWaits : State := after ((run base 2 1).receive pB H0 0 2 3 true 2)

/-- A runs from 3 while B waits. -/
def aRunsBWaits : State := run bWaits 1 3

/-- A calls E0 at 4 and is delivered to B at once. -/
def aDelivered : State := after (aRunsBWaits.call pA H0 ⟨7, 8⟩ 0 none true 4)

/-- A runs from 3 while B does not wait. -/
def aRuns : State := run base 1 3

/-- A calls E0 at 4 and queues. -/
def aQueued : State := after (aRuns.call pA H0 ⟨7, 8⟩ 0 none true 4)

/-- B runs from 5 while A's call is queued. -/
def bRunsAQueued : State := run aQueued 2 5

/-- B receives A's queued call at 6 and serves it, running on A's context. -/
def bServes : State := after (bRunsAQueued.receive pB H0 0 2 3 true 6)

/-- A calls E0 at 4 with a copy of E2 with SEND, and queues; then E2 is
released, as the destruction of its owner releases it, and B runs from 5. -/
def aQueuedStale : State :=
  let s := after (aRuns.call pA H0 ⟨7, 8⟩ 0 (some ⟨H1, 1, .copy⟩) true 4)
  let t := s.caps.objects
  let t' := match t.slot? .endpoint 2 with
    | some sl =>
      match Objects.ObjectTable.releaseCopy .endpoint E2 sl (t.counts .endpoint) with
      | .ok (sl', c') => (t.setSlot .endpoint 2 sl').setCounts .endpoint c'
      | .error _ => t
    | none => t
  run { s with caps := { s.caps with objects := t' } } 2 5

/-- C runs from 1 and receives on E1 at 2, with the reply slot 1 and the
transfer slot 2; then B runs from 2 and receives on E0 at 3; then A runs from
3 and calls E0 at 4, delivered to B; then B runs from 5 and calls E1 at 6,
delivered to C, which runs on A's context at depth 2. -/
def chain : State :=
  let s1 := after ((run base 3 1).receive pC H0 0 1 2 true 2)
  let s2 := after ((run s1 2 2).receive pB H0 0 2 3 true 3)
  let s3 := after ((run s2 1 3).call pA H0 ⟨7, 8⟩ 0 none true 4)
  after ((run s3 2 5).call pB H1 ⟨9, 9⟩ 0 none true 6)

/-- `chain` after the timeout of A's call at 7. -/
def chainUpstreamEnded : State := after (chain.settle A .timeout 7)

/-! ### Calls -/

/-- A call whose deadline 1 has passed at 4 ends at once with `Timeout` and
makes no step. -/
theorem callEndedNoSteps :
    projectsTo aRuns (aRuns.call pA H0 ⟨7, 8⟩ 1 none true 4) [] = true ∧
      (aRuns.call pA H0 ⟨7, 8⟩ 1 none true 4).toOption.map (·.2) =
        some (.ended (.status .timeout)) := by
  decide +kernel

/-- A call that queues makes one step `account`, the charge of A's dispatch
from 3 to 4 at its block, and A's call is queued first in E0. -/
theorem callQueuedCharges :
    projectsTo aRuns (aRuns.call pA H0 ⟨7, 8⟩ 0 none true 4) [.account (.charge A A 3 4)] =
        true ∧
      (aQueued.replyAt 1).call = .queued ∧ (aQueued.endpointAt 0).first = some 1 := by
  decide +kernel

/-- A call delivered at once to the waiting B makes `deliver` of A to B and
then `account`, the charge of A's dispatch at its block; B's results are the
reply capability `2@1`, the badge 0, the words and no transfer, and B is
ready. -/
theorem callDeliveredLendsThenCharges :
    projectsTo aRunsBWaits (aRunsBWaits.call pA H0 ⟨7, 8⟩ 0 none true 4)
        [.deliver A B, .account (.charge A A 3 4)] = true ∧
      (aDelivered.threadAt 2).results = some ⟨.success, 65538, 0, 7, 8, 0⟩ ∧
      (aDelivered.threadAt 2).run = .ready ∧ (aDelivered.replyAt 1).call = .delivered := by
  decide +kernel

/-! ### Receives -/

/-- A receive on the empty queue of E0 blocks B and makes one step
`account`, the charge of B's dispatch from 1 to 2. -/
theorem receiveBlockedCharges :
    projectsTo (run base 2 1) ((run base 2 1).receive pB H0 0 2 3 true 2)
        [.account (.charge B B 1 2)] = true ∧
      (bWaits.endpointAt 0).receiver = some 2 := by
  decide +kernel

/-- A receive that takes A's queued call makes `deliver` of A to B and then
`account`, the charge of B's dispatch from 5 to 6 at its requeue; B then runs
on A's context from 6. -/
theorem receiveDeliveredLendsThenRequeues :
    projectsTo bRunsAQueued (bRunsAQueued.receive pB H0 0 2 3 true 6)
        [.deliver A B, .account (.charge B B 5 6)] = true ∧
      bServes.dispatch = some ⟨2, 6, A⟩ ∧ (bServes.replyAt 2).serving = some 1 := by
  decide +kernel

/-- A receive whose only queued call has a transfer from the released E2
refuses its delivery: A's call ends with `StaleReference`, in a transaction
that makes no step, and B blocks, so the receive makes only the `account` of
its block. -/
theorem receiveRefusedDeliveryNoSteps :
    projectsTo aQueuedStale (aQueuedStale.receive pB H0 0 2 3 true 6)
        [.account (.charge B B 5 6)] = true ∧
      projectsTo aQueuedStale
        (Except.ok (aQueuedStale.endQueued 1 (some (.status (.refused .staleReference))) none true,
          ()) : Except IpcError (State × Unit)) [] = true ∧
      ((after (aQueuedStale.receive pB H0 0 2 3 true 6)).threadAt 1).results =
        some (.status (.refused .staleReference)) := by
  decide +kernel

/-! ### Ends of calls -/

/-- B's reply to A at 7 makes `finish` of B and then `account`, the charge of
B's dispatch on A's context from 6 to 7 at its requeue; A is ready with the
words. -/
theorem replyWithdrawsThenRequeues :
    projectsTo bServes (bServes.reply pB 65538 ⟨5, 6⟩ 7)
        [.finish B, .account (.charge B A 6 7)] = true ∧
      ((after (bServes.reply pB 65538 ⟨5, 6⟩ 7)).threadAt 1).results =
        some ⟨.success, 5, 6, 0, 0, 0⟩ := by
  decide +kernel

/-- The timeout of A's queued call makes no step. -/
theorem settleQueuedNoSteps :
    projectsTo aQueued (aQueued.settle A .timeout 5) [] = true ∧
      ((after (aQueued.settle A .timeout 5)).endpointAt 0).first = none := by
  decide +kernel

/-- The timeout of A's call delivered to B, which is ready, makes `finish` of
B alone, and raises A's reply generation to 2. -/
theorem settleDeliveredWithdraws :
    projectsTo aDelivered (aDelivered.settle A .timeout 5) [.finish B] = true ∧
      ((after (aDelivered.settle A .timeout 5)).replyAt 1).generation = 2 := by
  decide +kernel

/-- In the chain A, B, C, the timeout of A's call withdraws B and C; the later
timeout of B's call to C, which has lost A's context, makes no step. -/
theorem settleAfterUpstreamEndNoSteps :
    projectsTo chain (chain.settle A .timeout 7) [.finish B] = true ∧
      projectsTo chainUpstreamEnded (chainUpstreamEnded.settle B .timeout 8) [] = true ∧
      (chainUpstreamEnded.ledger.state.recordAt 3).source = none := by
  decide +kernel

end Krepi.Spec.Ipc.ComposedWitnesses
