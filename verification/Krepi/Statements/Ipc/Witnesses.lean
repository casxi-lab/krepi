module

public import Krepi.Statements.Ipc.Premises
public import Krepi.SpecProperties.Ipc.Composition

/-!
# IPC: witnesses of the premises

A statement whose premises cannot hold together says nothing. The theorems here
give, for each of the nine entries of `ipc`, a state of the specification and
arguments on which the premises on them hold together (`premises`, and the theorem of
the entry for its other arguments) and the entry succeeds; and for the invariant of the
composed state, `State.Sound`, that it holds on each of these states (`sound`), on one of
them with what a composer gives `reply` (`delivered`), and on one with a revocation
pending with what it gives `settle` (`revocation`). None proves a statement.

They cover the premises that speak of the state of the specification and of its
arguments, and part of what `StateRepr` asks of the state alone (`represented`);
not those on values of the code: the relations, `SameLive`, `Caps.Stored`,
`AtRest`, that the copies hold no completion, `Room` and `CallRoom`,
`WaitSetsLinked`, `BoundsWellFormed` and the assumptions.

**The states.** The layers of the capabilities and of the budget ledger go by
their own transitions from new tables: the root boots, creates the threads A, B
and C, with their processes in slots 1 to 3, and the endpoints E0, E1 and E2, bound
to B, C and A. The owner of the threads in the object table is thus the process of
the root, as the creation leaves it, and not that of each. The entries of `ipc` then
lead to each state, with `ComposedWitnesses.run` for the choice of the thread that
runs. Two steps are no entry: `wSet` begins a wait on a wait set, and `wRefused`
releases an endpoint and clears its record, as `StateRepr` reads that of a free slot.
And `wLeft` changes two records of `wIdle` into what no entry leaves, but the premises
admit: they do not ask that a state is one that the entries reach.

**The owner of a thread.** The statements take no conjunct of `State.Holds` of `ipc`
that reads it, and `ownersFail` shows each to fail. `State.OwnersDistinct` does so on
every one of `cases`. `State.ReceiversWait` reads the owner of a receiver that waits,
and `State.RepliesHeld` that of the server of a delivered call: each fails on the
states with one, and holds with no owner to read on the others, the first on `wChain`
and the second on `wWaits` among them. On `wServes`, which has both, all three fail.
Over the processes of the threads, `homes`, in the place of the owners, the invariants
hold on every state.
-/

@[expose] public section

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.Ipc.ComposedWitnesses (R A B C PA PB PC E0 E1 E2 pA pB pC H0 H1 ledger0 run)
open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities)
open Krepi.Spec.Capabilities (EntryRef)

namespace Krepi.Statements.Ipc.Witnesses

/-! ## The states: each an option, none if a step to it fails -/

/-- The process of the root, in process slot 0. -/
def P0 : ObjectRef := ⟨1, 0, 1⟩

/-- 4 processes with 16 capability slots each, 4 threads, 3 endpoints and 1 of the others. -/
def CAPS : Capacities := ⟨⟨4, 4, 3, 1, 1, 16, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩

/-- The new object table, whose pools have the numbers from 1. -/
def table? : Option ObjectTable := (ObjectTable.new CAPS 1 ⟨4, 4, 3, 1, 1⟩).toOption

/-- The capabilities layer after the boot of the root, its creation of the threads
and of the endpoints, and the installation, with every right and in the slots 0 and
1 of each, of E0 and E2 for A, of E0 and E1 for B and of E1 and E0 for C. -/
def capsBuilt? : Option Capabilities.Composed := do
  let steps : List Capabilities.Action :=
    .kernel (.bootRoot 0 0 0 0 false) ::
      List.replicate 3 (.kernel (.spawn P0 ⟨0, 0, 0, 0, 0⟩ 0 0 false)) ++
      List.replicate 3 (.kernel (.create P0 .endpoint .ordinary false)) ++
      [.install PA 0 .endpoint E0 15 0, .install PA 1 .endpoint E2 15 0,
        .install PB 0 .endpoint E0 15 0, .install PB 1 .endpoint E1 15 0,
        .install PC 0 .endpoint E1 15 0, .install PC 1 .endpoint E0 15 0]
  let tables ← (Capabilities.Tables.new CAPS 64).toOption
  steps.foldlM (fun c a => (c.apply a).bind (·.toOption)) (.init (← table?) tables)

/-- The ledger layer after the boot of the root and its creation of the same
three threads, interactive with an amount of 10 each. -/
def ledgerBuilt? : Option BudgetLedger.Composed := do
  let steps : List BudgetLedger.Action := .bootRoot 0 0 :: [1, 2, 3].map fun i =>
    .spawn R i (.process P0) .interactive ⟨0, 10, 0⟩ .interactive 0
  steps.foldlM (fun c a => (c.apply a).bind (·.toOption)) (.init (← table?) ledger0)

/-- Both layers, before the endpoints are initialized. -/
def built? : Option State := return .init (← capsBuilt?).state (← ledgerBuilt?)

/-- The endpoints E0, E1 and E2 bound to B, C and A, and B running from 1. -/
def idle? : Option State := do
  let s := (← built?).initEndpoint E0 B >>= (·.initEndpoint E1 C) >>= (·.initEndpoint E2 A)
  return run (← s.toOption) 2 1

/-- The words of the calls, and the transfer of A: a copy of E2 with SEND alone. -/
def W : Words := ⟨7, 8⟩
@[inherit_doc W] def COPY_E2 : Option TransferArg := some ⟨H1, 1, .copy⟩

/-- B waits in a receive on E0, and A runs from 3. -/
def waits? : Option State := return run (← ((← idle?).receive pB H0 0 2 3 true 2).toOption).1 1 3

/-- C waits in a receive on E1; A has called E0, where B waited, and B serves the
call from 5, on the context of A. -/
def serves? : Option State := do
  let (s, _) ← ((run (← idle?) 3 1).receive pC H0 0 2 3 true 2).toOption
  let (s, _) ← ((run s 2 2).receive pB H0 0 2 3 true 3).toOption
  return run (← ((run s 1 3).call pA H0 W 0 none true 4).toOption).1 2 5

/-- Then B has called E1, and C serves the call from 7, on the context of A. -/
def chain? : Option State := return run (← ((← serves?).call pB H1 W 0 none true 6).toOption).1 3 7

/-- A has called E0, with a transfer, and waits in its queue; B runs from 5. -/
def queued? : Option State := do
  return run (← ((run (← idle?) 1 3).call pA H0 W 0 COPY_E2 true 4).toOption).1 2 5

/-- C, with a copy of E1, and then A have called E0. Then E1 is released, as a step
of the destruction of its owner releases it, and its record cleared; and B runs
from 5. The release goes on from `capsBuilt?`: the calls change no capability. -/
def refused? : Option State := do
  let (s, _) ← ((run (← idle?) 3 1).call pC H1 W 0 (some ⟨H0, 1, .copy⟩) true 2).toOption
  let (s, _) ← ((run s 1 3).call pA H0 W 0 COPY_E2 true 4).toOption
  let c ← capsBuilt?
  guard (s.caps = c.state)
  let c ← (← c.apply (.kernel (.releaseObject E1 .endpoint .ordinary none false))).toOption
  return run { s.setEndpoint 1 .cleared with caps := c.state } 2 5

/-- B waits on its wait set, with E0 registered, and A runs from 3. -/
def set? : Option State := do
  let s := (← idle?).begin 2 (.waitSet [E0]) ⟨0, 0, 0⟩ [] 0
  return run (← (s.block 2 2).toOption) 1 3

/-- The state of each option; `reached` excludes the default one. -/
def wBuilt : State := built?.getD default
@[inherit_doc wBuilt] def wIdle : State := idle?.getD default
@[inherit_doc wBuilt] def wWaits : State := waits?.getD default
@[inherit_doc wBuilt] def wServes : State := serves?.getD default
@[inherit_doc wBuilt] def wChain : State := chain?.getD default
@[inherit_doc wBuilt] def wQueued : State := queued?.getD default
@[inherit_doc wBuilt] def wRefused : State := refused?.getD default
@[inherit_doc wBuilt] def wSet : State := set?.getD default

/-- `wIdle`, where B runs, with the slots of a receive in the reply record of B and an
entry of the process of C in its wait record, each as of a wait that has ended. -/
def wLeft : State := wIdle.modifyThread 2 fun x =>
  { x with reply.slots := some (2, 3), wait.entries := [⟨3, 1, 0, 1⟩] }

/-- The processes of the threads: those of R, A, B and C, each of its own. -/
def homes : Homes := fun i => [P0, PA, PB, PC][i]?

/-- The capability of B to E1, the target of a revocation, and one below it, in slot 4 of
the table of A. -/
def TARGET : EntryRef := ⟨2, 1, 1, 1⟩
@[inherit_doc TARGET] def BELOW : EntryRef := ⟨1, 1, 4, 1⟩

/-- A holds `BELOW`, a copy of `TARGET`. C waits in a receive on E1, through its own
capability; A has called E0, with a transfer of a copy of `BELOW`, and waits in its queue;
and B, which runs from 5, has made the pending transition of the revocation of `TARGET`. -/
def marked? : Option State := do
  let s ← idle?
  let (c, r) ← (s.caps.reserve PB H1 15 .copy PA 4).toOption
  let (c, h) ← (c.commit r).toOption
  let (s, _) ← ((run { s with caps := c } 3 1).receive pC H0 0 2 3 true 2).toOption
  let (s, _) ← ((run s 1 3).call pA H0 W 0 (some ⟨h, 1, .copy⟩) true 4).toOption
  let (c, _) ← (s.caps.revoke PB H1).toOption
  return run { s with caps := c } 2 5
@[inherit_doc wBuilt] def wMarked : State := marked?.getD default

/-- Then the call of A has been settled with `Revoked` at `BELOW`, at 6. -/
def settled? : Option State := do
  let (s, r) ← ((← marked?).settle A (.revoked BELOW) 6).toOption
  guard (r = .settled)
  return s
@[inherit_doc wBuilt] def wSettled : State := settled?.getD default

/-- The states with initialized endpoints, the party that runs and the time of its entry. -/
def cases : List (State × Party × UInt64) :=
  [(wIdle, pB, 2), (wWaits, pA, 4), (wServes, pB, 6), (wChain, pC, 8), (wQueued, pB, 6),
    (wRefused, pB, 6), (wSet, pA, 4), (wLeft, pB, 2)]

/-- What an entry returns and the results of thread slot `i` after it. -/
def gives (r : Except IpcError (State × α)) (i : Nat) : Option (α × Option Results) :=
  r.toOption.map fun x => (x.2, (x.1.threadAt i).results)

/-! ## Decidability: a premise on what a value holds is decided on what is there -/

local instance {p : α → Prop} [DecidablePred p] : (o : Option α) → Decidable (∀ a, o = some a → p a)
  | none => isTrue nofun
  | some a => decidable_of_iff (p a) ⟨fun h _ e => Option.some.inj e ▸ h, (· a rfl)⟩
local instance {p : α → β → Prop} [∀ a b, Decidable (p a b)] (o : Option (α × β)) :
    Decidable (∀ a b, o = some (a, b) → p a b) :=
  decidable_of_iff (∀ x, o = some x → p x.1 x.2) ⟨fun h a b => h (a, b), fun h x => h x.1 x.2⟩
local instance {p : ε → Prop} [DecidablePred p] :
    (r : Except ε α) → Decidable (∀ e, r = .error e → p e)
  | .ok _ => isTrue nofun
  | .error e => decidable_of_iff (p e) ⟨fun h _ e => Except.error.inj e ▸ h, (· e rfl)⟩
local instance : (r : Except ε α) → Decidable (∃ a, r = .ok a)
  | .ok a => isTrue ⟨a, rfl⟩ | .error _ => isFalse nofun
local instance : (r : Except ε Unit) → Decidable (r = .ok ())
  | .ok _ => isTrue rfl | .error _ => isFalse nofun
local instance {p : List ObjectRef → Prop} [DecidablePred p] :
    (k : WaitKind) → Decidable (∀ eps, k = .waitSet eps → p eps)
  | .waitSet eps => decidable_of_iff (p eps) ⟨fun h _ e => WaitKind.waitSet.inj e ▸ h, (· eps rfl)⟩
  | .none | .call | .receive | .other => isTrue nofun

/-- Every step to every state succeeds. -/
theorem reached : built?.isSome ∧ idle?.isSome ∧ waits?.isSome ∧ serves?.isSome ∧ chain?.isSome ∧
    queued?.isSome ∧ refused?.isSome ∧ set?.isSome := by decide +kernel

/-- Of what `StateRepr` asks of the state alone: one loan for each thread slot; one
thread pool in both object tables (`ThreadPoolsAgree`); a cleared record for a slot
without a live endpoint; and each thread that waits blocked and not paused. -/
theorem represented : ∀ x ∈ cases, let s := x.1; let ledger := s.ledger.state.table
    s.ledger.lentTo.length = s.threadCapacity ∧
    (ledger.first = s.table.first ∧ ledger.capacity .thread = s.table.capacity .thread ∧
      ledger.pools.get .thread = s.table.pools.get .thread) ∧
    (∀ i < 3, isOk (s.table.resolve (endpointRef s i) .endpoint) = false →
      s.endpointAt i = .cleared) ∧
    ∀ i < 4, (s.waitAt i).kind ≠ .none →
      (s.threadAt i).run = .blocked ∧ (s.waitAt i).pause = none := by decide +kernel

/-- The premises that depend on no other argument than the party and the time, for
those of each state: all of them together, more than any one entry takes. -/
theorem premises : ∀ x ∈ cases,
    (Runs x.1 x.2.1 ∧ NoPause x.1 x.2.1.thread.slot.toNat ∧ DispatchOwnerLive x.1 ∧
      RunningIsCurrent x.1 ∧ Times x.1 x.2.2.toNat) ∧
    (x.1.QueuesLinked ∧ x.1.CallsWait ∧ x.1.ServingMatches ∧ x.1.LoansFollowCalls ∧
      x.1.ledger.LoansMatch) ∧
    (ReceiverWaits x.1 ∧ ReceiveHeld x.1 ∧ SourcesCurrent x.1 ∧ ServersLive x.1 ∧
      TransfersKept x.1 ∧ SetWaiterBound x.1) ∧
    x.1.caps.WellFormed ∧ x.1.caps.Holds ∧ x.1.caps.objects.WellFormed := by
  unfold Runs NoPause DispatchOwnerLive RunningIsCurrent Times ReceiverWaits ReceiveHeld
    SourcesCurrent ServersLive TransfersKept SetWaiterBound
  refine fun x hx => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩ <;> revert x <;> decide +kernel

/-- What they speak of is there: a receiver (`ReceiverWaits`, `ReceiveHeld`); two
delivered calls, two loans and time spent (`ServersLive`, `LoansFollowCalls`, `Times`);
a queue of two calls with transfers, one to be refused (`QueuesLinked`,
`TransfersKept`); and a bound thread on its wait set (`SetWaiterBound`). -/
theorem present : (wWaits.endpointAt 0).receiver = some 2 ∧
    ((wChain.replyAt 1).call = .delivered ∧ (wChain.replyAt 2).call = .delivered ∧
      wChain.ledger.lentAt 1 = some 2 ∧ wChain.ledger.lentAt 2 = some 3 ∧
      wChain.dispatch = some ⟨3, 7, A⟩ ∧ 0 < (wChain.ledger.state.recordAt 1).spent.toNat) ∧
    (wRefused.queue 0 = [3, 1] ∧ (∀ i ∈ [3, 1], (wRefused.replyAt i).transfer.isSome) ∧
      isOk (wRefused.deliveryChecks 3) = false ∧ isOk (wRefused.deliveryChecks 1)) ∧
    (wSet.waitAt 2).kind = .waitSet [endpointRef wSet 0] ∧ (wSet.endpointAt 0).bound = B := by
  decide +kernel

/-- What reads the owner of a thread fails, `State.PartyRuns` by its last conjunct. -/
theorem ownersFail : (∀ x ∈ cases, ¬ x.1.OwnersDistinct) ∧ (∀ x ∈ cases, ¬ x.1.PartyRuns x.2.1) ∧
    (¬ wServes.ReceiversWait ∧ ¬ wServes.RepliesHeld) ∧
    (¬ wWaits.ReceiversWait ∧ wWaits.RepliesHeld) ∧
    wChain.ReceiversWait ∧ ¬ wChain.RepliesHeld := by
  unfold State.PartyRuns
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-! ## The invariant of the composed state -/

/-- `State.Sound` holds, over the processes of the threads, on every one of `cases` and on
`wMarked`. -/
theorem sound : marked?.isSome ∧ ∀ s ∈ wMarked :: cases.map (·.1), s.Sound homes := by
  have pools : ∀ s ∈ wMarked :: cases.map (·.1),
      s.ledger.state.table.first = s.caps.objects.first ∧
        s.ledger.state.table.capacity .thread = s.caps.objects.capacity .thread ∧
        s.ledger.state.table.pools.get .thread = s.caps.objects.pools.get .thread := by
    decide +kernel
  refine ⟨by decide +kernel, fun s h => ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨(pools s h).1, (pools s h).2.1, fun i => ?_⟩, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  case refine_20 =>
    simp only [Objects.ObjectTable.slot?, (pools s h).2.1, (pools s h).2.2]
  all_goals revert s; decide +kernel

/-- **A delivered call.** On `wServes` one creator, the root, has three threads, and one
of them serves a call of another: `State.Holds` fails, `State.Sound` holds, and so does
what the composer gives `reply` by B beside it, as far as it speaks of the state of the
specification: the party, a live owner of the dispatch and the times. The reply ends the
call of A with its words. -/
theorem delivered : ([1, 2, 3].map wServes.ledger.creatorAt = [some 0, some 0, some 0] ∧
      (wServes.replyAt 1).call = .delivered ∧ (wServes.replyAt 2).serving = some 1) ∧
    ¬ wServes.Holds ∧ wServes.Sound homes ∧
    (wServes.PartyRunsIn homes pB ∧ DispatchOwnerLive wServes ∧ Times wServes 6) ∧
    gives (wServes.reply pB 65538 W 6) 1 =
      some (.status .success, some ⟨.success, 7, 8, 0, 0, 0⟩) := by
  have case : (wServes, pB, 6) ∈ cases := by simp [cases]
  refine ⟨by decide +kernel, fun h => ownersFail.1 _ case h.2.1, sound.2 _ (by simp [cases]),
    ⟨?_, (premises _ case).1.2.2.1, (premises _ case).1.2.2.2.2⟩, by decide +kernel⟩
  unfold State.PartyRunsIn
  decide +kernel

/-- **A pending revocation.** On `wMarked` the target is live and marked, and A alone waits
through its subtree: by the source of its transfer, not by the capability of its call.
`State.Sound` holds, and so does what the composer gives `settle` beside it, as far as it
speaks of the state of the specification: a live owner of the dispatch, the running thread
that of the dispatch, and the times. `TransfersKept`, a premise of `receive`, fails
there. The settlement gives `wSettled`, where A is paused at `BELOW` and nobody waits
through the subtree; the next step of the revocation completes it, and C still waits, its
capability live. -/
theorem revocation : (wMarked.Marked TARGET ∧ (∀ i < 4, wMarked.Through TARGET i ↔ i = 1) ∧
      (wMarked.waitAt 1).entries.map (fun e => decide (wMarked.Below TARGET e)) = [false, true] ∧
      (wMarked.waitAt 1).entries[1]? = some BELOW) ∧
    wMarked.Sound homes ∧
    (DispatchOwnerLive wMarked ∧ RunningIsCurrent wMarked ∧ Times wMarked 6) ∧
    ¬ TransfersKept wMarked ∧
    (settled?.isSome ∧ (wSettled.waitAt 1).kind = .none ∧
      (wSettled.waitAt 1).pause = some BELOW ∧ (wSettled.threadAt 1).run = .blocked) ∧
    (wSettled.Marked TARGET ∧ ∀ i < 4, ¬ wSettled.Through TARGET i) ∧
      wSettled.InFlight 3 ∧
      (wSettled.caps.revokeStep TARGET).toOption.map (fun (c, v) =>
        (v, c.live BELOW, (wSettled.waitAt 3).entries.map c.live)) =
          some (.complete, false, [true]) := by
  unfold DispatchOwnerLive RunningIsCurrent Times TransfersKept
  refine ⟨?_, sound.2 _ (by simp), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The entries: the premises on their other arguments, and what each gives -/

/-- `init_endpoint(E0, B)` on `wBuilt` binds the endpoint. On `wQueued`,
`check_receiver` accepts B for E0, and `has_call` finds a call on E0. -/
theorem endpoints : (EndpointHere wBuilt E0 ∧
      (wBuilt.initEndpoint E0 B).toOption.map (·.endpointAt 0) = some ⟨B, none, none, none⟩) ∧
    wQueued.checkReceiver E0 B = .ok () ∧ (wQueued.hasCall E0).toOption = some true := by
  unfold EndpointHere
  decide +kernel

/-- `call` by A of E0, with a transfer, on `wWaits`: the receiver is ready, and gets
the call at once. By B of E1 on `wIdle` and by A of E0 on `wSet`: `ReceiverReady` asks
nothing without a receiver, and the call joins the queue; the second wakes B. -/
theorem call :
    ((wWaits.lookupCall pA H0 COPY_E2).toOption.map (·.1.object) = some E0 ∧
      ReceiverReady wWaits 0 true ∧
      gives (wWaits.call pA H0 W 0 COPY_E2 true 4) 2 =
        some (.blocked, some ⟨.success, 65538, 0, 7, 8, 65539⟩)) ∧
    ((wIdle.endpointAt 1).receiver = none ∧
      (wIdle.call pB H1 W 0 none true 2).toOption.map (fun x => (x.2, x.1.queue 1)) =
        some (.blocked, [2])) ∧
    (wSet.endpointAt 0).receiver = none ∧
      (wSet.call pA H0 W 0 COPY_E2 true 4).toOption.map
        (fun x => (x.2, x.1.queue 0, (x.1.waitAt 2).kind)) = some (.blocked, [1], .none) := by
  unfold ReceiverReady QuotaRoom Capabilities.State.alive
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-- `call` by B of E1 on `wLeft`: the wait of the call has the entry of the process of
B, and the slots of the receive are still there. They are of different waits, so
`StateRepr.party` compares the two only while the thread waits in a receive. -/
theorem callLeft : (wLeft.replyAt 2).slots = some (2, 3) ∧
    (wLeft.waitAt 2).entries.map (·.process) = [3] ∧
    (wLeft.call pB H1 W 0 none true 2).toOption.map (fun x => (x.2, (x.1.waitAt 2).kind,
      (x.1.waitAt 2).entries.map (·.process), (x.1.replyAt 2).slots)) =
        some (.blocked, .call, [2], some (2, 3)) := by
  decide +kernel

/-- `receive` by B on E0 on `wIdle`, `wQueued` and `wRefused`: the checks pass, and
the quota of B's process, which is there, has room for a call with a transfer. The
receive blocks; takes the call of A; and refuses that of C, then takes that of A. -/
theorem receive : (∀ s ∈ [wIdle, wQueued, wRefused],
      (s.receiveChecks pB H0 2 3).toOption.map (·.object) = some E0 ∧
        (s.caps.objects.slot? .process 2).isSome ∧ QuotaRoom s.caps PB 2) ∧
    gives (wIdle.receive pB H0 0 2 3 true 2) 2 = some (.blocked, none) ∧
    gives (wQueued.receive pB H0 0 2 3 true 6) 1 =
      some (.results ⟨.success, 65538, 0, 7, 8, 65539⟩, none) ∧
    gives (wRefused.receive pB H0 0 2 3 true 6) 3 = some (.results
      ⟨.success, 65538, 0, 7, 8, 65539⟩, some (.status (.refused .staleReference))) := by
  unfold QuotaRoom
  decide +kernel

/-- `reply` by C on `wChain` ends the call of B, which gets the words. `settle` with
a timeout ends the call of A, delivered on `wChain` and queued on `wQueued`, and the
receive of B on `wWaits`; `reply_deleted` ends the first of them, and `drain_step` on
E0 each, while on E2 it finds none. -/
theorem ends :
    gives (wChain.reply pC 65538 W 8) 2 = some (.status .success, some ⟨.success, 7, 8, 0, 0, 0⟩) ∧
    gives (wChain.settle A .timeout 8) 1 = some (.settled, some (.status .timeout)) ∧
    gives (wQueued.settle A .timeout 6) 1 = some (.settled, some (.status .timeout)) ∧
    gives (wWaits.settle B .timeout 4) 2 = some (.settled, some (.status .timeout)) ∧
    gives (wChain.replyDeleted A 1 8) 1 = some (.settled, some (.status .peerClosed)) ∧
    gives (wChain.drainStep E0 8) 1 = some (.more, some (.status .peerClosed)) ∧
    gives (wQueued.drainStep E0 6) 1 = some (.more, some (.status .peerClosed)) ∧
    gives (wWaits.drainStep E0 4) 2 = some (.more, some (.status .peerClosed)) ∧
    gives (wChain.drainStep E2 8) 1 = some (.drained A, none) := by
  decide +kernel

end Krepi.Statements.Ipc.Witnesses
