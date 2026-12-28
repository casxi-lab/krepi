module

public import Krepi.Statements.Ipc.Assumptions
public import Krepi.SpecProperties.Ipc.Invariants
public import Krepi.SpecProperties.BudgetLedger.Invariants

/-!
# IPC: the premises of the entries

The premises that the statements of the entries of `ipc` take beside the
representation of the state (`EndpointsRepr`, `StateRepr`, `Caps.StateRepr`),
each under one name. A statement lists the premises that it takes one by one,
and the documentation of each says what it states and which entries take it.
The others are `Caps.Stored`, `AtRest`, the room in the buffer and, for `call`,
that the copies hold no completion.

**What they are for.** Without one of them there is a call on which the code
and the specification differ, on which the code does not return, or which ends
with an error after it has written. The statements say that an entry which
gives an error leaves everything as it was; that rests on these premises: they
exclude the errors of the write phase, and no statement says that the code
undoes a write.

**What establishes them.** No theorem gives any of them yet for the states
that the entries reach. They fall to the components that compose the entries
of `ipc`: the dispatch, which passes the running thread and the time, and
begins `receive` in a new write set; the creation, which initializes an
endpoint; the scheduler, which chooses the dispatch and its owner; and the
lifecycle, which drains an endpoint before it releases the endpoint or its
bound thread. Those that speak of the state between two entries are to be
invariants of the composed state.

**Taken from the specifications.** The statements take these invariants as
they stand, without a name of their own here:

- `State.QueuesLinked`, in `call`, `receive` and `drain_step`;
- `State.CallsWait`, `State.LoansFollowCalls` and, of the composed layer of the
  budget ledger, `Composed.LoansMatch`, in every write entry but
  `init_endpoint`; and `State.ServingMatches`, in those but `reply`;
- of the capabilities component `State.WellFormed`, in `call`, `receive` and
  `reply`; `State.Holds`, in `call` and `receive`, whose delivery installs,
  reserves and commits in one write set, so that the premises of the later
  steps are to hold in the states between; and its `State.LinksMatch` and
  `State.UsageCovers` alone in `reply`;
- `ObjectTable.WellFormed` of the object table of the state, in `call` and
  `receive`.

Those of `ipc` are proved to hold after the boot and to be preserved, but
preserved under the whole of `State.Holds` of `ipc`, three of whose conjuncts
fail on states that the kernel reaches, since they read the owner of a thread
slot as the process of the thread (`docs/domains/ipc-waits/ipc/proof.md`,
Premises). `State.Sound` (`Krepi.SpecProperties.Ipc.Composition`) states them with
the processes of the threads as a parameter instead, and the statements of a
composition take it. The statements of the entries take neither that `State.Holds`
nor a conjunct that reads the owner: `ReceiverWaits` and `ReceiveHeld` are what they need of
`State.ReceiversWait`, and `Runs` of `State.PartyRuns`, without that reading.

`WaitSetLinked` and `BoundsWellFormed`, of which two premises speak, are those
of `Krepi.Statements.Ipc.Assumptions`, where an assumption takes each.
-/

@[expose] public section

open Aeneas
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef Kind)
open Krepi.Statements.Ipc.Objects (tableOf)

namespace Krepi.Statements.Ipc

/-! ## The object table -/

/-- A reference to an object of the kind `k` resolves on the object table `t` of
the code exactly when it resolves on that of the state, which the write set in
progress would leave. The code reads the table alone, not the buffer; the two
agree while the write set has neither occupied nor released a slot of the pool.
Of threads `init_endpoint`, `settle`, `reply_deleted` and `drain_step` take it,
and of endpoints `drain_step`, `check_receiver` and `has_call`; `call` and
`reply` have it from `Caps.Stored`, and `receive` from its empty buffer. It is
for the composer of the write set to keep. -/
def SameLive (t : objects.ObjectTable) (s : State) (k : Kind) : Prop :=
  ∀ r, isOk ((tableOf t).resolve r k) = isOk (s.table.resolve r k)

/-- `endpoint` is the present reference of a live endpoint in the state. The
premise of `init_endpoint`, which stores the reference without resolving it:
the record of another reference would read as cleared. The creation, which
occupies the slot in the same write set, is to give it. -/
def EndpointHere (s : State) (endpoint : ObjectRef) : Prop :=
  isOk (s.table.resolve endpoint .endpoint) = true

/-! ## The party and the dispatch -/

/-- The thread of `p` is live, is that of the dispatch and is running:
`State.PartyRuns` without its last conjunct, which reads the owner of the
thread. The premise of `call`, `receive` and `reply`. The dispatch of the system
call passes the running thread. -/
def Runs (s : State) (p : Party) : Prop :=
  s.liveThread p.thread = true ∧ s.dispatch.map (·.thread) = some p.thread.slot.toNat ∧
    (s.threadAt p.thread.slot.toNat).run = .running

/-- Thread slot `i` is not paused. The premise of `call` and `receive` on the
thread that calls: `waits::begin` refuses a paused thread, where the
specification clears the pause. Of the threads that wait `StateRepr` states it.
The dispatch is to settle a pause before the thread runs again. -/
def NoPause (s : State) (i : Nat) : Prop := (s.waitAt i).pause = none

/-- The owner of the context of the dispatch is a live thread. The premise of
every write entry but `init_endpoint`, each of which may charge the dispatch:
the code gives the error of the scheduler, and the specification that of the
ledger. The scheduler takes the owner from `ledger::available`; it has no
specification. -/
def DispatchOwnerLive (s : State) : Prop :=
  ∀ d, s.dispatch = some d → s.liveThread d.owner = true

/-- A thread that is running is that of the dispatch. The premise of `settle`,
`reply_deleted` and `drain_step`, whose withdrawal may end at a running thread:
the code then charges the present dispatch, whatever its thread. `call`,
`receive` and `reply` charge the thread that makes them alone, whose dispatch
`Runs` states. It is for the scheduler to keep, which has no specification. -/
def RunningIsCurrent (s : State) : Prop :=
  ∀ i < s.threadCapacity, (s.threadAt i).run = .running → s.dispatch.map (·.thread) = some i

/-- The times of the ledger at `now`: the period is from 1 tick to below
$2^{62}$ ticks, and `now` from the epoch to below $2^{63}$; and with a dispatch,
its start is not later than `now`, and the `spent` of the record of its owner,
the `spent` of the class ledger of the class of that record and the `cpu` of its
thread are at most the start less the epoch, 0 for a start before the epoch. The
premise of every write entry but `init_endpoint`: these are the conditions of
`LedgerChargeIf` and `LedgerAvailable`, under which no sum and no product of the
code leaves 64 bits. They are for the clock, the boot of the ledger and the
scheduler to give; no theorem bounds the spent ticks by the start of a dispatch
yet. -/
def Times (s : State) (now : Nat) : Prop :=
  let L := s.ledger.state.ledger
  1 ≤ L.P ∧ L.P < 2 ^ 62 ∧ L.E ≤ now ∧ now < 2 ^ 63 ∧
    ∀ d, s.dispatch = some d →
      let owner := s.ledger.state.recordAt d.owner.slot.toNat
      let since := d.since.toNat
      since ≤ now ∧ owner.spent.toNat ≤ since - L.E ∧
        (L.classes.get owner.cls).spent.toNat ≤ since - L.E ∧
        (s.ledger.state.recordAt d.thread).cpu.toNat ≤ since - L.E

/-! ## Endpoints, receivers and calls -/

/-- The receiver of every endpoint slot waits in a receive on that slot and has
named its two slots. The premise of `call`, which delivers to the receiver, and
of `drain_step`, which ends its receive: the code finds no receiver in a record
without the two slots, where the specification reads them as 0. It is the first
part of `State.ReceiversWait` without the conjunct that reads the owner of the
receiver and without those that no entry needs. `receive` establishes it; no
theorem says so without the owner yet. -/
def ReceiverWaits (s : State) : Prop :=
  ∀ i < s.table.capacity .endpoint, ∀ r, (s.endpointAt i).receiver = some r →
    (s.waitAt r).kind = .receive ∧ s.waitsOn r i = true ∧ (s.replyAt r).slots.isSome

/-- A thread that waits in a receive is the receiver of the endpoint slot of its
wait: the second part of `State.ReceiversWait` but for its bound on the slot
number. The premise of `settle`, which ends the receive: the code clears the
receiver of that endpoint whoever it is, and the specification only the thread
that it settles. `receive` establishes it; no theorem gives it on the states of
the kernel yet. -/
def ReceiveHeld (s : State) : Prop :=
  ∀ r < s.threadCapacity, (s.waitAt r).kind = .receive →
    (s.endpointAt (s.waitAt r).source.slot.toNat).receiver = some r

/-- The endpoint of a thread that waits in a call or in a receive is live, and
the reference in its wait the present one. The premise of `call`, `settle`,
`reply_deleted` and `drain_step`, which read the endpoint of the wait of a
thread: the code reads that of an earlier reference as cleared, and the
specification reads it by its slot. The lookup of `call` and of `receive` gives
it when the wait begins, and the lifecycle is to drain an endpoint before it
releases it. -/
def SourcesCurrent (s : State) : Prop :=
  ∀ i < s.threadCapacity, (s.waitAt i).kind = .call ∨ (s.waitAt i).kind = .receive →
    isOk (s.table.resolve (s.waitAt i).source .endpoint) = true

/-- The server of every delivered call, the bound thread of its endpoint, is
live. The premise of `settle`, `reply_deleted` and `drain_step`, whose withdrawal
begins at the server: `ledger::withdraw` resolves it, and gives an error where
the specification reads the thread by its slot. In `reply` the server is the
replier. The lifecycle is to drain the endpoints of a thread before it releases
the thread. -/
def ServersLive (s : State) : Prop :=
  ∀ c < s.threadCapacity, (s.replyAt c).call = .delivered →
    s.liveThread (s.endpointAt (s.waitAt c).source.slot.toNat).bound = true

/-! ## Transfers and quotas -/

/-- The transfer of every queued call has well-formed rights, and the checks of
the delivery of a queued call give no other error than a source that is gone
(`StaleReference`) and a loan that is too deep (`LoanDepth`). The premise of
`receive`: the code cuts the rights to 8 bits and names every other failure of
a transfer as the first of the two errors, where the specification gives the
error itself. `call` checks the transfer when it queues it; no theorem says that
the other components keep it until the delivery. -/
def TransfersKept (s : State) : Prop :=
  ∀ c < s.threadCapacity, (s.replyAt c).call = .queued →
    (∀ x, (s.replyAt c).transfer = some x →
      Capabilities.Rights.wellFormed x.rights.toNat = true) ∧
    ∀ e, s.deliveryChecks c = .error e → e = .staleReference ∨ e = .loanDepth

/-- The quota record of the process slot of `p` in the capabilities state `a` has
room for `n` more capability slots: the ordinary usage and `n` are at most the
limit; a slot number that the table does not hold satisfies it. The premise of
`receive`, on its process, for the items of each queued call, 1 or with a
transfer 2, and of `call` within `ReceiverReady`: a delivery that exceeds the
quota gives an error after its first writes. `State.UsageCovers` bounds the usage
from below alone, and no theorem gives a bound from above. -/
def QuotaRoom (a : Capabilities.State) (p : ObjectRef) (n : Nat) : Prop :=
  ∀ slot, a.objects.slot? .process p.slot.toNat = some slot →
    let item := slot.record.get .capabilitySlots
    item.ordinary.toNat + n ≤ item.limit.toNat

/-- The receiver of endpoint slot `i`, if any, can take a call at once, with a
transfer if `transfer`: it serves no call; and with the process of the first
entry of its wait and with the reply slot and the transfer slot that it named,
the process is live, the reply slot is a slot of its table that is free to fill,
and its quota has room for the items of the delivery; with a transfer the
transfer slot is another slot, also free to fill. The premise of `call`, whose
delivery otherwise gives an error after its first writes. `receive` checks the
slots when it begins, and while the receiver waits nothing fills its table, since
a process has one thread. -/
def ReceiverReady (s : State) (i : Nat) (transfer : Bool) : Prop :=
  ∀ v, (s.endpointAt i).receiver = some v → (s.replyAt v).serving = none ∧
    ∀ e, (s.waitAt v).entries.head? = some e →
      ∀ rs ts, (s.replyAt v).slots = some (rs, ts) →
        let p := s.processOf e
        s.caps.alive p ∧ rs.toNat < s.caps.slots ∧ s.caps.checkTarget p rs.toNat = .ok () ∧
          QuotaRoom s.caps p (if transfer then 2 else 1) ∧
          (transfer = true →
            rs ≠ ts ∧ ts.toNat < s.caps.slots ∧ s.caps.checkTarget p ts.toNat = .ok ())

/-! ## Bound threads that wait on their wait set -/

/-- When the thread slot of the bound thread of an endpoint holds a thread that
waits on its wait set with that endpoint registered, the bound thread is live. The
premise of `call`, which wakes it: the code resolves the reference of the bound
thread and wakes nobody when it is not live, and the specification reads the
thread by its slot. The dispatch has `check_receiver` accept the thread before it
calls `wait_set_add` of the waits, which does not check it; no theorem relates the
two components yet. -/
def SetWaiterBound (s : State) : Prop :=
  ∀ i < s.table.capacity .endpoint,
    let bound := (s.endpointAt i).bound
    ∀ endpoints, (s.waitAt bound.slot.toNat).kind = .waitSet endpoints →
      endpointRef s i ∈ endpoints → s.liveThread bound = true

/-- The wait set of the bound thread of every endpoint, by the reference that
the code reads for the endpoint, is linked in the waiter queues
(`WaitSetLinked`). The premise of `call`, for the assumption `WaitsSourceReady`,
where the end of the wait of the bound thread takes it out of the queue of each
notification that it has registered. The waits component states the like of its
specification (`State.SourcesDistinct`, `State.WaiterQueuesLinked`,
`State.RegistrationsLinked`), and of the records of the code on its own generated
types (`Krepi.Statements.Waits.WaitSetsLinked`). -/
def WaitSetsLinked (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (s : State) : Prop :=
  ∀ i < s.table.capacity .endpoint, WaitSetLinked w wc (rawEndpoint I c i).bound

end Krepi.Statements.Ipc
