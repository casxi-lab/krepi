module

public import Krepi.SpecProperties.Ipc.Invariants
public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.BudgetLedger.Invariants

/-!
# IPC: one invariant for the composed state

The state of `ipc` holds those of the capabilities component and of the composed
layer of the budget ledger. This module joins their invariants with those of `ipc`
into one, `State.Sound`, and states that the boot gives it, that the seven write
entries keep it, and that a step of a revocation keeps it once no wait in flight
goes through the subtree of its target. It is what the composer of the entries of
`ipc` relies on between two transactions
(`docs/domains/ipc-waits/ipc/contract.md`).

**The process of a thread.** Three invariants of
`Krepi.SpecProperties.Ipc.Invariants` read the owner of a thread slot in the object
table as the process of its thread: `State.OwnersDistinct`, `State.ReceiversWait`
and `State.RepliesHeld`, and with them `State.PartyRuns`. The owner of a thread is
the process that created it. So `State.Holds` is false on a state that holds two threads
which one process has created, and the kernel reaches such states. The definitions here take
the process of each thread as a parameter, `own`, and read it in the place of the
owner. The state does not hold it: who composes the entries gives it, as the state
of the creation does in its field `processOf`. The invariants that read no owner
are taken as they stand.

**The definitions.**

- `State.HomesDistinct`, `State.ReceiversWaitIn`, `State.RepliesHeldIn`,
  `State.PartyRunsIn` and `State.StepIn` restate the four and `State.Step` over
  `own`. `State.ReceiversWaitIn` asks one thing more, that the bound thread of an
  endpoint with a receiver is live.
- `State.InFlight` is a call or a receive that waits, and `State.InFlightHeld` says
  that each such wait stands on live capabilities of its own thread; and
  `State.TransfersListed` that the source of the transfer of a queued call is one of
  them.
- `State.ServersLive` and `State.ThreadPoolsAgree` are copies of two definitions of
  the refinement statements, whose modules import generated code, which this one
  does not. Each is equal to its original by its text.
- `State.Marked`, `State.Below` and `State.Through` name the target of a revocation,
  its subtree and the waits in flight that the revocation has to end.
- `State.left` is the state that a receive leaves when its composer does not write
  its result back: the calls that it refused have ended, each in a write set of its
  own.
- `Period` is a run of steps of `ipc` and of the other users of the budget ledger.

**What is not said.** The statements speak of the specification alone. No other
component is said to keep `State.Sound`: not the creation, the scheduler or the
lifecycle, nor an entry of the capabilities component other than the step of a
revocation. `State.Sound` holds states that no run of the kernel reaches. It says
nothing of the pause of a thread, of the wait sets, of the quotas from above, or of
the owner of the dispatch, and it does not say that the threads of the waits are
live. The revocation concerns calls and receives alone; the waits on
notifications and on wait sets are those of the `waits` component.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Entry EntryRef)

/-! ## The process of each thread -/

/-- The process of the thread of each thread slot, by slot number, none for a slot
without a thread. A parameter of the definitions below and no field of the state;
nothing here compares it with the object table. -/
abbrev Homes := Nat → Option ObjectRef

/-- **Homes distinct.** No two thread slots hold threads of the same process slot:
each process has one thread. `State.OwnersDistinct` with the process of a thread in
the place of its owner. It says nothing of whether a slot with a process holds a
live thread, nor that the process is live. -/
abbrev State.HomesDistinct (own : Homes) (s : State) : Prop :=
  ∀ i < s.threadCapacity, ∀ j < s.threadCapacity, own i ≠ none →
    (own i).map (·.slot) = (own j).map (·.slot) → i = j

/-- Whether the receiver of endpoint slot `i`, if any, waits in its receive:
`State.receiverWaits` with the process of the receiver in the place of its owner,
and with the reference of the bound thread live. The original compares the slot
number of that reference alone, so it holds also of a binding to an earlier thread
of the slot; a call would then be delivered to a thread that is not the server of
the endpoint. -/
def State.receiverWaitsIn (own : Homes) (s : State) (i : Nat) : Bool :=
  let e := s.endpointAt i
  e.receiver.all fun r =>
    r == e.bound.slot.toNat && s.liveThread e.bound && (s.waitAt r).kind == .receive &&
      s.waitsOn r i &&
      (s.waitAt r).entries.head?.any (fun x => (own r).any fun o =>
        o.slot == x.process && o.generation == x.epoch) &&
      (s.replyAt r).slots.isSome && (s.replyAt r).serving.isNone && e.first.isNone

/-- **Receivers wait.** The receiver of every endpoint slot waits in its receive
(`State.receiverWaitsIn`), and every thread that waits in a receive is the receiver
of the endpoint slot of its wait. `receive` establishes that the bound thread is
live, since it refuses any other thread than the bound one. -/
abbrev State.ReceiversWaitIn (own : Homes) (s : State) : Prop :=
  (∀ i < s.table.capacity .endpoint, s.receiverWaitsIn own i = true) ∧
    ∀ r < s.threadCapacity, (s.waitAt r).kind = .receive →
      (s.waitAt r).source.slot.toNat < s.table.capacity .endpoint ∧
        (s.endpointAt (s.waitAt r).source.slot.toNat).receiver = some r

/-- Whether the entry `e` of the table of process slot `p` keeps the rule of
replies: `State.replyHeld` with the process of the server of the call in the place
of its owner. -/
def State.replyHeldIn (own : Homes) (s : State) (p : Nat) (e : Entry) : Bool :=
  let c := e.object.slot.toNat
  let x := s.replyAt c
  (!(e.kind == .reply && e.filled) ||
      Capabilities.Rights.holds (Capabilities.kindRights .reply) e.rights.toNat) &&
    (!(e.state == .usable && e.kind == .reply && e.object == s.threadRef c) ||
      e.badge.toNat ≤ x.generation.toNat &&
        (e.badge != x.generation ||
          x.call == .delivered && (own (s.serverOf c)).any fun o =>
            o.slot.toNat == p && o.generation == e.epoch))

/-- **Replies held.** Every entry of every table keeps the rule of replies
(`State.replyHeldIn`): a reply capability holds REPLY alone, one of an earlier
generation completes no later call, and that of the present call lies in the table
of the process of its server. -/
abbrev State.RepliesHeldIn (own : Homes) (s : State) : Prop :=
  ∀ p < s.caps.tables.length, ∀ e ∈ s.caps.tables.getD p [], s.replyHeldIn own p e = true

/-- The premise of an entry by the party `p`: its thread is live, is that of the
dispatch and is running, and its process is the process of that thread. The dispatch
of the system call is to give it. -/
def State.PartyRunsIn (own : Homes) (s : State) (p : Party) : Prop :=
  s.liveThread p.thread = true ∧ s.dispatch.map (·.thread) = some p.thread.slot.toNat ∧
    (s.threadAt p.thread.slot.toNat).run = .running ∧ own p.thread.slot.toNat = some p.process

/-- A successful call of a write entry from `s` to `s'`: `State.Step` with
`State.PartyRunsIn` as the premise of the three entries that a party makes. The other
four take what `State.Step` gives them. -/
def State.StepIn (own : Homes) : WriteEntry → State → State → Prop
  | .call, s, s' =>
    ∃ p hd w d x sv now r, s.PartyRunsIn own p ∧ s.call p hd w d x sv now = .ok (s', r)
  | .receive, s, s' =>
    ∃ p hd d rs ts sv now r, s.PartyRunsIn own p ∧ s.receive p hd d rs ts sv now = .ok (s', r)
  | .reply, s, s' => ∃ p hd w now r, s.PartyRunsIn own p ∧ s.reply p hd w now = .ok (s', r)
  | e, s, s' => State.Step e s s'

/-! ## The waits in flight -/

/-- Thread slot `i` waits in a call or in a receive. A wait on a notification or on a
wait set and a sleep are not in flight here. -/
abbrev State.InFlight (s : State) (i : Nat) : Prop :=
  (s.waitAt i).kind = .call ∨ (s.waitAt i).kind = .receive

/-- **Waits in flight are held.** The endpoint of every wait in flight is live, and
the reference in the wait its present one; every entry of the wait is live and lies in
the table of the process of its thread; and the wait has a first entry, a capability
to that endpoint. So the endpoint has a capability for as long as a thread waits on
it.

A lookup gives it as the wait begins; no entry of `ipc` deletes a capability that a
wait of another thread stands on, and a revocation ends the waits through its subtree
before it deletes. The first part is what the refinement statements take as
`SourcesCurrent`. It says nothing of the rights of the entries, which the wait does
not read again; of the transfer of a queued call `State.TransfersListed` does. -/
abbrev State.InFlightHeld (own : Homes) (s : State) : Prop :=
  ∀ i < s.threadCapacity, s.InFlight i →
    isOk (s.table.resolve (s.waitAt i).source .endpoint) = true ∧
      (∀ e ∈ (s.waitAt i).entries, s.caps.live e = true ∧
        (own i).any (fun o => o.slot == e.process && o.generation == e.epoch) = true) ∧
      (s.waitAt i).entries.head?.any (fun e => (s.caps.deref? e).any fun x =>
        x.kind == .endpoint && x.object == (s.waitAt i).source) = true

/-- **Transfers are listed.** The source of the transfer of every queued call is an entry
of its wait, and the source of a move is not the first, the capability of the call itself.
So the delivery of a move, which deletes its source, deletes no capability that a wait in
flight still stands on: it takes the source out of the entries of the caller, and with
`State.InFlightHeld` the source lies in the caller's own table.

`call` establishes it: it puts the source behind the capability of the call and refuses a
move of the handle of the call. Boot check: yes, on the thread slots. -/
abbrev State.TransfersListed (s : State) : Prop :=
  ∀ c < s.threadCapacity, (s.replyAt c).call = .queued →
    (s.replyAt c).transfer.all (fun x => (s.waitAt c).entries.contains x.source &&
      (x.mode != .move || (s.waitAt c).entries.head? != some x.source)) = true

/-! ## The invariant of the composed state -/

/-- **Servers live.** The bound thread of the endpoint of every delivered call, its
server, is live. The definition `ServersLive` of the refinement statements. -/
abbrev State.ServersLive (s : State) : Prop :=
  ∀ c < s.threadCapacity, (s.replyAt c).call = .delivered →
    s.liveThread (s.endpointAt (s.waitAt c).source.slot.toNat).bound = true

/-- **One thread pool.** The object table of the ledger layer and that of the
capabilities state agree on the thread pool: on its number, by the number of the first
pool, on its capacity and on its slots. The definition `ThreadPoolsAgree` of the
refinement statements, of these two tables. -/
def State.ThreadPoolsAgree (s : State) : Prop :=
  s.ledger.state.table.first = s.caps.objects.first ∧
    s.ledger.state.table.capacity .thread = s.caps.objects.capacity .thread ∧
    ∀ i, s.ledger.state.table.slot? .thread i = s.caps.objects.slot? .thread i

/-- **Sound.** The invariant of the composed state for the processes `own` of the
threads: the state of `ipc`, of the capabilities component with its object table and of
the ledger layer are well formed, and the invariants of the last two hold; the two
object tables have one thread pool; and the invariants of `ipc` hold, those that read
the owner of a thread over `own`, with the waits in flight held, the transfers of the
queued calls listed and the servers of the delivered calls live.

Established by the boot (`BootSound`); preserved by each write entry (`StepSound`) and,
with no wait in flight through the subtree, by a step of a revocation
(`RevokeStepSound`). It is no premise of the refinement statements of the entries,
which take single conjuncts and others that it does not give. Boot check: yes, on the
state and `own`. -/
abbrev State.Sound (own : Homes) (s : State) : Prop :=
  (s.WellFormed ∧ s.caps.WellFormed ∧ s.caps.objects.WellFormed ∧ s.ledger.WellFormed) ∧
    (s.caps.Holds ∧ s.ledger.Holds ∧ s.ThreadPoolsAgree ∧ s.RootBooted) ∧
    (s.HomesDistinct own ∧ s.QueuesLinked ∧ s.ReceiversWaitIn own ∧ s.CallsWait ∧
      s.WaitsBlock ∧ s.ServingMatches ∧ s.LoansFollowCalls ∧ s.Acyclic ∧ s.RepliesHeldIn own) ∧
    s.InFlightHeld own ∧ s.TransfersListed ∧ s.ServersLive

/-! ## The subtree of a revocation -/

/-- The entry that `r` names is live and marked for revocation. A reference whose
entry is gone is not marked, whatever its slot holds now. -/
abbrev State.Marked (s : State) (r : EntryRef) : Prop :=
  s.caps.live r = true ∧ (s.caps.deref? r).any (·.revocation == .removing) = true

/-- The entry `e` is live and the reference `r` is in its path: `e` descends from `r`,
which is not below itself. -/
abbrev State.Below (s : State) (r e : EntryRef) : Prop :=
  s.caps.live e = true ∧ (s.caps.deref? e).any (·.path.contains r) = true

/-- Thread slot `i` waits in a call or in a receive through a capability below `r`:
that of its endpoint, or the source of the transfer of a queued call. -/
abbrev State.Through (s : State) (r : EntryRef) (i : Nat) : Prop :=
  s.InFlight i ∧ ∃ e ∈ (s.waitAt i).entries, s.Below r e

/-! ## The calls that a receive refuses -/

/-- The state after the calls that a receive on endpoint slot `i` refuses, at most
`n`: from the first of the queue on, each call whose delivery the checks refuse ended
with their error as its outcome, up to the first call whose checks pass or the end of
the queue. The state that `refusals` of the refinement statement of `receive` gives. -/
def State.afterRefusals (s : State) (i : Nat) : Nat → State
  | 0 => s
  | n + 1 =>
    match (s.endpointAt i).first with
    | none => s
    | some c =>
      match s.deliveryChecks c with
      | .ok () => s
      | .error e => (s.endQueued c (some (.status (.refused e))) none true).afterRefusals i n

/-- The state in which `receive`, with the arguments of `State.receive`, leaves the
kernel when its own result is not written back: that after the calls that it refused,
which it has written back one by one; and `s` when the receive gives an error or ends at
once. A receive could give an error after it has refused calls, for a full quota or an
owner of the dispatch that is not live: then this is not what it leaves, and the premises
of the statements on the code exclude it. No other entry writes anything back itself, so
what the others leave is `s`. -/
def State.left (s : State) (p : Party) (endpoint deadline replySlot transferSlot : UInt64)
    (served : Bool) (now : UInt64) : State :=
  match s.receive p endpoint deadline replySlot transferSlot served now,
      s.receiveChecks p endpoint replySlot transferSlot with
  | .ok _, .ok f =>
    if passed deadline now || !served then s
    else s.afterRefusals f.object.slot.toNat s.threadCapacity
  | _, _ => s

/-! ## The users of a budget and a period -/

/-- Whether thread slot `i` holds a live thread that can run: running or ready. -/
def State.runnable (s : State) (i : Nat) : Bool :=
  s.liveThread (s.threadRef i) && (s.threadAt i).run != .blocked

/-- **One user.** Of the live threads whose contexts belong to one thread, the owner of
the budget that they run on, at most one is not blocked: a lent context has one holder
that can run. -/
abbrev State.OneUser (s : State) : Prop :=
  ∀ i < s.threadCapacity, ∀ j < s.threadCapacity, s.runnable i = true → s.runnable j = true →
    s.contextOwner i = s.contextOwner j → i = j

/-- A period, a finite sequence of steps in any order: a write entry of `ipc`, with the
processes of the threads at that step; or a step of another component, which leaves the
ledger layer as it was or makes one transition `spawn`, `reap` or `account` of it, and
of which nothing else is assumed. -/
inductive Period : State → State → Prop
  | refl (s : State) : Period s s
  | ipc {s s' s'' : State} (own : Homes) (e : WriteEntry) :
      Period s s' → State.StepIn own e s' s'' → Period s s''
  | other {s s' s'' : State} : Period s s' →
      (s''.ledger = s'.ledger ∨ ∃ t ∈ [BudgetLedger.Transition.spawn, .reap, .account],
        BudgetLedger.Composed.StepBy t s'.ledger s''.ledger) → Period s s''

end Krepi.Spec.Ipc

namespace Krepi.SpecProperties.Ipc

open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef RevokeResult)

/-! ## The statements -/

/-- The state after the boot is sound, for every assignment of processes that gives no
two thread slots the same process slot: the composer names the process of the root's
thread, which the state after the boot does not hold.
Feature: `krepi.kernel.ipc`. -/
def BootSound : Prop :=
  ∀ (own : Homes) (s : State), s.HomesDistinct own → s.Boot → s.Sound own

/-- Each of the seven write entries keeps the state sound, from a call that succeeds
with the premises that its composer gives (`State.StepIn`), and for the same processes
of the threads. An entry that fails gives no state. It says nothing of the steps of the
other components, nor of a change of `own`.
Feature: `krepi.kernel.ipc`. -/
def StepSound : Prop :=
  ∀ (own : Homes) (e : WriteEntry) (s s' : State), s.Sound own → State.StepIn own e s s' →
    s'.Sound own

/-- A step of the revocation of `r` keeps a sound state sound, when `r` is live and
marked and no call and no receive waits through its subtree. The step writes the state of
the capabilities component alone, so every wait, reply record and loan is as it was; and
every capability that a wait in flight stands on is still live after it. A step that
completes the revocation leaves nothing below `r`. It does not say who ends the waits
through the subtree before the step, nor that a step succeeds.
Feature: `krepi.kernel.ipc`. -/
def RevokeStepSound : Prop :=
  ∀ (own : Homes) (s : State) (r : EntryRef) (caps' : Capabilities.State) (v : RevokeResult),
    s.Sound own → s.Marked r → (∀ i, ¬ s.Through r i) → s.caps.revokeStep r = .ok (caps', v) →
      let s' : State := { s with caps := caps' }
      s'.Sound own ∧
        (∀ i < s.threadCapacity, s.InFlight i →
          ∀ e ∈ (s.waitAt i).entries, s'.caps.live e = true) ∧
        (v = .complete → ∀ e, ¬ s'.Below r e)

/-- While `r` is live and marked, no write entry makes a thread wait through its
subtree: a thread that does so after the step did so before it. The lookups of a call
and of a receive refuse a capability with a marked ancestor. The mark is asked of the
state before the step; it says nothing of a later revocation of the same entry, nor of
the steps of other components.
Feature: `krepi.kernel.ipc`. -/
def NoNewThrough : Prop :=
  ∀ (own : Homes) (e : WriteEntry) (s s' : State) (r : EntryRef), s.Sound own → s.Marked r →
    State.StepIn own e s s' → ∀ i, s'.Through r i → s.Through r i

/-- In a sound state a budget has one user: of the live threads whose contexts belong to
one thread, at most one can run (`State.OneUser`). It does not say that the thread of the
dispatch charges that budget.
Feature: `krepi.kernel.ipc`. -/
def SoundOneUser : Prop := ∀ (own : Homes) (s : State), s.Sound own → s.OneUser

/-- Over a period from a sound state, in which the entries of `ipc` and the steps of the
other users of the ledger come in any order (`Period`), the total of each class stays:
its cap is as it was, and the holdings of all records and its unallocated holding add up
to it; and every loan matches the source of the thread that holds it. The states within
the period need not be sound. It says nothing of the holding of a single record, which a
`spawn` and a `reap` change.
Feature: `krepi.kernel.ipc`. -/
def PeriodKeepsTotals : Prop :=
  ∀ (own : Homes) (s s' : State), s.Sound own → Period s s' →
    (∀ k ∈ BudgetLedger.Class.all,
      s'.ledger.state.ledger.cap k = s.ledger.state.ledger.cap k ∧
        s'.ledger.state.holdingsOf k + (s'.ledger.state.ledger.unallocated.get k).toNat =
          s.ledger.state.ledger.cap k) ∧
      s'.ledger.LoansMatch

end Krepi.SpecProperties.Ipc
