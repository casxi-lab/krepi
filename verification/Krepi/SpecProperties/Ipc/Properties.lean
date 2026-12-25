module

public import Krepi.SpecProperties.Ipc.Invariants
public import Krepi.Spec.Capabilities.Composed

/-!
# IPC: properties

The cross-cutting properties of the `ipc` component, each a proposition that
a theorem below `Krepi.Proofs.Ipc` proves, drawn from its requirements
(`docs/domains/ipc-waits/ipc/requirements.md`) and the sentences of its
contract that they restate:

1. `LoansKeepBudgets`: no write entry changes a holding of the ledger, so
   the total of the budgets stays the same while contexts are lent and
   withdrawn, and no credit is copied (IPC-R07; `Budget lending`).
2. `WalkBounded`: the walk of the check of a cycle visits at most its bound
   plus one threads and reads at most two items for each (IPC-R03; `Work
   bounds`).
3. `DrainTerminates`: a step of a drain that gives `more` lowers the number
   of the waits on the endpoint, which is at most the thread capacity, on an
   endpoint whose receiver, first queued call and served call are as the
   drain reads them (IPC-R09; `Release and peer closure`).
4. `WritesWithinKeys`: on a well-formed state where the invariants hold,
   and for `call` and `receive` where the capabilities are those of a
   reachable state of the composed layer of the capabilities component,
   each write entry that succeeds leaves every item outside the keys of its
   write set as it was (IPC-R11; `Check and execute`).
5. `OutcomesFinal`: a settlement of a thread whose call or receive has ended,
   a deletion of a reply capability of an ended call and a drain that is
   done write nothing, so a later event leaves an earlier outcome as it was
   (IPC-R08; `Settlement of a call`).
6. `RepliesOneShot`: a reply deletes its reply capability, which no later
   lookup finds, and raises the reply generation of the caller, as every
   other end of a delivered call does (IPC-R04; `Replies`).
7. `BadgesFromCapability`: on a well-formed state where the invariants
   hold, a call of a running party delivers, at once or through its reply
   record in the queue, the badge of the capability that its lookup finds
   and its words, and a receive of a running party serves the call that it
   takes from the queue of its endpoint and delivers those that the reply
   record of that call keeps, for every value of the words and the other
   arguments (IPC-R05; `Badges and sender identity`).

That a refused entry changes nothing holds by the types: an entry that fails
gives its error and no state, and `check_receiver` and `has_call` give no
state at all, so the caller keeps the state that it had (IPC-R11). Property
4 states what the types do not, that an entry that succeeds writes only the
items that its write set names. The module imports the invariants
(`Krepi.SpecProperties.Ipc.Invariants`), which properties 4 and 7 take as
premises, as the statements of preservation do: on a state where they hold,
the thread slot numbers that the endpoint slots, the thread slots and the
dispatch hold, the first and last call of a queue, the receiver, the served
call, the links of a queue and the current thread, are below the thread
capacity, and every loan is to the slot of a bound thread, each below
$2^{32}$, so the reference that the budget-ledger layer forms of it names
the slot of its key. The thread that an endpoint is bound to is a reference
that the well-formed state does not bound (`Endpoint.shaped`), and the
thread of a party is an argument: the statements that read the slot of the
thread of a party take `State.PartyRuns`, whose live thread and dispatch put
it within the thread pool.

It imports the composed layer of the capabilities component
(`Krepi.Spec.Capabilities.Composed`) for one more premise of the parts of
property 4 for `call` and `receive`, as the capabilities specification
states its own property: their delivery of a move deletes the source, and
the deletion of the last capability of an endpoint or a notification
releases the object as `release` of the objects component does, which
clears the quota record of its slot. That record is clear only by an
invariant of the objects layer, which the composed layer of the
capabilities component keeps on every state that it reaches, so the write
leaves the record as it was on those states alone. The other five entries
write the capabilities component only in the deletion of the reply
capability by `reply`, which releases no object.
-/

@[expose] public section

namespace Krepi.SpecProperties.Ipc

open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)

/-- A successful call of a write entry from `s` to `s'`, with any arguments. -/
def Writes (s s' : State) : Prop :=
  (∃ ep t, s.initEndpoint ep t = .ok s') ∨
    (∃ p hd w d x sv now r, s.call p hd w d x sv now = .ok (s', r)) ∨
    (∃ p hd d rs ts sv now r, s.receive p hd d rs ts sv now = .ok (s', r)) ∨
    (∃ p hd w now r, s.reply p hd w now = .ok (s', r)) ∨
    (∃ t o now r, s.settle t o now = .ok (s', r)) ∨
    (∃ c g now r, s.replyDeleted c g now = .ok (s', r)) ∨
    ∃ ep now r, s.drainStep ep now = .ok (s', r)

/-- The holdings of the ledger: the unallocated holding of each class and the
holding of each class of every budget record. -/
def holdings (s : State) : BudgetLedger.PerClass UInt64 × List (BudgetLedger.PerClass UInt64) :=
  (s.ledger.state.ledger.unallocated, s.ledger.state.records.map (·.holdings))

/-- **Loans keep the budgets** (IPC-R07: "A context has one holder that runs,
and no credit is copied"; `Budget lending`). Each write entry that succeeds
keeps the unallocated holding of each class and the holding of each class of
every budget record: a loan, its withdrawal and the charges of the scheduler
move no credit, so the total of the budgets is the same while contexts are
lent.
Feature: `krepi.kernel.ipc`. -/
def LoansKeepBudgets : Prop := ∀ s s' : State, Writes s s' → holdings s' = holdings s

/-- **The walk is bounded** (IPC-R03: "The check takes at most the thread
capacity less one steps, each of two reads"; `Work bounds`). The walk from
any thread within `n` steps visits at most `n + 1` threads and reads at most
two items for each, the thread slot and the endpoint slot of its call; the
check of a cycle walks `walkBound` steps, the thread capacity less one.
Feature: `krepi.kernel.ipc`. -/
def WalkBounded : Prop :=
  ∀ (s : State) (n : Nat) (t : ObjectRef),
    (s.walkPath n t).length ≤ n + 1 ∧ (s.walkReads n t).length ≤ 2 * (n + 1)

/-- The waits on endpoint slot `i`: the thread slots with a live call on it or
a receive on it. -/
def drainMeasure (s : State) (i : Nat) : Nat :=
  ((List.range s.threadCapacity).filter fun c =>
    (s.waitAt c).source.slot.toNat == i &&
      ((s.replyAt c).call != .none || (s.waitAt c).kind == .receive)).length

/-- Whether the endpoint `ep` is as a step of its drain reads it: its receiver
waits in a receive on it without a call, the first of its queue has a queued
call on it, and the call that its bound thread serves is on it, each a
thread slot below the thread capacity. -/
def drainReady (s : State) (ep : ObjectRef) : Bool :=
  let i := ep.slot.toNat
  let e := s.endpointAt i
  let on (c : Nat) : Bool := c < s.threadCapacity && (s.waitAt c).source.slot.toNat == i
  e.receiver.all (fun r =>
      on r && (s.waitAt r).kind == .receive && (s.replyAt r).call == .none) &&
    e.first.all (fun c => on c && (s.replyAt c).call == .queued) &&
    (s.servedCall? ep i).all on

/-- **The drain terminates** (IPC-R09: "the queued calls, the waiting receiver
and the served call of an endpoint each end with `PeerClosed` in the steps of
the destruction"; `Release and peer closure`). A step of `drain_step` that
gives `more` on an endpoint as it reads it ends one wait on the endpoint and
starts none, so the number of the waits on it, at most the thread capacity,
falls; the invariants of the component keep the endpoint as the drain reads
it after each step, so the drain gives `drained` within the thread capacity
plus one steps. A call made between the steps adds no wait: the owner of the
endpoint is not alive from the start of its destruction, so the composer
passes the endpoint as not served and the call ends at once with
`PeerClosed`.
Feature: `krepi.kernel.ipc`. -/
def DrainTerminates : Prop :=
  ∀ (s s' : State) (ep : ObjectRef) (now : UInt64), drainReady s ep = true →
    s.drainStep ep now = .ok (s', .more) →
      drainMeasure s' ep.slot.toNat < drainMeasure s ep.slot.toNat ∧
        drainMeasure s ep.slot.toNat ≤ s.threadCapacity

/-- **Writes within their keys** (IPC-R11; `Check and execute`, "A write set
names every item that the operation writes"). On a well-formed state where
the functional invariants hold, each write entry that succeeds leaves every
item outside the keys of its write set as it was. The premises are those of
the statements of preservation: on other states a slot number of $2^{32}$ or
more in an endpoint slot, the dispatch or a loan names, in the reference
that the budget-ledger layer forms of it, another slot than its key. The
parts of `call` and `receive` take as well that the capabilities are those
of a reachable state of the composed layer of the capabilities component:
a move that they deliver may release an endpoint or a notification at its
last capability, whose release clears the quota record of its slot, and
that record is clear already on those states alone.
Feature: `krepi.kernel.ipc`. -/
def WritesWithinKeys : Prop :=
  (∀ (s s' : State) ep t, s.WellFormed → s.Holds → s.initEndpoint ep t = .ok s' →
      State.SameOutside (initEndpointKeys ep) s s') ∧
    (∀ (s s' : State) p hd w d x sv now r, s.WellFormed → s.Holds →
      (∃ c : Capabilities.Composed, Capabilities.Composed.Reachable c ∧ c.state = s.caps) →
      s.call p hd w d x sv now = .ok (s', r) →
        State.SameOutside (s.callKeys p hd w d x sv now) s s') ∧
    (∀ (s s' : State) p hd d rs ts sv now r, s.WellFormed → s.Holds →
      (∃ c : Capabilities.Composed, Capabilities.Composed.Reachable c ∧ c.state = s.caps) →
      s.receive p hd d rs ts sv now = .ok (s', r) →
        State.SameOutside (s.receiveKeys p hd d rs ts sv now) s s') ∧
    (∀ (s s' : State) p hd w now r, s.WellFormed → s.Holds →
      s.reply p hd w now = .ok (s', r) → State.SameOutside (s.replyKeys p hd w now) s s') ∧
    (∀ (s s' : State) t o now r, s.WellFormed → s.Holds → s.settle t o now = .ok (s', r) →
      State.SameOutside (s.settleKeys t o now) s s') ∧
    (∀ (s s' : State) c g now r, s.WellFormed → s.Holds →
      s.replyDeleted c g now = .ok (s', r) →
        State.SameOutside (s.replyDeletedKeys c g now) s s') ∧
    ∀ (s s' : State) ep now r, s.WellFormed → s.Holds → s.drainStep ep now = .ok (s', r) →
      State.SameOutside (s.drainStepKeys ep) s s'

/-- **Outcomes are final** (IPC-R08: "an outcome never changes afterwards";
`Settlement of a call`). A settlement of a live thread with no call and no
receive gives `none`, and the deletion of a reply capability whose call is
not delivered at that generation gives `none`, each writing nothing; and a
step of a drain that gives `drained` writes nothing.
Feature: `krepi.kernel.ipc`. -/
def OutcomesFinal : Prop :=
  (∀ (s : State) t o now i, s.resolveThread t = .ok i → (s.replyAt i).call = .none →
      (s.waitAt i).kind ≠ .receive → s.settle t o now = .ok (s, .none)) ∧
    (∀ (s : State) c g now i, s.resolveThread c = .ok i →
      ((s.replyAt i).call ≠ .delivered ∨ (s.replyAt i).generation ≠ g) →
      s.replyDeleted c g now = .ok (s, .none)) ∧
    ∀ (s s' : State) ep now b, s.drainStep ep now = .ok (s', .drained b) → s' = s

/-- **Replies are one-shot** (IPC-R04: "A reply with it ends the call, wakes
the caller with the two words and deletes the capability, so a second reply
fails in its lookup. Every other end of the call raises the generation";
`Replies`). A reply that succeeds finds the reply capability of a delivered
call at the caller's generation, raises that generation and leaves the
caller without a call, and no later lookup of its handle finds a capability;
a settlement and a deletion of the reply capability that end a delivered
call raise the generation too.
Feature: `krepi.kernel.ipc`. -/
def RepliesOneShot : Prop :=
  (∀ (s s' : State) p hd w now r, s.reply p hd w now = .ok (s', r) →
      (s'.caps.lookupFor p.process hd .reply).toOption = none ∧
        ∃ f, s.caps.lookupFor p.process hd .reply = .ok f ∧
          (s.replyAt f.object.slot.toNat).call = .delivered ∧
          (s'.replyAt f.object.slot.toNat).generation =
            (s.replyAt f.object.slot.toNat).generation + 1 ∧
          (s'.replyAt f.object.slot.toNat).call = .none) ∧
    (∀ (s s' : State) t o now i, s.resolveThread t = .ok i → (s.replyAt i).call = .delivered →
      s.settle t o now = .ok (s', .settled) →
        (s'.replyAt i).generation = (s.replyAt i).generation + 1) ∧
    ∀ (s s' : State) c g now, s.replyDeleted c g now = .ok (s', .settled) →
      (s'.replyAt c.slot.toNat).generation = g + 1

/-- **Badges come from the capability** (IPC-R05: "a call whose words hold
the badge of another client's capability is delivered with the badge of the
caller's own capability and its words unchanged"; `Badges and sender
identity`). On a well-formed state where the invariants hold, a call of a
running party that blocks gives the receiver that waits, at once, the badge
of the capability that the lookup of the call finds and the words of the
call; a call that queues keeps that badge and those words in the caller's
reply record; and a receive of a running party that delivers a call takes it
from the queue of the endpoint that the lookup of the receive finds, serves
it, and gives the badge and the words that the reply record of that call
keeps. Each holds for every value of the words, the deadline, the transfer
and the time, so no argument of the request is taken into the badge. The
receive takes the premise that its composer gives, `State.PartyRuns`, as
the call does: it serves the call in the slot of the receiver's thread, and
that premise puts the slot within the thread pool, which the well-formed
state does not give of the thread that an endpoint is bound to.
Feature: `krepi.kernel.ipc`. -/
def BadgesFromCapability : Prop :=
  (∀ (s s' : State) p hd w d x sv now f src r, s.WellFormed → s.Holds → s.PartyRuns p →
      s.lookupCall p hd x = .ok (f, src) →
      (s.endpointAt f.object.slot.toNat).receiver = some r →
      s.call p hd w d x sv now = .ok (s', .blocked) →
        ∃ rh th, (s'.threadAt r).results = some (.received rh f.badge w th)) ∧
    (∀ (s s' : State) p hd w d x sv now f src, s.WellFormed → s.Holds → s.PartyRuns p →
      s.lookupCall p hd x = .ok (f, src) →
      (s.endpointAt f.object.slot.toNat).receiver = none →
      s.call p hd w d x sv now = .ok (s', .blocked) →
        (s'.replyAt p.thread.slot.toNat).call = .queued ∧
          (s'.replyAt p.thread.slot.toNat).badge = f.badge ∧
          (s'.replyAt p.thread.slot.toNat).words = w) ∧
    ∀ (s s' : State) p hd d rs ts sv now rh b w th, s.WellFormed → s.Holds → s.PartyRuns p →
      s.receive p hd d rs ts sv now = .ok (s', .results (.received rh b w th)) →
        ∃ f c, s.caps.lookupFor p.process hd .receive = .ok f ∧
          c ∈ s.queue f.object.slot.toNat ∧ c < s.threadCapacity ∧
          (s.replyAt c).call = .queued ∧ (s'.replyAt p.thread.slot.toNat).serving = some c ∧
          (s.replyAt c).badge = b ∧ (s.replyAt c).words = w

end Krepi.SpecProperties.Ipc
