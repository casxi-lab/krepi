module

public import Krepi.Statements.Ipc.Transactions

/-!
# IPC: what a transaction keeps, whatever its end

Three statements of one transaction of `ipc` (`transact`): a generated entry, with any
arguments, followed by the generated `finish`. Each holds for the six entries of `Op`,
for a composer that keeps the success of the entry or abandons it, and with the
fault-injection point of the commit armed or not:

- `LendingKeepsBudgets`: no loan, no withdrawal and no charge moves an amount, and a
  budget has one user;
- `OneOutcome`: a wait begins or ends at most once in a transaction, with one outcome,
  and an entry that comes after the end of a wait changes neither the state nor a
  saved context;
- `RevocationSettles`: the settlement with `Revoked` of a call or a receive through the
  subtree of a pending revocation, when it is done, takes that thread, and no other, out
  of the subtree, and no entry puts a thread into it.

**How they are used.** Each takes values that rest for a state, `Rests`, and gives
values that rest for the state after it, which `After` names: that of the specification
of the entry when the transaction is done, and the state before it when it is not, but
for the calls that a receive has refused and written back itself. So a run of
transactions is a chain of these statements, and the invariants of the state, of which
most premises of the refinement statements are parts, need no premise in between. What
a composer gives anew for each transaction is `Given`.

**What is assumed.** Five functions of the waits, as the statements of
`Krepi.Statements.Ipc.FromWaits`, which the target of that component proves of its own
generated definitions; and three functions of the scheduler, as those of
`Krepi.Statements.Ipc.Assumptions`, which nothing proves.

**What is not said.**

- Nothing is said of the steps of other components between two transactions: that they
  keep the values at rest and the state sound, that they change no wait in flight and
  put no thread into the subtree of a revocation. Nor of the values with which the boot
  begins; of a change of `own`, whose process a thread loses when it is reaped; or of
  `init_endpoint`.
- Nothing is said of a write set that an entry of `ipc` shares with other items. The
  settlement of a kill, a step of a drain and `reply_deleted` always share theirs, so a
  wait in flight that ends because its peer has gone or its thread is killed ends in a
  transition that is not covered here.
- The answer of an entry is related to the specification by its refinement statement;
  here only that of an entry that comes too late is stated.
- `settle` takes a thread and not the generation of its wait: that it ends the wait
  that the composer has found is for the composer, which finds and settles in one
  transition, and so is the order of two events that would end one wait.
- Who pays for the present dispatch is not stated: no invariant relates the owner in
  the dispatch to the context of the thread that runs.
- The revocation covers calls and receives. The scan of its composer also settles the
  waits on notifications and on wait sets, which are those of the waits component; and
  that the composer marks the target first, settles every thread through the subtree,
  and only then deletes, is its own rule.
-/

@[expose] public section

open Aeneas
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)

namespace Krepi.Statements.Ipc

/-! ## Budgets -/

/-- What the tables of the ledger hold of the budgets: of the record of each thread
slot the class, the ceiling and the holding of each class; and the unallocated holding
of each class. -/
def budgetsOf (l : ledger.Ledger) :
    List (BudgetLedger.Class × BudgetLedger.Class × BudgetLedger.PerClass UInt64) ×
      BudgetLedger.PerClass UInt64 :=
  (l.records.val.map fun x => let r := Ledger.recordOf x; (r.cls, r.ceiling, r.holdings),
    Ledger.amountsOf l.unallocated)

/-- The holdings of class `k` of all records of the ledger and its unallocated holding,
added up. -/
def totalOf (l : ledger.Ledger) (k : BudgetLedger.Class) : Nat :=
  (l.records.val.map fun x => (Ledger.recordOf x).holding k).sum +
    ((Ledger.amountsOf l.unallocated).get k).toNat

/-- **Lending keeps the budgets** (IPC-R07: "A context has one holder that runs, and no
credit is copied"). After any transaction the class, the ceiling and the holdings of
every record in the tables of the ledger, and its unallocated holdings, are those of
before; and of each class they add up to its cap, which stays. Of the live threads whose
contexts belong to one thread, at most one can run (`State.OneUser`); and a thread
without a delivered call is the owner of no loan, so that no thread runs on its budget
but itself.

It says nothing of the time charged to a budget, nor that a charge falls on the owner of
the context that ran.
Feature: `krepi.kernel.ipc`. -/
def LendingKeepsBudgets : Prop :=
  Usize64 → FromWaits.WaitsBegin → FromWaits.WaitsDeliver → FromWaits.WaitsComplete →
  FromWaits.WaitsSourceReady → FromWaits.CompletionWriteReturns →
  SchedulerBlock → SchedulerEnqueue → SchedulerRequeue →
  ∀ (own : Homes) (o : Op) (env : Env) (keep : Bool) (point : objects.FaultPoint) (x : Values)
    (s : State),
    Rests own x s → Given own o env x s →
    transact o env keep point x ⦃ _ done x' => ∃ s',
      Rests own x' s' ∧ After o keep point s done s' ∧
        budgetsOf x'.l = budgetsOf x.l ∧ x'.l.caps = x.l.caps ∧
        (∀ k ∈ BudgetLedger.Class.all,
          totalOf x'.l k = ((Ledger.amountsOf x.l.caps).get k).toNat) ∧
        s'.OneUser ∧
        ∀ c < s'.threadCapacity, (s'.replyAt c).call ≠ .delivered →
          ∀ i, (s'.ledger.state.recordAt i).source.all (·.owner.slot.toNat != c) ⦄

/-! ## Outcomes -/

/-- Whether the entry comes too late from the state `s`, for it finds no wait or call to
end: a settlement of a thread that is not live, or waits neither in a call nor in a
receive; the deletion of a reply capability, or a reply through one, when no delivered
call of a live caller has its generation. A reply whose lookup fails is among them. The
other three entries are never too late. -/
def Op.late (s : State) : Op → Prop
  | .settle thread _ _ => s.liveThread (refOf thread) = true → ¬ s.InFlight thread.slot.val
  | .replyDeleted caller generation _ =>
    ¬ (s.liveThread (refOf caller) = true ∧ (s.replyAt caller.slot.val).call = .delivered ∧
      (s.replyAt caller.slot.val).generation = word64 generation)
  | .reply replier handle _ _ =>
    ∀ f, s.caps.lookupFor (partyOf replier).process (word64 handle) .reply = .ok f →
      ¬ ((s.replyAt f.object.slot.toNat).call = .delivered ∧
        (s.replyAt f.object.slot.toNat).generation = f.badge)
  | .call .. | .receive .. | .drainStep .. => False

/-- What such an entry answers: a settlement none, for a thread that is not live the
error of its resolution; the deletion of a reply capability none; and a reply the error
of its lookup, or `ReplyGone`. -/
def Op.lateAnswer (s : State) : Op → Answer → Prop
  | .settle thread _ _, .settled r =>
    match r, s.resolveThread (refOf thread) with
    | .Ok .None, .ok _ => True
    | .Err e, .error y => ErrRel e y
    | _, _ => False
  | .replyDeleted .., .settled r => r = .Ok .None
  | .reply replier handle _ _, .returned (.Err e) =>
    match s.caps.lookupFor (partyOf replier).process (word64 handle) .reply with
    | .ok _ => e = .ReplyGone
    | .error y => ErrRel e (.ofCapability y)
  | _, _ => False

/-- Whether the entry is a receive. -/
def Op.receives : Op → Bool
  | .receive .. => true
  | _ => false

/-- **One outcome** (IPC-R08: "an outcome never changes afterwards"). After any
transaction each thread slot keeps the thread that it has, and exactly one of these
holds of it, told apart by the kind of its wait before and after:

- its wait, if any, and its saved context stay (`Stays`);
- the thread begins a call or a receive, at the next generation (`Begins`);
- the call or the receive in which it waits ends, and its saved context holds the
  results of the outcome that the specification gives it in this step, or stays for a
  kill (`Ends`);
- a call wakes it from its wait set (`Woken`).

Where a saved context is written, it is with the code of that outcome, once; the
context may refuse the write (`Handed`). A transaction that is not done leaves every
wait and every context as it was, but for the calls that a receive refused, which have
ended with their errors. And an entry that comes after the end of the wait or of the
call that it names (`Op.late`) answers so, and changes neither the state nor a saved
context.

Two outcomes are compared by name and not by their registers, since nothing says that
the codes of the composer differ. It says nothing of a wait on a notification or of a
sleep, but that no entry of `ipc` begins or ends one, nor in which order the composer
settles the events of one transition.
Feature: `krepi.kernel.ipc`. -/
def OneOutcome : Prop :=
  Usize64 → FromWaits.WaitsBegin → FromWaits.WaitsDeliver → FromWaits.WaitsComplete →
  FromWaits.WaitsSourceReady → FromWaits.CompletionWriteReturns →
  SchedulerBlock → SchedulerEnqueue → SchedulerRequeue →
  ∀ (own : Homes) (o : Op) (env : Env) (keep : Bool) (point : objects.FaultPoint) (x : Values)
    (s : State),
    Rests own x s → Given own o env x s →
    transact o env keep point x ⦃ a done x' => ∃ s',
      Rests own x' s' ∧ After o keep point s done s' ∧
        x'.contexts.val.length = x.contexts.val.length ∧
        (∀ i, Stays x x' s s' i ∨ Begins x x' s s' i ∨ Ends o env x x' s s' i ∨
          Woken o env x x' s s' i) ∧
        (done = false → ∀ i, Stays x x' s s' i ∨
          o.receives = true ∧ Ends o env x x' s s' i ∧
            ∃ e, (s'.threadAt i).results = some (.status (.refused e))) ∧
        (o.late s → o.lateAnswer s a ∧ s' = s ∧ x'.contexts = x.contexts) ⦄

/-! ## Revocation -/

/-- What the settlement of thread slot `c` with `Revoked` at `entry` leaves, when `c`
waits through the subtree of `r`:

- `r` is still marked, and the waits through its subtree are those of before but `c`;
- `c` has no wait and no call, is blocked and paused at `entry`, and has lent nothing; and
  its saved context holds the results of `Revoked`;
- if the call of `c` was delivered, its reply generation is the next one, so that its
  reply capability is old; and its server serves no call and borrows no context;
- every other thread keeps its ticket and its saved context, its call and its reply
  generation. -/
def RevokedAt (env : Env) (x x' : Values) (s s' : State) (r : EntryRef) (c : Nat)
    (entry : capabilities.EntryRef) : Prop :=
  (s'.Marked r ∧ ∀ i, s'.Through r i ↔ s.Through r i ∧ i ≠ c) ∧
    ((s'.waitAt c).kind = .none ∧ (s'.replyAt c).call = .none ∧
      (s'.threadAt c).run = .blocked ∧ (s'.waitAt c).pause = some (entryRefOf entry) ∧
      s'.ledger.lentAt c = none) ∧
    (∃ positions, Handed env x x' s c (.Revoked entry positions)) ∧
    ((s.replyAt c).call = .delivered →
      (s'.replyAt c).generation.toNat = (s.replyAt c).generation.toNat + 1 ∧
        (s'.replyAt (s.serverOf c)).serving = none ∧
        (s'.ledger.state.recordAt (s.serverOf c)).source = none) ∧
    ∀ i ≠ c, Stays x x' s s' i ∧ (s'.replyAt i).call = (s.replyAt i).call ∧
      (s'.replyAt i).generation = (s.replyAt i).generation

/-- **A revocation settles the waits through its subtree** (IPC-R10: a call or a receive
that waits through it "ends with `Revoked` in that transition, with its loans
withdrawn"). Let the capability `r` be live and marked for revocation.

- Let `c` wait in a call or a receive through a capability below `r`, of which `e` is
  the first. A settlement of `c` with `Revoked` at `e` is done when the composer keeps it
  and the point is not armed. When it is done, `c` alone has left the subtree
  (`RevokedAt`); when it is not, state and saved contexts are those of before.
- After a transaction of any entry, whoever waits through the subtree did so before it.
- Once nobody does and `r` is still marked, a step of the revocation deletes no
  capability that a call or a receive waits on.

So the settlements that are done, in any order, end after as many as there are waits
through the subtree. It does not say that the composer finds these waits, nor that a
transaction other than such a settlement keeps `r` live and marked, nor that each can be
made before the last settlement: `receive` takes `TransfersKept`, which the mark can make
false of a queued call with a transfer from the subtree.
Feature: `krepi.kernel.ipc`. -/
def RevocationSettles : Prop :=
  Usize64 → FromWaits.WaitsBegin → FromWaits.WaitsDeliver → FromWaits.WaitsComplete →
  FromWaits.WaitsSourceReady → FromWaits.CompletionWriteReturns →
  SchedulerBlock → SchedulerEnqueue → SchedulerRequeue →
  ∀ (own : Homes) (o : Op) (env : Env) (keep : Bool) (point : objects.FaultPoint) (x : Values)
    (s : State) (r : EntryRef),
    Rests own x s → Given own o env x s → s.Marked r →
    transact o env keep point x ⦃ _ done x' => ∃ s',
      Rests own x' s' ∧ After o keep point s done s' ∧
        (∀ c thread entry now, o = .settle thread (.Revoked entry) now →
          refOf thread = s.threadRef c → s.Through r c →
          (s.waitAt c).entries.find? (fun e => s.Below r e) = some (entryRefOf entry) →
          (keep = true → point.armed = false → done = true) ∧
            if done then RevokedAt env x x' s s' r c entry
            else s' = s ∧ x'.contexts = x.contexts) ∧
        (∀ i, s'.Through r i → s.Through r i) ∧
        (s'.Marked r → (∀ i, ¬ s'.Through r i) →
          ∀ caps' v, s'.caps.revokeStep r = .ok (caps', v) →
            ∀ i < s'.threadCapacity, s'.InFlight i →
              ∀ e ∈ (s'.waitAt i).entries, caps'.live e = true) ⦄

end Krepi.Statements.Ipc
