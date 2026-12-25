module

public import Krepi.Statements.Ipc.Call

/-!
# IPC: refinement of the entries that end a wait

The statements of `ipc::reply`, `ipc::settle`, `ipc::reply_deleted` and
`ipc::drain_step`, four lines of the entry table of the contract
(`docs/domains/ipc-waits/ipc/contract.md`), in relation to `State.reply`,
`State.settle`, `State.replyDeleted` and `State.drainStep`. Each is a write
entry on the copies of a write set that ends at most one wait, a call or a
receive; it writes no table, and returns the object table as it was.

**What a success leaves.** The copies and the buffer stand for the state of the
specification. The completion hands over the results of the thread whose wait
ended, and is none where the specification writes no results, for a kill
(`Completed`). The tables under the copies stay (`Frame'`), as do the
scheduling state of a thread that does not change in the specification
(`RunKept`), the wait sets and the notifications (`SourcesKept`), and the endpoint
records, the reply records and the wait records but of live objects
(`RecordsKept`). The keys
added to the buffer are those of `endKeys`, or of `replyKeys`. `Ended` states
this of the three entries that do not take the capability tables.

**The capability tables.** `settle`, `reply_deleted` and `drain_step` do not take
them, so their relation is `StateRepr` alone. They keep every item of the buffer
as it was, and the keys that they add are not those of an entry of a table, of
counts or of a process slot. The tables of a composer, which the buffer has not
to name again, therefore still stand for the capabilities state, which none of
the three changes; the statements do not conclude it.

**Errors after a write.** As in `Krepi.Statements.Ipc.Call`, that an error leaves
everything as it was rests on premises that exclude the errors of the write
phase. All four take the relation; `DispatchOwnerLive` and `Times`, for a charge
and for the credit of a thread made ready; `State.CallsWait`,
`State.LoansFollowCalls` and `Composed.LoansMatch`, by which the withdrawal of
the code, along the calls, is that of the specification, along the loans; and
`Room` for the keys, only of a call that the specification accepts and that
writes. Beside these:

- `reply` takes the relation of the capability tables with `Caps.Stored`, as
  `call` does; `Runs` of the replier, whose withdrawal therefore ends at the
  replier itself; and of the capabilities state what the close of a reply
  capability needs, that it is well formed, `State.LinksMatch` and
  `State.UsageCovers`. Such a capability counts for no object, so its close
  releases none and takes no premise on the owners.
- `settle`, `reply_deleted` and `drain_step` may withdraw a chain of loans. They
  take `SameLive` of threads, `State.ServingMatches`, `SourcesCurrent`,
  `ServersLive` and, since the last thread withdrawn may run, `RunningIsCurrent`.
- `settle` takes `ReceiveHeld`, for the end of a receive.
- `drain_step` takes `SameLive` of endpoints, `State.QueuesLinked` and
  `ReceiverWaits`, for the wait that it finds. It does not take that the queue is
  empty while the endpoint has a receiver: both sides end the receive first.

**An earlier completion.** None of the four takes, as `call` does, that the copies
hold no completion: the end of a wait puts its own in the place of one that they
hold, by none for a kill, and the statements say so. The results of the earlier
wait are then lost. That a write set ends at most one wait is for its composer to
keep.

`reply_deleted` gives no error on either side. `drain_step` is one step; that a
drain ends is stated of the specification, not here. The three assumptions of
each are those on the functions of the waits and of the scheduler that it calls.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (Kept)

namespace Krepi.Statements.Ipc

/-! ## `ipc::reply` -/

/-- `reply(replier, reply, message, now)`: the state and the results of
`State.reply`, or its error with nothing written. With `f` what the lookup of
the reply capability gives, the completion of a success is that of the caller,
the thread of `f`, with its results; the buffer keeps its items but for the
copies of those of the close in the capabilities component; and the keys added
are those of `replyKeys` and at most one of a run queue.
Feature: `krepi.kernel.ipc`. -/
def Reply : Prop :=
  Usize64 → WaitsComplete → SchedulerEnqueue → SchedulerRequeue →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (T : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (replier : ipc.Party) (reply : U64) (message : Std.Array U64 2#usize) (now : U64),
    let p := partyOf replier
    let h := word64 reply
    let looked := s.caps.lookupFor p.process h .reply
    let result := s.reply p h (wordsOf message) (word64 now)
    StateRepr I c w wc q l t ws B s → Caps.StateRepr T t ws B s.caps → Caps.Stored T t s.caps →
    Runs s p → DispatchOwnerLive s → Times s now.val →
    s.CallsWait → s.LoansFollowCalls → s.ledger.LoansMatch →
    s.caps.WellFormed → s.caps.LinksMatch → s.caps.UsageCovers →
    (∀ f x, looked = .ok f → result = .ok x → Room B (replyKeys w wc s p h f) 1) →
    ipc.reply I c w wc T q l t ws replier reply message now
      ⦃ r c' wc' T' q' l' t' back ws' =>
      TableKept t t' back ∧
        match r, result with
        | .Err e, .error y => ErrRel e y ∧ T' = T ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok (.Results o), .ok (s', results) =>
          resultsOf o = some results ∧
            (∃ B', StateRepr I c' w wc' q' l' t ws' B' s' ∧ Caps.StateRepr T' t ws' B' s'.caps) ∧
            Frame T T' q q' l l' ∧ RunKept q q' s s' ∧ RecordsKept I I c c' w w wc wc' s s' ∧
            SourcesKept wc wc' ∧ Completed s s' wc'.completion ∧
            Kept ws ws' (capsKeys (s.caps.closeKeys p.process h)) ∧
            ∃ f, looked = .ok f ∧
              (∃ d, wc'.completion = some d ∧ d.thread.slot.val = f.object.slot.toNat) ∧
              Stages ws ws' (replyKeys w wc s p h f) 1
        | _, _ => False ⦄

/-! ## The entries without the capability tables -/

/-- What the end of the wait of thread slot `i` leaves, from the state `s` to
`s'`: copies and a buffer that stand for `s'`; the completion of that thread
with its results, or none where the results of every thread stay; the tables
under the copies, the scheduling states of the threads that do not change, the
wait sets, the notifications and the items of the buffer as they were, and the
endpoint, reply and wait records but of live objects; and added to the buffer the keys
`keys.1` and at most `keys.2` of run queues. -/
def Ended (I : ipc.Ipc) (c c' : ipc.IpcCopies) (w : waits.Waits) (wc wc' : waits.WaitCopies)
    (q q' : scheduler.RunQueues) (l l' : ledger.Ledger) (t : objects.ObjectTable)
    (ws ws' : objects.WriteSet) (s s' : State) (i : Nat) (keys : List Objects.Key × Nat) : Prop :=
  (∃ B', StateRepr I c' w wc' q' l' t ws' B' s') ∧ Completed s s' wc'.completion ∧
    (∀ d, wc'.completion = some d → d.thread.slot.val = i) ∧
    Frame' q q' l l' ∧ RunKept q q' s s' ∧ RecordsKept I I c c' w w wc wc' s s' ∧
    SourcesKept wc wc' ∧ Kept ws ws' [] ∧ Stages ws ws' keys.1 keys.2

/-- `settle(thread, outcome, now)`: the state of `State.settle` for a thread that
has a live call or waits in a receive, with a completion exactly when the
outcome has results; none with nothing written for any other thread; or its
error, with nothing written.
Feature: `krepi.kernel.ipc`. -/
def Settle : Prop :=
  Usize64 → WaitsComplete → SchedulerEnqueue → SchedulerRequeue →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) (thread : objects.ObjectRef)
    (outcome : ipc.SettleOutcome) (now : U64),
    let i := thread.slot.val
    let o := outcomeOf outcome
    let keys := endKeys w wc s i o.wakes
    let result := s.settle (refOf thread) o (word64 now)
    StateRepr I c w wc q l t ws B s → SameLive t s .thread →
    DispatchOwnerLive s → RunningIsCurrent s → Times s now.val →
    s.CallsWait → s.ServingMatches → s.LoansFollowCalls → s.ledger.LoansMatch →
    ReceiveHeld s → SourcesCurrent s → ServersLive s →
    (∀ s', result = .ok (s', .settled) → Room B keys.1 keys.2) →
    ipc.settle I c w wc q l t ws thread outcome now ⦃ r c' wc' q' l' t' back ws' =>
      TableKept t t' back ∧
        match r, result with
        | .Err e, .error y => ErrRel e y ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok .None, .ok (s', .none) => s' = s ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok .Settled, .ok (s', .settled) =>
          Ended I c c' w wc wc' q q' l l' t ws ws' s s' i keys ∧
            wc'.completion.isSome = o.results.isSome
        | _, _ => False ⦄

/-- `reply_deleted(caller, generation, now)`: the state of `State.replyDeleted`
for a live caller whose call is delivered at the generation, with a completion;
none with nothing written otherwise. Neither side gives an error.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeleted : Prop :=
  Usize64 → WaitsComplete → SchedulerEnqueue → SchedulerRequeue →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) (caller : objects.ObjectRef)
    (generation now : U64),
    let i := caller.slot.val
    let keys := endKeys w wc s i true
    let result := s.replyDeleted (refOf caller) (word64 generation) (word64 now)
    StateRepr I c w wc q l t ws B s → SameLive t s .thread →
    DispatchOwnerLive s → RunningIsCurrent s → Times s now.val →
    s.CallsWait → s.ServingMatches → s.LoansFollowCalls → s.ledger.LoansMatch →
    SourcesCurrent s → ServersLive s →
    (∀ s', result = .ok (s', .settled) → Room B keys.1 keys.2) →
    ipc.reply_deleted I c w wc q l t ws caller generation now ⦃ r c' wc' q' l' t' back ws' =>
      TableKept t t' back ∧
        match r, result with
        | .Ok .None, .ok (s', .none) => s' = s ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok .Settled, .ok (s', .settled) =>
          Ended I c c' w wc wc' q q' l l' t ws ws' s s' i keys ∧ wc'.completion.isSome
        | _, _ => False ⦄

/-- `drain_step(endpoint, now)`: the state of `State.drainStep` after the end of
one wait on the endpoint, that of `drained?`, with a completion; the reference
of the bound thread with nothing written when none remains; or its error, with
nothing written.
Feature: `krepi.kernel.ipc`. -/
def DrainStep : Prop :=
  Usize64 → WaitsComplete → SchedulerEnqueue → SchedulerRequeue →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) (endpoint : objects.ObjectRef) (now : U64),
    let result := s.drainStep (refOf endpoint) (word64 now)
    StateRepr I c w wc q l t ws B s → SameLive t s .thread → SameLive t s .endpoint →
    DispatchOwnerLive s → RunningIsCurrent s → Times s now.val →
    s.QueuesLinked → s.CallsWait → s.ServingMatches → s.LoansFollowCalls → s.ledger.LoansMatch →
    ReceiverWaits s → SourcesCurrent s → ServersLive s →
    (∀ s' i, result = .ok (s', .more) → drained? s (refOf endpoint) = some i →
      Room B (endKeys w wc s i true).1 (endKeys w wc s i true).2) →
    ipc.drain_step I c w wc q l t ws endpoint now ⦃ r c' wc' q' l' t' back ws' =>
      TableKept t t' back ∧
        match r, result with
        | .Err e, .error y => ErrRel e y ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok (.Drained b), .ok (s', .drained b') =>
          refOf b = b' ∧ s' = s ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok .More, .ok (s', .more) =>
          ∃ i, drained? s (refOf endpoint) = some i ∧
            Ended I c c' w wc wc' q q' l l' t ws ws' s s' i (endKeys w wc s i true) ∧
            wc'.completion.isSome
        | _, _ => False ⦄

end Krepi.Statements.Ipc
