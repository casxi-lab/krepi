module

public import Krepi.Statements.Ipc.Premises
public import Krepi.Spec.Ipc.Call

/-!
# IPC: refinement of the call

The statement of `ipc::call`, a line of the entry table of the contract
(`docs/domains/ipc-waits/ipc/contract.md`), and `Same`, by which the statements
of the write entries say that an entry has written nothing. `call` is a write
entry on the copies of a write set: it writes no table, and returns the object
table as it was. The statement relates it to `State.call` in its four results:

- an error, that of the specification, which the code gives by the same order of
  checks, with nothing written;
- an end at once, with `Timeout` or `PeerClosed`, with nothing written;
- a delivery at once to the receiver that waits;
- a call that joins the queue, and may wake the bound thread.

A call that blocks leaves copies and a buffer that stand for the state of the
specification. What the relation does not show of it is stated beside it: the
tables under the copies stay (`Frame`); the scheduling state of a thread that does
not change in the specification stays (`RunKept`); the endpoint records, the reply
records and the wait records are those of before or of live objects
(`RecordsKept`); the wait sets and the notifications stay (`SourcesKept`); and the
keys added to the buffer are those of `directKeys` or of `queuedKeys`. A call that
wakes the bound thread takes it out of the queues of its notifications: then the
wait sets keep what they have registered (`SetsKept`), and nothing is stated of
the notifications, their words among them.

**Results.** A delivery at once completes the wait of the receiver, and the
completion in the copies hands over the results that the specification writes
(`Completed`). A call that joins the queue completes no wait of this component,
and the results of the specification stay. The one completion that it can leave
is that of the bound thread on its wait set, which the specification does not
write as results. The statement gives it as `WaitsSourceReady` does: a success in
the form of six registers, whose report has the bit of the first position at
which the thread has registered the endpoint. The other bits of the report belong
to the waits.

**Errors after a write.** Once the checks have passed, the code writes the reply
record of the caller and then calls entries of other components, each of which
can give an error. That an error leaves everything as it was holds since the
premises exclude those errors, not since the code undoes a write. For this the
statement takes, beside the relations and the invariants of the specification:

- `Caps.Stored` beside `Caps.StateRepr`: the lookups read the capability tables
  without the buffer, so the write set in progress must not have changed them.
  It also gives that a reference resolves alike on both object tables;
- that the copies hold no completion: a call that joins the queue would leave it
  there, and a delivery or a wake would replace it;
- of the caller, `Runs` and `NoPause`; and of the dispatch, `DispatchOwnerLive`
  and `Times`, for the charge of its stop;
- of the endpoint, once its lookup has succeeded, `ReceiverReady`, for the
  delivery, though a call that ends at once makes none: it is a condition on the
  thread that waits, whatever the deadline of the call; and `CallRoom`, once the
  specification lets the call block.

`ReceiverWaits` and `SourcesCurrent` make the records that the code reads those
of the specification: the first that of the receiver, the second those of the
walk of the call graph. `SetWaiterBound` and `WaitSetsLinked` are for the bound
thread that waits on its wait set. The five assumptions are those on the
functions of the waits and of the scheduler that the entry calls.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (Kept)

namespace Krepi.Statements.Ipc

/-- An entry has written nothing: the copies of this module and of the waits,
the scheduler record and the ledger, each with its copies, and the buffer are
as they were. The statements of the entries that take the capability tables or
write tables back name those beside it. -/
def Same (c c' : ipc.IpcCopies) (wc wc' : waits.WaitCopies) (q q' : scheduler.RunQueues)
    (l l' : ledger.Ledger) (ws ws' : objects.WriteSet) : Prop :=
  c' = c ∧ wc' = wc ∧ q' = q ∧ l' = l ∧ ws' = ws

/-- `call(caller, endpoint, message, deadline, transfer, served, now)`: the
results of `State.call` for a call that ends at once, or its error, with nothing
written; or, for a call that blocks, its state.

In the last case, with `f` what the lookup of the endpoint gives and `src` that
of the source of the transfer, there are two:

- The endpoint has the receiver `v`: the wait sets and the notifications stay;
  the completion is that of `v`, with its results; the buffer keeps its items
  but for the copies of those of the delivery in the capabilities component;
  and the keys added are those of `directKeys` and at most one of a run queue.
- It has none: the results of every thread stay, and the buffer keeps its items.
  When the call wakes the bound thread, the completion is that of this thread, a
  success in the form of six registers with the position of the endpoint in its
  report, the wait sets keep what they have registered, and the keys added are
  those of `queuedKeys` and `wokenKeys` and at most one of a run queue. Otherwise
  the wait sets and the notifications stay, there is no completion, and the keys
  added are those of `queuedKeys`.
Feature: `krepi.kernel.ipc`. -/
def Call : Prop :=
  Usize64 → WaitsBegin → WaitsComplete → WaitsSourceReady → SchedulerBlock → SchedulerEnqueue →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (T : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (caller : ipc.Party) (endpoint : U64) (message : Std.Array U64 2#usize) (deadline : U64)
    (transfer : Option ipc.Transfer) (served : Bool) (now : U64),
    let p := partyOf caller
    let k := p.thread.slot.toNat
    let x := transfer.map transferArgOf
    let looked := s.lookupCall p (word64 endpoint) x
    let result :=
      s.call p (word64 endpoint) (wordsOf message) (word64 deadline) x served (word64 now)
    StateRepr I c w wc q l t ws B s → Caps.StateRepr T t ws B s.caps → Caps.Stored T t s.caps →
    wc.completion = none → Runs s p → NoPause s k → DispatchOwnerLive s → Times s now.val →
    s.QueuesLinked → s.CallsWait → s.ServingMatches → s.LoansFollowCalls → s.ledger.LoansMatch →
    ReceiverWaits s → SourcesCurrent s → SetWaiterBound s → WaitSetsLinked I c w wc s →
    s.caps.WellFormed → s.caps.Holds → s.caps.objects.WellFormed →
    (∀ f src, looked = .ok (f, src) → ReceiverReady s f.object.slot.toNat x.isSome) →
    (∀ f src s', looked = .ok (f, src) → result = .ok (s', .blocked) →
      CallRoom w wc s p f (heldTransfer s p src x) deadline B) →
    ipc.call I c w wc T q l t ws caller endpoint message deadline transfer served now
      ⦃ r c' wc' T' q' l' t' back ws' =>
      TableKept t t' back ∧
        match r, result with
        | .Err e, .error y => ErrRel e y ∧ T' = T ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok (.Results o), .ok (s', .ended results) =>
          resultsOf o = some results ∧ s' = s ∧ T' = T ∧ Same c c' wc wc' q q' l l' ws ws'
        | .Ok .Blocked, .ok (s', .blocked) =>
          (∃ B', StateRepr I c' w wc' q' l' t ws' B' s' ∧ Caps.StateRepr T' t ws' B' s'.caps) ∧
            Frame T T' q q' l l' ∧ RunKept q q' s s' ∧ RecordsKept I I c c' w w wc wc' s s' ∧
            ∃ f src, looked = .ok (f, src) ∧
              let i := f.object.slot.toNat
              let begun := deadlineKeys (rawWait w wc' k).wait
              match (s.endpointAt i).receiver with
              | some v =>
                let delivered := capsKeys (deliverKeysOf s p v (heldTransfer s p src x))
                SourcesKept wc wc' ∧ Completed s s' wc'.completion ∧
                  (∃ d, wc'.completion = some d ∧ d.thread.slot.val = v) ∧
                  Kept ws ws' delivered ∧
                  Stages ws ws' (directKeys w wc s k v i delivered begun) 1
              | none =>
                let bound := (s.endpointAt i).bound
                (∀ j, (s'.threadAt j).results = (s.threadAt j).results) ∧ Kept ws ws' [] ∧
                  if wokenBySet s f.object bound then
                    SetsKept w wc wc' ∧
                      (∃ (thread registered : objects.ObjectRef) (p : Nat) (report : U64),
                        refOf thread = bound ∧ refOf registered = f.object ∧
                          registeredAt w wc thread registered = some p ∧ report.val.testBit p ∧
                          wc'.completion = some ⟨thread, .Success
                            (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]), .Six⟩) ∧
                      Stages ws ws'
                        (queuedKeys s k i begun ++ wokenKeys w wc bound.slot.toNat) 1
                  else
                    SourcesKept wc wc' ∧ wc'.completion = none ∧
                      Stages ws ws' (queuedKeys s k i begun) 0
        | _, _ => False ⦄

end Krepi.Statements.Ipc
