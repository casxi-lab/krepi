module

public import Krepi.Statements.Ipc.Call
public import Krepi.Spec.Ipc.Receive

/-!
# IPC: refinement of the receive

The statement of `ipc::receive`, a line of the entry table of the contract
(`docs/domains/ipc-waits/ipc/contract.md`), in relation to `State.receive`.

`receive` alone writes back. It takes the first call of the queue; one whose
delivery the checks refuse it ends with the error, writes that write set back
with the results of the caller into its saved context, and takes the next. The
call that it delivers, or its block, it leaves on the copies, as the other
entries do. What it returns is therefore in two parts, and the statement names
the state between them, which the specification does not name:

- `refusals` gives the calls refused, each with its error, and the state after
  the last of them, in the order and with the bound of `State.takeCall`;
- the tables that the entry returns stand for that state (`Written`), and are
  those that it took when it has refused none. What the relation does not show of
  them, `RecordsKept` and `RunKept` give with the copies of the call, which are
  empty: it holds also when the copies that the entry returns are discarded;
- with the copies and the buffer they stand for the state of the specification;
- the buffer holds the keys of the delivery or of the block alone, exactly: it
  was empty before, and each write-back empties it. Those of a refused call are
  gone, so that neither `State.receiveKeys`, which lists them, nor `Stages`
  serves here.

**Contexts.** The results of a refused call are not in the copies that the entry
returns, whose completion is none. `ContextsAfter` states them of the saved
contexts, as what `Completion::write` gives for them and not as the values of
registers: the write leaves a context that it refuses as it is.

**Errors after a write.** All errors are those of checks, which come before the
first call is taken, so an error leaves everything as it was, the tables among
it. As in `Krepi.Statements.Ipc.Call`, this rests on premises that exclude the
errors of the write phase. The statement takes, beside the relations and the
invariants of the specification:

- `AtRest`, that the entry begins a write set: the buffer and every copy are
  empty, no wait has completed, and the parts of the scheduler record and of the
  ledger without a slot are those of the last write-back. The entry would write
  anything else back with the first refused call. It gives the room, and that
  the lookups read what the state holds;
- of the receiver `Runs` and `NoPause`, and of the dispatch `DispatchOwnerLive`
  and `Times`, for its charge;
- `TransfersKept`, by which the two errors of a refusal in the code are those of
  the specification;
- `QuotaRoom` of the process of the receiver for each call in the queue, only
  when the checks of the receive have passed: a process whose table is full has
  no such room, and the receive refuses its slots (`SlotOccupied`). It is asked
  for every call of the queue, though the receive takes only the first that it
  does not refuse: which one that is depends on the state after each refusal;
- `BoundsWellFormed`, without which the write of a context can fail.

It takes nothing of the receiver of the endpoint, nor that the endpoint of a
waiting thread is the present one: the code reads the endpoint that its own
lookup gave, and the queue from there. The seven assumptions are those on the
functions of the waits and of the scheduler that the entry calls.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Statements.Ipc.Objects (refOf InPlace)
open Krepi.Statements.Ipc.Caps (keysOf)

namespace Krepi.Statements.Ipc

/-! ## The calls that a receive refuses -/

/-- The calls that a receive on endpoint slot `i` refuses from the state `s`, at
most `n`: from the first of the queue on, each thread slot with the error of the
checks of its delivery, up to the first call whose checks pass or the end of the
queue; and the state after the last of them, each ended with its error as its
outcome and its thread ready. -/
def refusals (s : State) (i : Nat) : Nat → List (Nat × IpcError) × State
  | 0 => ([], s)
  | n + 1 =>
    match (s.endpointAt i).first with
    | none => ([], s)
    | some c =>
      match s.deliveryChecks c with
      | .ok () => ([], s)
      | .error e =>
        let rest := refusals (s.endQueued c (some (.status (.refused e))) none true) i n
        ((c, e) :: rest.1, rest.2)

/-- The error `e` of a refused delivery is that of the outcome `error`, whose
code among `codes` is `code`: a source that is gone or a loan that is too deep.
The fields are named here, not by the function of the code that chooses them. -/
def RefusedWith (codes : ipc.Codes) (e : IpcError) (error : waits.DeliveryError) (code : U64) :
    Prop :=
  (e = .staleReference ∧ error = .StaleReference ∧ code = codes.stale_reference) ∨
    (e = .loanDepth ∧ error = .LoanDepth ∧ code = codes.loan_depth)

/-- The saved contexts `contexts'` after the calls `refused` have been refused
from the state `s`, by the numbers of the thread slots: the context of each
refused thread is what `Completion::write` gives on the one before, for the
completion of that thread with the outcome of its error, in the form of six
registers and with the code of the outcome; every other is as it was. A thread
slot beyond the contexts has none, and nothing is stated of it. -/
def ContextsAfter (bounds : context.Bounds) (codes : ipc.Codes) (s : State)
    (refused : List (Nat × IpcError)) (contexts contexts' : Slice context.Context) : Prop :=
  contexts'.val.length = contexts.val.length ∧
    ∀ j x, contexts.val[j]? = some x →
      match refused.lookup j with
      | none => contexts'.val[j]? = some x
      | some e =>
        ∃ thread error code x', refOf thread = s.threadRef j ∧ RefusedWith codes e error code ∧
          waits.records.Completion.write ⟨thread, .Refused error, .Six⟩ x bounds code = .ok x' ∧
          contexts'.val[j]? = some x'

/-! ## The entry -/

/-- What a receive returns is that of the specification: the block, or results,
by those that the outcome hands over. -/
def Returned : ipc.Returned → ReceiveReturn → Prop
  | .Blocked, .blocked => True
  | .Results o, .results results => resultsOf o = some results
  | .Blocked, .results _ => False
  | .Results _, .blocked => False

/-- `receive(receiver, endpoint, deadline, reply_slot, transfer_slot, served,
now)`: the error of `State.receive`, with nothing written; its results for a
receive that ends at once, with nothing written; or its results or block, for
one that takes the calls of the queue.

In the last case, with `f` what the lookup of the endpoint gives and `rest` the
state after the calls refused: the tables stand for `rest`, and are those of the
call when none is refused; the saved contexts of the threads refused hold their
errors; with the copies and the buffer the tables stand for the state of the
specification; the endpoint records, the reply records and the wait records are
those of the call or of live objects (`RecordsKept`), in the tables alone and with
the copies; the wait sets and the notifications stay, in the tables and in the
copies; there is no completion; and the keys of the buffer are exactly those of the
block on `rest` when its queue is empty, and otherwise those of the delivery of its
first call.

In every case the audit counts and the slice of the scheduler stay, and the
object table is written in place.
Feature: `krepi.kernel.ipc`. -/
def Receive : Prop :=
  Usize64 → WaitsBegin → WaitsDeliver → WaitsComplete → SchedulerBlock → SchedulerEnqueue →
  SchedulerRequeue → CompletionWriteReturns →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (T : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (s : State) (audit : objects.Audit)
    (contexts : Slice context.Context) (bounds : context.Bounds) (codes : ipc.Codes)
    (receiver : ipc.Party) (endpoint deadline replySlot transferSlot : U64) (served : Bool)
    (now : U64),
    let p := partyOf receiver
    let k := p.thread.slot.toNat
    let slots := (word64 replySlot, word64 transferSlot)
    let checked := s.receiveChecks p (word64 endpoint) slots.1 slots.2
    StateRepr I c w wc q l t ws .empty s → Caps.StateRepr T t ws .empty s.caps →
    AtRest c wc T q l ws → Runs s p → NoPause s k → DispatchOwnerLive s → Times s now.val →
    s.QueuesLinked → s.CallsWait → s.ServingMatches → s.LoansFollowCalls → s.ledger.LoansMatch →
    TransfersKept s →
    (∀ f, checked = .ok f → ∀ j ∈ s.queue f.object.slot.toNat,
      QuotaRoom s.caps p.process (if (s.replyAt j).transfer.isSome then 2 else 1)) →
    s.caps.WellFormed → s.caps.Holds → s.caps.objects.WellFormed → BoundsWellFormed bounds →
    ipc.receive I c w wc T q l t ws audit contexts bounds codes receiver endpoint deadline
        replySlot transferSlot served now
      ⦃ r I' c' w' wc' T' q' l' t' back ws' audit' contexts' =>
      InPlace t back ∧ audit' = audit ∧ q'.slice = q.slice ∧
        match r, s.receive p (word64 endpoint) (word64 deadline) slots.1 slots.2 served
          (word64 now) with
        | .Err e, .error y =>
          ErrRel e y ∧ I' = I ∧ w' = w ∧ T' = T ∧ t' = t ∧ contexts' = contexts ∧
            Same c c' wc wc' q q' l l' ws ws'
        | .Ok a, .ok (s', b) =>
          Returned a b ∧
            if passed (word64 deadline) (word64 now) || !served then
              s' = s ∧ I' = I ∧ w' = w ∧ T' = T ∧ t' = t ∧ contexts' = contexts ∧
                Same c c' wc wc' q q' l l' ws ws'
            else
              ∃ f, checked = .ok f ∧
                let i := f.object.slot.toNat
                let refused := (refusals s i s.threadCapacity).1
                let rest := (refusals s i s.threadCapacity).2
                Written I' w' T' q' l' t' rest ∧
                  RecordsKept I I' c c w w' wc wc s rest ∧
                  RunKept q { q' with copies := q.copies } s rest ∧
                  (refused = [] → I' = I ∧ w' = w ∧ t' = t ∧ Frame T T' q q' l l') ∧
                  ContextsAfter bounds codes s refused contexts contexts' ∧
                  (∃ B', StateRepr I' c' w' wc' q' l' t' ws' B' s' ∧
                    Caps.StateRepr T' t' ws' B' s'.caps) ∧
                  wc'.completion = none ∧ RunKept q q' s s' ∧
                  RecordsKept I I' c c' w w' wc wc' s s' ∧
                  w'.sets = w.sets ∧ w'.notifications = w.notifications ∧ SourcesKept wc wc' ∧
                  ∀ key, key ∈ keysOf ws' ↔ key ∈
                    match (rest.endpointAt i).first with
                    | none => blockKeys rest k i (deadlineKeys (rawWait w' wc' k).wait)
                    | some first => takeKeys rest p first i slots
        | _, _ => False ⦄

end Krepi.Statements.Ipc
