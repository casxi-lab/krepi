module

public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.Record
public import Krepi.Spec.Waits.Release

/-!
# Waits: refinement of the beginning, the delivery and the end of a wait

The statements that relate `begin`, `deliver`, `complete` and `source_ready` to
the functions of `Krepi.Spec.Waits.Record` and `Krepi.Spec.Waits.Release`. The IPC
component and the dispatch call these entries. The representation of the state is
that of `Krepi.Statements.Waits.Representation`, the premises are those of
`Krepi.Statements.Waits.Premises`, and the words for what is written and handed
over those of `Krepi.Statements.Waits.WriteSets`.

**Whether a wait has ended.** `complete` and `source_ready` give the thread to make
ready, or none. None does not say that no wait has ended: a wait that `Revoked` or
`Cancelled` ends gives none as well. So the statements read from the state before
the call whether one ends, by `State.pending` and `State.waitsOnEndpoint`, and not
from the thread that the entry gives.

`Krepi.Statements.Waits.Provided` has a second statement about each of these four
functions, without a state of the specification.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)

namespace Krepi.Statements.Waits

/-- `begin(thread, kind, endpoint, entry, transfer, deadline, now)`: the error of
`State.begin` with nothing written, or its state, with the thread waiting in a call
or a receive and, with a deadline, in the deadline table. The completion of the
copies stays. The statement does not say that the endpoint or an entry is live,
nor that the thread is in the queue of the endpoint: the IPC component writes
those links.
Feature: `krepi.kernel.waits`. -/
def Begin : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (thread : objects.ObjectRef) (kind : waits.IpcWait)
    (endpoint : objects.ObjectRef) (entry : capabilities.EntryRef)
    (transfer : Option capabilities.EntryRef) (deadline now : U64),
    let k := ipcWaitOf kind
    let keys := (s.beginKeys (refOf thread) k (refOf endpoint) (entryRefOf entry)
      (transfer.map entryRefOf) (word64 deadline) (word64 now)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → s.WellFormed → s.Holds → Room B keys 0 →
    waits.begin w wc t ws thread kind endpoint entry transfer deadline now
      ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.begin (refOf thread) k (refOf endpoint) (entryRefOf entry)
          (transfer.map entryRefOf) (word64 deadline) (word64 now) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok _, .ok s' =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `deliver(thread)`: the error of `State.deliver` with nothing written, or its
state, in which the call of the thread keeps the entry of its endpoint and not that
of its transfer. The completion of the copies stays. The statement says nothing of
the reply record or of the message, which are the IPC component's.
Feature: `krepi.kernel.waits`. -/
def Deliver : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (thread : objects.ObjectRef),
    let keys := (s.deliverKeys (refOf thread)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → Room B keys 0 →
    waits.deliver w wc t ws thread ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.deliver (refOf thread) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok _, .ok s' =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `complete(thread, generation, outcome)`, for an outcome `x` of the
specification that the outcome of the code stands for (`OutcomeRel`): the error of
`State.complete` with nothing written, or its state and the thread that it gives to
make ready. In the second case there are two:

- The wait of the thread is pending with the generation: it has ended, and the
  completion of the copies is that of this wait with the results of
  `State.resultsOf`, or none for `Cancelled`, which has no results. A wait on the
  wait set that `Revoked` ends hands over a success with the report, and every
  other wait that it ends the status `Revoked`.
- It is not, since the wait has ended or another has begun: nothing is written.

The statement does not say that the outcome fits the wait that it ends: the
composer chooses it.
Feature: `krepi.kernel.waits`. -/
def Complete : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (thread : objects.ObjectRef) (generation : U64)
    (outcome : waits.Outcome) (x : Outcome),
    let i := thread.slot.val
    let keys := (s.completeKeys (refOf thread) (word64 generation)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → OutcomeRel outcome x →
    s.WellFormed → s.Holds → NoticesCurrent s → Room B keys 0 →
    waits.complete w wc t ws thread generation outcome ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.complete (refOf thread) (word64 generation) x with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok o, .ok (s', ready) =>
          o.map refOf = ready ∧
            if s.pending i (word64 generation) = true then
              Wrote w wc wc' t ws ws' s s' keys ∧
                OptionRel (Handed s i) wc'.completion (s.resultsOf i x)
            else s' = s ∧ Same wc wc' ws ws'
        | _, _ => False ⦄

/-- `source_ready(endpoint, thread)`: the error of `State.sourceReady` with nothing
written, or its state and the thread that it gives to make ready. When the thread
waits on its wait set with the endpoint registered, the wait has ended, and the
completion of the copies is that of this wait, a success with the report in which
the position of the endpoint is ready, beside each notification whose word is not
0. Otherwise nothing is written.

The statement does not say that the endpoint is live, that the thread is its bound
thread, or that a call is queued on it, which the IPC component knows.
Feature: `krepi.kernel.waits`. -/
def SourceReady : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (endpoint thread : objects.ObjectRef),
    let i := thread.slot.val
    let keys := (s.sourceReadyKeys (refOf endpoint) (refOf thread)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → s.WellFormed → s.Holds →
    NoticesCurrent s → Room B keys 0 →
    waits.source_ready w wc t ws endpoint thread ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.sourceReady (refOf endpoint) (refOf thread) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok o, .ok (s', ready) =>
          o.map refOf = ready ∧
            match s.waitsOnEndpoint i (refOf endpoint) with
            | some p =>
              Wrote w wc wc' t ws ws' s s' keys ∧ ∃ d, wc'.completion = some d ∧
                Handed s i d ⟨.success, .report (s.reportOf i [p] [])⟩
            | none => s' = s ∧ Same wc wc' ws ws'
        | _, _ => False ⦄

end Krepi.Statements.Waits
