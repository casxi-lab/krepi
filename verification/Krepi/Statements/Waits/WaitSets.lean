module

public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.WaitSet

/-!
# Waits: refinement of the entries on wait sets

The statements that relate `check_source`, `wait_set_add`, `wait_set_remove`,
`sources` and `wait_set_wait` to the functions of `Krepi.Spec.Waits.WaitSet`. The
representation of the state is that of `Krepi.Statements.Waits.Representation`,
the premises are those of `Krepi.Statements.Waits.Premises`, and the words for
what is written are those of `Krepi.Statements.Waits.WriteSets`.

A position is checked by the entries and not a premise: a number of four or more
gives `InvalidPosition` on both sides.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf)

namespace Krepi.Statements.Waits

/-- `check_source(caller, position, handle)`: the source of `State.checkSource`,
its kind, its object and the entry of the capability, or its error. It takes the
capability tables and no record of the waits, so the premise speaks of the
capabilities state alone, and it writes nothing. The statement does not say that
the caller lives, nor, of an endpoint, that the caller is its bound thread, which
the IPC component checks.
Feature: `krepi.kernel.waits`. -/
def CheckSource : Prop :=
  Usize64 →
  ∀ (tables : capabilities.Tables) (t : objects.ObjectTable) (s : State)
    (caller : waits.Party) (position handle : U64),
    Caps.Stored tables t s.caps →
    waits.check_source tables t caller position handle ⦃ r t' back =>
      TableKept t t' back ∧
        Agrees (sourceOf · = ·) errorOf r
          (s.checkSource (partyOf caller) (word64 position) (word64 handle)) ⦄

/-- `wait_set_add(caller, position, source)`: the error of `State.waitSetAdd` with
nothing written, or its state, with the source at the position and in no queue. The
wait set of an earlier thread of the slot goes, with all that it had registered.
The completion of the copies stays.

The statement holds for every source, whether or not `check_source` gave it, and
says nothing of the capability that it names.
Feature: `krepi.kernel.waits`. -/
def WaitSetAdd : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (caller : waits.Party) (position : U64) (source : waits.Source),
    let p := partyOf caller
    let x := sourceOf source
    let keys := (s.waitSetAddKeys p (word64 position) x).map itemKey
    StateRepr w wc t ws B s → PartyLive s p → Room B keys 0 →
    waits.wait_set_add w wc t ws caller position source ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.waitSetAdd p (word64 position) x with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok _, .ok s' =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `wait_set_remove(caller, position)`: the error of `State.waitSetRemove` with
nothing written, or its state, with the position free. The completion of the
copies stays. The statement does not say whether the object of the source is
live.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemove : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (caller : waits.Party) (position : U64),
    let p := partyOf caller
    let keys := (s.waitSetRemoveKeys p (word64 position)).map itemKey
    StateRepr w wc t ws B s → PartyLive s p → Room B keys 0 →
    waits.wait_set_remove w wc t ws caller position ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.waitSetRemove p (word64 position) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok _, .ok s' =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `sources(caller)`: at each of the four positions the endpoint of
`State.sources`, the one that the caller has registered there when it is live, and
none at a position that is free, that registers a notification or whose endpoint
is not live. It writes nothing and gives no error. The statement does not say
whether a call is queued on an endpoint, which the caller of the entry asks of the
IPC component.
Feature: `krepi.kernel.waits`. -/
def Sources : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (caller : waits.Party),
    let p := partyOf caller
    StateRepr w wc t ws B s → SameLive t s .endpoint → PartyLive s p →
    waits.sources w wc t caller ⦃ r t' back =>
      TableKept t t' back ∧ r.val.map (·.map refOf) = s.sources p ⦄

/-- `wait_set_wait(caller, deadline, queued, now)`, with `queued` the positions
whose endpoint has a queued call: the error of `State.waitSetWait` with nothing
written; its results for a call that returns at once, success with the report of
the ready and the removed positions, or `Timeout`; or its state for one that
blocks. A call that returns at once writes the wait set of the caller when it
reports a position removed, and otherwise leaves the copies and the buffer as they
were. The completion of the copies stays in every case.

The answers `queued` are an input: the statement does not say that they are those
of the IPC component.
Feature: `krepi.kernel.waits`. -/
def WaitSetWait : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (tables : capabilities.Tables)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (caller : waits.Party) (deadline : U64) (queued : Std.Array Bool 4#usize) (now : U64),
    let p := partyOf caller
    let keys := (s.waitSetWaitKeys p (word64 deadline) queued.val (word64 now)).map itemKey
    StateRepr w wc t ws B s → Caps.Stored tables t s.caps → s.PartyRuns p →
    s.WellFormed → s.Holds → NoticesCurrent s → Room B keys 0 →
    waits.wait_set_wait w wc tables t ws caller deadline queued now ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.waitSetWait p (word64 deadline) queued.val (word64 now) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok (.Results o), .ok (s', .results results) =>
          Carries o results ∧ Wrote w wc wc' t ws ws' s s' keys ∧
            wc'.completion = wc.completion ∧ (keys = [] → s' = s ∧ Same wc wc' ws ws')
        | .Ok .Blocked, .ok (s', .blocked) =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

end Krepi.Statements.Waits
