module

public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.Deadline

/-!
# Waits: refinement of the sleep and of the first deadline

The statements that relate `sleep` and `first_deadline` to `State.sleep` and
`State.firstDeadline` of `Krepi.Spec.Waits.Deadline`. The representation of the
state is that of `Krepi.Statements.Waits.Representation` and the premises are
those of `Krepi.Statements.Waits.Premises`. The expiry of the deadlines is a
composition of `first_deadline` and `complete`, not an entry, and has no statement
here.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)

namespace Krepi.Statements.Waits

/-- `sleep(caller, deadline, now)`: the error of `State.sleep` with nothing
written; success with five values of 0 for a time that is not later than `now`,
with nothing written; or its state for a sleep that blocks. The completion of the
copies stays in every case. The place in the deadline table is that of the state;
the statement says nothing of the time at which the sleep ends.
Feature: `krepi.kernel.waits`. -/
def Sleep : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (caller : waits.Party) (deadline now : U64),
    let p := partyOf caller
    let keys := (s.sleepKeys p (word64 deadline) (word64 now)).map itemKey
    StateRepr w wc t ws B s → s.PartyRuns p → s.WellFormed → s.Holds → Room B keys 0 →
    waits.sleep w wc t ws caller deadline now ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.sleep p (word64 deadline) (word64 now) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok (.Results o), .ok (s', .results results) =>
          Carries o results ∧ s' = s ∧ Same wc wc' ws ws'
        | .Ok .Blocked, .ok (s', .blocked) =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `first_deadline()`: the first wait of the deadline table by its thread, its
generation, its deadline and its kind, as `State.firstDeadline` gives it, or none
for an empty table. It reads the records through their copies and writes nothing.
The statement does not say whether that deadline has passed; the invariants say
that no other of the table is earlier.
Feature: `krepi.kernel.waits`. -/
def FirstDeadline : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State),
    StateRepr w wc t ws B s → s.WellFormed → s.Holds →
    waits.first_deadline w wc ⦃ r => r.map expiryOf = s.firstDeadline ⦄

end Krepi.Statements.Waits
