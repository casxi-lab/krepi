module

public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.Notification

/-!
# Waits: refinement of the signal and of the wait on a notification

The statements that relate `signal` and `wait` to `State.signal` and
`State.wait` of `Krepi.Spec.Waits.Notification`. The representation of the state
is that of `Krepi.Statements.Waits.Representation`, the premises are those of
`Krepi.Statements.Waits.Premises`, and the words for what is written and handed
over those of `Krepi.Statements.Waits.WriteSets`.

A statement takes the room in the buffer for the keys that the specification
gives for the call, and concludes that the keys added are exactly these. It
relates an entry to one step of the specification on the state before it, and
says nothing of the write-back, of the scheduler or of the order in which an
entry stages its keys.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf)

namespace Krepi.Statements.Waits

/-- The wait that a signal of the bits `bits` to notification slot `i` ends, by
its thread slot, with its results: the first direct waiter with the whole word;
without one the first thread of the waiter queue, which waits on its wait set,
with the report of that set once the bits are in the word; and none when no
thread waits. -/
def signalEnds (s : State) (i : Nat) (bits : UInt64) : Option (Nat × Results) :=
  match (s.notificationAt i).direct.first, (s.notificationAt i).waiters.first with
  | some j, _ => some (j, ⟨.success, .bits ((s.notificationAt i).word ||| bits)⟩)
  | none, some j => some (j, ⟨.success, .report ((s.addBits i bits).reportOf j [] [])⟩)
  | none, none => none

/-- `signal(target, bits)`: the error of `State.signal` with nothing written, or
its state and the thread that it gives to make ready. A signal that ends a wait
hands over the completion of that wait with its results, which `signalEnds` gives:
of the direct waiter the word with the bits, though the state after the signal
holds 0. One that ends none leaves the completion of the copies as it was.

The capability tables are read for a handle alone, so the premise on them is that
branch's; the other resolves the reference of a notification. The statement does
not say what the thread made ready does, nor when.
Feature: `krepi.kernel.waits`. -/
def Signal : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (tables : capabilities.Tables)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (target : waits.SignalTarget) (bits : U64),
    let x := signalTargetOf target
    let b := word64 bits
    let keys := (s.signalKeys x b).map itemKey
    StateRepr w wc t ws B s →
    (match target with
      | .Handle _ _ => Caps.Stored tables t s.caps
      | .Reference _ => SameLive t s .notification) →
    s.WellFormed → s.Holds → NoticesCurrent s → Room B keys 0 →
    waits.signal w wc tables t ws target bits ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.signal x b with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok o, .ok (s', ready) =>
          o.map refOf = ready ∧ Wrote w wc wc' t ws ws' s s' keys ∧
            ∃ i, s.resolveSignal x = .ok i ∧
              match signalEnds s i b with
              | some (j, results) => ∃ d, wc'.completion = some d ∧ Handed s j d results
              | none => wc'.completion = wc.completion
        | _, _ => False ⦄

/-- `wait(caller, handle, deadline, now)`: the error of `State.wait` with nothing
written; its results for a call that returns at once; or its state for one that
blocks. A call whose deadline has passed changes no item, and then the copies and
the buffer are as they were; one that takes the word writes the notification
alone.

A call that returns at once hands its results to its caller and not to a
completion, so the completion of the copies stays in every case. The statement
does not say that the caller was running before or stops: the scheduler blocks
it.
Feature: `krepi.kernel.waits`. -/
def Wait : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (tables : capabilities.Tables)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (caller : waits.Party) (handle deadline now : U64),
    let p := partyOf caller
    let keys := (s.waitKeys p (word64 handle) (word64 deadline) (word64 now)).map itemKey
    StateRepr w wc t ws B s → Caps.Stored tables t s.caps → s.PartyRuns p →
    s.WellFormed → s.Holds → NoticesCurrent s → Room B keys 0 →
    waits.wait w wc tables t ws caller handle deadline now ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.wait p (word64 handle) (word64 deadline) (word64 now) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok (.Results o), .ok (s', .results results) =>
          Carries o results ∧ Wrote w wc wc' t ws ws' s s' keys ∧
            wc'.completion = wc.completion ∧ (keys = [] → s' = s ∧ Same wc wc' ws ws')
        | .Ok .Blocked, .ok (s', .blocked) =>
          Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
        | _, _ => False ⦄

end Krepi.Statements.Waits
