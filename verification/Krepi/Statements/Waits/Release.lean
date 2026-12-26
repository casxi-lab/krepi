module

public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.Release

/-!
# Waits: refinement of the drain, the scan, the end of a pause and the kill

The statements that relate `drain`, `revoked`, `unpause` and `cancel` to the
functions of `Krepi.Spec.Waits.Release`. The revocation and the lifecycle call
these entries. The representation of the state is that of
`Krepi.Statements.Waits.Representation`, the premises are those of
`Krepi.Statements.Waits.Premises`, and the words for what is written and handed
over those of `Krepi.Statements.Waits.WriteSets`.
-/

@[expose] public section

open Aeneas
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)

namespace Krepi.Statements.Waits

/-- `drain(target)`: the error of `State.drain` with nothing written, or its state
and the thread that it gives to make ready. When `State.drained` names a wait on
the object, that wait has ended, and the completion of the copies is that of this
wait: `PeerClosed` for a direct waiter, and for a wait on a wait set a success with
the report in which the position of the object is removed. Otherwise nothing is
written.

The reference that the entry resolves is that of the notification, or for an
endpoint that of its bound thread, and the premise on the object table is that of
its branch. The statement does not say that no waiter is left: the caller repeats
the entry until it gives none.
Feature: `krepi.kernel.waits`. -/
def Drain : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (target : waits.DrainTarget),
    let x := drainTargetOf target
    let keys := (s.drainKeys x).map itemKey
    StateRepr w wc t ws B s →
    (match target with
      | .Notification _ => SameLive t s .notification
      | .Endpoint _ _ => SameLive t s .thread) →
    s.WellFormed → s.Holds → NoticesCurrent s → Room B keys 0 →
    waits.drain w wc t ws target ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.drain x with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok o, .ok (s', ready) =>
          o.map refOf = ready ∧
            match s.drained x with
            | .ok (some (i, position)) =>
              Wrote w wc wc' t ws ws' s s' keys ∧ ∃ d, wc'.completion = some d ∧
                Handed s i d (match position with
                  | some p => ⟨.success, .report (s.reportOf i [] [p])⟩
                  | none => .only .peerClosed)
            | _ => s' = s ∧ Same wc wc' ws ws'
        | _, _ => False ⦄

/-- `revoked(thread, target)`: what `State.revoked` gives for the pending wait of
the thread, the generation of the wait, its first entry in the subtree of the
target and the positions of a wait set whose entries lie in it; none for a thread
without such a wait; or its error. It writes nothing. The target is not the empty
reference: a path of the specification may hold one, and it would give the wait,
where the code, for which nothing descends from that reference, gives none.

The statement does not say that a thread whose wait goes through the subtree is
asked about: the caller scans the threads.
Feature: `krepi.kernel.waits`. -/
def Revoked : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (tables : capabilities.Tables)
    (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) (s : State)
    (thread : objects.ObjectRef) (target : capabilities.EntryRef),
    StateRepr w wc t ws B s → Caps.Stored tables t s.caps → (entryRefOf target).isNone = false →
    waits.revoked w wc tables t thread target ⦃ r t' back =>
      TableKept t t' back ∧
        Agrees (OptionRel (revocationOf · = ·)) errorOf r
          (s.revoked (refOf thread) (entryRefOf target)) ⦄

/-- `unpause(thread, entry)`: the error of `State.unpause` with nothing written, or
its state and the thread that it gives to make ready: the thread, whose pause has
ended, when the pause names the entry; and otherwise none, with nothing written.
The completion of the copies stays in every case. The statement does not say that
the removal of the entry is complete.
Feature: `krepi.kernel.waits`. -/
def Unpause : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (thread : objects.ObjectRef) (entry : capabilities.EntryRef),
    let i := thread.slot.val
    let keys := (s.unpauseKeys (refOf thread) (entryRefOf entry)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → Room B keys 0 →
    waits.unpause w wc t ws thread entry ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.unpause (refOf thread) (entryRefOf entry) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok o, .ok (s', ready) =>
          o.map refOf = ready ∧
            if (s.waitAt i).pause = some (entryRefOf entry) then
              Wrote w wc wc' t ws ws' s s' keys ∧ wc'.completion = wc.completion
            else s' = s ∧ Same wc wc' ws ws'
        | _, _ => False ⦄

/-- `cancel(thread)`: the error of `State.cancel` with nothing written, or its
state. The entry gives no thread, and what it does depends on the wait of the thread
before the call:

- A wait on a notification, on the wait set or a sleep has ended without a result,
  so that the copies hold no completion, whatever they held before.
- A wait of the IPC component stays, for that component to end, and a thread with
  neither a wait nor a pause has nothing to end: nothing is written.
- A pause has ended. The completion of the copies stays.

The statement does not say that the thread stops or that its slot is released.
Feature: `krepi.kernel.waits`. -/
def Cancel : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (thread : objects.ObjectRef),
    let i := thread.slot.val
    let keys := (s.cancelKeys (refOf thread)).map itemKey
    StateRepr w wc t ws B s → SameLive t s .thread → s.WellFormed → s.Holds →
    NoticesCurrent s → Room B keys 0 →
    waits.cancel w wc t ws thread ⦃ r wc' t' back ws' =>
      TableKept t t' back ∧
        match r, s.cancel (refOf thread) with
        | .Err e, .error y => errorOf e = y ∧ Same wc wc' ws ws'
        | .Ok _, .ok s' =>
          Wrote w wc wc' t ws ws' s s' keys ∧
            (match (s.waitAt i).kind with
              | .notification | .waitSet | .sleep => wc'.completion = none
              | .none | .call | .receive => wc'.completion = wc.completion) ∧
            (keys = [] → s' = s ∧ Same wc wc' ws ws')
        | _, _ => False ⦄

end Krepi.Statements.Waits
