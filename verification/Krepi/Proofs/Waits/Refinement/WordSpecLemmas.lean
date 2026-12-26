module

public import Krepi.Spec.Waits.Release
public import Krepi.Proofs.Waits.Refinement.NoticesLemmas
import Krepi.Proofs.Waits.WaitKeysLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the word of a notification, and the entries of a signal and of a drain

`setWord s i a` is the state with the word `a` in notification slot `i`. The end of a wait
neither reads nor writes a word, so it commutes with that write (`endWait_setWord`); the code of
a signal clears the word of a direct waiter before the end of its wait, the specification after
it, with one result (`signal_direct`).

The entries `signal`, `drain`, `revoked` and `check_source` of the specification as equations,
from what their target resolves to, and the keys of the calls that write, as in `EntrySpecLemmas`.
-/

@[expose] public section

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Spec.Waits
open Krepi.Statements.Waits (NoticesCurrent)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas

namespace Krepi.Proofs.Waits.Refinement.SpecLemmas

variable {s : State} {i j : Nat} {a b : UInt64} {y : WaitsError}

/-! ## The write of a word -/

/-- The state with the word `a` in notification slot `i`. -/
abbrev setWord (s : State) (i : Nat) (a : UInt64) : State :=
  s.modifyNotification i fun n => { n with word := a }

theorem addBits_eq : s.addBits i b = setWord s i ((s.notificationAt i).word ||| b) := rfl

/-- Two writes of one notification slot are one. -/
theorem modifyNotification_twice {f g : Notification → Notification} :
    (s.modifyNotification i f).modifyNotification i g = s.modifyNotification i (g ∘ f) := by
  refine congrArg (fun l => ({ s with notifications := l } : State)) ?_
  change (s.notifications.set i _).set i (g ((s.modifyNotification i f).notificationAt i)) = _
  rw [List.set_set]
  by_cases h : i < s.notifications.length
  · rw [notificationAt_modifyNotification, ite_eq_left ⟨rfl, h⟩]; rfl
  · rw [List.set_eq_of_length_le (Nat.not_lt.1 h), List.set_eq_of_length_le (Nat.not_lt.1 h)]

/-- A write of a notification that neither reads nor writes its word. -/
theorem modifyNotification_setWord {f : Notification → Notification}
    (hf : ∀ n : Notification, f { n with word := a } = { f n with word := a }) :
    (setWord s i a).modifyNotification j f = setWord (s.modifyNotification j f) i a := by
  by_cases h : j = i
  · subst h
    rw [setWord, setWord, modifyNotification_twice, modifyNotification_twice]
    exact congrArg _ (funext hf)
  · refine congrArg (fun l => ({ s with notifications := l } : State)) ?_
    change (s.notifications.set i _).set j (f ((setWord s i a).notificationAt j)) =
      (s.notifications.set j _).set i { (s.modifyNotification j f).notificationAt i with word := a }
    rw [notificationAt_modifyNotification, notificationAt_modifyNotification,
      ite_eq_right fun e => h e.1, ite_eq_right fun e => h e.1.symm,
      List.set_comm _ _ (Ne.symm h)]

/-! ## The end of a wait beside a word -/

theorem modifyEnds_setWord {q : Queue} {f : Ends → Ends} :
    (setWord s i a).modifyEnds q f = setWord (s.modifyEnds q f) i a := by
  cases q with
  | waiters =>
    exact modifyNotification_setWord (f := fun n => { n with waiters := f n.waiters }) fun _ => rfl
  | direct =>
    exact modifyNotification_setWord (f := fun n => { n with direct := f n.direct }) fun _ => rfl
  | deadlines => rfl

theorem modifyLinks_setWord {q : Queue} {t : Nat} {f : Links → Links} :
    (setWord s i a).modifyLinks q t f = setWord (s.modifyLinks q t f) i a := by
  cases q with
  | waiters k =>
    change (if (s.waitAt t).kind == .waitSet then _ else _) = _
    unfold State.modifyLinks
    split
    · change (match s.positionOf t k with | some _ => _ | none => _) = _
      dsimp only
      cases s.positionOf t k <;> rfl
    · rfl
  | direct | deadlines => rfl

theorem unlink_setWord {q : Queue} {t : Nat} :
    (setWord s i a).unlink q t = setWord (s.unlink q t) i a := by
  have h : (setWord s i a).links q t = s.links q t := by cases q <;> rfl
  unfold State.unlink
  rw [h]
  dsimp only
  cases (s.links q t).prev <;> cases (s.links q t).next <;>
    simp only [modifyEnds_setWord, modifyLinks_setWord]

/-- The end of a wait commutes with a write of a word. -/
theorem endWait_setWord {r : Option Results} {p : Option EntryRef} {gone : List Nat} :
    (setWord s i a).endWait j r p gone = setWord (s.endWait j r p gone) i a := by
  have h1 : (setWord s i a).leaveQueues j = setWord (s.leaveQueues j) i a :=
    List.foldl_hom (setWord · i a) fun _ _ => unlink_setWord
  have h2 : ∀ x : State, (setWord x i a).clearPositions j gone =
      setWord (x.clearPositions j gone) i a := fun x =>
    List.foldl_hom (setWord · i a) fun _ _ => rfl
  rw [State.endWait, h1, h2]
  rfl

/-- The end of the wait of a direct waiter after the word is cleared is that of the
specification, which clears the word last. -/
theorem signal_direct {r : Option Results} :
    ((s.addBits i b).endWait j r none []).modifyNotification i (fun n => { n with word := 0 }) =
      (setWord s i 0).endWait j r none [] := by
  rw [addBits_eq, endWait_setWord, endWait_setWord, setWord, modifyNotification_twice]
  rfl

/-- What the end of a wait asks of a state, and its keys, do not read the words. -/
theorem setWord_kept (hw : s.WellFormed) (hs : Settled s) (hN : NoticesCurrent s) :
    (setWord s i a).WellFormed ∧ Settled (setWord s i a) ∧ NoticesCurrent (setWord s i a) ∧
      (setWord s i a).endKeys = s.endKeys :=
  have h : SameButWords s (setWord s i a) := sameButWords_modify s i fun _ => ⟨rfl, rfl⟩
  ⟨h.wellFormed hw, settled_of_words h hs, NoticesLemmas.noticesCurrent_words h hN,
    funext (WaitKeysLemmas.endKeys_of_words h)⟩

/-- Without a direct waiter the first waiter waits on its wait set. -/
theorem waitSet_of_first (hw : s.WellFormed) (hs : Settled s)
    (hd : (s.notificationAt i).direct.first = none)
    (hj : (s.notificationAt i).waiters.first = some j) : (s.waitAt j).kind = .waitSet := by
  rcases waiters_mem_queuesOf.1 ((first_of_settled hw hs (.waiters i)).2 j hj) with h | h
  · have hq := mem_queue_of_settled hw hs (direct_mem_queuesOf.2 h)
    have he := (first_of_settled hw hs (.direct i)).1.symm.trans hd
    rw [List.head?_eq_none_iff.1 he] at hq
    cases hq
  · exact h.1

/-! ## `signal` -/

section Signal

variable {x : SignalTarget}

theorem signal_zero : s.signal x 0 = .error .invalidBits := rfl

theorem signal_refused (hb : b ≠ 0) (hr : s.resolveSignal x = .error y) :
    s.signal x b = .error y := by
  change (if (b == 0) = true then _ else _) = _
  rw [ite_eq_right (by simpa using hb)]
  change (s.resolveSignal x >>= _) = _
  rw [hr]; rfl

variable (hb : b ≠ 0) (hr : s.resolveSignal x = .ok i)
include hb hr

/-- A signal that a target resolves for, in the order of the code: the word first. -/
theorem signal_eq : s.signal x b = .ok (match (s.notificationAt i).direct.first,
      (s.notificationAt i).waiters.first with
    | some j, _ => ((setWord s i 0).endWait j
        (some ⟨.success, .bits ((s.notificationAt i).word ||| b)⟩) none [], some (s.threadRef j))
    | none, some j => ((s.addBits i b).endWait j
        (some ⟨.success, .report ((s.addBits i b).reportOf j [] [])⟩) none [],
          some (s.threadRef j))
    | none, none => (s.addBits i b, none)) := by
  change (if (b == 0) = true then _ else _) = _
  rw [ite_eq_right (by simpa using hb)]
  change (s.resolveSignal x >>= _) = _
  rw [hr]
  dsimp only [bind, Except.bind]
  cases hd : (s.notificationAt i).direct.first with
  | none => cases (s.notificationAt i).waiters.first <;> rfl
  | some j =>
    have hi : i < s.notifications.length := Nat.lt_of_not_le fun h => by
      rw [notificationAt_of_le h] at hd; cases hd
    dsimp only
    rw [signal_direct, State.addBits, notificationAt_modifyNotification, ite_eq_left ⟨rfl, hi⟩]
    rfl

theorem signalKeys_eq : s.signalKeys x b = .notification i ::
    match (s.notificationAt i).direct.first, (s.notificationAt i).waiters.first with
    | some j, _ | none, some j => s.endKeys j
    | none, none => [] := by
  simp only [State.signalKeys, signal_eq hb hr, hr, State.winner]
  cases (s.notificationAt i).direct.first <;> cases (s.notificationAt i).waiters.first <;> rfl

end Signal

/-! ## `drain` -/

section Drain

variable {x : DrainTarget}

theorem drained_notification_eq {r : ObjectRef} (hr : s.resolveNotification r = .ok i) :
    s.drained (.notification r) = .ok ((s.notificationAt i).waiters.first.map fun t =>
      (t, if (s.waitAt t).kind = .waitSet then s.positionOf t i else none)) := by
  simp only [State.drained, hr, beq_iff_eq]; rfl

theorem drain_refused (h : s.drained x = .error y) : s.drain x = .error y := by
  unfold State.drain; rw [h]; rfl

/-- The end of the wait that `drained` names, with the results of its position. -/
theorem drain_eq {o : Option (Nat × Option Nat)} (h : s.drained x = .ok o) :
    s.drain x = .ok (match (generalizing := false) o with
      | some (t, p) => (s.endWait t (some (match (generalizing := false) p with
          | some p => ⟨.success, .report (s.reportOf t [] [p])⟩
          | none => .only .peerClosed)) none p.toList, some (s.threadRef t))
      | none => (s, none)) := by
  unfold State.drain
  rw [h]
  rcases o with _ | ⟨t, _ | p⟩ <;> rfl

theorem drainKeys_eq {t : Nat} {p : Option Nat} (h : s.drained x = .ok (some (t, p))) :
    s.drainKeys x = s.endKeys t := by simp only [State.drainKeys, h]

end Drain

/-! ## `revoked` and `check_source` -/

theorem revoked_refused {t : ObjectRef} {e : EntryRef} (hr : s.resolveThread t = .error y) :
    s.revoked t e = .error y := by unfold State.revoked; rw [hr]; rfl

theorem revoked_eq {t : ObjectRef} {e : EntryRef} (hr : s.resolveThread t = .ok i) :
    s.revoked t e = .ok (((s.waitEntries i).find? (s.inSubtree e)).map fun x =>
      ⟨(s.waitAt i).generation, x, if (s.waitAt i).kind = .waitSet then
        s.positionsWith i (s.inSubtree e ·.entry) else []⟩) := by
  unfold State.revoked
  rw [hr]
  simp only [beq_iff_eq]
  rfl

theorem checkSource_eq {p : Party} {n h : UInt64} : s.checkSource p n h =
    if 4 ≤ n.toNat then .error .invalidPosition
    else match s.caps.lookupFor p.process h (s.sourceKind p h).use with
      | .ok f => .ok ⟨s.sourceKind p h, f.object, f.entry⟩
      | .error e => .error (.ofCapability e) := by
  change (if 4 ≤ n.toNat then _ else _) = _
  split
  · rfl
  · change ((s.caps.lookupFor p.process h (s.sourceKind p h).use).mapError _ >>= _) = _
    cases s.caps.lookupFor p.process h (s.sourceKind p h).use <;> rfl

end Krepi.Proofs.Waits.Refinement.SpecLemmas
