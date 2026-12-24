module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitStepLemmas

/-!
# Waits: one winner, the bits and the drains

Three properties of `Krepi.SpecProperties.Waits.Properties` from the write
entries as steps (`Krepi.Proofs.Waits.WaitStepLemmas`), each conjunct a theorem
of its own:

- `singleWinner`: a step ends at most one wait, a signal that of the first
  direct waiter or of the first wait-set waiter, `source_ready` that of its
  bound thread, and every queue of a notification keeps its order;
- `bitsDeliveredOnce`: the bits of a signal stay in the word until one wait
  takes the whole word, and nothing else changes a word;
- `drainInOrder`: a drain ends the first wait on its object with its result,
  and gives none only when no wait on it remains.

`queue_length_le` bounds a queue by the thread capacity, on any state.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitOrderLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitEntryLemmas
open Krepi.Proofs.Waits.WaitSmallLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEndLemmas Krepi.Proofs.Waits.WaitStepLemmas

variable {s s' : State} {e : WriteEntry} {target : SignalTarget} {bits d now : UInt64}
  {n ep b : ObjectRef} {o : Option ObjectRef} {i t : Nat} {a : Party} {w : WaitReturn}

/-! ## A single winner -/

/-- A step of any write entry ends at most one wait. -/
theorem ended_unique (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s') {u : Nat}
    (ht : Ended s s' t) (hu : Ended s s' u) : t = u := by
  rcases step_cases hw hs h with q | ⟨x, r, p, gone, q⟩ | ⟨x, k, src, es, d, ws, ds, q⟩
  · exact absurd ht (quiet_not_ended q)
  · exact ((ends_ended_iff q.toEnds).1 ht).trans ((ends_ended_iff q.toEnds).1 hu).symm
  · exact absurd ht (beginStep_not_ended q.toBeginStep)

/-- A signal ends exactly the wait of the thread that it gives, by its live
reference: the first of the direct queue or, when that is empty, the first of the
waiter queue. -/
theorem signal_winner (hw : s.WellFormed) (hs : s.Holds) (hi : s.resolveSignal target = .ok i)
    (h : s.signal target bits = .ok (s', o)) :
    slotOf o = (s.queue (.direct i)).head?.or (s.queue (.waiters i)).head? ∧
      (∀ x ∈ o, isOk (s.resolveThread x) = true) ∧
      ∀ t, Ended s s' t ↔ slotOf o = some t := by
  obtain ⟨j, hj, -, -, -, hc⟩ := signal_step hw hs h
  cases hi.symm.trans hj
  rcases hc with ⟨u, tk, -, g⟩ | ⟨u, h0, tk, -, -, -, g⟩ | ⟨h0, h1, rfl, -, g⟩
  · refine ⟨by rw [tk.slot, tk.head]; rfl, tk.live, fun t => ?_⟩
    rw [tk.slot, ends_ended_iff g, Option.some.injEq, eq_comm]
  · refine ⟨by rw [tk.slot, tk.head, h0]; rfl, tk.live, fun t => ?_⟩
    rw [tk.slot, ends_ended_iff g, Option.some.injEq, eq_comm]
  · exact ⟨by rw [h0, h1]; rfl, (by intro _ hx; cases hx),
      fun t => ⟨fun ht => absurd ht (quiet_not_ended g), (nomatch ·)⟩⟩

/-- `source_ready` gives its bound thread exactly when that waits on its wait set
with the endpoint registered, ends its wait with the report of that position, and
ends no other wait. -/
theorem sourceReady_winner (hw : s.WellFormed) (hs : s.Holds)
    (h : s.sourceReady ep b = .ok (s', o)) :
    (o = none ∨ o = some b) ∧ (o = some b ↔ ∃ p, WaitsAt s b.slot.toNat ep p) ∧
      (o = some b → Reported s s' b.slot.toNat
        (fun x => x.kind == .endpoint && x.object == ep) []) ∧
      ∀ t, Ended s s' t ↔ o = some b ∧ t = b.slot.toNat := by
  obtain ⟨-, ⟨j, h1, rfl, h3, h4⟩ | ⟨h1, rfl, rfl⟩⟩ := sourceReady_step hw hs h
  · refine ⟨.inr rfl, ⟨fun _ => ⟨j, h1⟩, fun _ => rfl⟩, fun _ => h3, fun t => ?_⟩
    rw [endStep_ended_iff h4.toEndCore]; simp
  · exact ⟨.inl rfl, ⟨(nomatch ·), fun h2 => absurd h2 h1⟩, (nomatch ·),
      fun t => ⟨fun h2 => absurd h2.2 h2.1, fun h2 => nomatch h2.1⟩⟩

/-- A step of any write entry keeps the order of the threads of a queue of a
notification that keep waiting, and puts at most one behind them, a thread whose
wait has begun in the step. -/
theorem queues_ordered (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s') (i : Nat) :
    ∀ q ∈ [Queue.waiters i, .direct i], ∃ new, s'.queue q =
      (s.queue q).filter (fun t => (s'.waitAt t).kind != .none) ++ new ∧
        new.length ≤ 1 ∧ ∀ t ∈ new, Begun s s' t := by
  intro q hq
  rcases step_cases hw hs h with g | ⟨x, r, p, gone, g⟩ | ⟨x, k, src, es, d, ws, ds, g⟩
  · exact ⟨[], by rw [List.append_nil]; exact quiet_queue_filter hw (holds_iff.1 hs).1 g q,
      by simp, by simp⟩
  · exact ⟨[], by rw [List.append_nil]; exact g.filter q, by simp, by simp⟩
  · exact beginStep_queues g.toBeginStep i q hq

/-- Each event ends at most one wait, that of the first waiter, and the others
keep their order. -/
theorem singleWinner : SingleWinner :=
  ⟨fun _ _ _ hw hs h _ _ ht hu => ended_unique hw hs h ht hu,
    fun _ _ _ _ _ _ hw hs hi h => signal_winner hw hs hi h,
    fun _ _ _ _ _ hw hs h => sourceReady_winner hw hs h,
    fun _ _ _ hw hs h i _ => queues_ordered hw hs h i⟩

/-! ## The bits of a word -/

/-- A signal puts its bits into the word: the first direct waiter gets the whole
word, which becomes 0; without one the word stays, and the first wait-set waiter
gets the report of its ready sources. No other word changes. -/
theorem signal_bits (hw : s.WellFormed) (hs : s.Holds) (hi : s.resolveSignal target = .ok i)
    (h : s.signal target bits = .ok (s', o)) :
    let word := (s.notificationAt i).word ||| bits
    (match (s.queue (.direct i)).head? with
      | some t => (s'.notificationAt i).word = 0 ∧
          EndedWith s s' t (some ⟨.success, .bits word⟩)
      | none => (s'.notificationAt i).word = word ∧
          ∀ t, (s.queue (.waiters i)).head? = some t → Reported s s' t (·.names i) []) ∧
      ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word := by
  obtain ⟨j, hj, -, ho, -, hc⟩ := signal_step hw hs h
  cases hi.symm.trans hj
  refine ⟨?_, ho⟩
  rcases hc with ⟨u, tk, h1, g⟩ | ⟨u, h0, tk, -, h1, g, -⟩ | ⟨h0, h1, rfl, g, -⟩
  · rw [tk.head]; exact ⟨h1, ends_endedWith g⟩
  · rw [h0, tk.head]; exact ⟨h1, fun t ht => Option.some.inj ht ▸ g⟩
  · rw [h0, h1]; exact ⟨g, by intro _ hx; cases hx⟩

/-- A wait on a notification takes the whole word, which becomes 0, or leaves it,
when its deadline has passed or the word is 0; and it changes no other word. The
state is any state. -/
theorem wait_bits {hd : UInt64} {f : Found} (hf : s.caps.lookupFor a.process hd .wait = .ok f)
    (h : s.wait a hd d now = .ok (s', w)) :
    let i := f.object.slot.toNat
    let word := (s.notificationAt i).word
    (word ≠ 0 ∧ w = .results ⟨.success, .bits word⟩ ∧ (s'.notificationAt i).word = 0 ∨
        (passed d now = true ∧ w = .results (.only .timeout) ∨ word = 0 ∧ w = .blocked) ∧
          (s'.notificationAt i).word = word) ∧
      ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word := by
  obtain ⟨f', hf', -, -, hc⟩ := wait_ok h
  cases hf.symm.trans hf'
  rcases hc with ⟨hp, rfl, rfl⟩ | ⟨-, hz, rfl, rfl⟩ | ⟨-, hz, -, rfl, rfl⟩
  · exact ⟨.inr ⟨.inl ⟨hp, rfl⟩, rfl⟩, fun _ _ => rfl⟩
  · have g := takeWord_step s f.object.slot.toNat
    exact ⟨.inl ⟨hz, rfl, g.word⟩, fun j hj => congrArg Notification.word (g.others j hj)⟩
  · have g := (blockWait_core s a.thread.slot.toNat f d).word
    exact ⟨.inr ⟨.inr ⟨hz, rfl⟩, g _⟩, fun j _ => g j⟩

/-- Every bit of a signal is in the word until one wait takes it. -/
theorem bitsDeliveredOnce : BitsDeliveredOnce :=
  ⟨fun _ _ _ _ _ _ hw hs hi h => signal_bits hw hs hi h,
    fun _ _ _ _ _ _ _ _ hf h => wait_bits hf h,
    fun _ _ _ h1 h2 h i => step_word h h1 h2 i⟩

/-! ## The drains -/

/-- A walk of a queue gives at most as many threads as it takes steps. -/
theorem queueFrom_length_le (s : State) (q : Queue) :
    ∀ (n : Nat) (x : Option Nat), (s.queueFrom q n x).length ≤ n
  | 0, _ => by simp [State.queueFrom]
  | _ + 1, none => by simp [State.queueFrom]
  | n + 1, some t => by
    simpa [State.queueFrom] using queueFrom_length_le s q n (s.links q t).next

/-- A queue has at most the thread capacity of threads, on any state. -/
theorem queue_length_le (s : State) (q : Queue) : (s.queue q).length ≤ s.threadCapacity :=
  queueFrom_length_le s q _ _

/-- The end of the wait of the first thread of a queue leaves the rest. -/
theorem queue_tail {r : Option Results} {p : Option Krepi.Spec.Capabilities.EntryRef}
    {gone : List Nat} {q : Queue} (h : EndStep s s' t r p gone)
    (ht : (s.queue q).head? = some t) : s'.queue q = (s.queue q).tail := by
  rw [h.queue]
  cases hq : s.queue q with
  | nil => rfl
  | cons x l => rw [hq] at ht; cases ht; simp

/-- A drain of a notification gives the first thread of its waiter queue and
leaves the rest: a direct waiter ends with `PeerClosed`, a wait-set waiter with
the position of the notification reported removed. -/
theorem drain_notification (hw : s.WellFormed) (hs : s.Holds)
    (hi : s.resolveNotification n = .ok i) (h : s.drain (.notification n) = .ok (s', o)) :
    slotOf o = (s.queue (.waiters i)).head? ∧ (∀ x ∈ o, isOk (s.resolveThread x) = true) ∧
      s'.queue (.waiters i) = (s.queue (.waiters i)).tail ∧
      (s.queue (.waiters i)).length ≤ s.threadCapacity ∧ (o = none → s' = s) ∧
      ∀ t, slotOf o = some t →
        ((s.waitAt t).kind = .notification ∧ EndedWith s s' t (some (.only .peerClosed))) ∨
        ((s.waitAt t).kind = .waitSet ∧
          ∃ p, (s.registrationAt t p).any (·.source.names i) = true ∧
            Reported s s' t (fun _ => false) [p]) := by
  obtain ⟨hr, hc⟩ := drainNotification_step hw hs h
  cases hi.symm.trans hr
  have hl := queue_length_le s (.waiters n.slot.toNat)
  rcases hc with ⟨u, j, tk, hk, hj, g, he⟩ | ⟨u, tk, hk, he⟩ | ⟨hq, rfl, rfl⟩
  · refine ⟨tk.slot.trans tk.head.symm, tk.live, queue_tail he tk.head, hl, fun ho => ?_,
      fun t ht => ?_⟩
    · rw [tk.given] at ho; cases ho
    · cases tk.slot.symm.trans ht; exact .inr ⟨hk, j, hj, g⟩
  · refine ⟨tk.slot.trans tk.head.symm, tk.live, queue_tail he tk.head, hl, fun ho => ?_,
      fun t ht => ?_⟩
    · rw [tk.given] at ho; cases ho
    · cases tk.slot.symm.trans ht; exact .inl ⟨hk, endStep_endedWith he.toEndCore⟩
  · exact ⟨by rw [hq]; rfl, (by intro _ hx; cases hx), by rw [hq]; rfl, hl, fun _ => rfl,
      fun _ ht => nomatch ht⟩

/-- A drain of an endpoint gives its bound thread, with the position of the
endpoint reported removed, exactly when that is live and waits on its wait set
with the endpoint registered; otherwise it changes nothing; and a second drain
gives none. -/
theorem drain_endpoint (hw : s.WellFormed) (hs : s.Holds)
    (h : s.drain (.endpoint ep b) = .ok (s', o)) :
    ((o = some b ∧ isOk (s.resolveThread b) = true ∧
          ∃ p, WaitsAt s b.slot.toNat ep p ∧
            Reported s s' b.slot.toNat (fun _ => false) [p]) ∨
        (o = none ∧ s' = s ∧
          (isOk (s.resolveThread b) = true → ¬ ∃ p, WaitsAt s b.slot.toNat ep p))) ∧
      s'.drain (.endpoint ep b) = .ok (s', none) := by
  rcases drainEndpoint_step hw hs h with ⟨j, hr, hj, rfl, g, he⟩ | ⟨hn, rfl, rfl⟩
  · refine ⟨.inl ⟨rfl, by rw [hr]; rfl, j, hj, g⟩, ?_⟩
    have h1 : s'.waitsOnEndpoint b.slot.toNat ep = none := by
      simp [State.waitsOnEndpoint, he.kind_self]
    have h2 : s'.drained (.endpoint ep b) = .ok none := by
      simp only [State.drained, he.resolveThread, hr, h1, Option.map_none]
    unfold State.drain
    rw [h2]; rfl
  · exact ⟨.inr ⟨rfl, rfl, hn⟩, h⟩

/-- A drain ends the waits on its object one at a time, in the order of its
waiter queue, until none is left. -/
theorem drainInOrder : DrainInOrder :=
  ⟨fun _ _ _ _ _ hw hs hi h => drain_notification hw hs hi h,
    fun _ _ _ _ _ hw hs h => drain_endpoint hw hs h⟩

end Krepi.Proofs.Waits.WaitOrderLemmas
