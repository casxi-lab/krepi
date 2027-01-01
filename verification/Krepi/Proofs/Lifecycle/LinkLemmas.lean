module

public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the links of the calls and the waits that an entry of the IPC component ends

`State.afterIpc` copies the links of the calls from the IPC component into the wait records and
then completes each wait that the entry has ended.

- `afterIpc_frame`: the form of the state after it.
- `endedBy_eq`: the one wait that has ended, or none.
- `linkCalls_threadAt` and `linkCalls_core`: the copy writes the links of calls alone.
  `linkCalls_keeps`: so it keeps the invariants of the waits component and every queue there, since
  a call is in no queue of a notification. `linkCalls_ipcWait` is its projection.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LinkLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas

variable {s s' : State} {w : Waits.State} {i : Ipc.State} {c : Nat}

/-! ## The state after an entry of the IPC component -/

/-- The state after an entry of the IPC component: its state and one of the waits component. -/
theorem afterIpc_frame {α : Type} {r : Except Ipc.IpcError (Ipc.State × α)} {o : Waits.Outcome}
    {a : α} (h : s.afterIpc r o = .ok (s', a)) :
    ∃ i w, r = .ok (i, a) ∧ s' = (s.putIpc i).putWaits w := by
  unfold State.afterIpc at h
  obtain ⟨⟨i, b⟩, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨w, -, h⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok, Prod.mk.injEq] at h
  exact ⟨i, w, by rw [h1, h.2], h.1.symm⟩

/-- A filter of slots that only slot `c` can pass. -/
theorem filter_range_one {p : Nat → Bool} (h : ∀ x, x ≠ c → p x = false) (n : Nat) :
    (List.range n).filter p = if c < n ∧ p c = true then [c] else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases e : c = n
    · subst e
      cases hp : p c <;> simp [hp]
    · have : c < n + 1 ↔ c < n := by omega
      simp only [this, List.filter_cons, h n (Ne.symm e), Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil]

/-- The waits that an entry has ended are that of `c` when no other call or receive has changed. -/
theorem endedBy_eq (hk : ∀ x, x ≠ c → (i.waitAt x).kind = (s.ipc.waitAt x).kind)
    (hc : inCall (i.waitAt c).kind = false) :
    s.endedBy i =
      if c < s.threads.length ∧ inCall (s.ipc.waitAt c).kind = true then [c] else [] := by
  unfold State.endedBy
  rw [filter_range_one (c := c) fun x hx => by rw [hk x hx, Bool.and_not_self]]
  simp only [hc, Bool.not_false, Bool.and_true]

/-- An entry that changes no wait has ended none. -/
theorem endedBy_self (s : State) : s.endedBy s.ipc = [] := by
  simp [State.endedBy]

/-! ## The copy of the links -/

/-- The thread slots after the copy of the links. -/
theorem linkCalls_threadAt (w : Waits.State) (i : Ipc.State) (t : Nat) :
    (linkCalls w i).threadAt t = if (w.waitAt t).kind = .call then
      { w.threadAt t with wait := { w.waitAt t with
          queue := ⟨(i.waitAt t).prev, (i.waitAt t).next⟩ } } else w.threadAt t := by
  unfold linkCalls Waits.State.waitAt Waits.State.threadAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases w.threads[t]? with
  | none => rfl
  | some x => simp only [Option.map_some, Option.getD_some, beq_iff_eq]

private theorem linkCalls_waitAt (w : Waits.State) (i : Ipc.State) (t : Nat) :
    (linkCalls w i).waitAt t = if (w.waitAt t).kind = .call then { w.waitAt t with
      queue := ⟨(i.waitAt t).prev, (i.waitAt t).next⟩ } else w.waitAt t := by
  rw [show (linkCalls w i).waitAt t = ((linkCalls w i).threadAt t).wait from rfl,
    linkCalls_threadAt]
  split <;> rfl

private theorem linkCalls_registrationAt (w : Waits.State) (i : Ipc.State) (t p : Nat) :
    (linkCalls w i).registrationAt t p = w.registrationAt t p := by
  unfold Waits.State.registrationAt
  rw [linkCalls_threadAt]
  split <;> rfl

/-- The copy writes links alone. -/
theorem linkCalls_core (w : Waits.State) (i : Ipc.State) : SameCore w (linkCalls w i) := by
  refine ⟨rfl, rfl, rfl, List.length_mapIdx, fun _ => rfl, fun t => ?_, fun t => ?_,
    fun t p => by rw [linkCalls_registrationAt], fun t => ?_, fun t => ?_⟩
  · rw [linkCalls_waitAt]
    split <;> rfl
  all_goals
    rw [linkCalls_threadAt]
    split <;> rfl

/-- The projection of a wait after the copy: the links of a call are those of the IPC component. -/
theorem linkCalls_ipcWait (w : Waits.State) (i : Ipc.State) (t : Nat) :
    (linkCalls w i).ipcWait t = if (w.waitAt t).kind = .call then { w.ipcWait t with
      prev := (i.waitAt t).prev, next := (i.waitAt t).next } else w.ipcWait t := by
  have hk : (linkCalls w i).ipcKind t = w.ipcKind t := by
    unfold Waits.State.ipcKind
    simp only [(linkCalls_core w i).kind, (linkCalls_core w i).positionsWith,
      linkCalls_registrationAt]
  unfold Waits.State.ipcWait
  rw [hk, linkCalls_waitAt]
  split
  · rename_i h
    simp [h]
  · rfl

/-- The copy from a state with which the waits are aligned changes nothing. -/
theorem linkCalls_self (h : w.Aligned i) : linkCalls w i = w := by
  have e : ∀ t, (linkCalls w i).threads[t]? = w.threads[t]? := fun t => by
    have ht : ∀ u : Waits.State, ∀ t < u.threads.length, u.threads[t]? = some (u.threadAt t) :=
      fun u t ht => by
        rw [Waits.State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
        rfl
    by_cases hl : t < w.threads.length
    · rw [ht _ t (by rw [(linkCalls_core w i).threads]; exact hl), ht _ t hl, linkCalls_threadAt]
      split
      · rename_i hk
        have hq : (⟨(i.waitAt t).prev, (i.waitAt t).next⟩ : Waits.Links) = (w.waitAt t).queue := by
          rw [h.2 t hl]
          simp [Waits.State.ipcWait, hk]
        rw [hq]
        rfl
      · rfl
    · rw [List.getElem?_eq_none (by rw [(linkCalls_core w i).threads]; omega),
        List.getElem?_eq_none (by omega)]
  exact congrArg (fun l => ({ w with threads := l } : Waits.State)) (List.ext_getElem? e)

/-- The copy of links that name thread slots keeps the invariants of the waits component and every
queue there. -/
theorem linkCalls_keeps (hw : w.WellFormed) (hh : w.Holds)
    (hi : ∀ t, (i.waitAt t).prev.all (· < w.threadCapacity) = true ∧
      (i.waitAt t).next.all (· < w.threadCapacity) = true) :
    (linkCalls w i).WellFormed ∧ (linkCalls w i).Holds ∧
      (linkCalls w i).queue = w.queue := by
  have g := linkCalls_core w i
  obtain ⟨hs, hz⟩ := holds_iff.1 hh
  have hc := chained_of_settled hw hs
  have hne : ∀ t, (w.waitAt t).kind ≠ .call → (linkCalls w i).threadAt t = w.threadAt t :=
    fun t h => by rw [linkCalls_threadAt, ite_eq_right h]
  have hd : ∀ t, ((linkCalls w i).waitAt t).direct = (w.waitAt t).direct ∧
      ((linkCalls w i).waitAt t).deadlines = (w.waitAt t).deadlines := fun t => by
    rw [linkCalls_waitAt]
    split <;> exact ⟨rfl, rfl⟩
  have hl : ∀ q t, q ∈ w.queuesOf t → (linkCalls w i).links q t = w.links q t := fun q t h => by
    cases q with
    | waiters j =>
      refine links_congr (hne t ?_) _
      rcases waiters_mem_queuesOf.1 h with h | h <;> rw [h.1] <;> decide
    | direct j => exact (hd t).1
    | deadlines => exact (hd t).2
  have hch : ∀ q, Chain (linkCalls w i) q (w.queue q) := fun q =>
    (hc.chain q).congr (by cases q <;> rfl) fun t ht => hl q t (hc.member q t ht)
  have hq : (linkCalls w i).queue = w.queue := funext fun q =>
    queue_eq_of_chain (hch q) fun t ht => hc.lt ht
  have hc' : Chained (linkCalls w i) :=
    ⟨g.threads.trans hc.threads, fun t q h => hc.within t q (g.queuesOf t ▸ h),
      fun q => by rw [hq]; exact hch q,
      fun q t h => by rw [hq] at h; rw [g.queuesOf]; exact hc.member q t h⟩
  have hk := linked_of_chained hc' fun t q h => by
    rw [g.queuesOf] at h
    rw [hq]
    exact mem_queue_of_settled hw hs h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  refine ⟨wellFormed_of hw.1 hw.2.1 (g.threads.trans hw.2.2.1)
    (fun j => notification_shape (s := w) hw j) (fun t => ?_) hw.2.2.2.2.2,
    holds_iff.2 ⟨⟨⟨fun j _ => hk _, fun t ht q h => ?_⟩, ⟨fun j hj => ⟨hk _, ?_⟩,
      fun t ht h => ?_⟩, ⟨hk _, ?_, fun t ht h => ?_⟩, fun t ht p hp => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht h => ?_⟩, hz⟩, hq⟩
  · obtain ⟨a1, a2, a3⟩ := thread_shape hw t
    change ((linkCalls w i).threadAt t).shaped w.threadCapacity = true
    rw [linkCalls_threadAt]
    split
    · exact shaped_iff.2 ⟨a1, by simp only [Waits.Links.shaped, hi t, Bool.and_self], a3⟩
    · exact shaped_threadAt hw t
  · exact h1.2 t ht q (g.queuesOf t ▸ h)
  · rw [hq]
    simp only [g.kind]
    exact (h2.1 j hj).2
  · rw [g.kind] at h
    exact (hd t).1.trans (h2.2 t ht h)
  · rw [hq]
    simp only [g.deadline]
    exact h3.2.1
  · rw [g.queuesOf] at h
    exact (hd t).2.trans (h3.2.2 t ht h)
  · rw [linkCalls_registrationAt]
    simp only [g.kind]
    exact h4 t ht p hp
  · have := h5 t ht
    by_cases e : (w.waitAt t).kind = .call
    · simp only [Waits.State.kindMatches, g.kind, g.form, g.source, g.entries, e] at this ⊢
      exact this
    · have e' : (linkCalls w i).waitAt t = w.waitAt t := congrArg (·.wait) (hne t e)
      unfold Waits.State.kindMatches at this ⊢
      rw [e']
      exact this
  · simp only [linkCalls_registrationAt, g.kind, g.sourceSlots]
    exact h6 t ht
  · rw [g.pause] at h
    exact (g.kind t).trans (h7 t ht h)

end Krepi.Proofs.Lifecycle.LinkLemmas
