module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas

/-!
# IPC: the push of a call onto a queue

The writes of `pushQueue` (`pushQueue_waitAt`, `pushQueue_endpointAt` and
the fields that it keeps), and `QueueOk` after them: a queue whose threads,
links and endpoint are kept stays the same queue (`queueOk_frame`), and the
queue of the endpoint that a thread joins gains it at its end
(`queueOk_push`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallQueueLemmas

open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas (modifyWait_replyAt modifyWait_run)
open Krepi.Proofs.Ipc.EndQueuedLemmas (waitAt_modifyWait)

/-! ## The writes of `pushQueue` -/

theorem pushQueue_eq (s : State) (i c : Nat) : s.pushQueue i c =
    ((match (s.endpointAt i).last with
      | some l => s.modifyWait l fun w => { w with next := some c }
      | none => s).modifyWait c fun w => { w with prev := (s.endpointAt i).last, next := none }).setEndpoint
      i { s.endpointAt i with
        first := if (s.endpointAt i).last.isNone then some c else (s.endpointAt i).first,
        last := some c } := rfl

/-- `pushQueue` keeps every field but the links of two threads and the
endpoint. -/
theorem pushQueue_frame (s : State) (i c : Nat) :
    (s.pushQueue i c).caps = s.caps ∧ (s.pushQueue i c).ledger = s.ledger ∧
      (s.pushQueue i c).dispatch = s.dispatch ∧
      (s.pushQueue i c).threads.length = s.threads.length ∧
      (s.pushQueue i c).endpoints.length = s.endpoints.length ∧
      (∀ x, (s.pushQueue i c).replyAt x = s.replyAt x) ∧
      (∀ x, ((s.pushQueue i c).threadAt x).run = (s.threadAt x).run) := by
  rw [pushQueue_eq]
  cases (s.endpointAt i).last <;>
    exact ⟨rfl, rfl, rfl, by simp [State.modifyWait], by simp [State.modifyWait],
      fun x => by simp only [setEndpoint_replyAt, modifyWait_replyAt],
      fun x => by simp only [setEndpoint_threadAt, modifyWait_run]⟩

/-- The links after `pushQueue`: the thread `c` after the former last, which
has `c` as its next. -/
theorem pushQueue_waitAt {s : State} {i c : Nat} (hc : c < s.threads.length)
    (hl : ∀ l, (s.endpointAt i).last = some l → l < s.threads.length) (x : Nat) :
    (s.pushQueue i c).waitAt x =
      if x = c then { s.waitAt c with prev := (s.endpointAt i).last, next := none }
      else if (s.endpointAt i).last = some x then { s.waitAt x with next := some c }
      else s.waitAt x := by
  rw [pushQueue_eq]
  cases hlast : (s.endpointAt i).last with
  | none =>
    rw [setEndpoint_waitAt, waitAt_modifyWait]
    by_cases hx : x = c <;> simp [hx, hc]
  | some l =>
    have hl' := hl l hlast
    have hlen : (s.modifyWait l fun w => { w with next := some c }).threads.length =
        s.threads.length := by simp [State.modifyWait]
    simp only [setEndpoint_waitAt, waitAt_modifyWait, hlen]
    by_cases hx : x = c
    · subst hx
      by_cases hxl : x = l
      · subst hxl; simp [hc]
      · simp [hxl, hc]
    · by_cases hxl : x = l
      · subst hxl; simp [hx, hl']
      · simp [hx, hxl, Ne.symm hxl]

/-- The endpoint after `pushQueue`: `c` its last, and its first when the queue
was empty. -/
theorem pushQueue_endpointAt {s : State} {i c : Nat} (hi : i < s.endpoints.length) (j : Nat) :
    (s.pushQueue i c).endpointAt j =
      if j = i then { s.endpointAt i with
        first := if (s.endpointAt i).last.isNone then some c else (s.endpointAt i).first,
        last := some c } else s.endpointAt j := by
  rw [pushQueue_eq, endpointAt_setEndpoint]
  cases (s.endpointAt i).last <;> simp [State.modifyWait, hi]

/-! ## The queue after a write -/

theorem linked_congr {s s' : State} : ∀ {q : List Nat},
    (∀ x ∈ q, (s'.waitAt x).next = (s.waitAt x).next) → Linked s q → Linked s' q
  | [], _, _ => trivial
  | [c], h, hl => by simp only [Linked] at hl ⊢; rw [h c (by simp)]; exact hl
  | c :: d :: q, h, hl => by
    simp only [Linked] at hl ⊢
    exact ⟨by rw [h c (by simp)]; exact hl.1,
      linked_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl.2⟩

theorem prevLinked_congr {s s' : State} : ∀ {q : List Nat} {p : Option Nat},
    (∀ x ∈ q, (s'.waitAt x).prev = (s.waitAt x).prev) → PrevLinked s p q → PrevLinked s' p q
  | [], _, _, _ => trivial
  | c :: q, _, h, hl => by
    simp only [PrevLinked] at hl ⊢
    exact ⟨by rw [h c (by simp)]; exact hl.1,
      prevLinked_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl.2⟩

/-- A queue whose endpoint, threads and their calls are kept, with no new
queued call on it, stays the same queue. -/
theorem queueOk_frame {s s' : State} {i : Nat} {q : List Nat} (h : QueueOk s i q)
    (hcap : s'.threadCapacity = s.threadCapacity)
    (hf : (s'.endpointAt i).first = (s.endpointAt i).first)
    (hl : (s'.endpointAt i).last = (s.endpointAt i).last)
    (hw : ∀ x ∈ q, s'.waitAt x = s.waitAt x ∧ (s'.replyAt x).call = (s.replyAt x).call)
    (hc : ∀ x < s.threadCapacity, (s'.replyAt x).call = .queued → s'.waitsOn x i = true → x ∈ q) :
    QueueOk s' i q where
  nodup := h.nodup
  first := hf.trans h.first
  last := hl.trans h.last
  linked := linked_congr (fun x hx => by rw [(hw x hx).1]) h.linked
  prev := prevLinked_congr (fun x hx => by rw [(hw x hx).1]) h.prev
  queued := fun x hx => by
    obtain ⟨h1, h2⟩ := hw x hx
    simp only [State.waitsOn, h1, h2]
    exact h.queued x hx
  covers := fun x hx => hc x (hcap ▸ hx)

theorem linked_append {s s' : State} {c : Nat} : ∀ {q : List Nat}, Linked s q → q.Nodup →
    (∀ x ∈ q, q.getLast? ≠ some x → (s'.waitAt x).next = (s.waitAt x).next) →
    (∀ l, q.getLast? = some l → (s'.waitAt l).next = some c) → (s'.waitAt c).next = none →
    Linked s' (q ++ [c])
  | [], _, _, _, _, hc => hc
  | [x], _, _, _, hl, hc => ⟨hl x rfl, hc⟩
  | x :: y :: q, h, hnd, hn, hl, hc => by
    simp only [Linked] at h
    simp only [List.cons_append, Linked]
    have hx : (x :: y :: q).getLast? ≠ some x := by
      intro he
      have := List.mem_of_getLast? (by simpa using he)
      exact (List.nodup_cons.1 hnd).1 this
    refine ⟨by rw [hn x (by simp) hx]; exact h.1, ?_⟩
    have := linked_append (q := y :: q) h.2 (List.nodup_cons.1 hnd).2
      (fun z hz hz' => hn z (List.mem_cons_of_mem _ hz) (by simpa using hz'))
      (fun l hl' => hl l (by simpa using hl')) hc
    simpa using this

theorem prevLinked_append {s s' : State} {c : Nat} : ∀ {q : List Nat} {p : Option Nat},
    PrevLinked s p q → (∀ x ∈ q, (s'.waitAt x).prev = (s.waitAt x).prev) →
    (s'.waitAt c).prev = q.getLast?.or p → PrevLinked s' p (q ++ [c])
  | [], _, _, _, hc => ⟨hc, trivial⟩
  | x :: q, p, h, hp, hc => by
    simp only [PrevLinked] at h
    simp only [List.cons_append, PrevLinked]
    refine ⟨by rw [hp x (by simp)]; exact h.1,
      prevLinked_append h.2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)) ?_⟩
    rw [hc]
    cases q with
    | nil => rfl
    | cons y q => simp [List.getLast?_cons]

/-- The queue of the endpoint that `c`, a thread not in it, joins: `c` at its
end, linked after the former last. -/
theorem queueOk_push {s s' : State} {i c : Nat} {q : List Nat} (h : QueueOk s i q) (hcq : c ∉ q)
    (hcap : s'.threadCapacity = s.threadCapacity)
    (hf : (s'.endpointAt i).first = (q ++ [c]).head?) (hl : (s'.endpointAt i).last = some c)
    (hw : ∀ x ∈ q, (s'.replyAt x).call = (s.replyAt x).call ∧
      (s'.waitAt x).kind = (s.waitAt x).kind ∧ (s'.waitAt x).source = (s.waitAt x).source ∧
      (s'.waitAt x).prev = (s.waitAt x).prev ∧
      (q.getLast? ≠ some x → (s'.waitAt x).next = (s.waitAt x).next))
    (hlast : ∀ l, q.getLast? = some l → (s'.waitAt l).next = some c)
    (hc : (s'.replyAt c).call = .queued ∧ (s'.waitAt c).kind = .call ∧ s'.waitsOn c i = true ∧
      (s'.waitAt c).prev = q.getLast? ∧ (s'.waitAt c).next = none)
    (hcov : ∀ x < s.threadCapacity, x ≠ c → (s'.replyAt x).call = .queued →
      s'.waitsOn x i = true → (s.replyAt x).call = .queued ∧ s.waitsOn x i = true) :
    QueueOk s' i (q ++ [c]) where
  nodup := List.nodup_append.2 ⟨h.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact fun he => hcq (he ▸ ha)⟩
  first := hf
  last := by rw [hl]; simp
  linked := linked_append h.linked h.nodup (fun x hx hn => (hw x hx).2.2.2.2 hn) hlast hc.2.2.2.2
  prev := prevLinked_append h.prev (fun x hx => (hw x hx).2.2.2.1) (by rw [hc.2.2.2.1]; simp)
  queued := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h1, h2, h3, -⟩ := hw x hx
      simp only [State.waitsOn, h1, h2, h3]
      exact h.queued x hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  covers := fun x hx hq hwo => by
    rw [hcap] at hx
    by_cases hxc : x = c
    · subst hxc; simp
    · obtain ⟨h1, h2⟩ := hcov x hx hxc hq hwo
      exact List.mem_append_left _ (h.covers x hx h1 h2)

end Krepi.Proofs.Ipc.CallQueueLemmas
