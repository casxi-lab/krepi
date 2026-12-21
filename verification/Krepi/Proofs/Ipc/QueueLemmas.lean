module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: the queue of an endpoint as a list

`State.queueLinked` is a `Bool`; `QueueOk s i q` states it as a
proposition about a list `q` of thread slots: distinct, its first and last
those of the endpoint, linked by `next` (`Linked`) and by `prev`
(`PrevLinked`), each with a queued call waiting on the endpoint, and holding
every such thread of the pool. A linked queue is that of its list
(`queueOk_of_linked`), and on a well-formed state a list with these
properties is the queue and makes it linked (`queue_eq_of_ok`,
`queueLinked_of_ok`), so that a proof about a write of a queue computes the
new list and proves `QueueOk` of it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.QueueLemmas

open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas

/-- A list of thread slots linked by `next` from its first, the last with no
`next`. -/
def Linked (s : State) : List Nat → Prop
  | [] => True
  | [c] => (s.waitAt c).next = none
  | c :: d :: q => (s.waitAt c).next = some d ∧ Linked s (d :: q)

/-- A list of thread slots each with the one before it as `prev`, `p` for the
first. -/
def PrevLinked (s : State) : Option Nat → List Nat → Prop
  | _, [] => True
  | p, c :: q => (s.waitAt c).prev = p ∧ PrevLinked s (some c) q

/-- The queue of endpoint slot `i` is the list `q`: `State.queueLinked` as a
proposition. -/
structure QueueOk (s : State) (i : Nat) (q : List Nat) : Prop where
  nodup : q.Nodup
  first : (s.endpointAt i).first = q.head?
  last : (s.endpointAt i).last = q.getLast?
  linked : Linked s q
  prev : PrevLinked s none q
  queued : ∀ c ∈ q, (s.replyAt c).call = .queued ∧ (s.waitAt c).kind = .call ∧ s.waitsOn c i = true
  covers : ∀ c < s.threadCapacity, (s.replyAt c).call = .queued → s.waitsOn c i = true → c ∈ q

/-- A queue from a thread starts with it. -/
theorem queueFrom_cons {s : State} {n : Nat} {x : Option Nat} {d : Nat} {r : List Nat}
    (h : s.queueFrom n x = d :: r) : x = some d := by
  cases n with
  | zero => simp [State.queueFrom] at h
  | succ n => cases x with
    | none => simp [State.queueFrom] at h
    | some c => simp only [State.queueFrom, List.cons.injEq] at h; rw [h.1]

/-- A linked list within the fuel is the queue from its first. -/
theorem queueFrom_of_linked {s : State} : ∀ {q : List Nat} {n : Nat}, Linked s q →
    q.length ≤ n → s.queueFrom n q.head? = q
  | [], n, _, _ => queueFrom_none s n
  | [c], n + 1, h, _ => by simp only [Linked] at h; simp [State.queueFrom, h, queueFrom_none]
  | c :: d :: q, n + 1, h, hl => by
    simp only [Linked] at h
    have := queueFrom_of_linked (q := d :: q) (n := n) h.2 (by simp at hl ⊢; omega)
    simp only [List.head?_cons] at this
    simp [State.queueFrom, h.1, this]
  | [_], 0, _, hl => by simp at hl
  | _ :: _ :: _, 0, _, hl => by simp at hl

/-- A queue whose last thread has no `next` is linked. -/
theorem linked_queueFrom {s : State} : ∀ {n : Nat} {x : Option Nat},
    (∀ l, (s.queueFrom n x).getLast? = some l → (s.waitAt l).next = none) →
      Linked s (s.queueFrom n x)
  | 0, _, _ => trivial
  | _ + 1, none, _ => trivial
  | n + 1, some c, h => by
    simp only [State.queueFrom] at h ⊢
    cases hq : s.queueFrom n (s.waitAt c).next with
    | nil =>
      rw [hq] at h
      exact h c rfl
    | cons d r =>
      rw [hq] at h
      refine ⟨queueFrom_cons hq, ?_⟩
      rw [← hq]
      exact linked_queueFrom fun l hl => h l (by rw [hq] at hl; simpa using hl)

/-- The last thread of a linked list has no `next`. -/
theorem linked_last {s : State} : ∀ {q : List Nat}, Linked s q →
    ∀ l, q.getLast? = some l → (s.waitAt l).next = none
  | [], _, _, hl => by simp at hl
  | [c], h, l, hl => by simp at hl; subst hl; exact h
  | c :: d :: q, h, l, hl => linked_last h.2 l (by simpa using hl)

/-- The conjunct of the links of `prev` and of a property `A` of each
thread. -/
theorem all_zip_prev {s : State} {A : Nat → Bool} {F : Nat × Option Nat → Bool}
    (hF : ∀ c p, F (c, p) = (A c && (s.waitAt c).prev == p)) :
    ∀ (q : List Nat) (p : Option Nat), (q.zip (p :: q.map some)).all F = true ↔
      (∀ c ∈ q, A c = true) ∧ PrevLinked s p q
  | [], p => by simp [PrevLinked]
  | c :: q, p => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hF,
      beq_iff_eq, all_zip_prev hF q (some c), List.forall_mem_cons, PrevLinked]
    constructor
    · rintro ⟨⟨ha, hp⟩, hq, hpl⟩; exact ⟨⟨ha, hq⟩, hp, hpl⟩
    · rintro ⟨⟨ha, hq⟩, hp, hpl⟩; exact ⟨⟨ha, hp⟩, hq, hpl⟩

/-- A linked queue is that of its list. -/
theorem queueOk_of_linked {s : State} {i : Nat} (h : s.queueLinked i = true) :
    QueueOk s i (s.queue i) := by
  simp only [State.queueLinked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hn, hf⟩, hl⟩, hx⟩, hz⟩, hc⟩ := h
  have hz' := (all_zip_prev (A := fun c => (s.replyAt c).call == .queued &&
    (s.waitAt c).kind == .call && s.waitsOn c i) (fun _ _ => rfl) _ none).1 hz
  refine ⟨hn, hf.symm, hl.symm, ?_, hz'.2, fun c hm => ?_, fun c hcap hq hw => ?_⟩
  · refine linked_queueFrom fun l hl' => ?_
    have := hx
    simp only [State.queue] at this
    rw [hl'] at this
    simpa using this
  · have := hz'.1 c hm
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · rw [List.all_eq_true] at hc
    have := hc c (List.mem_range.2 hcap)
    simpa [hq, hw] using this

/-- On a well-formed state, a list with the properties of the queue is the
queue. -/
theorem queue_eq_of_ok {s : State} {i : Nat} {q : List Nat} (hw : s.WellFormed)
    (h : QueueOk s i q) : s.queue i = q := by
  have hlen : q.length ≤ s.threadCapacity := by
    have hsub : q ⊆ List.range s.threadCapacity := fun c hc =>
      List.mem_range.2 (lt_of_call hw (by rw [(h.queued c hc).1]; simp))
    simpa using List.Nodup.length_le_of_subset h.nodup hsub
  simp only [State.queue, h.first]
  exact queueFrom_of_linked h.linked hlen

/-- On a well-formed state, a list with the properties of the queue makes it
linked. -/
theorem queueLinked_of_ok {s : State} {i : Nat} {q : List Nat} (hw : s.WellFormed)
    (h : QueueOk s i q) : s.queueLinked i = true := by
  have hq := queue_eq_of_ok hw h
  simp only [State.queueLinked, hq, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true h.nodup, by simp [h.first]⟩, by simp [h.last]⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hl : q.getLast? with
    | none => rfl
    | some l => simp [linked_last h.linked l hl]
  · exact (all_zip_prev (A := fun c => (s.replyAt c).call == .queued &&
      (s.waitAt c).kind == .call && s.waitsOn c i) (fun _ _ => rfl) q none).2
      ⟨fun c hc => by simp [h.queued c hc], h.prev⟩
  · rw [List.all_eq_true]
    intro c hc
    by_cases hqc : (s.replyAt c).call = .queued ∧ s.waitsOn c i = true
    · simp [h.covers c (List.mem_range.1 hc) hqc.1 hqc.2]
    · have : ((s.replyAt c).call == .queued && s.waitsOn c i) = false := by
        cases h2 : s.waitsOn c i
        · simp
        · simpa [h2] using hqc
      simp [this]

end Krepi.Proofs.Ipc.QueueLemmas
