module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitCoreLemmas

/-!
# Waits: the queues as lists

`Chain s q l` says that a queue, the waiter queue or the direct queue of a
notification or the deadline table, is linked as the list `l` of thread
slots. `State.linked` is a chain of the threads that wait in the queue
(`linked_iff`, `chain_of_linked`, `linked_of_chain`), a chain of thread slots is
the queue that a walk gives (`queue_eq_of_chain`), and the writes of a queue
compute the new list (`splice_chain`, `insertAfter_chain`, `unlink_chain`) and
keep the lists of the other queues (`splice_chain_ne`).

`Chained s` says it of all queues at once: each is a chain of threads that
have it among their queues, of which some may not have joined it yet or have
left it. It is what holds between the writes of the beginning and of the end
of a wait: `Chained.unlink`, `Chained.insertAfter`, `Chained.append` and
`Chained.joinDeadlines` give the whole effect of one write (`QueueStep`), and
`Chained.of_absent` that of a write of the slot of a thread in no queue.

`Settled s` is the conjunction of the functional invariants that read no
word. It gives `Chained s` with every thread in each of its queues
(`chained_of_settled`, `mem_queue_of_settled`), from which the queues are
linked again (`linked_of_chained`), and it holds for a state that differs in
the words alone (`settled_of_words`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitQueueLemmas

open Krepi.Spec.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas

/-! ## A queue as a list -/

/-- A queue is linked as the list `l` of distinct thread slots: its ends are
the ends of the list, and the links of each thread its neighbours in it. -/
structure Chain (s : State) (q : Queue) (l : List Nat) : Prop where
  nodup : l.Nodup
  ends : s.ends q = ⟨l.head?, l.getLast?⟩
  links : ∀ a t b, l = a ++ t :: b → s.links q t = ⟨a.getLast?, b.head?⟩

variable {s s' : State} {q q' : Queue} {t : Nat} {a b l : List Nat}

/-- A chain reads the ends of its queue and the links of its threads alone. -/
theorem Chain.congr (h : Chain s q l) (he : s'.ends q = s.ends q)
    (hl : ∀ t ∈ l, s'.links q t = s.links q t) : Chain s' q l :=
  ⟨h.nodup, he.trans h.ends, fun a t b e => (hl t (by simp [e])).trans (h.links a t b e)⟩

/-- A queue without ends is the empty chain. -/
theorem chain_nil (h : s.ends q = .none) : Chain s q [] :=
  ⟨List.nodup_nil, h, fun a t b e => by simp at e⟩

/-- A walk from no thread is empty. -/
theorem queueFrom_none (s : State) (q : Queue) (n : Nat) : s.queueFrom q n none = [] := by
  cases n <;> rfl

/-- States with equal ends and links have equal queues. -/
theorem queue_congr (hc : s'.threadCapacity = s.threadCapacity) (he : s'.ends = s.ends)
    (hl : s'.links = s.links) : s'.queue = s.queue := by
  have key : ∀ q n x, s'.queueFrom q n x = s.queueFrom q n x := fun q n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; cases x <;> simp only [State.queueFrom, hl, ih]
  funext q; simp only [State.queue, key, hc, he]

/-- A walk along a chain gives the rest of the chain. -/
theorem queueFrom_of_chain : ∀ (b a : List Nat) (n : Nat), Chain s q (a ++ b) →
    b.length ≤ n → s.queueFrom q n b.head? = b
  | [], _, n, _, _ => queueFrom_none s q n
  | t :: b, a, 0, _, hn => by simp at hn
  | t :: b, a, n + 1, h, hn => by
    have ih := queueFrom_of_chain b (a ++ [t]) n (by simpa using h) (by simpa using hn)
    simp only [List.head?_cons, State.queueFrom, h.links a t b rfl, ih]

/-- A chain of thread slots is the queue. -/
theorem queue_eq_of_chain (h : Chain s q l) (hl : ∀ t ∈ l, t < s.threadCapacity) :
    s.queue q = l := by
  have hlen : l.length ≤ s.threadCapacity := by
    simpa using List.Nodup.length_le_of_subset h.nodup
      (fun t ht => List.mem_range.2 (hl t ht) : l ⊆ List.range s.threadCapacity)
  simp only [State.queue, h.ends]
  exact queueFrom_of_chain l [] _ h hlen

/-- A walk that is not empty starts with its first thread. -/
theorem queueFrom_cons {n : Nat} {x : Option Nat} (h : s.queueFrom q n x = t :: l) :
    x = some t := by
  cases n with
  | zero => simp [State.queueFrom] at h
  | succ n => cases x with
    | none => simp [State.queueFrom] at h
    | some c => simp only [State.queueFrom, List.cons.injEq] at h; rw [h.1]

/-- The `next` link of a thread of a walk is the thread after it, if the last
one has none. -/
theorem next_of_queueFrom : ∀ (n : Nat) (x : Option Nat) (a : List Nat),
    s.queueFrom q n x = a ++ t :: b → (b = [] → (s.links q t).next = none) →
      (s.links q t).next = b.head?
  | 0, _, a, h, _ => by simp [State.queueFrom] at h
  | _ + 1, none, a, h, _ => by simp [State.queueFrom] at h
  | n + 1, some c, [], h, hb => by
    simp only [State.queueFrom, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases b with
    | nil => exact hb rfl
    | cons d b => exact queueFrom_cons h
  | n + 1, some c, d :: a, h, hb => by
    simp only [State.queueFrom, List.cons_append, List.cons.injEq] at h
    exact next_of_queueFrom n _ a h.2 hb

/-- The comparison of a value of each thread of a list with the thread before
it, `p` for the first. -/
theorem all_zip_prev {f : Nat → Option Nat} {F : Nat × Option Nat → Bool}
    (hF : ∀ t p, F (t, p) = (f t == p)) : ∀ (l : List Nat) (p : Option Nat),
      (l.zip (p :: l.map some)).all F = true ↔
        ∀ a t b, l = a ++ t :: b → f t = a.getLast?.or p
  | [], p => by simp
  | c :: l, p => by
    have hc : ∀ a : List Nat, (c :: a).getLast?.or p = a.getLast?.or (some c) := fun a => by
      rw [List.getLast?_cons]; cases a.getLast? <;> rfl
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hF,
      beq_iff_eq, all_zip_prev hF l (some c)]
    constructor
    · rintro ⟨h0, h⟩ a t b e
      cases a with
      | nil => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1]; exact h0
      | cons d a =>
        simp only [List.cons_append, List.cons.injEq] at e
        rw [← e.1, hc]; exact h a t b e.2
    · exact fun h => ⟨h [] c l rfl, fun a t b e => by rw [h (c :: a) t b (by simp [e]), hc]⟩

/-- A queue is linked exactly when it is a chain and holds the threads that
have it among their queues. -/
theorem linked_iff : s.linked q = true ↔ Chain s q (s.queue q) ∧
    ∀ t < s.threadCapacity, (t ∈ s.queue q ↔ q ∈ s.queuesOf t) := by
  have hz := all_zip_prev (f := fun t => (s.links q t).prev)
    (F := fun (t, p) => (s.links q t).prev == p) (fun _ _ => rfl) (s.queue q) none
  simp only [Option.or_none] at hz
  have hc : ((List.range s.threadCapacity).all fun t =>
      (s.queue q).contains t == (s.queuesOf t).contains q) = true ↔
      ∀ t < s.threadCapacity, (t ∈ s.queue q ↔ q ∈ s.queuesOf t) := by
    rw [List.all_eq_true]
    refine forall_congr' fun t => ?_
    rw [List.mem_range, beq_iff_eq, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [State.linked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isNone_iff_eq_none, hc]
  constructor
  · rintro ⟨⟨⟨⟨⟨hn, hf⟩, hl⟩, hx⟩, hp⟩, hm⟩
    refine ⟨⟨hn, by rw [hf, hl], fun a t b e => ?_⟩, hm⟩
    have h1 := hz.1 hp a t b e
    have h2 := next_of_queueFrom _ _ a e fun hb => by simpa [e, hb] using hx
    exact congr (congrArg Links.mk h1) h2
  · rintro ⟨h, hm⟩
    refine ⟨⟨⟨⟨⟨h.nodup, by rw [h.ends]⟩, by rw [h.ends]⟩, ?_⟩, hz.2 fun a t b e => ?_⟩, hm⟩
    · cases hl : (s.queue q).getLast? with
      | none => rfl
      | some x =>
        obtain ⟨a, e⟩ := List.getLast?_eq_some_iff.1 hl
        simp [h.links a x [] e]
    · rw [h.links a t b e]

/-- A linked queue is a chain. -/
theorem chain_of_linked (h : s.linked q = true) : Chain s q (s.queue q) := (linked_iff.1 h).1

/-- The thread slots of a linked queue are those that have it among their
queues. -/
theorem mem_queue_of_linked (h : s.linked q = true) (ht : t < s.threadCapacity) :
    t ∈ s.queue q ↔ q ∈ s.queuesOf t := (linked_iff.1 h).2 t ht

/-- A queue is linked when it is a chain of the thread slots that have it
among their queues. -/
theorem linked_of_chain (h : Chain s q l) (hl : ∀ t ∈ l, t < s.threadCapacity)
    (hm : ∀ t < s.threadCapacity, (t ∈ l ↔ q ∈ s.queuesOf t)) : s.linked q = true := by
  rw [linked_iff, queue_eq_of_chain h hl]; exact ⟨h, hm⟩

/-! ## The writes of a queue -/

/-- What follows the end of the first part of a chain is the first thread of
the second. -/
theorem follower_eq (h : Chain s q (a ++ b)) : follower s q a.getLast? = b.head? := by
  cases hl : a.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    simp [follower, h.ends, hl]
  | some x =>
    obtain ⟨a', rfl⟩ := List.getLast?_eq_some_iff.1 hl
    simp [follower, h.links a' x b (by simp)]

/-- `splice` between two parts of a chain whose middle is `m`: the chain with
the middle `m'`, nothing or the thread of the `splice`. -/
theorem splice_chain {m m' : List Nat} {w : Links} (h : Chain s q (a ++ (m ++ b)))
    (hq : q.within s.notifications.length = true) (hh : ∀ x ∈ a ++ b, Held s x q)
    (ht : Held s t q) (hta : t ∉ a) (htb : t ∉ b)
    (hm : m' = [] ∨ m' = [t] ∧ w = ⟨a.getLast?, b.head?⟩) :
    Chain (splice s q a.getLast? b.head? (m' ++ b).head? (a ++ m').getLast? t w) q
      (a ++ (m' ++ b)) := by
  have hn := h.nodup
  simp only [List.nodup_append, List.mem_append] at hn
  obtain ⟨hna, ⟨-, hnb, -⟩, hab⟩ := hn
  have hab : ∀ x ∈ a, x ∉ b := fun x hx hx' => hab x hx x (Or.inr hx') rfl
  have hl := fun x => splice_links (u := (m' ++ b).head?) (v := (a ++ m').getLast?) (w := w)
    (fun y hy => hh y (List.mem_append_left b (List.mem_of_getLast? hy)))
    (fun y hy => hh y (List.mem_append_right a (List.mem_of_head? hy))) ht x
  -- the threads before the middle
  have hA : ∀ a1 x a2, a = a1 ++ x :: a2 → (splice s q a.getLast? b.head? (m' ++ b).head?
      (a ++ m').getLast? t w).links q x = ⟨a1.getLast?, (a2 ++ (m' ++ b)).head?⟩ := by
    intro a1 x a2 e
    have hxa : x ∈ a := by simp [e]
    have h0 := h.links a1 x (a2 ++ (m ++ b)) (by simp [e])
    have h1 : b.head? ≠ some x := fun hb => hab x hxa (List.mem_of_head? hb)
    rw [hl, ite_eq_right (fun hx : x = t => hta (hx ▸ hxa)), ite_eq_right h1, h0]
    cases a2 with
    | nil => simp [e]
    | cons d a2 =>
      have h2 : a.getLast? ≠ some x := fun hx => by
        rw [e] at hx hna
        have : x ∈ d :: a2 := List.mem_of_getLast? (by simpa using hx)
        exact (List.nodup_cons.1 (List.nodup_append.1 hna).2.1).1 this
      rw [ite_eq_right h2]; simp
  -- the threads after the middle
  have hB : ∀ b1 x b2, b = b1 ++ x :: b2 → (splice s q a.getLast? b.head? (m' ++ b).head?
      (a ++ m').getLast? t w).links q x = ⟨((a ++ m') ++ b1).getLast?, b2.head?⟩ := by
    intro b1 x b2 e
    have hxb : x ∈ b := by simp [e]
    have h0 := h.links (a ++ m ++ b1) x b2 (by simp [e])
    have h1 : a.getLast? ≠ some x := fun ha => hab x (List.mem_of_getLast? ha) hxb
    rw [hl, ite_eq_right (fun hx : x = t => htb (hx ▸ hxb)), ite_eq_right h1, h0]
    cases b1 with
    | nil => simp [e]
    | cons d b1 =>
      have h2 : b.head? ≠ some x := fun hx => by
        rw [e] at hx hnb
        have : d = x := by simpa using hx
        exact (List.nodup_cons.1 hnb).1 (by simp [this])
      rw [ite_eq_right h2]
      simp [List.getLast?_cons]
  refine ⟨?_, ?_, fun a1 x b1 e => ?_⟩
  · rcases hm with rfl | ⟨rfl, -⟩
    · simp only [List.nil_append, List.nodup_append]
      exact ⟨hna, hnb, fun x hx y hy e => hab x hx (e ▸ hy)⟩
    · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons]
      refine ⟨hna, ⟨by simp, hnb, ?_⟩, ?_⟩
      · rintro x (rfl | hx) y hy rfl
        · exact htb hy
        · cases hx
      · rintro x hx y ((rfl | hy) | hy) rfl
        · exact hta hx
        · cases hy
        · exact hab x hx hy
  · rw [splice_ends hq, h.ends]
    refine congr (congrArg Ends.mk ?_) ?_
    · cases a <;> simp
    · cases b <;> simp [List.getLast?_cons]
  · have hT : x = t → a1 = a → b1 = b → m' = [t] → (splice s q a.getLast? b.head? (m' ++ b).head?
        (a ++ m').getLast? t w).links q x = ⟨a1.getLast?, b1.head?⟩ := by
      rintro rfl rfl rfl h1
      rcases hm with h2 | ⟨-, rfl⟩
      · rw [h1] at h2; cases h2
      · rw [hl, ite_eq_left rfl]
    rcases List.append_eq_append_iff.1 e with ⟨a2, h1, e1⟩ | ⟨a2, h1, e1⟩
    · rcases List.append_eq_append_iff.1 e1 with ⟨a3, h2, e2⟩ | ⟨a3, h2, e2⟩
      · rw [hB a3 x b1 e2, h1, h2, List.append_assoc]
      · cases a3 with
        | nil => rw [hB [] x b1 e2.symm, h1, h2]; simp
        | cons d a3 =>
          simp only [List.cons_append, List.cons.injEq] at e2
          rcases hm with hm | ⟨hm, -⟩
          · rw [hm] at h2; simp at h2
          · rw [hm] at h2
            rcases List.append_eq_singleton_iff.1 h2.symm with ⟨h3, h4⟩ | ⟨-, h4⟩
            · simp only [List.cons.injEq] at h4
              exact hT (e2.1.trans h4.1) (by simp [h1, h3]) (by simp [e2.2, h4.2]) hm
            · cases h4
    · cases a2 with
      | nil =>
        rw [List.append_nil] at h1
        rcases hm with hm | ⟨hm, -⟩
        · rw [hB [] x b1 (by simpa [hm] using e1.symm), h1, hm]; simp
        · rw [hm] at e1
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
          exact hT e1.1 h1.symm e1.2 hm
      | cons d a2 =>
        simp only [List.cons_append, List.cons.injEq] at e1
        rw [hA a1 x a2 (by rw [h1, e1.1]), e1.2]

/-- `insertAfter` of a thread between two parts of a chain. -/
theorem insertAfter_chain (h : Chain s q (a ++ b)) (hq : q.within s.notifications.length = true)
    (hh : ∀ x ∈ a ++ b, Held s x q) (ht : Held s t q) (hta : t ∉ a) (htb : t ∉ b)
    {prev : Option Nat} (hp : prev = a.getLast?) :
    Chain (s.insertAfter q prev t) q (a ++ t :: b) := by
  subst hp
  rw [insertAfter_eq, follower_eq h]
  simpa using splice_chain (m := []) (m' := [t]) h hq hh ht hta htb (Or.inr ⟨rfl, rfl⟩)

/-- `unlink` of a thread of a chain: the chain without it, and the thread
without links in the queue. -/
theorem unlink_chain (h : Chain s q (a ++ t :: b)) (hq : q.within s.notifications.length = true)
    (hh : ∀ x ∈ a ++ t :: b, Held s x q) :
    Chain (s.unlink q t) q (a ++ b) ∧ (s.unlink q t).links q t = .none := by
  have hn := h.nodup
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn
  have ht : Held s t q := hh t (by simp)
  rw [unlink_eq, h.links a t b rfl]
  refine ⟨?_, ?_⟩
  · simpa using splice_chain (m := [t]) (m' := []) (t := t) (w := .none) (by simpa using h) hq
      (fun x hx => hh x (by rcases List.mem_append.1 hx with hx | hx <;> simp [hx])) ht
      (fun hx => hn.2.2 t hx t (Or.inl rfl) rfl) hn.2.1.1 (Or.inl rfl)
  · rw [splice_links (fun x hx => hh x (by simp [List.mem_of_getLast? hx]))
      (fun x hx => hh x (by simp [List.mem_of_head? hx])) ht]
    simp

/-- `splice` keeps the chain of another queue, when the threads that it writes
and that the other queue holds have different places in the two. -/
theorem splice_chain_ne {p n u v : Option Nat} {w : Links} (h : Chain s q' l) (hq : q' ≠ q)
    (hx : ∀ x ∈ l, x = t ∨ p = some x ∨ n = some x → Apart s x q q') :
    Chain (splice s q p n u v t w) q' l :=
  h.congr (splice_ends_ne hq) fun x hm => splice_links_ne (hx x hm)

/-! ## The deadline table -/

/-- In a list in the order of `D`, the members with a value at most `d` come
before the others. -/
theorem filter_append_filter {D : Nat → Nat} (d : Nat) : ∀ {l : List Nat},
    l.Pairwise (fun x y => D x ≤ D y) → (l.filter (D · ≤ d)) ++ (l.filter (d < D ·)) = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases hx : D x ≤ d
    · simp [hx, Nat.not_lt.2 hx, filter_append_filter d h.2]
    · have h1 : l.filter (D · ≤ d) = [] := by
        rw [List.filter_eq_nil_iff]
        exact fun y hy => by simpa using Nat.lt_of_lt_of_le (Nat.lt_of_not_le hx) (h.1 y hy)
      have := filter_append_filter d h.2
      rw [h1, List.nil_append] at this
      simp [hx, Nat.lt_of_not_le hx, h1, this]

/-- The list stays in its order with a member of the value `d` between
them. -/
theorem pairwise_insert {D : Nat → Nat} {d : Nat} (h : l.Pairwise (fun x y => D x ≤ D y))
    (ht : D t = d) : (l.filter (D · ≤ d) ++ t :: l.filter (d < D ·)).Pairwise
      (fun x y => D x ≤ D y) := by
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun x hx => ?_, h.filter _⟩, fun x hx y hy => ?_⟩
  · have := (List.mem_filter.1 hx).2
    simp only [decide_eq_true_eq] at this
    omega
  · have h1 := (List.mem_filter.1 hx).2
    simp only [decide_eq_true_eq] at h1
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have h2 := (List.mem_filter.1 hy).2
      simp only [decide_eq_true_eq] at h2
      omega

/-- The threads of the deadline table whose deadline is not later than `d`. -/
def before (s : State) (d : UInt64) : List Nat :=
  (s.queue .deadlines).filter fun t => (s.waitAt t).deadline.toNat ≤ d.toNat

/-- The threads of the deadline table whose deadline is later than `d`. -/
def after (s : State) (d : UInt64) : List Nat :=
  (s.queue .deadlines).filter fun t => d.toNat < (s.waitAt t).deadline.toNat

/-- The deadlines of the deadline table do not fall along it. -/
def InOrder (s : State) : Prop := (s.queue .deadlines).Pairwise
  fun t u => (s.waitAt t).deadline.toNat ≤ (s.waitAt u).deadline.toNat

/-- A deadline table in its order is the threads before a deadline, then those
after it. -/
theorem before_append_after (h : InOrder s) (d : UInt64) :
    before s d ++ after s d = s.queue .deadlines :=
  filter_append_filter (D := fun t => (s.waitAt t).deadline.toNat) d.toNat h

/-! ## All queues -/

/-- Every queue is a chain of threads that have it among their queues, and the
threads wait on notifications of the pool. A thread may have a queue that it
has not joined yet or that it has left. -/
structure Chained (s : State) : Prop where
  threads : s.threads.length = s.threadCapacity
  within : ∀ t, ∀ q ∈ s.queuesOf t, q.within s.notifications.length = true
  chain : ∀ q, Chain s q (s.queue q)
  member : ∀ q, ∀ t ∈ s.queue q, q ∈ s.queuesOf t

/-- A write of queue `q` alone: the links and the ends that hold the other
queues are as they were, and `q` is the list `l`. -/
structure QueueStep (s s' : State) (q : Queue) (l : List Nat) : Prop where
  core : SameCore s s'
  free : FreeLinks s s'
  chained : Chained s'
  queue : s'.queue q = l
  others : ∀ q', q' ≠ q → s'.queue q' = s.queue q'
  links : ∀ q' x, q' ≠ q → q' ∈ s.queuesOf x → s'.links q' x = s.links q' x

/-- The threads of the queues of a chained state are thread slots. -/
theorem Chained.lt (h : Chained s) (ht : t ∈ s.queue q) : t < s.threadCapacity :=
  h.threads ▸ lt_of_kind (kind_of_mem_queuesOf (h.member q t ht))

/-- `splice` of a thread with the queue among its queues. -/
theorem Chained.splice {p n u v : Option Nat} {w : Links} (h : Chained s)
    (ht : q ∈ s.queuesOf t) (hp : ∀ x, p = some x → x ∈ s.queue q)
    (hn : ∀ x, n = some x → x ∈ s.queue q) (hl : Chain (splice s q p n u v t w) q l)
    (hm : ∀ x ∈ l, x = t ∨ x ∈ s.queue q) : QueueStep s (splice s q p n u v t w) q l := by
  have hc : SameCore s (WaitCoreLemmas.splice s q p n u v t w) := sameCore_splice
  have hmem : ∀ x, x = t ∨ p = some x ∨ n = some x → q ∈ s.queuesOf x := by
    rintro x (rfl | hx | hx)
    · exact ht
    · exact h.member q x (hp x hx)
    · exact h.member q x (hn x hx)
  have hlm : ∀ x ∈ l, q ∈ s.queuesOf x := fun x hx =>
    (hm x hx).elim (fun e => e ▸ ht) (h.member q x)
  have hql : (WaitCoreLemmas.splice s q p n u v t w).queue q = l :=
    queue_eq_of_chain hl fun x hx => by
      rw [hc.threadCapacity, ← h.threads]; exact lt_of_kind (kind_of_mem_queuesOf (hlm x hx))
  have ho : ∀ q', q' ≠ q → Chain (WaitCoreLemmas.splice s q p n u v t w) q' (s.queue q') ∧
      (WaitCoreLemmas.splice s q p n u v t w).queue q' = s.queue q' := fun q' hq' => by
    have h1 : Chain (WaitCoreLemmas.splice s q p n u v t w) q' (s.queue q') :=
      splice_chain_ne (h.chain q') hq' fun x hx hx' =>
        apart_of_mem (hmem x hx') (h.member q' x hx) hq'
    exact ⟨h1, queue_eq_of_chain h1 fun x hx => by rw [hc.threadCapacity]; exact h.lt hx⟩
  refine ⟨hc, freeLinks_splice hmem, ⟨by rw [hc.threads, hc.threadCapacity, h.threads],
    fun x q' => by rw [hc.queuesOf, hc.notifications]; exact h.within x q', fun q' => ?_,
    fun q' => ?_⟩, hql, fun q' hq' => (ho q' hq').2, fun q' x hq' hx => splice_links_ne
      fun hx' => apart_of_mem (hmem x hx') hx hq'⟩ <;> by_cases hq' : q' = q
  · subst hq'; rw [hql]; exact hl
  · rw [(ho q' hq').2]; exact (ho q' hq').1
  · subst hq'; rw [hql]; exact fun x hx => by rw [hc.queuesOf]; exact hlm x hx
  · rw [(ho q' hq').2]; exact fun x hx => by rw [hc.queuesOf]; exact h.member q' x hx

/-- The threads of a queue hold a place in it. -/
theorem Chained.held (h : Chained s) (ht : t ∈ s.queue q) : Held s t q :=
  held_of_mem (h.member q t ht)

/-- `unlink` of a thread of a queue: the queue without it. -/
theorem Chained.unlink (h : Chained s) (ht : t ∈ s.queue q) :
    QueueStep s (s.unlink q t) q ((s.queue q).erase t) ∧ (s.unlink q t).links q t = .none := by
  obtain ⟨a, b, e⟩ := List.append_of_mem ht
  have hc := h.chain q
  rw [e] at hc
  have hta : t ∉ a := fun hx => by
    have := hc.nodup
    rw [List.nodup_append] at this
    exact this.2.2 t hx t (List.mem_cons_self ..) rfl
  obtain ⟨h1, h2⟩ := unlink_chain hc (h.within t q (h.member q t ht))
    fun x hx => h.held (e ▸ hx)
  have he : (s.queue q).erase t = a ++ b := by
    rw [e, List.erase_append_right _ hta, List.erase_cons_head]
  have hl := hc.links a t b rfl
  refine ⟨?_, h2⟩
  rw [he]
  rw [unlink_eq, hl] at h1 ⊢
  exact h.splice (h.member q t ht)
    (fun x hx => e ▸ List.mem_append_left _ (List.mem_of_getLast? hx))
    (fun x hx => e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_head? hx))) h1
    fun x hx => Or.inr (by
      rw [e]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx])

/-- `insertAfter` of a thread into a queue among its queues that it has not
joined, between two parts of it. -/
theorem Chained.insertAfter (h : Chained s) (hq : q ∈ s.queuesOf t) (ht : t ∉ s.queue q)
    (e : s.queue q = a ++ b) {prev : Option Nat} (hp : prev = a.getLast?) :
    QueueStep s (s.insertAfter q prev t) q (a ++ t :: b) := by
  have hc := h.chain q
  rw [e] at hc ht
  have ⟨h1, h2⟩ := not_or.1 fun hx => ht (List.mem_append.2 hx)
  have hn := insertAfter_chain hc (h.within t q hq) (fun x hx => h.held (e ▸ hx))
    (held_of_mem hq) h1 h2 hp
  rw [insertAfter_eq] at hn ⊢
  subst hp
  refine h.splice hq (fun x hx => e ▸ List.mem_append_left _ (List.mem_of_getLast? hx))
    (fun x hx => ?_) hn fun x hx => ?_
  · rw [follower_eq hc] at hx
    exact e ▸ List.mem_append_right _ (List.mem_of_head? hx)
  · rw [e]
    rcases List.mem_append.1 hx with hx | hx
    · simp [hx]
    · rcases List.mem_cons.1 hx with hx | hx <;> simp [hx]

/-- `append` of a thread to a queue among its queues that it has not
joined. -/
theorem Chained.append (h : Chained s) (hq : q ∈ s.queuesOf t) (ht : t ∉ s.queue q) :
    QueueStep s (s.append q t) q (s.queue q ++ [t]) :=
  h.insertAfter hq ht (List.append_nil _).symm (by rw [(h.chain q).ends])

/-- `joinDeadlines` of a thread with the deadline `d` that has not joined the
deadline table. -/
theorem Chained.joinDeadlines {d : UInt64} (h : Chained s) (ho : InOrder s)
    (hq : .deadlines ∈ s.queuesOf t) (ht : t ∉ s.queue .deadlines) (hd : d ≠ 0) :
    QueueStep s (s.joinDeadlines t d) .deadlines (before s d ++ t :: after s d) := by
  rw [State.joinDeadlines, ite_eq_right (by simpa using hd)]
  exact h.insertAfter hq ht (before_append_after ho d).symm rfl

/-- A write of the slot of a thread that no queue holds keeps every queue. -/
theorem Chained.of_absent (h : Chained s) (ht : ∀ q, t ∉ s.queue q)
    (hcaps : s'.caps = s.caps) (hlen : s'.threads.length = s.threads.length)
    (hn : s'.notifications = s.notifications) (hd : s'.deadlines = s.deadlines)
    (ho : ∀ x, x ≠ t → s'.threadAt x = s.threadAt x)
    (hw : ∀ q ∈ s'.queuesOf t, q.within s.notifications.length = true) :
    Chained s' ∧ ∀ q, s'.queue q = s.queue q := by
  have hcap : s'.threadCapacity = s.threadCapacity := by
    simp only [State.threadCapacity, State.table, hcaps]
  have hqo : ∀ x, x ≠ t → s'.queuesOf x = s.queuesOf x := fun x hx =>
    queuesOf_congr (by simp only [State.waitAt, ho x hx]) (by simp only [State.waitAt, ho x hx])
      (by simp only [State.waitAt, ho x hx]) fun p => by simp only [State.registrationAt, ho x hx]
  have hne : ∀ q, ∀ x ∈ s.queue q, x ≠ t := fun q x hx e => ht q (e ▸ hx)
  have hc : ∀ q, Chain s' q (s.queue q) := fun q =>
    (h.chain q).congr (by cases q <;> simp only [State.ends, State.notificationAt, hn, hd])
      fun x hx => links_congr (ho x (hne q x hx)) q
  have hq : ∀ q, s'.queue q = s.queue q := fun q =>
    queue_eq_of_chain (hc q) fun x hx => by rw [hcap]; exact h.lt hx
  refine ⟨⟨by rw [hlen, hcap, h.threads], fun x q hx => ?_, fun q => hq q ▸ hc q,
    fun q x hx => ?_⟩, hq⟩
  · rw [hn]
    by_cases e : x = t
    · subst e; exact hw q hx
    · rw [hqo x e] at hx; exact h.within x q hx
  · rw [hq] at hx; rw [hqo x (hne q x hx)]; exact h.member q x hx

/-- In a chained state where every thread is in each of its queues, every queue
is linked. -/
theorem linked_of_chained (h : Chained s) (hf : ∀ t, ∀ q ∈ s.queuesOf t, t ∈ s.queue q)
    (q : Queue) : s.linked q = true :=
  linked_iff.2 ⟨h.chain q, fun t _ => ⟨h.member q t, hf t q⟩⟩

/-! ## Settled states -/

/-- The functional invariants that read no word: all but
`State.DirectWaitsOnZero`. -/
abbrev Settled (s : State) : Prop :=
  s.WaiterQueuesLinked ∧ s.DirectQueuesLinked ∧ s.DeadlinesLinked ∧ s.RegistrationsLinked ∧
    s.KindsMatch ∧ s.SourcesDistinct ∧ s.PausesSettled

/-- The functional invariants are those that read no word and
`State.DirectWaitsOnZero`. -/
theorem holds_iff : s.Holds ↔ Settled s ∧ s.DirectWaitsOnZero :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h8⟩, h7⟩,
    fun ⟨⟨h1, h2, h3, h4, h5, h6, h8⟩, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Every queue of the pool of a settled state is linked. -/
theorem linked_of_settled (hw : s.WellFormed) (h : Settled s)
    (hq : q.within s.notifications.length = true) : s.linked q = true := by
  rw [hw.2.1] at hq
  cases q with
  | waiters i => exact h.1.1 i (by simpa [Queue.within] using hq)
  | direct i => exact (h.2.1.1 i (by simpa [Queue.within] using hq)).1
  | deadlines => exact h.2.2.1.1

/-- In a settled state every queue is a chain of threads that wait in it. -/
theorem chained_of_settled (hw : s.WellFormed) (h : Settled s) : Chained s := by
  have hwi : ∀ t, ∀ q ∈ s.queuesOf t, q.within s.notifications.length = true := fun t q hq => by
    rw [hw.2.1]
    exact h.1.2 t (hw.2.2.1 ▸ lt_of_kind (kind_of_mem_queuesOf hq)) q hq
  have hno : ∀ q, ¬ q.within s.notifications.length = true → s.queue q = [] := fun q hq => by
    simp only [State.queue, ends_of_not_within hq]; exact queueFrom_none ..
  refine ⟨hw.2.2.1, hwi, fun q => ?_, fun q t ht => ?_⟩ <;>
    by_cases hq : q.within s.notifications.length = true
  · exact chain_of_linked (linked_of_settled hw h hq)
  · rw [hno q hq]; exact chain_nil (ends_of_not_within hq)
  · exact (mem_queue_of_linked (linked_of_settled hw h hq) (queue_lt hw q t ht)).1 ht
  · rw [hno q hq] at ht; cases ht

/-- In a settled state every thread is in each of its queues. -/
theorem mem_queue_of_settled (hw : s.WellFormed) (h : Settled s) (hq : q ∈ s.queuesOf t) :
    t ∈ s.queue q :=
  (mem_queue_of_linked (linked_of_settled hw h ((chained_of_settled hw h).within t q hq))
    (hw.2.2.1 ▸ lt_of_kind (kind_of_mem_queuesOf hq))).2 hq

/-- The queues of a thread of a settled state are distinct. -/
theorem nodup_of_settled (hw : s.WellFormed) (h : Settled s) (t : Nat) : (s.queuesOf t).Nodup :=
  queuesOf_nodup fun hk =>
    (h.2.2.2.2.2.1 t (hw.2.2.1 ▸ lt_of_kind (by rw [hk]; simp))).2 hk

/-- The first thread of the ends of a queue is the first of the queue, and it
waits in the queue. -/
theorem first_of_settled (hw : s.WellFormed) (hs : Settled s) (q : Queue) :
    (s.ends q).first = (s.queue q).head? ∧ ∀ x, (s.ends q).first = some x → q ∈ s.queuesOf x := by
  have hc := chained_of_settled hw hs
  have e : (s.ends q).first = (s.queue q).head? := congrArg Ends.first (hc.chain q).ends
  exact ⟨e, fun x hx => hc.member q x (List.mem_of_head? (e ▸ hx))⟩

/-- The reference of a thread that waits resolves to its slot. -/
theorem resolve_of_pending (hw : s.WellFormed) (hs : Settled s)
    (hk : (s.waitAt t).kind ≠ .none) :
    s.resolveThread (s.threadRef t) = .ok t ∧ (s.threadRef t).slot.toNat = t := by
  have ht : t < s.threadCapacity := hw.2.2.1 ▸ lt_of_kind hk
  have h := hs.2.2.2.2.1 t ht
  simp only [State.kindMatches, Bool.or_eq_true, beq_iff_eq, hk, false_or, Bool.and_eq_true] at h
  exact ⟨resolveThread_threadRef ht h.1.1, threadRef_slot ht⟩

/-! ## Writes of a word -/

/-- Two states that differ in the words of the notifications alone. -/
structure SameButWords (s s' : State) : Prop where
  caps : s'.caps = s.caps
  bounds : s'.bounds = s.bounds
  threads : s'.threads = s.threads
  deadlines : s'.deadlines = s.deadlines
  notifications : s'.notifications.length = s.notifications.length
  waiters : ∀ i, (s'.notificationAt i).waiters = (s.notificationAt i).waiters
  direct : ∀ i, (s'.notificationAt i).direct = (s.notificationAt i).direct

/-- A write of a notification slot that keeps the ends of its queues writes a
word alone. -/
theorem sameButWords_modify (s : State) (i : Nat) {f : Notification → Notification}
    (hf : ∀ n, (f n).waiters = n.waiters ∧ (f n).direct = n.direct) :
    SameButWords s (s.modifyNotification i f) := by
  refine ⟨rfl, rfl, rfl, rfl, (modifyNotification_frame s i f).2.2.2.2, fun j => ?_,
    fun j => ?_⟩ <;>
    rw [notificationAt_modifyNotification] <;> split <;> simp_all

namespace SameButWords

/-- The thread slots are equal. -/
theorem threadAt (h : SameButWords s s') : s'.threadAt = s.threadAt := by
  funext t; simp only [State.threadAt, h.threads]

/-- The wait records are equal. -/
theorem waitAt (h : SameButWords s s') : s'.waitAt = s.waitAt := by
  funext t; simp only [State.waitAt, h.threadAt]

/-- The registrations are equal. -/
theorem registrationAt (h : SameButWords s s') : s'.registrationAt = s.registrationAt := by
  funext t p; simp only [State.registrationAt, h.threadAt]

/-- The object table is equal. -/
theorem table (h : SameButWords s s') : s'.table = s.table := congrArg (·.objects) h.caps

/-- The thread capacity is equal. -/
theorem threadCapacity (h : SameButWords s s') : s'.threadCapacity = s.threadCapacity := by
  simp only [State.threadCapacity, h.table]

/-- The ends of every queue are equal. -/
theorem ends (h : SameButWords s s') : s'.ends = s.ends := by
  funext q; cases q <;> simp only [State.ends, h.waiters, h.direct, h.deadlines]

/-- The links of every thread are equal. -/
theorem links (h : SameButWords s s') : s'.links = s.links := by
  funext q t; exact links_congr (congrFun h.threadAt t) q

/-- The queues do not read the words. -/
theorem queue (h : SameButWords s s') : s'.queue = s.queue :=
  queue_congr h.threadCapacity h.ends h.links

/-- The notification slots of every wait set are equal. -/
theorem sourceSlots (h : SameButWords s s') : s'.sourceSlots = s.sourceSlots := by
  funext t; exact sourceSlots_congr fun p => by rw [h.registrationAt]

/-- The queues of every thread are equal. -/
theorem queuesOf (h : SameButWords s s') : s'.queuesOf = s.queuesOf := by
  funext t
  exact queuesOf_congr (by rw [h.waitAt]) (by rw [h.waitAt]) (by rw [h.waitAt])
    fun p => by rw [h.registrationAt]

/-- A write of a word keeps the state well-formed. -/
theorem wellFormed (h : SameButWords s s') (hw : s.WellFormed) : s'.WellFormed := by
  refine wellFormed_of (by rw [h.caps]; exact hw.1)
    (by rw [h.notifications, h.table]; exact hw.2.1)
    (by rw [h.threads, h.threadCapacity]; exact hw.2.2.1) (fun i => ?_)
    (fun t => by rw [h.threadCapacity, h.threadAt]; exact shaped_threadAt hw t)
    (by rw [h.threadCapacity, h.deadlines]; exact hw.2.2.2.2.2)
  have := notification_shape hw i
  rwa [Notification.shaped, ← h.waiters, ← h.direct, ← h.threadCapacity] at this

end SameButWords

/-- A write of a word keeps a settled state settled. -/
theorem settled_of_words (h : SameButWords s s') (hs : Settled s) : Settled s' := by
  have hl : ∀ q, s'.linked q = s.linked q := fun q => by
    simp only [State.linked, h.queue, h.ends, h.links, h.threadCapacity, h.queuesOf]
  have hk : ∀ t, s'.kindMatches t = s.kindMatches t := fun t => by
    simp only [State.kindMatches, State.resolveThread, State.threadRef, h.waitAt, h.table]
  have hn : ∀ x, s'.sourceNamed x = s.sourceNamed x := fun x => by
    simp only [State.sourceNamed, h.caps]
  unfold Settled at hs ⊢
  simp only [State.WaiterQueuesLinked, State.DirectQueuesLinked, State.DeadlinesLinked,
    State.RegistrationsLinked, State.KindsMatch, State.SourcesDistinct, State.PausesSettled,
    hl, hk, hn, h.table, h.threadCapacity, h.queuesOf, h.queue, h.waitAt, h.registrationAt,
    h.sourceSlots]
  exact hs

end Krepi.Proofs.Waits.WaitQueueLemmas
