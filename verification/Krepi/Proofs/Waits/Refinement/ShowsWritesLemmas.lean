module

public import Krepi.Proofs.Waits.Refinement.MovedLemmas
public import Krepi.Proofs.Waits.Refinement.ShowsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the writes of a view that stands for a state

Each write of the code on the view is the write of the specification on the state: the record of
a present thread (`Shows.putThread`, `Shows.putRecord`), a position of its wait set
(`Shows.putHeld`), a present notification (`Shows.putNotice`), and from these the links and the
ends of a queue (`Shows.putLinks`, `Shows.putEnds`). The code makes the three writes of a queue in
the order of the specification, so `Shows.splice` asks only that the threads written follow the
queue; `Shows.leave` and `Shows.join` are its two uses, and `Shows.clear` frees positions.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (ObjectTable Pool)
open Krepi.Spec.Waits
open Krepi.Statements.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ShowsLemmas

/-- A change of the ends of a queue as the write of whole ends. -/
theorem modifyEnds_const (s : State) (q : Queue) (f : Ends → Ends) :
    s.modifyEnds q f = s.modifyEnds q fun _ => f (s.ends q) := by
  cases q <;> rfl

/-- A change of the links of a thread as the write of whole links. -/
theorem modifyLinks_const (s : State) (q : Queue) (t : Nat) (f : Links → Links) :
    s.modifyLinks q t f = s.modifyLinks q t fun _ => f (s.links q t) := by
  cases q with
  | direct | deadlines => rfl
  | waiters i =>
    by_cases hk : ((s.waitAt t).kind == .waitSet) = true
    · simp only [State.modifyLinks, State.links, hk, ↓reduceIte]
      cases s.positionOf t i with
      | none => rfl
      | some p => simp only [Option.bind_some]; cases s.registrationAt t p <;> rfl
    · simp only [State.modifyLinks, State.links, hk, Bool.false_eq_true, ↓reduceIte]; rfl

namespace Shows

variable {a : ObjectTable} {V₀ V : View} {s s' : State} {t i : Nat} {r : objects.ObjectRef}
  {q : waits.Queue}

/-! ## The four writes -/

/-- What the relation reads of a state. -/
theorem of_reads (h : Shows a V₀ V s) (hc : s'.caps = s.caps)
    (hn : s'.notifications.length = s.notifications.length)
    (ht : s'.threads.length = s.threads.length) (h1 : ∀ i, s'.waitAt i = s.waitAt i)
    (h2 : ∀ i, (s'.threadAt i).registrations = (s.threadAt i).registrations)
    (h3 : ∀ i, s'.notificationAt i = s.notificationAt i) (h4 : s'.deadlines = s.deadlines) :
    Shows a V₀ V s' where
  table := (congrArg (·.objects) hc).trans h.table
  threads_le := h.threads_le
  threads_len := ht.trans h.threads_len
  notices_le := h.notices_le
  notices_len := hn.trans h.notices_len
  wait i := by rw [h1]; exact h.wait i
  set i := by rw [h2]; exact h.set i
  notice i := by rw [h3]; exact h.notice i
  deadlines := h.deadlines.trans h4.symm

/-- The record of a present thread is written; the state may change its results as well. -/
theorem putThread (h : Shows a V₀ V s) {t : U32} {x : waits.WaitRecord}
    {f : ThreadSlot → ThreadSlot} (hx : Present a .thread t.val x.wait.thread)
    (hv : waitVal x = (f (s.threadAt t.val)).wait)
    (hr : (f (s.threadAt t.val)).registrations = (s.threadAt t.val).registrations)
    (hp : Packed x.wait) : Shows a V₀ (views.put V t x) (s.modifyThread t.val f) := by
  obtain ⟨hc, -, hn, hd, ht⟩ := modifyThread_frame s t.val f
  have hl := present_lt hx
  have he : ∀ i, (s.modifyThread t.val f).threadAt i =
      if i = t.val then f (s.threadAt t.val) else s.threadAt i := fun i => by
    rw [threadAt_modifyThread, h.threads_len]; simp only [hl, and_true]
  exact {
    table := (congrArg (·.objects) hc).trans h.table
    threads_le := h.threads_le
    threads_len := ht.trans h.threads_len
    notices_le := h.notices_le
    notices_len := (congrArg List.length hn).trans h.notices_len
    wait := fun i => by
      rw [State.waitAt, he]
      show WaitShows a i _ (put V.wait t.val x i) _
      by_cases hi : i = t.val
      · subst hi
        rw [put_self (hl.trans_le h.threads_le), ite_eq_left rfl]
        exact .of_present hx hv hp
      · rw [put_ne hi, ite_eq_right hi]; exact h.wait i
    set := fun i => by
      rw [he]
      split
      · next hi => rw [hr, ← hi]; exact h.set i
      · exact h.set i
    notice := fun i => by rw [State.notificationAt, hn]; exact h.notice i
    deadlines := h.deadlines.trans hd.symm }

/-- The record of a present thread is written. -/
theorem putRecord (h : Shows a V₀ V s) {t : U32} {x : waits.WaitRecord}
    {f : WaitRecord → WaitRecord} (hx : Present a .thread t.val x.wait.thread)
    (hv : waitVal x = f (s.waitAt t.val)) (hp : Packed x.wait) :
    Shows a V₀ (views.put V t x) (s.modifyWait t.val f) :=
  h.putThread hx hv rfl hp

/-- A position of the wait set of a present thread is written, under that thread. -/
protected theorem putHeld (h : Shows a V₀ V s) (hr : Present a .thread t r) (p : Nat)
    (x : Option waits.Registered) :
    Shows a V₀ (putHeld views V r p x) (s.setRegistration t p (x.map registrationOf)) := by
  obtain ⟨hc, -, hn, hd, ht⟩ := setRegistration_frame s t p (x.map registrationOf)
  have hl := present_lt hr
  exact {
    table := (congrArg (·.objects) hc).trans h.table
    threads_le := h.threads_le
    threads_len := ht.trans h.threads_len
    notices_le := h.notices_le
    notices_len := (congrArg List.length hn).trans h.notices_len
    wait := fun i => by rw [(setRegistration_reads ..).1]; exact h.wait i
    set := fun i => by
      show SetShows a i _ (put V.set r.slot.val _ i) _
      rw [present_slot hr, State.setRegistration, threadAt_modifyThread]
      by_cases hi : i = t
      · subst hi
        rw [put_self (hl.trans_le h.threads_le), ite_eq_left ⟨rfl, h.threads_len ▸ hl⟩]
        refine .of_present hr ?_
        show setVal _ = (s.threadAt i).registrations.set p _
        rw [h.held_list hr]
        match p with
        | 0 | 1 | 2 | 3 => rfl
        | p + 4 => rfl
      · rw [put_ne hi, ite_eq_right fun e => hi e.1]; exact h.set i
    notice := fun i => by rw [State.notificationAt, hn]; exact h.notice i
    deadlines := h.deadlines.trans hd.symm }

/-- The record of a present notification is written. -/
protected theorem putNotice (h : Shows a V₀ V s) {n : waits.Notification}
    {f : Notification → Notification} (ho : Present a .notification i n.object)
    (hv : noticeVal n = f (s.notificationAt i)) :
    Shows a V₀ (views.putNotice V n) (s.modifyNotification i f) := by
  obtain ⟨hc, -, ht, hd, hn⟩ := modifyNotification_frame s i f
  have hl := present_lt ho
  exact {
    table := (congrArg (·.objects) hc).trans h.table
    threads_le := h.threads_le
    threads_len := (congrArg List.length ht).trans h.threads_len
    notices_le := h.notices_le
    notices_len := hn.trans h.notices_len
    wait := fun j => by rw [State.waitAt, State.threadAt, ht]; exact h.wait j
    set := fun j => by rw [State.threadAt, ht]; exact h.set j
    notice := fun j => by
      show NoticeShows a j _ (put V.notice n.object.slot.val n j) _
      rw [present_slot ho, notificationAt_modifyNotification]
      by_cases hj : j = i
      · subst hj
        rw [put_self (hl.trans_le h.notices_le), ite_eq_left ⟨rfl, h.notices_len ▸ hl⟩]
        exact .of_present ho hv
      · rw [put_ne hj, ite_eq_right fun e => hj e.1]; exact h.notice j
    deadlines := h.deadlines.trans hd.symm }

/-! ## Links and ends -/

/-- The links of a thread that follows a queue are written where the state has them. -/
theorem putLinks (h : Shows a V₀ V s) {t : U32} (hq : Known a q)
    (ht : Follows a s (queueOf q) t.val) (l : waits.Links) :
    Shows a V₀ (setLinks views V q t l)
      (s.modifyLinks (queueOf q) t.val fun _ => linksOf l) := by
  obtain ⟨hp, hv, hk⟩ := h.waiting ht.1
  cases q with
  | Direct o =>
    exact h.putRecord (f := fun w => { w with direct := linksOf l }) hp
      (congrArg (fun w : WaitRecord => { w with direct := linksOf l }) hv) hk
  | Deadlines =>
    exact h.putRecord (f := fun w => { w with deadlines := linksOf l }) hp
      (congrArg (fun w : WaitRecord => { w with deadlines := linksOf l }) hv) hk
  | Waiters o =>
    have hs := h.onSet_kind ht.1
    by_cases hw : (s.waitAt t.val).kind = .waitSet
    · have hb : ((s.waitAt t.val).kind == .waitSet) = true := beq_iff_eq.2 hw
      rw [setLinks_onSet (S := views) (hs.trans hb), views_view, setRegLinks, views_view,
        h.position_eq hp hq ht hw]
      simp only [queueOf, State.modifyLinks, hb, ↓reduceIte]
      cases s.positionOf t.val o.slot.val with
      | none => exact h
      | some p =>
        have hx := h.putHeld hp p
          ((V.held (V.wait t.val).wait.thread p).map fun x => { x with links := l })
        simp only [← h.held hp, Option.map_map] at hx ⊢
        exact hx
    · have hb : ((s.waitAt t.val).kind == .waitSet) = false := beq_eq_false_iff_ne.2 hw
      rw [show setLinks views V (.Waiters o) t l = views.put V t { V.wait t.val with queue := l }
        from ite_eq_right (by rw [views_view, hs, hb]; exact Bool.false_ne_true)]
      simp only [queueOf, State.modifyLinks, hb, Bool.false_eq_true, ↓reduceIte]
      exact h.putRecord (f := fun w => { w with queue := linksOf l }) hp
        (congrArg (fun w : WaitRecord => { w with queue := linksOf l }) hv) hk

/-- The ends of a queue are written. -/
theorem putEnds (h : Shows a V₀ V s) (hq : Known a q) (e : waits.Ends) :
    Shows a V₀ (setEnds views V q e) (s.modifyEnds (queueOf q) fun _ => endsOf e) := by
  cases q with
  | Waiters o =>
    refine h.putNotice (n := { V.noticeOf o with waiters := e })
      (f := fun n => { n with waiters := endsOf e }) ?_
      (congrArg (fun n : Notification => { n with waiters := endsOf e }) (h.noticeOf hq))
    show Present a _ _ (V.noticeOf o).object
    rw [noticeOf_object]; exact hq
  | Direct o =>
    refine h.putNotice (n := { V.noticeOf o with direct := e })
      (f := fun n => { n with direct := endsOf e }) ?_
      (congrArg (fun n : Notification => { n with direct := endsOf e }) (h.noticeOf hq))
    show Present a _ _ (V.noticeOf o).object
    rw [noticeOf_object]; exact hq
  | Deadlines => exact { h with deadlines := rfl }

/-- What follows a thread, or the first thread of the queue, is written. -/
theorem putNext (h : Shows a V₀ V s) (hq : Known a q) {p : Option U32}
    (hp : ∀ j, p = some j → Follows a s (queueOf q) j.val) (u : Option U32) :
    Shows a V₀ (ViewLemmas.setNext views V q p u)
      (WaitCoreLemmas.setNext s (queueOf q) (p.map (·.val)) (u.map (·.val))) := by
  cases p with
  | none =>
    simp only [WaitCoreLemmas.setNext, Option.map_none]
    rw [modifyEnds_const, ← h.ends hq]
    exact h.putEnds hq { V.endsIn q with first := u }
  | some j =>
    simp only [WaitCoreLemmas.setNext, Option.map_some]
    rw [modifyLinks_const, ← h.links hq (hp j rfl)]
    exact h.putLinks hq (hp j rfl) { V.links q j with next := u }

/-- What precedes a thread, or the last thread of the queue, is written. -/
theorem putPrev (h : Shows a V₀ V s) (hq : Known a q) {n : Option U32}
    (hn : ∀ j, n = some j → Follows a s (queueOf q) j.val) (v : Option U32) :
    Shows a V₀ (ViewLemmas.setPrev views V q n v)
      (WaitCoreLemmas.setPrev s (queueOf q) (n.map (·.val)) (v.map (·.val))) := by
  cases n with
  | none =>
    simp only [WaitCoreLemmas.setPrev, Option.map_none]
    rw [modifyEnds_const, ← h.ends hq]
    exact h.putEnds hq { V.endsIn q with last := v }
  | some j =>
    simp only [WaitCoreLemmas.setPrev, Option.map_some]
    rw [modifyLinks_const, ← h.links hq (hn j rfl)]
    exact h.putLinks hq (hn j rfl) { V.links q j with prev := v }

/-- The three writes of a queue, when the threads written follow it. -/
protected theorem splice (h : Shows a V₀ V s) (hq : Known a q) {p n u v : Option U32} {t : U32}
    {l : waits.Links}
    (hf : ∀ j : U32, j = t ∨ p = some j ∨ n = some j → Follows a s (queueOf q) j.val) :
    Shows a V₀ (ViewLemmas.splice views V q p n u v t l)
      (WaitCoreLemmas.splice s (queueOf q) (p.map (·.val)) (n.map (·.val)) (u.map (·.val))
        (v.map (·.val)) t.val (linksOf l)) := by
  have c₁ := sameCore_setNext s (queueOf q) (p.map (·.val)) (u.map (·.val))
  have h₁ := h.putNext hq (fun j hj => hf j (.inr (.inl hj))) u
  have h₂ := h₁.putPrev hq (fun j hj => (hf j (.inr (.inr hj))).core c₁) v
  exact h₂.putLinks hq ((hf t (.inl rfl)).core (c₁.trans (sameCore_setPrev ..))) l

/-- A thread leaves a queue that it and its neighbours follow. -/
protected theorem leave (h : Shows a V₀ V s) (hq : Known a q) {t : U32}
    (ht : Follows a s (queueOf q) t.val)
    (hn : ∀ j : U32, (V.links q t).prev = some j ∨ (V.links q t).next = some j →
      Follows a s (queueOf q) j.val) :
    Shows a V₀ (leave views V q t) (s.unlink (queueOf q) t.val) := by
  rw [unlink_eq, ← h.links hq ht]
  exact h.splice hq (l := UNLINKED) fun j hj => hj.elim (fun e => e ▸ ht) (hn j)

/-- A thread joins a queue at the place `l` behind `prev`, when it and what the place names
follow the queue. -/
protected theorem join (h : Shows a V₀ V s) (hq : Known a q) {t : U32} {l : waits.Links}
    {prev : Option Nat} (hl : linksOf l = ⟨prev, follower s (queueOf q) prev⟩)
    (ht : Follows a s (queueOf q) t.val)
    (hn : ∀ j : U32, l.prev = some j ∨ l.next = some j → Follows a s (queueOf q) j.val) :
    Shows a V₀ (join views V q l t) (s.insertAfter (queueOf q) prev t.val) := by
  obtain ⟨p, n⟩ := l
  injection hl with h₁ h₂
  subst h₁
  rw [insertAfter_eq, ← h₂]
  exact h.splice hq fun j hj => hj.elim (fun e => e ▸ ht) (hn j)

/-! ## Freed positions -/

/-- The marked positions of a present thread are free. -/
protected theorem clear (h : Shows a V₀ V s) (hr : Present a .thread t r)
    {b : Std.Array Bool 4#usize} {gone : List Nat} (hg : ∀ p, p ∈ gone ↔ p ∈ positionsOf b) :
    Shows a V₀ (clear views V r b (List.range 4)) (s.clearPositions t gone) := by
  have hf : ∀ (ps : List Nat) {V : View} {s : State}, Shows a V₀ V s →
      Shows a V₀ (clear views V r b ps) (s.clearPositions t (ps.filter (marked b))) := by
    intro ps
    induction ps with
    | nil => exact fun h => h
    | cons p ps ih =>
      intro V s h
      cases hm : marked b p with
      | true =>
        rw [List.filter_cons_of_pos hm]
        have hc : clear views V r b (p :: ps) = clear views (putHeld views V r p none) r b ps :=
          congrArg (clear views · r b ps) (ite_eq_left hm)
        rw [hc]
        exact ih (h.putHeld hr p none)
      | false =>
        have hn : ¬marked b p = true := by rw [hm]; exact Bool.false_ne_true
        rw [List.filter_cons_of_neg hn]
        have hc : clear views V r b (p :: ps) = clear views V r b ps :=
          congrArg (clear views · r b ps) (ite_eq_right hn)
        rw [hc]
        exact ih h
  obtain ⟨⟨c₁, -, n₁, d₁, l₁⟩, e₁⟩ := clearPositions_reads gone s rfl
  obtain ⟨⟨c₂, -, n₂, d₂, l₂⟩, e₂⟩ :=
    clearPositions_reads (t := t) ((List.range 4).filter (marked b)) s rfl
  refine (hf (List.range 4) h).of_reads (c₁.trans c₂.symm) (by rw [n₁, n₂]) (l₁.trans l₂.symm)
    (fun i => (e₁ i).2.1.trans (e₂ i).2.1.symm) (fun i => ?_)
    (fun i => by rw [State.notificationAt, n₁, State.notificationAt, n₂]) (d₁.trans d₂.symm)
  obtain ⟨-, -, -, -, k₁, p₁⟩ := e₁ i
  obtain ⟨-, -, -, -, k₂, p₂⟩ := e₂ i
  refine List.ext_getElem (k₁.trans k₂.symm) fun p hp₁ hp₂ => ?_
  have e := (p₁ p).trans ((ite_congr (congrArg (i = t ∧ ·) (propext (hg p))) (fun _ => rfl)
    fun _ => rfl).trans (p₂ p).symm)
  rwa [State.registrationAt, State.registrationAt, List.getD_eq_getElem _ _ hp₁,
    List.getD_eq_getElem _ _ hp₂] at e

end Shows

end Krepi.Proofs.Waits.Refinement.ShowsLemmas
