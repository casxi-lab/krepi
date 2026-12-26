module

public import Krepi.Proofs.Waits.Refinement.StagedLemmas
public import Krepi.Proofs.Waits.Refinement.ViewLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the operations leave of the view

Facts of the view alone; no function of the code is unfolded here. `Moved` says what the writes of
links and ends in one queue change, and `Keeps` what the writes in any queues leave: every field of
a wait but its links, and the threads and sources of the wait sets. The links of a slot in one queue
survive the writes in another (`links_of_moved`). A wait `Leaves` its queues when its record is its
own, no notification is registered twice and its neighbours keep their links under their own slots;
then the queues found at the start are left one after the other with the links found at the start
(`leaveQueues_rel`). The rest is exact: the records after `leave`, `join`, `start` and `finish`,
the wait set after `clear`, and the keys of the code against those of the specification.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (Key WriteSet ObjectTable)
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf keyOf)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas (stageEach_own)

namespace Krepi.Proofs.Waits.Refinement.ViewLemmas

variable {V V' V'' : View} {q q' : waits.Queue} {N N' : Nat → Prop} {x : waits.Wait}
  {r o : objects.ObjectRef} {z : waits.Registered} {l : waits.Links} {i : U32} {j p : Nat}

/-! ## What the writes of links keep -/

/-- What position `p` of the wait set `s` holds, whoever its thread is. -/
def heldRaw (s : waits.WaitSet) (p : Nat) : Option waits.Registered :=
  s.positions.val[p]?.bind (·.held)

/-- `V'` has the waits of `V` but for their links, and the threads and sources of its wait sets. -/
structure Keeps (V V' : View) : Prop where
  wait : ∀ j, ∃ d e, (V'.wait j).wait = { (V.wait j).wait with direct := d, deadlines := e }
  set : ∀ j, (V'.set j).thread = (V.set j).thread ∧
    ∀ p, (heldRaw (V'.set j) p).map (·.source) = (heldRaw (V.set j) p).map (·.source)

/-- `V'` is `V` after writes of links and ends in the queue `q`, those of links in the records of
the slots `N` and at the positions of wait sets that register the notification of `q`. -/
structure Moved (q : waits.Queue) (N : Nat → Prop) (V V' : View) : Prop where
  wait : ∀ j, V'.wait j = V.wait j ∨ N j ∧ ∃ l, V'.wait j = relink q l (V.wait j)
  set : ∀ j, (V'.set j).thread = (V.set j).thread ∧
    ∀ p, heldRaw (V'.set j) p = heldRaw (V.set j) p ∨
      ∃ z l, heldRaw (V.set j) p = some z ∧ q = .Waiters z.source.object ∧
        heldRaw (V'.set j) p = some { z with links := l }
  rest : q = .Deadlines → V'.set = V.set ∧ V'.notice = V.notice
  completion : V'.completion = V.completion

theorem Keeps.refl (V : View) : Keeps V V :=
  ⟨fun j => ⟨(V.wait j).wait.direct, (V.wait j).wait.deadlines, rfl⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Keeps.trans (h : Keeps V V') (h' : Keeps V' V'') : Keeps V V'' where
  wait j := by
    obtain ⟨_, _, e⟩ := h.wait j
    obtain ⟨d, e', e''⟩ := h'.wait j
    exact ⟨d, e', by rw [e'', e]⟩
  set j := ⟨(h'.set j).1.trans (h.set j).1, fun p => ((h'.set j).2 p).trans ((h.set j).2 p)⟩

theorem Moved.keeps (m : Moved q N V V') : Keeps V V' where
  wait j := by
    rcases m.wait j with h | ⟨-, l, h⟩
    · exact ⟨(V.wait j).wait.direct, (V.wait j).wait.deadlines, congrArg _ h⟩
    · exact ⟨_, _, (congrArg _ h).trans relink_wait⟩
  set j := ⟨(m.set j).1, fun p => by
    rcases (m.set j).2 p with h | ⟨z, l, hz, -, h⟩
    · rw [h]
    · rw [h, hz]; rfl⟩

theorem Moved.mono (m : Moved q N V V') (h : ∀ j, N j → N' j) : Moved q N' V V' :=
  ⟨fun j => (m.wait j).imp id fun e => ⟨h j e.1, e.2⟩, m.set, m.rest, m.completion⟩

theorem Moved.trans (m : Moved q N V V') (m' : Moved q N V' V'') : Moved q N V V'' where
  wait j := by
    rcases m.wait j with h | ⟨hn, l, h⟩ <;> rcases m'.wait j with h' | ⟨hn', l', h'⟩ <;> rw [h', h]
    · exact .inl rfl
    · exact .inr ⟨hn', l', rfl⟩
    · exact .inr ⟨hn, l, rfl⟩
    · exact .inr ⟨hn, l', relink_relink⟩
  set j := ⟨(m'.set j).1.trans (m.set j).1, fun p => by
    rcases (m'.set j).2 p with h' | ⟨z', l', hz', hq', h'⟩
    · rw [h']; exact (m.set j).2 p
    · rcases (m.set j).2 p with h | ⟨z, l, hz, hq, h⟩
      · exact .inr ⟨z', l', h ▸ hz', hq', h'⟩
      · cases Option.some.inj (h.symm.trans hz')
        exact .inr ⟨z, l', hz, hq, h'⟩⟩
  rest h := ⟨(m'.rest h).1.trans (m.rest h).1, (m'.rest h).2.trans (m.rest h).2⟩
  completion := m'.completion.trans m.completion

theorem heldRaw_setOf (h : Nat → Option waits.Registered) :
    heldRaw (setOf r h) p = if p < 4 then h p else none :=
  (ite_eq_left (show refOf (setOf r h).thread = refOf r from rfl)).symm.trans
    ((heldIn_setOf h).trans (by simp only [true_and]))

/-- The links of a registration are written at its position alone. -/
theorem setRegLinks_set : ((setRegLinks views V r o l).set j).thread = (V.set j).thread ∧
    ∀ p, heldRaw ((setRegLinks views V r o l).set j) p = heldRaw (V.set j) p ∨
      ∃ z l', heldRaw (V.set j) p = some z ∧ waits.Queue.Waiters o = .Waiters z.source.object ∧
        heldRaw ((setRegLinks views V r o l).set j) p = some { z with links := l' } := by
  cases hq : V.positionOf r .Notification o with
  | none =>
    have h : setRegLinks views V r o l = V := by simp only [setRegLinks, views_view, hq]
    rw [h]; exact ⟨rfl, fun _ => .inl rfl⟩
  | some p₀ =>
    obtain ⟨hp, z, hz, -, ho⟩ := positionOf_some hq
    have hr := (heldIn_some hz).2
    have h : setRegLinks views V r o l =
        putHeld views V r p₀ ((V.held r p₀).map fun x => { x with links := l }) := by
      simp only [setRegLinks, views_view, hq]
    rw [h]
    by_cases hj : j = r.slot.val ∧ r.slot.val < 256
    · obtain ⟨rfl, hl⟩ := hj
      have e : ∀ p, V.held r p = heldRaw (V.set r.slot.val) p := fun p =>
        ite_eq_left (congrArg refOf hr)
      rw [show (putHeld views V r p₀ _).set r.slot.val = setOf r _ from put_self hl]
      refine ⟨hr.symm, fun p => ?_⟩
      rw [heldRaw_setOf, ← e, views_view]
      by_cases hp' : p = p₀
      · subst hp'
        exact .inr ⟨z, l, hz, congrArg _ ho.symm, by
          rw [ite_eq_left hp, ite_eq_left rfl, hz]; rfl⟩
      · refine .inl ?_
        rw [ite_eq_right hp']
        split
        · rfl
        · next h =>
          exact (Option.eq_none_iff_forall_ne_some.2 fun _ hy => h (heldIn_some hy).1).symm
    · rw [show (putHeld views V r p₀ _).set j = V.set j from ite_eq_right hj]
      exact ⟨rfl, fun _ => .inl rfl⟩

theorem moved_setLinks (V : View) (q : waits.Queue) (i : U32) (l : waits.Links) :
    Moved q (· = i.val) V (setLinks views V q i l) := by
  have hw : ∀ j, (setLinks views V q i l).wait j = V.wait j ∨
      j = i.val ∧ ∃ l', (setLinks views V q i l).wait j = relink q l' (V.wait j) := fun j => by
    rw [setLinks_wait]
    split
    · next h => exact .inr ⟨h.1, l, by rw [h.1]⟩
    · exact .inl rfl
  by_cases h : ∀ o, q = .Waiters o → onSet (V.wait i.val).wait.kind = false
  · rw [setLinks_put h] at hw ⊢
    exact ⟨hw, fun _ => ⟨rfl, fun _ => .inl rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl⟩
  · simp only [not_forall, Bool.not_eq_false] at h
    obtain ⟨o, rfl, hk⟩ := h
    rw [setLinks_onSet hk] at hw ⊢
    refine ⟨hw, fun j => setRegLinks_set, nofun, ?_⟩
    unfold setRegLinks; split <;> rfl

theorem moved_setEnds (V : View) (q : waits.Queue) (e : waits.Ends) :
    Moved q (fun _ => False) V (setEnds views V q e) := by
  cases q with
  | Deadlines =>
    exact ⟨fun _ => .inl rfl, fun _ => ⟨rfl, fun _ => .inl rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl⟩
  | Waiters | Direct => exact ⟨fun _ => .inl rfl, fun _ => ⟨rfl, fun _ => .inl rfl⟩, nofun, rfl⟩

theorem moved_setNext (V : View) (q : waits.Queue) (p n : Option U32) :
    Moved q (fun j => ∃ k : U32, k.val = j ∧ p = some k) V (setNext views V q p n) := by
  cases p with
  | none => exact (moved_setEnds V q _).mono nofun
  | some k => exact (moved_setLinks V q k _).mono fun _ h => ⟨k, h.symm, rfl⟩

theorem moved_setPrev (V : View) (q : waits.Queue) (n p : Option U32) :
    Moved q (fun j => ∃ k : U32, k.val = j ∧ n = some k) V (setPrev views V q n p) := by
  cases n with
  | none => exact (moved_setEnds V q _).mono nofun
  | some k => exact (moved_setLinks V q k _).mono fun _ h => ⟨k, h.symm, rfl⟩

/-- The slots that a `splice` at `t` between `p` and `n` writes. -/
def Touched (p n : Option U32) (t : U32) (j : Nat) : Prop :=
  ∃ k : U32, k.val = j ∧ (k = t ∨ p = some k ∨ n = some k)

theorem moved_splice (V : View) (q : waits.Queue) (p n u v : Option U32) (t : U32)
    (l : waits.Links) : Moved q (Touched p n t) V (splice views V q p n u v t l) :=
  (((moved_setNext V q p u).mono fun _ ⟨k, hk, h⟩ => ⟨k, hk, .inr (.inl h)⟩).trans
    ((moved_setPrev _ q n v).mono fun _ ⟨k, hk, h⟩ => ⟨k, hk, .inr (.inr h)⟩)).trans
    ((moved_setLinks _ q t l).mono fun _ h => ⟨t, h.symm, .inl rfl⟩)

theorem moved_leave (V : View) (q : waits.Queue) (i : U32) :
    Moved q (Touched (V.links q i).prev (V.links q i).next i) V (leave views V q i) :=
  moved_splice ..

theorem moved_join (V : View) (q : waits.Queue) (l : waits.Links) (i : U32) :
    Moved q (Touched l.prev l.next i) V (join views V q l i) :=
  moved_splice ..

/-! ## The reads that stay -/

theorem Keeps.kind (h : Keeps V V') (j : Nat) :
    (V'.wait j).wait.kind = (V.wait j).wait.kind := by
  obtain ⟨_, _, e⟩ := h.wait j; rw [e]

theorem Keeps.thread (h : Keeps V V') (j : Nat) :
    (V'.wait j).wait.thread = (V.wait j).wait.thread := by
  obtain ⟨_, _, e⟩ := h.wait j; rw [e]

theorem Keeps.held (h : Keeps V V') (r : objects.ObjectRef) (p : Nat) :
    (V'.held r p).map (·.source) = (V.held r p).map (·.source) := by
  unfold View.held heldIn
  rw [(h.set _).1]
  split
  · exact (h.set _).2 p
  · rfl

theorem Keeps.sourceIn (h : Keeps V V') (r : objects.ObjectRef) (p : Nat) (k : waits.SourceKind) :
    sourceIn (V'.held r p) k = sourceIn (V.held r p) k := by
  have e := h.held r p
  cases ha : V'.held r p <;> cases hb : V.held r p <;>
    simp only [ha, hb, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at e
  · rfl
  · simp only [ViewLemmas.sourceIn, e]

theorem Keeps.positionOf (h : Keeps V V') (r o : objects.ObjectRef) (k : waits.SourceKind) :
    V'.positionOf r k o = V.positionOf r k o := by
  simp only [View.positionOf, registersIn, h.sourceIn]

theorem Keeps.queueAt (h : Keeps V V') (r : objects.ObjectRef) (p : Nat) :
    V'.queueAt r p = V.queueAt r p := by
  simp only [View.queueAt, h.sourceIn]

theorem Keeps.home (h : Keeps V V') (q : waits.Queue) (i : U32) : V'.home q i = V.home q i := by
  cases q <;> simp only [View.home, h.kind, h.thread]

theorem Keeps.homeKey (h : Keeps V V') (q : waits.Queue) (n : Option U32) :
    V'.homeKey q n = V.homeKey q n := by
  cases n <;> simp only [View.homeKey, h.home]

/-! ## Two queues of one thread -/

/-- The links of slot `i` in the queues `q` and `q'` stand in different places. Two waiter queues
are apart only for a wait set, which registers their two notifications. -/
def View.Apart (V : View) (q q' : waits.Queue) (i : U32) : Prop :=
  match q, q' with
  | .Waiters o, .Waiters o' => onSet (V.wait i.val).wait.kind = true ∧ o ≠ o'
  | .Direct _, .Direct _ | .Deadlines, .Deadlines => False
  | _, _ => True

theorem Keeps.apart (h : Keeps V V') (ha : V.Apart q q' i) : V'.Apart q q' i := by
  cases q <;> cases q' <;> simp only [View.Apart, h.kind] at ha ⊢
  exact ha

theorem Moved.held (m : Moved q N V V')
    (h : ∀ z, V.held r p = some z → q ≠ .Waiters z.source.object) : V'.held r p = V.held r p := by
  unfold View.held heldIn at h ⊢
  rw [(m.set _).1]
  split
  · next hr =>
    rcases (m.set r.slot.val).2 p with e | ⟨z, l, hz, hq, -⟩
    · exact e
    · exact absurd hq (h z ((ite_eq_left hr).trans hz))
  · rfl

/-- The writes in one queue leave the links in a queue that is apart from it. -/
theorem links_of_moved (m : Moved q N V V') (ha : V.Apart q q' i) :
    V'.links q' i = V.links q' i := by
  cases q' with
  | Direct o =>
    rcases m.wait i.val with e | ⟨-, l, e⟩ <;> simp only [View.links, e]
    cases q with
    | Direct => exact ha.elim
    | Deadlines => rfl
    | Waiters => simp only [relink]; split <;> rfl
  | Deadlines =>
    rcases m.wait i.val with e | ⟨-, l, e⟩ <;> simp only [View.links, e]
    cases q with
    | Deadlines => exact ha.elim
    | Direct => rfl
    | Waiters => simp only [relink]; split <;> rfl
  | Waiters o =>
    simp only [View.links, m.keeps.kind, m.keeps.thread]
    split
    · unfold View.regLinks
      rw [m.keeps.positionOf]
      split
      · rfl
      · next p hp =>
        refine congrArg linksIn (m.held fun z hz hq => ?_)
        obtain ⟨-, z', hz', -, ho⟩ := positionOf_some hp
        cases Option.some.inj (hz.symm.trans hz')
        subst hq
        exact ha.2 ho
    · next hk =>
      rcases m.wait i.val with e | ⟨-, l, e⟩ <;> rw [e]
      cases q with
      | Waiters => exact absurd ha.1 hk
      | Direct | Deadlines => rfl

/-! ## The queues of a wait -/

/-- No two positions of the wait set of `r` register the same notification. -/
def View.Once (V : View) (r : objects.ObjectRef) : Prop :=
  ∀ p p' y z, V.held r p = some y → V.held r p' = some z → y.source.kind = .Notification →
    z.source.kind = .Notification → y.source.object = z.source.object → p = p'

/-- The wait `x` is that of the record of its slot, and its queues can be left one after the other
under the keys found before: no position registers a notification again, and each neighbour in a
waiter queue keeps its links under its own slot. -/
structure Leaves (V : View) (x : waits.Wait) : Prop where
  own : (V.wait x.thread.slot.val).wait = x
  apart : onSet x.kind = true → V.Once x.thread
  named : ∀ o, .Waiters o ∈ V.queuesOf x →
    V.Named (.Waiters o) (V.links (.Waiters o) x.thread.slot).prev ∧
      V.Named (.Waiters o) (V.links (.Waiters o) x.thread.slot).next

theorem queueAt_some (h : V.queueAt r p = some q) :
    ∃ z, V.held r p = some z ∧ z.source.kind = .Notification ∧ q = .Waiters z.source.object := by
  unfold View.queueAt at h
  cases hz : V.held r p with
  | none => rw [hz] at h; exact nomatch h
  | some z =>
    obtain ⟨⟨k, o, e⟩, l⟩ := z
    rw [hz] at h
    cases k with
    | Notification => exact ⟨_, rfl, rfl, (Option.some.inj h).symm⟩
    | Endpoint => exact nomatch h

/-- The queues of the source of a wait: the two of a notification or those of its wait set. -/
theorem mem_cells (h : q ∈ (V.sourceCells x).filterMap id) :
    (x.kind = .Notification ∧ ∃ o, q = .Waiters o ∨ q = .Direct o) ∨
      x.kind = .WaitSet ∧ ∃ p z, V.held x.thread p = some z ∧ z.source.kind = .Notification ∧
        q = .Waiters z.source.object := by
  obtain ⟨c, hc, rfl⟩ := List.mem_filterMap.1 h
  unfold View.sourceCells at hc
  split at hc
  · next hk hs =>
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, Option.some.injEq, or_false] at hc
    exact .inl ⟨hk, _, hc⟩
  · next hk =>
    obtain ⟨p, -, hp⟩ :=
      List.mem_map.1 (show some q ∈ (List.range 4).map (V.queueAt x.thread) from hc)
    exact .inr ⟨hk, p, queueAt_some hp⟩
  · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false] at hc

theorem mem_queuesOf (h : q ∈ V.queuesOf x) : q = .Deadlines ∨
    (x.kind = .Notification ∧ ∃ o, q = .Waiters o ∨ q = .Direct o) ∨
    x.kind = .WaitSet ∧ ∃ p z, V.held x.thread p = some z ∧ z.source.kind = .Notification ∧
      q = .Waiters z.source.object := by
  rcases List.mem_append.1 h with h | h
  · exact .inr (mem_cells h)
  · split at h
    · exact nomatch h
    · exact .inl (List.mem_singleton.1 h)

/-- A wait that is neither on a notification nor on its wait set is in the deadline table alone. -/
theorem queuesOf_other (hk : x.kind ≠ .WaitSet) (hn : x.kind ≠ .Notification) :
    V.queuesOf x = if x.deadline = 0#u64 then [] else [.Deadlines] := by
  rw [View.queuesOf, (cells_other (S := views) (c := V) hk fun h => absurd h hn).1]; rfl

theorem queuesOf_apart (h : Leaves V x) :
    (V.queuesOf x).Pairwise (V.Apart · · x.thread.slot) := by
  refine List.pairwise_append.2 ⟨?_, by split <;> simp, fun a ha b hb => ?_⟩
  · unfold View.sourceCells
    cases hk : x.kind with
    | WaitSet =>
      refine List.pairwise_filterMap.2 ((List.pairwise_map (f := V.queueAt x.thread)
        (l := List.range 4)).2 (List.nodup_range.imp fun {p p'} hne b hb b' hb' => ?_))
      obtain ⟨z, hz, hz₁, rfl⟩ := queueAt_some hb
      obtain ⟨z', hz', hz₂, rfl⟩ := queueAt_some hb'
      have hs : onSet x.kind = true := onSet_iff.2 hk
      exact ⟨by rw [h.own]; exact hs, fun ho => hne (h.apart hs p p' z z' hz hz' hz₁ hz₂ ho)⟩
    | Notification => cases x.source <;> simp [View.Apart]
    | None | Call | Receive | Sleep => exact List.Pairwise.nil
  · split at hb
    · exact nomatch hb
    · cases List.mem_singleton.1 hb
      rcases mem_cells ha with ⟨-, _, rfl | rfl⟩ | ⟨-, _, _, -, -, rfl⟩ <;> trivial

/-- The one position of a notification is that at which it is found. -/
theorem positionOf_held (h : V.Once r) (hz : V.held r p = some z)
    (hk : z.source.kind = .Notification) :
    V.positionOf r .Notification z.source.object = some p := by
  cases hq : V.positionOf r .Notification z.source.object with
  | none =>
    have hn := List.find?_eq_none.1 hq p (List.mem_range.2 (heldIn_some hz).1)
    obtain ⟨⟨k, o, e⟩, l⟩ := z
    cases hk
    rw [hz] at hn
    exact absurd (decide_eq_true rfl) hn
  | some p' =>
    obtain ⟨-, z', hz', hk', ho⟩ := positionOf_some hq
    rw [h p' p z' z hz' hz hk' hk ho]

/-- The links of a wait set in the queue of a notification are those of its one position. -/
theorem links_held (ho : (V.wait x.thread.slot.val).wait = x) (hk : onSet x.kind = true)
    (h : V.Once x.thread) (hz : V.held x.thread p = some z)
    (hn : z.source.kind = .Notification) :
    V.links (.Waiters z.source.object) x.thread.slot = z.links := by
  simp only [View.links, ho, hk, ↓reduceIte, View.regLinks, positionOf_held h hz hn, hz, linksIn]

/-- The premises of `ipc` on a wait that it ends: only that on a wait set needs its links. -/
theorem leaves_of_linked {w : waits.Waits} {wc : waits.WaitCopies}
    (hk : (waitFor w wc r).kind ≠ .None) (hn : (waitFor w wc r).kind ≠ .Notification)
    (h : (waitFor w wc r).kind = .WaitSet → WaitSetLinked w wc r) :
    Leaves (viewOf w wc) (waitFor w wc r) := by
  obtain ⟨ho, ht⟩ := waitOf_own (V := viewOf w wc) hk
  rw [← waitFor_view] at ho ht
  have own : ((viewOf w wc).wait (waitFor w wc r).thread.slot.val).wait = waitFor w wc r := by
    rw [ht]; exact ho
  have once : onSet (waitFor w wc r).kind = true →
      (viewOf w wc).Once (waitFor w wc r).thread := fun hs => by
    rw [ht]; exact (h (onSet_iff.1 hs)).1
  refine ⟨own, once, fun o hq => ?_⟩
  rcases mem_queuesOf hq with hq | ⟨hq, -⟩ | ⟨hs, p, z, hz, hz', hq⟩
  · exact nomatch hq
  · exact absurd hq hn
  · cases hq
    rw [links_held own (onSet_iff.2 hs) (once (onSet_iff.2 hs)) hz hz']
    have hj : ∀ j, z.links.prev = some j ∨ z.links.next = some j →
        (viewOf w wc).home (.Waiters z.source.object) j = j.val := fun j hj => by
      have e := ((h hs).2 p z j (ht ▸ hz) hz' hj).1
      simp only [View.home]
      split
      · exact congrArg UScalar.val e
      · rfl
    exact ⟨fun j h => hj j (.inl h), fun j h => hj j (.inr h)⟩

/-! ## The queues are left one after the other -/

section Leaving

variable {σ : Type} {S : Store σ} {c : σ}

/-- How the code finds the queues of the source of the wait `x`, on the records of the moment. -/
def cellReads (x : waits.Wait) : List (View → Option waits.Queue) :=
  match x.kind, x.source with
  | .Notification, some o => [fun _ => some (.Waiters o), fun _ => some (.Direct o)]
  | .WaitSet, _ => (List.range 4).map fun p V => V.queueAt x.thread p
  | _, _ => []

/-- How it finds all the queues that the wait `x` leaves. -/
def reads (x : waits.Wait) : List (View → Option waits.Queue) :=
  cellReads x ++ if x.deadline = 0#u64 then [] else [fun _ => some .Deadlines]

/-- Slot `i` leaves the queue that `f` finds. -/
def leaveRead (S : Store σ) (i : U32) (c : σ) (f : View → Option waits.Queue) : σ :=
  match f (S.view c) with
  | none => c
  | some q => leave S c q i

theorem queuesOf_reads (V : View) (x : waits.Wait) :
    (reads x).filterMap (· V) = V.queuesOf x := by
  unfold reads cellReads View.queuesOf View.sourceCells
  rw [List.filterMap_append]
  congr 1
  · cases x.kind <;> cases x.source <;> rfl
  · split <;> rfl

theorem leaveQueues_reads (S : Store σ) (c : σ) (x : waits.Wait) :
    leaveQueues S c x = (reads x).foldl (leaveRead S x.thread.slot) c := by
  have h : leaveCells S c x = (cellReads x).foldl (leaveRead S x.thread.slot) c := by
    unfold leaveCells cellReads
    cases x.kind <;> cases x.source <;> rfl
  unfold leaveQueues reads
  rw [List.foldl_append, ← h]
  split <;> rfl

theorem reads_keeps {f : View → Option waits.Queue} (hf : f ∈ reads x) (h : Keeps V V') :
    f V' = f V := by
  rcases List.mem_append.1 hf with hf | hf
  · unfold cellReads at hf
    split at hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
      exact h.queueAt _ _
    · exact nomatch hf
  · split at hf
    · exact nomatch hf
    · cases List.mem_singleton.1 hf; rfl

/-- The induction over the queues of a wait: `I` holds of the queues still to be left, the state of
the store and the view. The step need not say that the kinds and the sources stay. -/
theorem leaveQueues_induction {I : List waits.Queue → σ → View → Prop}
    (hv : ∀ qs c U, I qs c U → S.view c = U)
    (hs : ∀ q qs c U, I (q :: qs) c U → Keeps V U →
      I qs (leave S c q x.thread.slot) (leave views U q x.thread.slot))
    (h : I (V.queuesOf x) c V) :
    I [] (leaveQueues S c x)
      ((V.queuesOf x).foldl (fun V q => leave views V q x.thread.slot) V) := by
  rw [← queuesOf_reads, leaveQueues_reads] at *
  suffices H : ∀ fs : List (View → Option waits.Queue), (∀ f ∈ fs, f ∈ reads x) → ∀ c U,
      Keeps V U → I (fs.filterMap (· V)) c U → I [] (fs.foldl (leaveRead S x.thread.slot) c)
        ((fs.filterMap (· V)).foldl (fun V q => leave views V q x.thread.slot) U) from
    H _ (fun _ => id) c V (.refl V) h
  intro fs
  induction fs with
  | nil => exact fun _ c U _ h => h
  | cons f fs ih =>
    intro hf c U hk hI
    have hf' := fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have e : f (S.view c) = f V := by
      rw [hv _ c U hI]; exact reads_keeps (hf f List.mem_cons_self) hk
    cases hq : f V with
    | none =>
      rw [List.filterMap_cons_none (f := fun f : View → Option _ => f V) hq] at hI ⊢
      rw [List.foldl_cons, show leaveRead S x.thread.slot c f = c by simp only [leaveRead, e, hq]]
      exact ih hf' c U hk hI
    | some q =>
      rw [List.filterMap_cons_some (f := fun f : View → Option _ => f V) hq] at hI ⊢
      rw [List.foldl_cons, List.foldl_cons, show leaveRead S x.thread.slot c f =
        leave S c q x.thread.slot by simp only [leaveRead, e, hq]]
      exact ih hf' _ _ (hk.trans (moved_leave U q _).keeps) (hs _ _ _ _ hI hk)

private theorem leaveQueues_both (V : View) (x : waits.Wait) :
    leaveQueues views V x =
      (V.queuesOf x).foldl (fun V q => leave views V q x.thread.slot) V ∧
      Keeps V (leaveQueues views V x) :=
  leaveQueues_induction (S := views) (I := fun _ c U => c = U ∧ Keeps V c)
    (fun _ _ _ h => h.1) (fun q _ c U h _ => ⟨by rw [h.1], h.2.trans (moved_leave c q _).keeps⟩)
    ⟨rfl, .refl V⟩

/-- The queues found at the start are those that the end of a wait leaves. -/
theorem leaveQueues_views (V : View) (x : waits.Wait) : leaveQueues views V x =
    (V.queuesOf x).foldl (fun V q => leave views V q x.thread.slot) V :=
  (leaveQueues_both V x).1

theorem leaveQueues_keeps (V : View) (x : waits.Wait) : Keeps V (leaveQueues views V x) :=
  (leaveQueues_both V x).2

/-- What holds of a store and the view before the end of the wait `x`, and stays as a queue of `x`
is left with the links that the view had at the start, holds after all of them. -/
theorem leaveQueues_rel {R : σ → View → Prop} (hl : Leaves V x)
    (hv : ∀ c U, R c U → S.view c = U)
    (hs : ∀ q ∈ V.queuesOf x, ∀ c U, R c U → Keeps V U →
      U.links q x.thread.slot = V.links q x.thread.slot →
      R (leave S c q x.thread.slot) (leave views U q x.thread.slot))
    (h : R c V) : R (leaveQueues S c x) (leaveQueues views V x) := by
  rw [leaveQueues_views]
  refine (leaveQueues_induction (I := fun qs c U => R c U ∧
    qs.Pairwise (V.Apart · · x.thread.slot) ∧
    ∀ q ∈ qs, q ∈ V.queuesOf x ∧ U.links q x.thread.slot = V.links q x.thread.slot)
    (fun _ c U h => hv c U h.1) (fun q qs c U hI hk => ?_)
    ⟨h, queuesOf_apart hl, fun q hq => ⟨hq, rfl⟩⟩).1
  obtain ⟨hr, hp, hq⟩ := hI
  have h₀ := hq q List.mem_cons_self
  refine ⟨hs q h₀.1 c U hr hk h₀.2, hp.of_cons, fun q' hq' => ?_⟩
  have h' := hq q' (List.mem_cons_of_mem _ hq')
  exact ⟨h'.1, (links_of_moved (moved_leave U q _)
    (hk.apart (List.rel_of_pairwise_cons hp hq'))).trans h'.2⟩

end Leaving

/-! ## The records after an operation -/

theorem Moved.relink (m : Moved q N V V') (l : waits.Links) (j : Nat) :
    relink q l (V'.wait j) = relink q l (V.wait j) := by
  rcases m.wait j with e | ⟨-, _, e⟩ <;> rw [e]
  exact relink_relink

/-- The last write is that of the thread itself, which may be its own neighbour. -/
theorem splice_wait_own {p n u v : Option U32} {t : U32} (ht : t.val < 256) :
    (splice views V q p n u v t l).wait t.val = relink q l (V.wait t.val) := by
  rw [splice, setLinks_wait, ite_eq_left ⟨rfl, ht⟩, (moved_setPrev _ q n v).relink,
    (moved_setNext V q p u).relink]

theorem leave_wait_own (hi : i.val < 256) :
    (leave views V q i).wait i.val = relink q UNLINKED (V.wait i.val) :=
  splice_wait_own hi

theorem join_wait_own (hi : i.val < 256) :
    (join views V q l i).wait i.val = relink q l (V.wait i.val) :=
  splice_wait_own hi

section Clear

variable {a : Std.Array Bool 4#usize}

/-- Clearing positions without a mark changes nothing. -/
theorem clear_noMarks {σ : Type} {S : Store σ} {c : σ} {ps : List Nat}
    (h : ∀ p ∈ ps, marked a p = false) : clear S c r a ps = c :=
  List.foldlRecOn (motive := (· = c)) ps _ rfl fun b hb p hp => by
    simp only [h p hp, Bool.false_eq_true, ↓reduceIte]; exact hb

theorem clear_rest (V : View) (r : objects.ObjectRef) (a : Std.Array Bool 4#usize)
    (ps : List Nat) : (clear views V r a ps).wait = V.wait ∧
      (clear views V r a ps).notice = V.notice :=
  List.foldlRecOn (motive := fun U : View => U.wait = V.wait ∧ U.notice = V.notice) ps _
    ⟨rfl, rfl⟩ fun b hb p _ => by split <;> exact hb

theorem clear_held (hr : r.slot.val < 256) : ∀ {ps : List Nat} {V : View},
    (clear views V r a ps).held r p = if p ∈ ps ∧ marked a p = true then none else V.held r p
  | [], V => (ite_eq_right fun h => nomatch h.1).symm
  | p₀ :: ps, V => by
    refine (clear_held hr (ps := ps)).trans ?_
    have h : (if marked a p₀ then putHeld views V r p₀ none else V).held r p =
        if p = p₀ ∧ marked a p = true then none else V.held r p := by
      by_cases hm : marked a p₀ = true
      · rw [ite_eq_left hm, putHeld_held, ite_eq_left ⟨rfl, hr⟩]
        by_cases hp : p = p₀
        · subst hp; simp only [hm, and_self, ↓reduceIte, ite_self]
        · simp only [hp, true_and, false_and, ↓reduceIte]
          split
          · rfl
          · next h =>
            exact (Option.eq_none_iff_forall_ne_some.2 fun _ hy => h (heldIn_some hy).1).symm
      · have hn : ¬(p = p₀ ∧ marked a p = true) := fun h => hm (h.1 ▸ h.2)
        rw [ite_eq_right hm, ite_eq_right hn]
    rw [h]
    by_cases h₁ : p = p₀ ∧ marked a p = true
    · rw [ite_eq_left h₁, ite_self, ite_eq_left ⟨List.mem_cons.2 (.inl h₁.1), h₁.2⟩]
    · have e : (p ∈ p₀ :: ps ∧ marked a p = true) = (p ∈ ps ∧ marked a p = true) :=
        propext ⟨fun h => ⟨(List.mem_cons.1 h.1).resolve_left fun e => h₁ ⟨e, h.2⟩, h.2⟩,
          fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩
      simp only [h₁, e, ↓reduceIte]

/-- A wait set that is written is one of the thread `r` then. -/
theorem clear_set (ps : List Nat) : (clear views V r a ps).set j = V.set j ∨
    j = r.slot.val ∧ ((clear views V r a ps).set j).thread = r :=
  List.foldlRecOn (motive := fun U : View => U.set j = V.set j ∨
      j = r.slot.val ∧ (U.set j).thread = r) ps _ (.inl rfl) fun b hb p _ => by
    split
    · by_cases h : j = r.slot.val ∧ r.slot.val < 256
      · exact .inr ⟨h.1, congrArg waits.WaitSet.thread (ite_eq_left h)⟩
      · rw [show (putHeld views b r p none).set j = b.set j from ite_eq_right h]; exact hb
    · exact hb

end Clear

/-- Whether the wait is in both queues of a notification. -/
def direct (x : waits.Wait) : Bool :=
  match x.kind, x.source with
  | .Notification, some _ => true
  | _, _ => false

variable {e : waits.Ending}

/-- The end of a wait writes one record after the queues are left and the positions cleared. -/
theorem finish_wait (V : View) (x : waits.Wait) (e : waits.Ending) :
    let w := (leaveQueues views V x).wait
    let y := w x.thread.slot.val
    (finish views V x e).wait = put w x.thread.slot.val
      { y with wait := { y.wait with kind := .None, pause := e.pause } } := by
  have h := (clear_rest (leaveQueues views V x) x.thread e.removed (List.range 4)).1
  show put _ _ _ = _
  simp only [views_view, h]

theorem finish_wait_ne (hj : j ≠ x.thread.slot.val) :
    (finish views V x e).wait j = (leaveQueues views V x).wait j := by
  rw [finish_wait, put_ne hj]

/-- The record of the thread after the end of its wait `x`: its other fields stay. -/
theorem finish_wait_own (hi : x.thread.slot.val < 256) (h : (V.wait x.thread.slot.val).wait = x) :
    (finish views V x e).wait x.thread.slot.val =
      { wait := { x with
          kind := .None, pause := e.pause, direct := if direct x then UNLINKED else x.direct
          deadlines := if x.deadline = 0#u64 then x.deadlines else UNLINKED }
        queue := if direct x then UNLINKED else (V.wait x.thread.slot.val).queue } := by
  have hq : (leaveQueues views V x).wait x.thread.slot.val =
      (V.queuesOf x).foldl (fun w q => relink q UNLINKED w) (V.wait x.thread.slot.val) := by
    rw [leaveQueues_views]
    exact (List.foldl_hom (fun U : View => U.wait x.thread.slot.val)
      fun U q => (leave_wait_own hi).symm).symm
  have hc : ((V.sourceCells x).filterMap id).foldl (fun w q => relink q UNLINKED w)
      (V.wait x.thread.slot.val) =
        ⟨{ x with direct := if direct x then UNLINKED else x.direct },
          if direct x then UNLINKED else (V.wait x.thread.slot.val).queue⟩ := by
    generalize V.wait x.thread.slot.val = w at h
    obtain ⟨_, queue⟩ := w
    subst h
    rename waits.Wait => x
    by_cases hs : x.kind = .WaitSet
    · have hd : direct x = false := by simp only [direct, hs]
      rw [hd]
      refine List.foldlRecOn (motive := (· = (⟨x, queue⟩ : waits.WaitRecord))) _ _ rfl
        fun b hb q hq => ?_
      rcases mem_cells hq with ⟨hn, -⟩ | ⟨-, _, _, -, -, rfl⟩
      · exact nomatch hs.symm.trans hn
      · rw [hb]; exact ite_eq_left (onSet_iff.2 hs)
    · obtain ⟨thread, kind, source, _⟩ := x
      cases kind <;> cases source <;> first | rfl | exact absurd rfl hs
  rw [finish_wait, put_self hi, hq, View.queuesOf, List.foldl_append, hc]
  by_cases hd : x.deadline = 0#u64 <;>
    simp only [hd, ↓reduceIte, List.foldl_cons, List.foldl_nil, relink]

/-- The end of a wait that is in no queue but the deadline table, without a removed position. -/
theorem finish_rest (hs : ∀ q ∈ V.queuesOf x, q = .Deadlines)
    (hr : ∀ p < 4, marked e.removed p = false) :
    (finish views V x e).set = V.set ∧ (finish views V x e).notice = V.notice := by
  have h : (leaveQueues views V x).set = V.set ∧ (leaveQueues views V x).notice = V.notice := by
    rw [leaveQueues_views]
    refine List.foldlRecOn (motive := fun U : View => U.set = V.set ∧ U.notice = V.notice) _ _
      ⟨rfl, rfl⟩ fun U hU q hq => ?_
    have m := (moved_leave U q x.thread.slot).rest (hs q hq)
    exact ⟨m.1.trans hU.1, m.2.trans hU.2⟩
  exact ⟨(congrArg View.set (clear_noMarks fun p hp => hr p (List.mem_range.1 hp))).trans h.1,
    (clear_rest _ _ _ _).2.trans h.2⟩

section Start

variable {place : Option waits.Links}

theorem start_views (V : View) (x : waits.Wait) (place : Option waits.Links) :
    start views V x place =
      let U := views.put V x.thread.slot ⟨x, UNLINKED⟩
      match place with
      | none => U
      | some l => join views U .Deadlines l x.thread.slot := by
  have h : ∀ (f : Nat → waits.WaitRecord) (i : Nat),
      put (put f i { f i with wait := x }) i
        { put f i { f i with wait := x } i with queue := UNLINKED } = put f i ⟨x, UNLINKED⟩ :=
    fun f i => by
      rw [put_put]; funext j; simp only [put]
      split
      · next h => simp only [h.2, and_self, ↓reduceIte]
      · rfl
  have h' : views.put (views.put V x.thread.slot _) x.thread.slot _ = _ :=
    congrArg (fun f => { V with wait := f }) (h V.wait x.thread.slot.val)
  cases place with
  | none => exact h'
  | some l => exact congrArg (join views · .Deadlines l x.thread.slot) h'

/-- The record of the thread after the beginning of its wait `x`. -/
theorem start_wait_own (hi : x.thread.slot.val < 256) :
    (start views V x place).wait x.thread.slot.val =
      ⟨{ x with deadlines := place.getD x.deadlines }, UNLINKED⟩ := by
  rw [start_views]
  cases place with
  | none => exact put_self hi
  | some l => exact (join_wait_own hi).trans (congrArg (relink .Deadlines l) (put_self hi))

theorem start_wait_ne (hj : j ≠ x.thread.slot.val) :
    ∃ d, (start views V x place).wait j =
      { V.wait j with wait := { (V.wait j).wait with deadlines := d } } := by
  rw [start_views]
  cases place with
  | none => exact ⟨(V.wait j).wait.deadlines, put_ne hj⟩
  | some l =>
    have e : (views.put V x.thread.slot ⟨x, UNLINKED⟩).wait j = V.wait j := put_ne hj
    rcases (moved_join _ .Deadlines l x.thread.slot).wait j with h | ⟨-, l', h⟩
    · exact ⟨(V.wait j).wait.deadlines, h.trans e⟩
    · exact ⟨l', h.trans (congrArg (relink .Deadlines l') e)⟩

theorem start_rest : (start views V x place).set = V.set ∧
    (start views V x place).notice = V.notice ∧
    (start views V x place).completion = V.completion := by
  rw [start_views]
  cases place with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some l =>
    have m := moved_join (views.put V x.thread.slot ⟨x, UNLINKED⟩) .Deadlines l x.thread.slot
    exact ⟨(m.rest rfl).1, (m.rest rfl).2, m.completion⟩

end Start

/-! ## The keys of the code and those of the specification -/

section Keys

variable {B : WriteSet} {A : ObjectTable}

theorem cellKeys_filter (V : View) (i : U32) : ∀ cs : List (Option waits.Queue),
    ((cs.flatMap fun c => (V.cellKeys i c).val).map keyOf).filter (· ≠ T i.val) =
      ((cs.filterMap id).flatMap (V.linkKeys · i)).filter (· ≠ T i.val)
  | [] => rfl
  | none :: cs => by
    rw [List.flatMap_cons, List.map_append, List.filter_append, cellKeys_filter V i cs,
      show (V.cellKeys i none).val.map keyOf = [T i.val, T i.val] from rfl]
    simp
  | some q :: cs => by
    rw [List.flatMap_cons, List.map_append, List.filter_append, cellKeys_filter V i cs,
      List.filterMap_cons_some (f := id) rfl, List.flatMap_cons, List.filter_append]
    rfl

/-- The eleven keys of the code are the own key and, but for its repetitions, those of the links. -/
theorem endKeys_filter (h : (V.wait x.thread.slot.val).wait = x) :
    ∃ ks, (V.endKeys x).map keyOf = T x.thread.slot.val :: ks ∧
      ks.filter (· ≠ T x.thread.slot.val) =
        ((V.queuesOf x).flatMap (V.linkKeys · x.thread.slot)).filter
          (· ≠ T x.thread.slot.val) := by
  refine ⟨_, by rw [View.endKeys, List.map_append, List.map_cons, List.cons_append]; rfl, ?_⟩
  rw [View.queuesOf, List.flatMap_append, List.filter_append, List.filter_append, cellKeys_filter]
  congr 1
  split
  · rw [show List.map keyOf _ = [T x.thread.slot.val, T x.thread.slot.val] from rfl]; simp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, View.linkKeys, View.links, h,
      List.map_cons, List.map_nil]

theorem mem_endKeys (h : (V.wait x.thread.slot.val).wait = x) {k : Key} :
    k ∈ (V.endKeys x).map keyOf ↔ k ∈ V.leaveKeys x := by
  obtain ⟨ks, e, hf⟩ := endKeys_filter h
  rw [e, View.leaveKeys, List.mem_cons, List.mem_cons]
  by_cases hk : k = T x.thread.slot.val
  · simp only [hk, true_or]
  · have hm := congrArg (k ∈ ·) hf
    simpa [hk] using hm

/-- The stagings of the end of a wait are those of the keys without the repetitions. -/
theorem stageEach_leaveKeys (h : (V.wait x.thread.slot.val).wait = x) :
    stageEach B A ((V.endKeys x).map keyOf) = stageEach B A (V.leaveKeys x) := by
  obtain ⟨ks, e, hf⟩ := endKeys_filter h
  rw [e]
  exact stageEach_own hf

/-- So are those of the beginning of a wait. -/
theorem stageEach_startKeys (V : View) (i : U32) (d : U64) :
    stageEach B A ((tableKeys (V.placeFor d) i).val.map keyOf) =
      stageEach B A (V.startKeys i d) := by
  unfold View.startKeys
  cases V.placeFor d with
  | none => exact stageEach_own (a := T i.val) (ks := [T i.val, T i.val]) (ks' := []) (by simp)
  | some l =>
    refine congrArg (stageEach B A) ?_
    show [keyOf _, keyOf (neighbour .Deadlines l.prev), keyOf (neighbour .Deadlines l.next)] = _
    rw [keyOf_neighbour, keyOf_neighbour]; rfl

theorem deadlines_linkKeys (h : (V.wait x.thread.slot.val).wait = x) :
    (if x.deadline = 0#u64 then [] else [waits.Queue.Deadlines]).flatMap
      (V.linkKeys · x.thread.slot) = deadlineKeys x := by
  unfold deadlineKeys
  by_cases hd : x.deadline = 0#u64
  · rw [ite_eq_left hd, ite_eq_left (by rw [hd]; rfl)]; rfl
  · have hv : x.deadline.val ≠ 0 := fun h => hd (UScalar.eq_of_val_eq h)
    rw [ite_eq_right hd, ite_eq_right hv]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, View.linkKeys, View.links, h,
      keyOf_neighbour]

/-- The keys of the end of a call, a receive or a sleep, as the statements name them. -/
theorem leaveKeys_other (h : (V.wait x.thread.slot.val).wait = x) (hk : x.kind ≠ .WaitSet)
    (hn : x.kind ≠ .Notification) :
    V.leaveKeys x = T x.thread.slot.val :: deadlineKeys x := by
  rw [View.leaveKeys, queuesOf_other hk hn, deadlines_linkKeys h]

/-- The keys of the end of a wait on a wait set, as the statements name them. -/
theorem leaveKeys_waitSet {w : waits.Waits} {wc : waits.WaitCopies} (h : Leaves (viewOf w wc) x)
    (hk : x.kind = .WaitSet) : (viewOf w wc).leaveKeys x =
      T x.thread.slot.val :: noticeKeys w wc x.thread ++ deadlineKeys x := by
  rw [View.leaveKeys, View.queuesOf, List.flatMap_append, deadlines_linkKeys h.own,
    List.cons_append]
  refine congrArg (fun ks => _ :: (ks ++ _)) ?_
  rw [show (viewOf w wc).sourceCells x = (List.range 4).map ((viewOf w wc).queueAt x.thread) by
    unfold View.sourceCells; rw [hk]; rfl, noticeKeys]
  have hs : onSet x.kind = true := onSet_iff.2 hk
  generalize List.range 4 = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_cons, heldAt_view]
    simp only [heldAt_view] at ih
    rw [← ih]
    cases hz : (viewOf w wc).held x.thread p with
    | none => rw [List.filterMap_cons_none (f := id) (by rw [View.queueAt, hz]; rfl)]; rfl
    | some z =>
      have hl := fun hn => links_held h.own hs (h.apart hs) hz hn
      obtain ⟨⟨k, o, e⟩, ⟨a, b⟩⟩ := z
      cases k with
      | Endpoint => rw [List.filterMap_cons_none (f := id) (by rw [View.queueAt, hz]; rfl)]; rfl
      | Notification =>
        rw [List.filterMap_cons_some (f := id) (b := .Waiters o) (by rw [View.queueAt, hz]; rfl),
          List.flatMap_cons, View.linkKeys, hl rfl]
        cases a <;> cases b <;> rfl

end Keys

end Krepi.Proofs.Waits.Refinement.ViewLemmas
