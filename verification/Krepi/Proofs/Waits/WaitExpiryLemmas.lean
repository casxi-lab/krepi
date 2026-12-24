module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitOrderLemmas

/-!
# Waits: the expiry

The properties `ExpiryFirst` and `ExpiryOrdered` of
`Krepi.SpecProperties.Waits.Properties`. The deadline table holds every wait
whose deadline has passed (`mem_table_of_due`) and is in the order of its
deadlines, so the first of the table is due while any is (`first_due`), and a
transaction gives none exactly when no thread is due (`expireOne_none_iff`).

`Expired s s' now ts` is the whole effect of the expiry at `now`: every wait that
is due has ended, every other thread keeps its wait, no word has changed, the
threads `ts` are those of the table that were due, in its order, and the table
has the others. `expireFrom_expired` gives it by one induction over the number of
transactions, from as many as there are due threads, and `expire_expired` for the
expiry itself. The calls whose deadline has passed are taken on any state
(`wait_passed`, `waitSetWait_passed`, `sleep_passed`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitExpiryLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.WaitEntryLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEndLemmas Krepi.Proofs.Waits.WaitStepLemmas
open Krepi.Proofs.Waits.WaitOrderLemmas

variable {s s' s1 s2 : State} {e : WriteEntry} {d now : UInt64} {o : Option ObjectRef}
  {t u : Nat} {a : Party} {w : WaitReturn} {r : Option Results} {ts : List ObjectRef}

/-! ## The waits that are due -/

/-- A thread is due when it waits with a deadline that is not later than `now`. -/
theorem due_iff : due s now t = true ↔ (s.waitAt t).kind ≠ .none ∧
    (s.waitAt t).deadline ≠ 0 ∧ (s.waitAt t).deadline.toNat ≤ now.toNat := by
  simp [due, passed]

/-- A thread that is due is in the deadline table. -/
theorem mem_table_of_due (hw : s.WellFormed) (hs : s.Holds) (h : due s now t = true) :
    t ∈ s.queue .deadlines :=
  have h := due_iff.1 h
  mem_queue_of_settled hw (holds_iff.1 hs).1 (deadlines_mem_queuesOf.2 ⟨h.1, h.2.1⟩)

/-- When a thread is due, the first of the deadline table is. -/
theorem first_due (hw : s.WellFormed) (hs : s.Holds) (h : due s now t = true) :
    ∃ u, s.deadlines.first = some u ∧ due s now u = true := by
  have hs' := (holds_iff.1 hs).1
  have hm := mem_table_of_due hw hs h
  have ho : InOrder s := hs'.2.2.1.2.1
  have hf : s.deadlines.first = _ := (first_of_settled hw hs' .deadlines).1
  have hc := (chained_of_settled hw hs').member .deadlines
  unfold InOrder at ho
  cases hq : s.queue .deadlines with
  | nil => rw [hq] at hm; cases hm
  | cons u l =>
    rw [hq] at hm ho hf hc
    have hu := deadlines_mem_queuesOf.1 (hc u List.mem_cons_self)
    refine ⟨u, hf, due_iff.2 ⟨hu.1, hu.2, ?_⟩⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (due_iff.1 h).2.2
    · exact Nat.le_trans ((List.pairwise_cons.1 ho).1 t hm) (due_iff.1 h).2.2

/-- One transaction of the expiry gives none exactly when no thread is due. -/
theorem expireOne_none_iff (hw : s.WellFormed) (hs : s.Holds) :
    s.expireOne now = none ↔ ∀ t, due s now t = false := by
  constructor
  · intro h t
    cases hd : due s now t with
    | false => rfl
    | true =>
      obtain ⟨u, h1, h2⟩ := first_due hw hs hd
      have hk := (due_iff.1 h2).1
      have hr := (resolve_of_pending hw (holds_iff.1 hs).1 hk).1
      have hp : passed (s.waitAt u).deadline now = true := (Bool.and_eq_true_iff.1 h2).2
      have hc (v) : (s.complete (s.threadRef u) (s.waitAt u).generation v).toOption ≠ none := by
        unfold State.complete
        rw [hr]
        change Except.toOption (if s.pending u _ = true then _ else _) ≠ _
        split <;> exact Option.some_ne_none _
      simp only [State.expireOne, State.firstDeadline, h1, Option.map_some, hp, ↓reduceIte] at h
      exact absurd h (hc _)
  · intro h
    cases he : s.expireOne now with
    | none => rfl
    | some x =>
      obtain ⟨u, -, hu, -⟩ := expireOne_step hw hs (s' := x.1) (o := x.2) he
      rw [h u] at hu; cases hu

/-! ## Waits kept and ended over several steps -/

/-- A state keeps its own waits. -/
theorem keeps_refl (s : State) (t : Nat) : Keeps s s t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- A wait kept twice is kept. -/
theorem keeps_trans (h : Keeps s s1 t) (g : Keeps s1 s2 t) : Keeps s s2 t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := g
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    fun p => (b7 p).trans (a7 p), b8.trans a8⟩

/-- A wait that has ended stays ended with its results over a step that keeps its
thread. -/
theorem endedWith_keeps (h : EndedWith s s1 t r) (g : Keeps s1 s2 t) : EndedWith s s2 t r := by
  obtain ⟨b1, -, -, -, -, -, b7, b8⟩ := g
  exact ⟨⟨h.1.1, b1.trans h.1.2⟩, fun p => (b7 p).trans (h.2.1 p), b8.trans h.2.2⟩

/-- A wait that ends after a step that keeps it ends from the state before. -/
theorem keeps_endedWith (h : Keeps s s1 t) (ha : accepted s1 t = accepted s t)
    (g : EndedWith s1 s2 t r) : EndedWith s s2 t r := by
  obtain ⟨a1, -, -, -, a5, -, a7, a8⟩ := h
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
  rw [ha, a5, a8] at g4
  rw [a1] at g1
  exact ⟨⟨g1, g2⟩, fun p => (g3 p).trans (a7 p), g4⟩

/-! ## The expiry as one step -/

/-- The expiry at `now` from `s` to `s'`, which gives the threads `ts`: every
wait that is due has ended, with `Timeout` or a sleep with success; every other
thread keeps its wait; no word has changed; `ts` are the live references of the
due threads of the deadline table in its order, and the table has the others. -/
structure Expired (s s' : State) (now : UInt64) (ts : List ObjectRef) : Prop where
  wellFormed : s'.WellFormed
  holds : s'.Holds
  settled : ∀ t, due s' now t = false
  ended : ∀ t, due s now t = true → EndedWith s s' t
    (some (.only (if (s.waitAt t).kind = .sleep then .success else .timeout)))
  keeps : ∀ t, due s now t = false → Keeps s s' t
  word : ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word
  given : ts.map (·.slot.toNat) = (s.queue .deadlines).filter (due s now)
  live : ∀ x ∈ ts, isOk (s.resolveThread x) = true
  table : s'.queue .deadlines = (s.queue .deadlines).filter fun t => !due s now t

/-- Without a thread that is due the expiry changes nothing. -/
theorem expired_refl (hw : s.WellFormed) (hs : s.Holds) (h : ∀ t, due s now t = false) :
    Expired s s now [] where
  wellFormed := hw
  holds := hs
  settled := h
  ended t ht := by rw [h t] at ht; cases ht
  keeps t _ := keeps_refl s t
  word _ := rfl
  given := by simp [h]
  live := by simp
  table := (List.filter_eq_self.2 fun t _ => by rw [h t]; rfl).symm

/-- The table after one transaction: its first thread is due no longer and has
left it, and every other thread is due as before. -/
theorem due_after (hw : s.WellFormed) (hs : s.Holds) (ht : (s.queue .deadlines).head? = some u)
    (h : EndStep s s1 u r none []) : due s1 now u = false ∧
      (∀ x, x ≠ u → due s1 now x = due s now x) ∧
      ∃ l, s.queue .deadlines = u :: l ∧ s1.queue .deadlines = l ∧
        ∀ x ∈ l, due s1 now x = due s now x := by
  have h1 : ∀ x, x ≠ u → due s1 now x = due s now x := fun x hx => by
    simp only [due, h.kind hx, (h.fields x).2.2.2.1]
  refine ⟨by simp [due, h.kind_self], h1, ?_⟩
  have hn := ((chained_of_settled hw (holds_iff.1 hs).1).chain .deadlines).nodup
  have h2 := queue_tail h ht
  cases hq : s.queue .deadlines with
  | nil => rw [hq] at ht; cases ht
  | cons x l =>
    rw [hq] at ht hn h2
    cases ht
    exact ⟨l, rfl, h2, fun x hx => h1 x fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)⟩

/-- One transaction, then the expiry of the rest. -/
theorem expired_cons (hw : s.WellFormed) (hs : s.Holds) (tk : Takes s .deadlines u o)
    (hd : due s now u = true) (h : EndStep s s1 u
      (some (.only (if (s.waitAt u).kind = .sleep then .success else .timeout))) none [])
    (g : Expired s1 s2 now ts) : Expired s s2 now (o.toList ++ ts) := by
  obtain ⟨h0, h1, l, hl, hl1, h2⟩ := due_after (now := now) hw hs tk.head h
  have ho := tk.given
  subst ho
  have hu : (s.threadRef u).slot.toNat = u := Option.some.inj tk.slot
  refine ⟨g.wellFormed, g.holds, g.settled, fun t ht => ?_, fun t ht => ?_,
    fun i => (g.word i).trans (h.word i), ?_, fun x hx => ?_, ?_⟩
  · by_cases hx : t = u
    · subst hx; exact endedWith_keeps (endStep_endedWith h.toEndCore) (g.keeps t h0)
    · have hk := endStep_keeps h.toEndCore hx
      have h3 := g.ended t ((h1 t hx).trans ht)
      rw [hk.1] at h3
      exact keeps_endedWith hk (h.accepted t) h3
  · have hx : t ≠ u := by rintro rfl; rw [hd] at ht; cases ht
    exact keeps_trans (endStep_keeps h.toEndCore hx) (g.keeps t ((h1 t hx).trans ht))
  · change (s.threadRef u).slot.toNat :: ts.map (·.slot.toNat) = _
    rw [hu, g.given, hl1, hl, List.filter_cons_of_pos hd, List.filter_congr h2]
  · have hx : x ∈ s.threadRef u :: ts := hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact tk.live _ rfl
    · rw [← h.resolveThread]; exact g.live x hx
  · rw [g.table, hl1, hl, List.filter_cons_of_neg (by simp [hd])]
    exact List.filter_congr fun x hx => by rw [h2 x hx]

/-- A transaction of the expiry that ends a wait, then the rest. -/
theorem expireFrom_succ (h : s.expireOne now = some (s1, o)) (n : Nat) :
    s.expireFrom now (n + 1) =
      ((s1.expireFrom now n).1, o.toList ++ (s1.expireFrom now n).2) := by
  simp only [State.expireFrom, h]

/-- At least as many transactions as there are due threads make the whole
expiry. -/
theorem expireFrom_expired : ∀ (n : Nat) (s : State), s.WellFormed → s.Holds →
    ((s.queue .deadlines).filter (due s now)).length ≤ n →
      Expired s (s.expireFrom now n).1 now (s.expireFrom now n).2
  | 0, s, hw, hs, hn => expired_refl hw hs fun t => by
    cases hd : due s now t with
    | false => rfl
    | true =>
      have hm := List.mem_filter.2 ⟨mem_table_of_due hw hs hd, hd⟩
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at hm
      cases hm
  | n + 1, s, hw, hs, hn => by
    cases he : s.expireOne now with
    | none =>
      have hx : s.expireFrom now (n + 1) = (s, []) := by simp only [State.expireFrom, he]
      rw [hx]
      exact expired_refl hw hs ((expireOne_none_iff hw hs).1 he)
    | some x =>
      obtain ⟨s1, o⟩ := x
      obtain ⟨u, tk, hd, h⟩ := expireOne_step hw hs he
      obtain ⟨hw1, hs1⟩ := endStep_holds hw hs h
      obtain ⟨-, -, l, hl, hl1, h2⟩ := due_after (now := now) hw hs tk.head h
      rw [hl, List.filter_cons_of_pos hd] at hn
      rw [expireFrom_succ he]
      refine expired_cons hw hs tk hd h (expireFrom_expired n s1 hw1 hs1 ?_)
      rw [hl1, List.filter_congr h2]
      exact Nat.le_of_succ_le_succ hn

/-- The expiry at `now`, within the thread capacity of transactions. -/
theorem expire_expired (hw : s.WellFormed) (hs : s.Holds) (h : s.expire now = (s', ts)) :
    Expired s s' now ts := by
  have g := expireFrom_expired (now := now) s.threadCapacity s hw hs
    (Nat.le_trans (List.length_filter_le _ _) (queue_length_le s .deadlines))
  rw [show s.expireFrom now s.threadCapacity = (s', ts) from h] at g
  exact g

/-! ## Expiry first -/

/-- After the expiry no wait is due: each that was has ended with its outcome,
every other thread keeps its wait, and no word has changed. -/
theorem expire_first (hw : s.WellFormed) (hs : s.Holds) (h : s.expire now = (s', ts)) :
    (∀ t, due s' now t = false) ∧
      (∀ t, due s now t = true → EndedWith s s' t
        (some (.only (if (s.waitAt t).kind = .sleep then .success else .timeout)))) ∧
      (∀ t, due s now t = false → Keeps s s' t) ∧
      ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word :=
  have g := expire_expired hw hs h
  ⟨g.settled, g.ended, g.keeps, g.word⟩

/-- A wait on a notification whose deadline has passed times out at once, on any
state, and changes nothing. -/
theorem wait_passed {hd : UInt64} {f : Found} (hf : s.caps.lookupFor a.process hd .wait = .ok f)
    (hp : passed d now = true) : s.wait a hd d now = .ok (s, .results (.only .timeout)) := by
  unfold State.wait
  rw [hf]
  change (if passed d now = true then _ else _) = _
  rw [ite_eq_left hp]; rfl

/-- A wait on a wait set with a registration whose deadline has passed times out
at once, on any state, and changes nothing. -/
theorem waitSetWait_passed {queued : List Bool}
    (h : (s.positionsWith a.thread.slot.toNat fun _ => true) ≠ []) (hp : passed d now = true) :
    s.waitSetWait a d queued now = .ok (s, .results (.only .timeout)) := by
  have h1 : ¬ (s.positionsWith a.thread.slot.toNat fun _ => true).isEmpty = true := by
    simpa using h
  unfold State.waitSetWait
  dsimp only
  rw [ite_eq_right h1, ite_eq_left hp]; rfl

/-- A sleep whose time has come gives success at once, on any state, and changes
nothing. -/
theorem sleep_passed (h : d.toNat ≤ now.toNat) :
    s.sleep a d now = .ok (s, .results (.only .success)) := by
  unfold State.sleep
  dsimp only
  rw [ite_eq_left h]; rfl

/-- A sleep until a later time that succeeds blocks. -/
theorem sleep_blocks (hd : now.toNat < d.toNat) (h : s.sleep a d now = .ok (s', w)) :
    w = .blocked := by
  rcases sleep_ok h with ⟨h1, -⟩ | ⟨-, -, -, h1⟩
  · exact absurd hd (Nat.not_lt.2 h1)
  · exact h1

/-- After the expiry no wait is pending whose deadline has passed, and a wait
whose deadline has passed when it is made ends at once. -/
theorem expiryFirst : ExpiryFirst :=
  ⟨fun _ _ _ _ hw hs h => expire_first hw hs h, fun _ _ _ _ _ _ hf hp => wait_passed hf hp,
    fun _ _ _ _ _ h hp => waitSetWait_passed h hp, fun _ _ _ _ h => sleep_passed h,
    fun _ _ _ _ _ _ hd h => sleep_blocks hd h⟩

/-! ## Expiry in order -/

/-- `first_deadline` gives the first wait of the deadline table, with the live
reference of its thread, its generation, its deadline and its kind; none for an
empty table. -/
theorem firstDeadline_first (hw : s.WellFormed) (hs : s.Holds) : match s.firstDeadline with
    | none => s.queue .deadlines = []
    | some e => ∃ t, (s.queue .deadlines).head? = some t ∧ s.resolveThread e.thread = .ok t ∧
        e.generation = (s.waitAt t).generation ∧ e.deadline = (s.waitAt t).deadline ∧
        e.kind = (s.waitAt t).kind := by
  have hs' := (holds_iff.1 hs).1
  cases hf : s.deadlines.first with
  | none =>
    simp only [State.firstDeadline, hf, Option.map_none]
    exact queue_nil hw hs' (q := .deadlines) hf
  | some t =>
    have tk := takes_first hw hs' (q := .deadlines) hf
    simp only [State.firstDeadline, hf, Option.map_some]
    exact ⟨t, tk.head, (resolve_of_pending hw hs' (kind_of_mem_queuesOf tk.mem)).1, rfl, rfl,
      rfl⟩

/-- The expiry gives the due threads of the table by their live references, in
its order, leaves the others in theirs, and leaves none to a further
transaction. -/
theorem expire_ordered (hw : s.WellFormed) (hs : s.Holds) (h : s.expire now = (s', ts)) :
    ts.map (·.slot.toNat) = (s.queue .deadlines).filter (due s now) ∧
      (∀ x ∈ ts, isOk (s.resolveThread x) = true) ∧
      s'.queue .deadlines = (s.queue .deadlines).filter (fun t => !due s now t) ∧
      s'.expireOne now = none :=
  have g := expire_expired hw hs h
  ⟨g.given, g.live, g.table, (expireOne_none_iff g.wellFormed g.holds).2 g.settled⟩

/-- A wait with a deadline that begins in a step of any write entry joins the
table after every wait whose deadline is not later and before every other. -/
theorem table_joined (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s')
    (hb : Begun s s' t) (hd : (s'.waitAt t).deadline ≠ 0) :
    let d := (s'.waitAt t).deadline.toNat
    s'.queue .deadlines =
      (s.queue .deadlines).filter (fun u => (s.waitAt u).deadline.toNat ≤ d) ++
        t :: (s.queue .deadlines).filter fun u => d < (s.waitAt u).deadline.toNat := by
  rcases step_cases hw hs h with g | ⟨x, r, p, gone, g⟩ | ⟨x, k, src, es, d, ws, ds, g⟩
  · exact absurd hb (quiet_not_begun g)
  · exact absurd hb (ends_not_begun g.toEnds)
  · exact beginStep_expiryOrdered g.toBeginStep hb hd

/-- The expiry takes the waits in the order of their deadlines and, for equal
deadlines, in that in which they joined the table. -/
theorem expiryOrdered : ExpiryOrdered :=
  ⟨fun _ hw hs => firstDeadline_first hw hs, fun _ _ _ _ hw hs h => expire_ordered hw hs h,
    fun _ _ _ hw hs h _ hb hd => table_joined hw hs h hb hd⟩

end Krepi.Proofs.Waits.WaitExpiryLemmas
