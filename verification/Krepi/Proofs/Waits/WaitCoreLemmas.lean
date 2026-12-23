module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitStateLemmas

/-!
# Waits: the state but for the links of its queues

`SameCore s s'` says that two states differ in the links of the queues alone:
in the ends of the queues of the notifications and of the deadline table, in
the three links of the wait records and in the links of the registrations.
Every write of a queue gives it (`sameCore_splice`, `sameCore_insertAfter`,
`sameCore_append`, `sameCore_unlink`, `sameCore_joinDeadlines`,
`sameCore_leaveQueues`), and what does not read a link is equal under it
(`SameCore.queuesOf`, `SameCore.reportOf`, `SameCore.writeResults` and the
others).

`insertAfter` and `unlink` are the same three writes with other values, those
of `splice`: of the neighbour before the thread, of the neighbour after it and
of the thread. The effect of these writes is proved once, for `splice`: on the
ends and the links of the queue itself (`splice_ends`, `splice_links`), on
those of every other queue (`splice_ends_ne`, `splice_links_ne`), on the
links that no queue of their thread holds (`FreeLinks`, `freeLinks_splice`),
outside the keys of the write (`sameOutside_insertAfter`,
`sameOutside_unlink`) and on the shape of the state (`wellFormed_insertAfter`,
`wellFormed_unlink`).

A thread holds a place for its links in a queue (`Held`) and has different
places for them in two queues (`Apart`) when the queues are among its queues.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitCoreLemmas

open Krepi.Spec.Waits
open Krepi.Proofs.Waits.WaitStateLemmas

/-! ## States that differ in the links alone -/

/-- A wait record without its links. -/
def bare (w : WaitRecord) : WaitRecord :=
  { w with queue := .none, direct := .none, deadlines := .none }

/-- Two states that differ in the links and in the ends of their queues
alone. -/
structure SameCore (s s' : State) : Prop where
  caps : s'.caps = s.caps
  bounds : s'.bounds = s.bounds
  notifications : s'.notifications.length = s.notifications.length
  threads : s'.threads.length = s.threads.length
  word : ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word
  record : ∀ t, bare (s'.waitAt t) = bare (s.waitAt t)
  positions : ∀ t, (s'.threadAt t).registrations.length = (s.threadAt t).registrations.length
  sources : ∀ t p,
    (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)
  context : ∀ t, (s'.threadAt t).context = (s.threadAt t).context
  results : ∀ t, (s'.threadAt t).results = (s.threadAt t).results

namespace SameCore

variable {s s' s'' : State}

/-- A state differs from itself in nothing. -/
theorem refl (s : State) : SameCore s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-- The relation is symmetric. -/
theorem symm (h : SameCore s s') : SameCore s' s :=
  ⟨h.caps.symm, h.bounds.symm, h.notifications.symm, h.threads.symm, fun i => (h.word i).symm,
    fun t => (h.record t).symm, fun t => (h.positions t).symm, fun t p => (h.sources t p).symm,
    fun t => (h.context t).symm, fun t => (h.results t).symm⟩

/-- The relation is transitive. -/
theorem trans (h : SameCore s s') (g : SameCore s' s'') : SameCore s s'' :=
  ⟨g.caps.trans h.caps, g.bounds.trans h.bounds, g.notifications.trans h.notifications,
    g.threads.trans h.threads, fun i => (g.word i).trans (h.word i),
    fun t => (g.record t).trans (h.record t), fun t => (g.positions t).trans (h.positions t),
    fun t p => (g.sources t p).trans (h.sources t p),
    fun t => (g.context t).trans (h.context t), fun t => (g.results t).trans (h.results t)⟩

/-- The kind of every wait is equal. -/
theorem kind (h : SameCore s s') (t : Nat) : (s'.waitAt t).kind = (s.waitAt t).kind :=
  have e := congrArg WaitRecord.kind (h.record t); e

/-- The source of every wait is equal. -/
theorem source (h : SameCore s s') (t : Nat) : (s'.waitAt t).source = (s.waitAt t).source :=
  have e := congrArg WaitRecord.source (h.record t); e

/-- The entries of every wait are equal. -/
theorem entries (h : SameCore s s') (t : Nat) : (s'.waitAt t).entries = (s.waitAt t).entries :=
  have e := congrArg WaitRecord.entries (h.record t); e

/-- The generation of every wait is equal. -/
theorem generation (h : SameCore s s') (t : Nat) :
    (s'.waitAt t).generation = (s.waitAt t).generation :=
  have e := congrArg WaitRecord.generation (h.record t); e

/-- The deadline of every wait is equal. -/
theorem deadline (h : SameCore s s') (t : Nat) :
    (s'.waitAt t).deadline = (s.waitAt t).deadline :=
  have e := congrArg WaitRecord.deadline (h.record t); e

/-- The form of the results of every wait is equal. -/
theorem form (h : SameCore s s') (t : Nat) : (s'.waitAt t).form = (s.waitAt t).form :=
  have e := congrArg WaitRecord.form (h.record t); e

/-- The pause of every thread is equal. -/
theorem pause (h : SameCore s s') (t : Nat) : (s'.waitAt t).pause = (s.waitAt t).pause :=
  have e := congrArg WaitRecord.pause (h.record t); e

/-- The object table is equal. -/
theorem table (h : SameCore s s') : s'.table = s.table := congrArg (·.objects) h.caps

/-- The thread capacity is equal. -/
theorem threadCapacity (h : SameCore s s') : s'.threadCapacity = s.threadCapacity := by
  simp only [State.threadCapacity, h.table]

/-- The reference of every thread slot is equal. -/
theorem threadRef (h : SameCore s s') : s'.threadRef = s.threadRef := by
  funext t; simp only [State.threadRef, h.table]

/-- Every thread reference resolves as before. -/
theorem resolveThread (h : SameCore s s') : s'.resolveThread = s.resolveThread := by
  funext r; simp only [State.resolveThread, h.table]

/-- Every notification reference resolves as before. -/
theorem resolveNotification (h : SameCore s s') :
    s'.resolveNotification = s.resolveNotification := by
  funext r; simp only [State.resolveNotification, h.table]

/-- A source is that of its capability as before. -/
theorem sourceNamed (h : SameCore s s') : s'.sourceNamed = s.sourceNamed := by
  funext x; simp only [State.sourceNamed, h.caps]

/-- A source is signalled as before. -/
theorem signalled (h : SameCore s s') : s'.signalled = s.signalled := by
  funext x; simp only [State.signalled, h.word]

/-- The positions of the sources with a property are equal. -/
theorem positionsWith (h : SameCore s s') (t : Nat) : s'.positionsWith t = s.positionsWith t :=
  positionsWith_congr (h.sources t)

/-- The position of every notification is equal. -/
theorem positionOf (h : SameCore s s') (t : Nat) : s'.positionOf t = s.positionOf t := by
  funext i; simp only [State.positionOf, h.positionsWith]

/-- The notification slots of every wait set are equal. -/
theorem sourceSlots (h : SameCore s s') (t : Nat) : s'.sourceSlots t = s.sourceSlots t :=
  sourceSlots_congr (h.sources t)

/-- The queues of every thread are equal. -/
theorem queuesOf (h : SameCore s s') (t : Nat) : s'.queuesOf t = s.queuesOf t :=
  queuesOf_congr (h.kind t) (h.source t) (h.deadline t) (h.sources t)

/-- A property of the source of a position reads the source alone. -/
theorem any_source (h : SameCore s s') (t p : Nat) (f : Source → Bool) :
    ((s'.registrationAt t p).any fun r => f r.source) =
      (s.registrationAt t p).any fun r => f r.source := by
  have := h.sources t p
  cases h1 : s'.registrationAt t p <;> cases h2 : s.registrationAt t p <;> simp_all

/-- The positions that hold a registration are equal. -/
theorem isSome (h : SameCore s s') (t p : Nat) :
    (s'.registrationAt t p).isSome = (s.registrationAt t p).isSome := by
  simpa using congrArg Option.isSome (h.sources t p)

/-- The report of every wait set is equal. -/
theorem reportOf (h : SameCore s s') : s'.reportOf = s.reportOf := by
  funext t ready removed
  simp only [State.reportOf, h.isSome, h.signalled, h.any_source t _ s.signalled]

/-- The result registers that a completion writes are equal. -/
theorem writeResults (h : SameCore s s') : s'.writeResults = s.writeResults := by
  funext t r
  cases r with
  | none => exact h.results t
  | some r =>
    simp only [State.writeResults, h.context, h.bounds, h.results]
    rw [show (s'.threadAt t).wait.form = (s.threadAt t).wait.form from h.form t]

/-- A wait is pending as before. -/
theorem pending (h : SameCore s s') : s'.pending = s.pending := by
  funext t g; simp only [State.pending, h.kind, h.generation]

end SameCore

/-! ## The writes of one link -/

/-- A write of the ends of a queue keeps the rest of the state. -/
theorem sameCore_modifyEnds (s : State) (q : Queue) (f : Ends → Ends) :
    SameCore s (s.modifyEnds q f) := by
  obtain ⟨hc, hb, ht, hn⟩ := modifyEnds_frame s q f
  have h : (s.modifyEnds q f).threadAt = s.threadAt := by
    funext t; simp only [State.threadAt, ht]
  refine ⟨hc, hb, hn, by rw [ht], fun i => ?_, fun t => ?_, fun t => by rw [h], fun t p => ?_,
    fun t => by rw [h], fun t => by rw [h]⟩
  · cases q <;> simp only [State.modifyEnds, notificationAt_modifyNotification]
    · split <;> simp_all
    · split <;> simp_all
    · rfl
  · simp only [State.waitAt, h]
  · simp only [State.registrationAt, h]

/-- A write of a wait record that keeps its fields but for the links keeps the
rest of the state. -/
theorem sameCore_modifyWait (s : State) (t : Nat) {f : WaitRecord → WaitRecord}
    (hf : ∀ w, bare (f w) = bare w) : SameCore s (s.modifyWait t f) := by
  obtain ⟨hc, hb, hn, -, ht⟩ := modifyWait_frame s t f
  refine ⟨hc, hb, by rw [hn], ht, fun i => by simp only [State.notificationAt, hn], fun x => ?_,
    fun x => by rw [(modifyWait_reads s t f x).1],
    fun x p => by rw [(modifyWait_reads s t f x).2.2.2],
    fun x => (modifyWait_reads s t f x).2.1, fun x => (modifyWait_reads s t f x).2.2.1⟩
  rw [waitAt_modifyWait]
  split
  · simp_all
  · rfl

/-- A write of a registration that keeps its source keeps the rest of the
state. -/
theorem sameCore_setRegistration {s : State} {t p : Nat} {r : Option Registration}
    (hr : r.map (·.source) = (s.registrationAt t p).map (·.source)) :
    SameCore s (s.setRegistration t p r) := by
  obtain ⟨hc, hb, hn, -, ht⟩ := setRegistration_frame s t p r
  refine ⟨hc, hb, by rw [hn], ht, fun i => by simp only [State.notificationAt, hn],
    fun x => by rw [(setRegistration_reads s t p r x).1],
    fun x => (setRegistration_reads s t p r x).2.2.2, fun x k => ?_,
    fun x => (setRegistration_reads s t p r x).2.1,
    fun x => (setRegistration_reads s t p r x).2.2.1⟩
  rw [registrationAt_setRegistration]
  split
  · rename_i h; rw [h.1, h.2.1, hr]
  · rfl

/-- A write of the links of a thread in a queue keeps the rest of the state. -/
theorem sameCore_modifyLinks (s : State) (q : Queue) (t : Nat) (f : Links → Links) :
    SameCore s (s.modifyLinks q t f) := by
  cases q with
  | waiters i =>
    simp only [State.modifyLinks]
    split
    · split
      · exact sameCore_setRegistration (by simp [Option.map_map, Function.comp_def])
      · exact .refl s
    · exact sameCore_modifyWait s t fun _ => rfl
  | direct i =>
    exact sameCore_modifyWait s t (f := fun w => { w with direct := f w.direct }) fun _ => rfl
  | deadlines =>
    exact sameCore_modifyWait s t (f := fun w => { w with deadlines := f w.deadlines }) fun _ => rfl

/-! ## The places of the links -/

/-- Whether thread slot `t` holds a place for its links in a queue: it is a
slot, and while it waits on its wait set a waiter queue is that of one of its
sources. -/
def Held (s : State) (t : Nat) : Queue → Prop
  | .waiters i => t < s.threads.length ∧ ((s.waitAt t).kind = .waitSet → i ∈ s.sourceSlots t)
  | .direct _ | .deadlines => t < s.threads.length

/-- Whether the links of thread slot `t` in two queues have different
places. Two waiter queues of a direct waiter would share the `queue` links of its
record, and two direct queues its `direct` links. -/
def Apart (s : State) (t : Nat) : Queue → Queue → Prop
  | .waiters i, .waiters j => i ≠ j ∧ (s.waitAt t).kind = .waitSet
  | .direct _, .direct _ | .deadlines, .deadlines => False
  | _, _ => True

/-- A thread holds a place in each of its queues. -/
theorem held_of_mem {s : State} {t : Nat} {q : Queue} (h : q ∈ s.queuesOf t) : Held s t q := by
  have ht := lt_of_kind (kind_of_mem_queuesOf h)
  cases q with
  | waiters i =>
    refine ⟨ht, fun hk => ?_⟩
    rcases waiters_mem_queuesOf.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1] at hk; cases hk
    · exact h2
  | direct i => exact ht
  | deadlines => exact ht

/-- The links of a thread in two of its queues have different places. -/
theorem apart_of_mem {s : State} {t : Nat} {q q' : Queue} (h : q ∈ s.queuesOf t)
    (h' : q' ∈ s.queuesOf t) (hne : q' ≠ q) : Apart s t q q' := by
  cases q <;> cases q' <;> simp only [Apart, ne_eq, not_true_eq_false] at hne ⊢
  · rename_i i j
    refine ⟨fun hij => hne (by rw [hij]), ?_⟩
    rcases waiters_mem_queuesOf.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rcases waiters_mem_queuesOf.1 h' with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact absurd (h2 ▸ h3 ▸ rfl) hne
      · exact h3
    · exact h1
  · exact hne (by rw [← (direct_mem_queuesOf.1 h).2, ← (direct_mem_queuesOf.1 h').2])

/-- A thread holds a place in a queue as before. -/
theorem SameCore.held {s s' : State} (h : SameCore s s') {t : Nat} {q : Queue} :
    Held s' t q ↔ Held s t q := by
  cases q <;> simp only [Held, h.threads, h.kind, h.sourceSlots]

/-- The places of a thread in two queues differ as before. -/
theorem SameCore.apart {s s' : State} (h : SameCore s s') {t : Nat} {q q' : Queue} :
    Apart s' t q q' ↔ Apart s t q q' := by
  cases q <;> cases q' <;> simp only [Apart, h.kind]

/-- The links of a thread read its slot alone. -/
theorem links_congr {s s' : State} {t : Nat} (h : s'.threadAt t = s.threadAt t) (q : Queue) :
    s'.links q t = s.links q t := by
  have hw : s'.waitAt t = s.waitAt t := by simp only [State.waitAt, h]
  have hr : s'.registrationAt t = s.registrationAt t := by
    funext p; simp only [State.registrationAt, h]
  have hp : ∀ i, s'.positionOf t i = s.positionOf t i := fun i => by
    simp only [State.positionOf, State.positionsWith, hr]
  cases q <;> simp only [State.links, hw, hr, hp]

/-- The links of a wait-set waiter in the waiter queue of a source are those of
the registration of the source. -/
theorem links_of_registration {s : State} {t i p : Nat} {r : Registration}
    (hk : (s.waitAt t).kind = .waitSet) (hn : (s.sourceSlots t).Nodup)
    (hr : s.registrationAt t p = some r) (hp : p < WAIT_SET_SOURCES)
    (hi : r.source.names i = true) : s.links (.waiters i) t = r.links := by
  simp [State.links, hk, positionOf_eq hn hr hp hi, hr]

/-- `modifyLinks` keeps every other thread slot. -/
theorem threadAt_modifyLinks_ne (s : State) (q : Queue) {t x : Nat} (f : Links → Links)
    (h : x ≠ t) : (s.modifyLinks q t f).threadAt x = s.threadAt x := by
  cases q with
  | waiters i =>
    simp only [State.modifyLinks]
    split
    · split
      · exact threadAt_modifyThread_ne _ _ h
      · rfl
    · exact threadAt_modifyThread_ne _ _ h
  | direct i => exact threadAt_modifyThread_ne _ _ h
  | deadlines => exact threadAt_modifyThread_ne _ _ h

/-- The links of a queue after `modifyLinks` of a thread that holds a place in
it. -/
theorem links_modifyLinks {s : State} {q : Queue} {t : Nat} (h : Held s t q)
    (f : Links → Links) (x : Nat) :
    (s.modifyLinks q t f).links q x = if x = t then f (s.links q t) else s.links q x := by
  by_cases hx : x = t
  rotate_left
  · rw [ite_eq_right hx, links_congr (threadAt_modifyLinks_ne s q f hx)]
  subst hx
  rw [ite_eq_left rfl]
  cases q with
  | direct i => simp [State.links, State.modifyLinks, waitAt_modifyWait, show x < _ from h]
  | deadlines => simp [State.links, State.modifyLinks, waitAt_modifyWait, show x < _ from h]
  | waiters i =>
    have hc := sameCore_modifyLinks s (.waiters i) x f
    simp only [State.links, hc.kind, hc.positionOf]
    by_cases hk : (s.waitAt x).kind = .waitSet
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (positionOf_isSome.2 (h.2 hk))
      obtain ⟨-, r, hr, -⟩ := positionOf_some hp
      simp [State.modifyLinks, hk, hp, hr, registrationAt_setRegistration, lt_of_registration hr]
    · simp [State.modifyLinks, hk, waitAt_modifyWait, h.1]

/-- The links of a thread in a queue after `modifyLinks` in another queue, when
its links in the two have different places. -/
theorem links_modifyLinks_ne {s : State} {q q' : Queue} {t x : Nat} (f : Links → Links)
    (h : x = t → Apart s t q q') : (s.modifyLinks q t f).links q' x = s.links q' x := by
  by_cases hx : x = t
  rotate_left
  · exact links_congr (threadAt_modifyLinks_ne s q f hx) q'
  subst hx
  replace h := h rfl
  have hc := sameCore_modifyLinks s q x f
  cases q with
  | waiters i =>
    by_cases hk : (s.waitAt x).kind = .waitSet
    · cases hp : s.positionOf x i with
      | none => simp [State.modifyLinks, hk, hp]
      | some p =>
        have hw : (s.modifyLinks (.waiters i) x f).waitAt x = s.waitAt x := by
          simp [State.modifyLinks, hk, hp, setRegistration_reads]
        cases q' with
        | waiters j =>
          simp only [State.links, hc.kind, hc.positionOf, hk, beq_self_eq_true, ↓reduceIte]
          cases hj : s.positionOf x j with
          | none => rfl
          | some k =>
            obtain ⟨-, r, hr, hi⟩ := positionOf_some hp
            obtain ⟨-, r', hr', hi'⟩ := positionOf_some hj
            have hkp : k ≠ p := fun e => by
              subst e
              rw [hr, Option.some.injEq] at hr'
              subst hr'
              exact h.1 ((names_iff.1 hi).2.symm.trans (names_iff.1 hi').2)
            simp [State.modifyLinks, hk, hp, registrationAt_setRegistration, hkp]
        | direct j => simp only [State.links, hw]
        | deadlines => simp only [State.links, hw]
    · cases q' with
      | waiters j => exact absurd h.2 hk
      | _ => simp [State.links, State.modifyLinks, hk, waitAt_modifyWait]; split <;> simp_all
  | direct i =>
    have hr : (s.modifyLinks (.direct i) x f).registrationAt x = s.registrationAt x :=
      funext (modifyWait_reads ..).2.2.2
    have hw : ((s.modifyLinks (.direct i) x f).waitAt x).queue = (s.waitAt x).queue ∧
        ((s.modifyLinks (.direct i) x f).waitAt x).deadlines = (s.waitAt x).deadlines := by
      simp only [State.modifyLinks, waitAt_modifyWait]; split <;> simp_all
    cases q' with
    | direct j => exact h.elim
    | _ => simp only [State.links, hc.kind, hc.positionOf, hr, hw]
  | deadlines =>
    have hr : (s.modifyLinks .deadlines x f).registrationAt x = s.registrationAt x :=
      funext (modifyWait_reads ..).2.2.2
    have hw : ((s.modifyLinks .deadlines x f).waitAt x).queue = (s.waitAt x).queue ∧
        ((s.modifyLinks .deadlines x f).waitAt x).direct = (s.waitAt x).direct := by
      simp only [State.modifyLinks, waitAt_modifyWait]; split <;> simp_all
    cases q' with
    | deadlines => exact h.elim
    | _ => simp only [State.links, hc.kind, hc.positionOf, hr, hw]

/-- `modifyEnds` keeps the links of every thread. -/
theorem links_modifyEnds (s : State) (q : Queue) (f : Ends → Ends) (q' : Queue) (x : Nat) :
    (s.modifyEnds q f).links q' x = s.links q' x :=
  links_congr (by simp only [State.threadAt, (modifyEnds_frame s q f).2.2.1]) q'

/-- `modifyLinks` keeps the ends of every queue. -/
theorem ends_modifyLinks (s : State) (q : Queue) (t : Nat) (f : Links → Links) (q' : Queue) :
    (s.modifyLinks q t f).ends q' = s.ends q' := by
  obtain ⟨-, -, hn, hd, -⟩ := modifyLinks_frame s q t f
  cases q' <;> simp only [State.ends, State.notificationAt, hn, hd]

/-! ## The three writes of `insertAfter` and `unlink` -/

/-- The link of a queue that leads to what follows `p`, or to the first
thread for none, set to `u`. -/
def setNext (s : State) (q : Queue) (p u : Option Nat) : State :=
  match p with
  | some p => s.modifyLinks q p ({ · with next := u })
  | none => s.modifyEnds q ({ · with first := u })

/-- The link of a queue that leads to what precedes `n`, or to the last thread
for none, set to `v`. -/
def setPrev (s : State) (q : Queue) (n v : Option Nat) : State :=
  match n with
  | some n => s.modifyLinks q n ({ · with prev := v })
  | none => s.modifyEnds q ({ · with last := v })

/-- The three writes that `insertAfter` and `unlink` share: the links of the
neighbours `p` and `n` of thread slot `t` in a queue, or the ends of the queue
where there is none, set to `u` and `v`, and the links of `t` set to `w`. -/
def splice (s : State) (q : Queue) (p n u v : Option Nat) (t : Nat) (w : Links) : State :=
  (setPrev (setNext s q p u) q n v).modifyLinks q t fun _ => w

/-- What follows `prev` in a queue: the next thread, or the first one for
none. -/
def follower (s : State) (q : Queue) : Option Nat → Option Nat
  | some p => (s.links q p).next
  | none => (s.ends q).first

/-- `setNext` writes links and ends alone. -/
theorem sameCore_setNext (s : State) (q : Queue) (p u : Option Nat) :
    SameCore s (setNext s q p u) := by
  cases p <;> dsimp only [setNext]
  · exact sameCore_modifyEnds ..
  · exact sameCore_modifyLinks ..

/-- `setPrev` writes links and ends alone. -/
theorem sameCore_setPrev (s : State) (q : Queue) (n v : Option Nat) :
    SameCore s (setPrev s q n v) := by
  cases n <;> dsimp only [setPrev]
  · exact sameCore_modifyEnds ..
  · exact sameCore_modifyLinks ..

/-- `insertAfter` is a `splice` between `prev` and what follows it. -/
theorem insertAfter_eq (s : State) (q : Queue) (prev : Option Nat) (t : Nat) :
    s.insertAfter q prev t = splice s q prev (follower s q prev) (some t) (some t) t
      ⟨prev, follower s q prev⟩ := by
  cases prev <;> rfl

/-- `unlink` is a `splice` that joins the neighbours of the thread. -/
theorem unlink_eq (s : State) (q : Queue) (t : Nat) :
    s.unlink q t = splice s q (s.links q t).prev (s.links q t).next (s.links q t).next
      (s.links q t).prev t .none := rfl

variable {s : State} {q : Queue} {p n u v : Option Nat} {t : Nat} {w : Links}

/-- A transitive relation of states that holds for each of the writes of
`splice` holds for `splice`. -/
theorem splice_rel {R : State → State → Prop} (htr : ∀ {a b c}, R a b → R b c → R a c)
    (he : p = none ∨ n = none → ∀ a f, R a (a.modifyEnds q f))
    (hl : ∀ x, x = t ∨ p = some x ∨ n = some x → ∀ a f, R a (a.modifyLinks q x f)) :
    R s (splice s q p n u v t w) := by
  have h1 : R s (setNext s q p u) := by
    cases p <;> dsimp only [setNext]
    · exact he (Or.inl rfl) ..
    · exact hl _ (Or.inr (Or.inl rfl)) ..
  have h2 : ∀ a, R a (setPrev a q n v) := fun a => by
    cases n <;> dsimp only [setPrev]
    · exact he (Or.inr rfl) ..
    · exact hl _ (Or.inr (Or.inr rfl)) ..
  exact htr (htr h1 (h2 _)) (hl t (Or.inl rfl) ..)

/-- `splice` writes links and ends alone. -/
theorem sameCore_splice : SameCore s (splice s q p n u v t w) :=
  ((sameCore_setNext s q p u).trans (sameCore_setPrev _ q n v)).trans (sameCore_modifyLinks ..)

/-- The ends of the queue after `splice`. -/
theorem splice_ends (hq : q.within s.notifications.length = true) :
    (splice s q p n u v t w).ends q =
      ⟨if p = none then u else (s.ends q).first, if n = none then v else (s.ends q).last⟩ := by
  cases p <;> cases n <;>
    simp [splice, setNext, setPrev, ends_modifyLinks, ends_modifyEnds, hq,
      (sameCore_modifyEnds s q _).notifications, (sameCore_modifyLinks s q _ _).notifications]

/-- The ends of every other queue after `splice`. -/
theorem splice_ends_ne {q' : Queue} (hq : q' ≠ q) :
    (splice s q p n u v t w).ends q' = s.ends q' :=
  splice_rel (R := fun a b => b.ends q' = a.ends q') (fun h g => g.trans h)
    (fun _ a f => by simp [ends_modifyEnds, hq]) fun x _ a f => ends_modifyLinks a q x f q'

/-- The links of the queue after `splice`, whose threads hold their places in
it. -/
theorem splice_links (hp : ∀ x, p = some x → Held s x q) (hn : ∀ x, n = some x → Held s x q)
    (ht : Held s t q) (x : Nat) : (splice s q p n u v t w).links q x =
      if x = t then w
      else ⟨if n = some x then v else (s.links q x).prev,
        if p = some x then u else (s.links q x).next⟩ := by
  have hc := sameCore_setNext s q p u
  have h1 : ∀ y, (setNext s q p u).links q y =
      ⟨(s.links q y).prev, if p = some y then u else (s.links q y).next⟩ := fun y => by
    cases p with
    | none => simp [setNext, links_modifyEnds]
    | some p =>
      simp only [setNext, links_modifyLinks (hp p rfl), Option.some.injEq, eq_comm (a := p)]
      split <;> simp_all
  have h2 : ∀ y, (setPrev (setNext s q p u) q n v).links q y =
      ⟨if n = some y then v else (s.links q y).prev,
        if p = some y then u else (s.links q y).next⟩ := fun y => by
    cases n with
    | none => simp [setPrev, links_modifyEnds, h1]
    | some n =>
      simp only [setPrev, links_modifyLinks (hc.held.2 (hn n rfl)), Option.some.injEq,
        eq_comm (a := n), h1]
      split <;> simp_all
  simp only [splice, links_modifyLinks ((hc.trans (sameCore_setPrev _ q n v)).held.2 ht), h2]

/-- The links in another queue after `splice`, of a thread whose links in the
two have different places if `splice` writes them. -/
theorem splice_links_ne {q' : Queue} {x : Nat}
    (hx : x = t ∨ p = some x ∨ n = some x → Apart s x q q') :
    (splice s q p n u v t w).links q' x = s.links q' x := by
  refine (splice_rel (s := s) (R := fun a b => SameCore s a →
    SameCore s b ∧ b.links q' x = a.links q' x) (fun h g ha => ?_) (fun _ a f ha => ?_)
    (fun y hy a f ha => ?_) (.refl s)).2
  · exact ⟨(g (h ha).1).1, (g (h ha).1).2.trans (h ha).2⟩
  · exact ⟨ha.trans (sameCore_modifyEnds ..), links_modifyEnds ..⟩
  · refine ⟨ha.trans (sameCore_modifyLinks ..), links_modifyLinks_ne f fun e => ?_⟩
    subst e
    exact ha.apart.2 (hx hy)

/-! ## The links that no queue of their thread holds -/

/-- The links that no queue of their thread holds are as they were: the
`queue` and the `direct` links of a thread that does not wait on a notification,
the `deadlines` links of one outside the deadline table, and the registrations
of a thread that does not wait on its wait set and of the sources that are no
notification. -/
structure FreeLinks (s s' : State) : Prop where
  queue : ∀ t, (s.waitAt t).kind ≠ .notification → (s'.waitAt t).queue = (s.waitAt t).queue
  direct : ∀ t, (s.waitAt t).kind ≠ .notification → (s'.waitAt t).direct = (s.waitAt t).direct
  deadlines : ∀ t, .deadlines ∉ s.queuesOf t → (s'.waitAt t).deadlines = (s.waitAt t).deadlines
  registrations : ∀ t p, ((s.waitAt t).kind = .waitSet →
    ∀ r, s.registrationAt t p = some r → r.source.kind ≠ .notification) →
      s'.registrationAt t p = s.registrationAt t p

/-- A state keeps its own links. -/
theorem FreeLinks.refl (s : State) : FreeLinks s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- What two writes of the queues keep, both together keep. -/
theorem FreeLinks.trans {s s' s'' : State} (hc : SameCore s s') (h : FreeLinks s s')
    (g : FreeLinks s' s'') : FreeLinks s s'' := by
  refine ⟨fun t ht => (g.queue t (by rwa [hc.kind])).trans (h.queue t ht),
    fun t ht => (g.direct t (by rwa [hc.kind])).trans (h.direct t ht),
    fun t ht => (g.deadlines t (by rwa [hc.queuesOf])).trans (h.deadlines t ht),
    fun t p hr => ?_⟩
  have h1 := h.registrations t p hr
  exact (g.registrations t p (by rwa [hc.kind, h1])).trans h1

/-- A write of the ends of a queue keeps every link. -/
theorem freeLinks_modifyEnds (s : State) (q : Queue) (f : Ends → Ends) :
    FreeLinks s (s.modifyEnds q f) := by
  have h : (s.modifyEnds q f).threadAt = s.threadAt := by
    funext t; simp only [State.threadAt, (modifyEnds_frame s q f).2.2.1]
  constructor <;> intros <;> simp only [State.waitAt, State.registrationAt, h]

/-- A write of the links of a thread in one of its queues keeps the links that
no queue holds. -/
theorem freeLinks_modifyLinks {s : State} {q : Queue} {t : Nat} (h : q ∈ s.queuesOf t)
    (f : Links → Links) : FreeLinks s (s.modifyLinks q t f) := by
  have hne : ∀ x, x ≠ t → (s.modifyLinks q t f).waitAt x = s.waitAt x ∧
      ∀ p, (s.modifyLinks q t f).registrationAt x p = s.registrationAt x p := fun x hx => by
    simp [State.waitAt, State.registrationAt, threadAt_modifyLinks_ne s q f hx]
  have ht := lt_of_kind (kind_of_mem_queuesOf h)
  suffices hs : ((s.waitAt t).kind ≠ .notification →
        ((s.modifyLinks q t f).waitAt t).queue = (s.waitAt t).queue ∧
        ((s.modifyLinks q t f).waitAt t).direct = (s.waitAt t).direct) ∧
      (.deadlines ∉ s.queuesOf t →
        ((s.modifyLinks q t f).waitAt t).deadlines = (s.waitAt t).deadlines) ∧
      ∀ p, ((s.waitAt t).kind = .waitSet →
        ∀ r, s.registrationAt t p = some r → r.source.kind ≠ .notification) →
          (s.modifyLinks q t f).registrationAt t p = s.registrationAt t p by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x p hx => ?_⟩ <;>
      by_cases e : x = t
    · subst e; exact (hs.1 hx).1
    · rw [(hne x e).1]
    · subst e; exact (hs.1 hx).2
    · rw [(hne x e).1]
    · subst e; exact hs.2.1 hx
    · rw [(hne x e).1]
    · subst e; exact hs.2.2 p hx
    · exact (hne x e).2 p
  cases q with
  | direct i =>
    have hk := (direct_mem_queuesOf.1 h).1
    exact ⟨fun h' => absurd hk h', fun _ => by simp [State.modifyLinks, waitAt_modifyWait, ht],
      fun p _ => (modifyWait_reads ..).2.2.2 p⟩
  | deadlines =>
    exact ⟨fun _ => by simp [State.modifyLinks, waitAt_modifyWait, ht], fun h' => absurd h h',
      fun p _ => (modifyWait_reads ..).2.2.2 p⟩
  | waiters i =>
    by_cases hk : (s.waitAt t).kind = .waitSet
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (positionOf_isSome.2 ((held_of_mem h).2 hk))
      obtain ⟨-, r, hr, hi⟩ := positionOf_some hp
      have he : s.modifyLinks (.waiters i) t f = s.setRegistration t p
          ((s.registrationAt t p).map fun r => { r with links := f r.links }) := by
        simp [State.modifyLinks, hk, hp]
      rw [he]
      refine ⟨fun _ => by simp [setRegistration_reads], fun _ => by simp [setRegistration_reads],
        fun k hx => ?_⟩
      rw [registrationAt_setRegistration]
      split
      · rename_i e
        rw [e.2.1] at hx
        exact absurd (names_iff.1 hi).1 (hx hk r hr)
      · rfl
    · have hn : (s.waitAt t).kind = .notification :=
        (waiters_mem_queuesOf.1 h).elim (·.1) fun h' => absurd h'.1 hk
      refine ⟨fun h' => absurd hn h', fun _ => ?_, fun p _ => ?_⟩
      · simp [State.modifyLinks, hk, waitAt_modifyWait, ht]
      · simp [State.modifyLinks, hk, modifyWait_reads]

/-- `splice` in a queue of its threads keeps the links that no queue holds. -/
theorem freeLinks_splice (h : ∀ x, x = t ∨ p = some x ∨ n = some x → q ∈ s.queuesOf x) :
    FreeLinks s (splice s q p n u v t w) := by
  refine (splice_rel (s := s) (R := fun a b => SameCore s a → SameCore s b ∧ FreeLinks a b)
    (fun h g ha => ?_) (fun _ a f ha => ?_) (fun y hy a f ha => ?_) (.refl s)).2
  · exact ⟨(g (h ha).1).1, .trans (ha.symm.trans (h ha).1) (h ha).2 (g (h ha).1).2⟩
  · exact ⟨ha.trans (sameCore_modifyEnds ..), freeLinks_modifyEnds ..⟩
  · exact ⟨ha.trans (sameCore_modifyLinks ..), freeLinks_modifyLinks (ha.queuesOf y ▸ h y hy) f⟩

/-! ## The keys of the writes -/

/-- A state equals itself outside any keys. -/
theorem sameOutside_refl (keys : List Key) (s : State) : State.SameOutside keys s s := by
  simp [State.SameOutside]

/-- Two writes within the same keys are one within them. -/
theorem sameOutside_trans {keys : List Key} {a b c : State} (h : State.SameOutside keys a b)
    (g : State.SameOutside keys b c) : State.SameOutside keys a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
  exact ⟨g1.trans h1, g2.trans h2, fun t => (g3 t).trans (h3 t), g4.trans h4, g5.trans h5,
    fun i hi => (g6 i hi).trans (h6 i hi), fun t ht => (g7 t ht).trans (h7 t ht),
    fun hd => (g8 hd).trans (h8 hd)⟩

/-- `splice` changes the slot of its thread and the items of its neighbours
alone. -/
theorem sameOutside_splice {keys : List Key} (ht : .thread t ∈ keys) (hp : q.neighbour p ∈ keys)
    (hn : q.neighbour n ∈ keys) : State.SameOutside keys s (splice s q p n u v t w) := by
  refine splice_rel (R := State.SameOutside keys) sameOutside_trans (fun h a f => ?_)
    fun x hx a f => ?_
  · have hk : q.key ∈ keys := by
      rcases h with rfl | rfl
      · exact hp
      · exact hn
    have hc := sameCore_modifyEnds a q f
    have hth := (modifyEnds_frame a q f).2.2.1
    refine ⟨hc.caps, hc.bounds, hc.context, hc.notifications, hc.threads, fun i hi => ?_,
      fun x _ => by simp only [State.threadAt, hth], fun hd => ?_⟩
    · cases q with
      | deadlines => rfl
      | _ j =>
        have hij : i ≠ j := fun e => hi (e ▸ hk)
        simp [State.modifyEnds, notificationAt_modifyNotification, hij]
    · cases q with
      | deadlines => exact absurd hk hd
      | _ j => rfl
  · have hk : Key.thread x ∈ keys := by
      rcases hx with rfl | rfl | rfl
      · exact ht
      · exact hp
      · exact hn
    have hc := sameCore_modifyLinks a q x f
    obtain ⟨-, -, hno, hde, -⟩ := modifyLinks_frame a q x f
    exact ⟨hc.caps, hc.bounds, hc.context, hc.notifications, hc.threads,
      fun i _ => by simp only [State.notificationAt, hno],
      fun y hy => threadAt_modifyLinks_ne a q f fun e => hy (e ▸ hk), fun _ => hde⟩

/-- `insertAfter` changes the slot of its thread and the items of its new
neighbours alone. -/
theorem sameOutside_insertAfter (s : State) (q : Queue) (prev : Option Nat) (t : Nat) :
    State.SameOutside (.thread t :: s.insertKeys q prev) s (s.insertAfter q prev t) := by
  rw [insertAfter_eq]
  refine sameOutside_splice (List.mem_cons_self ..) ?_ ?_ <;>
    cases prev <;> simp [State.insertKeys, follower]

/-- `unlink` changes the slot of its thread and the items of its neighbours
alone. -/
theorem sameOutside_unlink (s : State) (q : Queue) (t : Nat) :
    State.SameOutside (.thread t :: s.unlinkKeys q t) s (s.unlink q t) := by
  rw [unlink_eq]
  refine sameOutside_splice (List.mem_cons_self ..) ?_ ?_ <;> simp [State.unlinkKeys]

/-! ## The writes of the queues -/

/-- `insertAfter` writes links and ends alone. -/
theorem sameCore_insertAfter (s : State) (q : Queue) (prev : Option Nat) (t : Nat) :
    SameCore s (s.insertAfter q prev t) := insertAfter_eq s q prev t ▸ sameCore_splice

/-- `append` writes links and ends alone. -/
theorem sameCore_append (s : State) (q : Queue) (t : Nat) : SameCore s (s.append q t) :=
  sameCore_insertAfter ..

/-- `unlink` writes links and ends alone. -/
theorem sameCore_unlink (s : State) (q : Queue) (t : Nat) : SameCore s (s.unlink q t) :=
  sameCore_splice

/-- `joinDeadlines` writes links and ends alone. -/
theorem sameCore_joinDeadlines (s : State) (t : Nat) (d : UInt64) :
    SameCore s (s.joinDeadlines t d) := by
  unfold State.joinDeadlines
  split
  · exact .refl s
  · exact sameCore_insertAfter ..

/-- A relation of states that every step of a fold gives holds for the fold. -/
theorem foldl_rel {α : Type} {R : State → State → Prop} (hr : ∀ a, R a a)
    (htr : ∀ {a b c}, R a b → R b c → R a c) {f : State → α → State} (hf : ∀ a x, R a (f a x)) :
    ∀ (l : List α) (s : State), R s (l.foldl f s)
  | [], s => hr s
  | x :: l, s => htr (hf s x) (foldl_rel hr htr hf l (f s x))

/-- `leaveQueues` writes links and ends alone. -/
theorem sameCore_leaveQueues (s : State) (t : Nat) : SameCore s (s.leaveQueues t) :=
  foldl_rel .refl .trans (fun a q => sameCore_unlink a q t) _ s

/-! ## The shape of the state -/

/-- The ends of every queue of a well-formed state are thread slots. -/
theorem ends_shaped {s : State} (hw : s.WellFormed) (q : Queue) :
    (s.ends q).shaped s.threadCapacity = true := by
  cases q with
  | deadlines => exact hw.2.2.2.2.2
  | waiters i => exact (Bool.and_eq_true_iff.1 (notification_shape hw i)).1
  | direct i => exact (Bool.and_eq_true_iff.1 (notification_shape hw i)).2

/-- The links of every thread of a well-formed state are thread slots. -/
theorem links_shaped {s : State} (hw : s.WellFormed) (q : Queue) (t : Nat) :
    (s.links q t).shaped s.threadCapacity = true := by
  obtain ⟨-, h1, h2, h3, -, h4⟩ := thread_shape hw t
  cases q with
  | deadlines => exact h3
  | direct i => exact h2
  | waiters i =>
    simp only [State.links]
    split
    · cases hp : s.positionOf t i with
      | none => rfl
      | some p =>
        obtain ⟨-, r, hr, -⟩ := positionOf_some hp
        simpa [hr] using (Bool.and_eq_true_iff.1 (h4 p r hr)).1
    · exact h1

/-- The threads of a queue of a well-formed state are thread slots. -/
theorem queue_lt {s : State} (hw : s.WellFormed) (q : Queue) :
    ∀ t ∈ s.queue q, t < s.threadCapacity := by
  have key : ∀ (n : Nat) (x : Option Nat), x.all (· < s.threadCapacity) = true →
      ∀ t ∈ s.queueFrom q n x, t < s.threadCapacity := by
    intro n
    induction n with
    | zero => intro x _ t ht; cases ht
    | succ n ih =>
      intro x hx t ht
      cases x with
      | none => cases ht
      | some y =>
        rcases List.mem_cons.1 ht with rfl | ht
        · simpa using hx
        · exact ih _ (Bool.and_eq_true_iff.1 (links_shaped hw q y)).2 t ht
  exact key _ _ (Bool.and_eq_true_iff.1 (ends_shaped hw q)).1

/-- A write of the ends of a queue that keeps them thread slots keeps the state
well-formed. -/
theorem wellFormed_modifyEnds {s : State} (hw : s.WellFormed) (q : Queue) {f : Ends → Ends}
    (hf : ∀ e, e.shaped s.threadCapacity = true → (f e).shaped s.threadCapacity = true) :
    (s.modifyEnds q f).WellFormed := by
  have hc := sameCore_modifyEnds s q f
  refine wellFormed_of (by rw [hc.caps]; exact hw.1)
    (by rw [hc.notifications, hc.table]; exact hw.2.1)
    (by rw [hc.threads, hc.threadCapacity]; exact hw.2.2.1) (fun i => ?_) (fun t => ?_) ?_ <;>
    rw [hc.threadCapacity]
  · have hi := fun j => Bool.and_eq_true_iff.1 (notification_shape hw j)
    cases q with
    | deadlines => exact notification_shape hw i
    | waiters j =>
      simp only [State.modifyEnds, notificationAt_modifyNotification]
      split
      · exact Bool.and_eq_true_iff.2 ⟨hf _ (hi j).1, (hi j).2⟩
      · exact notification_shape hw i
    | direct j =>
      simp only [State.modifyEnds, notificationAt_modifyNotification]
      split
      · exact Bool.and_eq_true_iff.2 ⟨(hi j).1, hf _ (hi j).2⟩
      · exact notification_shape hw i
  · rw [show (s.modifyEnds q f).threadAt t = s.threadAt t by
      simp only [State.threadAt, (modifyEnds_frame s q f).2.2.1]]
    exact shaped_threadAt hw t
  · cases q with
    | deadlines => exact hf _ hw.2.2.2.2.2
    | _ j => exact hw.2.2.2.2.2

/-- A write of the links of a thread in a queue that keeps them thread slots
keeps the state well-formed. -/
theorem wellFormed_modifyLinks {s : State} (hw : s.WellFormed) (q : Queue) (t : Nat)
    {f : Links → Links}
    (hf : ∀ l, l.shaped s.threadCapacity = true → (f l).shaped s.threadCapacity = true) :
    (s.modifyLinks q t f).WellFormed := by
  have hc := sameCore_modifyLinks s q t f
  obtain ⟨-, -, hno, hde, -⟩ := modifyLinks_frame s q t f
  refine wellFormed_of (by rw [hc.caps]; exact hw.1)
    (by rw [hc.notifications, hc.table]; exact hw.2.1)
    (by rw [hc.threads, hc.threadCapacity]; exact hw.2.2.1)
    (fun i => by
      rw [hc.threadCapacity, State.notificationAt, hno]; exact notification_shape hw i)
    (fun x => ?_) (by rw [hc.threadCapacity, hde]; exact hw.2.2.2.2.2)
  rw [hc.threadCapacity]
  have wait : ∀ g : WaitRecord → WaitRecord, (∀ w : WaitRecord, (g w).entries = w.entries ∧
      (w.queue.shaped s.threadCapacity = true → (g w).queue.shaped s.threadCapacity = true) ∧
      (w.direct.shaped s.threadCapacity = true → (g w).direct.shaped s.threadCapacity = true) ∧
      (w.deadlines.shaped s.threadCapacity = true →
        (g w).deadlines.shaped s.threadCapacity = true)) →
      ((s.modifyWait t g).threadAt x).shaped s.threadCapacity = true := fun g hg => by
    rw [threadAt_modifyWait]
    split
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := thread_shape hw t
      obtain ⟨g1, g2, g3, g4⟩ := hg (s.waitAt t)
      exact shaped_iff.2 ⟨g1 ▸ h1, g2 h2, g3 h3, g4 h4, h5, h6⟩
    · exact shaped_threadAt hw x
  cases q with
  | deadlines => exact wait _ fun w => ⟨rfl, id, id, hf _⟩
  | direct i => exact wait _ fun w => ⟨rfl, id, hf _, id⟩
  | waiters i =>
    simp only [State.modifyLinks]
    split
    · split
      · rename_i p hp
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := thread_shape hw x
        refine shaped_iff.2 ?_
        simp only [show ((s.setRegistration t p _).threadAt x).wait = s.waitAt x from
          (setRegistration_reads ..).1, (setRegistration_reads ..).2.2.2]
        refine ⟨h1, h2, h3, h4, h5, fun k r hr => ?_⟩
        rw [show ((s.setRegistration t p _).threadAt x).registrations.getD k none =
          (s.setRegistration t p _).registrationAt x k from rfl,
          registrationAt_setRegistration] at hr
        split at hr
        · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
          have := Bool.and_eq_true_iff.1 ((thread_shape hw t).2.2.2.2.2 p r' hr')
          exact Bool.and_eq_true_iff.2 ⟨hf _ this.1, this.2⟩
        · exact h6 k r hr
      · exact shaped_threadAt hw x
    · exact wait _ fun w => ⟨rfl, hf _, id, id⟩

/-- `splice` with thread slots keeps the state well-formed. -/
theorem wellFormed_splice (hw : s.WellFormed) (hu : u.all (· < s.threadCapacity) = true)
    (hv : v.all (· < s.threadCapacity) = true) (hl : w.shaped s.threadCapacity = true) :
    (splice s q p n u v t w).WellFormed := by
  have h1 : (setNext s q p u).WellFormed := by
    cases p with
    | none => exact wellFormed_modifyEnds hw q fun e he =>
        Bool.and_eq_true_iff.2 ⟨hu, (Bool.and_eq_true_iff.1 he).2⟩
    | some p => exact wellFormed_modifyLinks hw q p fun l hl =>
        Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 hl).1, hu⟩
  rw [← (sameCore_setNext s q p u).threadCapacity] at hv hl
  have h2 : (setPrev (setNext s q p u) q n v).WellFormed := by
    cases n with
    | none => exact wellFormed_modifyEnds h1 q fun e he =>
        Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 he).1, hv⟩
    | some n => exact wellFormed_modifyLinks h1 q n fun l hl =>
        Bool.and_eq_true_iff.2 ⟨hv, (Bool.and_eq_true_iff.1 hl).2⟩
  exact wellFormed_modifyLinks h2 q t fun _ _ => by rwa [(sameCore_setPrev _ q n v).threadCapacity]

/-- `unlink` keeps the state well-formed. -/
theorem wellFormed_unlink (hw : s.WellFormed) (q : Queue) (t : Nat) :
    (s.unlink q t).WellFormed := by
  have h := Bool.and_eq_true_iff.1 (links_shaped hw q t)
  exact unlink_eq s q t ▸ wellFormed_splice hw h.2 h.1 rfl

/-- `insertAfter` of a thread slot after a thread slot, or at the front, keeps
the state well-formed. -/
theorem wellFormed_insertAfter (hw : s.WellFormed) (q : Queue) {prev : Option Nat}
    (hp : prev.all (· < s.threadCapacity) = true) (ht : t < s.threadCapacity) :
    (s.insertAfter q prev t).WellFormed := by
  have hf : (follower s q prev).all (· < s.threadCapacity) = true := by
    cases prev with
    | none => exact (Bool.and_eq_true_iff.1 (ends_shaped hw q)).1
    | some p => exact (Bool.and_eq_true_iff.1 (links_shaped hw q p)).2
  exact insertAfter_eq s q prev t ▸ wellFormed_splice hw (by simpa using ht) (by simpa using ht)
    (Bool.and_eq_true_iff.2 ⟨hp, hf⟩)

/-- `append` of a thread slot keeps the state well-formed. -/
theorem wellFormed_append (hw : s.WellFormed) (q : Queue) (ht : t < s.threadCapacity) :
    (s.append q t).WellFormed :=
  wellFormed_insertAfter hw q (Bool.and_eq_true_iff.1 (ends_shaped hw q)).2 ht

/-- `joinDeadlines` of a thread slot keeps the state well-formed. -/
theorem wellFormed_joinDeadlines (hw : s.WellFormed) (ht : t < s.threadCapacity) (d : UInt64) :
    (s.joinDeadlines t d).WellFormed := by
  unfold State.joinDeadlines
  split
  · exact hw
  · refine wellFormed_insertAfter hw _ ?_ ht
    cases h : s.placeOf d with
    | none => rfl
    | some x =>
      simpa using queue_lt hw _ x (List.mem_filter.1 (List.mem_of_getLast? h)).1

/-- `leaveQueues` keeps the state well-formed. -/
theorem wellFormed_leaveQueues (hw : s.WellFormed) (t : Nat) : (s.leaveQueues t).WellFormed :=
  foldl_rel (R := fun a b => a.WellFormed → b.WellFormed) (fun _ => id) (fun h g => g ∘ h)
    (fun _ q h => wellFormed_unlink h q t) _ s hw

end Krepi.Proofs.Waits.WaitCoreLemmas
