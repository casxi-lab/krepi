module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitBeginLemmas
public import Krepi.Proofs.Waits.WaitEndLemmas
public import Krepi.Proofs.Waits.WaitSmallLemmas

/-!
# Waits: the write entries as steps

What a successful call of each write entry does, with the premises that its
composer checks (`State.Step`), on a well-formed state where every functional
invariant holds. A step is of one of three kinds:

- `Quiet e s s'`: no wait begins or ends;
- `Ends s s' t r p gone`: the pending wait of `t` ends, between writes of
  words at most (`signal` writes the word before and after the end);
- `BeginStep` (`Krepi.Proofs.Waits.WaitBeginLemmas`): a wait of `t` begins.

`<entry>_step` says for each entry which kind each of its paths has, with the
slot and the result that it gives and the report of the wait that it ends;
`waitSetAdd_quiet`, `waitSetRemove_quiet` and `deliver_quiet` for the entries
that are quiet steps on every path; and `expireOne_step` for one transaction
of the expiry. `<entry>_holds` says that the entry keeps the state well-formed
and every functional invariant.

`step_cases` is the statement over all entries, with the entries that can make
a step of each kind (`EndsBy`, `BeginsBy`), and `step_word` says that no entry
but `signal` and `wait` changes a word, on any state.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitStepLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitEntryLemmas
open Krepi.Proofs.Waits.WaitSmallLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEndLemmas

variable {s s' s1 s2 : State} {e : WriteEntry} {t x : Nat} {r : Option Results}
  {p : Option EntryRef} {gone : List Nat} {k : WaitKind} {src : Option ObjectRef}
  {es : List EntryRef} {d now : UInt64} {ws ds : List Nat} {c n ep : ObjectRef} {a : Party}
  {o : Option ObjectRef} {w : WaitReturn}

/-! ## A step that neither begins nor ends a wait -/

/-- A step of the entry `e` in which no wait begins or ends: the fields of every
record are as they were, but for the entries, of which `deliver` keeps the
first, and the pause, which `unpause` and `cancel` clear; the results are; the
registrations are, but for those that `wait_set_add` writes and
`wait_set_remove` and `wait_set_wait` clear, of a thread without a wait; and
every queue is. -/
structure Quiet (e : WriteEntry) (s s' : State) : Prop where
  fields : ∀ x, (s'.waitAt x).kind = (s.waitAt x).kind ∧
    (s'.waitAt x).source = (s.waitAt x).source ∧
    (s'.waitAt x).generation = (s.waitAt x).generation ∧
    (s'.waitAt x).deadline = (s.waitAt x).deadline ∧ (s'.waitAt x).form = (s.waitAt x).form ∧
    (s'.waitAt x).queue = (s.waitAt x).queue
  entries : ∀ x, (s'.waitAt x).entries = (s.waitAt x).entries ∨
    e = .deliver ∧ (s'.waitAt x).entries = (s.waitAt x).entries.take 1
  pause : ∀ x, (s'.waitAt x).pause = (s.waitAt x).pause ∨
    (s.waitAt x).kind = .none ∧ (s'.waitAt x).pause = none ∧ ∃ c, c.slot.toNat = x ∧
      (s.cancel c = .ok s' ∨
        ∃ y, (s.waitAt x).pause = some y ∧ s.unpause c y = .ok (s', some c))
  results : ∀ x, (s'.threadAt x).results = (s.threadAt x).results
  sources : ∀ x j,
    (s'.registrationAt x j).map (·.source) = (s.registrationAt x j).map (·.source) ∨
      (s.waitAt x).kind = .none ∧ (e = .waitSetAdd ∧ s.registrationAt x j = none ∨
        e ∈ [WriteEntry.waitSetRemove, .waitSetWait] ∧ s'.registrationAt x j = none)
  queue : s'.queue = s.queue

/-- A write of words alone is a quiet step. -/
theorem quiet_words (h : SameButWords s s') : Quiet e s s' := by
  refine ⟨fun x => ?_, fun x => .inl ?_, fun x => .inl ?_, fun x => ?_, fun x j => .inl ?_,
    h.queue⟩
  all_goals simp only [h.waitAt, h.threadAt, h.registrationAt, and_self]

/-- No change is a quiet step. -/
theorem quiet_refl (e : WriteEntry) (s : State) : Quiet e s s := quiet_words (sameButWords_refl s)

/-- A write of the slot of `t` that changes no queue is a quiet step when it
keeps the results, and the entries, the pause and the registrations but for
the changes of a quiet step. -/
theorem quiet_slot {y : ThreadSlot} (h : SlotStep s s' t y)
    (he : y.wait.entries = (s.waitAt t).entries ∨
      e = .deliver ∧ y.wait.entries = (s.waitAt t).entries.take 1)
    (hp : y.wait.pause = (s.waitAt t).pause ∨
      (s.waitAt t).kind = .none ∧ y.wait.pause = none ∧ ∃ c, c.slot.toNat = t ∧
        (s.cancel c = .ok s' ∨
          ∃ z, (s.waitAt t).pause = some z ∧ s.unpause c z = .ok (s', some c)))
    (hr : y.results = (s.threadAt t).results)
    (hs : ∀ j, (s'.registrationAt t j).map (·.source) = (s.registrationAt t j).map (·.source) ∨
      (s.waitAt t).kind = .none ∧ (e = .waitSetAdd ∧ s.registrationAt t j = none ∨
        e ∈ [WriteEntry.waitSetRemove, .waitSetWait] ∧ s'.registrationAt t j = none)) :
    Quiet e s s' := by
  have hw : s'.waitAt t = y.wait := congrArg ThreadSlot.wait h.slot
  have ho : ∀ x, x ≠ t → s'.waitAt x = s.waitAt x := fun x hx =>
    congrArg ThreadSlot.wait (h.others x hx)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x j => ?_, h.queue⟩
  · obtain ⟨f1, f2, f3, f4, f5, f6, -, -⟩ := h.fields x
    exact ⟨f1, f2, f3, f4, f5, f6⟩
  all_goals by_cases hx : x = t
  · subst hx; rw [hw]; exact he
  · exact .inl (by rw [ho x hx])
  · subst hx; rw [hw]; exact hp
  · exact .inl (by rw [ho x hx])
  · subst hx; rw [h.slot]; exact hr
  · rw [h.others x hx]
  · subst hx; exact hs j
  · exact .inl (by simp only [State.registrationAt, h.others x hx])

/-- In a quiet step no wait ends. -/
theorem quiet_not_ended (h : Quiet e s s') : ¬ Ended s s' x :=
  fun hx => hx.1 ((h.fields x).1.symm.trans hx.2)

/-- In a quiet step no wait begins. -/
theorem quiet_not_begun (h : Quiet e s s') : ¬ Begun s s' x :=
  fun hx => hx.2 ((h.fields x).1.trans hx.1)

/-- A quiet step keeps every pending wait. -/
theorem quiet_keeps (h : Quiet e s s') (hk : (s.waitAt x).kind ≠ .none) : Keeps s s' x := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := h.fields x
  exact ⟨f1, f2, f3, f4, f5, (h.pause x).resolve_right fun hx => hk hx.1,
    fun j => (h.sources x j).resolve_right fun hx => hk hx.1, h.results x⟩

/-- After a quiet step every queue holds the threads that it held, which all
wait. -/
theorem quiet_queue_filter (hw : s.WellFormed) (hs : Settled s) (h : Quiet e s s') (q : Queue) :
    s'.queue q = (s.queue q).filter fun x => (s'.waitAt x).kind != .none := by
  rw [h.queue, List.filter_eq_self.2 fun x hx => ?_]
  rw [(h.fields x).1]
  simpa using kind_of_mem_queuesOf ((chained_of_settled hw hs).member q x hx)

/-! ## A step that ends a wait -/

/-- The end of the pending wait of `t` with the results `r`, the pause `p` and
the registrations of the positions `gone` cleared, between two states that may
differ from those of the end itself in words: every other thread keeps its wait
or none, and every queue is as it was without `t`. -/
structure Ends (s s' : State) (t : Nat) (r : Option Results) (p : Option EntryRef)
    (gone : List Nat) : Prop where
  waits : (s.waitAt t).kind ≠ .none
  unpaused : (s.waitAt t).pause = none
  kind : (s'.waitAt t).kind = .none
  pause : (s'.waitAt t).pause = p
  fields : ∀ x, (s'.waitAt x).source = (s.waitAt x).source ∧
    (s'.waitAt x).entries = (s.waitAt x).entries ∧
    (s'.waitAt x).generation = (s.waitAt x).generation ∧
    (s'.waitAt x).deadline = (s.waitAt x).deadline ∧ (s'.waitAt x).form = (s.waitAt x).form
  keeps : ∀ x, x ≠ t → Keeps s s' x
  links : ∀ x, x ≠ t → (s.waitAt x).kind ≠ .notification →
    (s'.waitAt x).queue = (s.waitAt x).queue
  sources : ∀ j, (s'.registrationAt t j).map (·.source) =
    if j ∈ gone then none else (s.registrationAt t j).map (·.source)
  results : (s'.threadAt t).results = s.writeResults t r
  queue : ∀ q, s'.queue q = (s.queue q).erase t
  filter : ∀ q, s'.queue q = (s.queue q).filter fun x => (s'.waitAt x).kind != .none

/-- An end of a wait between two writes of words. -/
theorem ends_between (hw : s.WellFormed) (hs : Settled s) (g : SameButWords s s1)
    (h : EndStep s1 s2 t r p gone) (g' : SameButWords s2 s') : Ends s s' t r p gone := by
  have hf := endStep_queue_filter (g.wellFormed hw) (settled_of_words g hs) h
  have hk : (s.waitAt t).kind ≠ .none := by rw [← g.waitAt]; exact h.pending
  have hr : s1.writeResults t r = s.writeResults t r := by
    simp only [State.writeResults, g.threadAt, g.bounds]
  refine ⟨hk, Decidable.byContradiction fun hp => hk
    (hs.2.2.2.2.2.2 t (hw.2.2.1 ▸ lt_of_kind hk) hp), ?_, ?_, fun x => ?_, fun x hx =>
    (steps_words g g' x).2.2.1.2 (endStep_keeps h.toEndCore hx), fun x hx => ?_, fun j => ?_, ?_,
    fun q => ?_, fun q => ?_⟩
  · rw [g'.waitAt]; exact h.kind_self
  · rw [g'.waitAt]; exact h.pause_self
  · rw [g'.waitAt, ← g.waitAt]; exact h.fields x
  · rw [g'.waitAt, ← g.waitAt]; exact h.queueLinks x hx
  · rw [g'.registrationAt, ← g.registrationAt]; exact h.kept j
  · rw [g'.threadAt, ← hr]; exact h.written
  · rw [g'.queue, ← g.queue]; exact h.queue q
  · rw [g'.queue, g'.waitAt, ← g.queue]; exact hf q

/-- An `EndStep` as an end of a wait. -/
theorem ends_of_endStep (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone) :
    Ends s s' t r p gone := ends_between hw hs (sameButWords_refl s) h (sameButWords_refl s')

/-- It ends that wait and no other. -/
theorem ends_ended_iff (h : Ends s s' t r p gone) : Ended s s' x ↔ x = t :=
  ⟨fun hx => Decidable.byContradiction fun ht => hx.1 ((h.keeps x ht).1.symm.trans hx.2),
    fun hx => hx ▸ ⟨h.waits, h.kind⟩⟩

/-- It begins none. -/
theorem ends_not_begun (h : Ends s s' t r p gone) : ¬ Begun s s' x := fun hx =>
  (Decidable.em (x = t)).elim (fun ht => h.waits (ht ▸ hx.1))
    fun ht => hx.2 ((h.keeps x ht).1.trans hx.1)

/-- An end that clears no registration is an end with its results. -/
theorem ends_endedWith (h : Ends s s' t r p []) : EndedWith s s' t r := by
  refine ⟨(ends_ended_iff h).2 rfl, fun j => by simpa using h.sources j, h.results.trans ?_⟩
  cases ha : accepted s t <;> cases r
  · rfl
  · exact writeResults_refused ha _
  · rfl
  · exact writeResults_accepted ha _

/-- The end of a wait keeps the state well-formed and every functional
invariant. -/
theorem endStep_holds (hw : s.WellFormed) (hs : s.Holds) (h : EndStep s s' t r p gone) :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨h1, h2⟩ := holds_iff.1 hs
  ⟨h.wellFormed, holds_iff.2 ⟨endStep_settled hw h1 h, endStep_zero hw h1 h h2⟩⟩

/-! ## The thread that an entry takes from a queue -/

/-- The thread slot `u` is the first of the queue `q`, and the entry gives its
live reference. -/
structure Takes (s : State) (q : Queue) (u : Nat) (o : Option ObjectRef) : Prop where
  head : (s.queue q).head? = some u
  mem : q ∈ s.queuesOf u
  given : o = some (s.threadRef u)
  slot : slotOf o = some u
  live : ∀ x ∈ o, isOk (s.resolveThread x) = true

/-- The first thread of the ends of a queue is taken from it. -/
theorem takes_first (hw : s.WellFormed) (hs : Settled s) {q : Queue} {u : Nat}
    (h : (s.ends q).first = some u) : Takes s q u (some (s.threadRef u)) := by
  obtain ⟨h1, h2⟩ := first_of_settled hw hs q
  obtain ⟨h3, h4⟩ := resolve_of_pending hw hs (kind_of_mem_queuesOf (h2 u h))
  refine ⟨h1.symm.trans h, h2 u h, rfl, congrArg some h4, fun x hx => ?_⟩
  obtain rfl := Option.mem_some_iff.1 hx
  rw [h3]; rfl

/-- A queue without a first thread is empty. -/
theorem queue_nil (hw : s.WellFormed) (hs : Settled s) {q : Queue}
    (h : (s.ends q).first = none) : s.queue q = [] :=
  List.head?_eq_none_iff.1 ((first_of_settled hw hs q).1.symm.trans h)

/-! ## The entries of notifications -/

/-- `signal`: the bits are in the word, and the first direct waiter ends with
the whole word, which is 0 then; without a direct waiter the first wait-set
waiter ends with its report, and the word stays; without a waiter no wait ends.
No other word changes, and the invariants hold. -/
theorem signal_step {target : SignalTarget} {bits : UInt64} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.signal target bits = .ok (s', o)) :
    ∃ i, s.resolveSignal target = .ok i ∧ i < s.table.capacity .notification ∧
      (∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word) ∧
      (s'.WellFormed ∧ s'.Holds) ∧
      ((∃ u, Takes s (.direct i) u o ∧ (s'.notificationAt i).word = 0 ∧
          Ends s s' u (some ⟨.success, .bits ((s.notificationAt i).word ||| bits)⟩) none []) ∨
        (∃ u, s.queue (.direct i) = [] ∧ Takes s (.waiters i) u o ∧
          (s.waitAt u).kind = .waitSet ∧
          (s'.notificationAt i).word = (s.notificationAt i).word ||| bits ∧
          Reported s s' u (·.names i) [] ∧
          Ends s s' u (some ⟨.success, .report ((s.addBits i bits).reportOf u [] [])⟩) none []) ∨
        s.queue (.direct i) = [] ∧ s.queue (.waiters i) = [] ∧ o = none ∧
          (s'.notificationAt i).word = (s.notificationAt i).word ||| bits ∧
          Quiet .signal s s') := by
  obtain ⟨i, hr, hi, hb, hc⟩ := signal_ok h
  refine ⟨i, hr, hi, ?_⟩
  have hs0 := (holds_iff.1 hs).1
  have g := addBits_step (s := s) bits (hw.2.1 ▸ hi)
  have hh := fun hd => addBits_holds bits hw hs hi hd
  have hrep := fun u => reports_addBits (s := s) (t := u) (gone := []) (hw.2.1 ▸ hi) hb
  generalize s.addBits i bits = s1 at hc g hh hrep ⊢
  have hw1 := g.same.wellFormed hw
  have hs1 := settled_of_words g.same hs0
  have hk1 : ∀ u q, q ∈ s.queuesOf u → (s1.waitAt u).kind ≠ .none := fun u q hq => by
    rw [g.same.waitAt]; exact kind_of_mem_queuesOf hq
  rw [g.word] at hc
  rcases hc with ⟨u, hd, h', rfl⟩ | ⟨u, hd, hu, rfl, rfl⟩ | ⟨hd, hu, rfl, rfl⟩
  · have tk := takes_first hw hs0 (q := .direct i) hd
    have he := endWait_step hw1 hs1 (hk1 u _ tk.mem)
      (some ⟨.success, .bits ((s.notificationAt i).word ||| bits)⟩) none []
    generalize s1.endWait u _ none [] = s2 at h' he
    subst h'
    have g' := takeWord_step s2 i
    refine ⟨fun j hj => ?_, g'.holds he.wellFormed (endStep_settled hw1 hs1 he)
      (fun j hj hji hd' => ?_) (.inr rfl),
      .inl ⟨u, tk, g'.word, ends_between hw hs0 g.same he g'.same⟩⟩
    · rw [g'.others j hj, he.word, g.others j hj]
    · rw [he.table, g.same.table] at hj
      have h1 := endStep_direct_first hw1 hs1 he hd'
      rw [g.others j hji] at h1
      rw [he.word, g.others j hji]
      exact (holds_iff.1 hs).2 j hj h1
  · have tk := takes_first hw hs0 (q := .waiters i) hu
    have h0 := queue_nil hw hs0 (q := .direct i) hd
    have hk := (waiters_mem_queuesOf.1 tk.mem).resolve_left fun hn => by
      have hm := mem_queue_of_settled hw hs0 (direct_mem_queuesOf.2 hn)
      rw [h0] at hm; cases hm
    have he := endWait_step hw1 hs1 (hk1 u _ tk.mem)
      (some ⟨.success, .report (s1.reportOf u [] [])⟩) none []
    refine ⟨fun j hj => by rw [he.word, g.others j hj], endStep_holds hw1 (hh hd).2 he,
      .inr (.inl ⟨u, h0, tk, hk.1, (he.word i).trans g.word, ?_,
        ends_between hw hs0 g.same he (sameButWords_refl _)⟩)⟩
    exact endStep_reported_words g.same he.toEndCore (sameButWords_refl _) (hrep u)
  · exact ⟨fun j hj => by rw [g.others j hj], hh hd,
      .inr (.inr ⟨queue_nil hw hs0 (q := .direct i) hd, queue_nil hw hs0 (q := .waiters i) hu, rfl,
        g.word, quiet_words g.same⟩)⟩

/-- `wait`: `Timeout` at once without a change; the word at once, which is 0
then; or, on the word 0, the beginning of a direct wait. -/
theorem wait_step {hd : UInt64} (hw : s.WellFormed) (hs : s.Holds) (hr : s.PartyRuns a)
    (h : s.wait a hd d now = .ok (s', w)) :
    ∃ f, s.caps.lookupFor a.process hd .wait = .ok f ∧
      (passed d now = true ∧ s' = s ∧ w = .results (.only .timeout) ∨
        passed d now = false ∧ (s.notificationAt f.object.slot.toNat).word ≠ 0 ∧
          WordStep s s' f.object.slot.toNat 0 ∧
          w = .results ⟨.success, .bits (s.notificationAt f.object.slot.toNat).word⟩ ∨
        passed d now = false ∧ (s.notificationAt f.object.slot.toNat).word = 0 ∧ w = .blocked ∧
          BeginStep s s' a.thread.slot.toNat .notification (some f.object) [f.entry] d
            [f.object.slot.toNat] [f.object.slot.toNat]) := by
  obtain ⟨f, hf, -, -, h | ⟨h1, h2, rfl, h4⟩ | ⟨h1, h2, h3, rfl, h5⟩⟩ := wait_ok h
  · exact ⟨f, hf, .inl h⟩
  · exact ⟨f, hf, .inr (.inl ⟨h1, h2, takeWord_step s _, h4⟩)⟩
  · exact ⟨f, hf, .inr (.inr ⟨h1, h2, h5, blockWait_step hw (holds_iff.1 hs).1
      (isOk_resolveThread.1 hr.1) hr.2.1 hr.2.2.1 h3 hf h2 d⟩)⟩

/-- `sleep`: success at once without a change, or the beginning of a sleep. -/
theorem sleep_step (hw : s.WellFormed) (hs : s.Holds) (hr : s.PartyRuns a)
    (h : s.sleep a d now = .ok (s', w)) :
    d.toNat ≤ now.toNat ∧ s' = s ∧ w = .results (.only .success) ∨
      now.toNat < d.toNat ∧ w = .blocked ∧
        BeginStep s s' a.thread.slot.toNat .sleep none [] d [] [] := by
  obtain h | ⟨h1, h2, rfl, h4⟩ := sleep_ok h
  · exact .inl h
  · exact .inr ⟨h1, h4, startWait_sleep hw (holds_iff.1 hs).1 (isOk_resolveThread.1 hr.1) hr.2.1
      hr.2.2.1 h2 fun h0 => by subst h0; exact absurd h1 (Nat.not_lt_zero _)⟩

/-! ## The entries of wait sets -/

/-- `wait_set_add` is a quiet step. -/
theorem waitSetAdd_quiet {i : UInt64} {y : Source} (hw : s.WellFormed) (hr : s.PartyRuns a)
    (h : s.waitSetAdd a i y = .ok s') : Quiet .waitSetAdd s s' := by
  refine quiet_slot (waitSetAdd_step hw hr h) (.inl rfl) (.inl rfl) rfl fun j => ?_
  obtain ⟨-, hf, -, rfl⟩ := waitSetAdd_ok h
  by_cases hj : j = i.toNat
  · exact .inr ⟨hr.2.1, .inl ⟨rfl, hj ▸ hf⟩⟩
  · exact .inl (by rw [registrationAt_setRegistration, ite_eq_right fun hc => hj hc.2.1])

/-- `wait_set_remove` is a quiet step. -/
theorem waitSetRemove_quiet {i : UInt64} (hw : s.WellFormed) (hr : s.PartyRuns a)
    (h : s.waitSetRemove a i = .ok s') : Quiet .waitSetRemove s s' := by
  refine quiet_slot (waitSetRemove_step hw hr h) (.inl rfl) (.inl rfl) rfl fun j => ?_
  obtain ⟨-, ⟨y, hy⟩, rfl⟩ := waitSetRemove_ok h
  rw [registrationAt_setRegistration]
  by_cases hj : j = i.toNat
  · exact .inr ⟨hr.2.1, .inr ⟨by decide, ite_eq_left ⟨rfl, hj, lt_of_registration hy⟩⟩⟩
  · exact .inl (by rw [ite_eq_right fun hc => hj hc.2.1])

/-- `wait_set_wait`: `Timeout` at once without a change; the report at once,
with the registrations of its removed positions cleared; or, without a position
to report, the beginning of a wait on the wait set. -/
theorem waitSetWait_step {queued : List Bool} (hw : s.WellFormed) (hs : s.Holds)
    (hr : s.PartyRuns a) (h : s.waitSetWait a d queued now = .ok (s', w)) :
    passed d now = true ∧ s' = s ∧ w = .results (.only .timeout) ∨
      passed d now = false ∧ (s.checkSources a queued).isEmpty = false ∧
        w = .results ⟨.success, .report (s.checkSources a queued)⟩ ∧
        s' = s.clearPositions a.thread.slot.toNat (s.checkSources a queued).removed ∧
        Quiet .waitSetWait s s' ∨
      passed d now = false ∧ (s.checkSources a queued).isEmpty = true ∧ w = .blocked ∧
        BeginStep s s' a.thread.slot.toNat .waitSet none [] d
          (s.sourceSlots a.thread.slot.toNat) [] := by
  obtain ⟨-, h | ⟨h1, h2, rfl, h4⟩ | ⟨h1, h2, h3, h4, rfl, h6⟩⟩ := waitSetWait_ok h
  · exact .inl h
  · refine .inr (.inl ⟨h1, h2, h4, rfl, quiet_slot (clearPositions_step _
      (hw.2.2.1 ▸ partyRuns_lt hr) (by rw [hr.2.1]; decide)) (.inl rfl) (.inl rfl) rfl
      fun j => ?_⟩)
    rw [registrationAt_clearPositions]
    by_cases hj : j ∈ (s.checkSources a queued).removed
    · exact .inr ⟨hr.2.1, .inr ⟨by decide, ite_eq_left ⟨rfl, hj⟩⟩⟩
    · exact .inl (by rw [ite_eq_right fun hc => hj hc.2])
  · exact .inr (.inr ⟨h1, h2, h6, blockSources_step hw (holds_iff.1 hs).1 hr h4
      (fun j hj y hy => (h3 j hj y hy).1) d⟩)

/-! ## The entries of the IPC component -/

/-- `begin`: the beginning of a wait of the IPC component. -/
theorem begin_step {i : IpcWait} {y : EntryRef} {z : Option EntryRef} (hw : s.WellFormed)
    (hs : s.Holds) (h : s.begin c i ep y z d now = .ok s') :
    BeginStep s s' c.slot.toNat i.kind (some ep) (y :: z.toList) d [] [] := by
  obtain ⟨h1, h2, h3, -, h4, rfl⟩ := begin_ok h
  exact startWait_ipc hw (holds_iff.1 hs).1 h1 h2 h3 h4 i ep y z d

/-- `deliver` is a quiet step. -/
theorem deliver_quiet (hw : s.WellFormed) (h : s.deliver c = .ok s') : Quiet .deliver s s' := by
  refine quiet_slot (deliver_step hw h) (.inr ⟨rfl, rfl⟩) (.inl rfl) rfl fun j => .inl ?_
  obtain ⟨-, -, rfl⟩ := deliver_ok h
  rw [(modifyWait_reads ..).2.2.2]

/-- `complete`: the end of the wait that is pending with the generation, with
the results, the pause and the removed positions of the outcome; or no
change. -/
theorem complete_step {g : UInt64} {v : Outcome} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.complete c g v = .ok (s', o)) :
    s.resolveThread c = .ok c.slot.toNat ∧
      (s.pending c.slot.toNat g = true ∧ o = (if v.wakes then some c else none) ∧
          EndStep s s' c.slot.toNat (s.resultsOf c.slot.toNat v) v.pause
            (s.removedOf c.slot.toNat v) ∨
        s.pending c.slot.toNat g = false ∧ s' = s ∧ o = none) := by
  obtain ⟨h0, ⟨h1, rfl, h3⟩ | h⟩ := complete_ok h
  · exact ⟨h0, .inl ⟨h1, h3, endWait_step hw (holds_iff.1 hs).1 (pending_iff.1 h1).1 _ _ _⟩⟩
  · exact ⟨h0, .inr h⟩

/-- One transaction of the expiry: the end of the wait of the first thread of
the deadline table, whose deadline has passed. -/
theorem expireOne_step (hw : s.WellFormed) (hs : s.Holds)
    (h : s.expireOne now = some (s', o)) :
    ∃ u, Takes s .deadlines u o ∧ due s now u = true ∧ EndStep s s' u
      (some (.only (if (s.waitAt u).kind = .sleep then .success else .timeout))) none [] := by
  obtain ⟨u, h1, -, h3, h4, -, rfl, rfl⟩ := expireOne_end hw hs h
  exact ⟨u, takes_first hw (holds_iff.1 hs).1 (q := .deadlines) h1, by simp [due, h3, h4],
    endWait_step hw (holds_iff.1 hs).1 h3 _ _ _⟩

/-! ## The entries of sources and of the release -/

/-- A thread that waits on an endpoint at a position waits there in the words of
the properties. -/
theorem waitsAt_of_some {j : Nat} (h : s.waitsOnEndpoint t ep = some j) : WaitsAt s t ep j := by
  obtain ⟨hk, -, y, hy, h1, h2⟩ := WaitEntryLemmas.waitsOnEndpoint_some h
  exact ⟨hk, by simp [hy, h1, h2]⟩

/-- A thread that waits on an endpoint at no position waits at none in the words
of the properties. -/
theorem not_waitsAt (hw : s.WellFormed) (h : s.waitsOnEndpoint t ep = none) :
    ¬ ∃ j, WaitsAt s t ep j := by
  rintro ⟨j, hk, hj⟩
  cases hy : s.registrationAt t j with
  | none => rw [hy] at hj; cases hj
  | some y =>
    rw [hy] at hj
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hj
    exact waitsOnEndpoint_none.1 h hk j
      ((thread_shape hw t).2.2.2.2.1 ▸ (lt_of_registration hy).2) y hy hj

/-- `source_ready`: the end of the wait of the bound thread on its wait set with
the endpoint registered, with the report of its position; or no change. -/
theorem sourceReady_step {b : ObjectRef} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.sourceReady ep b = .ok (s', o)) :
    s.resolveThread b = .ok b.slot.toNat ∧
      ((∃ j, WaitsAt s b.slot.toNat ep j ∧ o = some b ∧
          Reported s s' b.slot.toNat (fun y => y.kind == .endpoint && y.object == ep) [] ∧
          EndStep s s' b.slot.toNat
            (some ⟨.success, .report (s.reportOf b.slot.toNat [j] [])⟩) none []) ∨
        (¬ ∃ j, WaitsAt s b.slot.toNat ep j) ∧ s' = s ∧ o = none) := by
  obtain ⟨h0, ⟨j, h1, rfl, h3⟩ | ⟨h1, h2⟩⟩ := sourceReady_ok h
  · have hw' := waitsAt_of_some h1
    have he := endWait_step hw (holds_iff.1 hs).1 (t := b.slot.toNat) (by rw [hw'.1]; decide)
      (some ⟨.success, .report (s.reportOf b.slot.toNat [j] [])⟩) none []
    exact ⟨h0, .inl ⟨j, hw', h3, endStep_reported he.toEndCore
      (reports_endpoint hs.2.2.2.2.2.1 (resolveThread_ok h0).2.1 h1), he⟩⟩
  · exact ⟨h0, .inr ⟨not_waitsAt hw h1, h2⟩⟩

/-- `drain` of a notification: the end of the wait of the first thread of its
waiter queue, on a wait set with the report of the position of the notification
removed, or direct with `PeerClosed`; or, for an empty queue, no change. -/
theorem drainNotification_step (hw : s.WellFormed) (hs : s.Holds)
    (h : s.drain (.notification n) = .ok (s', o)) :
    s.resolveNotification n = .ok n.slot.toNat ∧
      ((∃ u j, Takes s (.waiters n.slot.toNat) u o ∧ (s.waitAt u).kind = .waitSet ∧
          (s.registrationAt u j).any (·.source.names n.slot.toNat) = true ∧
          Reported s s' u (fun _ => false) [j] ∧
          EndStep s s' u (some ⟨.success, .report (s.reportOf u [] [j])⟩) none [j]) ∨
        (∃ u, Takes s (.waiters n.slot.toNat) u o ∧ (s.waitAt u).kind = .notification ∧
          EndStep s s' u (some (.only .peerClosed)) none []) ∨
        s.queue (.waiters n.slot.toNat) = [] ∧ s' = s ∧ o = none) := by
  have hs0 := (holds_iff.1 hs).1
  obtain ⟨u, j, h1, rfl, rfl⟩ | ⟨u, h1, rfl, rfl⟩ | ⟨h1, h2⟩ := drain_ok h <;>
    obtain ⟨h0, -, ⟨u', j', e1, hf, hk, hp⟩ | ⟨u', e1, hf, hp⟩ | ⟨e1, hf⟩⟩ :=
      drained_notification h1 <;> cases e1
  · have tk := takes_first hw hs0 (q := .waiters n.slot.toNat) hf
    obtain ⟨-, y, hy, hi⟩ := positionOf_some hp
    have he := endWait_step hw hs0 (t := u) (by rw [hk]; decide)
      (some ⟨.success, .report (s.reportOf u [] [j])⟩) none [j]
    exact ⟨h0, .inl ⟨u, j, tk, hk, by simp [hy, hi],
      endStep_reported he.toEndCore (reports_removed s u [j]), he⟩⟩
  · have tk := takes_first hw hs0 (q := .waiters n.slot.toNat) hf
    have hk := ((waiters_mem_queuesOf.1 tk.mem).resolve_right fun hn => by
      have := positionOf_isSome.2 hn.2
      rw [hp hn.1] at this; cases this).1
    exact ⟨h0, .inr (.inl ⟨u, tk, hk, endWait_step hw hs0 (by rw [hk]; decide) _ _ _⟩)⟩
  · exact ⟨h0, .inr (.inr ⟨queue_nil hw hs0 (q := .waiters n.slot.toNat) hf, h2⟩)⟩

/-- `drain` of an endpoint: the end of the wait of its bound thread, live and on
its wait set with the endpoint registered, with the report of its position
removed; or no change. -/
theorem drainEndpoint_step {b : ObjectRef} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.drain (.endpoint ep b) = .ok (s', o)) :
    (∃ j, s.resolveThread b = .ok b.slot.toNat ∧ WaitsAt s b.slot.toNat ep j ∧ o = some b ∧
        Reported s s' b.slot.toNat (fun _ => false) [j] ∧
        EndStep s s' b.slot.toNat
          (some ⟨.success, .report (s.reportOf b.slot.toNat [] [j])⟩) none [j]) ∨
      (isOk (s.resolveThread b) = true → ¬ ∃ j, WaitsAt s b.slot.toNat ep j) ∧ s' = s ∧
        o = none := by
  obtain ⟨u, j, h1, rfl, rfl⟩ | ⟨u, h1, -⟩ | ⟨h1, h2⟩ := drain_ok h <;>
    obtain ⟨j', e1, h0, hj⟩ | ⟨e1, h3⟩ := drained_endpoint h1 <;> cases e1
  · have hw' := waitsAt_of_some hj
    have he := endWait_step hw (holds_iff.1 hs).1 (t := b.slot.toNat) (by rw [hw'.1]; decide)
      (some ⟨.success, .report (s.reportOf b.slot.toNat [] [j])⟩) none [j]
    exact .inl ⟨j, h0, hw', congrArg some (resolveThread_ok h0).2.2,
      endStep_reported he.toEndCore (reports_removed s _ [j]), he⟩
  · refine .inr ⟨fun hb => ?_, h2⟩
    rcases h3 with ⟨-, h3⟩ | h3
    · exact not_waitsAt hw h3
    · rw [h3] at hb; exact absurd hb (by decide)

/-- Clearing a pause, by `unpause` with its entry or by `cancel`, is a quiet
step. -/
theorem clearPause_quiet (hw : s.WellFormed) (hs : s.Holds)
    (hp : (s.waitAt c.slot.toNat).pause ≠ none)
    (h' : s' = s.modifyWait c.slot.toNat ({ · with pause := none }))
    (h : s.cancel c = .ok s' ∨
      ∃ y, (s.waitAt c.slot.toNat).pause = some y ∧ s.unpause c y = .ok (s', some c)) :
    (s'.waitAt c.slot.toNat).pause = none ∧ Quiet e s s' := by
  have ht := lt_of_pause hp
  have g := clearPause_step ht
  rw [← h'] at g
  refine ⟨by rw [State.waitAt, g.slot], quiet_slot g (.inl rfl)
    (.inr ⟨hs.2.2.2.2.2.2.2 _ (hw.2.2.1 ▸ ht) hp, rfl, c, rfl, h⟩) rfl fun j => .inl ?_⟩
  rw [h', (modifyWait_reads ..).2.2.2]

/-- `unpause`: the pause of the thread cleared when it has that entry, or no
change. -/
theorem unpause_step {y : EntryRef} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.unpause c y = .ok (s', o)) :
    s.resolveThread c = .ok c.slot.toNat ∧
      ((s.waitAt c.slot.toNat).pause = some y ∧ o = some c ∧
          (s'.waitAt c.slot.toNat).pause = none ∧ Quiet .unpause s s' ∨
        (s.waitAt c.slot.toNat).pause ≠ some y ∧ s' = s ∧ o = none) := by
  obtain ⟨h0, ⟨h1, h2, rfl⟩ | h1⟩ := unpause_ok h
  · exact ⟨h0, .inl ⟨h1, rfl, clearPause_quiet hw hs (by simp [h1]) h2 (.inr ⟨y, h1, h⟩)⟩⟩
  · exact ⟨h0, .inr h1⟩

/-- `cancel`: the end of the wait of the thread without a result, or its pause
cleared, or no change; the thread has no pause then and no wait but one of the
IPC component. -/
theorem cancel_step (hw : s.WellFormed) (hs : s.Holds) (h : s.cancel c = .ok s') :
    s.resolveThread c = .ok c.slot.toNat ∧ (s'.waitAt c.slot.toNat).pause = none ∧
      (s'.waitAt c.slot.toNat).kind ∈ [WaitKind.none, .call, .receive] ∧
      (((s.waitAt c.slot.toNat).kind = .notification ∨ (s.waitAt c.slot.toNat).kind = .waitSet ∨
          (s.waitAt c.slot.toNat).kind = .sleep) ∧ EndStep s s' c.slot.toNat none none [] ∨
        Quiet .cancel s s') := by
  obtain ⟨h0, ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩⟩ := cancel_ok h
  · have he := endWait_step hw (holds_iff.1 hs).1 (t := c.slot.toNat)
      (by rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> decide) none none []
    exact ⟨h0, he.pause_self, by rw [he.kind_self]; decide, .inl ⟨h1, he⟩⟩
  · obtain ⟨h4, h5⟩ := clearPause_quiet (e := .cancel) hw hs h2 h3 (.inl h)
    exact ⟨h0, h4, by rw [(h5.fields _).1, h1]; decide, .inr h5⟩
  · refine ⟨h0, ?_, by rcases h1 with h1 | h1 | h1 <;> simp [h1], .inr (quiet_refl _ _)⟩
    refine Decidable.byContradiction fun hp => ?_
    have hk := hs.2.2.2.2.2.2.2 _ (resolveThread_ok h0).2.1 hp
    rcases h1 with h1 | h1 | h1
    · exact hp h1.2
    · rw [hk] at h1; cases h1
    · rw [hk] at h1; cases h1

/-! ## The invariants after each entry -/

/-- `signal` keeps the state well-formed and every functional invariant. -/
theorem signal_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .signal s s') :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨_, _, _, h⟩ := h
  have ⟨_, _, _, _, h, _⟩ := signal_step hw hs h
  h

/-- `wait` keeps the state well-formed and every functional invariant. -/
theorem wait_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .wait s s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨a, hd, d, now, w, hr, h⟩ := h
  obtain ⟨f, -, ⟨-, rfl, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩⟩ := wait_step hw hs hr h
  · exact ⟨hw, hs⟩
  · exact h.holds hw (holds_iff.1 hs).1 (fun j hj _ => (holds_iff.1 hs).2 j hj) (.inr rfl)
  · exact beginStep_holds hw hs h

/-- `sleep` keeps the state well-formed and every functional invariant. -/
theorem sleep_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .sleep s s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨a, d, now, w, hr, h⟩ := h
  obtain ⟨-, rfl, -⟩ | ⟨-, -, h⟩ := sleep_step hw hs hr h
  · exact ⟨hw, hs⟩
  · exact beginStep_holds hw hs h

/-- `wait_set_add` keeps the state well-formed and every functional
invariant. -/
theorem waitSetAdd_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .waitSetAdd s s') :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨_, _, _, _, hr, hc, h⟩ := h
  WaitSmallLemmas.waitSetAdd_holds hw hs hr hc h

/-- `wait_set_remove` keeps the state well-formed and every functional
invariant. -/
theorem waitSetRemove_holds (hw : s.WellFormed) (hs : s.Holds)
    (h : State.Step .waitSetRemove s s') : s'.WellFormed ∧ s'.Holds :=
  have ⟨_, _, hr, h⟩ := h
  WaitSmallLemmas.waitSetRemove_holds hw hs hr h

/-- `wait_set_wait` keeps the state well-formed and every functional
invariant. -/
theorem waitSetWait_holds (hw : s.WellFormed) (hs : s.Holds)
    (h : State.Step .waitSetWait s s') : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨a, d, queued, now, w, hr, h⟩ := h
  obtain ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, h⟩ := waitSetWait_step hw hs hr h
  · exact ⟨hw, hs⟩
  · exact clearPositions_holds _ hw hs (partyRuns_lt hr) hr.2.1
  · exact beginStep_holds hw hs h

/-- `begin` keeps the state well-formed and every functional invariant. -/
theorem begin_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .begin s s') :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨_, _, _, _, _, _, _, h⟩ := h
  beginStep_holds hw hs (begin_step hw hs h)

/-- `deliver` keeps the state well-formed and every functional invariant. -/
theorem deliver_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .deliver s s') :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨_, h⟩ := h
  WaitSmallLemmas.deliver_holds hw hs h

/-- `complete` keeps the state well-formed and every functional invariant. -/
theorem complete_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .complete s s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨c, g, v, o, h⟩ := h
  obtain ⟨-, ⟨-, -, h⟩ | ⟨-, rfl, -⟩⟩ := complete_step hw hs h
  · exact endStep_holds hw hs h
  · exact ⟨hw, hs⟩

/-- `source_ready` keeps the state well-formed and every functional
invariant. -/
theorem sourceReady_holds (hw : s.WellFormed) (hs : s.Holds)
    (h : State.Step .sourceReady s s') : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨ep, b, o, h⟩ := h
  obtain ⟨-, ⟨j, -, -, -, h⟩ | ⟨-, rfl, -⟩⟩ := sourceReady_step hw hs h
  · exact endStep_holds hw hs h
  · exact ⟨hw, hs⟩

/-- `drain` keeps the state well-formed and every functional invariant. -/
theorem drain_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .drain s s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨target, o, h⟩ := h
  cases target with
  | notification n =>
    obtain ⟨-, ⟨u, j, -, -, -, -, h⟩ | ⟨u, -, -, h⟩ | ⟨-, rfl, -⟩⟩ :=
      drainNotification_step hw hs h
    · exact endStep_holds hw hs h
    · exact endStep_holds hw hs h
    · exact ⟨hw, hs⟩
  | endpoint ep b =>
    obtain ⟨j, -, -, -, -, h⟩ | ⟨-, rfl, -⟩ := drainEndpoint_step hw hs h
    · exact endStep_holds hw hs h
    · exact ⟨hw, hs⟩

/-- `unpause` keeps the state well-formed and every functional invariant. -/
theorem unpause_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .unpause s s') :
    s'.WellFormed ∧ s'.Holds :=
  have ⟨_, _, _, h⟩ := h
  WaitSmallLemmas.unpause_holds hw hs h

/-- `cancel` keeps the state well-formed and every functional invariant. -/
theorem cancel_holds (hw : s.WellFormed) (hs : s.Holds) (h : State.Step .cancel s s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨c, h⟩ := h
  obtain ⟨-, ⟨h1, rfl⟩ | ⟨-, h2, rfl⟩ | ⟨-, rfl⟩⟩ := cancel_ok h
  · exact endStep_holds hw hs (endWait_step hw (holds_iff.1 hs).1
      (by rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> decide) none none [])
  · exact clearPause_holds hw hs h2
  · exact ⟨hw, hs⟩

/-! ## The steps of every entry -/

/-- A step of the entry `e` that ends the wait of `t`: which entries end a wait;
a wait of the IPC component only `complete`; `cancel` without a result;
registrations are cleared by `complete` and `drain` alone; and a pause is that
of a completion with `Revoked` that names its entry. -/
structure EndsBy (e : WriteEntry) (s s' : State) (t : Nat) (r : Option Results)
    (p : Option EntryRef) (gone : List Nat) : Prop extends Ends s s' t r p gone where
  entry : e ∈ [WriteEntry.signal, .complete, .sourceReady, .drain, .cancel]
  own : e ≠ .complete → (s.waitAt t).kind ≠ .call ∧ (s.waitAt t).kind ≠ .receive
  silent : e = .cancel → r = none
  removed : gone ≠ [] → e ∈ [WriteEntry.complete, .drain]
  paused : ∀ y, p = some y → e = .complete ∧ ∃ c g ps, c.slot.toNat = t ∧
    s.complete c g (.revoked y ps) = .ok (s', none)

/-- A step of the entry `e` in which a wait of `t` begins: which entries begin a
wait, and one of the IPC component only `begin`. -/
structure BeginsBy (e : WriteEntry) (s s' : State) (t : Nat) (k : WaitKind)
    (src : Option ObjectRef) (es : List EntryRef) (d : UInt64) (ws ds : List Nat) : Prop
    extends BeginStep s s' t k src es d ws ds where
  entry : e ∈ [WriteEntry.wait, .sleep, .waitSetWait, .begin]
  own : e ≠ .begin → k ≠ .call ∧ k ≠ .receive

/-- The end of a wait of this component by an entry that sets no pause. -/
theorem endsBy_own (h : Ends s s' t r none gone)
    (he : e ∈ [WriteEntry.signal, .complete, .sourceReady, .drain, .cancel])
    (hk : (s.waitAt t).kind = .notification ∨ (s.waitAt t).kind = .waitSet ∨
      (s.waitAt t).kind = .sleep) (hr : e = .cancel → r = none)
    (hg : gone ≠ [] → e ∈ [WriteEntry.complete, .drain]) : EndsBy e s s' t r none gone :=
  ⟨h, he, fun _ => by rcases hk with hk | hk | hk <;> rw [hk] <;> decide, hr, hg,
    fun _ hy => nomatch hy⟩

/-- A step of any write entry on a well-formed state where the invariants hold is
quiet, or it ends the wait of one thread, or in it a wait of one thread
begins. -/
theorem step_cases (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s') :
    Quiet e s s' ∨ (∃ t r p gone, EndsBy e s s' t r p gone) ∨
      ∃ t k src es d ws ds, BeginsBy e s s' t k src es d ws ds := by
  have hs0 := (holds_iff.1 hs).1
  have en : ∀ {t r p gone}, EndStep s s' t r p gone → Ends s s' t r p gone :=
    ends_of_endStep hw hs0
  cases e with
  | signal =>
    obtain ⟨target, bits, o, h⟩ := h
    obtain ⟨i, -, -, -, -, ⟨u, tk, -, h⟩ | ⟨u, -, -, hk, -, -, h⟩ | ⟨-, -, -, -, h⟩⟩ :=
      signal_step hw hs h
    · exact .inr (.inl ⟨u, _, _, _, endsBy_own h (by decide)
        (.inl (direct_mem_queuesOf.1 tk.mem).1) (nomatch ·) (absurd rfl ·)⟩)
    · exact .inr (.inl ⟨u, _, _, _, endsBy_own h (by decide) (.inr (.inl hk)) (nomatch ·)
        (absurd rfl ·)⟩)
    · exact .inl h
  | wait =>
    obtain ⟨a, hd, d, now, w, hr, h⟩ := h
    obtain ⟨f, -, ⟨-, rfl, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩⟩ := wait_step hw hs hr h
    · exact .inl (quiet_refl _ _)
    · exact .inl (quiet_words h.same)
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, h, by decide, fun _ => by decide⟩)
  | sleep =>
    obtain ⟨a, d, now, w, hr, h⟩ := h
    obtain ⟨-, rfl, -⟩ | ⟨-, -, h⟩ := sleep_step hw hs hr h
    · exact .inl (quiet_refl _ _)
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, h, by decide, fun _ => by decide⟩)
  | waitSetAdd => obtain ⟨a, i, hd, y, hr, -, h⟩ := h; exact .inl (waitSetAdd_quiet hw hr h)
  | waitSetRemove => obtain ⟨a, i, hr, h⟩ := h; exact .inl (waitSetRemove_quiet hw hr h)
  | waitSetWait =>
    obtain ⟨a, d, queued, now, w, hr, h⟩ := h
    obtain ⟨-, rfl, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, h⟩ := waitSetWait_step hw hs hr h
    · exact .inl (quiet_refl _ _)
    · exact .inl h
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, h, by decide, fun _ => by decide⟩)
  | begin =>
    obtain ⟨c, i, ep, y, z, d, now, h⟩ := h
    exact .inr (.inr ⟨_, _, _, _, _, _, _, begin_step hw hs h, by decide, (absurd rfl ·)⟩)
  | deliver => obtain ⟨c, h⟩ := h; exact .inl (deliver_quiet hw h)
  | complete =>
    obtain ⟨c, g, v, o, h⟩ := h
    obtain ⟨-, ⟨-, ho, h'⟩ | ⟨-, rfl, -⟩⟩ := complete_step hw hs h
    · refine .inr (.inl ⟨_, _, _, _, en h', by decide, (absurd rfl ·), (nomatch ·),
        fun _ => by decide, fun y hy => ⟨rfl, c, g, ?_⟩⟩)
      cases v <;> cases hy
      rename_i ps
      subst ho
      exact ⟨ps, rfl, h⟩
    · exact .inl (quiet_refl _ _)
  | sourceReady =>
    obtain ⟨ep, b, o, h⟩ := h
    obtain ⟨-, ⟨j, hj, -, -, h⟩ | ⟨-, rfl, -⟩⟩ := sourceReady_step hw hs h
    · exact .inr (.inl ⟨_, _, _, _, endsBy_own (en h) (by decide) (.inr (.inl hj.1)) (nomatch ·)
        (absurd rfl ·)⟩)
    · exact .inl (quiet_refl _ _)
  | drain =>
    obtain ⟨target, o, h⟩ := h
    cases target with
    | notification n =>
      obtain ⟨-, ⟨u, j, -, hk, -, -, h⟩ | ⟨u, -, hk, h⟩ | ⟨-, rfl, -⟩⟩ :=
        drainNotification_step hw hs h
      · exact .inr (.inl ⟨_, _, _, _, endsBy_own (en h) (by decide) (.inr (.inl hk)) (nomatch ·)
          fun _ => by decide⟩)
      · exact .inr (.inl ⟨_, _, _, _, endsBy_own (en h) (by decide) (.inl hk) (nomatch ·)
          fun _ => by decide⟩)
      · exact .inl (quiet_refl _ _)
    | endpoint ep b =>
      obtain ⟨j, -, hj, -, -, h⟩ | ⟨-, rfl, -⟩ := drainEndpoint_step hw hs h
      · exact .inr (.inl ⟨_, _, _, _, endsBy_own (en h) (by decide) (.inr (.inl hj.1))
          (nomatch ·) fun _ => by decide⟩)
      · exact .inl (quiet_refl _ _)
  | unpause =>
    obtain ⟨c, y, o, h⟩ := h
    obtain ⟨-, ⟨-, -, -, h⟩ | ⟨-, rfl, -⟩⟩ := unpause_step hw hs h
    · exact .inl h
    · exact .inl (quiet_refl _ _)
  | cancel =>
    obtain ⟨c, h⟩ := h
    obtain ⟨-, -, -, ⟨hk, h⟩ | h⟩ := cancel_step hw hs h
    · exact .inr (.inl ⟨_, _, _, _, endsBy_own (en h) (by decide) hk (fun _ => rfl)
        (absurd rfl ·)⟩)
    · exact .inl h

/-! ## The words, on any state -/

/-- `blockWait` differs from the state in which the wait has begun in links and
ends of queues alone, on any state. -/
theorem blockWait_core (s : State) (t : Nat) (f : Found) (d : UInt64) :
    SameCore (opened s t .notification (some f.object) [f.entry] d) (s.blockWait t f d) :=
  ((startWait_core ..).trans (sameCore_append ..)).trans (sameCore_append ..)

/-- `blockSources` differs from the state in which the wait has begun in links
and ends of queues alone, on any state. -/
theorem blockSources_core (s : State) (t : Nat) (d : UInt64) :
    SameCore (opened s t .waitSet none [] d) (s.blockSources t d) := by
  have key : ∀ (l : List Nat) (b : State),
      SameCore b (l.foldl (fun b i => b.append (.waiters i) t) b) := fun l => by
    induction l with
    | nil => exact .refl
    | cons i l ih => exact fun b => (sameCore_append b _ t).trans (ih _)
  exact (startWait_core ..).trans (key _ _)

/-- No entry but `signal` and `wait` changes a word, on any state. -/
theorem step_word (h : State.Step e s s') (h1 : e ≠ .signal) (h2 : e ≠ .wait) (i : Nat) :
    (s'.notificationAt i).word = (s.notificationAt i).word := by
  have hn : ∀ {b : State}, b.notifications = s.notifications →
      (b.notificationAt i).word = (s.notificationAt i).word := fun hb => by
    simp only [State.notificationAt, hb]
  have ho : ∀ t k src es d, ((opened s t k src es d).notificationAt i).word =
      (s.notificationAt i).word := fun t _ _ _ _ => hn (modifyWait_frame s t _).2.2.1
  have hm := fun t f => hn (modifyWait_frame s t f).2.2.1
  cases e with
  | signal => exact absurd rfl h1
  | wait => exact absurd rfl h2
  | sleep =>
    obtain ⟨a, d, now, w, -, h⟩ := h
    obtain ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ := sleep_ok h
    · rfl
    · exact ((startWait_core ..).word i).trans (ho ..)
  | waitSetAdd =>
    obtain ⟨a, k, hd, y, -, -, h⟩ := h
    obtain ⟨-, -, -, rfl⟩ := waitSetAdd_ok h
    exact hn (setRegistration_frame ..).2.2.1
  | waitSetRemove =>
    obtain ⟨a, k, -, h⟩ := h
    obtain ⟨-, -, rfl⟩ := waitSetRemove_ok h
    exact hn (setRegistration_frame ..).2.2.1
  | waitSetWait =>
    obtain ⟨a, d, queued, now, w, -, h⟩ := h
    obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, rfl, -⟩⟩ := waitSetWait_ok h
    · rfl
    · exact hn (clearPositions_reads _ _ rfl).1.2.2.1
    · exact ((blockSources_core ..).word i).trans (ho ..)
  | begin =>
    obtain ⟨c, k, ep, y, z, d, now, h⟩ := h
    obtain ⟨-, -, -, -, -, rfl⟩ := begin_ok h
    exact ((startWait_core ..).word i).trans (ho ..)
  | deliver =>
    obtain ⟨c, h⟩ := h
    obtain ⟨-, -, rfl⟩ := deliver_ok h
    exact hm ..
  | complete =>
    obtain ⟨c, g, v, o, h⟩ := h
    obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := complete_ok h
    · exact endWait_word ..
    · rfl
  | sourceReady =>
    obtain ⟨ep, b, o, h⟩ := h
    obtain ⟨-, ⟨j, -, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := sourceReady_ok h
    · exact endWait_word ..
    · rfl
  | drain =>
    obtain ⟨target, o, h⟩ := h
    obtain ⟨u, j, -, rfl, -⟩ | ⟨u, -, rfl, -⟩ | ⟨-, rfl, -⟩ := drain_ok h
    · exact endWait_word ..
    · exact endWait_word ..
    · rfl
  | unpause =>
    obtain ⟨c, y, o, h⟩ := h
    obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := unpause_ok h
    · exact hm ..
    · rfl
  | cancel =>
    obtain ⟨c, h⟩ := h
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := cancel_ok h
    · exact endWait_word ..
    · exact hm ..
    · rfl

end Krepi.Proofs.Waits.WaitStepLemmas
