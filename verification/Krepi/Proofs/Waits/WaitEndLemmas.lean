module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitQueueLemmas

/-!
# Waits: the end of a wait

The effect of `State.endWait` as one step, so that no caller unfolds it.

- `EndCore s s' t r p gone` is its effect but for the links of the queues: the
  wait of `t` was pending and has ended with the pause `p`, the results `r`
  written and the registrations of `gone` cleared, and every other thread and
  every word is as it was. It holds on every state (`endWait_core`).
- `EndStep s s' t r p gone` adds the links and the queues: every queue is
  linked without `t`, and `t` keeps no link in the queues of this component.
  It holds on a well-formed settled state (`endWait_step`), and it keeps the
  state well-formed (`endStep_wellFormed`), settled (`endStep_settled`) and
  without a direct waiter beside a word that is not 0 (`endStep_zero`).

From `EndCore` follow the ends of the properties: `Ended` for `t` alone
(`endStep_ended_iff`), `Keeps` for every other thread (`endStep_keeps`), and
`EndedWith` and `Reported` for `t` (`endStep_endedWith`, `endStep_reported`),
the latter with the report of `State.reportOf` (`reportOf_reports` and its
cases `reports_removed`, `reports_endpoint` and `reports_addBits`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitEndLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas

variable {s s' s1 s2 : State} {t x : Nat} {r : Option Results} {p : Option EntryRef}
  {gone : List Nat}

/-! ## Leaving the queues -/

/-- The effect of `unlink` of `t` in each queue of a list of queues that hold
it. -/
theorem unlinks : ∀ (l : List Queue) (s : State), s' = l.foldl (fun s q => s.unlink q t) s →
    Chained s → l.Nodup → (∀ q ∈ l, t ∈ s.queue q) →
    SameCore s s' ∧ FreeLinks s s' ∧ Chained s' ∧
      (∀ q ∈ l, s'.queue q = (s.queue q).erase t ∧ s'.links q t = .none) ∧
      (∀ q, q ∉ l → s'.queue q = s.queue q) ∧
      ∀ q x, q ∉ l → q ∈ s.queuesOf x → s'.links q x = s.links q x
  | [], s, e, h, _, _ => by
    subst e
    exact ⟨.refl _, .refl _, h, fun _ hq => absurd hq List.not_mem_nil, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | q :: l, s, e, h, hn, hm => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨h1, h2⟩ := h.unlink (hm q (List.mem_cons_self ..))
    have hne : ∀ q' ∈ l, q' ≠ q := fun q' hq' e => hq (e ▸ hq')
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := unlinks l _ e h1.chained hn fun q' hq' => by
      rw [h1.others q' (hne q' hq')]; exact hm q' (List.mem_cons_of_mem _ hq')
    have hqt := h.member q t (hm q (List.mem_cons_self ..))
    refine ⟨h1.core.trans g1, h1.free.trans h1.core g2, g3, fun q' hq' => ?_, fun q' hq' => ?_,
      fun q' x hq' hx => ?_⟩
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · rw [g5 q' hq, h1.queue, g6 q' t hq (h1.core.queuesOf t ▸ hqt), h2]; exact ⟨rfl, rfl⟩
      · rw [← h1.others q' (hne q' hq')]; exact g4 q' hq'
    · have ⟨e1, e2⟩ := not_or.1 fun h => hq' (List.mem_cons.2 h)
      rw [g5 q' e2, h1.others q' e1]
    · have ⟨e1, e2⟩ := not_or.1 fun h => hq' (List.mem_cons.2 h)
      rw [g6 q' x e2 (h1.core.queuesOf x ▸ hx), h1.links q' x e1 hx]

/-- `leaveQueues` of a thread of a settled state: every queue is the chain
without the thread, which keeps no links in its queues. -/
theorem leaveQueues_effect (hw : s.WellFormed) (hs : Settled s) :
    SameCore s (s.leaveQueues t) ∧ FreeLinks s (s.leaveQueues t) ∧ Chained (s.leaveQueues t) ∧
      (∀ q, Chain (s.leaveQueues t) q ((s.queue q).erase t) ∧
        (s.leaveQueues t).queue q = (s.queue q).erase t) ∧
      ∀ q ∈ s.queuesOf t, (s.leaveQueues t).links q t = .none := by
  have hc := chained_of_settled hw hs
  have hn : (s.queuesOf t).Nodup := queuesOf_nodup fun hk =>
    (hs.2.2.2.2.2.1 t (hw.2.2.1 ▸ lt_of_kind (by rw [hk]; simp))).2 hk
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := unlinks (s.queuesOf t) s rfl hc hn fun q =>
    mem_queue_of_settled hw hs
  have hq : ∀ q, (s.leaveQueues t).queue q = (s.queue q).erase t := fun q => by
    by_cases h : q ∈ s.queuesOf t
    · exact (g4 q h).1
    · rw [List.erase_of_not_mem fun ht => h (hc.member q t ht)]; exact g5 q h
  exact ⟨g1, g2, g3, fun q => ⟨hq q ▸ g3.chain q, hq q⟩, fun q hq => (g4 q hq).2⟩

/-- A thread that has left its queues keeps no link but, when it waits on no
notification, those of its `queue` field, which are another component's. -/
theorem leaveQueues_own (hw : s.WellFormed) (hs : Settled s) (ht : t < s.threadCapacity) :
    ((s.leaveQueues t).waitAt t).queue =
        (if (s.waitAt t).kind = .notification then .none else (s.waitAt t).queue) ∧
      ((s.leaveQueues t).waitAt t).direct = .none ∧
      ((s.leaveQueues t).waitAt t).deadlines = .none ∧
      ∀ k, (s.leaveQueues t).registrationAt t k =
        (s.registrationAt t k).map ({ · with links := .none }) := by
  obtain ⟨g1, g2, -, -, g5⟩ := leaveQueues_effect hw hs (t := t)
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · split
    · rename_i h
      have := g5 (.waiters _) (waiters_mem_queuesOf.2 (.inl ⟨h, rfl⟩))
      simpa [State.links, g1.kind, h] using this
    · rename_i h; exact g2.queue t h
  · by_cases h : (s.waitAt t).kind = .notification
    · exact g5 (.direct _) (direct_mem_queuesOf.2 ⟨h, rfl⟩)
    · rw [g2.direct t h]; exact hs.2.1.2 t ht h
  · by_cases h : Queue.deadlines ∈ s.queuesOf t
    · exact g5 _ h
    · rw [g2.deadlines t h]; exact hs.2.2.1.2.2 t ht h
  · have h1 := g1.sources t k
    cases hr : s.registrationAt t k with
    | none => rw [hr] at h1; simpa using h1
    | some a =>
      have hk : k < WAIT_SET_SOURCES :=
        (thread_shape hw t).2.2.2.2.1 ▸ (lt_of_registration hr).2
      rw [hr, Option.map_some] at h1
      obtain ⟨a', h2, h3⟩ := Option.map_eq_some_iff.1 h1
      have h4 : a'.links = .none := by
        by_cases h : (s.waitAt t).kind = .waitSet ∧ a.source.kind = .notification
        · have hm : a.source.object.slot.toNat ∈ s.sourceSlots t :=
            mem_sourceSlots.2 ⟨k, a, hk, hr, names_iff.2 ⟨h.2, rfl⟩⟩
          rw [← links_of_registration (i := a.source.object.slot.toNat) (by rw [g1.kind, h.1])
            (by rw [g1.sourceSlots]; exact (hs.2.2.2.2.2.1 t ht).2 h.1) h2 hk
            (by rw [h3]; exact names_iff.2 ⟨h.2, rfl⟩)]
          exact g5 _ (waiters_mem_queuesOf.2 (.inr ⟨h.1, hm⟩))
        · have h5 := g2.registrations t k fun hk' b hb => by
            rw [hr, Option.some.injEq] at hb; subst hb; exact fun hn => h ⟨hk', hn⟩
          rw [h2, hr, Option.some.injEq] at h5
          subst h5
          have h6 := hs.2.2.2.1 t ht k hk
          simp only [hr, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h6
          exact h6.1.resolve_right h
      rw [h2, Option.map_some, ← h3, ← h4]

/-! ## The other writes -/

/-- `clearPositions` clears the registrations of its positions alone. -/
theorem clearPositions_reads : ∀ (gone : List Nat) (s : State), s' = s.clearPositions t gone →
    (s'.caps = s.caps ∧ s'.bounds = s.bounds ∧ s'.notifications = s.notifications ∧
      s'.deadlines = s.deadlines ∧ s'.threads.length = s.threads.length) ∧
    ∀ x, (x ≠ t → s'.threadAt x = s.threadAt x) ∧ s'.waitAt x = s.waitAt x ∧
      (s'.threadAt x).context = (s.threadAt x).context ∧
      (s'.threadAt x).results = (s.threadAt x).results ∧
      (s'.threadAt x).registrations.length = (s.threadAt x).registrations.length ∧
      ∀ k, s'.registrationAt x k = if x = t ∧ k ∈ gone then none else s.registrationAt x k
  | [], s, e => by
    subst e
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun x => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, fun k => by simp⟩⟩
  | p :: gone, s, e => by
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a⟩ :=
      clearPositions_reads gone (s.setRegistration t p none) e
    obtain ⟨b1, b2, b3, b4, b5⟩ := setRegistration_frame s t p none
    refine ⟨⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩, fun x => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := a x
    obtain ⟨d1, d2, d3, d4⟩ := setRegistration_reads s t p none x
    refine ⟨fun hx => (c1 hx).trans (threadAt_modifyThread_ne s _ hx), c2.trans d1, c3.trans d2,
      c4.trans d3, c5.trans d4, fun k => ?_⟩
    rw [c6 k, registrationAt_setRegistration]
    by_cases hx : x = t
    · subst hx
      by_cases hp : k = p
      · subst hp
        cases hr : s.registrationAt x k with
        | none => simp
        | some r => simp [lt_of_registration hr]
      · simp [hp]
    · simp [hx]

/-- What the writes of `endWait` after `leaveQueues` keep and write. -/
theorem endWait_reads (h1 : s1 = s.leaveQueues t) (h' : s' = s.endWait t r p gone) :
    (s'.caps = s1.caps ∧ s'.bounds = s1.bounds ∧ s'.notifications = s1.notifications ∧
      s'.deadlines = s1.deadlines ∧ s'.threads.length = s1.threads.length) ∧
    (∀ x, x ≠ t → s'.threadAt x = s1.threadAt x) ∧
    (∀ x, (s'.threadAt x).context = (s1.threadAt x).context ∧
      (s'.threadAt x).registrations.length = (s1.threadAt x).registrations.length ∧
      ∀ k, s'.registrationAt x k = if x = t ∧ k ∈ gone then none else s1.registrationAt x k) ∧
    (t < s1.threads.length → s'.waitAt t = { s1.waitAt t with kind := .none, pause := p } ∧
      (s'.threadAt t).results = s.writeResults t r) := by
  subst h1
  obtain ⟨c, hc⟩ : ∃ c, c = (s.leaveQueues t).clearPositions t gone := ⟨_, rfl⟩
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a⟩ := clearPositions_reads gone (s.leaveQueues t) hc
  have e : s' = c.modifyThread t fun x =>
      { x with wait := { x.wait with kind := .none, pause := p },
               results := s.writeResults t r } := by rw [hc]; exact h'
  have hf : s'.caps = c.caps ∧ s'.bounds = c.bounds ∧ s'.notifications = c.notifications ∧
      s'.deadlines = c.deadlines ∧ s'.threads.length = c.threads.length := by
    rw [e]; exact modifyThread_frame c t _
  obtain ⟨b1, b2, b3, b4, b5⟩ := hf
  have hs : ∀ x, s'.threadAt x = if x = t ∧ t < c.threads.length then
      { c.threadAt t with
        wait := { (c.threadAt t).wait with kind := .none, pause := p },
        results := s.writeResults t r } else c.threadAt x := fun x => by
    rw [e]; exact threadAt_modifyThread c t _ x
  have h0 : ∀ x, (s'.threadAt x).context = (c.threadAt x).context ∧
      (s'.threadAt x).registrations = (c.threadAt x).registrations := fun x => by
    rw [hs x]
    split
    · rename_i h; rw [h.1]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, fun x hx => ?_,
    fun x => ⟨(h0 x).1.trans (a x).2.2.1, ?_, fun k => ?_⟩, fun ht => ?_⟩
  · rw [hs x, ite_eq_right fun h : x = t ∧ _ => hx h.1]; exact (a x).1 hx
  · rw [(h0 x).2]; exact (a x).2.2.2.2.1
  · exact (congrArg (fun l => l.getD k none) (h0 x).2).trans ((a x).2.2.2.2.2 k)
  · have ht' : t = t ∧ t < c.threads.length := ⟨rfl, by rw [a5]; exact ht⟩
    have e := hs t
    rw [ite_eq_left ht'] at e
    rw [← (a t).2.1]
    have e1 := congrArg ThreadSlot.wait e
    exact ⟨e1, congrArg ThreadSlot.results e⟩

/-- `endWait` changes no word, on any state. -/
theorem endWait_word (s : State) (t : Nat) (r : Option Results) (p : Option EntryRef)
    (gone : List Nat) (i : Nat) :
    ((s.endWait t r p gone).notificationAt i).word = (s.notificationAt i).word :=
  (congrArg (fun l => (l.getD i .cleared).word) (endWait_reads (s := s) (t := t) (r := r) (p := p)
    (gone := gone) rfl rfl).1.2.2.1).trans
    ((sameCore_leaveQueues s t).word i)

/-! ## The step but for the links -/

/-- The end of the pending wait of `t`, but for the links of the queues: its
record with the kind none and the pause `p`, its results `r` written, its
registrations of the positions `gone` cleared, and everything else as it
was. -/
structure EndCore (s s' : State) (t : Nat) (r : Option Results) (p : Option EntryRef)
    (gone : List Nat) : Prop where
  pending : (s.waitAt t).kind ≠ .none
  caps : s'.caps = s.caps
  bounds : s'.bounds = s.bounds
  notifications : s'.notifications.length = s.notifications.length
  threads : s'.threads.length = s.threads.length
  word : ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word
  context : ∀ x, (s'.threadAt x).context = (s.threadAt x).context
  positions : ∀ x, (s'.threadAt x).registrations.length = (s.threadAt x).registrations.length
  record : ∀ x, x ≠ t → bare (s'.waitAt x) = bare (s.waitAt x)
  sources : ∀ x, x ≠ t → ∀ k,
    (s'.registrationAt x k).map (·.source) = (s.registrationAt x k).map (·.source)
  results : ∀ x, x ≠ t → (s'.threadAt x).results = (s.threadAt x).results
  ended : bare (s'.waitAt t) = { bare (s.waitAt t) with kind := .none, pause := p }
  kept : ∀ k, (s'.registrationAt t k).map (·.source) =
    if k ∈ gone then none else (s.registrationAt t k).map (·.source)
  written : (s'.threadAt t).results = s.writeResults t r

/-- `endWait` of a pending wait, on any state. -/
theorem endWait_core (hk : (s.waitAt t).kind ≠ .none) (r : Option Results)
    (p : Option EntryRef) (gone : List Nat) : EndCore s (s.endWait t r p gone) t r p gone := by
  have g := sameCore_leaveQueues s t
  obtain ⟨⟨a1, a2, a3, -, a5⟩, b, c, d⟩ :=
    endWait_reads (s := s) (t := t) (r := r) (p := p) (gone := gone) rfl rfl
  obtain ⟨d1, d2⟩ := d (g.threads.symm ▸ lt_of_kind hk)
  refine ⟨hk, a1.trans g.caps, a2.trans g.bounds, (congrArg List.length a3).trans g.notifications,
    a5.trans g.threads, endWait_word s t r p gone, fun x => (c x).1.trans (g.context x),
    fun x => (c x).2.1.trans (g.positions x), fun x hx => ?_, fun x hx k => ?_, fun x hx => ?_,
    ?_, fun k => ?_, d2⟩
  · have e := congrArg (fun y => bare y.wait) (b x hx)
    exact e.trans (g.record x)
  · rw [(c x).2.2 k, ite_eq_right fun h : x = t ∧ _ => hx h.1]; exact g.sources x k
  · rw [b x hx]; exact g.results x
  · rw [d1]
    exact congrArg (fun w : WaitRecord => { w with kind := .none, pause := p }) (g.record t)
  · rw [(c t).2.2 k]
    by_cases h : k ∈ gone
    · simp [h]
    · simp [h, g.sources t k]

namespace EndCore

/-- The kind of every other thread is equal. -/
theorem kind (h : EndCore s s' t r p gone) (hx : x ≠ t) :
    (s'.waitAt x).kind = (s.waitAt x).kind :=
  have e := congrArg WaitRecord.kind (h.record x hx); e

/-- The pause of every other thread is equal. -/
theorem pause (h : EndCore s s' t r p gone) (hx : x ≠ t) :
    (s'.waitAt x).pause = (s.waitAt x).pause :=
  have e := congrArg WaitRecord.pause (h.record x hx); e

/-- The thread waits no more. -/
theorem kind_self (h : EndCore s s' t r p gone) : (s'.waitAt t).kind = .none :=
  have e := congrArg WaitRecord.kind h.ended; e

/-- The pause of the thread is that of the end. -/
theorem pause_self (h : EndCore s s' t r p gone) : (s'.waitAt t).pause = p :=
  have e := congrArg WaitRecord.pause h.ended; e

/-- The source, the entries, the generation, the deadline and the form of every
record are equal, those of the thread among them. -/
theorem fields (h : EndCore s s' t r p gone) (x : Nat) :
    (s'.waitAt x).source = (s.waitAt x).source ∧ (s'.waitAt x).entries = (s.waitAt x).entries ∧
      (s'.waitAt x).generation = (s.waitAt x).generation ∧
      (s'.waitAt x).deadline = (s.waitAt x).deadline ∧
      (s'.waitAt x).form = (s.waitAt x).form := by
  have e : ∃ k q, bare (s'.waitAt x) = { bare (s.waitAt x) with kind := k, pause := q } := by
    by_cases hx : x = t
    · subst hx; exact ⟨_, _, h.ended⟩
    · exact ⟨(s.waitAt x).kind, (s.waitAt x).pause, h.record x hx⟩
  obtain ⟨k, q, e⟩ := e
  have e1 := congrArg WaitRecord.source e
  have e2 := congrArg WaitRecord.entries e
  have e3 := congrArg WaitRecord.generation e
  have e4 := congrArg WaitRecord.deadline e
  have e5 := congrArg WaitRecord.form e
  exact ⟨e1, e2, e3, e4, e5⟩

/-- The thread has a slot. -/
theorem lt (h : EndCore s s' t r p gone) : t < s.threads.length := lt_of_kind h.pending

/-- The object table is equal. -/
theorem table (h : EndCore s s' t r p gone) : s'.table = s.table := congrArg (·.objects) h.caps

/-- The thread capacity is equal. -/
theorem threadCapacity (h : EndCore s s' t r p gone) : s'.threadCapacity = s.threadCapacity := by
  simp only [State.threadCapacity, h.table]

/-- The reference of every thread slot is equal. -/
theorem threadRef (h : EndCore s s' t r p gone) : s'.threadRef = s.threadRef := by
  funext x; simp only [State.threadRef, h.table]

/-- Every thread reference resolves as before. -/
theorem resolveThread (h : EndCore s s' t r p gone) : s'.resolveThread = s.resolveThread := by
  funext a; simp only [State.resolveThread, h.table]

/-- A source is that of its capability as before. -/
theorem sourceNamed (h : EndCore s s' t r p gone) : s'.sourceNamed = s.sourceNamed := by
  funext a; simp only [State.sourceNamed, h.caps]

/-- Every saved context is accepted as before. -/
theorem accepted (h : EndCore s s' t r p gone) (x : Nat) :
    SpecProperties.Waits.accepted s' x = SpecProperties.Waits.accepted s x := by
  simp only [SpecProperties.Waits.accepted, h.context, h.bounds]

/-- The queues of every other thread are equal. -/
theorem queuesOf (h : EndCore s s' t r p gone) (hx : x ≠ t) : s'.queuesOf x = s.queuesOf x :=
  queuesOf_congr (h.kind hx) (h.fields x).1 (h.fields x).2.2.2.1 (h.sources x hx)

/-- The thread has no queue. -/
theorem queuesOf_self (h : EndCore s s' t r p gone) : s'.queuesOf t = [] :=
  queuesOf_of_none h.kind_self

end EndCore

/-! ## The step -/

/-- The whole effect of the end of the pending wait of `t`: `EndCore`; the
links that no queue of their thread holds as they were; `t` without links in
its record, but for those of its `queue` field when it waits on no
notification, and in its registrations; and every queue linked without
`t`. -/
structure EndStep (s s' : State) (t : Nat) (r : Option Results) (p : Option EntryRef)
    (gone : List Nat) : Prop extends EndCore s s' t r p gone where
  queueLinks : ∀ x, x ≠ t → (s.waitAt x).kind ≠ .notification →
    (s'.waitAt x).queue = (s.waitAt x).queue
  directLinks : ∀ x, x ≠ t → (s.waitAt x).kind ≠ .notification →
    (s'.waitAt x).direct = (s.waitAt x).direct
  deadlineLinks : ∀ x, x ≠ t → .deadlines ∉ s.queuesOf x →
    (s'.waitAt x).deadlines = (s.waitAt x).deadlines
  registrationLinks : ∀ x k, x ≠ t → ((s.waitAt x).kind = .waitSet →
    ∀ a, s.registrationAt x k = some a → a.source.kind ≠ .notification) →
      s'.registrationAt x k = s.registrationAt x k
  endedLinks : (s'.waitAt t).queue =
      (if (s.waitAt t).kind = .notification then .none else (s.waitAt t).queue) ∧
    (s'.waitAt t).direct = .none ∧ (s'.waitAt t).deadlines = .none
  cleared : ∀ k, s'.registrationAt t k =
    if k ∈ gone then none else (s.registrationAt t k).map ({ · with links := .none })
  chained : Chained s'
  queue : ∀ q, s'.queue q = (s.queue q).erase t
  wellFormed : s'.WellFormed

/-- `endWait` keeps every state well-formed. -/
theorem endWait_wellFormed (hw : s.WellFormed) (h : s' = s.endWait t r p gone) :
    s'.WellFormed := by
  have h1 := wellFormed_leaveQueues hw t
  obtain ⟨⟨a1, -, a3, a4, a5⟩, b, c, d⟩ := endWait_reads rfl h
  have ho : s'.table = (s.leaveQueues t).table := congrArg (·.objects) a1
  have hcap : s'.threadCapacity = (s.leaveQueues t).threadCapacity := by
    simp only [State.threadCapacity, ho]
  refine wellFormed_of (by rw [a1]; exact h1.1) (by rw [a3, ho]; exact h1.2.1)
    (by rw [a5, hcap]; exact h1.2.2.1) (fun i => ?_) (fun x => ?_)
    (by rw [a4, hcap]; exact h1.2.2.2.2.2) <;> rw [hcap]
  · simpa only [State.notificationAt, a3] using notification_shape h1 i
  · by_cases hx : x = t
    · subst hx
      by_cases ht : x < (s.leaveQueues x).threads.length
      · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := thread_shape h1 x
        have e : (s'.threadAt x).wait = _ := (d ht).1
        refine shaped_iff.2 ?_
        rw [e]
        refine ⟨g1, g2, g3, g4, (c x).2.1.trans g5, fun k a hk => g6 k a ?_⟩
        have e' := (c x).2.2 k
        rw [show s'.registrationAt x k = some a from hk] at e'
        split at e'
        · cases e'
        · exact e'.symm
      · rw [threadAt_of_le (by rw [a5]; exact Nat.le_of_not_lt ht)]; rfl
    · rw [b x hx]; exact shaped_threadAt h1 x

/-- `endWait` of a pending wait, on a well-formed settled state. -/
theorem endWait_step (hw : s.WellFormed) (hs : Settled s) (hk : (s.waitAt t).kind ≠ .none)
    (r : Option Results) (p : Option EntryRef) (gone : List Nat) :
    EndStep s (s.endWait t r p gone) t r p gone := by
  have hcore := endWait_core hk r p gone
  obtain ⟨g1, g2, g3, g4, -⟩ := leaveQueues_effect hw hs (t := t)
  obtain ⟨⟨a1, -, a3, a4, a5⟩, b, c, d⟩ :=
    endWait_reads (s := s) (t := t) (r := r) (p := p) (gone := gone) rfl rfl
  obtain ⟨d1, -⟩ := d (g1.threads.symm ▸ lt_of_kind hk)
  obtain ⟨l1, l2, l3, l4⟩ := leaveQueues_own hw hs (t := t) (hw.2.2.1 ▸ lt_of_kind hk)
  have hb : ∀ x, x ≠ t → (s.endWait t r p gone).waitAt x = (s.leaveQueues t).waitAt x :=
    fun x hx => congrArg ThreadSlot.wait (b x hx)
  obtain ⟨e1, e2⟩ := g3.of_absent (t := t)
    (fun q => by rw [(g4 q).2]; exact ((chained_of_settled hw hs).chain q).nodup.not_mem_erase)
    a1 a5 a3 a4 b fun q hq => by rw [hcore.queuesOf_self] at hq; cases hq
  refine ⟨hcore, fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x k hx h => ?_,
    by rw [d1]; exact ⟨l1, l2, l3⟩, fun k => ?_, e1, fun q => (e2 q).trans (g4 q).2,
    endWait_wellFormed hw rfl⟩
  · rw [hb x hx]; exact g2.queue x h
  · rw [hb x hx]; exact g2.direct x h
  · rw [hb x hx]; exact g2.deadlines x h
  · rw [(c x).2.2 k, ite_eq_right fun h : x = t ∧ _ => hx h.1]; exact g2.registrations x k h
  · rw [(c t).2.2 k, l4 k]; simp only [true_and]

/-! ## The invariants -/

/-- The end of a wait keeps the state well-formed. -/
theorem endStep_wellFormed (h : EndStep s s' t r p gone) : s'.WellFormed := h.wellFormed

/-- The thread is in no queue after the end of its wait. -/
theorem endStep_absent (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone)
    (q : Queue) : t ∉ s'.queue q := by
  rw [h.queue]; exact ((chained_of_settled hw hs).chain q).nodup.not_mem_erase

/-- The queues after the end of a wait hold the threads that wait on, in their
order. -/
theorem endStep_queue_filter (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone)
    (q : Queue) : s'.queue q = (s.queue q).filter fun x => (s'.waitAt x).kind != .none := by
  have hc := chained_of_settled hw hs
  rw [h.queue, (hc.chain q).nodup.erase_eq_filter]
  refine List.filter_congr fun x hx => ?_
  by_cases hx' : x = t
  · simp [hx', h.kind_self]
  · rw [h.kind hx', bne_iff_ne.2 hx', bne_iff_ne.2 (kind_of_mem_queuesOf (hc.member q x hx))]

/-- The direct queues after the end of a wait hold the direct waiters of the
waiter queues. -/
theorem endStep_direct (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone) {i : Nat}
    (hi : i < s.table.capacity .notification) : s'.queue (.direct i) =
      (s'.queue (.waiters i)).filter fun x => (s'.waitAt x).kind == .notification := by
  have hc := chained_of_settled hw hs
  rw [h.queue, h.queue, (hc.chain (.direct i)).nodup.erase_eq_filter,
    (hc.chain (.waiters i)).nodup.erase_eq_filter, (hs.2.1.1 i hi).2]
  simp only [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x = t
  · simp [hx, h.kind_self]
  · rw [h.kind hx, bne_iff_ne.2 hx, Bool.and_true, Bool.true_and]

/-- The end of a wait keeps the registrations linked. -/
theorem endStep_registrations (hs : Settled s) (h : EndStep s s' t r p gone) :
    s'.RegistrationsLinked := fun x hx k hk => by
  rw [h.threadCapacity] at hx
  have h0 := hs.2.2.2.1 x hx k hk
  simp only [h.sourceNamed]
  by_cases hx' : x = t
  · subst hx'
    rw [h.cleared k]
    split
    · rfl
    · cases hr : s.registrationAt x k with
      | none => rfl
      | some a =>
        simp only [hr, Option.all_some, Bool.and_eq_true] at h0
        simp [h0.2]
  · by_cases hc : (s.waitAt x).kind = .waitSet →
      ∀ a, s.registrationAt x k = some a → a.source.kind ≠ .notification
    · rw [h.registrationLinks x k hx' hc, h.kind hx']; exact h0
    · simp only [Classical.not_imp, Classical.not_forall, ne_eq, Classical.not_not] at hc
      obtain ⟨hk', a, ha, han⟩ := hc
      have h1 := h.sources x hx' k
      rw [ha, Option.map_some] at h1
      obtain ⟨a', h2, h3⟩ := Option.map_eq_some_iff.1 h1
      simp only [ha, Option.all_some, Bool.and_eq_true] at h0
      simp [h2, h.kind hx', hk', h3, han, h0.2]

/-- The end of a wait keeps the records matching their kinds. -/
theorem endStep_kinds (hs : Settled s) (h : EndStep s s' t r p gone) : s'.KindsMatch :=
  fun x hx => by
  rw [h.threadCapacity] at hx
  by_cases hx' : x = t
  · subst hx'; simp [State.kindMatches, h.kind_self]
  · have h0 := hs.2.2.2.2.1 x hx
    obtain ⟨f1, f2, -, f4, f5⟩ := h.fields x
    have hq := h.queueLinks x hx'
    simp only [State.kindMatches, h.resolveThread, h.threadRef, h.kind hx', f1, f2, f4, f5] at h0 ⊢
    cases hk : (s.waitAt x).kind <;> simp only [hk] at h0 hq ⊢ <;>
      first | exact h0 | (rw [hq (by simp)]; exact h0)

/-- A partial map that gives none or what another gives has a sublist of its
values. -/
theorem sublist_filterMap {α β : Type} {f g : α → Option β} (hf : ∀ a, f a = none ∨ f a = g a) :
    ∀ l : List α, (l.filterMap f).Sublist (l.filterMap g)
  | [] => .slnil
  | a :: l => by
    have ih := sublist_filterMap hf l
    rw [List.filterMap_cons, List.filterMap_cons]
    rcases hf a with h | h <;> rw [h] <;> cases g a
    · exact ih
    · exact ih.cons _
    · exact ih
    · exact ih.cons_cons _

/-- The end of a wait keeps the sources of every wait set distinct. -/
theorem endStep_sources (hs : Settled s) (h : EndStep s s' t r p gone) : s'.SourcesDistinct :=
  fun x hx => by
  rw [h.threadCapacity] at hx
  obtain ⟨h1, h2⟩ := hs.2.2.2.2.2.1 x hx
  by_cases hx' : x = t
  · subst hx'
    refine ⟨h1.sublist (sublist_filterMap (fun k => ?_) _), fun hk => ?_⟩
    · rw [h.cleared k]
      split
      · exact .inl rfl
      · right; cases s.registrationAt x k <;> rfl
    · rw [h.kind_self] at hk; cases hk
  · have he : ∀ k, (s'.registrationAt x k).map (·.source.object) =
        (s.registrationAt x k).map (·.source.object) := fun k => by
      simpa [Option.map_map, Function.comp_def] using
        congrArg (Option.map fun a : Source => a.object) (h.sources x hx' k)
    refine ⟨by simpa only [he] using h1, fun hk => ?_⟩
    rw [sourceSlots_congr (h.sources x hx')]
    exact h2 (h.kind hx' ▸ hk)

/-- The end of a wait keeps the state settled. The pause of its thread may be
any. -/
theorem endStep_settled (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone) :
    Settled s' := by
  have hl := linked_of_chained h.chained fun x q hq => by
    have hx : x ≠ t := by rintro rfl; rw [h.queuesOf_self] at hq; cases hq
    rw [h.queuesOf hx] at hq
    rw [h.queue, List.mem_erase_of_ne hx]
    exact mem_queue_of_settled hw hs hq
  refine ⟨⟨fun i _ => hl _, fun x _ q hq => ?_⟩, ⟨fun i hi => ⟨hl _, ?_⟩, fun x hx hk => ?_⟩,
    ⟨hl _, ?_, fun x hx hq => ?_⟩, endStep_registrations hs h, endStep_kinds hs h,
    endStep_sources hs h, fun x hx hp => ?_⟩
  · rw [← h.wellFormed.2.1]; exact h.chained.within x q hq
  · exact endStep_direct hw hs h (h.table ▸ hi)
  · by_cases hx' : x = t
    · rw [hx']; exact h.endedLinks.2.1
    · rw [h.kind hx'] at hk
      rw [h.directLinks x hx' hk]; exact hs.2.1.2 x (h.threadCapacity ▸ hx) hk
  · have hd : ∀ x, (s'.waitAt x).deadline = (s.waitAt x).deadline := fun x => (h.fields x).2.2.2.1
    rw [h.queue]
    simpa only [hd] using hs.2.2.1.2.1.sublist List.erase_sublist
  · by_cases hx' : x = t
    · rw [hx']; exact h.endedLinks.2.2
    · rw [h.queuesOf hx'] at hq
      rw [h.deadlineLinks x hx' hq]; exact hs.2.2.1.2.2 x (h.threadCapacity ▸ hx) hq
  · by_cases hx' : x = t
    · rw [hx']; exact h.kind_self
    · rw [h.kind hx']
      exact hs.2.2.2.2.2.2 x (h.threadCapacity ▸ hx) (h.pause hx' ▸ hp)

/-- A notification with a direct waiter after the end of a wait had one
before it. -/
theorem endStep_direct_first (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone)
    {i : Nat} (hd : (s'.notificationAt i).direct.first ≠ none) :
    (s.notificationAt i).direct.first ≠ none := fun h0 => hd <| by
  have e := congrArg Ends.first ((chained_of_settled hw hs).chain (.direct i)).ends
  have e' := congrArg Ends.first (h.chained.chain (.direct i)).ends
  rw [h.queue, List.head?_eq_none_iff.1 (e.symm.trans h0)] at e'
  exact e'

/-- The end of a wait leaves no direct waiter beside a word that is not 0. -/
theorem endStep_zero (hw : s.WellFormed) (hs : Settled s) (h : EndStep s s' t r p gone)
    (hz : s.DirectWaitsOnZero) : s'.DirectWaitsOnZero := fun i hi hd => by
  rw [h.word]; exact hz i (h.table ▸ hi) (endStep_direct_first hw hs h hd)

/-! ## The threads that an end takes -/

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

/-- After the end of its wait a thread has no links in its `queue` field when,
for a call, it had none before. -/
theorem endStep_queue_none (hs : Settled s) (h : EndStep s s' t r p gone)
    (ht : t < s.threadCapacity) (hc : (s.waitAt t).kind = .call → (s.waitAt t).queue = .none) :
    (s'.waitAt t).queue = .none := by
  rw [h.endedLinks.1]
  have h0 := hs.2.2.2.2.1 t ht
  have hp := h.pending
  cases hk : (s.waitAt t).kind <;> simp_all [State.kindMatches]

/-! ## The ends of the properties -/

/-- An end of a wait ends that wait and no other. -/
theorem endStep_ended_iff (h : EndCore s s' t r p gone) : Ended s s' x ↔ x = t := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ ⟨h.pending, h.kind_self⟩⟩
  by_cases hx' : x = t
  · exact hx'
  · exact absurd ((h.kind hx').symm.trans hx.2) hx.1

/-- An end of a wait begins none. -/
theorem endStep_not_begun (h : EndCore s s' t r p gone) (x : Nat) : ¬ Begun s s' x := fun hx => by
  by_cases hx' : x = t
  · exact h.pending (hx' ▸ hx.1)
  · exact hx.2 ((h.kind hx').trans hx.1)

/-- An end of a wait keeps the wait of every other thread. -/
theorem endStep_keeps (h : EndCore s s' t r p gone) (hx : x ≠ t) : Keeps s s' x := by
  obtain ⟨f1, -, f3, f4, f5⟩ := h.fields x
  exact ⟨h.kind hx, f1, f3, f4, f5, h.pause hx, h.sources x hx, h.results x hx⟩

/-- A completion with results writes them when `validate` accepts the saved
context. -/
theorem writeResults_accepted (h : accepted s t = true) (a : Results) :
    s.writeResults t (some a) = some ⟨(s.waitAt t).form, a⟩ := ite_eq_left h

/-- A completion writes no results when `validate` refuses the saved
context. -/
theorem writeResults_refused (h : accepted s t = false) (r : Option Results) :
    s.writeResults t r = (s.threadAt t).results := by
  cases r with
  | none => rfl
  | some a => exact ite_eq_right fun e => Bool.false_ne_true (h.symm.trans e)

/-- An end of a wait that clears no registration ends it with its results. -/
theorem endStep_endedWith (h : EndCore s s' t r p []) : EndedWith s s' t r := by
  refine ⟨(endStep_ended_iff h).2 rfl, fun k => by simpa using h.kept k, h.written.trans ?_⟩
  cases r with
  | none => cases accepted s t <;> rfl
  | some a =>
    cases ha : accepted s t
    · exact writeResults_refused ha _
    · exact writeResults_accepted ha a

/-- A state differs from itself in no word. -/
theorem sameButWords_refl (s : State) : SameButWords s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- What the properties say of a wait between two states reads no word: writes
of words before and after the step do not change it. -/
theorem steps_words (w : SameButWords s s1) (w' : SameButWords s2 s') (x : Nat) :
    (Ended s s' x ↔ Ended s1 s2 x) ∧ (Begun s s' x ↔ Begun s1 s2 x) ∧
      (Keeps s s' x ↔ Keeps s1 s2 x) ∧ ∀ a, EndedWith s s' x a ↔ EndedWith s1 s2 x a := by
  simp only [Ended, Begun, Keeps, EndedWith, accepted, w.waitAt, w'.waitAt, w.threadAt,
    w'.threadAt, w.registrationAt, w'.registrationAt, w.bounds, implies_true, and_self]

/-- An end of a wait with a report, between two writes of words: the wait has
ended with the report. -/
theorem endStep_reported_words {f : Source → Bool} {a : Report} (w : SameButWords s s1)
    (h : EndCore s1 s2 t (some ⟨.success, .report a⟩) p gone) (w' : SameButWords s2 s')
    (ha : Reports s t f gone a) : Reported s s' t f gone := by
  have hacc : accepted s1 t = accepted s t := by simp only [accepted, w.threadAt, w.bounds]
  refine ⟨(steps_words w w' t).1.2 ((endStep_ended_iff h).2 rfl), fun k => ?_,
    fun hv => ⟨a, ha, ?_⟩, fun hv => ?_⟩
  · rw [w'.registrationAt, ← w.registrationAt]; exact h.kept k
  · rw [w'.threadAt, h.written, writeResults_accepted (hacc.trans hv), w.waitAt]
  · rw [w'.threadAt, h.written, writeResults_refused (hacc.trans hv), w.threadAt]

/-- An end of a wait with a report. -/
theorem endStep_reported {f : Source → Bool} {a : Report}
    (h : EndCore s s' t (some ⟨.success, .report a⟩) p gone) (ha : Reports s t f gone a) :
    Reported s s' t f gone :=
  endStep_reported_words (sameButWords_refl s) h (sameButWords_refl s') ha

/-! ## Reports -/

/-- `reportOf` in a state with the same registrations is a report for `f` when
a position is ready or signalled there exactly when its source satisfies `f` or
is signalled here. -/
theorem reports_of {f : Source → Bool} {ready : List Nat}
    (hr : s1.registrationAt = s.registrationAt)
    (h : ∀ k < WAIT_SET_SOURCES, ∀ a, s.registrationAt t k = some a → k ∉ gone →
      ((k ∈ ready ∨ s1.signalled a.source = true) ↔
        (f a.source = true ∨ s.signalled a.source = true))) :
    Reports s t f gone (s1.reportOf t ready gone) := by
  have hp : ∀ g g' : Nat → Bool, ((positions.filter g).filter g').Pairwise (· < ·) :=
    fun _ _ => (List.pairwise_lt_range.filter _).filter _
  refine ⟨hp _ _, hp _ _, fun k => ?_, fun k => ?_⟩
  · simp only [State.reportOf, List.mem_filter, mem_positions, hr, List.contains_iff_mem]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · simp only [State.reportOf, List.mem_filter, mem_positions, hr, and_assoc]
    refine and_congr_right fun hk => ?_
    cases ha : s.registrationAt t k with
    | none => simp
    | some a =>
      by_cases hg : k ∈ gone
      · simp [hg]
      · have h1 := h k hk a ha hg
        simp only [Option.isSome_some, Option.any_some, true_and, Bool.and_eq_true, Bool.or_eq_true,
          List.contains_iff_mem, hg, not_false_eq_true, h1]
        simp [hg, State.signalled]

/-- `reportOf` with the positions `ready` that are those of the sources that
satisfy `f` is a report for `f`. -/
theorem reportOf_reports {f : Source → Bool} {ready : List Nat}
    (h : ∀ k < WAIT_SET_SOURCES, ∀ a, s.registrationAt t k = some a →
      (k ∈ ready ↔ f a.source = true)) : Reports s t f gone (s.reportOf t ready gone) :=
  reports_of rfl fun k hk a ha _ => or_congr (h k hk a ha) .rfl

/-- The report of a completion that finds no position ready by itself, of a
revocation or a drain. -/
theorem reports_removed (s : State) (t : Nat) (gone : List Nat) :
    Reports s t (fun _ => false) gone (s.reportOf t [] gone) :=
  reportOf_reports fun _ _ _ _ => by simp

/-- The position at which a thread waits on an endpoint is the only one that
registers it. -/
theorem waitsOnEndpoint_some {ep : ObjectRef} {k : Nat} (hd : s.SourcesDistinct)
    (ht : t < s.threadCapacity) (h : s.waitsOnEndpoint t ep = some k) :
    (s.waitAt t).kind = .waitSet ∧ k < WAIT_SET_SOURCES ∧
      ∀ j < WAIT_SET_SOURCES, ∀ a, s.registrationAt t j = some a →
        (j = k ↔ (a.source.kind == .endpoint && a.source.object == ep) = true) := by
  unfold State.waitsOnEndpoint at h
  split at h
  · rename_i hk
    obtain ⟨hk', b, hb, hf⟩ := mem_positionsWith.1 (List.mem_of_head? h)
    refine ⟨by simpa using hk, hk', fun j hj a ha => ⟨fun e => ?_, fun hf' => ?_⟩⟩
    · subst e; rw [hb, Option.some.injEq] at ha; exact ha ▸ hf
    · simp only [Bool.and_eq_true, beq_iff_eq] at hf hf'
      exact eq_of_nodup_filterMap (c := ep) (hd t ht).1 (mem_positions.2 hj)
        (mem_positions.2 hk') (by simp [ha, hf'.2]) (by simp [hb, hf.2])
  · cases h

/-- The report of a completion by an endpoint that has a call queued. -/
theorem reports_endpoint {ep : ObjectRef} {k : Nat} (hd : s.SourcesDistinct)
    (ht : t < s.threadCapacity) (h : s.waitsOnEndpoint t ep = some k) :
    Reports s t (fun a => a.kind == .endpoint && a.object == ep) gone
      (s.reportOf t [k] gone) :=
  reportOf_reports fun j hj a ha =>
    List.mem_singleton.trans ((waitsOnEndpoint_some hd ht h).2.2 j hj a ha)

/-- The report of a completion by a signal with bits, which makes the sources
that are its notification ready. -/
theorem reports_addBits {i : Nat} {bits : UInt64} (hi : i < s.notifications.length)
    (hb : bits ≠ 0) :
    Reports s t (·.names i) gone ((s.addBits i bits).reportOf t [] gone) := by
  refine reports_of (sameButWords_modify s i (f := fun n => { n with word := n.word ||| bits })
    fun _ => ⟨rfl, rfl⟩).registrationAt fun k _ a _ _ => ?_
  simp only [State.addBits, State.signalled, Source.names, notificationAt_modifyNotification, hi,
    and_true, List.not_mem_nil, false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases hj : a.source.object.slot.toNat = i
  · simp +contextual [hj, hb]
  · simp [hj]

end Krepi.Proofs.Waits.WaitEndLemmas
