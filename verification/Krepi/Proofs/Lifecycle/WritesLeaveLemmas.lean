module

public import Krepi.Proofs.Lifecycle.LeaveLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what phase 0 and `watch` write

- `leave_within`: the end of a process that is alive writes within `stepWithin`, as the clauses
  about `exit`, `fault`, `kill` and `destroy_step` of
  `Krepi.SpecProperties.Lifecycle.WritesWithin` need it for a process in phase 0.
- `watch_signals`, `watch_registers`: the two clauses about `watch`.

The removal of the thread is moved before the end of its wait for this: from there to the end of
phase 0 every step is an `Ends`, and no slot but that of the thread differs from the first state
(`Before`). `source_of_waiter` says what a thread in the waiter queue of a notification waits on.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WritesLeaveLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (named objectOf registered positionFree mayEnd stepWithin
  threadWithin endsWithin queuesWithin ownWithin liveRegistrations)
open Krepi.Proofs.Waits.WaitCoreLemmas (bare)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.CallLemmas
open Krepi.Proofs.Lifecycle.EndsLemmas Krepi.Proofs.Lifecycle.WaitLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.LeaveLemmas

variable {s s' s0 s1 s2 : State} {l m : List Ending} {i k t u : Nat} {now now' : UInt64}

/-! ## `watch` -/

/-- **`watch` of a target that is not alive** writes the notifications and the waits alone. -/
theorem watch_signals (hs : s.Holds) (hp : s.PartsHold) {c : Ipc.Party} {hd hn bits : UInt64}
    (h : s.watch c hd hn bits false = .ok s')
    (ha : (s.recordAt (objectOf s c.process hd).slot.toNat).state ≠ .alive) :
    s'.caps = s.caps ∧ s'.ledger = s.ledger ∧ s'.processes = s.processes ∧
      s'.homes = s.homes ∧ s'.endpoints = s.endpoints ∧ s'.dispatch = s.dispatch ∧
      s'.vm = s.vm ∧ s'.asids = s.asids ∧ s'.addressSpaces = s.addressSpaces ∧
      s'.staged = s.staged ∧ ∀ u < s.table.capacity .thread, threadWithin s s' u := by
  obtain ⟨-, hn, hb, ⟨g, -⟩ | ⟨-, h⟩⟩ := watch_ok h rfl rfl
  · exact absurd g ha
  have f := (entries_keep (.inl ⟨_, _, h⟩)).1
  obtain ⟨s2, l, h', S, E, -, hl⟩ :=
    signal_synced (synced_of_holds hs hp) ((liveNotification_eq_named _).trans hn) hb
  obtain rfl := Except.ok.inj (h.symm.trans h')
  exact ⟨(congrArg State.caps f :), (congrArg State.ledger f :), (congrArg State.processes f :),
    (congrArg State.homes f :), (congrArg State.endpoints f :), (congrArg State.dispatch f :),
    (congrArg State.vm f :), (congrArg State.asids f :), (congrArg State.addressSpaces f :),
    (congrArg State.staged f :), fun u _ => Ends.threadWithin E rfl rfl S.aligned
      (fun e he _ => (hl e he).1) fun _ _ _ g => by rw [(Ends.reads E).1]; exact g⟩

private theorem registered_eq {r : Record} {n : ObjectRef} {bits : UInt64} {b : Bool}
    {ws : List (Option Registration)} (h4 : r.watches.length = WATCH_SLOTS)
    (h : s.register r.watches n bits b = .ok ws) : ws = registered s r n bits b := by
  have hv : s.liveNotification = named s .notification := funext liveNotification_eq_named
  obtain ⟨w0, w1, w2, w3, hw⟩ : ∃ w0 w1 w2 w3, r.watches = [w0, w1, w2, w3] := by
    match r.watches, h4 with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  have three : List.range' 1 (WATCH_SLOTS - 1) = [1, 2, 3] := rfl
  unfold State.register State.watchSlot State.freeWatch at h
  unfold registered positionFree
  cases b <;>
    simp only [hw, hv, three, List.findIdx?_cons, List.findIdx?_nil, List.find?_cons,
      List.find?_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join_some,
      List.getD_cons_zero, List.getD_cons_succ, Bool.true_and, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true] at h ⊢ <;>
    generalize w0.any (·.notification == n) = p0 at h ⊢ <;>
    generalize w1.any (·.notification == n) = p1 at h ⊢ <;>
    generalize w2.any (·.notification == n) = p2 at h ⊢ <;>
    generalize w3.any (·.notification == n) = p3 at h ⊢ <;>
    cases p0 <;> try exact (Except.ok.inj h).symm
  all_goals cases p1 <;> try exact (Except.ok.inj h).symm
  all_goals cases p2 <;> try exact (Except.ok.inj h).symm
  all_goals cases p3 <;> try exact (Except.ok.inj h).symm
  all_goals
    cases h0 : w0.all fun r => !named s .notification r.notification <;>
      cases h1 : w1.all fun r => !named s .notification r.notification <;>
      cases h2 : w2.all fun r => !named s .notification r.notification <;>
      cases h3 : w3.all fun r => !named s .notification r.notification <;>
      simp only [h0, h1, h2, h3] at h ⊢ <;> first | exact (Except.ok.inj h).symm | cases h

/-- **`watch` of a target that is alive** writes its registrations alone. -/
theorem watch_registers (hs : s.Holds) {c : Ipc.Party} {hd hn bits : UInt64}
    (h : s.watch c hd hn bits false = .ok s')
    (ha : (s.recordAt (objectOf s c.process hd).slot.toNat).state = .alive) :
    let i := (objectOf s c.process hd).slot.toNat
    s' = { s with processes := s.processes.set i { s.recordAt i with
      watches := registered s (s.recordAt i) (objectOf s c.process hn) bits
        (s.ownerAt .process i == some (.process c.process)) } } := by
  obtain ⟨ho, -, -, ⟨-, ws, hr, rfl⟩ | ⟨g, -⟩⟩ := watch_ok h rfl rfl
  · intro i
    obtain ⟨hi, -, h4⟩ := record_shaped hs.1 ho
    simp only [State.recordShaped, Bool.and_eq_true, beq_iff_eq] at h4
    rw [← registered_eq h4.1.1.1 hr]
    unfold State.modifyRecord
    rw [List.modify_eq_set, State.recordAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl
  · exact absurd ha g

/-! ## Phase 0: the removal before the end of the wait -/

/-- From `s` to `s0` nothing that the write set reads differs but the run state and the pause of the
thread of slot `t`, the ledger and the dispatch, as after the removal of that thread. -/
private structure Before (s s0 : State) (t : Nat) : Prop where
  synced : Synced s0
  frame : { s0 with
    ledger := s.ledger, threads := s.threads, dispatch := s.dispatch, waiting := s.waiting } = s
  others : ∀ x, x ≠ t → s0.waits.threadAt x = s.waits.threadAt x ∧
    (s0.ipc.threadAt x).run = (s.ipc.threadAt x).run
  own : ∃ p, s0.waits.threadAt t =
    { s.waits.threadAt t with wait := { s.waits.waitAt t with pause := p } }
  reply : ∀ x, s0.ipc.replyAt x = s.ipc.replyAt x
  queues : s0.waits.queue = s.waits.queue ∧ ∀ k, s0.ipc.queue k = s.ipc.queue k

private theorem Before.removed (h : Before s s1 t) (r : Removed s1 s2 t now) (hs : Synced s2) :
    Before s s2 t := by
  have hw : s2.waits = s1.waits := (congrArg State.waits r.frame :)
  refine ⟨hs, (congrArg (fun x : State => { x with
    ledger := s.ledger, threads := s.threads, dispatch := s.dispatch, waiting := s.waiting })
    r.frame :).trans h.frame, fun x hx => ?_, by rw [hw]; exact h.own,
    fun x => (congrFun r.reply x).trans (h.reply x), by rw [hw]; exact h.queues.1,
    fun k => (queue_removed r k).trans (h.queues.2 k)⟩
  rw [hw, r.run, ite_eq_right fun e => hx e.1]
  exact h.others x hx

/-- Ends of waits that do not wake the thread of slot `t`, when it is removed before them and not
after. -/
private theorem ends_removed (h : Ends s s1 m) (r : Removed s s0 t now)
    (r' : Removed s1 s2 t now') (hl : s1.threads.length = s.threads.length)
    (hm : ∀ e ∈ m, e.thread = t → e.woken = false) : Ends s0 s2 m := by
  have only : ∀ {a b : State}, { b with
      ledger := a.ledger, threads := a.threads, dispatch := a.dispatch } = a →
      ∃ g h d, b = { a with ledger := g, threads := h, dispatch := d } := fun {_ b} e =>
    ⟨_, _, _, (congrArg (fun x : State => { x with
      ledger := b.ledger, threads := b.threads, dispatch := b.dispatch }) e :)⟩
  have ⟨run, b, q⟩ := And.intro r.run (And.intro r.reply (queue_removed r))
  have ⟨run', b', q'⟩ := And.intro r'.run (And.intro r'.reply (queue_removed r'))
  obtain ⟨g, th, d, rfl⟩ := only r.frame
  obtain ⟨g', th', d', rfl⟩ := only r'.frame
  refine ⟨(congrArg (fun x : State => { x with
      ledger := g, threads := th, dispatch := d }) h.frame :), h.bound, h.once, fun x hx => ?_,
    fun a ha => ?_, by rw [b, b']; exact h.serving, h.queues,
    fun k => by rw [q, q']; exact h.calls k, h.receivers⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.kept x hx
    exact ⟨g1, g2, g3, g4, by rw [run, run', hl, g5], by rw [b, b']; exact g6⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.ended a ha
    refine ⟨g1, g2, g3, g4, g5, g6, ?_, by rw [b, b']; exact g8⟩
    rw [run, run', hl, g7]
    by_cases hx : a.thread = t
    · simp [hm a ha hx]
    · simp [hx]

/-- The records of the processes play no part in the ends of waits. -/
private theorem ends_processes (h : Ends s s' l) (ps : List Record) :
    Ends { s with processes := ps } { s' with processes := ps } l :=
  ⟨(congrArg (fun x : State => { x with processes := ps }) h.frame :), h.bound, h.once,
    fun x hx => have ⟨a, b, c, d, e, f⟩ := h.kept x hx; ⟨a, b, c, d, e, f⟩,
    fun x hx => have ⟨a, b, c, d, e, f, g, i⟩ := h.ended x hx; ⟨a, b, c, d, e, f, g, i⟩,
    h.serving, h.queues, h.calls, h.receivers⟩

private theorem before_left (hs : Synced s) (ht : s.occupied .thread t = true)
    (h : Halted s s1 t) (r : Removed s1 s2 t now) (h1 : Synced s1) (h2 : Synced s2) :
    ∃ s0 m, Before s s0 t ∧ Ends s0 s2 m ∧ ∀ e ∈ m, e = ⟨t, none, [], false⟩ := by
  rcases h.ended with ⟨m, E, hm⟩ | ⟨hp, rfl⟩
  · obtain ⟨s0, -, S0, r0⟩ := remove_synced hs ht now
    exact ⟨s0, m, Before.removed ⟨hs, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨_, rfl⟩, fun _ => rfl, rfl,
      fun _ => rfl⟩ r0 S0, ends_removed E r0 r (h1.sizes.1.trans
        ((congrArg (·.capacity .thread) (Ends.reads E).2.1).trans hs.sizes.1.symm))
        fun e he _ => by rw [hm e he], hm⟩
  · obtain ⟨-, u1, u2, u3, u4, u5, u6⟩ := unpaused_effect hs hp false
    refine ⟨s2, [], Before.removed ⟨h1, (congrArg (fun x : State => { x with
      ledger := s.ledger, dispatch := s.dispatch }) u1 :), fun x hx => ⟨(u4 x hx).1,
        congrArg Ipc.ThreadSlot.run (u4 x hx).2⟩, ⟨_, u5⟩, fun x => ?_, u2, u3⟩ r h2,
      Ends.refl h2.sizes.1 h2.calls.2.2.2.2.2.2.2.1, fun e he => absurd he List.not_mem_nil⟩
    by_cases hx : x = t
    · subst hx; exact (congrArg Ipc.ThreadSlot.reply u6 :)
    · exact (congrArg Ipc.ThreadSlot.reply (u4 x hx).2 :)

/-! ## Phase 0: what the signals end, and the write set -/

/-- What a thread in the waiter queue of notification slot `k` waits on: the notification of the
slot, or its wait set, which holds it. -/
theorem source_of_waiter (hs : Synced s) (he : s.WaitEntriesHeld)
    (hu : u < s.table.capacity .thread) (h : .waiters k ∈ s.waits.queuesOf u) :
    (s.waits.waitAt u).kind = .notification ∧
        (s.waits.waitAt u).source = some (s.refAt .notification k) ∨
      (s.waits.waitAt u).kind = .waitSet ∧ ∃ j < Waits.WAIT_SET_SOURCES, ∃ r,
        s.waits.registrationAt u j = some r ∧ r.source.object = s.refAt .notification k := by
  have held : ∀ {e o}, s.entryHeld u e .notification o = true →
      s.refAt .notification o.slot.toNat = o := fun h => by
    simp only [State.entryHeld, Bool.and_eq_true] at h
    exact (refAt_of_named ((named_eq (k := .notification) rfl _).trans h.1.1.1)).1
  rcases Waits.WaitStateLemmas.waiters_mem_queuesOf.1 h with ⟨hk, rfl⟩ | ⟨hk, hm⟩
  · have g := hs.waits.2.2.2.2.2.1 u hu
    simp only [Waits.State.kindMatches, hk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      reduceCtorEq, false_or, Option.isSome_iff_exists] at g
    obtain ⟨-, ⟨o, ho⟩, hn⟩ := g
    obtain ⟨e, hn⟩ := List.length_eq_one_iff.1 hn
    have := held ((he u hu).1 hk o ho e (by rw [hn]; exact List.mem_singleton_self e))
    exact .inl ⟨hk, by rw [ho, Option.map_some, Option.getD_some, this]⟩
  · obtain ⟨j, hj, hi⟩ := List.mem_filterMap.1 hm
    obtain ⟨hj, hr⟩ := List.mem_filter.1 hj
    obtain ⟨r, hr, hn⟩ := (Option.any_eq_true _ _).1 hr
    rw [hr, Option.map_some, Option.some.injEq] at hi
    have hj := List.mem_range.1 hj
    have g := (he u hu).2 hk j hj r hr
    rw [eq_of_beq hn] at g
    exact .inr ⟨hk, j, hj, r, hr, by rw [← hi, held g]⟩

private theorem mayEnd_signal (S : Synced s) (he : s.WaitEntriesHeld)
    (hg : (s.recordAt i).stage = 0) {r : Registration} (hr : some r ∈ (s.recordAt i).watches)
    (hn : named s .notification r.notification = true) (hu : u < s.table.capacity .thread)
    (h : .waiters r.notification.slot.toNat ∈ s.waits.queuesOf u) : mayEnd s i u = true := by
  obtain ⟨g1, g2, -⟩ := refAt_of_named hn
  have hm : r.notification.slot.toNat ∈ (List.range (s.table.capacity .notification)).filter
      fun k => (liveRegistrations s (s.recordAt i)).any fun y =>
        y.notification == s.refAt .notification k :=
    List.mem_filter.2 ⟨List.mem_range.2 g2, List.any_eq_true.2 ⟨r, List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨_, hr, rfl⟩, hn⟩, beq_iff_eq.2 g1.symm⟩⟩
  unfold mayEnd
  simp only [hg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases source_of_waiter S he hu h with ⟨hk, hs⟩ | ⟨hk, j, hj, q, hq, ho⟩
  · exact .inl ⟨hk, by
      rw [hs]; exact List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩⟩
  · exact .inr ⟨hk, List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by
      rw [hq]; exact List.any_eq_true.2 ⟨_, hm, beq_iff_eq.2 ho.symm⟩⟩⟩

/-- **The end of a process writes within `stepWithin`**, for a process that is alive. -/
theorem leave_within (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (ha : (s.recordAt i).state = .alive) {c : Cause} (h : s.leave i c now false = .ok s') :
    stepWithin s s' i := by
  have S := synced_of_holds hs hp
  obtain ⟨t, s1, s2, _, l, ht, -, -, h', L⟩ := leave_synced hs hp ho c now
  obtain rfl := Except.ok.inj (h.symm.trans h')
  obtain ⟨S1, S2, -, S'⟩ := L.synced
  have hot := (home_unique hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 (threadOf_some ht).2).2.2.2.2.1
  obtain ⟨s0, m, B, E0, hm⟩ := before_left S hot L.halted L.removed S1 S2
  have hps : s2.processes = s.processes := (congrArg State.processes E0.frame :).trans
    (congrArg State.processes B.frame :)
  have hrec : ∀ j, j ≠ i → s'.recordAt j = s.recordAt j := fun j hj => by
    rw [(Ends.reads L.signals).2.2.2.2.2.1, recordAt_modifyRecord_ne hj]
    simp only [State.recordAt, hps]
  have hg := stage_alive ha
  -- The state after the step with the records from before: every step to it ends waits.
  have E : Ends s0 { s' with processes := s.processes } (m ++ l) := by
    refine Ends.trans E0 ?_
    have E := ends_processes L.signals s.processes
    rwa [show { s2.modifyRecord i (·.leave c) with processes := s.processes } = s2 by
      rw [← hps]; rfl] at E
  have S'' : Synced { s' with processes := s.processes } :=
    synced_processes S' fun _ p _ _ _ e => by
      by_cases hi : p.slot.toNat = i
      · rw [hi]; exact ha
      · exact (congrArg Record.state (hrec _ hi)).symm.trans e
  let view : State → State := fun x => { x with
    processes := s.processes, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
    dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }
  have F : view s' = s := (congrArg view E.frame :).trans (congrArg view B.frame :)
  have idle := L.halted.idle
  rw [← show s2.waits = s1.waits from (congrArg State.waits L.removed.frame :)] at idle
  have among : ∀ e ∈ m ++ l, e = ⟨t, none, [], false⟩ ∨ e ∈ l ∧ e.thread ≠ t := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact .inl (hm e he)
    · exact .inr ⟨he, fun hx => (L.signals.ended e he).pending.1 (hx ▸ idle.1)⟩
  have kind : ∀ x, (s0.waits.waitAt x).kind = (s.waits.waitAt x).kind := fun x => by
    by_cases hx : x = t
    · obtain ⟨p, e⟩ := B.own
      subst hx
      exact (congrArg (fun r : Waits.ThreadSlot => r.wait.kind) e :)
    · exact (congrArg (fun r : Waits.ThreadSlot => r.wait.kind) (B.others x hx).1 :)
  have endpoint : s0.ipc.endpointAt = s.ipc.endpointAt :=
    (congrArg (fun x : State => x.ipc.endpointAt) B.frame :)
  have hc : s0.caps = s.caps := (congrArg State.caps B.frame :)
  have hh : s0.homeAt = s.homeAt := (congrArg State.homeAt B.frame :)
  have space : ∀ j, SpecProperties.Lifecycle.sameSpace s s' j := fun j =>
    ⟨(congrArg (State.spaceAt · j) F :), (congrArg (fun x : State => x.pool.chainAt j) F :),
      (congrArg (fun x : State => x.addressSpaces.getD j none) F :),
      (congrArg (fun x : State => x.staged.getD j false) F :)⟩
  have no : ∀ {n : Nat}, n ≠ 0 → (s.recordAt i).stage ≠ n := fun hn e => hn (e.symm.trans hg)
  refine ⟨⟨(congrArg State.config F :), (congrArg State.bounds F :)⟩,
    (ite_eq_right (no (by decide))).mpr ⟨fun j hj => ⟨hrec j hj, space j⟩,
      (congrArg State.homes F :), (congrArg State.staged F :), (congrArg State.contents F :),
      (congrArg State.pool F :), fun _ => (space i).1, fun e => absurd e (no (by decide)),
      fun _ => (congrArg State.asids F :), fun _ => (congrArg (·.caps.tables) F :),
      fun e => absurd e (no (by decide)), fun _ => (congrArg State.caps F :),
      fun k _ o o' => ?_, fun k _ _ => (E.bound k).trans (by rw [endpoint]), ?_,
      fun e => ?_, fun t' ht' => ?_, fun u hu hne => ?_⟩⟩
  · exact absurd (((congrArg (fun x : State => x.occupied .endpoint k) F :).trans o).symm.trans o')
      (by simp)
  · have Q := Ends.queuesWithin B.synced S'' E
    unfold queuesWithin at Q ⊢
    simp only [kind, endpoint, B.queues.1, B.queues.2,
      show s0.table = s.table from (congrArg State.table B.frame :)] at Q
    exact Q
  · omega
  · obtain rfl := Option.some.inj (ht.symm.trans ht')
    obtain ⟨p, own⟩ := B.own
    have idle' : (s'.waits.waitAt t).kind = .none := by
      rcases Ends.slot L.signals t with K | ⟨e, -, hx, K⟩
      · exact (SlotKept.kind K).1.trans idle.1
      · exact hx ▸ (SlotEnded.kind K).1
    have call : (s'.ipc.replyAt t).call = .none := call_of_idle S' idle'
    obtain ⟨k, k1, k2, k3, k4, k5⟩ : ∃ k, bare (s'.waits.waitAt t) =
          { bare (s0.waits.waitAt t) with kind := k } ∧
        (s'.waits.threadAt t).context = (s0.waits.threadAt t).context ∧
        (s'.waits.threadAt t).results = (s0.waits.threadAt t).results ∧
        (∀ j, (s'.waits.registrationAt t j).map (·.source) =
          (s0.waits.registrationAt t j).map (·.source)) ∧
        (s'.ipc.replyAt t).generation = if (s0.ipc.replyAt t).call = .delivered then
          (s0.ipc.replyAt t).generation + 1 else (s0.ipc.replyAt t).generation := by
      rcases Ends.slot E t with K | ⟨e, he, hx, K⟩
      · refine ⟨_, K.record, K.context, K.results, K.sources, (SlotKept.call K).2.trans ?_⟩
        rw [(SlotKept.call K).1.symm.trans call, ite_eq_right nofun]
      · obtain rfl := (among e he).resolve_right fun g => g.2 hx
        exact ⟨_, K.record, K.context, K.results, K.sources, K.call.2⟩
    unfold ownWithin
    simp only [Waits.State.waitAt, Waits.State.registrationAt, own, B.reply] at k1 k2 k3 k4 k5
    exact ⟨(congrArg (fun r : Waits.WaitRecord => { r with
        kind := (s.waits.waitAt t).kind, pause := (s.waits.waitAt t).pause
        queue := (s.waits.waitAt t).queue, direct := (s.waits.waitAt t).direct
        deadlines := (s.waits.waitAt t).deadlines }) k1 :), k2, k3, fun j _ => k4 j,
      (ite_eq_left hg).mpr ⟨call, k5⟩, (E.serving t).trans (by rw [B.reply]; rfl)⟩
  · have hut : u ≠ t := fun e => hne (e ▸ (threadOf_some ht).2)
    obtain ⟨o1, o2⟩ := B.others u hut
    have W := Ends.threadWithin (s0 := s0) (u := u) E rfl rfl S''.aligned (fun e he hx => by
      rcases among e he with rfl | ⟨he, -⟩
      · exact absurd hx.symm hut
      · obtain ⟨_, -, -, g, -⟩ := L.signalled e he; exact g) fun _ _ _ g => by
        rw [(Ends.reads E).1]; exact g
    refine ⟨?_, fun hk hk' => ⟨?_, fun hn => by omega⟩⟩
    · unfold threadWithin at W ⊢
      simp only [Waits.State.waitAt, Waits.State.registrationAt, o1, o2, B.reply, hc, hh] at W
      exact W
    · obtain ⟨e, he, rfl, -⟩ := Ends.of_ended E (x := u) (by rw [kind]; exact hk) hk'
      obtain ⟨he, -⟩ := (among e he).resolve_left fun hx => hut (by rw [hx])
      obtain ⟨r, hr, hn, -, -, -, hq⟩ := L.signalled e he
      have hn := (liveNotification_eq_named _).symm.trans hn
      refine mayEnd_signal S hp.2.2.2.2.1 hg hr hn hu ?_
      rw [SlotKept.queuesOf (E0.kept e.thread fun hx => by
        obtain ⟨a, ha, hx⟩ := List.mem_map.1 hx
        rw [hm a ha] at hx; exact hut hx.symm)] at hq
      rwa [Waits.WaitStateLemmas.queuesOf_congr
        (congrArg (fun r : Waits.ThreadSlot => r.wait.kind) o1 :)
        (congrArg (fun r : Waits.ThreadSlot => r.wait.source) o1 :)
        (congrArg (fun r : Waits.ThreadSlot => r.wait.deadline) o1 :)
        fun j => by simp only [Waits.State.registrationAt, o1]] at hq

end Krepi.Proofs.Lifecycle.WritesLeaveLemmas
