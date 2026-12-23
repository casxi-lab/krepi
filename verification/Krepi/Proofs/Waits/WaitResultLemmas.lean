module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitStepLemmas

/-!
# Waits: one result for each wait

The property `OneResult`, one theorem for each of its parts and then the
whole, `oneResult`:

- `complete_result`: the first completion of a wait decides its result, and
  every later one changes nothing;
- `total_thread`, `total_notification`: the entries without an error;
- `blocked_iff`, `blocked_record`: a call begins a wait exactly when it
  blocks, with the kind, the source and the entries of its operation;
- `checkSource_iff`, `sources_iff`, `waitSetWait_finds`, `waitSetAdd_sources`
  and `waitSetRemove_registrations`: the wait set;
- `step_result`: what a step of any write entry leaves of a wait.

Only `blocked_iff` and `step_result` have the functional invariants as a
premise; the others hold on any state, some of them on a well-formed one, so
they use the effects of the end and of the beginning of a wait without its
queues (`EndCore`, `startWait_core`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitResultLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitEntryLemmas Krepi.Proofs.Waits.WaitSmallLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas Krepi.Proofs.Waits.WaitEndLemmas
open Krepi.Proofs.Waits.WaitStepLemmas

variable {s s' : State} {e : WriteEntry} {t : ObjectRef} {p : Party} {d now : UInt64}

/-! ## A completion -/

/-- `complete` of a live thread as an equation: the end of the wait that is
pending with the generation, and otherwise no change. -/
theorem complete_eq (hr : s.resolveThread t = .ok t.slot.toNat) (g : UInt64) (o : Outcome) :
    s.complete t g o = .ok (if s.pending t.slot.toNat g = true then
      (s.endWait t.slot.toNat (s.resultsOf t.slot.toNat o) o.pause (s.removedOf t.slot.toNat o),
        if o.wakes then some t else none) else (s, none)) := by
  unfold State.complete
  rw [hr]
  change (if s.pending t.slot.toNat g = true then _ else _) = _
  split <;> rfl

/-- The first completion of a wait decides its result: it ends the pending wait
of its generation with the results of its outcome, and any other completion, a
second one among them, changes nothing and gives none. -/
theorem complete_result {g : UInt64} {o : Outcome} {r : Option ObjectRef}
    (h : s.complete t g o = .ok (s', r)) :
    let i := t.slot.toNat
    let pending : Prop := (s.waitAt i).kind ≠ .none ∧ (s.waitAt i).generation = g
    let gives (p : Option EntryRef) (x : Option ObjectRef) : Prop :=
      (s'.waitAt i).pause = p ∧ r = x
    (¬ pending → s' = s ∧ r = none) ∧
      (pending → match (generalizing := false) o with
        | .success v => gives none (some t) ∧ EndedWith s s' i (some ⟨.success, v⟩)
        | .timeout => gives none (some t) ∧ EndedWith s s' i (some (.only .timeout))
        | .peerClosed => gives none (some t) ∧ EndedWith s s' i (some (.only .peerClosed))
        | .refused e => gives none (some t) ∧ EndedWith s s' i (some (.only (.refused e)))
        | .revoked x gone => gives (some x) none ∧
          if (s.waitAt i).kind = .waitSet then Reported s s' i (fun _ => false) gone
          else EndedWith s s' i (some (.only .revoked))
        | .cancelled => gives none none ∧ EndedWith s s' i none) ∧
      ∀ o', s'.complete t g o' = .ok (s', none) := by
  intro i pending gives
  have hpi : s.pending i g = true ↔ pending := pending_iff
  obtain ⟨hr, ⟨hp, hs', rfl⟩ | ⟨hp, rfl, rfl⟩⟩ := complete_ok h
  · have hc : EndCore s s' i _ _ _ := hs' ▸ endWait_core (hpi.1 hp).1 _ _ _
    refine ⟨fun hn => absurd (hpi.1 hp) hn, fun _ => ?_, fun o' => ?_⟩
    · cases o with
      | revoked x gone =>
        refine ⟨⟨hc.pause_self, rfl⟩, ?_⟩
        by_cases hk : (s.waitAt i).kind = .waitSet
        · rw [ite_eq_left hk]
          simp only [State.resultsOf, State.removedOf, i, show _ = _ from hk, beq_self_eq_true,
            ↓reduceIte] at hc
          exact endStep_reported hc (reports_removed ..)
        · rw [ite_eq_right hk]
          have hk' : ((s.waitAt t.slot.toNat).kind == .waitSet) = false := by simpa using hk
          simp only [State.resultsOf, State.removedOf, hk', Bool.false_eq_true, ↓reduceIte] at hc
          exact endStep_endedWith hc
      | _ => exact ⟨⟨hc.pause_self, rfl⟩, endStep_endedWith hc⟩
    · rw [complete_eq (by rw [hc.resolveThread]; exact hr), ite_eq_right fun h1 =>
        (pending_iff.1 h1).1 hc.kind_self]
  · refine ⟨fun _ => ⟨rfl, rfl⟩, fun hn => absurd (hpi.2 hn) (by simp [i, hp]), fun o' => ?_⟩
    rw [complete_eq hr, ite_eq_right (by simp [hp])]

/-! ## The entries without an error -/

/-- A drain has no error but that of the wait that it looks for. -/
theorem isOk_drain {target : DrainTarget} (h : isOk (s.drained target) = true) :
    isOk (s.drain target) = true := by
  unfold State.drain
  cases hd : s.drained target with
  | error e => rw [hd] at h; cases h
  | ok x => rcases x with _ | ⟨u, _ | j⟩ <;> rfl

/-- `complete`, `source_ready`, `drain` of an endpoint, `revoked`, `unpause` and
`cancel` have no error for a live thread. -/
theorem total_thread (h : isOk (s.resolveThread t) = true) :
    (∀ g o, isOk (s.complete t g o) = true) ∧
      (∀ ep, isOk (s.sourceReady ep t) = true ∧ isOk (s.drain (.endpoint ep t)) = true) ∧
      (∀ x, isOk (s.revoked t x) = true ∧ isOk (s.unpause t x) = true) ∧
      isOk (s.cancel t) = true := by
  have hr := isOk_resolveThread.1 h
  refine ⟨fun g o => by rw [complete_eq hr]; rfl, fun ep => ⟨?_, isOk_drain ?_⟩,
    fun x => ⟨?_, ?_⟩, ?_⟩
  · unfold State.sourceReady
    rw [hr]
    dsimp only [bind, Except.bind]
    split <;> rfl
  · simp only [State.drained, hr]; rfl
  · unfold State.revoked
    rw [hr]; rfl
  · unfold State.unpause
    rw [hr]
    dsimp only [bind, Except.bind]
    split <;> rfl
  · unfold State.cancel
    rw [hr]
    dsimp only [bind, Except.bind]
    split <;> rfl

/-- `drain` has no error for a live notification. -/
theorem total_notification {n : ObjectRef} (h : isOk (s.resolveNotification n) = true) :
    isOk (s.drain (.notification n)) = true := by
  refine isOk_drain ?_
  simp only [State.drained]
  cases hi : s.resolveNotification n with
  | error e => rw [hi] at h; cases h
  | ok i => rfl

/-! ## A call that blocks -/

/-- `wait`, `sleep` and `wait_set_wait` begin a wait of their caller exactly when
they block, with the deadline of the call. -/
theorem blocked_iff {r : WaitReturn} (hw : s.WellFormed) (hs : s.Holds) (hr : s.PartyRuns p)
    (h : (∃ hd, s.wait p hd d now = .ok (s', r)) ∨ s.sleep p d now = .ok (s', r) ∨
      ∃ queued, s.waitSetWait p d queued now = .ok (s', r)) :
    (r = .blocked ↔ Begun s s' p.thread.slot.toNat) ∧
      (r = .blocked → (s'.waitAt p.thread.slot.toNat).deadline = d) := by
  have quiet : ∀ {v}, r = .results v → ¬ Begun s s' p.thread.slot.toNat →
      (r = .blocked ↔ Begun s s' p.thread.slot.toNat) ∧
        (r = .blocked → (s'.waitAt p.thread.slot.toNat).deadline = d) := by
    rintro v rfl hn
    exact ⟨⟨(nomatch ·), fun hb => absurd hb hn⟩, (nomatch ·)⟩
  have begun : ∀ {k src es ws ds}, r = .blocked →
      BeginStep s s' p.thread.slot.toNat k src es d ws ds →
      (r = .blocked ↔ Begun s s' p.thread.slot.toNat) ∧
        (r = .blocked → (s'.waitAt p.thread.slot.toNat).deadline = d) := fun hb hg =>
    ⟨⟨fun _ => (beginStep_begun_iff hg).2 rfl, fun _ => hb⟩,
      fun _ => (beginStep_record hg).2.2.2.1⟩
  have same : s' = s → ¬ Begun s s' p.thread.slot.toNat := by
    rintro rfl hb; exact hb.2 hb.1
  rcases h with ⟨hd, h⟩ | h | ⟨queued, h⟩
  · obtain ⟨f, -, ⟨-, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨-, -, h2, h1⟩⟩ := wait_step hw hs hr h
    · exact quiet h2 (same h1)
    · exact quiet h2 (quiet_not_begun (quiet_words (e := .wait) h1.same))
    · exact begun h2 h1
  · obtain ⟨-, h1, h2⟩ | ⟨-, h2, h1⟩ := sleep_step hw hs hr h
    · exact quiet h2 (same h1)
    · exact begun h2 h1
  · obtain ⟨-, h1, h2⟩ | ⟨-, -, h2, -, h1⟩ | ⟨-, -, h2, h1⟩ := waitSetWait_step hw hs hr h
    · exact quiet h2 (same h1)
    · exact quiet h2 (quiet_not_begun h1)
    · exact begun h2 h1

/-- The record of a wait that begins, on any state: a wait of the kind
notification has the object and the entry that the lookup gives, a sleep and a
wait on a wait set neither. -/
theorem blocked_record (hw : s.WellFormed) (hr : s.PartyRuns p) :
    let w := s'.waitAt p.thread.slot.toNat
    (∀ h f, s.caps.lookupFor p.process h .wait = .ok f → s.wait p h d now = .ok (s', .blocked) →
        w.kind = .notification ∧ w.source = some f.object ∧ w.entries = [f.entry]) ∧
      (s.sleep p d now = .ok (s', .blocked) →
        w.kind = .sleep ∧ w.source = none ∧ w.entries = []) ∧
      ∀ queued, s.waitSetWait p d queued now = .ok (s', .blocked) →
        w.kind = .waitSet ∧ w.source = none ∧ w.entries = [] := by
  intro w
  have key : ∀ {k src es}, SameCore (opened s p.thread.slot.toNat k src es d) s' →
      w.kind = k ∧ w.source = src ∧ w.entries = es := fun h => by
    rw [h.kind, h.source, h.entries, waitAt_opened_self (hw.2.2.1 ▸ partyRuns_lt hr)]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun h f hf hb => ?_, fun hb => ?_, fun queued hb => ?_⟩
  · obtain ⟨f', hf', -, -, ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1, -⟩⟩ := wait_ok hb
    · cases h1
    · cases h1
    · cases hf.symm.trans hf'
      exact key (h1 ▸ blockWait_core ..)
  · obtain ⟨-, -, h1⟩ | ⟨-, -, h1, -⟩ := sleep_ok hb
    · cases h1
    · exact key (h1 ▸ startWait_core ..)
  · obtain ⟨-, ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, -, h1, -⟩⟩ := waitSetWait_ok hb
    · cases h1
    · cases h1
    · exact key (h1 ▸ blockSources_core ..)

/-! ## The wait set -/

/-- The kind for which `check_source` looks a handle up is that of its
capability, so a lookup that succeeds for a kind fixes it. -/
theorem sourceKind_of_lookup {hd : UInt64} {k : SourceKind} {f : Found}
    (h : s.caps.lookupFor p.process hd k.use = .ok f) : s.sourceKind p hd = k := by
  obtain ⟨x, hx, hep, hst, -, hk, -⟩ := lookupFor_ok h
  have hv : s.caps.view p.process (Krepi.Spec.Capabilities.Handle.slot hd) = x := by
    simp only [Krepi.Spec.Capabilities.State.view, hx, hep, beq_self_eq_true, ↓reduceIte]
  simp only [State.sourceKind, hv, Krepi.Spec.Capabilities.Entry.filled, hst, hk, Bool.true_and]
  cases k <;> rfl

/-- `check_source` gives a source exactly for a position of the wait set and a
handle whose lookup, with the right of its kind, gives its object and its
entry. -/
theorem checkSource_iff {i hd : UInt64} {x : Source} : s.checkSource p i hd = .ok x ↔
    i.toNat < WAIT_SET_SOURCES ∧ ∃ f, s.caps.lookupFor p.process hd x.kind.use = .ok f ∧
      x.object = f.object ∧ x.entry = f.entry := by
  refine ⟨fun h => ?_, fun ⟨hi, f, hf, ho, he⟩ => ?_⟩
  · obtain ⟨hi, f, hf, rfl⟩ := checkSource_ok h
    exact ⟨hi, f, hf, rfl, rfl⟩
  · unfold State.checkSource
    dsimp only
    rw [ite_eq_right (Nat.not_le.2 hi), sourceKind_of_lookup hf, hf]
    change Except.ok (Source.mk x.kind f.object f.entry) = _
    rw [← ho, ← he]

/-- `sources` gives, by position, exactly the registered endpoints that are
live. -/
theorem sources_iff (s : State) (p : Party) : (s.sources p).length = WAIT_SET_SOURCES ∧
    ∀ i ep, (s.sources p)[i]? = some (some ep) ↔ i < WAIT_SET_SOURCES ∧
      isOk (s.table.resolve ep .endpoint) = true ∧
      (s.registrationAt p.thread.slot.toNat i).any (fun x =>
        x.source.kind == .endpoint && x.source.object == ep) = true := by
  refine ⟨by simp [State.sources, positions], fun i ep => ?_⟩
  by_cases hi : i < WAIT_SET_SOURCES
  · have h1 : positions[i]? = some i := List.getElem?_range hi
    simp only [State.sources, List.getElem?_map, h1, Option.map_some, Option.some.injEq, hi,
      true_and]
    cases s.registrationAt p.thread.slot.toNat i with
    | none => simp
    | some r =>
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq]
      refine ⟨fun h => ?_, ?_⟩
      · split at h
        · rename_i hc
          cases h
          exact ⟨hc.2, hc.1, rfl⟩
        · cases h
      · rintro ⟨h2, h3, rfl⟩
        rw [ite_eq_left ⟨h3, h2⟩]
  · have h1 : positions[i]? = none :=
      List.getElem?_eq_none (by simpa [positions] using Nat.le_of_not_lt hi)
    simp [State.sources, h1, hi]

/-- The report with which a wait on a wait set checks its sources is what it
finds. -/
theorem checkSources_finds (s : State) (p : Party) (queued : List Bool) :
    Finds s p queued (s.checkSources p queued) := by
  delta Finds
  intro live at'
  have e : ∀ (i : Nat) (x : Source), (!s.sourceRemoved p x &&
      match x.kind with
      | .notification => s.signalled x
      | .endpoint => queued.getD i false) = (live x &&
        if x.kind == .notification then (s.notificationAt x.object.slot.toNat).word != 0
        else queued.getD i false) := fun i x => by
    rw [show (!s.sourceRemoved p x) = live x from Bool.not_not _]
    cases hk : x.kind <;> simp [State.signalled, hk]
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, positionsWith_pairwise .., fun i =>
    ⟨List.mem_filter.trans (and_congr mem_positions Iff.rfl),
      List.mem_filter.trans (and_congr mem_positions ?_)⟩⟩
  exact Iff.of_eq (congrArg (fun f => (s.registrationAt p.thread.slot.toNat i).any f = true)
    (funext fun r : Registration => e i r.source))

/-- A wait on a wait set whose deadline has not passed returns at once with the
report of what it finds, the removed registrations alone cleared, and blocks
with every registration kept when it finds nothing. -/
theorem waitSetWait_finds {queued : List Bool} {r : WaitReturn} (hp : passed d now = false)
    (h : s.waitSetWait p d queued now = .ok (s', r)) : ∃ rep, Finds s p queued rep ∧
      if rep = ⟨[], []⟩ then r = .blocked ∧
        ∀ i, (s'.registrationAt p.thread.slot.toNat i).map (·.source) =
          (s.registrationAt p.thread.slot.toNat i).map (·.source)
      else r = .results ⟨.success, .report rep⟩ ∧
        ∀ i, s'.registrationAt p.thread.slot.toNat i =
          if i ∈ rep.removed then none else s.registrationAt p.thread.slot.toNat i := by
  refine ⟨_, checkSources_finds s p queued, ?_⟩
  have he : (s.checkSources p queued).isEmpty = true ↔ s.checkSources p queued = ⟨[], []⟩ := by
    rcases s.checkSources p queued with ⟨a, b⟩
    simp [Report.isEmpty]
  obtain ⟨-, ⟨h1, -⟩ | ⟨-, h1, rfl, rfl⟩ | ⟨-, h1, -, -, rfl, rfl⟩⟩ := waitSetWait_ok h
  · rw [hp] at h1; cases h1
  · rw [ite_eq_right fun h2 => by rw [he.2 h2] at h1; cases h1]
    exact ⟨rfl, fun i => by rw [registrationAt_clearPositions]; simp⟩
  · rw [ite_eq_left (he.1 h1)]
    exact ⟨rfl, fun i => by rw [(blockSources_core ..).sources, registrationAt_opened]⟩

/-- `wait_set_add` writes its source at its position and keeps the others. -/
theorem waitSetAdd_sources {i : UInt64} {x : Source} (hw : s.WellFormed) (hr : s.PartyRuns p)
    (h : s.waitSetAdd p i x = .ok s') (q : Nat) :
    (s'.registrationAt p.thread.slot.toNat q).map (·.source) =
      if q = i.toNat then some x
      else (s.registrationAt p.thread.slot.toNat q).map (·.source) := by
  obtain ⟨hi, -, -, rfl⟩ := waitSetAdd_ok h
  rw [registrationAt_setRegistration]
  by_cases hq : q = i.toNat
  · rw [ite_eq_left ⟨rfl, hq, hw.2.2.1 ▸ partyRuns_lt hr,
      (thread_shape hw _).2.2.2.2.1 ▸ hi⟩, ite_eq_left hq]
    rfl
  · rw [ite_eq_right fun h1 => hq h1.2.1, ite_eq_right hq]

/-- `wait_set_remove` clears its position and keeps the others. -/
theorem waitSetRemove_registrations {i : UInt64} (h : s.waitSetRemove p i = .ok s') (q : Nat) :
    s'.registrationAt p.thread.slot.toNat q =
      if q = i.toNat then none else s.registrationAt p.thread.slot.toNat q := by
  obtain ⟨-, ⟨r, hr⟩, rfl⟩ := waitSetRemove_ok h
  rw [registrationAt_setRegistration]
  by_cases hq : q = i.toNat
  · rw [ite_eq_left ⟨rfl, hq, lt_of_registration hr⟩, ite_eq_left hq]
  · rw [ite_eq_right fun h1 => hq h1.2.1, ite_eq_right hq]

/-! ## A step of any write entry -/

/-- What a step of any write entry leaves of the wait of a thread: the results,
a wait that stays pending, the generation and the registrations, each but for
the entries that the property names. -/
theorem step_result (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s') (t : Nat) :
    ((s.waitAt t).kind = .none ∨ accepted s t = false ∨ e = .cancel →
        (s'.threadAt t).results = (s.threadAt t).results) ∧
      ((s.waitAt t).kind ≠ .none → (s'.waitAt t).kind ≠ .none → Keeps s s' t ∧
        ((s'.waitAt t).entries = (s.waitAt t).entries ∨
          e = .deliver ∧ (s'.waitAt t).entries = (s.waitAt t).entries.take 1)) ∧
      (Begun s s' t → (s'.waitAt t).form = .six ∧
        (s'.waitAt t).generation.toNat = (s.waitAt t).generation.toNat + 1) ∧
      (¬ Begun s s' t → (s'.waitAt t).generation = (s.waitAt t).generation) ∧
      ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source) ∨
        (e = .waitSetAdd ∧ s.registrationAt t p = none) ∨
        (e ∈ [WriteEntry.waitSetRemove, .waitSetWait, .complete, .drain] ∧
          s'.registrationAt t p = none) := by
  rcases step_cases hw hs h with q | ⟨u, r, p, gone, q⟩ | ⟨u, k, src, es, d, ws, ds, q⟩
  · refine ⟨fun _ => q.results t, fun hk _ => ⟨quiet_keeps q hk, q.entries t⟩,
      fun hb => absurd hb (quiet_not_begun q), fun _ => (q.fields t).2.2.1, fun j => ?_⟩
    rcases q.sources t j with h1 | ⟨-, h1 | ⟨h1, h2⟩⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr ⟨?_, h2⟩)
      revert h1; cases e <;> decide
  · refine ⟨fun h1 => ?_, fun _ h2 => ?_, fun hb => absurd hb (ends_not_begun q.toEnds),
      fun _ => (q.fields t).2.2.1, fun j => ?_⟩
    · by_cases ht : t = u
      · subst ht
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 q.waits
        · exact q.results.trans (writeResults_refused h1 r)
        · rw [q.results, q.silent h1]; rfl
      · exact (q.keeps t ht).2.2.2.2.2.2.2
    · exact ⟨q.keeps t fun ht => h2 (ht ▸ q.kind), .inl (q.fields t).2.1⟩
    · by_cases ht : t = u
      · subst ht
        have h1 := q.sources j
        by_cases hj : j ∈ gone
        · refine .inr (.inr ⟨?_, by simpa [hj] using h1⟩)
          have := q.removed (List.ne_nil_of_mem hj)
          revert this; cases e <;> decide
        · exact .inl (by simpa [hj] using h1)
      · exact .inl ((q.keeps t ht).2.2.2.2.2.2.1 j)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := beginStep_thread q.toBeginStep t
    exact ⟨fun _ => h1, fun hk _ => ⟨(h2 hk).1, .inl (h2 hk).2⟩, h3, h4, fun j => .inl (h5 j)⟩

/-! ## The property -/

/-- `OneResult` holds. -/
theorem oneResult : OneResult :=
  ⟨fun _ _ _ _ _ _ h => complete_result h,
    fun _ _ h => total_thread h,
    fun _ _ h => total_notification h,
    fun _ _ _ _ _ _ hw hs hr h => blocked_iff hw hs hr h,
    fun _ _ _ _ _ hw hr => blocked_record hw hr,
    fun _ _ _ _ _ => checkSource_iff,
    sources_iff,
    fun _ _ _ _ _ _ _ hp h => waitSetWait_finds hp h,
    fun _ _ _ _ _ hw hr h => waitSetAdd_sources hw hr h,
    fun _ _ _ _ h => waitSetRemove_registrations h,
    fun _ _ _ hw hs h => step_result hw hs h⟩

end Krepi.Proofs.Waits.WaitResultLemmas
