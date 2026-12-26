module

public import Krepi.Proofs.Waits.WaitKeysLemmas
public import Krepi.Proofs.Waits.Refinement.WordSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: a thread that joins its queues one by one, and the entries of a wait and of a wait set

`Joined s₀ s₁ s t js`: in `s₁` the wait of thread `t` has begun, and in `s` the thread has also
joined the queues `js`. The next queue has the keys that it has in `s₀` (`Joined.append`), also
for the notification at each position of the wait set (`Joined.source`); `blockSources_eq` and
`blockSourcesKeys_eq` are the block of a wait set by position.

The entries `wait`, `wait_set_add`, `wait_set_remove` and `wait_set_wait` of the specification,
and their keys, as equations with the checks as conditions, in the order of the code.
-/

@[expose] public section

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Spec.Waits
open Krepi.Statements.Waits (NoticesCurrent)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEntryLemmas Krepi.Proofs.Waits.WaitKeysLemmas
open Krepi.Proofs.Waits.Refinement.NoticesLemmas

namespace Krepi.Proofs.Waits.Refinement.SpecLemmas

variable {s s' s₀ s₁ : State} {t : Nat} {q : Queue} {js : List Queue} {p : Party}
  {d now n h : UInt64} {f : Found} {queued : List Bool}

/-! ## The notifications of a wait set by position -/

/-- The notification slot that position `p` of the wait set of thread `t` registers. -/
def slotAt (s : State) (t p : Nat) : Option Nat :=
  (s.registrationAt t p).bind fun r =>
    if r.source.kind = .notification then some r.source.object.slot.toNat else none

/-- The state `s` once thread `t` has joined the queue of the position `p` that `s₀` has. -/
def joinAt (s₀ s : State) (t p : Nat) : State :=
  match slotAt s₀ t p with
  | some i => s.append (.waiters i) t
  | none => s

/-- The keys of that queue. -/
def joinKeysAt (s : State) (t p : Nat) : List Key :=
  match slotAt s t p with
  | some i => s.appendKeys (.waiters i)
  | none => []

/-- The queues of the positions below `p`. -/
def queuesBelow (s : State) (t p : Nat) : List Queue :=
  ((List.range p).filterMap (slotAt s t)).map .waiters

theorem slotAt_congr (h : ∀ p, (s'.registrationAt t p).map (·.source) =
    (s.registrationAt t p).map (·.source)) : slotAt s' t = slotAt s t := by
  have e : ∀ x : State, slotAt x t = fun p => ((x.registrationAt t p).map (·.source)).bind
      fun a => if a.kind = .notification then some a.object.slot.toNat else none := fun x => by
    funext p; unfold slotAt; cases x.registrationAt t p <;> rfl
  rw [e, e]; simp only [h]

theorem sourceSlots_eq : s.sourceSlots t = (List.range 4).filterMap (slotAt s t) := by
  unfold State.sourceSlots State.positionsWith
  rw [List.filterMap_filter]
  refine congrArg (List.filterMap · (List.range 4)) (funext fun p => ?_)
  unfold slotAt
  cases s.registrationAt t p <;> simp

theorem blockSources_eq : s.blockSources t d =
    (List.range 4).foldl (joinAt s · t ·) (s.startWait t .waitSet none [] d) := by
  rw [State.blockSources, sourceSlots_eq, List.foldl_filterMap]
  refine congrArg (List.foldl · _ _) (funext fun x => funext fun p => ?_)
  unfold joinAt; cases slotAt s t p <;> rfl

theorem blockSourcesKeys_eq : s.blockSourcesKeys t d =
    s.startKeys t d ++ (List.range 4).flatMap (joinKeysAt s t) := by
  rw [State.blockSourcesKeys, sourceSlots_eq]
  refine congrArg _ ?_
  induction List.range 4 with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ← ih, joinKeysAt]
    cases slotAt s t p <;> rfl

/-! ## The queues of a wait that has begun -/

/-- `s₁` is `s₀` with the wait of thread `t` begun, and `s` is `s₁` once the thread has joined
the queues `js`. -/
structure Joined (s₀ s₁ s : State) (t : Nat) (js : List Queue) : Prop where
  base : Chained s₀
  idle : (s₀.waitAt t).kind = .none
  slots : slotAt s t = slotAt s₀ t
  core : SameCore s₁ s
  chained : Chained s
  notices : NoticesCurrent s
  queue : ∀ q, q ≠ .deadlines → s.queue q = s₀.queue q ++ if q ∈ js then [t] else []

/-- The beginning of a wait on notifications that resolve, before the first queue. -/
theorem joined_start {k : WaitKind} {src : Option ObjectRef} {es : List EntryRef}
    (hw : s.WellFormed) (hs : Settled s) (hN : NoticesCurrent s) (hp : s.PartyRuns p)
    (hk : k ≠ .none)
    (hi : ∀ i, Joins s p.thread.slot.toNat k src (.waiters i) → i < s.notifications.length)
    (h1 : k = .notification → ∀ r, src = some r → isOk (s.table.resolve r .notification) = true)
    (h2 : k = .waitSet → ∀ j < WAIT_SET_SOURCES, ∀ x,
      s.registrationAt p.thread.slot.toNat j = some x → x.source.kind = .notification →
        isOk (s.table.resolve x.source.object .notification) = true) :
    let t := p.thread.slot.toNat
    Joined s (s.startWait t k src es d) (s.startWait t k src es d) t [] ∧
      ∀ q, Joins s t k src q → q ∈ (s.startWait t k src es d).queuesOf t := by
  have hc := startWait_core s p.thread.slot.toNat k src es d
  obtain ⟨g1, g2, g3, -⟩ :=
    startWait_effect es d hw hs (hw.2.2.1 ▸ partyRuns_lt hp) hp.2.1 hk fun
      | .waiters i, h => decide_eq_true (hi i h)
      | .direct i, h => decide_eq_true (hi i (.inl h))
  refine ⟨⟨chained_of_settled hw hs, hp.2.1, slotAt_congr fun j => ?_, .refl _, g1,
    noticesCurrent_core hc (noticesCurrent_opened hN h1 h2), fun q hq => ?_⟩, g3⟩
  · rw [hc.sources, registrationAt_opened]
  · rw [g2 q hq, ite_eq_right List.not_mem_nil, List.append_nil]

/-- The beginning of a wait on the notification that a lookup gives. -/
theorem joined_notification (hw : s.WellFormed) (hs : Settled s) (hN : NoticesCurrent s)
    (hp : s.PartyRuns p) (hf : s.caps.lookupFor p.process h .wait = .ok f) :
    let t := p.thread.slot.toNat
    let s₁ := s.startWait t .notification (some f.object) [f.entry] d
    Joined s s₁ s₁ t [] ∧ .waiters f.object.slot.toNat ∈ s₁.queuesOf t ∧
      .direct f.object.slot.toNat ∈ s₁.queuesOf t := by
  obtain ⟨hr, hi⟩ := lookupFor_notification hf rfl
  rw [← hw.2.1] at hi
  obtain ⟨g1, g2⟩ := joined_start (k := .notification) (src := some f.object) (es := [f.entry])
    (d := d) hw hs hN hp nofun (fun | _, .inl ⟨_, rfl⟩ => hi)
    (fun _ r e => Option.some.inj e ▸ isOk_of_resolved hr) nofun
  exact ⟨g1, g2 (.waiters _) (.inl ⟨rfl, rfl⟩), g2 (.direct _) ⟨rfl, rfl⟩⟩

/-- The beginning of a wait on a wait set whose check has found nothing. -/
theorem joined_sources (hw : s.WellFormed) (hs : s.Holds) (hN : NoticesCurrent s)
    (hp : s.PartyRuns p) (he : (s.checkSources p queued).isEmpty = true) :
    let t := p.thread.slot.toNat
    let s₁ := s.startWait t .waitSet none [] d
    Joined s s₁ s₁ t [] ∧ (s.sourceSlots t).Nodup ∧
      ∀ i ∈ s.sourceSlots t, i < s.notifications.length ∧ .waiters i ∈ s₁.queuesOf t := by
  have hl := fun j hj r hr => (checkSources_empty he j hj r hr).1
  obtain ⟨h1, h2⟩ := sources_live hw hs.2.2.2.1 hs.2.2.2.2.2.1 hp hl
  obtain ⟨g1, g2⟩ := joined_start (k := .waitSet) (src := none) (es := []) (d := d) hw
    (holds_iff.1 hs).1 hN hp nofun (fun | i, .inr ⟨_, h⟩ => h2 i h) nofun
    fun _ j hj x hx hk => isOk_of_resolved (source_live hw hs.2.2.2.1 hp hj hx hk (hl j hj x hx))
  exact ⟨g1, h1, fun i hi => ⟨h2 i hi, g2 (.waiters i) (.inr ⟨rfl, hi⟩)⟩⟩

/-- The next queue of the thread: its keys are those that it has before the wait. -/
theorem Joined.append (g : Joined s₀ s₁ s t js) (hq : q ∈ s₁.queuesOf t) (hd : q ≠ .deadlines)
    (hn : q ∉ js) : q ∈ s.queuesOf t ∧ s.appendKeys q = s₀.appendKeys q ∧
      Joined s₀ s₁ (s.append q t) t (js ++ [q]) := by
  have e : s.queue q = s₀.queue q := by rw [g.queue q hd, ite_eq_right hn, List.append_nil]
  have hq' : q ∈ s.queuesOf t := g.core.queuesOf t ▸ hq
  have a := g.chained.append hq' fun ht =>
    kind_of_mem_queuesOf (g.base.member q t (e ▸ ht)) g.idle
  refine ⟨hq', ?_, g.base, g.idle, (slotAt_congr (a.core.sources t)).trans g.slots,
    g.core.trans a.core, a.chained, noticesCurrent_core a.core g.notices, fun x hx => ?_⟩
  · rw [appendKeys_eq (g.chained.chain q), appendKeys_eq (g.base.chain q), e]
  · by_cases hxq : x = q
    · subst hxq
      rw [a.queue, e, ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
    · rw [a.others x hxq, g.queue x hx]
      simp only [List.mem_append, List.mem_singleton, hxq, or_false]

/-- The step of position `j` of the block of a wait on a wait set. -/
theorem Joined.source {j : Nat} (g : Joined s₀ s₁ s t (queuesBelow s₀ t j)) (hj : j < 4)
    (hn : (s₀.sourceSlots t).Nodup) (hq : ∀ i ∈ s₀.sourceSlots t, .waiters i ∈ s₁.queuesOf t) :
    (∀ i, slotAt s₀ t j = some i →
      .waiters i ∈ s.queuesOf t ∧ s.appendKeys (.waiters i) = s₀.appendKeys (.waiters i)) ∧
      Joined s₀ s₁ (joinAt s₀ s t j) t (queuesBelow s₀ t (j + 1)) := by
  have e : queuesBelow s₀ t (j + 1) =
      queuesBelow s₀ t j ++ ((slotAt s₀ t j).map Queue.waiters).toList := by
    simp only [queuesBelow, List.range_succ, List.filterMap_append, List.map_append]
    cases h : slotAt s₀ t j <;> simp [h]
  rw [sourceSlots_eq] at hn hq
  rw [e, joinAt]
  cases hi : slotAt s₀ t j with
  | none => exact ⟨nofun, (List.append_nil _).symm ▸ g⟩
  | some i =>
    obtain ⟨h1, h2, h3⟩ := g.append (hq i (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, hi⟩))
      nofun fun hx => by
        obtain ⟨_, hk, he⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, hki⟩ := List.mem_filterMap.1 hk
        have hk := List.mem_range.1 hk
        rw [Queue.waiters.inj he] at hki
        have := eq_of_nodup_filterMap hn (List.mem_range.2 (Nat.lt_trans hk hj))
          (List.mem_range.2 hj) hki hi
        omega
    exact ⟨fun k hk => Option.some.inj hk ▸ ⟨h1, h2⟩, h3⟩

/-! ## `wait` -/

theorem wait_refused {y : Krepi.Spec.Capabilities.CapabilityError}
    (hf : s.caps.lookupFor p.process h .wait = .error y) :
    s.wait p h d now = .error (.ofCapability y) := by unfold State.wait; rw [hf]; rfl

section Wait

variable (hf : s.caps.lookupFor p.process h .wait = .ok f)
include hf

theorem wait_eq : s.wait p h d now =
    if passed d now = true then .ok (s, .results (.only .timeout))
    else if (s.notificationAt f.object.slot.toNat).word ≠ 0 then
      .ok (setWord s f.object.slot.toNat 0,
        .results ⟨.success, .bits (s.notificationAt f.object.slot.toNat).word⟩)
    else if (s.waitAt p.thread.slot.toNat).generation.toNat = GENERATION_LIMIT then
      .error .generationExhausted
    else .ok (s.blockWait p.thread.slot.toNat f d, .blocked) := by
  unfold State.wait
  rw [hf]
  change (if passed d now = true then _ else if _ then _ else if _ then _ else _) = _
  simp only [bne_iff_ne, beq_iff_eq]
  rfl

/-- The keys of a call that is not refused. -/
theorem waitKeys_eq {r : WaitReturn} (g : s.wait p h d now = .ok (s', r)) :
    s.waitKeys p h d now = match r with
      | .blocked => s.blockWaitKeys p.thread.slot.toNat f.object.slot.toNat d
      | .results _ => if passed d now = true then [] else
          [.notification f.object.slot.toNat] := by
  simp only [State.waitKeys, g, hf]
  cases r <;> rfl

end Wait

/-! ## The wait set -/

theorem waitSetAdd_eq {x : Source} : s.waitSetAdd p n x =
    if 4 ≤ n.toNat then .error .invalidPosition
    else if ((List.range 4).any fun j => decide (j ≠ n.toNat) &&
        (s.registrationAt p.thread.slot.toNat j).any (·.source.object == x.object)) = true then
      .error .duplicateSource
    else if (s.registrationAt p.thread.slot.toNat n.toNat).isSome = true then
      .error .positionOccupied
    else .ok (s.setRegistration p.thread.slot.toNat n.toNat (some ⟨x, .none⟩)) := by
  have e : ((s.positionsWith p.thread.slot.toNat (·.object == x.object)).any (· != n.toNat)) =
      (List.range 4).any fun j => decide (j ≠ n.toNat) &&
        (s.registrationAt p.thread.slot.toNat j).any (·.source.object == x.object) := by
    have hd : ∀ j, (j != n.toNat) = decide (j ≠ n.toNat) := fun j => by
      by_cases h : j = n.toNat <;> simp [h]
    rw [State.positionsWith, List.any_filter]
    simp only [hd, Bool.and_comm]
    rfl
  rw [← e]
  change (if 4 ≤ n.toNat then _ else if _ then _ else if _ then _ else _) = _
  rfl

theorem waitSetAddKeys_eq {x : Source} (g : s.waitSetAdd p n x = .ok s') :
    s.waitSetAddKeys p n x = [.thread p.thread.slot.toNat] := by
  simp only [State.waitSetAddKeys, g]; rfl

theorem waitSetRemove_eq : s.waitSetRemove p n =
    if 4 ≤ n.toNat then .error .invalidPosition
    else if (s.registrationAt p.thread.slot.toNat n.toNat).isNone = true then
      .error .positionEmpty
    else .ok (s.setRegistration p.thread.slot.toNat n.toNat none) := rfl

theorem waitSetRemoveKeys_eq (g : s.waitSetRemove p n = .ok s') :
    s.waitSetRemoveKeys p n = [.thread p.thread.slot.toNat] := by
  simp only [State.waitSetRemoveKeys, g]; rfl

theorem waitSetWait_eq : s.waitSetWait p d queued now =
    if ((List.range 4).any fun j => (s.registrationAt p.thread.slot.toNat j).isSome) = false then
      .error .emptyWaitSet
    else if passed d now = true then .ok (s, .results (.only .timeout))
    else if (s.checkSources p queued).isEmpty = false then
      .ok (s.clearPositions p.thread.slot.toNat (s.checkSources p queued).removed,
        .results ⟨.success, .report (s.checkSources p queued)⟩)
    else if (s.waitAt p.thread.slot.toNat).generation.toNat = GENERATION_LIMIT then
      .error .generationExhausted
    else .ok (s.blockSources p.thread.slot.toNat d, .blocked) := by
  have e : ((List.range 4).any fun j => (s.registrationAt p.thread.slot.toNat j).isSome) = false ↔
      (s.positionsWith p.thread.slot.toNat fun _ => true).isEmpty = true := by
    rw [State.positionsWith, List.isEmpty_iff, List.filter_eq_nil_iff, List.any_eq_false]
    refine forall₂_congr fun j _ => ?_
    cases s.registrationAt p.thread.slot.toNat j <;> simp
  simp only [e]
  change (if _ then _ else if _ then _ else if _ then _ else if _ then _ else _) = _
  simp only [Bool.not_eq_true', beq_iff_eq]
  rfl

end Krepi.Proofs.Waits.Refinement.SpecLemmas
