module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# Waits: the write entries taken apart

For each of the thirteen write entries, `<entry>_ok` says what a call that
succeeds gives: the slot that its reference names, the checks that passed,
and on each path the new state and the result as equations, with the ends and
the beginnings of waits (`endWait`, `startWait`, `blockWait`,
`blockSources`), `clearPositions` and `addBits` left folded, so that a proof
about an entry never unfolds its `do` block. The state is any state: no
invariant is a premise.

`drain` is taken apart in two steps, `drain_ok` by the wait that it ends and
`drained_notification`, `drained_endpoint` for that wait; `expireOne_ok` gives
the completion of one transaction of the expiry, and `expireOne_end` on a
well-formed state where the invariants hold the end of the wait that it makes.
`checkSource_ok` is the read entry whose source `wait_set_add` takes.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitEntryLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas

variable {s s' : State} {t : ObjectRef} {p : Party} {d now : UInt64}

/-! ## `signal` -/

/-- The notification slot that a signal names is that of a live
notification. -/
theorem resolveSignal_ok {target : SignalTarget} {i : Nat} (h : s.resolveSignal target = .ok i) :
    ∃ n, s.resolveNotification n = .ok i := by
  cases target with
  | handle p hd =>
    simp only [State.resolveSignal] at h
    split at h
    · rename_i f hf
      simp only [Except.ok.injEq] at h
      exact ⟨f.object, h ▸ (lookupFor_notification hf rfl).1⟩
    · exact absurd h (by simp)
  | reference n => exact ⟨n, h⟩

/-- `signal`: the bits in the word, and the end of the wait of the first direct
waiter with the whole word, which becomes 0; without one, the end of the wait
of the first thread of the waiter queue with its report; without a waiter
nothing more. -/
theorem signal_ok {target : SignalTarget} {bits : UInt64} {r : Option ObjectRef}
    (h : s.signal target bits = .ok (s', r)) :
    ∃ i, s.resolveSignal target = .ok i ∧ i < s.table.capacity .notification ∧ bits ≠ 0 ∧
      ((∃ u, (s.notificationAt i).direct.first = some u ∧
          s' = ((s.addBits i bits).endWait u
            (some ⟨.success, .bits ((s.addBits i bits).notificationAt i).word⟩) none
              []).modifyNotification i (fun n => { n with word := 0 }) ∧
          r = some (s.threadRef u)) ∨
        (∃ u, (s.notificationAt i).direct.first = none ∧
          (s.notificationAt i).waiters.first = some u ∧
          s' = (s.addBits i bits).endWait u
            (some ⟨.success, .report ((s.addBits i bits).reportOf u [] [])⟩) none [] ∧
          r = some (s.threadRef u)) ∨
        (s.notificationAt i).direct.first = none ∧ (s.notificationAt i).waiters.first = none ∧
          s' = s.addBits i bits ∧ r = none) := by
  unfold State.signal at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hb
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain ⟨n, hn⟩ := resolveSignal_ok hi
  refine ⟨i, hi, (resolveNotification_ok hn).2, by simpa using hb, ?_⟩
  cases hd : (s.notificationAt i).direct.first with
  | some u =>
    simp only [hd, exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨u, rfl, h.1.symm, h.2.symm⟩
  | none => cases hq : (s.notificationAt i).waiters.first with
    | some u =>
      simp only [hd, hq, exc_pure_ok, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨u, rfl, rfl, h.1.symm, h.2.symm⟩)
    | none =>
      simp only [hd, hq, exc_pure_ok, Prod.mk.injEq] at h
      exact Or.inr (Or.inr ⟨rfl, rfl, h.1.symm, h.2.symm⟩)

/-! ## `wait` and `sleep` -/

/-- `wait`: the lookup, which names a live notification; then `Timeout` for a
deadline that has passed, the word at once when it is not 0, or the block of
the caller. -/
theorem wait_ok {hd : UInt64} {r : WaitReturn} (h : s.wait p hd d now = .ok (s', r)) :
    ∃ f, s.caps.lookupFor p.process hd .wait = .ok f ∧
      s.resolveNotification f.object = .ok f.object.slot.toNat ∧
      f.object.slot.toNat < s.table.capacity .notification ∧
      (passed d now = true ∧ s' = s ∧ r = .results (.only .timeout) ∨
        passed d now = false ∧ (s.notificationAt f.object.slot.toNat).word ≠ 0 ∧
          s' = s.modifyNotification f.object.slot.toNat (fun n => { n with word := 0 }) ∧
          r = .results ⟨.success, .bits (s.notificationAt f.object.slot.toNat).word⟩ ∨
        passed d now = false ∧ (s.notificationAt f.object.slot.toNat).word = 0 ∧
          (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
          s' = s.blockWait p.thread.slot.toNat f d ∧ r = .blocked) := by
  unfold State.wait at h
  obtain ⟨f, hf, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at hf
  obtain ⟨hn, hi⟩ := lookupFor_notification hf rfl
  refine ⟨f, hf, hn, hi, ?_⟩
  dsimp only at h
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hp, h.1.symm, h.2.symm⟩
  rename_i hp
  split at h
  · rename_i hz
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr (Or.inl ⟨by simpa using hp, by simpa using hz, h.1.symm, h.2.symm⟩)
  rename_i hz
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hg
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  exact Or.inr (Or.inr ⟨by simpa using hp, by simpa using hz, by simpa using hg, h.1.symm,
    h.2.symm⟩)

/-- `sleep`: success at once for a time that is not later than `now`, or the
block of the caller. -/
theorem sleep_ok {r : WaitReturn} (h : s.sleep p d now = .ok (s', r)) :
    d.toNat ≤ now.toNat ∧ s' = s ∧ r = .results (.only .success) ∨
      now.toNat < d.toNat ∧
        (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
        s' = s.startWait p.thread.slot.toNat .sleep none [] d ∧ r = .blocked := by
  unfold State.sleep at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hp, h.1.symm, h.2.symm⟩
  rename_i hp
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hg
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  exact Or.inr ⟨Nat.lt_of_not_le hp, by simpa using hg, h.1.symm, h.2.symm⟩

/-! ## The wait set -/

/-- `check_source`: the position is one of the wait set, and the source is that
of the capability that the handle names, looked up for its kind. -/
theorem checkSource_ok {k hd : UInt64} {x : Source} (h : s.checkSource p k hd = .ok x) :
    k.toNat < WAIT_SET_SOURCES ∧
      ∃ f, s.caps.lookupFor p.process hd (s.sourceKind p hd).use = .ok f ∧
        x = ⟨s.sourceKind p hd, f.object, f.entry⟩ := by
  unfold State.checkSource at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hk
  obtain ⟨f, hf, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at hf
  exact ⟨Nat.lt_of_not_le hk, f, hf, (exc_pure_ok.1 h).symm⟩

/-- `wait_set_add`: the position is one of the wait set and free, no position
registers the object of the source, and the source is registered there, in no
queue. -/
theorem waitSetAdd_ok {k : UInt64} {x : Source} (h : s.waitSetAdd p k x = .ok s') :
    k.toNat < WAIT_SET_SOURCES ∧ s.registrationAt p.thread.slot.toNat k.toNat = none ∧
      (∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat j = some r →
        r.source.object ≠ x.object) ∧
      s' = s.setRegistration p.thread.slot.toNat k.toNat (some ⟨x, .none⟩) := by
  unfold State.waitSetAdd at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h1
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h2
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h3
  have hf : s.registrationAt p.thread.slot.toNat k.toNat = none := by simpa using h3
  refine ⟨Nat.lt_of_not_le h1, hf, fun j hj r hr he => h2 (List.any_eq_true.2
    ⟨j, mem_positionsWith.2 ⟨hj, r, hr, by simpa using he⟩, ?_⟩), (exc_pure_ok.1 h).symm⟩
  rw [bne_iff_ne]
  rintro rfl
  rw [hf] at hr
  cases hr

/-- `wait_set_remove`: the position is one of the wait set and holds a
registration, which is cleared. -/
theorem waitSetRemove_ok {k : UInt64} (h : s.waitSetRemove p k = .ok s') :
    k.toNat < WAIT_SET_SOURCES ∧
      (∃ r, s.registrationAt p.thread.slot.toNat k.toNat = some r) ∧
      s' = s.setRegistration p.thread.slot.toNat k.toNat none := by
  unfold State.waitSetRemove at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h1
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h2
  exact ⟨Nat.lt_of_not_le h1, Option.ne_none_iff_exists'.1 (by simpa using h2),
    (exc_pure_ok.1 h).symm⟩

/-- A source is not removed exactly when the lookup of its capability
succeeds. -/
theorem sourceRemoved_eq_false {x : Source} : s.sourceRemoved p x = false ↔
    ∃ f, s.caps.lookupFor p.process (handleOf x.entry) x.kind.use = .ok f := by
  unfold State.sourceRemoved
  cases s.caps.lookupFor p.process (handleOf x.entry) x.kind.use <;> simp [isOk]

/-- An empty report of a wait set names no position as removed or ready: the
capability of every source is found, the word of a notification is 0 and no
call is queued on an endpoint. -/
theorem checkSources_empty {queued : List Bool} (h : (s.checkSources p queued).isEmpty = true) :
    ∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat j = some r →
      s.sourceRemoved p r.source = false ∧
        (r.source.kind = .notification → s.signalled r.source = false) ∧
        (r.source.kind = .endpoint → queued.getD j false = false) := by
  simp only [Report.isEmpty, State.checkSources, Bool.and_eq_true, List.isEmpty_iff,
    List.filter_eq_nil_iff, mem_positions] at h
  intro j hj r hr
  have h1 := h.1 j hj
  have h2 : s.sourceRemoved p r.source = false := by
    rw [Bool.eq_false_iff]
    intro hx
    have : j ∈ s.positionsWith p.thread.slot.toNat (s.sourceRemoved p) :=
      mem_positionsWith.2 ⟨hj, r, hr, hx⟩
    rw [h.2] at this
    cases this
  simp only [hr, Option.any_some, h2, Bool.not_false, Bool.true_and, Bool.not_eq_true] at h1
  exact ⟨h2, fun hk => by simpa only [hk] using h1, fun hk => by simpa only [hk] using h1⟩

/-- `wait_set_wait`: the wait set holds a registration; then `Timeout` for a
deadline that has passed, the report at once with the removed registrations
cleared, or the block of the caller, with no source removed or ready
(`checkSources_empty`). -/
theorem waitSetWait_ok {queued : List Bool} {r : WaitReturn}
    (h : s.waitSetWait p d queued now = .ok (s', r)) :
    (∃ j < WAIT_SET_SOURCES, ∃ x, s.registrationAt p.thread.slot.toNat j = some x) ∧
      (passed d now = true ∧ s' = s ∧ r = .results (.only .timeout) ∨
        passed d now = false ∧ (s.checkSources p queued).isEmpty = false ∧
          s' = s.clearPositions p.thread.slot.toNat (s.checkSources p queued).removed ∧
          r = .results ⟨.success, .report (s.checkSources p queued)⟩ ∨
        passed d now = false ∧ (s.checkSources p queued).isEmpty = true ∧
          (∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat j = some r →
            s.sourceRemoved p r.source = false ∧
              (r.source.kind = .notification → s.signalled r.source = false) ∧
              (r.source.kind = .endpoint → queued.getD j false = false)) ∧
          (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
          s' = s.blockSources p.thread.slot.toNat d ∧ r = .blocked) := by
  unfold State.waitSetWait at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h1
  refine ⟨?_, ?_⟩
  · rw [List.isEmpty_iff] at h1
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h1
    obtain ⟨hl, x, hx, -⟩ := mem_positionsWith.1 hj
    exact ⟨j, hl, x, hx⟩
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hp, h.1.symm, h.2.symm⟩
  rename_i hp
  split at h
  · rename_i he
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr (Or.inl ⟨by simpa using hp, by simpa using he, h.1.symm, h.2.symm⟩)
  rename_i he
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hg
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  have he' : (s.checkSources p queued).isEmpty = true := by simpa using he
  exact Or.inr (Or.inr ⟨by simpa using hp, he', checkSources_empty he', by simpa using hg,
    h.1.symm, h.2.symm⟩)

/-! ## `begin`, `deliver` and `complete` -/

/-- `begin`: the thread is live, without a wait and a pause, the deadline has
not passed, and the wait of the IPC component begins with its endpoint and
its entries. -/
theorem begin_ok {k : IpcWait} {ep : ObjectRef} {e : EntryRef} {x : Option EntryRef}
    (h : s.begin t k ep e x d now = .ok s') :
    s.resolveThread t = .ok t.slot.toNat ∧ (s.waitAt t.slot.toNat).kind = .none ∧
      (s.waitAt t.slot.toNat).pause = none ∧ passed d now = false ∧
      (s.waitAt t.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
      s' = s.startWait t.slot.toNat k.kind (some ep) (e :: x.toList) d := by
  unfold State.begin at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hc
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hg
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
  exact ⟨hi, hc.1.1, hc.1.2, hc.2, by simpa using hg, (exc_pure_ok.1 h).symm⟩

/-- `deliver`: the thread is live and waits in a call, whose record keeps its
first entry. -/
theorem deliver_ok (h : s.deliver t = .ok s') :
    s.resolveThread t = .ok t.slot.toNat ∧ (s.waitAt t.slot.toNat).kind = .call ∧
      s' = s.modifyWait t.slot.toNat (fun w => { w with entries := w.entries.take 1 }) := by
  unfold State.deliver at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hk
  exact ⟨hi, by simpa using hk, (exc_pure_ok.1 h).symm⟩

/-- A wait is pending with a generation when its thread waits and its record
has that generation. -/
theorem pending_iff {i : Nat} {g : UInt64} : s.pending i g = true ↔
    (s.waitAt i).kind ≠ .none ∧ (s.waitAt i).generation = g := by
  simp [State.pending]

/-- `complete`: the thread is live; the wait that is pending with the
generation ends with the results, the pause and the removed positions of the
outcome, and otherwise nothing changes. -/
theorem complete_ok {g : UInt64} {o : Outcome} {r : Option ObjectRef}
    (h : s.complete t g o = .ok (s', r)) :
    s.resolveThread t = .ok t.slot.toNat ∧
      (s.pending t.slot.toNat g = true ∧
          s' = s.endWait t.slot.toNat (s.resultsOf t.slot.toNat o) o.pause
            (s.removedOf t.slot.toNat o) ∧ r = (if o.wakes then some t else none) ∨
        s.pending t.slot.toNat g = false ∧ s' = s ∧ r = none) := by
  unfold State.complete at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  refine ⟨hi, ?_⟩
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hp, h.1.symm, h.2.symm⟩
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr ⟨by simpa using hp, h.1.symm, h.2.symm⟩

/-! ## `source_ready` and `drain` -/

/-- A thread that waits on its wait set with an endpoint registered: the
position registers it. -/
theorem waitsOnEndpoint_some {i j : Nat} {ep : ObjectRef} (h : s.waitsOnEndpoint i ep = some j) :
    (s.waitAt i).kind = .waitSet ∧ j < WAIT_SET_SOURCES ∧
      ∃ r, s.registrationAt i j = some r ∧ r.source.kind = .endpoint ∧ r.source.object = ep := by
  unfold State.waitsOnEndpoint at h
  split at h
  · rename_i hk
    obtain ⟨hj, r, hr, hx⟩ := mem_positionsWith.1 (List.mem_of_head? h)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact ⟨by simpa using hk, hj, r, hr, hx⟩
  · cases h

/-- A thread without a position for an endpoint: it does not wait on its wait
set, or no position registers the endpoint. -/
theorem waitsOnEndpoint_none {i : Nat} {ep : ObjectRef} : s.waitsOnEndpoint i ep = none ↔
    ((s.waitAt i).kind = .waitSet → ∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt i j = some r →
      ¬(r.source.kind = .endpoint ∧ r.source.object = ep)) := by
  unfold State.waitsOnEndpoint
  by_cases hk : (s.waitAt i).kind = .waitSet
  · simp only [hk, beq_self_eq_true, ↓reduceIte, List.head?_eq_none_iff, true_imp_iff]
    constructor
    · intro h j hj r hr hx
      have : j ∈ s.positionsWith i (fun x => x.kind == .endpoint && x.object == ep) :=
        mem_positionsWith.2 ⟨hj, r, hr, by simp [hx.1, hx.2]⟩
      rw [h] at this
      cases this
    · intro h
      refine List.eq_nil_iff_forall_not_mem.2 fun j hj => ?_
      obtain ⟨hj, r, hr, hx⟩ := mem_positionsWith.1 hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      exact h j hj r hr hx
  · simp [hk]

/-- `source_ready`: the bound thread is live; its wait on its wait set with the
endpoint registered ends with that position ready, and otherwise nothing
changes. -/
theorem sourceReady_ok {ep b : ObjectRef} {r : Option ObjectRef}
    (h : s.sourceReady ep b = .ok (s', r)) :
    s.resolveThread b = .ok b.slot.toNat ∧
      ((∃ j, s.waitsOnEndpoint b.slot.toNat ep = some j ∧
          s' = s.endWait b.slot.toNat
            (some ⟨.success, .report (s.reportOf b.slot.toNat [j] [])⟩) none [] ∧ r = some b) ∨
        s.waitsOnEndpoint b.slot.toNat ep = none ∧ s' = s ∧ r = none) := by
  unfold State.sourceReady at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  refine ⟨hi, ?_⟩
  cases hj : s.waitsOnEndpoint b.slot.toNat ep with
  | some j =>
    simp only [hj, exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨j, rfl, h.1.symm, h.2.symm⟩
  | none =>
    simp only [hj, exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩

/-- `drain`: the end of the wait that `drained` names, on a wait set with the
position reported removed, a direct one with `PeerClosed`; or nothing. -/
theorem drain_ok {target : DrainTarget} {r : Option ObjectRef}
    (h : s.drain target = .ok (s', r)) :
    (∃ u j, s.drained target = .ok (some (u, some j)) ∧ s' = s.endRemoved u j ∧
        r = some (s.threadRef u)) ∨
      (∃ u, s.drained target = .ok (some (u, none)) ∧
        s' = s.endWait u (some (.only .peerClosed)) none [] ∧ r = some (s.threadRef u)) ∨
      s.drained target = .ok none ∧ s' = s ∧ r = none := by
  unfold State.drain at h
  obtain ⟨x, hx, h⟩ := exc_bind_ok.1 h
  rcases x with _ | ⟨u, _ | j⟩ <;> simp only [exc_pure_ok, Prod.mk.injEq] at h
  · exact Or.inr (Or.inr ⟨hx, h.1.symm, h.2.symm⟩)
  · exact Or.inr (Or.inl ⟨u, hx, h.1.symm, h.2.symm⟩)
  · exact Or.inl ⟨u, j, hx, h.1.symm, h.2.symm⟩

/-- The wait that a drain of a notification ends: the first of the waiter queue
of the live notification, on a wait set with the position that registers it;
none for an empty queue. -/
theorem drained_notification {n : ObjectRef} {x : Option (Nat × Option Nat)}
    (h : s.drained (.notification n) = .ok x) :
    s.resolveNotification n = .ok n.slot.toNat ∧
      n.slot.toNat < s.table.capacity .notification ∧
      ((∃ u j, x = some (u, some j) ∧ (s.notificationAt n.slot.toNat).waiters.first = some u ∧
          (s.waitAt u).kind = .waitSet ∧ s.positionOf u n.slot.toNat = some j) ∨
        (∃ u, x = some (u, none) ∧ (s.notificationAt n.slot.toNat).waiters.first = some u ∧
          ((s.waitAt u).kind = .waitSet → s.positionOf u n.slot.toNat = none)) ∨
        x = none ∧ (s.notificationAt n.slot.toNat).waiters.first = none) := by
  simp only [State.drained] at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, hl⟩ := resolveNotification_ok hi
  refine ⟨hi, hl, ?_⟩
  rw [exc_pure_ok] at h
  subst h
  cases hf : (s.notificationAt n.slot.toNat).waiters.first with
  | none => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | some u =>
    by_cases hk : (s.waitAt u).kind = .waitSet
    · cases hj : s.positionOf u n.slot.toNat with
      | some j => exact Or.inl ⟨u, j, by simp [hk, hj], rfl, hk, hj⟩
      | none => exact Or.inr (Or.inl ⟨u, by simp [hk, hj], rfl, fun _ => hj⟩)
    · exact Or.inr (Or.inl ⟨u, by simp [hk], rfl, fun h => absurd h hk⟩)

/-- The wait that a drain of an endpoint ends: that of the bound thread on its
wait set with the endpoint registered; none for a thread without such a wait
or that is not live. -/
theorem drained_endpoint {ep b : ObjectRef} {x : Option (Nat × Option Nat)}
    (h : s.drained (.endpoint ep b) = .ok x) :
    (∃ j, x = some (b.slot.toNat, some j) ∧ s.resolveThread b = .ok b.slot.toNat ∧
        s.waitsOnEndpoint b.slot.toNat ep = some j) ∨
      x = none ∧ (s.resolveThread b = .ok b.slot.toNat ∧
          s.waitsOnEndpoint b.slot.toNat ep = none ∨
        s.resolveThread b = .error .staleReference) := by
  simp only [State.drained] at h
  split at h
  · rename_i i hi
    obtain rfl := (resolveThread_ok hi).1
    simp only [Except.ok.injEq] at h
    subst h
    cases hj : s.waitsOnEndpoint b.slot.toNat ep with
    | some j => exact Or.inl ⟨j, rfl, hi, rfl⟩
    | none => exact Or.inr ⟨rfl, Or.inl ⟨hi, rfl⟩⟩
  · rename_i hi
    simp only [Except.ok.injEq] at h
    exact Or.inr ⟨h.symm, Or.inr hi⟩
  · cases h

/-! ## `unpause` and `cancel` -/

/-- `unpause`: the thread is live; a pause that names the entry is cleared, and
otherwise nothing changes. -/
theorem unpause_ok {e : EntryRef} {r : Option ObjectRef} (h : s.unpause t e = .ok (s', r)) :
    s.resolveThread t = .ok t.slot.toNat ∧
      ((s.waitAt t.slot.toNat).pause = some e ∧
          s' = s.modifyWait t.slot.toNat ({ · with pause := none }) ∧ r = some t ∨
        (s.waitAt t.slot.toNat).pause ≠ some e ∧ s' = s ∧ r = none) := by
  unfold State.unpause at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  refine ⟨hi, ?_⟩
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨by simpa using hp, h.1.symm, h.2.symm⟩
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inr ⟨by simpa using hp, h.1.symm, h.2.symm⟩

/-- `cancel`: the thread is live; its wait of this component ends without a
result, or its pause is cleared, or nothing changes for a wait of the IPC
component and for a thread without a wait or a pause. -/
theorem cancel_ok (h : s.cancel t = .ok s') :
    s.resolveThread t = .ok t.slot.toNat ∧
      (((s.waitAt t.slot.toNat).kind = .notification ∨ (s.waitAt t.slot.toNat).kind = .waitSet ∨
            (s.waitAt t.slot.toNat).kind = .sleep) ∧
          s' = s.endWait t.slot.toNat none none [] ∨
        (s.waitAt t.slot.toNat).kind = .none ∧ (s.waitAt t.slot.toNat).pause ≠ none ∧
          s' = s.modifyWait t.slot.toNat ({ · with pause := none }) ∨
        ((s.waitAt t.slot.toNat).kind = .none ∧ (s.waitAt t.slot.toNat).pause = none ∨
            (s.waitAt t.slot.toNat).kind = .call ∨ (s.waitAt t.slot.toNat).kind = .receive) ∧
          s' = s) := by
  unfold State.cancel at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  obtain rfl := (resolveThread_ok hi).1
  refine ⟨hi, ?_⟩
  cases hk : (s.waitAt t.slot.toNat).kind <;> simp only [hk, exc_pure_ok] at h
  case none =>
    cases hp : (s.waitAt t.slot.toNat).pause with
    | none => simp only [hp, Option.isSome_none] at h; simp [← h]
    | some e => simp only [hp, Option.isSome_some, ↓reduceIte] at h; simp [← h]
  all_goals simp [← h]

/-! ## The expiry -/

/-- One transaction of the expiry: the completion of the first wait of the
deadline table, whose deadline has passed. -/
theorem expireOne_ok {r : Option ObjectRef} (h : s.expireOne now = some (s', r)) :
    ∃ u, s.deadlines.first = some u ∧ passed (s.waitAt u).deadline now = true ∧
      s.complete (s.threadRef u) (s.waitAt u).generation
        (if (s.waitAt u).kind = .sleep then .success .none else .timeout) = .ok (s', r) := by
  unfold State.expireOne State.firstDeadline at h
  cases hf : s.deadlines.first with
  | none => simp [hf] at h
  | some u =>
    simp only [hf, Option.map_some] at h
    split at h
    · rename_i hp
      refine ⟨u, rfl, hp, ?_⟩
      simp only [Expiry.outcome, beq_iff_eq] at h
      generalize s.complete (s.threadRef u) (s.waitAt u).generation
        (if (s.waitAt u).kind = .sleep then .success .none else .timeout) = c at h ⊢
      cases c with
      | error e => simp [Except.toOption] at h
      | ok a => simpa [Except.toOption] using h
    · cases h

/-- The first thread of a queue of a chained state is in it, and a queue
without one is empty. -/
theorem first_eq (h : Chained s) (q : Queue) : (s.ends q).first = (s.queue q).head? := by
  rw [(h.chain q).ends]

/-- One transaction of the expiry on a well-formed state where the invariants
hold: the wait of the first thread of the deadline table ends, a sleep with
success and every other wait with `Timeout`, and its thread is given. -/
theorem expireOne_end {r : Option ObjectRef} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.expireOne now = some (s', r)) :
    ∃ u, s.deadlines.first = some u ∧ u < s.threadCapacity ∧ (s.waitAt u).kind ≠ .none ∧
      passed (s.waitAt u).deadline now = true ∧ s.resolveThread (s.threadRef u) = .ok u ∧
      s' = s.endWait u (some (.only (if (s.waitAt u).kind = .sleep then .success else .timeout)))
        none [] ∧ r = some (s.threadRef u) := by
  obtain ⟨u, hf, hp, hc⟩ := expireOne_ok h
  have hch := chained_of_settled hw (holds_iff.1 hs).1
  have hq : u ∈ s.queue .deadlines := List.mem_of_head? ((first_eq hch .deadlines).symm.trans hf)
  have hk := kind_of_mem_queuesOf (hch.member _ u hq)
  have hu := hch.lt hq
  have hm := hs.2.2.2.2.1 u hu
  simp only [State.kindMatches, Bool.or_eq_true, beq_iff_eq, hk, false_or, Bool.and_eq_true] at hm
  refine ⟨u, hf, hu, hk, hp, resolveThread_threadRef hu hm.1.1, ?_⟩
  have hsl := threadRef_slot hu
  rcases complete_ok hc with ⟨-, ⟨-, h1, h2⟩ | ⟨h1, -⟩⟩
  · rw [hsl] at h1
    by_cases hz : (s.waitAt u).kind = .sleep <;>
      simp only [hz, ↓reduceIte, State.resultsOf, Outcome.pause, State.removedOf,
        Outcome.wakes] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩
  · rw [hsl, Bool.eq_false_iff, ne_eq, pending_iff] at h1
    exact absurd ⟨hk, rfl⟩ h1

end Krepi.Proofs.Waits.WaitEntryLemmas
