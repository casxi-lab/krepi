module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitEntryLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# Waits: the paths that neither begin nor end a wait

The writes of the entries that change no queue, each with its whole effect
(`<path>_step`) and the state after it well-formed with every functional
invariant (`<path>_holds`):

- of one thread slot (`SlotStep`): `wait_set_add`, `wait_set_remove`, the
  registrations that `wait_set_wait` clears as it returns at once
  (`clearPositions`), `deliver`, and the pause that `unpause` and `cancel`
  clear (`clearPause`);
- of the word of one notification (`WordStep`): the word that `wait` takes at
  once (`takeWord`) and the bits of a signal (`addBits`).

`SlotStep.holds` and `WordStep.holds` are the general statements, for a write
of a slot of a thread without a wait of this component and for a write of a
word beside which no direct waiter waits or that is 0.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitSmallLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas (getD_set)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitEntryLemmas

variable {s s' : State} {t : Nat} {y : ThreadSlot} {p : Party}

/-! ## A write of one thread slot that changes no queue -/

/-- States with equal ends and links have equal queues. -/
theorem queue_congr (hc : s'.threadCapacity = s.threadCapacity) (he : s'.ends = s.ends)
    (hl : s'.links = s.links) : s'.queue = s.queue := by
  have key : ∀ q n x, s'.queueFrom q n x = s.queueFrom q n x := fun q n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; cases x <;> simp only [State.queueFrom, hl, ih]
  funext q; simp only [State.queue, key, hc, he]

/-- A write of thread slot `t` alone, which then is `y`, whose record differs
from the old one in its entries and its pause at most: every queue, the queues
of every thread and all links are as they were. -/
structure SlotStep (s s' : State) (t : Nat) (y : ThreadSlot) : Prop where
  caps : s'.caps = s.caps
  bounds : s'.bounds = s.bounds
  notifications : s'.notifications = s.notifications
  deadlines : s'.deadlines = s.deadlines
  threads : s'.threads.length = s.threads.length
  slot : s'.threadAt t = y
  others : ∀ x, x ≠ t → s'.threadAt x = s.threadAt x
  record : y.wait = { s.waitAt t with entries := y.wait.entries, pause := y.wait.pause }
  queuesOf : s'.queuesOf = s.queuesOf
  links : s'.links = s.links
  queue : s'.queue = s.queue

/-- `modifyThread` that keeps the record but for its entries and its pause, and
the registrations of a thread that waits on its wait set, changes no queue. -/
theorem modifyThread_step {f : ThreadSlot → ThreadSlot} (ht : t < s.threads.length)
    (hw : (f (s.threadAt t)).wait = { s.waitAt t with
      entries := (f (s.threadAt t)).wait.entries, pause := (f (s.threadAt t)).wait.pause })
    (hr : (s.waitAt t).kind = .waitSet →
      (f (s.threadAt t)).registrations = (s.threadAt t).registrations) :
    SlotStep s (s.modifyThread t f) t (f (s.threadAt t)) := by
  have hs : (s.modifyThread t f).threadAt t = f (s.threadAt t) := by
    rw [threadAt_modifyThread, ite_eq_left ⟨rfl, ht⟩]
  have ho := fun x (hx : x ≠ t) => threadAt_modifyThread_ne s f hx
  have hs' : (s.modifyThread t f).waitAt t = { s.waitAt t with
      entries := (f (s.threadAt t)).wait.entries, pause := (f (s.threadAt t)).wait.pause } := by
    rw [State.waitAt, hs]; exact hw
  have hr' : (s.waitAt t).kind = .waitSet →
      (s.modifyThread t f).registrationAt t = s.registrationAt t := fun hk => by
    funext j; simp only [State.registrationAt, hs, hr hk]
  have hl : (s.modifyThread t f).links = s.links := by
    funext q x
    by_cases hx : x = t
    · subst hx
      cases q with
      | waiters i =>
        simp only [State.links, hs']
        by_cases hk : (s.waitAt x).kind = .waitSet
        · have hp := positionsWith_congr (s := s) (s' := s.modifyThread x f) (t := x)
            fun j => by rw [hr' hk]
          simp only [State.positionOf, hp, hr' hk]
        · simp [hk]
      | direct i => simp only [State.links, hs']
      | deadlines => simp only [State.links, hs']
    · exact links_congr (ho x hx) q
  refine ⟨rfl, rfl, rfl, rfl, (modifyThread_frame s t f).2.2.2.2, hs, ho, hw, ?_, hl,
    queue_congr rfl (by funext q; cases q <;> rfl) hl⟩
  funext x
  by_cases hx : x = t
  · subst hx
    simp only [State.queuesOf, hs']
    cases hk : (s.waitAt x).kind <;> simp only []
    rw [sourceSlots_congr (s := s) (s' := s.modifyThread x f) fun j => by rw [hr' hk]]
  · exact queuesOf_congr (by simp only [State.waitAt, ho x hx])
      (by simp only [State.waitAt, ho x hx]) (by simp only [State.waitAt, ho x hx])
      fun j => by simp only [State.registrationAt, ho x hx]

/-- The fields of every record that a write of one slot keeps: all but the
entries and the pause. -/
theorem SlotStep.fields (h : SlotStep s s' t y) (x : Nat) :
    (s'.waitAt x).kind = (s.waitAt x).kind ∧ (s'.waitAt x).source = (s.waitAt x).source ∧
      (s'.waitAt x).generation = (s.waitAt x).generation ∧
      (s'.waitAt x).deadline = (s.waitAt x).deadline ∧ (s'.waitAt x).form = (s.waitAt x).form ∧
      (s'.waitAt x).queue = (s.waitAt x).queue ∧ (s'.waitAt x).direct = (s.waitAt x).direct ∧
      (s'.waitAt x).deadlines = (s.waitAt x).deadlines := by
  by_cases hx : x = t
  · subst hx
    have : s'.waitAt x = { s.waitAt x with entries := y.wait.entries, pause := y.wait.pause } := by
      rw [State.waitAt, h.slot]; exact h.record
    simp only [this, and_self]
  · simp only [State.waitAt, h.others x hx, and_self]

/-- The images of the positions of a wait set are distinct when no two
positions have the same. -/
theorem nodup_positions {α : Type} {f : Nat → Option α} : (positions.filterMap f).Nodup ↔
    ∀ a < WAIT_SET_SOURCES, ∀ b < WAIT_SET_SOURCES, ∀ c, f a = some c → f b = some c → a = b := by
  refine ⟨fun h a ha b hb c h1 h2 =>
    eq_of_nodup_filterMap h (mem_positions.2 ha) (mem_positions.2 hb) h1 h2, fun h => ?_⟩
  refine List.pairwise_filterMap.2 (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
  exact fun ha hb hl c h1 c' h2 he =>
    Nat.ne_of_lt hl (h _ (mem_positions.1 ha) _ (mem_positions.1 hb) c h1 (he ▸ h2))

/-- A write of the slot of a thread without a wait, or of the entries of a call
of which one is left, keeps the state well-formed and the functional
invariants, when the new slot is shaped, has no new pause, and its
registrations are old ones or name their capabilities without links, with
distinct objects. -/
theorem SlotStep.holds (h : SlotStep s s' t y) (hw : s.WellFormed) (hs : s.Holds)
    (hy : y.shaped s.threadCapacity = true)
    (hk : (s.waitAt t).kind = .none ∨ (s.waitAt t).kind = .call ∧ y.wait.entries ≠ [])
    (hp : y.wait.pause = none ∨ y.wait.pause = (s.waitAt t).pause)
    (hr : ∀ j r, y.registrations.getD j none = some r →
      s.registrationAt t j = some r ∨ r.links = .none ∧ s.sourceNamed r.source = true)
    (hd : (positions.filterMap fun j =>
      (y.registrations.getD j none).map (·.source.object)).Nodup) :
    s'.WellFormed ∧ s'.Holds := by
  have htab : s'.table = s.table := congrArg (·.objects) h.caps
  have hcap : s'.threadCapacity = s.threadCapacity := by simp only [State.threadCapacity, htab]
  have hn : s'.notificationAt = s.notificationAt := by
    funext i; simp only [State.notificationAt, h.notifications]
  have hends : s'.ends = s.ends := by
    funext q; cases q <;> simp only [State.ends, hn, h.deadlines]
  have hname : s'.sourceNamed = s.sourceNamed := by
    funext x; simp only [State.sourceNamed, h.caps]
  have hreg : ∀ j, s'.registrationAt t j = y.registrations.getD j none := fun j => by
    rw [State.registrationAt, h.slot]
  have hreg' : ∀ x, x ≠ t → s'.registrationAt x = s.registrationAt x := fun x hx => by
    funext j; simp only [State.registrationAt, h.others x hx]
  have hl : ∀ q, s'.linked q = s.linked q := fun q => by
    simp only [State.linked, h.queue, hends, h.links, hcap, h.queuesOf]
  have hkind := fun x => (h.fields x).1
  have hdl := fun x => (h.fields x).2.2.2.1
  have hdir := fun x => (h.fields x).2.2.2.2.2.2.1
  have hdls := fun x => (h.fields x).2.2.2.2.2.2.2
  have hws : (s.waitAt t).kind ≠ .waitSet := by rcases hk with hk | ⟨hk, -⟩ <;> simp [hk]
  obtain ⟨hq, hdq, hdt, hrl, hkm, hsd, hz, hps⟩ := hs
  refine ⟨wellFormed_of (by rw [h.caps]; exact hw.1)
    (by rw [h.notifications, htab]; exact hw.2.1) (by rw [h.threads, hcap]; exact hw.2.2.1)
    (fun i => by rw [hn, hcap]; exact notification_shape hw i) (fun x => ?_)
    (by rw [h.deadlines, hcap]; exact hw.2.2.2.2.2), ?_, ?_, ?_, fun x hx j hj => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, fun x hx hpx => ?_⟩
  · rw [hcap]
    by_cases e : x = t
    · subst e; rw [h.slot]; exact hy
    · rw [h.others x e]; exact shaped_threadAt hw x
  · simp only [State.WaiterQueuesLinked, hl, htab, hcap, h.queuesOf]; exact hq
  · simp only [State.DirectQueuesLinked, hl, htab, hcap, h.queue, hkind, hdir]; exact hdq
  · simp only [State.DeadlinesLinked, hl, hcap, h.queue, h.queuesOf, hdl, hdls]; exact hdt
  · rw [hcap] at hx
    have ho := hrl x hx j hj
    by_cases e : x = t
    · subst e
      rw [hreg]
      cases hj' : y.registrations.getD j none with
      | none => rfl
      | some r =>
        simp only [Option.all_some, hkind, hname]
        rcases hr j r hj' with h1 | ⟨h1, h2⟩
        · simpa only [h1, Option.all_some] using ho
        · simp [h1, h2]
    · simp only [hreg' x e, hkind, hname]; exact ho
  · rw [hcap] at hx
    have ho := hkm x hx
    simp only [State.kindMatches, State.resolveThread, State.threadRef, htab, hkind,
      (h.fields x).2.1, (h.fields x).2.2.2.2.1, (h.fields x).2.2.2.2.2.1, hdl] at ho ⊢
    by_cases e : x = t
    · subst e
      rcases hk with hk | ⟨hk, he⟩
      · simp [hk]
      · have he' : (s'.waitAt x).entries ≠ [] := by rw [State.waitAt, h.slot]; exact he
        simp only [hk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at ho ⊢
        exact ho.imp id fun h => ⟨h.1, h.2.1, he'⟩
    · rw [show (s'.waitAt x).entries = (s.waitAt x).entries by
        simp only [State.waitAt, h.others x e]]
      exact ho
  · rw [hcap] at hx
    by_cases e : x = t
    · subst e
      exact ⟨by simpa only [hreg] using hd, fun hx => absurd ((hkind x).symm.trans hx) hws⟩
    · rw [hkind, sourceSlots_congr (s := s) (s' := s') fun j => by rw [hreg' x e], hreg' x e]
      exact hsd x hx
  · simp only [State.DirectWaitsOnZero, htab, hn]; exact hz
  · rw [hcap] at hx
    rw [hkind]
    by_cases e : x = t
    · subst e
      rw [State.waitAt, h.slot] at hpx
      rcases hp with hp | hp
      · exact absurd hp hpx
      · exact hps x hx (hp ▸ hpx)
    · rw [State.waitAt, h.others x e] at hpx; exact hps x hx hpx

/-- `SlotStep.holds` for a slot whose registrations are old ones, some of them
cleared. -/
theorem SlotStep.holds_of_sub (h : SlotStep s s' t y) (hw : s.WellFormed) (hs : s.Holds)
    (hk : (s.waitAt t).kind = .none ∨ (s.waitAt t).kind = .call ∧ y.wait.entries ≠ [])
    (hp : y.wait.pause = none ∨ y.wait.pause = (s.waitAt t).pause)
    (he : y.wait.entries.length ≤ 2) (hlen : y.registrations.length = WAIT_SET_SOURCES)
    (hr : ∀ j r, y.registrations.getD j none = some r → s.registrationAt t j = some r)
    (ht : t < s.threadCapacity) : s'.WellFormed ∧ s'.Holds := by
  have hsh := thread_shape hw t
  refine h.holds hw hs (shaped_iff.2 ⟨he, ?_, ?_, ?_, hlen, fun j r hj =>
    hsh.2.2.2.2.2 j r (hr j r hj)⟩) hk hp (fun j r hj => Or.inl (hr j r hj)) ?_
  · rw [h.record]; exact hsh.2.1
  · rw [h.record]; exact hsh.2.2.1
  · rw [h.record]; exact hsh.2.2.2.1
  · refine nodup_positions.2 fun a ha b hb c h1 h2 => ?_
    simp only [Option.map_eq_some_iff] at h1 h2
    obtain ⟨r1, h1, e1⟩ := h1
    obtain ⟨r2, h2, e2⟩ := h2
    exact nodup_positions.1 (hs.2.2.2.2.2.1 t ht).1 a ha b hb c (by simp [hr a r1 h1, e1])
      (by simp [hr b r2 h2, e2])

/-! ## The registrations -/

/-- The thread of a party that runs has a slot. -/
theorem partyRuns_lt (hp : s.PartyRuns p) : p.thread.slot.toNat < s.threadCapacity :=
  (resolveThread_ok (isOk_resolveThread.1 hp.1)).2.1

/-- The source that `check_source` gives names the object and the kind of its
capability, and its entry is of the table of the caller's process, at a
generation that a handle holds. -/
theorem checkSource_named {k hd : UInt64} {x : Source} (h : s.checkSource p k hd = .ok x) :
    s.sourceNamed x = true ∧
      x.entry.generation.toNat ≤ Krepi.Spec.Capabilities.TABLE_GENERATION_MAX ∧
      x.entry.process = p.process.slot ∧ x.entry.epoch = p.process.generation := by
  obtain ⟨-, f, hf, rfl⟩ := checkSource_ok h
  obtain ⟨e, he, -, -, hg, hk, -, rfl⟩ := lookupFor_ok hf
  have hsl : (UInt16.ofNat (Krepi.Spec.Capabilities.Handle.slot hd)).toNat =
      Krepi.Spec.Capabilities.Handle.slot hd :=
    UInt16.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [State.sourceNamed, Krepi.Spec.Capabilities.State.deref?,
      Krepi.Spec.Capabilities.refAt, hsl, he, hk]
  · simp only [Krepi.Spec.Capabilities.refAt, hg, Krepi.Spec.Capabilities.Handle.generation,
      Krepi.Spec.Capabilities.HANDLE_SLOTS, Krepi.Spec.Capabilities.TABLE_GENERATION_MAX]
    have := hd.toNat_lt
    omega

/-- `wait_set_add` writes one registration, without links, into the slot of the
caller. -/
theorem waitSetAdd_step {k : UInt64} {x : Source} (hw : s.WellFormed) (hp : s.PartyRuns p)
    (h : s.waitSetAdd p k x = .ok s') :
    SlotStep s s' p.thread.slot.toNat { s.threadAt p.thread.slot.toNat with
      registrations := (s.threadAt p.thread.slot.toNat).registrations.set k.toNat
        (some ⟨x, .none⟩) } := by
  obtain ⟨-, -, -, rfl⟩ := waitSetAdd_ok h
  exact modifyThread_step (hw.2.2.1 ▸ partyRuns_lt hp) rfl
    fun hk => absurd (hp.2.1.symm.trans hk) (by decide)

/-- `wait_set_add` of a source that `check_source` gave keeps the state
well-formed and the functional invariants. -/
theorem waitSetAdd_holds {k hd : UInt64} {x : Source} (hw : s.WellFormed) (hs : s.Holds)
    (hp : s.PartyRuns p) (hx : s.checkSource p k hd = .ok x) (h : s.waitSetAdd p k x = .ok s') :
    s'.WellFormed ∧ s'.Holds := by
  obtain ⟨hk, -, hne, -⟩ := waitSetAdd_ok h
  obtain ⟨hnm, hg, -⟩ := checkSource_named hx
  have hsh := thread_shape hw p.thread.slot.toNat
  have key : ∀ j r, ((s.threadAt p.thread.slot.toNat).registrations.set k.toNat
      (some ⟨x, .none⟩)).getD j none = some r → j = k.toNat ∧ r = ⟨x, .none⟩ ∨
        s.registrationAt p.thread.slot.toNat j = some r := fun j r hj => by
    rw [getD_set] at hj
    split at hj
    · rename_i hc; exact Or.inl ⟨hc.1, (Option.some.inj hj).symm⟩
    · exact Or.inr hj
  refine (waitSetAdd_step hw hp h).holds hw hs (shaped_iff.2 ⟨hsh.1, hsh.2.1, hsh.2.2.1,
    hsh.2.2.2.1, by rw [List.length_set]; exact hsh.2.2.2.2.1, fun j r hj => ?_⟩)
    (Or.inl hp.2.1) (Or.inr rfl) (fun j r hj => ?_) ?_
  · rcases key j r hj with ⟨-, rfl⟩ | h1
    · simpa [Registration.shaped, Links.shaped, Links.none] using hg
    · exact hsh.2.2.2.2.2 j r h1
  · rcases key j r hj with ⟨-, rfl⟩ | h1
    · exact Or.inr ⟨rfl, hnm⟩
    · exact Or.inl h1
  · refine nodup_positions.2 fun a ha b hb c h1 h2 => ?_
    simp only [Option.map_eq_some_iff] at h1 h2
    obtain ⟨r1, h1, e1⟩ := h1
    obtain ⟨r2, h2, e2⟩ := h2
    rcases key a r1 h1 with ⟨ha', rfl⟩ | h1 <;> rcases key b r2 h2 with ⟨hb', rfl⟩ | h2
    · rw [ha', hb']
    · exact absurd (e2.trans e1.symm) (hne b hb r2 h2)
    · exact absurd (e1.trans e2.symm) (hne a ha r1 h1)
    · exact nodup_positions.1 (hs.2.2.2.2.2.1 _ (partyRuns_lt hp)).1 a ha b hb c
        (by simp [h1, e1]) (by simp [h2, e2])

/-- `wait_set_remove` clears one position of the slot of the caller. -/
theorem waitSetRemove_step {k : UInt64} (hw : s.WellFormed) (hp : s.PartyRuns p)
    (h : s.waitSetRemove p k = .ok s') :
    SlotStep s s' p.thread.slot.toNat { s.threadAt p.thread.slot.toNat with
      registrations := (s.threadAt p.thread.slot.toNat).registrations.set k.toNat none } := by
  obtain ⟨-, -, rfl⟩ := waitSetRemove_ok h
  exact modifyThread_step (hw.2.2.1 ▸ partyRuns_lt hp) rfl
    fun hk => absurd (hp.2.1.symm.trans hk) (by decide)

/-- `wait_set_remove` keeps the state well-formed and the functional
invariants. -/
theorem waitSetRemove_holds {k : UInt64} (hw : s.WellFormed) (hs : s.Holds) (hp : s.PartyRuns p)
    (h : s.waitSetRemove p k = .ok s') : s'.WellFormed ∧ s'.Holds := by
  have hsh := thread_shape hw p.thread.slot.toNat
  refine (waitSetRemove_step hw hp h).holds_of_sub hw hs (Or.inl hp.2.1) (Or.inr rfl) hsh.1
    (by rw [List.length_set]; exact hsh.2.2.2.2.1) (fun j r hj => ?_) (partyRuns_lt hp)
  rw [getD_set] at hj
  split at hj
  · cases hj
  · exact hj

/-- The registrations after `clearPositions`. -/
theorem registrationAt_clearPositions (s : State) (t : Nat) (l : List Nat) (x j : Nat) :
    (s.clearPositions t l).registrationAt x j =
      if x = t ∧ j ∈ l then none else s.registrationAt x j := by
  induction l generalizing s with
  | nil => simp [State.clearPositions]
  | cons k l ih =>
    have h1 : (s.setRegistration t k none).registrationAt x j =
        if x = t ∧ j = k then none else s.registrationAt x j := by
      rw [registrationAt_setRegistration]
      by_cases hc : x = t ∧ j = k
      · obtain ⟨rfl, rfl⟩ := hc
        cases hr : s.registrationAt x j with
        | none => simp
        | some r => simp [lt_of_registration hr]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
    have h2 : (s.clearPositions t (k :: l)) = (s.setRegistration t k none).clearPositions t l := rfl
    rw [h2, ih, h1]
    by_cases hx : x = t <;> by_cases hj : j = k <;> by_cases hm : j ∈ l <;> simp [hx, hj, hm]

/-- `clearPositions` as one write of the slot of its thread. -/
theorem clearPositions_eq (s : State) (t : Nat) (l : List Nat) (ht : t < s.threads.length) :
    s.clearPositions t l = s.modifyThread t fun x =>
      { x with registrations := l.foldl (fun rs j => rs.set j none) x.registrations } := by
  induction l generalizing s with
  | nil =>
    have : s.threads.set t (s.threadAt t) = s.threads := by
      rw [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        Option.getD_some, List.set_getElem_self]
    simp only [State.clearPositions, State.modifyThread, List.foldl_nil, this]
  | cons k l ih =>
    have h2 : (s.clearPositions t (k :: l)) = (s.setRegistration t k none).clearPositions t l := rfl
    rw [h2, ih _ (by rw [(setRegistration_frame s t k none).2.2.2.2]; exact ht)]
    have h3 : (s.setRegistration t k none).threadAt t = { s.threadAt t with
        registrations := (s.threadAt t).registrations.set k none } := by
      rw [State.setRegistration, threadAt_modifyThread, ite_eq_left ⟨rfl, ht⟩]
    simp only [State.modifyThread, h3]
    simp only [State.setRegistration, State.modifyThread, List.set_set, List.foldl_cons]

/-- `clearPositions` for a thread that does not wait on its wait set writes its
slot alone, with those positions free (`registrationAt_clearPositions`). -/
theorem clearPositions_step (l : List Nat) (ht : t < s.threads.length)
    (hk : (s.waitAt t).kind ≠ .waitSet) :
    SlotStep s (s.clearPositions t l) t { s.threadAt t with
      registrations := l.foldl (fun rs j => rs.set j none) (s.threadAt t).registrations } := by
  rw [clearPositions_eq s t l ht]
  exact modifyThread_step ht rfl fun h => absurd h hk

/-- `clearPositions` for a thread without a wait keeps the state well-formed and
the functional invariants. -/
theorem clearPositions_holds (l : List Nat) (hw : s.WellFormed) (hs : s.Holds)
    (ht : t < s.threadCapacity) (hk : (s.waitAt t).kind = .none) :
    (s.clearPositions t l).WellFormed ∧ (s.clearPositions t l).Holds := by
  have h := clearPositions_step (s := s) (t := t) l (hw.2.2.1 ▸ ht) (by simp [hk])
  have hsh := thread_shape hw t
  have hlen : ∀ (l : List Nat) (rs : List (Option Registration)),
      (l.foldl (fun rs j => rs.set j none) rs).length = rs.length := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih => intro rs; rw [List.foldl_cons, ih, List.length_set]
  refine h.holds_of_sub hw hs (Or.inl hk) (Or.inr rfl) hsh.1 ((hlen l _).trans hsh.2.2.2.2.1)
    (fun j r hj => ?_) ht
  have h1 := registrationAt_clearPositions s t l t j
  rw [State.registrationAt, h.slot, hj] at h1
  split at h1
  · cases h1
  · exact h1.symm

/-! ## The entries of a call and the pause -/

/-- `deliver` writes the entries of the record of the caller alone. -/
theorem deliver_step {c : ObjectRef} (hw : s.WellFormed) (h : s.deliver c = .ok s') :
    SlotStep s s' c.slot.toNat { s.threadAt c.slot.toNat with
      wait := { s.waitAt c.slot.toNat with
        entries := (s.waitAt c.slot.toNat).entries.take 1 } } := by
  obtain ⟨hr, hk, rfl⟩ := deliver_ok h
  exact modifyThread_step (hw.2.2.1 ▸ (resolveThread_ok hr).2.1) rfl fun _ => rfl

/-- `deliver` keeps the state well-formed and the functional invariants. -/
theorem deliver_holds {c : ObjectRef} (hw : s.WellFormed) (hs : s.Holds)
    (h : s.deliver c = .ok s') : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨hr, hk, -⟩ := deliver_ok h
  have ht := (resolveThread_ok hr).2.1
  have hm := hs.2.2.2.2.1 _ ht
  simp only [State.kindMatches, hk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hm
  have hne : (s.waitAt c.slot.toNat).entries ≠ [] := (hm.resolve_left (by decide)).2.2
  have hsh := thread_shape hw c.slot.toNat
  refine (deliver_step hw h).holds_of_sub hw hs (Or.inr ⟨hk, ?_⟩) (Or.inr rfl)
    (Nat.le_trans (List.length_take_le ..) (by decide)) hsh.2.2.2.2.1 (fun j r hj => hj) ht
  simpa using hne

/-- Clearing a pause writes the record of its thread alone. -/
theorem clearPause_step (ht : t < s.threads.length) :
    SlotStep s (s.modifyWait t ({ · with pause := none })) t
      { s.threadAt t with wait := { s.waitAt t with pause := none } } :=
  modifyThread_step ht rfl fun _ => rfl

/-- Clearing the pause of a thread, by `unpause` or `cancel`, keeps the state
well-formed and the functional invariants. -/
theorem clearPause_holds (hw : s.WellFormed) (hs : s.Holds) (hp : (s.waitAt t).pause ≠ none) :
    (s.modifyWait t ({ · with pause := none })).WellFormed ∧
      (s.modifyWait t ({ · with pause := none })).Holds := by
  have ht := lt_of_pause hp
  have hsh := thread_shape hw t
  exact (clearPause_step ht).holds_of_sub hw hs
    (Or.inl (hs.2.2.2.2.2.2.2 t (hw.2.2.1 ▸ ht) hp)) (Or.inl rfl) hsh.1 hsh.2.2.2.2.1
    (fun j r hj => hj) (hw.2.2.1 ▸ ht)

/-- `unpause` keeps the state well-formed and the functional invariants. -/
theorem unpause_holds {c : ObjectRef} {e : EntryRef} {r : Option ObjectRef} (hw : s.WellFormed)
    (hs : s.Holds) (h : s.unpause c e = .ok (s', r)) : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨-, ⟨hp, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := unpause_ok h
  · exact clearPause_holds hw hs (by simp [hp])
  · exact ⟨hw, hs⟩

/-! ## The word of a notification -/

/-- A write of the word of notification slot `i`, which then is `w`: all else,
the queues among it, is as it was (`SameButWords`). -/
structure WordStep (s s' : State) (i : Nat) (w : UInt64) : Prop where
  same : SameButWords s s'
  word : (s'.notificationAt i).word = w
  others : ∀ j, j ≠ i → s'.notificationAt j = s.notificationAt j

/-- A write of a word that is then 0, or beside which no direct waiter waits,
on a well-formed settled state where the word of every other notification with
a direct waiter is 0: the state after it is well-formed and every functional
invariant holds. -/
theorem WordStep.holds {i : Nat} {w : UInt64} (h : WordStep s s' i w) (hw : s.WellFormed)
    (hs : Settled s) (ho : ∀ j < s.table.capacity .notification, j ≠ i →
      (s.notificationAt j).direct.first ≠ none → (s.notificationAt j).word = 0)
    (hz : (s.notificationAt i).direct.first = none ∨ w = 0) : s'.WellFormed ∧ s'.Holds := by
  refine ⟨h.same.wellFormed hw, holds_iff.2 ⟨settled_of_words h.same hs, fun j hj hd => ?_⟩⟩
  rw [h.same.table] at hj
  by_cases e : j = i
  · subst e
    rw [h.same.direct] at hd
    rw [h.word]
    exact hz.resolve_left hd
  · rw [h.others j e] at hd ⊢; exact ho j hj e hd

/-- The word taken: 0, whatever it was. -/
theorem takeWord_step (s : State) (i : Nat) :
    WordStep s (s.modifyNotification i fun n => { n with word := 0 }) i 0 := by
  refine ⟨sameButWords_modify s i fun _ => ⟨rfl, rfl⟩, ?_, fun j hj => ?_⟩ <;>
    rw [notificationAt_modifyNotification]
  · split
    · rfl
    · rename_i h
      rw [notificationAt_of_le (Nat.le_of_not_lt fun hi => h ⟨rfl, hi⟩)]; rfl
  · rw [ite_eq_right fun h => hj h.1]

/-- Taking the word of a notification keeps the state well-formed and the
functional invariants. -/
theorem takeWord_holds (i : Nat) (hw : s.WellFormed) (hs : s.Holds) :
    (s.modifyNotification i fun n => { n with word := 0 }).WellFormed ∧
      (s.modifyNotification i fun n => { n with word := 0 }).Holds :=
  (takeWord_step s i).holds hw (holds_iff.1 hs).1 (fun j hj _ => (holds_iff.1 hs).2 j hj)
    (Or.inr rfl)

/-- The bits of a signal are in the word of its notification alone. -/
theorem addBits_step {i : Nat} (bits : UInt64) (hi : i < s.notifications.length) :
    WordStep s (s.addBits i bits) i ((s.notificationAt i).word ||| bits) := by
  refine ⟨sameButWords_modify s i fun _ => ⟨rfl, rfl⟩, ?_, fun j hj => ?_⟩ <;>
    rw [State.addBits, notificationAt_modifyNotification]
  · rw [ite_eq_left ⟨rfl, hi⟩]
  · rw [ite_eq_right fun h => hj h.1]

/-- The bits of a signal beside which no direct waiter waits keep the state
well-formed and the functional invariants. With one, `addBits_step` and
`settled_of_words` give all of them but `State.DirectWaitsOnZero` of that
notification. -/
theorem addBits_holds {i : Nat} (bits : UInt64) (hw : s.WellFormed) (hs : s.Holds)
    (hi : i < s.table.capacity .notification) (hd : (s.notificationAt i).direct.first = none) :
    (s.addBits i bits).WellFormed ∧ (s.addBits i bits).Holds :=
  (addBits_step bits (hw.2.1 ▸ hi)).holds hw (holds_iff.1 hs).1
    (fun j hj _ => (holds_iff.1 hs).2 j hj) (Or.inl hd)

end Krepi.Proofs.Waits.WaitSmallLemmas
