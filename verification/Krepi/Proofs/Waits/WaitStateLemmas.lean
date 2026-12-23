module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# Waits: lemmas about the slots of the state

Lemmas about the state of the specification of the `waits` component, for
general states, that every proof of the component shares:

- reads after writes: the fields that each write of a slot keeps
  (`modifyThread_frame`, `setRegistration_frame`, `modifyNotification_frame`,
  `modifyEnds_frame`, `modifyLinks_frame`) and what a read gives after it
  (`threadAt_modifyThread`, `waitAt_modifyWait`,
  `registrationAt_setRegistration`, `clearPositions_reads`,
  `notificationAt_modifyNotification`, `ends_modifyEnds`);
- the slots beyond the lists, which are fresh or cleared, and what a
  well-formed state says of every slot (`thread_shape`,
  `notification_shape`) with its converse (`wellFormed_of`);
- the references: a reference that resolves names a slot below the capacity
  and is the reference of that slot (`resolveThread_ok`,
  `resolveNotification_ok`, `resolveNotification_inj`), and a lookup that
  succeeds gives a live object of the kind of its use (`lookupFor_ok`);
- the positions of a wait set (`mem_positionsWith`, `mem_sourceSlots`,
  `positionOf_some`, `positionOf_eq`, `waitsOnEndpoint_some`), and its
  sources, which are live and on distinct slots of the pool when its caller
  finds none removed (`sources_live`);
- the queues of a thread
  (`waiters_mem_queuesOf`, `direct_mem_queuesOf`, `deadlines_mem_queuesOf`,
  `queuesOf_nodup`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitStateLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Ipc.IpcStateLemmas (getD_set getD_replicate)

/-! ## The fields that a write keeps -/

/-- `modifyThread` writes the thread slots alone and keeps their number. -/
theorem modifyThread_frame (s : State) (t : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread t f).caps = s.caps ∧ (s.modifyThread t f).bounds = s.bounds ∧
      (s.modifyThread t f).notifications = s.notifications ∧
      (s.modifyThread t f).deadlines = s.deadlines ∧
      (s.modifyThread t f).threads.length = s.threads.length :=
  ⟨rfl, rfl, rfl, rfl, List.length_set ..⟩

/-- `modifyWait` writes the thread slots alone and keeps their number. -/
theorem modifyWait_frame (s : State) (t : Nat) (f : WaitRecord → WaitRecord) :
    (s.modifyWait t f).caps = s.caps ∧ (s.modifyWait t f).bounds = s.bounds ∧
      (s.modifyWait t f).notifications = s.notifications ∧
      (s.modifyWait t f).deadlines = s.deadlines ∧
      (s.modifyWait t f).threads.length = s.threads.length := modifyThread_frame ..

/-- `setRegistration` writes the thread slots alone and keeps their number. -/
theorem setRegistration_frame (s : State) (t p : Nat) (r : Option Registration) :
    (s.setRegistration t p r).caps = s.caps ∧ (s.setRegistration t p r).bounds = s.bounds ∧
      (s.setRegistration t p r).notifications = s.notifications ∧
      (s.setRegistration t p r).deadlines = s.deadlines ∧
      (s.setRegistration t p r).threads.length = s.threads.length := modifyThread_frame ..

/-- `modifyNotification` writes the notification slots alone and keeps their
number. -/
theorem modifyNotification_frame (s : State) (i : Nat) (f : Notification → Notification) :
    (s.modifyNotification i f).caps = s.caps ∧ (s.modifyNotification i f).bounds = s.bounds ∧
      (s.modifyNotification i f).threads = s.threads ∧
      (s.modifyNotification i f).deadlines = s.deadlines ∧
      (s.modifyNotification i f).notifications.length = s.notifications.length :=
  ⟨rfl, rfl, rfl, rfl, List.length_set ..⟩

/-- `modifyEnds` keeps the capabilities, the thread slots and the number of the
notification slots. -/
theorem modifyEnds_frame (s : State) (q : Queue) (f : Ends → Ends) :
    (s.modifyEnds q f).caps = s.caps ∧ (s.modifyEnds q f).bounds = s.bounds ∧
      (s.modifyEnds q f).threads = s.threads ∧
      (s.modifyEnds q f).notifications.length = s.notifications.length := by
  cases q <;> simp [State.modifyEnds, State.modifyNotification]

/-- `modifyLinks` writes the thread slots alone and keeps their number. -/
theorem modifyLinks_frame (s : State) (q : Queue) (t : Nat) (f : Links → Links) :
    (s.modifyLinks q t f).caps = s.caps ∧ (s.modifyLinks q t f).bounds = s.bounds ∧
      (s.modifyLinks q t f).notifications = s.notifications ∧
      (s.modifyLinks q t f).deadlines = s.deadlines ∧
      (s.modifyLinks q t f).threads.length = s.threads.length := by
  cases q with
  | waiters i =>
    simp only [State.modifyLinks]
    split
    · split
      · exact setRegistration_frame ..
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact modifyWait_frame ..
  | direct i => exact modifyWait_frame ..
  | deadlines => exact modifyWait_frame ..

/-! ## The slots after a write -/

/-- The thread slots after `modifyThread`. -/
theorem threadAt_modifyThread (s : State) (t : Nat) (f : ThreadSlot → ThreadSlot) (x : Nat) :
    (s.modifyThread t f).threadAt x =
      if x = t ∧ t < s.threads.length then f (s.threadAt t) else s.threadAt x := getD_set ..

/-- The thread slots that `modifyThread` does not write. -/
theorem threadAt_modifyThread_ne (s : State) {t x : Nat} (f : ThreadSlot → ThreadSlot)
    (h : x ≠ t) : (s.modifyThread t f).threadAt x = s.threadAt x := by
  simp [threadAt_modifyThread, h]

/-- The thread slots after `modifyWait`. -/
theorem threadAt_modifyWait (s : State) (t : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait t f).threadAt x = if x = t ∧ t < s.threads.length then
      { s.threadAt t with wait := f (s.waitAt t) } else s.threadAt x := threadAt_modifyThread ..

/-- The wait records after `modifyWait`. -/
theorem waitAt_modifyWait (s : State) (t : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait t f).waitAt x =
      if x = t ∧ t < s.threads.length then f (s.waitAt t) else s.waitAt x := by
  simp only [State.waitAt, threadAt_modifyWait]; split <;> rfl

/-- `modifyWait` keeps the registrations, the saved contexts and the results. -/
theorem modifyWait_reads (s : State) (t : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    ((s.modifyWait t f).threadAt x).registrations = (s.threadAt x).registrations ∧
      ((s.modifyWait t f).threadAt x).context = (s.threadAt x).context ∧
      ((s.modifyWait t f).threadAt x).results = (s.threadAt x).results ∧
      ∀ p, (s.modifyWait t f).registrationAt x p = s.registrationAt x p := by
  have h : ((s.modifyWait t f).threadAt x).registrations = (s.threadAt x).registrations := by
    rw [threadAt_modifyWait]; split <;> simp_all
  refine ⟨h, ?_, ?_, fun p => by simp only [State.registrationAt, h]⟩ <;>
    (rw [threadAt_modifyWait]; split <;> simp_all)

/-- The registrations after `setRegistration`. -/
theorem registrationAt_setRegistration (s : State) (t p : Nat) (r : Option Registration)
    (x k : Nat) : (s.setRegistration t p r).registrationAt x k =
      if x = t ∧ k = p ∧ t < s.threads.length ∧ p < (s.threadAt t).registrations.length then r
      else s.registrationAt x k := by
  simp only [State.setRegistration, State.registrationAt, threadAt_modifyThread]
  by_cases h : x = t ∧ t < s.threads.length
  · obtain ⟨rfl, h⟩ := h
    simp only [h, and_self, ↓reduceIte, getD_set, true_and]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.2.1⟩)]

/-- `setRegistration` keeps the wait records, the saved contexts, the results
and the number of positions. -/
theorem setRegistration_reads (s : State) (t p : Nat) (r : Option Registration) (x : Nat) :
    (s.setRegistration t p r).waitAt x = s.waitAt x ∧
      ((s.setRegistration t p r).threadAt x).context = (s.threadAt x).context ∧
      ((s.setRegistration t p r).threadAt x).results = (s.threadAt x).results ∧
      ((s.setRegistration t p r).threadAt x).registrations.length =
        (s.threadAt x).registrations.length := by
  simp only [State.setRegistration, State.waitAt, threadAt_modifyThread]
  split <;> simp_all

/-- The notification slots after `modifyNotification`. -/
theorem notificationAt_modifyNotification (s : State) (i : Nat) (f : Notification → Notification)
    (j : Nat) : (s.modifyNotification i f).notificationAt j =
      if j = i ∧ i < s.notifications.length then f (s.notificationAt i)
      else s.notificationAt j := getD_set ..

/-- The ends of the queues after `modifyEnds`. -/
theorem ends_modifyEnds (s : State) (q : Queue) (f : Ends → Ends) (q' : Queue) :
    (s.modifyEnds q f).ends q' =
      if q' = q ∧ q.within s.notifications.length = true then f (s.ends q) else s.ends q' := by
  cases q <;> cases q' <;>
    simp [State.modifyEnds, State.ends, Queue.within, notificationAt_modifyNotification] <;>
    first | rfl | (split <;> simp_all)

/-! ## Slots beyond the lists -/

/-- A thread slot beyond the list is fresh. -/
theorem threadAt_of_le {s : State} {t : Nat} (h : s.threads.length ≤ t) :
    s.threadAt t = .fresh := by
  simp [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- A notification slot beyond the list is cleared. -/
theorem notificationAt_of_le {s : State} {i : Nat} (h : s.notifications.length ≤ i) :
    s.notificationAt i = .cleared := by
  simp [State.notificationAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- A queue of no notification slot is empty. -/
theorem ends_of_not_within {s : State} {q : Queue}
    (h : ¬ q.within s.notifications.length = true) : s.ends q = .none := by
  cases q <;> simp [Queue.within] at h <;> simp [State.ends, notificationAt_of_le h] <;> rfl

/-- A thread with a wait has a slot. -/
theorem lt_of_kind {s : State} {t : Nat} (h : (s.waitAt t).kind ≠ .none) :
    t < s.threads.length := by
  refine Nat.lt_of_not_le fun hl => h ?_
  rw [State.waitAt, threadAt_of_le hl]; rfl

/-- A thread with a pause has a slot. -/
theorem lt_of_pause {s : State} {t : Nat} (h : (s.waitAt t).pause ≠ none) :
    t < s.threads.length := by
  refine Nat.lt_of_not_le fun hl => h ?_
  rw [State.waitAt, threadAt_of_le hl]; rfl

/-- A registration is at a position of a thread with a slot. -/
theorem lt_of_registration {s : State} {t p : Nat} {r : Registration}
    (h : s.registrationAt t p = some r) :
    t < s.threads.length ∧ p < (s.threadAt t).registrations.length := by
  constructor
  · refine Nat.lt_of_not_le fun hl => ?_
    rw [State.registrationAt, threadAt_of_le hl] at h
    simp only [ThreadSlot.fresh, getD_replicate] at h
    cases h
  · refine Nat.lt_of_not_le fun hl => ?_
    simp [State.registrationAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at h

/-! ## The registrations after `clearPositions` -/

/-- `clearPositions` clears the registrations of its positions alone. -/
theorem clearPositions_reads {s' : State} {t : Nat} :
    ∀ (gone : List Nat) (s : State), s' = s.clearPositions t gone →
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

/-- The registrations after `clearPositions`. -/
theorem registrationAt_clearPositions (s : State) (t : Nat) (l : List Nat) (x j : Nat) :
    (s.clearPositions t l).registrationAt x j =
      if x = t ∧ j ∈ l then none else s.registrationAt x j :=
  ((clearPositions_reads l s rfl).2 x).2.2.2.2.2 j

/-! ## Well-formed states -/

/-- Every notification slot of a well-formed state is shaped. -/
theorem notification_shape {s : State} (hw : s.WellFormed) (i : Nat) :
    (s.notificationAt i).shaped s.threadCapacity = true := by
  by_cases h : i < s.notifications.length
  · refine hw.2.2.2.1 _ ?_
    simp [State.notificationAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [notificationAt_of_le (Nat.le_of_not_lt h)]; rfl

/-- Every thread slot of a well-formed state is shaped. -/
theorem shaped_threadAt {s : State} (hw : s.WellFormed) (t : Nat) :
    (s.threadAt t).shaped s.threadCapacity = true := by
  by_cases h : t < s.threads.length
  · refine hw.2.2.2.2.1 _ ?_
    simp [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [threadAt_of_le (Nat.le_of_not_lt h)]; rfl

/-- What `ThreadSlot.shaped` says of a thread slot, by field. -/
theorem shaped_iff {n : Nat} {x : ThreadSlot} : x.shaped n = true ↔
    x.wait.entries.length ≤ 2 ∧ x.wait.queue.shaped n = true ∧ x.wait.direct.shaped n = true ∧
      x.wait.deadlines.shaped n = true ∧ x.registrations.length = WAIT_SET_SOURCES ∧
      ∀ p r, x.registrations.getD p none = some r → r.shaped n = true := by
  have h : x.registrations.all (·.all (·.shaped n)) = true ↔
      ∀ p r, x.registrations.getD p none = some r → r.shaped n = true := by
    rw [List.all_eq_true]
    refine ⟨fun h p r hr => ?_, fun h o ho => ?_⟩
    · have hp : x.registrations[p]? = some (some r) := by
        rw [List.getD_eq_getElem?_getD] at hr
        cases hx : x.registrations[p]? <;> simp_all
      simpa using h _ (List.mem_of_getElem? hp)
    · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ho
      have := h p
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at this
      cases hx : x.registrations[p] with
      | none => rfl
      | some r => exact this r hx
  simp only [ThreadSlot.shaped, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, h, and_assoc]

/-- The fields of every thread slot of a well-formed state. -/
theorem thread_shape {s : State} (hw : s.WellFormed) (t : Nat) :
    (s.waitAt t).entries.length ≤ 2 ∧ (s.waitAt t).queue.shaped s.threadCapacity = true ∧
      (s.waitAt t).direct.shaped s.threadCapacity = true ∧
      (s.waitAt t).deadlines.shaped s.threadCapacity = true ∧
      (s.threadAt t).registrations.length = WAIT_SET_SOURCES ∧
      ∀ p r, s.registrationAt t p = some r → r.shaped s.threadCapacity = true :=
  shaped_iff.1 (shaped_threadAt hw t)

/-- A state with the numbers of slots of its pools, whose slots are shaped, is
well-formed. -/
theorem wellFormed_of {s : State} (hc : s.caps.slots ≤ Krepi.Spec.Capabilities.HANDLE_SLOTS)
    (hn : s.notifications.length = s.table.capacity .notification)
    (ht : s.threads.length = s.threadCapacity)
    (hns : ∀ i, (s.notificationAt i).shaped s.threadCapacity = true)
    (hts : ∀ t, (s.threadAt t).shaped s.threadCapacity = true)
    (hd : s.deadlines.shaped s.threadCapacity = true) : s.WellFormed := by
  refine ⟨hc, hn, ht, fun x hx => ?_, fun x hx => ?_, hd⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hns i
    rwa [State.notificationAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
  · obtain ⟨t, ht', rfl⟩ := List.getElem_of_mem hx
    have := hts t
    rwa [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht',
      Option.getD_some] at this

/-! ## References -/

/-- The capacity of the thread pool is a 32-bit number, so the reference of a
thread slot below it names that slot. -/
theorem threadRef_slot {s : State} {t : Nat} (h : t < s.threadCapacity) :
    (s.threadRef t).slot.toNat = t :=
  UInt32.toNat_ofNat_of_lt' (Nat.lt_trans h (Krepi.Proofs.Objects.capacity_lt _ _))

/-- A thread reference that resolves names its slot, below the thread
capacity, and is the reference of that slot. -/
theorem resolveThread_ok {s : State} {r : ObjectRef} {t : Nat} (h : s.resolveThread r = .ok t) :
    t = r.slot.toNat ∧ t < s.threadCapacity ∧ s.threadRef t = r := by
  unfold State.resolveThread at h
  split at h
  · rename_i sl hsl
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨p, hp, hn, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok hsl
    simp only [Krepi.Spec.Objects.Kind.pool?, Option.some.injEq] at hp
    subst hp
    simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hl
    refine ⟨rfl, (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1, ?_⟩
    simp only [State.threadRef, hs, Option.map_some, Option.getD_some, hl.2,
      Krepi.Spec.Objects.ObjectTable.number, hn, UInt64.ofNat_toNat, UInt32.ofNat_toNat]
  · exact absurd h (by simp)

/-- A thread is live exactly when its reference resolves to its slot. -/
theorem isOk_resolveThread {s : State} {r : ObjectRef} :
    isOk (s.resolveThread r) = true ↔ s.resolveThread r = .ok r.slot.toNat := by
  unfold State.resolveThread
  split <;> simp [isOk]

/-- The reference of a live thread slot resolves to it. -/
theorem resolveThread_threadRef {s : State} {t : Nat} (ht : t < s.threadCapacity)
    (h : isOk (s.resolveThread (s.threadRef t)) = true) :
    s.resolveThread (s.threadRef t) = .ok t := by
  rw [isOk_resolveThread.1 h, threadRef_slot ht]

/-- A notification reference that resolves names its slot, below the
capacity of the notification pool. -/
theorem resolveNotification_ok {s : State} {r : ObjectRef} {i : Nat}
    (h : s.resolveNotification r = .ok i) :
    i = r.slot.toNat ∧ i < s.table.capacity .notification := by
  unfold State.resolveNotification at h
  split at h
  · rename_i sl hsl
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨p, hp, -, hs, -⟩ := Krepi.Proofs.Objects.resolve_ok hsl
    simp only [Krepi.Spec.Objects.Kind.pool?, Option.some.injEq] at hp
    subst hp
    exact ⟨rfl, (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1⟩
  · exact absurd h (by simp)

/-- The thread of a party that runs has a slot. -/
theorem partyRuns_lt {s : State} {p : Party} (hp : s.PartyRuns p) :
    p.thread.slot.toNat < s.threadCapacity :=
  (resolveThread_ok (isOk_resolveThread.1 hp.1)).2.1

/-- Two references of notifications that resolve to one slot are equal. -/
theorem resolveNotification_inj {s : State} {r r' : ObjectRef} {i : Nat}
    (h : s.resolveNotification r = .ok i) (h' : s.resolveNotification r' = .ok i) : r = r' := by
  have key : ∀ {x : ObjectRef}, s.resolveNotification x = .ok i → x.slot.toNat = i ∧
      s.table.numberNat .notification = x.pool.toNat ∧ ∃ y,
        s.table.slot? .notification i = some y ∧ y.generation = x.generation := fun {x} hx => by
    have hi := (resolveNotification_ok hx).1
    subst hi
    unfold State.resolveNotification at hx
    split at hx
    · rename_i y hy
      obtain ⟨p, hp, hn, hy, hl⟩ := Krepi.Proofs.Objects.resolve_ok hy
      simp only [Krepi.Spec.Objects.Kind.pool?, Option.some.injEq] at hp
      subst hp
      simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hl
      exact ⟨rfl, hn, y, hy, hl.2⟩
    · exact absurd hx (by simp)
  obtain ⟨h1, h2, y, h3, h4⟩ := key h
  obtain ⟨g1, g2, y', g3, g4⟩ := key h'
  rw [h3, Option.some.injEq] at g3
  subst g3
  cases r
  cases r'
  simp only [Krepi.Spec.Objects.ObjectRef.mk.injEq]
  exact ⟨UInt64.toNat_inj.1 (h2.symm.trans g2), UInt32.toNat_inj.1 (h1.trans g1.symm),
    h4.symm.trans g4⟩

section Lookup

open Krepi.Spec.Capabilities (Entry EntryRef Use Found objectKind refAt Handle.slot
  Handle.generation TABLE_GENERATION_MAX)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_throw_bind_ne)

/-- A lookup that succeeds gives the usable entry of the caller's table that the
handle names, of the kind of the operation, whose object is live. -/
theorem lookupFor_ok {c : Krepi.Spec.Capabilities.State} {caller : ObjectRef} {hd : UInt64}
    {u : Use} {f : Found} (h : c.lookupFor caller hd u = .ok f) :
    ∃ e : Entry, c.entry? caller.slot.toNat (Handle.slot hd) = some e ∧
      e.epoch = caller.generation ∧ e.state = .usable ∧
      e.generation.toNat = Handle.generation hd ∧ e.kind = u.kind ∧
      (∃ sl, c.objects.resolve f.object (objectKind u.kind) = .ok sl) ∧
      f = ⟨refAt caller (Handle.slot hd) e.generation, e.object, e.badge⟩ := by
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at h
  obtain ⟨⟨i, e⟩, h, hf⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok] at hf
  rename_i h0
  clear h0
  subst hf
  unfold Krepi.Spec.Capabilities.State.resolveHandle at h
  extract_lets i' e' j7 j6 j5 j4 j3 j2 j1 j0 at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  simp only [j0] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h2
  simp only [j1] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h3
  simp only [j2] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i h4
  simp only [j3, Krepi.Spec.Capabilities.Checks.lookup, ↓reduceIte] at h
  split at h
  rotate_left
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i sl h5
  simp only [j4] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  simp only [j5] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  simp only [j6] at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  simp only [j7, exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hk : e'.kind = u.kind := by
    simp only [Krepi.Spec.Capabilities.Checks.lookup, Option.any_some, bne_iff_ne, ne_eq,
      Decidable.not_not] at h4
    exact h4.symm
  have hs : e'.state = .usable := by simpa using h2
  have hv : c.entry? caller.slot.toNat i' = some e' ∧ e'.epoch = caller.generation := by
    simp only [e', Krepi.Spec.Capabilities.State.view] at hs ⊢
    cases hx : c.entry? caller.slot.toNat i' with
    | none => rw [hx] at hs; cases hs
    | some x =>
      rw [hx] at hs
      simp only at hs ⊢
      split at hs
      · rename_i he
        rw [ite_eq_left he]
        exact ⟨rfl, by simpa using he⟩
      · cases hs
  exact ⟨e', hv.1, hv.2, hs, by simpa using h3, hk, ⟨sl, hk ▸ h5⟩, rfl⟩

/-- The object of a lookup for a notification is a live notification, in the
notification pool. -/
theorem lookupFor_notification {s : State} {caller : ObjectRef} {hd : UInt64} {u : Use}
    {f : Found} (h : s.caps.lookupFor caller hd u = .ok f) (hu : u.kind = .notification) :
    s.resolveNotification f.object = .ok f.object.slot.toNat ∧
      f.object.slot.toNat < s.table.capacity .notification := by
  obtain ⟨-, -, -, -, -, -, ⟨sl, hsl⟩, -⟩ := lookupFor_ok h
  rw [hu] at hsl
  have hr : s.resolveNotification f.object = .ok f.object.slot.toNat := by
    unfold State.resolveNotification State.table
    rw [show s.caps.objects.resolve f.object .notification = .ok sl from hsl]
  exact ⟨hr, (resolveNotification_ok hr).2⟩

/-- The handle of an entry holds its slot and its generation. -/
theorem handleOf_parts {e : EntryRef} (h : e.generation.toNat ≤ TABLE_GENERATION_MAX) :
    Handle.slot (handleOf e) = e.slot.toNat ∧
      Handle.generation (handleOf e) = e.generation.toNat := by
  have hs : e.slot.toNat < 65536 := e.slot.toNat_lt
  have hg : e.generation.toNat ≤ 281474976710655 := h
  have he : (handleOf e).toNat = e.generation.toNat * 65536 + e.slot.toNat :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (m := 18446744073709551616) (by
      change e.generation.toNat * 65536 + e.slot.toNat < _
      omega) (by decide))
  constructor
  · change (handleOf e).toNat % 65536 = _
    omega
  · change (handleOf e).toNat / 65536 = _
    omega

end Lookup

/-! ## The positions of a wait set -/

/-- The positions of a wait set are 0 to 3. -/
theorem mem_positions {p : Nat} : p ∈ positions ↔ p < WAIT_SET_SOURCES := List.mem_range

/-- The positions of a wait set that hold a source with a property. -/
theorem mem_positionsWith {s : State} {t p : Nat} {f : Source → Bool} :
    p ∈ s.positionsWith t f ↔
      p < WAIT_SET_SOURCES ∧ ∃ r, s.registrationAt t p = some r ∧ f r.source = true := by
  simp [State.positionsWith, mem_positions, Option.any_eq_true]

/-- The positions of a wait set are found in ascending order. -/
theorem positionsWith_pairwise (s : State) (t : Nat) (f : Source → Bool) :
    (s.positionsWith t f).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range

/-- Whether a source is the notification of slot `i`. -/
theorem names_iff {x : Source} {i : Nat} :
    x.names i = true ↔ x.kind = .notification ∧ x.object.slot.toNat = i := by
  simp [Source.names]

/-- The notification slots of the sources of a wait set. -/
theorem mem_sourceSlots {s : State} {t i : Nat} : i ∈ s.sourceSlots t ↔
    ∃ p r, p < WAIT_SET_SOURCES ∧ s.registrationAt t p = some r ∧ r.source.names i = true := by
  simp only [State.sourceSlots, List.mem_filterMap, mem_positionsWith, beq_iff_eq, names_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, ⟨hp, r, hr, hk⟩, r', hr', hi⟩
    rw [hr, Option.some.injEq] at hr'
    subst hr'
    exact ⟨p, r, hp, hr, hk, hi⟩
  · rintro ⟨p, r, hp, hr, hk, hi⟩
    exact ⟨p, ⟨hp, r, hr, hk⟩, r, hr, hi⟩

/-- The position of a notification in a wait set registers it. -/
theorem positionOf_some {s : State} {t i p : Nat} (h : s.positionOf t i = some p) :
    p < WAIT_SET_SOURCES ∧ ∃ r, s.registrationAt t p = some r ∧ r.source.names i = true :=
  mem_positionsWith.1 (List.mem_of_head? h)

/-- A wait set has a position of a notification exactly when it registers it. -/
theorem positionOf_isSome {s : State} {t i : Nat} :
    (s.positionOf t i).isSome = true ↔ i ∈ s.sourceSlots t := by
  rw [mem_sourceSlots]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨h1, r, h2, h3⟩ := positionOf_some hp
    exact ⟨p, r, h1, h2, h3⟩
  · rintro ⟨p, r, h1, h2, h3⟩
    have : p ∈ s.positionsWith t (·.names i) := mem_positionsWith.2 ⟨h1, r, h2, h3⟩
    unfold State.positionOf
    cases hl : s.positionsWith t (·.names i) with
    | nil => rw [hl] at this; cases this
    | cons a l => rfl

/-- Two members of a list without repetition after a partial map that have the
same image are the same. -/
theorem eq_of_nodup_filterMap {α β : Type} {f : α → Option β} {c : β} : ∀ {l : List α},
    (l.filterMap f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = some c → f b = some c → a = b
  | x :: l, h, a, b, ha, hb, hfa, hfb => by
    have hn : (l.filterMap f).Nodup := by
      rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.1 h).2
    have key : ∀ y ∈ l, f y = some c → f x = some c → False := fun y hy hfy hfx => by
      rw [List.filterMap_cons, hfx] at h
      exact (List.nodup_cons.1 h).1 (List.mem_filterMap.2 ⟨y, hy, hfy⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (key b hb' hfb hfa).elim
    · exact (key a ha' hfa hfb).elim
    · exact eq_of_nodup_filterMap hn ha' hb' hfa hfb

/-- With distinct sources, the position of a notification in a wait set is the
one that registers it. -/
theorem positionOf_eq {s : State} {t i p : Nat} {r : Registration}
    (h : (s.sourceSlots t).Nodup) (hr : s.registrationAt t p = some r)
    (hp : p < WAIT_SET_SOURCES) (hi : r.source.names i = true) : s.positionOf t i = some p := by
  have hs : (s.positionOf t i).isSome = true :=
    positionOf_isSome.2 (mem_sourceSlots.2 ⟨p, r, hp, hr, hi⟩)
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨h1, r', h2, h3⟩ := positionOf_some hp'
  rw [names_iff] at hi h3
  have : p' = p := eq_of_nodup_filterMap (c := i) h
    (mem_positionsWith.2 ⟨h1, r', h2, by simp [h3.1]⟩)
    (mem_positionsWith.2 ⟨hp, r, hr, by simp [hi.1]⟩) (by simp [h2, h3.2]) (by simp [hr, hi.2])
  rw [hp', this]

/-- The positions of a wait set read its sources alone. -/
theorem positionsWith_congr {s s' : State} {t : Nat}
    (h : ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)) :
    s'.positionsWith t = s.positionsWith t := by
  funext f
  unfold State.positionsWith
  refine congrArg (positions.filter ·) (funext fun p => ?_)
  have hp := h p
  cases h1 : s'.registrationAt t p <;> cases h2 : s.registrationAt t p <;> simp_all

/-- The notification slots of the sources of a wait set read its sources
alone. -/
theorem sourceSlots_congr {s s' : State} {t : Nat}
    (h : ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)) :
    s'.sourceSlots t = s.sourceSlots t := by
  unfold State.sourceSlots
  rw [positionsWith_congr h]
  refine congrArg (List.filterMap · _) (funext fun p => ?_)
  have := congrArg (Option.map fun x : Source => x.object.slot.toNat) (h p)
  simpa [Option.map_map, Function.comp_def] using this

/-- Registrations with the same source have the same object. -/
theorem map_object {a b : Option Registration} (h : a.map (·.source) = b.map (·.source)) :
    a.map (·.source.object) = b.map (·.source.object) := by
  simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Source.object) h

/-- A thread that waits on its wait set with an endpoint registered: the
position registers it. -/
theorem waitsOnEndpoint_some {s : State} {i j : Nat} {ep : ObjectRef}
    (h : s.waitsOnEndpoint i ep = some j) :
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
theorem waitsOnEndpoint_none {s : State} {i : Nat} {ep : ObjectRef} :
    s.waitsOnEndpoint i ep = none ↔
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

/-! ## The sources of a wait set that its caller finds live -/

/-- A source is not removed exactly when the lookup of its capability
succeeds. -/
theorem sourceRemoved_eq_false {s : State} {p : Party} {x : Source} :
    s.sourceRemoved p x = false ↔
      ∃ f, s.caps.lookupFor p.process (handleOf x.entry) x.kind.use = .ok f := by
  unfold State.sourceRemoved
  cases s.caps.lookupFor p.process (handleOf x.entry) x.kind.use <;> simp [isOk]

/-- A registration of a notification whose capability passes its lookup names a
live notification. -/
theorem source_live {s : State} {p : Party} (hw : s.WellFormed) (hg : s.RegistrationsLinked)
    (hp : s.PartyRuns p) {i : Nat} (hi : i < WAIT_SET_SOURCES) {r : Registration}
    (hr : s.registrationAt p.thread.slot.toNat i = some r) (hk : r.source.kind = .notification)
    (hl : s.sourceRemoved p r.source = false) :
    s.resolveNotification r.source.object = .ok r.source.object.slot.toNat := by
  have ht : p.thread.slot.toNat < s.threadCapacity := hw.2.2.1 ▸ (lt_of_registration hr).1
  have hpr := hp.2.2.2 i hi
  have hreg := hg _ ht i hi
  have hsh := (thread_shape hw p.thread.slot.toNat).2.2.2.2.2 i r hr
  rw [hr] at hpr hreg
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hpr hreg
  simp only [Registration.shaped, Bool.and_eq_true, decide_eq_true_eq] at hsh
  obtain ⟨g1, g2⟩ := handleOf_parts hsh.2
  obtain ⟨f, hf⟩ := sourceRemoved_eq_false.1 hl
  obtain ⟨e, h1, h2, h3, h4, -, -, h7⟩ := lookupFor_ok hf
  have hn := (lookupFor_notification hf (by rw [hk]; rfl)).1
  have hsn := hreg.2
  unfold State.sourceNamed Krepi.Spec.Capabilities.State.deref? at hsn
  rw [hpr.1, ← g1, h1] at hsn
  have hfe : e.filled = true := by simp [Krepi.Spec.Capabilities.Entry.filled, h3]
  have hge : e.generation = r.source.entry.generation := UInt64.toNat_inj.1 (h4.trans g2)
  have ho : e.object = r.source.object := by
    simp only [Option.all_some, hfe, h2, hpr.2, hge, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsn
    exact hsn.2
  rw [h7] at hn
  rwa [ho] at hn

/-- When the caller of `wait_set_wait` finds no source removed, its notification
sources are on distinct slots of the pool. -/
theorem sources_live {s : State} {p : Party} (hw : s.WellFormed) (hg : s.RegistrationsLinked)
    (hd : s.SourcesDistinct) (hp : s.PartyRuns p)
    (hl : ∀ i < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat i = some r →
      s.sourceRemoved p r.source = false) :
    (s.sourceSlots p.thread.slot.toNat).Nodup ∧
      ∀ i ∈ s.sourceSlots p.thread.slot.toNat, i < s.notifications.length := by
  have key : ∀ i < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat i = some r →
      r.source.kind = .notification →
        s.resolveNotification r.source.object = .ok r.source.object.slot.toNat :=
    fun i hi r h hk => source_live hw hg hp hi h hk (hl i hi r h)
  have hlt := partyRuns_lt hp
  constructor
  · have hn : ((s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap fun i =>
        (s.registrationAt p.thread.slot.toNat i).map (·.source.object)).Nodup :=
      (hd _ hlt).1.sublist (List.filter_sublist.filterMap _)
    have hm : s.sourceSlots p.thread.slot.toNat =
        ((s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap fun i =>
          (s.registrationAt p.thread.slot.toNat i).map (·.source.object)).map (·.slot.toNat) := by
      rw [List.map_filterMap]
      refine congrArg (List.filterMap · _) (funext fun i => ?_)
      cases s.registrationAt p.thread.slot.toNat i <;> rfl
    have hres : ∀ x ∈ (s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap
        (fun i => (s.registrationAt p.thread.slot.toNat i).map (·.source.object)),
        s.resolveNotification x = .ok x.slot.toNat := fun x hx => by
      obtain ⟨i, hi, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨hi, r, hr, hk⟩ := mem_positionsWith.1 hi
      rw [hr, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact key i hi r hr (by simpa using hk)
    rw [hm]
    exact List.pairwise_map.2 (hn.imp_of_mem fun ha hb hab he =>
      hab (resolveNotification_inj (hres _ ha) (he ▸ hres _ hb)))
  · intro i hi
    obtain ⟨x, r, hx, hr, hn⟩ := mem_sourceSlots.1 hi
    obtain ⟨hk, rfl⟩ := names_iff.1 hn
    rw [hw.2.1]
    exact (resolveNotification_ok (key x hx r hr hk)).2

/-! ## The queues of a thread -/

/-- The waiter queues of a thread: that of the source of a direct wait, or those
of the notifications of the wait set of a wait on it. -/
theorem waiters_mem_queuesOf {s : State} {t i : Nat} : .waiters i ∈ s.queuesOf t ↔
    (s.waitAt t).kind = .notification ∧
        ((s.waitAt t).source.map (·.slot.toNat)).getD 0 = i ∨
      (s.waitAt t).kind = .waitSet ∧ i ∈ s.sourceSlots t := by
  by_cases hd : (s.waitAt t).deadline = 0 <;> cases hk : (s.waitAt t).kind <;>
    simp [State.queuesOf, hk, hd, eq_comm (a := i)]

/-- The direct queue of a thread: that of the source of a direct wait. -/
theorem direct_mem_queuesOf {s : State} {t i : Nat} : .direct i ∈ s.queuesOf t ↔
    (s.waitAt t).kind = .notification ∧
      ((s.waitAt t).source.map (·.slot.toNat)).getD 0 = i := by
  by_cases hd : (s.waitAt t).deadline = 0 <;> cases hk : (s.waitAt t).kind <;>
    simp [State.queuesOf, hk, hd, eq_comm (a := i)]

/-- A thread is in the deadline table exactly while a wait with a deadline is
pending. -/
theorem deadlines_mem_queuesOf {s : State} {t : Nat} : .deadlines ∈ s.queuesOf t ↔
    (s.waitAt t).kind ≠ .none ∧ (s.waitAt t).deadline ≠ 0 := by
  by_cases hd : (s.waitAt t).deadline = 0 <;> cases hk : (s.waitAt t).kind <;>
    simp [State.queuesOf, hk, hd]

/-- A thread with a queue waits. -/
theorem kind_of_mem_queuesOf {s : State} {t : Nat} {q : Queue} (h : q ∈ s.queuesOf t) :
    (s.waitAt t).kind ≠ .none := by
  cases q with
  | waiters i => rcases waiters_mem_queuesOf.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  | direct i => simp [(direct_mem_queuesOf.1 h).1]
  | deadlines => exact (deadlines_mem_queuesOf.1 h).1

/-- A thread without a wait has no queue. -/
theorem queuesOf_of_none {s : State} {t : Nat} (h : (s.waitAt t).kind = .none) :
    s.queuesOf t = [] := by
  simp [State.queuesOf, h]

/-- The queues of a thread are distinct. -/
theorem queuesOf_nodup {s : State} {t : Nat}
    (h : (s.waitAt t).kind = .waitSet → (s.sourceSlots t).Nodup) : (s.queuesOf t).Nodup := by
  have hm : (s.waitAt t).kind = .waitSet → ((s.sourceSlots t).map Queue.waiters).Nodup :=
    fun hk => (List.pairwise_map.2 ((h hk).imp fun hab he => hab (Queue.waiters.inj he)))
  by_cases hd : (s.waitAt t).deadline = 0 <;> cases hk : (s.waitAt t).kind <;> rw [hk] at hm <;>
    simp [State.queuesOf, hk, hd, List.nodup_append, List.nodup_cons, hm]

/-- The queues of a thread read the kind, the source and the deadline of its
record and the sources of its registrations alone. -/
theorem queuesOf_congr {s s' : State} {t : Nat} (hk : (s'.waitAt t).kind = (s.waitAt t).kind)
    (hs : (s'.waitAt t).source = (s.waitAt t).source)
    (hd : (s'.waitAt t).deadline = (s.waitAt t).deadline)
    (hr : ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)) :
    s'.queuesOf t = s.queuesOf t := by
  simp only [State.queuesOf, hk, hs, hd, sourceSlots_congr hr]

end Krepi.Proofs.Waits.WaitStateLemmas
