module

public import Krepi.Proofs.Lifecycle.FadesLemmas
public import Krepi.Proofs.Lifecycle.EntryLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a process leaves Alive, and `watch`

- `leave_synced`: from a state that is `Synced` the end of a process that is alive succeeds, and
  `Left` names the states between its inner steps, with what each of them did.
- `leave_holds`: the end of a process keeps the twelve invariants (`Keeps`): of `exit`, of `fault`
  and of `kill` of a target that is alive, by `exit_holds`, `fault_holds` and `kill_holds`.
- `watch_ok`, `watch_holds`: what a successful `watch` does, and that it keeps the twelve.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LeaveLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (named entryOf objectOf)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas (mem_records)
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.LedgerLemmas
open Krepi.Proofs.Lifecycle.CallLemmas Krepi.Proofs.Lifecycle.EndsLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.FadesLemmas

variable {s s' s1 s2 : State} {l : List Ending} {i t : Nat} {now : UInt64} {c : Cause}

/-! ## `watch` -/

/-- The object of a lookup is the one that the statements name. -/
theorem objectOf_lookup {p r : ObjectRef} {h : UInt64} {u : Capabilities.Use}
    (e : s.lookup p h u = .ok r) : objectOf s p h = r := by
  unfold State.lookup at e
  split at e
  · rename_i f hf
    obtain ⟨x, h1, h2, -, -, -, -, rfl⟩ := Waits.WaitStateLemmas.lookupFor_ok hf
    have hx : entryOf s p h = some x := by
      unfold entryOf
      rw [show s.caps.state.entry? p.slot.toNat (h.toNat % 65536) = some x from h1]
      simp [h2]
    rw [objectOf, hx]
    exact Except.ok.inj e
  · cases e

/-- A successful `watch`: the registration with a target that is alive, and otherwise a signal. -/
theorem watch_ok {c : Ipc.Party} {hd hn bits : UInt64}
    (h : s.watch c hd hn bits false = .ok s') {p n : ObjectRef}
    (hp : objectOf s c.process hd = p) (hn' : objectOf s c.process hn = n) :
    s.occupied .process p.slot.toNat = true ∧ named s .notification n = true ∧ bits ≠ 0 ∧
      ((s.recordAt p.slot.toNat).state = .alive ∧ (∃ ws,
          s.register (s.recordAt p.slot.toNat).watches n bits
            (s.ownerAt .process p.slot.toNat == some (.process c.process)) = .ok ws ∧
          s' = s.modifyRecord p.slot.toNat ({ · with watches := ws })) ∨
        (s.recordAt p.slot.toNat).state ≠ .alive ∧ s.signal n bits = .ok s') := by
  unfold State.watch at h
  by_cases hb : bits = 0
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hb, ↓reduceIte] at h
  obtain ⟨⟨q, m⟩, hl, h⟩ := exc_bind_ok.1 h
  obtain ⟨h1, h2⟩ : s.lookup c.process hd .subscribe = .ok q ∧
      s.lookup c.process hn .signal = .ok m := by
    unfold State.lookupBoth at hl
    cases h1 : s.lookup c.process hd .subscribe <;> cases h2 : s.lookup c.process hn .signal <;>
      simp [h1, h2, both] at hl ⊢
    exact hl
  obtain rfl := hp.symm.trans (objectOf_lookup h1)
  obtain rfl := hn'.symm.trans (objectOf_lookup h2)
  refine ⟨(refAt_of_named (lookup_ok h1 rfl)).2.2, lookup_ok h2 rfl, hb, ?_⟩
  by_cases ha : (s.recordAt p.slot.toNat).state = .alive
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨ws, hw, h⟩ := exc_bind_ok.1 h
    obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
    exact .inl ⟨ha, ws, hw, (exc_pure_ok.1 h).symm⟩
  · simp only [ha, ↓reduceIte] at h
    exact .inr ⟨ha, (injected_ok.1 h).2⟩

private theorem distinct_iff {ws : List (Option Registration)} :
    (ws.filterMap (·.map (·.notification))).Nodup ↔ ∀ (j k : Nat) (r q : Registration), j < k →
      ws[j]? = some (some r) → ws[k]? = some (some q) → r.notification ≠ q.notification := by
  rw [List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
  constructor
  · intro h j k r q hjk h1 h2
    obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hk, h2⟩ := List.getElem?_eq_some_iff.1 h2
    exact h j k hj hk hjk _ (by rw [h1]; rfl) _ (by rw [h2]; rfl)
  · intro h j k hj hk hjk a ha b hb
    obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨q, h2, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact h j k r q hjk (by rw [List.getElem?_eq_getElem hj, h1])
      (by rw [List.getElem?_eq_getElem hk, h2])

/-- A registration writes one position, with the notification and bits that are not 0, and no other
position holds the notification. -/
private theorem register_ok {ws ws' : List (Option Registration)} {n : ObjectRef} {bits : UInt64}
    {b : Bool} (h4 : ws.length = WATCH_SLOTS) (hb : bits ≠ 0)
    (hd : (ws.filterMap (·.map (·.notification))).Nodup) (h : s.register ws n bits b = .ok ws') :
    ∃ j < ws.length, ∃ m, m ≠ 0 ∧ ws' = ws.set j (some ⟨n, m⟩) ∧
      ∀ (k : Nat) (r : Registration), k ≠ j → ws[k]? = some (some r) → r.notification ≠ n := by
  unfold State.register at h
  split at h
  · rename_i j hj
    obtain ⟨hl, hj, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    obtain ⟨r, hr, hn⟩ := (Option.any_eq_true _ _).1 hj
    have hr' : ws[j]? = some (some r) := by rw [List.getElem?_eq_getElem hl, hr]
    obtain rfl := eq_of_beq hn
    refine ⟨j, hl, r.bits ||| bits, fun e => hb (UInt64.or_eq_zero_iff.1 e).2,
      (Except.ok.inj h).symm.trans ?_, fun k q hk hq e => ?_⟩
    · rw [List.modify_eq_set, hr']; rfl
    · rcases Nat.lt_or_gt_of_ne hk with hk | hk
      · exact distinct_iff.1 hd k j q r hk hq hr' e
      · exact distinct_iff.1 hd j k r q hk hr' hq e.symm
  · rename_i hf
    split at h
    · rename_i j hj
      refine ⟨j, ?_, bits, hb, (Except.ok.inj h).symm, fun k r _ hr e => ?_⟩
      · rw [h4]
        unfold State.watchSlot at hj
        simp only at hj
        split at hj
        · rw [← Option.some.inj hj]; decide
        · have := List.mem_of_find?_eq_some hj
          rw [List.mem_range'_1] at this
          exact Nat.lt_of_lt_of_le this.2 (by decide)
      · have := List.findIdx?_eq_none_iff.1 hf _ (List.mem_of_getElem? hr)
        rw [Option.any_some, e] at this
        simp at this
    · cases h

/-- What the invariants ask of the registrations holds after a registration with a live
notification. -/
private theorem register_keeps (hs : s.Holds) (ho : s.occupied .process i = true) {n : ObjectRef}
    {bits : UInt64} {b : Bool} {ws : List (Option Registration)}
    (hn : named s .notification n = true) (hb : bits ≠ 0)
    (h : s.register (s.recordAt i).watches n bits b = .ok ws) :
    s.recordShaped { s.recordAt i with watches := ws } = true ∧
      (ws.filterMap (·.map (·.notification))).Nodup ∧
        ∀ w ∈ ws.filterMap id, w.notification.generation.toNat ≤
          (s.generationAt .notification w.notification.slot.toNat).toNat := by
  obtain ⟨k1, -, k3, -, -, -, -, -, -, -, -, k12⟩ := hs
  have hm : s.recordAt i ∈ s.processes :=
    mem_records.2 ⟨i, Nat.lt_of_lt_of_eq (occupied_lt ho) k1.1.1.symm, rfl⟩
  have shaped := k1.2.1 _ hm
  obtain ⟨d1, d2⟩ := k3 _ hm
  simp only [State.recordShaped, Bool.and_eq_true, beq_iff_eq] at shaped ⊢
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := shaped
  obtain ⟨j, hj, m, hm0, rfl, others⟩ := register_ok g1 hb d1 h
  obtain ⟨r1, r2, r3⟩ := refAt_of_named hn
  have new : s.registrationShaped ⟨n, m⟩ = true := by
    obtain ⟨o, hx⟩ := occupied_iff.1 r3
    obtain ⟨x, hx, -⟩ := ownerAt_some hx
    have := (Objects.wf_shaped k12.2.1.1.1 hx).1
    have hg : n.generation = x.generation := by
      rw [← r1]; simp only [State.refAt, hx, Option.map_some, Option.getD_some]
    have hp : n.pool = s.table.number .notification := by rw [← r1]; rfl
    simp only [State.registrationShaped, hp, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq, r2, hm0, not_false_eq_true, and_true, true_and]
    rintro e
    rw [← hg, e] at this
    exact absurd this (by decide)
  refine ⟨⟨⟨⟨(List.length_set ..).trans g1, ?_⟩, g3⟩, g4⟩, ?_, fun w hw => ?_⟩
  · refine List.all_eq_true.2 fun w hw => ?_
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact List.all_eq_true.1 g2 w hw
    · exact new
  · refine distinct_iff.2 fun a b r q hab hr hq => ?_
    rw [List.getElem?_set] at hr hq
    by_cases ha : j = a
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left hj] at hr
      rw [ite_eq_right (Nat.ne_of_lt hab)] at hq
      obtain rfl := Option.some.inj (Option.some.inj hr)
      exact fun e => others b q (Nat.ne_of_gt hab) hq e.symm
    · rw [ite_eq_right ha] at hr
      by_cases hb : j = b
      · subst hb
        rw [ite_eq_left rfl, ite_eq_left hj] at hq
        obtain rfl := Option.some.inj (Option.some.inj hq)
        exact others a r (Nat.ne_of_lt hab) hr
      · rw [ite_eq_right hb] at hq
        exact distinct_iff.1 d1 a b r q hab hr hq
  · obtain ⟨_, hw, rfl⟩ := List.mem_filterMap.1 hw
    rcases List.mem_or_eq_of_mem_set hw with hw | e
    · exact d2 w (List.mem_filterMap.2 ⟨_, hw, rfl⟩)
    · obtain rfl := Option.some.inj e
      exact Nat.le_of_eq (congrArg (·.generation.toNat) r1.symm)

/-- **`watch` keeps the invariants.** -/
theorem watch_holds (hs : s.Holds) (h : State.StepBy .watch s s') : Keeps s s' := by
  have hw := hs.1
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have hb := booked_of_layers hl
  obtain ⟨x, hx, hp, h⟩ := h
  cases x <;> cases hx
  rename_i c hd hn bits
  obtain ⟨ho, hn, hz, ⟨ha, ws, hr, rfl⟩ | ⟨-, h⟩⟩ := watch_ok h rfl rfl
  · obtain ⟨r1, r2, r3⟩ := register_keeps hs ho hn hz hr
    have hg : (s.recordAt (objectOf s c.process hd).slot.toNat).stage = 0 := by
      rw [Record.stage, ha]
    have hg' : ({ s.recordAt (objectOf s c.process hd).slot.toNat with watches := ws } :
        Record).stage = 0 := by rw [Record.stage]; simp only [ha]
    refine keeps_step (f := ({ · with watches := ws })) hs ho (.refl hb)
      (.refl ⟨hb.wellFormed, hb.holds, hb.root⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) ?_ r1
      (fun _ => ⟨r2, r3⟩) (fun _ => ha) (fun _ => ha) ⟨by omega, by rw [hg']; decide⟩
      (fun e => absurd ha e) fun hp => ?_
    · have := hs.2.1 _ (occupied_lt ho) ho
      simpa only [Record.matched, ha, beq_self_eq_true, Bool.true_or, Bool.and_true] using this
    · refine ⟨Fades.refl _, Fades.refl _, synced_record (synced_of_holds hs hp) fun x hx => ?_,
        fun _ => id, fun _ e => absurd ha e, swept_early ?_⟩
      · obtain ⟨p, hp, e⟩ := (Option.any_eq_true _ _).1 ((synced_of_holds hs hp).alive x hx)
        refine (Option.any_eq_true _ _).2 ⟨p, hp, ?_⟩
        simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at e ⊢
        refine ⟨e.1, ?_⟩
        rw [recordAt_modifyRecord (Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm)]
        split
        · exact ha
        · exact e.2
      · rw [recordAt_modifyRecord (Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm),
          ite_eq_left rfl, hg']
        decide
  · obtain ⟨d, -, -, -, -, hh, -, -, hv, ha⟩ := running_thread hw hs.2.2.2.2.2.2.2.2.2.2.1 hp.1
    have ho := (processRef_of_live hv).2.2
    have hg : (s.recordAt c.process.slot.toNat).stage = 0 := by rw [Record.stage, ha]
    have hm : s.modifyRecord c.process.slot.toNat id = s := by
      rw [State.modifyRecord, List.modify_id]
    have n := inner_signal hb h
    refine keeps_step (s1 := s) (f := id) hs ho (.refl hb) (by rw [hm]; exact n)
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (hs.2.1 _ (occupied_lt ho) ho)
      (hw.2.1 _ (mem_records.2 ⟨_, Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm, rfl⟩))
      (fun e => absurd rfl e) id (fun _ => ha) ⟨by omega, by rw [id, hg]; decide⟩
      (fun e => absurd ha e) fun hp => ?_
    have S := synced_of_holds hs hp
    obtain ⟨s2, l, h', S', E, -⟩ := signal_synced S ((liveNotification_eq_named _).trans hn) hz
    obtain rfl := Except.ok.inj (h.symm.trans h')
    rw [hm]
    refine ⟨Fades.refl _, Ends.fades S S' E n, S', fun q e => by rw [E.queues, e]; rfl,
      fun _ e => absurd ha e, swept_early ?_⟩
    rw [(Ends.reads E).2.2.2.2.2.1, hg]
    decide

/-! ## Phase 0 and the death notifications -/

/-- The thread of slot `t` has stopped to wait: its wait has ended without results, or its pause, or
it had neither; and it has neither now. -/
structure Halted (s s' : State) (t : Nat) : Prop where
  ended : (∃ m, Ends s s' m ∧ ∀ e ∈ m, e = ⟨t, none, [], false⟩) ∨
    (s.waits.waitAt t).pause ≠ none ∧ s' = unpaused s t false
  idle : (s'.waits.waitAt t).kind = .none ∧ (s'.waits.waitAt t).pause = none

/-- The end of what a thread waits for succeeds from a state that is `Synced`. -/
theorem endWait_synced (hs : Synced s) (ht : s.occupied .thread t = true) (now : UInt64) :
    ∃ s', s.endWait t now = .ok s' ∧ Synced s' ∧ Halted s s' t := by
  have one : ∀ {s'}, Synced s' → Ends s s' [⟨t, none, [], false⟩] → Synced s' ∧ Halted s s' t :=
    fun S E => ⟨S, .inl ⟨_, E, fun e he => List.mem_singleton.1 he⟩,
      SlotEnded.kind (E.ended _ (List.mem_singleton_self _))⟩
  have al := kind_of_aligned hs.aligned t
  obtain ⟨s1, h1, S, h⟩ := cancel_synced hs ht
  obtain ⟨s2, h2, h'⟩ := settle_synced hs ht now
  have settle : inCall (s.ipc.waitAt t).kind = true → Synced s2 ∧ Halted s s2 t := fun hk => by
    rcases h' with ⟨e, -⟩ | ⟨S, E⟩
    · exact absurd (hk.symm.trans e) (by simp)
    · exact one S E
  have cancel : (s.waits.waitAt t).kind ≠ .call → (s.waits.waitAt t).kind ≠ .receive →
      Synced s1 ∧ Halted s s1 t := fun hc hr => by
    rcases h with ⟨-, E⟩ | ⟨hp, rfl⟩ | ⟨⟨hk, hp⟩ | hk | hk, rfl⟩
    · exact one S E
    · have hk := hs.waits.2.2.2.2.2.2.2.2 t
        (hs.waits.1.2.2.1 ▸ Waits.WaitStateLemmas.lt_of_pause hp) hp
      have e := congrArg Waits.ThreadSlot.wait (unpaused_effect hs hp false).2.2.2.2.2.1
      exact ⟨S, .inr ⟨hp, rfl⟩, (congrArg Waits.WaitRecord.kind e :).trans hk,
        (congrArg Waits.WaitRecord.pause e :)⟩
    · exact ⟨S, .inl ⟨[], Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1,
        fun e he => absurd he List.not_mem_nil⟩, hk, hp⟩
    · exact absurd hk hc
    · exact absurd hk hr
  unfold State.endWait
  cases hk : (s.waits.waitAt t).kind with
  | call => exact ⟨s2, h2, settle (by rw [al.2.1.2 hk]; rfl)⟩
  | receive => exact ⟨s2, h2, settle (by rw [al.2.2.2 hk]; rfl)⟩
  | _ => exact ⟨s1, h1, cancel (by rw [hk]; decide) (by rw [hk]; decide)⟩

/-- What the inner steps of the end of the process of slot `i` for `c` do, whose thread is that of
slot `t`: the end of its wait or of its pause, to `s1`, its removal at `now`, to `s2`, the record,
and the death notifications, which end the waits `l`. -/
structure Left (s s' : State) (i t : Nat) (c : Cause) (now : UInt64) (s1 s2 : State)
    (l : List Ending) : Prop where
  halted : Halted s s1 t
  removed : Removed s1 s2 t now
  signals : Ends (s2.modifyRecord i (·.leave c)) s' l
  signalled : ∀ e ∈ l, ∃ r, some r ∈ (s.recordAt i).watches ∧
    s.liveNotification r.notification = true ∧ Signalled s2 r.notification.slot.toNat e
  synced : Synced s1 ∧ Synced s2 ∧ Synced (s2.modifyRecord i (·.leave c)) ∧ Synced s'

/-- **The end of a process succeeds**, with the steps of `Left`. -/
theorem leave_synced (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (c : Cause) (now : UInt64) : ∃ t s1 s2 s' l, s.threadOf (s.processRef i) = some t ∧
      s.endWait t now = .ok s1 ∧ s1.remove t now = .ok s2 ∧
      s.leave i c now false = .ok s' ∧ Left s s' i t c now s1 s2 l := by
  have S := synced_of_holds hs hp
  obtain ⟨hw, -, -, -, -, -, -, -, -, -, hq, -⟩ := hs
  obtain ⟨t, ht, -, hh, hlt⟩ := thread_of_process hw hq ho
  have hot := (home_unique hw hq hh).2.2.2.2.1
  obtain ⟨s1, h1, S1, H⟩ := endWait_synced S hot now
  have f1 : s1.table = s.table ∧ s1.homes = s.homes := by
    rcases H.ended with ⟨m, E, -⟩ | ⟨g, rfl⟩
    · exact ⟨(congrArg State.table E.frame :), (congrArg State.homes E.frame :)⟩
    · exact ⟨rfl, rfl⟩
  have hot1 : s1.occupied .thread t = true := by rw [(reads_of_table f1.1).2.2.2.2.1]; exact hot
  obtain ⟨s2, h2, S2, R⟩ := remove_synced S1 hot1 now
  have f2 : s2.table = s.table ∧ s2.homes = s.homes :=
    ⟨(congrArg State.table R.frame :).trans f1.1, (congrArg State.homes R.frame :).trans f1.2⟩
  have hw2 : s2.waits = s1.waits := (congrArg State.waits R.frame :)
  have S3 : Synced (s2.modifyRecord i (·.leave c)) := synced_record S2 fun x hx => by
    obtain ⟨p, hp, e⟩ := (Option.any_eq_true _ _).1 (S2.alive x hx)
    refine (Option.any_eq_true _ _).2 ⟨p, hp, ?_⟩
    simp only [State.alive, Bool.and_eq_true] at e ⊢
    refine ⟨e.1, ?_⟩
    rw [recordAt_modifyRecord_ne]
    · exact e.2
    · rintro rfl
      have hx' : s.homeAt x = some (s.processRef p.slot.toNat) := by
        rw [← (reads_of_table f2.1).2.1, (processRef_of_live e.1).1, ← hp]
        simp only [State.homeAt, f2.2]
      obtain rfl := Option.some.inj ((home_unique hw hq hx').2.2.1.symm.trans ht)
      exact hx (hw2 ▸ H.idle.1)
  obtain ⟨s', l, h3, S', E, hl⟩ := notify_synced (s.recordAt i).watches S3 fun r hr => by
    have := hw.2.1 _ (mem_records.2 ⟨i, Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm, rfl⟩)
    simp only [State.recordShaped, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1.1.2 _ hr
    simp only [Option.all_some, State.registrationShaped, Bool.and_eq_true, bne_iff_ne] at this
    exact this.2
  refine ⟨t, s1, s2, s', l, ht, h1, h2, leave_ok.2 ⟨rfl, t, s1, s2, ht, h1, h2, h3⟩, H, R,
    E, fun e he => ?_, S1, S2, S3, S'⟩
  obtain ⟨r, hr, hn, g⟩ := hl e he
  refine ⟨r, hr, ?_, g⟩
  have hn : Waits.isOk (s2.table.resolve r.notification .notification) = true := hn
  rw [f2.1] at hn
  exact hn

/-- **The end of a process keeps the invariants**, for a process that is alive and not the root. -/
theorem leave_holds (hs : s.Holds) (hq : s.Quiet) (ho : s.occupied .process i = true)
    (ha : (s.recordAt i).state = .alive) (hr : s.ownerAt .process i ≠ some .kernel)
    (h : s.leave i c now false = .ok s') : Keeps s s' := by
  have hw := hs.1
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, t, s1, s2, ht, h1, h2, h3⟩ := leave_ok.1 h
  have n1 : Inner s s1 := by
    have h1 := h1
    unfold State.endWait at h1
    split at h1
    · exact inner_calls hb hw.1.2.2.2.2.2.2.1 (.inl h1)
    · exact inner_calls hb hw.1.2.2.2.2.2.2.1 (.inl h1)
    all_goals exact inner_waits hb (.inl ⟨t, h1⟩)
  have R := removed_of_ok n1.booked h2
  have b2 := R.booked
  have n3 := inner_notify _ (s := s2.modifyRecord i (·.leave c))
    ⟨b2.wellFormed, b2.holds, b2.root⟩ h3
  have hg : (s.recordAt i).stage = 0 := by rw [Record.stage, ha]
  have space : (s.spaceAt i).head.inFlight = false ∧ (s.spaceAt i).untaken = 0 := by
    simp only [State.spaceAt, List.getD_eq_getElem?_getD]
    cases hx : s.spaces[i]? with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact hq.2 x (List.mem_of_getElem? hx)
  have hm := mem_records.2 ⟨i, Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm, rfl⟩
  refine keeps_step (f := (·.leave c)) hs ho (n1.trans (inner_removed R)) n3
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by cases c <;> rfl) ?_ (fun _ => ⟨List.nodup_nil, nofun⟩)
    nofun (fun e => absurd e hr) ⟨by omega, show 1 < 8 by decide⟩ (fun _ => ⟨space.2, space.1⟩)
    fun hp => ?_
  · have := hw.2.1 _ hm
    simp only [State.recordShaped, Bool.and_eq_true] at this ⊢
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, this.2⟩
  · have S := synced_of_holds hs hp
    obtain ⟨t', _, _, _, l, ht', h1', h2', h3', L⟩ := leave_synced hs hp ho c now
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    obtain rfl := Except.ok.inj (h1.symm.trans h1')
    obtain rfl := Except.ok.inj (h2.symm.trans h2')
    obtain rfl := Except.ok.inj (h.symm.trans h3')
    obtain ⟨S1, S2, S3, S'⟩ := L.synced
    have hw2 : s2.waits = s1.waits := (congrArg State.waits R.frame :)
    have first : Fades s s1 ∧ ∀ q, s.waits.queue q = [] → s1.waits.queue q = [] := by
      rcases L.halted.ended with ⟨m, E, -⟩ | ⟨hp, rfl⟩
      · exact ⟨Ends.fades S S1 E n1, fun q e => by rw [E.queues, e]; rfl⟩
      · obtain ⟨-, u1, u2, u3, u4, u5, u6⟩ := unpaused_effect S hp false
        refine ⟨fades_unpaused n1 u1 (S1.sizes.2.1.trans S.sizes.2.1.symm) u3 fun x => ?_,
          fun q e => by rw [u2]; exact e⟩
        by_cases hx : x = t
        · subst hx; exact .inr ⟨_, .inl rfl, u5, u6⟩
        · exact .inl (u4 x hx)
    refine ⟨Fades.trans first.1 (fades_removed R), Ends.fades S3 S' L.signals n3, S',
      fun q e => ?_, fun _ _ u hu => ?_, swept_early ?_⟩
    · rw [L.signals.queues]
      exact (congrArg (List.filter _) ((congrArg (Waits.State.queue · q) hw2).trans
        (first.2 q e))).trans rfl
    · obtain rfl : u = t := Option.some.inj
        ((home_unique hw hs.2.2.2.2.2.2.2.2.2.2.1 hu).2.2.1.symm.trans ht)
      have idle := L.halted.idle
      rw [← hw2] at idle
      have K := (Ends.slot L.signals u).resolve_right fun ⟨e, _, hx, E⟩ =>
        E.pending.1 (hx ▸ idle.1)
      refine removed_of_idle S' ((SlotKept.kind K).1.trans idle.1)
        ((SlotKept.kind K).2.trans idle.2)
        (K.run.trans ((R.run u).trans (ite_eq_left ⟨rfl, ?_⟩))) ?_
      · refine Bool.eq_false_iff.2 fun e => ?_
        have e : s2.isCurrent u = true := n3.current u e
        unfold State.isCurrent at e
        rw [R.dispatch] at e
        split at e
        · cases e
        · rename_i hn; exact hn e
      · exact Nat.lt_of_lt_of_eq (home_unique hw hs.2.2.2.2.2.2.2.2.2.2.1 hu).1
          (n1.length.trans hw.1.2.2.2.2.2.2.1).symm
    · rw [(Ends.reads L.signals).2.2.2.2.2.1, recordAt_modifyRecord, ite_eq_left rfl]
      · exact Nat.le_refl 1
      · rw [show s2.processes = s.processes from (congrArg State.processes R.frame :).trans
          (congrArg State.processes n1.frame :)]
        exact Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm

/-- What `exit` and `fault` do: nothing, or the end of the process, alive and not the root. -/
theorem endSelf_ok {p : ObjectRef} {x : Step} (h : s.endSelf p c now false = .ok (s', x)) :
    s' = s ∨ s.isRoot p = false ∧ s.alive p = true ∧
      s.leave p.slot.toNat c now false = .ok s' := by
  unfold State.endSelf at h
  split at h
  · exact .inl (Prod.mk.inj (Except.ok.inj h)).1.symm
  · rename_i hr
    split at h
    · rename_i ha
      cases h1 : s.leave p.slot.toNat c now false with
      | error e => rw [h1] at h; cases h
      | ok a => rw [h1] at h; cases h; exact .inr ⟨Bool.eq_false_iff.2 hr, ha, rfl⟩
    · exact .inl (Prod.mk.inj (Except.ok.inj h)).1.symm

/-- **`exit` and `fault` keep the invariants.** -/
theorem self_holds (hs : s.Holds) (h : State.StepBy .exit s s' ∨ State.StepBy .fault s s') :
    Keeps s s' := by
  have key : ∀ {p c now x}, s.Quiet → s.endSelf p c now false = .ok (s', x) → Keeps s s' :=
    fun hq h => by
    rcases endSelf_ok h with rfl | ⟨hr, ha, h⟩
    · exact .same hs
    · simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at ha
      refine leave_holds hs hq (processRef_of_live ha.1).2.2 ha.2 (fun e => ?_) h
      simp only [State.isRoot, ha.1, e, Bool.true_and, beq_self_eq_true] at hr
      cases hr
  rcases h with ⟨x, hx, hp, h⟩ | ⟨x, hx, hp, h⟩ <;> cases x <;> cases hx
  · rename_i q code now
    have h : (s.exit q code now false).map (·.1) = .ok s' := h
    unfold State.exit at h
    split at h
    · cases h
    · obtain ⟨⟨_, x⟩, h1, rfl⟩ := ipc_map_ok.1 h
      exact key hp.2 h1
  · obtain ⟨⟨_, x⟩, h1, rfl⟩ := ipc_map_ok.1 h
    exact key hp.2 h1

end Krepi.Proofs.Lifecycle.LeaveLemmas
