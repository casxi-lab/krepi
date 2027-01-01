module

public import Krepi.Proofs.Lifecycle.CommitLemmas
import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
import Krepi.Proofs.Lifecycle.ChainLemmas
import Krepi.Proofs.Lifecycle.OwnerLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants after the entry of a process

- `entered_nine`: the entry of a process keeps nine of the twelve invariants, those that do not
  follow the owners and not that of the layers below. A commit and the boot of the root use it.
- `init_holds`: a commit that succeeds keeps the twelve.
- `init_children`: the children after a commit, with the new process last.
- `init_writes`: what `State.init` writes, for any process and owner.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.InitLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef Owner Pool)
open Krepi.SpecProperties.Lifecycle (staysIn unchained)
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas (mem_records)
open Krepi.Proofs.Lifecycle.CommitLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas (requeued)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas (Gone fields_of_unchained getD_set)

variable {s s' : State} {p h : ObjectRef} {o : Owner}

private theorem chosen {a : Nat} (h : s.chooseAsid = .ok a) :
    a < s.asids.length ∧ (s.asids[a]?).any (·.held) = false := by
  unfold State.chooseAsid at h
  split at h
  · next i hi =>
    obtain rfl := Except.ok.inj h
    obtain ⟨ha, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨ha, by rw [List.getElem?_eq_getElem ha]; exact hp.1⟩
  · cases h

private theorem ref_ne {x : Nat} (hx : x < s.table.capacity .process) (e : x ≠ p.slot.toNat) :
    s.processRef x ≠ p := fun c => e (by rw [← c]; exact (refAt_slot hx).symm)

section Nine

variable (hE : Entered s s' p h o) (r : Enters s s' p h o)
include r

private theorem occupied_self : s'.occupied .process p.slot.toNat = true := by
  rw [State.occupied, r.ownerAt, ite_eq_left (.inl ⟨rfl, rfl⟩)]; rfl

private theorem owner_ne {x : Nat} (hx : x ≠ p.slot.toNat) :
    s'.ownerAt .process x = s.ownerAt .process x :=
  (r.ownerAt _ _).trans (ite_eq_right (by simp [Gone, hx]))

private theorem thread_ne {x : Nat} (hx : x ≠ h.slot.toNat) :
    s'.ownerAt .thread x = s.ownerAt .thread x :=
  (r.ownerAt _ _).trans (ite_eq_right (by simp [Gone, hx]))

private theorem other_ne {P : Pool} (h1 : P ≠ .process) (h2 : P ≠ .thread) (x : Nat) :
    s'.ownerAt P x = s.ownerAt P x :=
  (r.ownerAt _ _).trans (ite_eq_right (by simp [Gone, h1, h2]))

private theorem self_fields : (s'.recordAt p.slot.toNat).state = .alive ∧
    (s'.recordAt p.slot.toNat).stage = 0 ∧ (s'.recordAt p.slot.toNat).matched = true ∧
    (s'.recordAt p.slot.toNat).watches = noWatches ∧
    ∀ n k, (s'.recordAt p.slot.toNat).passed n k = false := by
  have e := fields_of_unchained (b := .new) (r.record.trans (by rfl))
  refine ⟨e.1, e.2.1, e.2.2.2.1.trans (by decide), e.2.2.2.2.1, fun n k => ?_⟩
  have h0 : Record.new.stage = 0 := rfl
  have h1 : Record.new.progress = none := rfl
  rw [e.2.2.1, Record.passed, h0, h1]
  simp

/-- A live reference from before is not the new process, and is as alive as it was. -/
private theorem live_old {q : ObjectRef} (hq : s.live q = true) :
    q.slot.toNat ≠ p.slot.toNat ∧ q ≠ p ∧ s'.live q = true ∧ s'.alive q = s.alive q := by
  have h1 : q.slot.toNat ≠ p.slot.toNat := fun e => by
    have := (processRef_of_live hq).2.2
    rw [e, State.occupied, r.process.2.2] at this
    cases this
  refine ⟨h1, fun e => h1 (by rw [e]), by rw [r.live, hq]; rfl, ?_⟩
  rw [State.alive, State.alive, r.live, hq, (fields_of_unchained (r.records _ h1)).1]
  rfl

private theorem records_entered (h2 : s.ReasonMatches) (h3 : s.WatchesDistinct)
    (h8 : s.RootAlive) (h10 : s.PlansSettled) :
    s'.ReasonMatches ∧ s'.WatchesDistinct ∧ s'.RootAlive ∧ s'.PlansSettled := by
  obtain ⟨f1, f2, f3, f4, -⟩ := self_fields r
  refine ⟨fun x hx ho => ?_, fun y hy => ?_, fun x hx ho => ?_, fun x hx ho => ?_⟩
  · by_cases e : x = p.slot.toNat
    · rw [e]; exact f3
    · rw [r.capacity] at hx
      rw [State.occupied, owner_ne r e] at ho
      rw [(fields_of_unchained (r.records x e)).2.2.2.1]
      exact h2 x hx ho
  · obtain ⟨x, hx, rfl⟩ := mem_records.1 hy
    by_cases e : x = p.slot.toNat
    · rw [e, f4]
      exact ⟨by decide, fun w hw => absurd hw (by simp [noWatches])⟩
    · rw [(fields_of_unchained (r.records x e)).2.2.2.2.1]
      simp only [State.generationAt, r.refAt]
      exact h3 _ (mem_records.2 ⟨x, r.length ▸ hx, rfl⟩)
  · by_cases e : x = p.slot.toNat
    · rw [e]; exact f1
    · rw [r.capacity] at hx
      rw [owner_ne r e] at ho
      rw [(fields_of_unchained (r.records x e)).1]
      exact h8 x hx ho
  · by_cases e : x = p.slot.toNat
    · rw [e, f1, f2, r.space.1]
      exact ⟨by decide, fun c => absurd rfl c⟩
    · rw [r.capacity] at hx
      rw [State.occupied, owner_ne r e] at ho
      obtain ⟨e1, e2, -, -, -, e3⟩ := fields_of_unchained (r.records x e)
      rw [e1, e2, e3, (r.space.2 x e).1]
      exact h10 x hx ho

include hE

private theorem wellFormed_entered (hw : s.WellFormed) : s'.WellFormed := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hsh, hfree, hn, he⟩ := hw
  obtain ⟨hst1, hst2⟩ := hE.staged
  obtain ⟨x, e, k, a, -, -, hs⟩ := hE.start
  refine ⟨⟨by rw [r.length, r.capacity, l1], ?_⟩, r.shaped, fun x hx ho => ?_, fun k hk ho => ?_,
    fun k hk ho => ?_⟩
  · simp only [r.capacity]
    rw [hs]
    simp [started, hst1, l2, l3, l4, l5, l6, l7, l8, l9, l10]
  · rw [r.capacity] at hx
    have hxi : x ≠ p.slot.toNat := fun c => by rw [c, occupied_self r] at ho; cases ho
    rw [State.occupied, owner_ne r hxi] at ho
    obtain ⟨h1, h2⟩ := hfree x hx ho
    exact ⟨(r.free x hxi ho).trans h1, hst2 x h2⟩
  · rw [r.capacity] at hk
    rw [State.occupied, other_ne r (by decide) (by decide)] at ho
    have e : s'.waits.notificationAt k = s.waits.notificationAt k := by rw [hs]; rfl
    rw [e]
    exact hn k hk ho
  · rw [r.capacity] at hk
    rw [State.occupied, other_ne r (by decide) (by decide)] at ho
    have e : s'.ipc.endpointAt k = s.ipc.endpointAt k := by rw [hs]; rfl
    rw [e, he k hk ho]
    simp only [Objects.ObjectTable.number, Objects.ObjectTable.numberNat, hE.table.first]

private theorem removed_entered (hw : s.WellFormed) (hp : s.ThreadsPaired)
    (h6 : s.ThreadsRemoved) : s'.ThreadsRemoved := by
  intro x hx q hq ha
  rw [Option.mem_def, r.homeAt] at hq
  split at hq
  · obtain rfl := Option.some.inj hq
    rw [State.alive, r.live, beq_self_eq_true, Bool.or_true, (self_fields r).1] at ha
    cases ha
  · next e =>
    rw [r.capacity] at hx
    rw [(live_old r (home_unique hw hp hq).2.2.2.1).2.2.2] at ha
    obtain ⟨_, _, _, _, -, -, hs⟩ := hE.start
    have e1 : s'.isCurrent x = s.isCurrent x := by rw [hs]; rfl
    have e2 : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k := fun k => by rw [hs]; rfl
    have hm := h6 x hx q hq ha
    simp only [State.removed, Waits.State.waitAt, Ipc.State.waitAt, Ipc.State.replyAt,
      (r.rows x e).1, (r.rows x e).2, e1, e2, r.capacity, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hm ⊢
    exact ⟨hm.1, fun k hk => ⟨(hm.2 k hk).1, fun c => (hm.2 k hk).2 (r.queue k x c)⟩⟩

private theorem swept_entered (hw : s.WellFormed) (hp : s.ThreadsPaired) (h7 : s.Swept)
    (hT : s.table.WellFormed) : s'.Swept := by
  intro x hx ho
  rw [r.capacity] at hx
  obtain ⟨-, f2, -, -, f5⟩ := self_fields r
  by_cases e : x = p.slot.toNat
  · rw [e]
    simp [State.scansSwept, State.stagesSwept, f2, f5]
  · rw [State.occupied, owner_ne r e] at ho
    have hpr : s'.processRef x = s.processRef x := congrFun (congrFun r.refAt _) _
    have hth : s'.threadOf (s.processRef x) = s.threadOf (s.processRef x) :=
      (r.threadOf _).trans (ite_eq_right (ref_ne hx e))
    obtain ⟨e1, hst, hpa, -⟩ := fields_of_unchained (r.records x e)
    obtain ⟨⟨g2, g3, g4, g5⟩, g6, g9, g11⟩ := h7 x hx ho
    obtain ⟨_, _, _, _, -, -, hs⟩ := hE.start
    have hend : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k := fun k => by rw [hs]; rfl
    have hn : ∀ {n k}, 1 ≤ n → (s.recordAt x).passed n k = true →
        (s.recordAt x).state ≠ .alive := fun {n k} h1 h2 h3 => by
      simp only [Record.passed, Record.stage, h3, Nat.not_lt_zero, decide_false, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at h2
      omega
    have hn' : ∀ {n}, 1 ≤ n → n ≤ (s.recordAt x).stage → (s.recordAt x).state ≠ .alive :=
      fun {n} h1 h2 h3 => by simp only [Record.stage, h3] at h2; omega
    have hthr : ∀ y, s.threadOf (s.processRef x) = some y → y ≠ h.slot.toNat := fun y hy c => by
      have := (home_unique hw hp (threadOf_some hy).2).2.2.2.2.1
      rw [c, State.occupied, r.thread.2.2] at this
      cases this
    unfold State.scansSwept State.stagesSwept
    simp only [hst, hpa, hpr, hth, r.capacity, r.slots, hend, hE.ledger.lentAt, State.owns,
      other_ne r (P := .endpoint) (by decide) (by decide),
      other_ne r (P := .notification) (by decide) (by decide), State.occupied]
    refine ⟨⟨g2, fun k hk hk' hok y hy hb => ?_, g4, fun j hj hj' => ?_⟩, fun h6 y hy => ?_,
      fun h9 => ?_, fun h11 => ?_⟩
    · have hr : s'.threadRef y = s.threadRef y := congrFun (congrFun r.refAt .thread) y
      have hd := g3 k hk hk' hok y hy (hb.trans hr)
      simp only [State.drainedAt, hend, r.capacity, r.refAt, Bool.and_eq_true,
        List.all_eq_true] at hd ⊢
      refine ⟨hd.1, fun z hz => ?_⟩
      by_cases c : z = h.slot.toNat
      · rw [Ipc.State.waitAt, c, r.row]; rfl
      · simpa only [Ipc.State.waitAt, Ipc.State.replyAt, (r.rows z c).1] using hd.2 z hz
    · rw [(r.idle x hx e (hn (by decide) hj')).2.2 j]
      exact g5 j hj hj'
    · simpa only [Ipc.State.replyAt, (r.rows y (hthr y hy)).1,
        hE.ledger.source y (hthr y hy)] using g6 h6 y hy
    · rw [(r.space.2 x e).1, (r.space.2 x e).2]
      exact g9 h9
    · obtain ⟨g1, g2, g3⟩ := g11 h11
      have hna := hn' (show 1 ≤ 11 by decide) (Nat.le_of_eq h11.symm)
      obtain ⟨c1, c2, -⟩ := r.idle x hx e hna
      refine ⟨c1.trans g1, by rw [c2]; exact g2, fun y hy => ⟨(g3 y hy).1, fun z hz => ?_⟩⟩
      rw [hE.ledger.creatorAt]
      split
      · intro c
        cases o with
        | kernel => cases c
        | process q =>
          have h1 := (threadOf_some hy).2
          rw [(threadOf_some c).2] at h1
          have h2 := hE.owner q rfl
          rw [Option.some.inj h1, alive_processRef hT ho] at h2
          exact hna (beq_iff_eq.1 h2)
      · exact (g3 y hy).2 z hz

private theorem spaces_entered (hw : s.WellFormed) (h9 : s.SpacesMatch) : s'.SpacesMatch := by
  obtain ⟨g1, g2⟩ := h9
  obtain ⟨-, f2, -⟩ := self_fields r
  obtain ⟨_, _, _, a, ha, -, hs⟩ := hE.start
  obtain ⟨ha1, ha2⟩ := chosen ha
  have hi := r.process.2.1
  obtain ⟨g, hg1, hg2⟩ : ∃ g : UInt64, s'.asids = s.asids.set a ⟨true, g⟩ ∧
      s'.addressSpaces = s.addressSpaces.set p.slot.toNat (some ⟨a + 1, g⟩) := by
    rw [hs]; exact ⟨_, rfl, rfl⟩
  have hsp : ∀ x, s'.addressSpaces.getD x none = if x = p.slot.toNat then some ⟨a + 1, g⟩
      else s.addressSpaces.getD x none := fun x => by
    rw [hg2]
    exact getD_set _ (by rw [hw.1.2.2.2.1]; exact hi) _ _ x
  -- an address space from before is not that of the chosen ASID
  have hold : ∀ x y, s.addressSpaces.getD x none = some y → x ≠ p.slot.toNat ∧
      y.asid ≠ a + 1 := fun x y hy => by
    have hx : x < s.table.capacity .process := Nat.lt_of_not_le fun hle => by
      have hle : s.addressSpaces.length ≤ x := by rw [hw.1.2.2.2.1]; exact hle
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle] at hy
    have := g1 x hx
    rw [State.spaceMatched, hy] at this
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩ := this
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, State.occupied, r.process.2.2] at h1; cases h1
    · rw [e, Nat.add_sub_cancel] at h4
      rw [h4] at ha2; cases ha2
  have hall : ∀ (n x : Nat) (u : Option AddressSpace), (s.addressSpaces.take n)[x]? = some u →
      s.addressSpaces.getD x none = u := fun n x u hu => by
    rw [List.getElem?_take] at hu
    split at hu
    · rw [List.getD_eq_getElem?_getD, hu]; rfl
    · cases hu
  refine ⟨fun x hx => ?_, fun b hb hh => ?_⟩
  · rw [r.capacity] at hx
    have hm := g1 x hx
    unfold State.spaceMatched at hm ⊢
    rw [hsp]
    by_cases e : x = p.slot.toNat
    · rw [e, ite_eq_left rfl]
      simp only [occupied_self r, f2, hg1, hg2, Nat.add_sub_cancel, List.getElem?_set,
        ↓reduceIte, ha1, List.take_set_of_le (Nat.le_refl _), Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true]
      refine ⟨by simp, fun u hu => ?_⟩
      obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 hu
      cases u with
      | none => rfl
      | some u => simpa using (hold y u (hall _ _ _ hy)).2
    · rw [ite_eq_right e, State.occupied, owner_ne r e, ← State.occupied,
        (fields_of_unchained (r.records x e)).2.1]
      cases hu : s.addressSpaces.getD x none with
      | none => rw [hu] at hm; exact hm
      | some u =>
        rw [hu] at hm
        have hua := (hold x u hu).2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hm ⊢
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hm
        refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, fun v hv => ?_⟩
        · rw [hg1, List.getElem?_set_ne (by omega)]; exact h4
        · obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 hv
          rw [hg2, List.getElem?_take] at hy
          split at hy
          · next hyx =>
            rw [List.getElem?_set] at hy
            split at hy
            · split at hy
              · obtain rfl := Option.some.inj hy
                simpa using Ne.symm hua
              · cases hy
            · exact h5 v (List.mem_iff_getElem?.2 ⟨y, by
                rw [List.getElem?_take, ite_eq_left hyx]; exact hy⟩)
          · cases hy
  · simp only [r.capacity, hsp]
    rw [hg1, List.length_set] at hb
    by_cases e : b = a
    · exact ⟨p.slot.toNat, hi, by simp [e]⟩
    · rw [hg1, List.getElem?_set_ne (Ne.symm e)] at hh
      obtain ⟨x, hx, hxa⟩ := g2 b hb hh
      refine ⟨x, hx, ?_⟩
      obtain ⟨y, hy, hya⟩ := (Option.any_eq_true _ _).1 hxa
      rw [ite_eq_right (hold x y hy).1]
      exact hxa

private theorem paired_entered (hw : s.WellFormed) (hp : s.ThreadsPaired)
    (hno : ∀ x, s.ownerAt .process x ≠ some (.process p)) : s'.ThreadsPaired := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := id hp
  refine ⟨fun x hx => ?_, fun x hx ho => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [r.capacity] at hx
    have hm := g1 x hx
    unfold State.paired at hm ⊢
    rw [r.homeAt]
    by_cases e : x = h.slot.toNat
    · rw [e, ite_eq_left rfl]
      have h1 : s'.ownerAt .process p.slot.toNat = some o :=
        (r.ownerAt _ _).trans (ite_eq_left (.inl ⟨rfl, rfl⟩))
      have h2 : s'.ownerAt .thread h.slot.toNat = some o :=
        (r.ownerAt _ _).trans (ite_eq_left (.inr ⟨rfl, rfl⟩))
      simp only [State.occupied, h1, h2, r.live, r.threadOf, hE.ledger.creatorAt, ↓reduceIte,
        beq_self_eq_true, Bool.or_true, Option.isSome_some, Bool.and_self, Bool.true_and,
        beq_iff_eq]
      cases o with
      | kernel => rfl
      | process q =>
        have hq := hE.owner q rfl
        rw [State.alive, Bool.and_eq_true] at hq
        exact (ite_eq_right (live_old r hq.1).2.1).symm
    · rw [ite_eq_right e]
      cases hh : s.homeAt x with
      | none =>
        rw [hh] at hm
        simpa only [State.occupied, thread_ne r e] using hm
      | some q =>
        obtain ⟨h1, h2, h3, -⟩ := live_old r (home_unique hw hp hh).2.2.2.1
        rw [hh] at hm
        simp only [State.occupied, thread_ne r e, owner_ne r h1, h3, r.threadOf, h2,
          hE.ledger.creatorAt, e, ↓reduceIte, (home_unique hw hp hh).2.2.2.1] at hm ⊢
        cases hwn : s.ownerAt .process q.slot.toNat with
        | none => rw [hwn] at hm; exact hm
        | some w =>
          cases w with
          | kernel => rw [hwn] at hm; exact hm
          | process w =>
            rw [hwn] at hm
            have : w ≠ p := fun c => hno _ (by rw [hwn, c])
            simpa only [this, ↓reduceIte] using hm
  · rw [show s'.processRef x = s.processRef x from congrFun (congrFun r.refAt _) _, r.threadOf]
    split
    · rfl
    · next e =>
      have hxi : x ≠ p.slot.toNat := fun c => e (by rw [c]; exact r.process.1)
      rw [r.capacity] at hx
      rw [State.occupied, owner_ne r hxi] at ho
      exact g2 x hx ho
  · rw [hE.ledger.first, g3, hE.table.first]
  · rw [r.capacity, ← g4]
    simp only [Objects.ObjectTable.capacity, hE.ledger.caps]
  · rw [r.capacity] at hx
    by_cases e : x = h.slot.toNat
    · obtain ⟨y, h1, h2⟩ := hE.ledger.slot
      obtain ⟨z, h3, -, -, h4⟩ := hE.table.thread
      rw [e] at hx ⊢
      have := (h1.symm.trans (g5 _ hx)).trans h3
      rw [h2, h4, Option.some.inj this]
    · rw [hE.ledger.slots x e, g5 x hx]
      rcases hE.table.others .thread x (by simp [Gone, e]) with c | ⟨c, -⟩
      · exact c.symm
      · cases c

end Nine

/-- **The entry of a process keeps nine invariants**, all but those of the chains, of the owners and
of the layers below. -/
theorem entered_nine (hE : Entered s s' p h o) (hw : s.WellFormed) (h2 : s.ReasonMatches)
    (h3 : s.WatchesDistinct) (h4 : s.ChildrenLinked) (h6 : s.ThreadsRemoved) (h7 : s.Swept)
    (h8 : s.RootAlive) (h9 : s.SpacesMatch) (h10 : s.PlansSettled) (h11 : s.ThreadsPaired)
    (hT : s.table.WellFormed) (hno : ∀ x, s.ownerAt .process x ≠ some (.process p)) :
    s'.WellFormed ∧ s'.ReasonMatches ∧ s'.WatchesDistinct ∧ s'.ThreadsRemoved ∧ s'.Swept ∧
      s'.RootAlive ∧ s'.SpacesMatch ∧ s'.PlansSettled ∧ s'.ThreadsPaired := by
  have r := hE.reads hw h11 h4
  obtain ⟨a2, a3, a8, a10⟩ := records_entered r h2 h3 h8 h10
  exact ⟨wellFormed_entered hE r hw, a2, a3, removed_entered hE r hw h11 h6,
    swept_entered hE r hw h11 h7 hT, a8, spaces_entered hE r hw h9, a10,
    paired_entered hE r hw h11 hno⟩

/-! ## The commit -/

/-- The children and the owners after the entry of a process with the process `q` as its owner. -/
private theorem owners_entered {q : ObjectRef} (hE : Entered s s' p h (.process q)) (hs : s.Holds) :
    (s'.ChildrenLinked ∧ ∀ x, x ≠ p.slot.toNat → s.occupied .process x = true →
      s'.childrenAt x = if x = q.slot.toNat then s.childrenAt q.slot.toNat ++ [p.slot.toNat]
        else s.childrenAt x) ∧ s'.OwnersAcyclic := by
  obtain ⟨hw, -, -, h4, h5, -, -, -, -, -, h11, -⟩ := hs
  have r := hE.reads hw h11 h4
  have hq := hE.owner q rfl
  rw [State.alive, Bool.and_eq_true] at hq
  obtain ⟨q1, q2, q3⟩ := processRef_of_live hq.1
  obtain ⟨p1, p2, p3⟩ := r.process
  have hno := OwnerLemmas.owner_ne_of_free h5 p3
  have href : ∀ x, s'.processRef x = s.processRef x := fun x => congrFun (congrFun r.refAt _) x
  have hown : s'.ownerAt .process p.slot.toNat = some (.process q) :=
    (r.ownerAt _ _).trans (ite_eq_left (.inl ⟨rfl, rfl⟩))
  refine ⟨?_, fun x hx ho => ?_, ?_⟩
  · obtain ⟨_, _, _, _, -, -, hs'⟩ := hE.start
    have := ChainLemmas.childrenLinked_init (t := s) (r := p) (w := q) rfl rfl hw h4
      ⟨r.capacity _, fun x hx => owner_ne r hx, fun x _ => href x,
        fun y _ hy => by rw [r.live, hy]; rfl⟩ q3 p3 (by rw [hown, q1])
      (by rw [href, p1]; exact hno) rfl (by rw [hs']; rfl)
    exact ⟨this.1, this.2.2⟩
  · have hc := r.capacity .process
    have hold : ∀ n, ∀ x, x ≠ p.slot.toNat → s'.reachesKernel n x = s.reachesKernel n x :=
      fun n x hx => OwnerLemmas.reachesKernel_congr (P := (· ≠ p.slot.toNat))
        (fun y hy => ⟨owner_ne r hy, fun w hw' => by
          have hl := live_old r (OwnerLemmas.live_owner h5 hw')
          exact ⟨hl.2.2.1.trans (OwnerLemmas.live_owner h5 hw').symm, fun _ => hl.1⟩⟩) n hx
    rw [hc] at hx ⊢
    by_cases e : x = p.slot.toNat
    · obtain ⟨n, hn⟩ : ∃ n, s.table.capacity .process = n + 1 :=
        ⟨s.table.capacity .process - 1, by omega⟩
      have ht := OwnerLemmas.reachesKernel_tight p2 (ChainLemmas.free_iff.2 p3)
        (h5.1 _ q2 q3)
      have hl := live_old r hq.1
      rw [hn, Nat.add_sub_cancel] at ht
      rw [e, hn, OwnerLemmas.reachesKernel_process hown, hl.2.2.1, hold n _ hl.1, ht]
      rfl
    · rw [hold _ x e]
      rw [State.occupied, owner_ne r e] at ho
      exact h5.1 x hx ho
  · rw [r.capacity, ← h5.2]
    refine congrArg List.length (List.filter_congr fun x _ => ?_)
    by_cases e : x = p.slot.toNat
    · rw [e, hown, p3]; rfl
    · rw [owner_ne r e]

/-- What a commit has done, from a step of the entry `init`. -/
theorem init_ok (hs : s.Holds) (h : State.StepBy .init s s') : ∃ c a now r,
    (requeued s c.thread now).Holds ∧ Committed (requeued s c.thread now) s' c a now r ∧
      Entered (requeued s c.thread now) s' r.child r.thread (.process c.process) ∧
      s'.LayersHold := by
  obtain ⟨x, hx, hp, h⟩ := h
  cases x <;> cases hx
  next c a now =>
  simp only [State.call] at h
  cases hc : s.commit c a now with
  | error e => rw [hc] at h; cases h
  | ok g =>
    rw [hc] at h
    obtain rfl := Except.ok.inj h
    exact ⟨c, a, now, g.2, commit_ok hs hp.1 hc⟩

/-- **A commit that succeeds keeps the twelve invariants.** -/
theorem init_holds (hs : s.Holds) (h : State.StepBy .init s s') : s'.Holds := by
  obtain ⟨c, a, now, r, hz, -, hE, hL⟩ := init_ok hs h
  obtain ⟨⟨k4, -⟩, k5⟩ := owners_entered hE hz
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12⟩ := hz
  obtain ⟨k1, k2, k3, k6, k7, k8, k9, k10, k11⟩ := entered_nine hE z1 z2 z3 z4 z6 z7 z8 z9 z10
    z11 z12.2.1.1.1 (OwnerLemmas.owner_ne_of_free z5 (hE.reads z1 z11 z4).process.2.2)
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, hL⟩

/-- **The children after a commit**: those of a process that stays are the ones from before, with
the new process last when it is the owner. -/
theorem init_children (hs : s.Holds) (h : State.StepBy .init s s') {x : Nat}
    (hx : staysIn s s' .process x) : s'.childrenAt x = s.childrenAt x ∨
      ∃ j, s.occupied .process j = false ∧ s'.owns (s.processRef x) .process j = true ∧
        s'.childrenAt x = s.childrenAt x ++ [j] := by
  obtain ⟨c, a, now, r, hz, -, hE, -⟩ := init_ok hs h
  have hr := hE.reads hz.1 hz.2.2.2.2.2.2.2.2.2.2.1 hz.2.2.2.1
  have hq := hE.owner _ rfl
  rw [State.alive, Bool.and_eq_true] at hq
  have h1 := OwnerLemmas.childrenInOrder_init (s := requeued s c.thread now) hr.process.2.2
    ((hr.ownerAt _ _).trans ((ite_eq_left (.inl ⟨rfl, rfl⟩)).trans
      (by rw [(processRef_of_live hq.1).1]))) (owners_entered hE hz).1.2 hx
  rw [childrenAt_congr (s := s) (s' := requeued s c.thread now) rfl fun _ => ⟨rfl, rfl⟩] at h1
  exact h1

/-! ## The writes of `init` -/

/-- **What `State.init` writes**, for any process and owner: the records alone; for the kernel
domain that of the process; and for a process as the owner that of the new process, in a free slot,
with the links of the former last child and of the owner. -/
theorem init_writes (hs : s.Holds) (p : ObjectRef) (o : Owner) :
    let s' := s.init p o
    let i := p.slot.toNat
    { s' with processes := s.processes } = s ∧ s'.processes.length = s.processes.length ∧
      match o with
      | .kernel => s'.processes = s.processes.set i .new
      | .process o =>
        let last := (s.recordAt o.slot.toNat).lastChild
        i < s.processes.length → s.occupied .process i = false →
          s.occupied .process o.slot.toNat = true →
            s'.recordAt i = { Record.new with previousSibling := last } ∧
              (∀ j, j ≠ i → unchained (s'.recordAt j) = unchained (s.recordAt j) ∧
                (j ≠ o.slot.toNat → some j ≠ last → s'.recordAt j = s.recordAt j)) ∧
              (s'.recordAt o.slot.toNat).lastChild = some i := by
  refine ⟨by rw [init_over (s := s) rfl], init_length s p o, ?_⟩
  cases o with
  | kernel =>
    simp only [State.init, State.modifyRecord]
    exact List.ext_getElem? fun j => by
      simp only [List.getElem?_modify, List.getElem?_set]
      split
      · next e =>
        split
        · next hj => simp [← e, hj]
        · next hj => simp [← e, Nat.not_lt.1 hj]
      · simp
  | process q =>
    intro hi hf ho
    have hq := occupied_lt ho
    have hlen := ChainLemmas.processes_length hs.1
    have hch := ChainLemmas.chained_of_linked hq (hs.2.2.2.1 _ hq ho)
    have hne : p.slot.toNat ≠ q.slot.toNat := fun e => by rw [e, ho] at hf; cases hf
    obtain ⟨h1, h2⟩ := ChainLemmas.init_recordAt (s := s) (r := p) (w := q) rfl rfl hch hne
      (fun hm => by
        have := (ChainLemmas.owner_of_child hs.1 hs.2.2.2.1 hm).2
        rw [State.occupied, this] at hf; cases hf) hi (hlen ▸ hq)
      (fun y hy => hlen ▸ ChainLemmas.childrenAt_lt hs.1 hy)
    refine ⟨h1.trans (by rw [← hch.last]), fun j hj => ?_, ?_⟩
    · rw [h2 j hj]
      refine ⟨rfl, fun hjq hjl => ?_⟩
      rw [← hch.last, ite_eq_right hjq, ite_eq_right hjq, ite_eq_right (Ne.symm hjl)]
    · rw [h2 _ (Ne.symm hne)]
      exact ite_eq_left rfl

end Krepi.Proofs.Lifecycle.InitLemmas
