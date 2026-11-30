module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
public import Krepi.Proofs.Objects.ReleaseObjectLemmas

/-!
# Objects: lemmas about the reap of a process

Lemmas about `Kernel.reap` of the specification of the `objects` component:

- `reap_onlyTables_used`: a record that passes the check of the release of a
  process slot counts no usage but its page-table pages;
- `reap_owns_nothing`: with the invariants, the process of such a slot owns
  no slot of any pool and has the abstract counts of 0;
- `reap_core`: the release of the process slot and of its thread slot, both
  owned by `o`, with the limits of the process merged into the record of the
  owner's domain and one child process credited to it, keeps the state
  well-formed and every functional invariant;
- `reap_ok`, which takes the transition apart, `reap_wellFormed`, and
  `reap_holds`, the conjunction that an induction over the reachable states
  uses.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## The process that is reaped -/

/-- A record that passes the check of the release of a process slot counts no
usage but its page-table pages. -/
theorem reap_onlyTables_used {r : QuotaRecord} (h : r.onlyTables = true) {j : Item}
    (hj : j ≠ .pageTables) : (r.get j).used = 0 := by
  simp only [QuotaRecord.onlyTables, Item.all, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  cases j <;> simp_all

/-- With the invariants, the process of an allocated process slot whose record
counts no usage but its page-table pages owns no slot of any pool and has the
abstract counts of 0. -/
theorem reap_owns_nothing {s : Kernel} {p : Nat} {x : Slot} (hs : s.WellFormed) (hh : s.Holds)
    (hsl : s.table.slot? .process p = some x) (hown : x.owner?.isSome = true)
    (hot : x.record.onlyTables = true) :
    (∀ q, s.table.ownedIn q (.process (s.table.processRef p x)) = 0) ∧ s.heldAt p = Held.zero := by
  have hD : (⟨.process (s.table.processRef p x), x.record, some p⟩ : Domain) ∈ s.table.domains :=
    (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)
  have hu := fun j hj => hh.2.2.2.2.2.1 _ hD j (mem_item_all j) |>.symm.trans
    (reap_onlyTables_used hot hj)
  have hpr : s.table.ownedIn .process (.process (s.table.processRef p x)) = 0 :=
    hu .childProcesses (by simp)
  have hth : s.table.ownedIn .thread (.process (s.table.processRef p x)) = 0 := by
    by_cases hne : s.table.ownedIn .thread (.process (s.table.processRef p x)) = 0
    · exact hne
    · have hm : Owner.process (s.table.processRef p x) ∈ s.table.ownersIn .thread :=
        List.count_pos_iff.1 (Nat.pos_of_ne_zero hne)
      have := hh.2.1 _ (List.mem_append_right _ hm)
      exact absurd (this.trans hpr) hne
  refine ⟨fun q => ?_, ?_⟩
  · cases q
    · exact hpr
    · exact hth
    · exact hu .endpoints (by simp)
    · exact hu .notifications (by simp)
    · simp [ObjectTable.ownedIn, ObjectTable.ownersIn, wf_directory hs.1, Slot.owner?]
    · have hg : s.table.allocatedIn .deviceGrant = 0 := hh.2.2.2.1
      rw [allocatedIn_eq_length] at hg
      have := List.count_le_length (a := Owner.process (s.table.processRef p x))
        (l := s.table.ownersIn .deviceGrant)
      simp only [ObjectTable.ownedIn]
      omega
  · have h₁ := hu .capabilitySlots (by simp)
    have h₂ := hu .committedPages (by simp)
    have h₃ := hu .loadedPages (by simp)
    simp only [Kernel.owned, Option.elim] at h₁ h₂ h₃
    rcases hx : s.heldAt p with ⟨a, b, c⟩
    rw [hx] at h₁ h₂ h₃
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    rfl

/-! ## The release of a slot, on the owners -/

/-- After the release of slot `i` of pool `P` on the table, each owner owns
one slot less of `P` when it owned that slot, and as many as before
otherwise. -/
theorem reap_release_owned {u : ObjectTable} {P : Pool} {i : Nat} {x s' : Slot} {c : Counts}
    (hsl : u.slot? P i = some x) (hs' : s'.owner? = none) (q : Pool) (o' : Owner) :
    ((u.setSlot P i s').setCounts P c).ownedIn q o' =
      u.ownedIn q o' - (if q = P ∧ x.owner? = some o' then 1 else 0) := by
  have e : ((u.setSlot P i s').setCounts P c).ownedIn q o' = (u.setSlot P i s').ownedIn q o' := by
    simp [ObjectTable.ownedIn]
  rw [e]
  by_cases hq : q = P
  · subst hq
    rw [ownedIn_setSlot hsl, hs']
    by_cases h : x.owner? = some o' <;> simp [h]
  · simp only [ObjectTable.ownedIn, ownersIn_setSlot_ne _ _ _ hq, hq, false_and, ite_false,
      Nat.sub_zero]

/-- After the release of slot `i` of pool `P` on the table, the pool has one
allocated slot less. -/
theorem reap_release_allocated {u : ObjectTable} {P : Pool} {i : Nat} {x s' : Slot} {c : Counts}
    (hsl : u.slot? P i = some x) (hown : x.owner?.isSome = true) (hs' : s'.owner? = none)
    (q : Pool) :
    ((u.setSlot P i s').setCounts P c).allocatedIn q =
      u.allocatedIn q - (if q = P then 1 else 0) := by
  have e : ((u.setSlot P i s').setCounts P c).allocatedIn q = (u.setSlot P i s').allocatedIn q := by
    rw [allocatedIn_eq_length, allocatedIn_eq_length, ownersIn_setCounts]
  rw [e]
  by_cases hq : q = P
  · subst hq
    rw [allocatedIn_setSlot hsl, hs']
    simp [hown]
  · rw [allocatedIn_eq_length, allocatedIn_eq_length, ownersIn_setSlot_ne _ _ _ hq,
      ite_eq_right hq, Nat.sub_zero]

/-- On a well-formed table, the live domain of process slot `p` is that of its
slot. -/
theorem reap_domain_of_slot {t : ObjectTable} (ht : t.WellFormed) {p : Nat} {x : Slot}
    (hsl : t.slot? .process p = some x) {d : Domain} (hd : d ∈ t.domains) (h : d.slot = some p) :
    d = ⟨.process (t.processRef p x), x.record, some p⟩ := by
  rcases (wf_mem_domains ht).1 hd with rfl | ⟨i, y, hy, -, rfl⟩
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    rw [hsl] at hy
    cases hy
    rfl

/-! ## The core -/

/-- The release of process slot `p` and of thread slot `q`, both owned by `o`,
with the limits of the process merged into the record of the owner's domain
`D₀` and one child process credited to it: the state keeps well-formedness
and every functional invariant. -/
theorem reap_core {s s₁ : Kernel} {p q : Nat} {ps ts sp sq : Slot} {cp cq : Counts}
    {target thread : ObjectRef} {o : Owner} {D₀ : Domain} {cls : AllocClass}
    {r₁ r₂ r₁'' : QuotaRecord} {R T : ObjectTable} (hs : s.WellFormed) (hh : s.Holds)
    (hp : s.table.slot? .process p = some ps) (hpo : ps.owner? = some o)
    (hrp : ObjectTable.releaseCopy .process target ps (s.table.counts .process) = .ok (sp, cp))
    (hq : s.table.slot? .thread q = some ts) (hqo : ts.owner? = some o)
    (hrq : ObjectTable.releaseCopy .thread thread ts (s.table.counts .thread) = .ok (sq, cq))
    (hR : R = (((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q
      sq).setCounts .thread cq)
    (hDo : D₀.owner = o) (hDp : D₀.slot ≠ some p)
    (hm : D₀.record.merge ps.record = .ok (r₁, r₂))
    (hcr : r₁.credit .childProcesses 1 cls = .ok r₁'') (hT : OwnerRecordStep R T D₀ r₁'')
    (ht₁ : s₁.table = T) (hh₁ : s₁.held = s.held) (hb₁ : s₁.booted = s.booted)
    (hr₁ : s₁.rootStart = s.rootStart) : s₁.WellFormed ∧ s₁.Holds := by
  obtain ⟨hwf₁, hpown, hspo, -, -, hpot⟩ := release_table hs.1 hp hrp
  have hq₁ : ((s.table.setSlot .process p sp).setCounts .process cp).slot? .thread q = some ts := by
    rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), hq]
  have hc₁ : ((s.table.setSlot .process p sp).setCounts .process cp).counts .thread =
      s.table.counts .thread := by
    rw [counts_setCounts, ite_eq_right (by simp), counts_setSlot]
  rw [← hc₁] at hrq
  obtain ⟨hwf, hqown, hsqo, -, -, -⟩ := release_table hwf₁ hq₁ hrq
  rw [← hR] at hwf
  obtain ⟨hno, hheld0⟩ := reap_owns_nothing hs hh hp hpown (hpot rfl)
  have hT' := hT
  obtain ⟨hcaps, hTwf, hTo, -, hD₀R, hTmo, -, hTsum, hTmem⟩ := hT'
  -- the live domains
  have hdR : R.domains = ((s.table.setSlot .process p sp).setCounts .process cp).domains := by
    rw [hR, domains_setCounts, domains_setSlot_ne _ _ _ (by simp)]
  have hsumR : ∀ g : Domain → Nat, (R.domains.map g).sum +
      g ⟨.process (s.table.processRef p ps), ps.record, some p⟩ = (s.table.domains.map g).sum := by
    intro g
    have := sum_domains_setSlot_process hp sp g
    simp only [hpown, hspo, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false,
      Nat.add_zero] at this
    rw [hdR, domains_setCounts]
    exact this
  have hmemR : ∀ d, d ∈ R.domains ↔ d ∈ s.table.domains ∧ d.slot ≠ some p := by
    intro d
    rw [hdR, domains_setCounts, mem_domains_setSlot_process hp]
    simp [hspo]
  -- the owners
  have hO : ∀ q' o', T.ownedIn q' o' =
      s.table.ownedIn q' o' - (if (q' = .process ∨ q' = .thread) ∧ o' = o then 1 else 0) := by
    intro q' o'
    have e : T.ownedIn q' o' = R.ownedIn q' o' := by simp only [ObjectTable.ownedIn, hTo]
    rw [e, hR, reap_release_owned hq₁ hsqo, reap_release_owned hp hspo, hpo, hqo]
    by_cases h₁ : q' = .process
    · subst h₁
      by_cases h₂ : o = o'
      · subst h₂; simp
      · simp [h₂, Ne.symm h₂]
    · by_cases h₂ : q' = .thread
      · subst h₂
        by_cases h₃ : o = o'
        · subst h₃; simp
        · simp [h₃, Ne.symm h₃]
      · simp [h₁, h₂]
  have hA : ∀ q', T.allocatedIn q' =
      s.table.allocatedIn q' - (if q' = .process ∨ q' = .thread then 1 else 0) := by
    intro q'
    have e : T.allocatedIn q' = R.allocatedIn q' := by
      rw [allocatedIn_eq_length, allocatedIn_eq_length, hTo]
    rw [e, hR, reap_release_allocated hq₁ hqown hsqo, reap_release_allocated hp hpown hspo]
    by_cases h₁ : q' = .process
    · subst h₁; simp
    · by_cases h₂ : q' = .thread
      · subst h₂; simp
      · simp [h₁, h₂]
  have hsub : ∀ q' o', o' ∈ T.ownersIn q' → o' ∈ s.table.ownersIn q' ∧
      o' ≠ .process (s.table.processRef p ps) := by
    intro q' o' hm
    have h₁ : 0 < T.ownedIn q' o' := List.count_pos_iff.2 hm
    rw [hO] at h₁
    have h₂ : 0 < s.table.ownedIn q' o' := by omega
    refine ⟨List.count_pos_iff.1 h₂, fun he => ?_⟩
    rw [he, hno] at h₂
    exact absurd h₂ (by simp)
  have hO1 : 1 ≤ s.table.ownedIn .process o := ownedIn_le_of_slot? hp hpo
  have hA1 : 1 ≤ s.table.allocatedIn .process := allocatedIn_le_of_slot? hp hpown
  have hD₀t : D₀ ∈ s.table.domains := ((hmemR D₀).1 hD₀R).1
  have hDt : (⟨.process (s.table.processRef p ps), ps.record, some p⟩ : Domain) ∈ s.table.domains :=
    (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hp, hpown, rfl⟩)
  have hcT : T.caps = s.table.caps := by rw [hcaps, hR]; simp
  have hcaps₁ : s₁.table.caps = s.table.caps := by rw [ht₁, hcT]
  have hheld : ∀ m, s₁.heldAt m = s.heldAt m := fun m => by simp [Kernel.heldAt, hh₁]
  obtain ⟨hOL, hTM, hHL, hGF, hRW, hUO, hUA, hLC⟩ := hh
  refine ⟨kernel_wellFormed_frame hs (ht₁ ▸ hTwf hwf) hcaps₁ (by rw [hh₁])
      (fun hb => ⟨by rwa [hb₁] at hb, hr₁⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- OwnersLive
    intro q' hq' o' ho'
    rw [ht₁] at ho' ⊢
    obtain ⟨h₁, h₂⟩ := hsub q' o' ho'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (hOL q' hq' o' h₁)
    rw [hTmo]
    refine List.mem_map.2 ⟨d, (hmemR d).2 ⟨hd, fun hdp => h₂ ?_⟩, rfl⟩
    rw [reap_domain_of_slot hs.1 hp hd hdp]
  · -- ThreadsMatchProcesses
    intro o' ho'
    rw [ht₁] at ho' ⊢
    have h₁ : o' ∈ s.table.ownersIn .process ++ s.table.ownersIn .thread := by
      rcases List.mem_append.1 ho' with h | h
      · exact List.mem_append_left _ (hsub _ _ h).1
      · exact List.mem_append_right _ (hsub _ _ h).1
    rw [hO, hO, hTM o' h₁]
    by_cases h₂ : o' = o <;> simp [h₂]
  · -- HeldOnlyLive
    intro i hi hf
    rw [hheld]
    rw [hh₁] at hi
    rw [ht₁, ownerRecordStep_any hT, hR, slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)),
      slot?_setCounts] at hf
    by_cases hip : i = p
    · subst hip
      exact hheld0
    · rw [slot?_setSlot_ne _ (Or.inr hip)] at hf
      exact hHL i hi hf
  · -- GrantsFree
    show s₁.table.allocatedIn .deviceGrant = 0
    rw [ht₁, hA]
    simp only [reduceCtorEq, or_self, ite_false, Nat.sub_zero]
    exact hGF
  · -- RecordsWithinLimits
    refine recordsWithinLimits_frame hRW (fun d hd => ?_)
    rw [ht₁] at hd
    rcases hTmem d hd with ⟨hd, -⟩ | rfl
    · exact Or.inl ((hmemR d).1 hd).1
    · exact Or.inr (credit_withinLimits (merge_withinLimits (hRW D₀ hD₀t) (hRW _ hDt) hm).1 hcr)
  · -- UsagesOwned
    intro d hd j hj
    rw [ht₁] at hd
    rcases hTmem d hd with ⟨hd, hne⟩ | rfl
    · have hd' := ((hmemR d).1 hd).1
      rw [release_owned_frame (s := s) (fun q' => by
          rw [ht₁, hO, ite_eq_right (fun h => hne (hDo ▸ h.2)), Nat.sub_zero]) hh₁
          (by rw [hcaps₁])]
      exact hUO d hd' j hj
    · rw [release_owned_record]
      have h₁ := hUO D₀ hD₀t j hj
      have h₂ := (credit_get hcr j).2.1
      have h₃ := ((merge_keepsLimits hm .childProcesses).2.2 j).1
      cases j <;> simp [Kernel.owned, ht₁, hO, hheld, hcT, hDo] at h₁ h₂ h₃ ⊢ <;> omega
  · -- UsagesAllocated
    intro j hj
    have hold := hUA j hj
    have hsumT := hTsum (fun d => (d.record.get j).used)
    have hsR := hsumR (fun d => (d.record.get j).used)
    have hUDt := hUO _ hDt j hj
    have h₂ := (credit_get hcr j).2.1
    have h₃ := ((merge_keepsLimits hm .childProcesses).2.2 j).1
    have hS : ∀ f : Nat → Nat, (T.domains.map fun d => d.slot.elim 0 f).sum + f p =
        (s.table.domains.map fun d => d.slot.elim 0 f).sum := fun f => by
      rw [ownerRecordStep_sum_slot hT]
      exact hsumR (fun d => d.slot.elim 0 f)
    have hz : s.heldAt p = ⟨0, 0, 0⟩ := hheld0
    have hmul : s.table.caps.tablePool.toNat * (s.table.allocatedIn .process - 1) +
        s.table.caps.tablePool.toNat =
        s.table.caps.tablePool.toNat * s.table.allocatedIn .process := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    rw [← ht₁] at hsumT
    cases j <;>
      simp [Kernel.allocatedFor, Kernel.owned, ht₁, hA, hheld, hcT, hno, hz] at hold hsumT hsR hUDt h₂ h₃ ⊢
    · omega
    · omega
    · omega
    · have := hS (fun m => (s.heldAt m).capabilitySlots); simp [hz] at this; omega
    · have := hS (fun m => (s.heldAt m).committedPages); simp [hz] at this; omega
    · have := hS (fun m => (s.heldAt m).loadedPages); simp [hz] at this; omega
    · omega
  · -- LimitsConserved
    intro i hi
    have hsumT := hTsum (fun d => (d.record.get i.item).limit.toNat)
    have hsR := hsumR (fun d => (d.record.get i.item).limit.toNat)
    have h₂ := (credit_get hcr i.item).1
    have h₃ := (merge_keepsLimits hm i).1
    simp only [h₂] at hsumT
    rw [ht₁, hr₁]
    have := hLC i hi
    simp only at hsumT hsR
    omega

/-! ## The transition -/

/-- The record of a copy replaced: the update of the key with a copy that fits,
the record of the kernel domain or the copy of a process slot with the new
record. -/
theorem reap_setRecord_eq {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) {k : Key}
    {r₀ : QuotaRecord} (h : ws.record? k = some r₀) (r : QuotaRecord) :
    ∃ c, ws.setRecord k r = ws.update k c ∧ Copy.fits t k c = true ∧ k ∈ ws.keys ∧
      ((k = .kernel ∧ ws.find? k = some (.record r₀) ∧ c = .record r) ∨
        ∃ i x, k = .slot .process i ∧ ws.find? k = some (.slot x) ∧ x.record = r₀ ∧
          c = .slot { x with record := r }) := by
  rw [ws_record?_eq_some] at h
  rcases h with ⟨rfl, hf⟩ | ⟨i, x, rfl, hf, hx⟩
  · exact ⟨_, setRecord_kernel hf r, rfl, find?_isSome_iff.1 (by simp [hf]),
      Or.inl ⟨rfl, hf, rfl⟩⟩
  · exact ⟨_, setRecord_process hf r, by simpa [Copy.fits] using fits_of_find? hw hf,
      find?_isSome_iff.1 (by simp [hf]), Or.inr ⟨i, x, rfl, hf, hx, rfl⟩⟩

/-- The release of a copy of a process slot whose record has the usages of the
slot's record is the release of the slot. -/
theorem reap_releaseCopy_record {p : Pool} {r : ObjectRef} {x : Slot} {c : Counts}
    {rec : QuotaRecord} (h : ∀ k, (rec.get k).used = (x.record.get k).used) :
    ObjectTable.releaseCopy p r { x with record := rec } c = ObjectTable.releaseCopy p r x c := by
  have e : rec.onlyTables = x.record.onlyTables := by simp only [QuotaRecord.onlyTables, h]
  unfold ObjectTable.releaseCopy
  simp only [e]
  rfl

/-- `Kernel.reap` that succeeds: the target's process slot `p` and its thread
slot `q`, both live and owned by `o`, released, the limits of the target
merged into the record of the owner's domain `D₀`, another domain than the
target's, and one child process credited to it. -/
theorem reap_ok {s s' : Kernel} {target thread : ObjectRef} {cls : AllocClass} {armed : Bool}
    (hs : s.WellFormed) (h : s.reap target thread cls armed = .ok s') :
    ∃ ps ts sp sq cp cq o D₀ r₁ r₂ r₁'' T a,
      s.table.slot? .process target.slot.toNat = some ps ∧ ps.owner? = some o ∧
      ObjectTable.releaseCopy .process target ps (s.table.counts .process) = .ok (sp, cp) ∧
      s.table.slot? .thread thread.slot.toNat = some ts ∧ ts.owner? = some o ∧
      ObjectTable.releaseCopy .thread thread ts (s.table.counts .thread) = .ok (sq, cq) ∧
      D₀.owner = o ∧ D₀.slot ≠ some target.slot.toNat ∧
      D₀.record.merge ps.record = .ok (r₁, r₂) ∧ r₁.credit .childProcesses 1 cls = .ok r₁'' ∧
      OwnerRecordStep ((((s.table.setSlot .process target.slot.toNat sp).setCounts .process
        cp).setSlot .thread thread.slot.toNat sq).setCounts .thread cq) T D₀ r₁'' ∧
      s' = { s with table := T, audit := a } := by
  simp only [Kernel.reap] at h
  rw [except_bind_ok] at h; obtain ⟨ps, hps, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ts, hts, h⟩ := h
  split at h
  case h_2 => exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rename_i o hpo
  rw [except_bind_ok] at h; obtain ⟨o', ho', h⟩ := h
  rw [except_pure_ok] at ho'
  subst ho'
  split at h
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rename_i hqo
  have hqo : ts.owner? = some o := Decidable.not_not.1 hqo
  rw [except_bind_ok] at h; obtain ⟨ok, hok, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, hws₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, hws₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, hws₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, hws₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, hws₄, h⟩ := h
  obtain ⟨-, rfl⟩ := commitWith_ok h
  obtain ⟨P, hP, -, hp, hplive⟩ := resolve_ok hps
  simp only [Kind.pool?, Option.some.injEq] at hP
  subst hP
  obtain ⟨Q, hQ, -, hq, -⟩ := resolve_ok hts
  simp only [Kind.pool?, Option.some.injEq] at hQ
  subst hQ
  have hok' : ok = .kernel ∨ ∃ m, ok = .slot .process m := by
    rcases recordKey_ok hok with ⟨-, rfl⟩ | ⟨ro, xo, -, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have hk₁ : ok ≠ .counts .process := by rcases hok' with rfl | ⟨m, rfl⟩ <;> simp
  have hk₂ : ok ≠ .slot .thread thread.slot.toNat := by rcases hok' with rfl | ⟨m, rfl⟩ <;> simp
  have hk₃ : ok ≠ .counts .thread := by rcases hok' with rfl | ⟨m, rfl⟩ <;> simp
  obtain ⟨hw₀, hres₀, -, hfind₀⟩ := stageAll_empty hws₀
  have hfp : ws₀.find? (.slot .process target.slot.toNat) = some (.slot ps) := by
    rw [hfind₀ _ (by simp)]; exact congrArg some (item_slot_iff.2 hp)
  have hfq : ws₀.find? (.slot .thread thread.slot.toNat) = some (.slot ts) := by
    rw [hfind₀ _ (by simp)]; exact congrArg some (item_slot_iff.2 hq)
  -- the merge
  obtain ⟨r₁₀, r₂₀, r₁, r₂, hrec1, hrec2, hne, hm, rfl⟩ := withRecords_ok hws₁
  have hr₂₀ : r₂₀ = ps.record := by
    rw [ws_record?_eq_some, hfp] at hrec2
    rcases hrec2 with ⟨h₁, -⟩ | ⟨i, y, -, h₁, h₂⟩
    · cases h₁
    · cases h₁; exact h₂.symm
  subst hr₂₀
  obtain ⟨c₁, hc₁e, hc₁f, hokm, hc₁⟩ := reap_setRecord_eq hw₀ hrec1 r₁
  rw [hc₁e] at hws₂
  have hw₀a := wellFormed_update hw₀ hc₁f
  have hfpa : (ws₀.update ok c₁).find? (.slot .process target.slot.toNat) = some (.slot ps) := by
    rw [find?_update_ne _ (Ne.symm hne), hfp]
  rw [setRecord_process hfpa] at hws₂
  have hYf : Copy.fits s.table (.slot .process target.slot.toNat)
      (.slot { ps with record := r₂ }) = true := by
    simpa [Copy.fits] using fits_of_find? hw₀ hfp
  have hw₁ := wellFormed_update hw₀a hYf
  have hres₁ : ((ws₀.update ok c₁).update (.slot .process target.slot.toNat)
      (.slot { ps with record := r₂ })).result s.table =
      (s.table.writeBack ok c₁).setSlot .process target.slot.toNat { ps with record := r₂ } := by
    rw [result_update hw₀a (by simpa using find?_isSome_iff.1 (by simp [hfp]))
      hYf, result_update hw₀ hokm hc₁f, hres₀]
    rfl
  -- the release of the process
  have hused := (merge_keepsLimits hm .childProcesses).2.2
  obtain ⟨P₂, y₂, c₂, sp, cp, hP₂, -, -, hy₂, hc₂, hrc₂, hws₂e, hw₂, hres₂⟩ :=
    release_result hw₁ hws₂
  simp only [Kind.pool?, Option.some.injEq] at hP₂
  subst hP₂
  have hy₂' : y₂ = { ps with record := r₂ } := by
    rw [ws_slot?_eq_some, find?_update_self _ (by simpa using find?_isSome_iff.1 (by simp [hfp]))]
      at hy₂
    cases hy₂; rfl
  subst hy₂'
  have hc₂' : c₂ = s.table.counts .process := by
    rw [ws_counts?_eq_some, find?_update_ne _ (by simp), find?_update_ne _ (Ne.symm hk₁),
      hfind₀ _ (by simp)] at hc₂
    cases hc₂; rfl
  subst hc₂'
  rw [reap_releaseCopy_record (fun k => (hused k).2)] at hrc₂
  -- the release of the thread
  obtain ⟨P₃, y₃, c₃, sq, cq, hP₃, -, -, hy₃, hc₃, hrc₃, hws₃e, hw₃, hres₃⟩ :=
    release_result hw₂ hws₃
  simp only [Kind.pool?, Option.some.injEq] at hP₃
  subst hP₃
  have hy₃' : ts = y₃ := by
    rw [ws_slot?_eq_some, hws₂e, find?_update_ne _ (by simp), find?_update_ne _ (by simp),
      find?_update_ne _ (by simp), find?_update_ne _ (Ne.symm hk₂), hfq] at hy₃
    cases hy₃; rfl
  subst hy₃'
  have hc₃' : c₃ = s.table.counts .thread := by
    rw [ws_counts?_eq_some, hws₂e, find?_update_ne _ (by simp), find?_update_ne _ (by simp),
      find?_update_ne _ (by simp), find?_update_ne _ (Ne.symm hk₃), hfind₀ _ (by simp)] at hc₃
    cases hc₃; rfl
  subst hc₃'
  -- the credit of the owner
  obtain ⟨r₄, r₁'', hrec4, hcr, rfl⟩ := withRecord_ok hws₄
  have hf₃ : ws₃.find? ok = some c₁ := by
    rw [hws₃e, find?_update_ne _ hk₃, find?_update_ne _ hk₂, hws₂e, find?_update_ne _ hk₁,
      find?_update_ne _ hne, find?_update_ne _ hne, find?_update_self _ hokm]
  obtain ⟨c₄, hc₄e, hc₄f, hokm₃, hc₄⟩ := reap_setRecord_eq hw₃ hrec4 r₁''
  rw [hc₄e, result_update hw₃ hokm₃ hc₄f, hres₃, hres₂, hres₁]
  -- the table after the reap
  have hpk : ok ≠ .slot .process target.slot.toNat := hne
  have e₁ : ∀ (u : ObjectTable) (p : Pool) (i : Nat) (x : Slot) (c : Copy),
      Copy.fits (u.setSlot p i x) ok c = Copy.fits u ok c :=
    fun u p i x c => fits_writeBack u (.slot p i) (.slot x) ok c
  have e₂ : ∀ (u : ObjectTable) (p : Pool) (n : Counts) (c : Copy),
      Copy.fits (u.setCounts p n) ok c = Copy.fits u ok c :=
    fun u p n c => fits_writeBack u (.counts p) (.counts n) ok c
  have hT : (((((((s.table.writeBack ok c₁).setSlot .process target.slot.toNat
      { ps with record := r₂ }).setSlot .process target.slot.toNat sp).setCounts .process
        cp).setSlot .thread thread.slot.toNat sq).setCounts .thread cq).writeBack ok c₄) =
      ((((s.table.setSlot .process target.slot.toNat sp).setCounts .process cp).setSlot .thread
        thread.slot.toNat sq).setCounts .thread cq).writeBack ok c₄ := by
    rw [setSlot_setSlot, ← writeBack_setSlot_comm _ _ _ _ _ hpk,
      ← writeBack_setCounts_comm _ _ _ _ hk₁, ← writeBack_setSlot_comm _ _ _ _ _ hk₂,
      ← writeBack_setCounts_comm _ _ _ _ hk₃, writeBack_writeBack (by
        rw [e₂, e₁, e₂, e₁]; exact hc₁f) (by rw [e₂, e₁, e₂, e₁]; exact hc₄f)]
  rw [hT]
  obtain ⟨hwf₁, -, -, -, -, -⟩ := release_table hs.1 hp hrc₂
  have hq₁ : ((s.table.setSlot .process target.slot.toNat sp).setCounts .process cp).slot? .thread
      thread.slot.toNat = some ts := by
    rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), hq]
  have hcq : ((s.table.setSlot .process target.slot.toNat sp).setCounts .process cp).counts
      .thread = s.table.counts .thread := by
    rw [counts_setCounts, ite_eq_right (by simp), counts_setSlot]
  obtain ⟨hwfR, -, -, -, -, -⟩ := release_table hwf₁ hq₁ (hcq ▸ hrc₃)
  refine ⟨ps, ts, sp, sq, cp, cq, o, ?_⟩
  rcases recordKey_ok hok with ⟨rfl, rfl⟩ | ⟨ro, xo, rfl, hro, rfl⟩
  · rcases hc₄ with ⟨-, hf₄, rfl⟩ | ⟨i, x, h₁, -, -, -⟩
    · rcases hc₁ with ⟨-, hf₁, rfl⟩ | ⟨i, x, h₁, -, -, -⟩
      · have e₁ : r₁₀ = s.table.kernel := by
          rw [hfind₀ _ (by simp)] at hf₁; cases hf₁; rfl
        have e₄ : r₁ = r₄ := by rw [hf₃] at hf₄; cases hf₄; rfl
        subst e₁ e₄
        refine ⟨⟨.kernel, s.table.kernel, none⟩, r₁, r₂, r₁'', _, _, hp, hpo, hrc₂, hq, hqo, hrc₃,
          rfl, by simp, hm, hcr, ?_, rfl⟩
        have := ownerRecordStep_kernel ((((s.table.setSlot .process target.slot.toNat sp).setCounts
          .process cp).setSlot .thread thread.slot.toNat sq).setCounts .thread cq) r₁''
        simp only [setCounts_kernel, setSlot_kernel] at this
        exact this
      · cases h₁
    · cases h₁
  · obtain ⟨R₀, hR₀, -, hxsl, hxlive⟩ := resolve_ok hro
    simp only [Kind.pool?, Option.some.injEq] at hR₀
    subst hR₀
    rcases hc₄ with ⟨h₁, -, -⟩ | ⟨i, x, h₁, hf₄, hx₄, rfl⟩
    · cases h₁
    · rcases hc₁ with ⟨h₂, -, -⟩ | ⟨i', x', h₂, hf₁, hx₁, rfl⟩
      · cases h₂
      · cases h₁
        cases h₂
        have e₁ : x' = xo := by
          rw [hfind₀ _ (by simp), item_slot_iff.2 hxsl] at hf₁; cases hf₁; rfl
        subst e₁
        have e₄ : x = { x' with record := r₁ } := by rw [hf₃] at hf₄; cases hf₄; rfl
        subst e₄ hx₁
        have e₅ : r₁ = r₄ := hx₄
        subst e₅
        have hip : ro.slot.toNat ≠ target.slot.toNat := fun e => hne (by rw [e])
        have hxR : ((((s.table.setSlot .process target.slot.toNat sp).setCounts .process
            cp).setSlot .thread thread.slot.toNat sq).setCounts .thread cq).slot? .process
            ro.slot.toNat = some x' := by
          rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), slot?_setCounts,
            slot?_setSlot_ne _ (Or.inr hip), hxsl]
        refine ⟨⟨.process ((((((s.table.setSlot .process target.slot.toNat sp).setCounts .process
          cp).setSlot .thread thread.slot.toNat sq).setCounts .thread cq)).processRef
            ro.slot.toNat x'), x'.record, some ro.slot.toNat⟩, r₁, r₂, r₁'', _, _, hp, hpo, hrc₂,
          hq, hqo, hrc₃, ?_, by simp [hip], hm, hcr, ?_, rfl⟩
        · simp only [processRef_setCounts, processRef_setSlot]
          rw [processRef_of_resolve hro]
        · exact ownerRecordStep_process hwfR hxR ((liveAt_iff _ _).1 hxlive).1 r₁''

/-- The reap of a process keeps the state well-formed. -/
theorem reap_wellFormed {s s' : Kernel} {target thread : ObjectRef} {cls : AllocClass}
    {armed : Bool} (hs : s.WellFormed) (h : s.apply (.reap target thread cls armed) = some (.ok s')) :
    s'.WellFormed := by
  rw [apply_reap_ok] at h
  obtain ⟨ps, ts, sp, sq, cp, cq, o, D₀, r₁, r₂, r₁'', T, a, hp, -, hrp, hq, -, hrq, -, -, -, -,
    hstep, rfl⟩ := reap_ok hs h.2
  obtain ⟨hwf₁, -, -, -, -, -⟩ := release_table hs.1 hp hrp
  have hq₁ : ((s.table.setSlot .process target.slot.toNat sp).setCounts .process cp).slot? .thread
      thread.slot.toNat = some ts := by
    rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), hq]
  have hcq : ((s.table.setSlot .process target.slot.toNat sp).setCounts .process cp).counts
      .thread = s.table.counts .thread := by
    rw [counts_setCounts, ite_eq_right (by simp), counts_setSlot]
  obtain ⟨hwfR, -, -, -, -, -⟩ := release_table hwf₁ hq₁ (hcq ▸ hrq)
  exact kernel_wellFormed_frame hs (hstep.2.1 hwfR) (by rw [hstep.1]; simp) rfl
    (fun hb => ⟨hb, rfl⟩)

/-- The reap of a process keeps the state well-formed and every functional
invariant. -/
theorem reap_holds {s s' : Kernel} {target thread : ObjectRef} {cls : AllocClass} {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.reap target thread cls armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  rw [apply_reap_ok] at h
  obtain ⟨ps, ts, sp, sq, cp, cq, o, D₀, r₁, r₂, r₁'', T, a, hp, hpo, hrp, hq, hqo, hrq, hDo, hDp,
    hm, hcr, hstep, rfl⟩ := reap_ok hs h.2
  exact reap_core (s₁ := { s with table := T, audit := a }) hs hh hp hpo hrp hq hqo hrq rfl hDo
    hDp hm hcr hstep rfl rfl rfl rfl

end Krepi.Proofs.Objects
