module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.OccupyLemmas

/-!
# Objects: lemmas about `create`

The creation of an endpoint or a notification by a live process of the
composed layer, taken apart (`create_ok`): the slot of the new object, free
before, owned by the caller; the caller's record charged with the object and
its capability slot; and the caller's abstract count of capability slots one
more. From it, that the transition keeps the state well-formed
(`create_wellFormed_step`, and `create_wellFormed` on `Kernel.apply`) and
each of the eight functional invariants, and all of them together
(`create_holds`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

theorem create_pool_ne_process (k : SimpleKind) : k.pool ≠ .process := by cases k <;> decide
theorem create_pool_ne_thread (k : SimpleKind) : k.pool ≠ .thread := by cases k <;> decide
theorem create_pool_ne_deviceGrant (k : SimpleKind) : k.pool ≠ .deviceGrant := by
  cases k <;> decide
theorem create_pool_ne_deviceDirectory (k : SimpleKind) : k.pool ≠ .deviceDirectory := by
  cases k <;> decide

/-- `create` taken apart: the caller's slot `cs`, live; the free slot `x` at
`j` of the pool of the kind, occupied by the caller as `sj`; the charges of
the caller's record; the table that the commit writes, well-formed; and the
state after it. -/
theorem create_ok {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {armed : Bool} (ht : s.table.WellFormed) (h : s.create caller k cls armed = .ok s') :
    ∃ cs j x sj cP r₁ r₂ a,
      s.table.slot? .process caller.slot.toNat = some cs ∧ cs.owner?.isSome = true ∧
      s.table.processRef caller.slot.toNat cs = caller ∧
      s.table.slot? k.pool j = some x ∧ x.isFree = true ∧ sj.owner? = some (.process caller) ∧
      cs.record.charge k.item 1 cls = .ok r₁ ∧ r₁.charge .capabilitySlots 1 .ordinary = .ok r₂ ∧
      (((s.table.setSlot k.pool j sj).setCounts k.pool cP).setSlot .process caller.slot.toNat
        { cs with record := r₂ }).WellFormed ∧
      s' = ({ s with
          table := ((s.table.setSlot k.pool j sj).setCounts k.pool cP).setSlot .process
            caller.slot.toNat { cs with record := r₂ }
          audit := a } : Kernel).changeHeld caller.slot.toNat (·.add .capabilitySlots 1) := by
  simp only [Kernel.create] at h
  rw [except_bind_ok] at h; obtain ⟨cs, hcs, h⟩ := h
  obtain ⟨p, hp, -, hsl, hlive⟩ := resolve_ok hcs
  simp only [Kind.pool?, Option.some.injEq] at hp
  subst hp
  have hown := ((liveAt_iff _ _).1 hlive).1
  have href := processRef_of_resolve hcs
  have hP := create_pool_ne_process k
  split at h
  case' isTrue => rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  all_goals
    rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨i, hi, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws, hws, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨⟨ws₁, r₀⟩, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h
    obtain ⟨P, j, x, hP', hx, hfree, -, -, hij⟩ := choose_ok hi
    rw [wf_poolOf?_number ht, Option.some.injEq] at hP'
    subst hP'
    subst hij
    obtain ⟨hw, hres, hkeys, hfind⟩ := stageAll_empty hws
    have hck := hfind _ List.mem_cons_self
    rw [item_slot_iff.2 hsl] at hck
    obtain ⟨P', sx, cx, sj, cP, hP', -, -, hcopy, rfl, hw₁, hres₁⟩ := occupy_result hw h₁
    rw [wf_poolOf?_number ht, Option.some.injEq] at hP'
    subst hP'
    obtain ⟨-, -, hsj, -, -⟩ := occupyCopy_ok hcopy
    have hF₁ : ((ws.update (.slot k.pool i.toNat) (.slot sj)).update (.counts k.pool) (.counts cP)).Fits
        s.table := occupy_fits hw (by show (ws.result s.table).WellFormed; rw [hres]; exact ht) h₁
    have hck₁ : ((ws.update (.slot k.pool i.toNat) (.slot sj)).update (.counts k.pool) (.counts cP)).find?
        (.slot .process caller.slot.toNat) = some (.slot cs) := by
      rw [find?_update_ne _ (by simp), find?_update_ne _ (by simp [Ne.symm hP])]
      exact hck
    have hmem : Key.slot .process caller.slot.toNat ∈ ws.keys :=
      (hkeys _).2 List.mem_cons_self
    dsimp only at h₂ h₃
    obtain ⟨q₁, r₁, hq₁, hc₁, rfl⟩ := withRecord_ok h₂
    have e₁ : q₁ = cs.record := by
      rw [ws_record?_eq_some] at hq₁
      rcases hq₁ with ⟨h', -⟩ | ⟨_, y, -, hy, rfl⟩
      · cases h'
      · rw [hck₁] at hy; cases hy; rfl
    subst e₁
    rw [setRecord_process hck₁] at h₃
    have hmem₁ : Key.slot .process caller.slot.toNat ∈
        ((ws.update (.slot k.pool i.toNat) (.slot sj)).update (.counts k.pool) (.counts cP)).keys := by
      simpa using hmem
    have hck₂ := find?_update_self (.slot { cs with record := r₁ }) hmem₁
    obtain ⟨q₂, r₂, hq₂, hc₂, rfl⟩ := withRecord_ok h₃
    have e₂ : q₂ = r₁ := by
      rw [ws_record?_eq_some] at hq₂
      rcases hq₂ with ⟨h', -⟩ | ⟨_, y, -, hy, rfl⟩
      · cases h'
      · rw [hck₂] at hy; cases hy; rfl
    subst e₂
    rw [setRecord_process hck₂] at hs₁
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    have hfit : ∀ r : QuotaRecord,
        Copy.fits s.table (.slot .process caller.slot.toNat) (.slot { cs with record := r }) = true :=
      fun r => by simp [Copy.fits, hsl]
    rw [result_update (wellFormed_update hw₁ (hfit q₂)) (by simpa using hmem) (hfit r₂),
      result_update hw₁ hmem₁ (hfit q₂), hres₁, hres] at h
    simp only [ObjectTable.writeBack, setSlot_setSlot] at h
    have hR₁ : ((s.table.setSlot k.pool i.toNat sj).setCounts k.pool cP).WellFormed := by
      have := hF₁
      unfold WriteSet.Fits at this
      rwa [hres₁, hres] at this
    have hR₁c : ((s.table.setSlot k.pool i.toNat sj).setCounts k.pool cP).slot? .process
        caller.slot.toNat = some cs := by
      rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm hP))]; exact hsl
    obtain ⟨hg, hret, -⟩ := wf_shaped ht hsl
    have hT := wellFormed_setSlot (s' := { cs with record := r₂ }) hR₁ (by simp) hR₁c
      ⟨hg, hret, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
    exact ⟨cs, i.toNat, x, sj, cP, q₂, r₂, _, hsl, hown, href, hx, hfree, by rw [hsj]; rfl, hc₁,
        hc₂,
      hT, h.symm⟩

/-- `create` as the invariants read it: the caller's slot `cs`; the table `R`
with the new object, whose process slots, live domains and fields are those
of the table before and whose owners count the new object for the caller;
the caller's new record `r₂`, with the usages of the object and of its
capability slot; and the state after the commit, whose table is `R` with the
caller's new record and whose abstract counts add the capability slot. -/
theorem create_spec {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {armed : Bool} (hs : s.WellFormed) (h : s.create caller k cls armed = .ok s') :
    ∃ (cs : Slot) (R : ObjectTable) (r₂ : QuotaRecord),
      s.table.slot? .process caller.slot.toNat = some cs ∧ cs.owner?.isSome = true ∧
      s.table.processRef caller.slot.toNat cs = caller ∧
      (∀ i, R.slot? .process i = s.table.slot? .process i) ∧ R.domains = s.table.domains ∧
      R.caps = s.table.caps ∧ R.processRef caller.slot.toNat cs = caller ∧
      (∀ q o, R.ownedIn q o = s.table.ownedIn q o + if q = k.pool ∧ o = .process caller then 1 else 0) ∧
      (∀ q, R.allocatedIn q = s.table.allocatedIn q + if q = k.pool then 1 else 0) ∧
      (∀ q o, o ∈ R.ownersIn q → o ∈ s.table.ownersIn q ∨ o = .process caller) ∧
      (∀ q, q ≠ k.pool → R.ownersIn q = s.table.ownersIn q) ∧
      (∀ i, (r₂.get i).limit = (cs.record.get i).limit ∧
        (r₂.get i).used = (cs.record.get i).used + (if i = k.item then 1 else 0) +
          (if i = .capabilitySlots then 1 else 0)) ∧
      (cs.record.WithinLimits → r₂.WithinLimits) ∧
      s'.table = R.setSlot .process caller.slot.toNat { cs with record := r₂ } ∧
      s'.table.WellFormed ∧ s'.held.length = s.held.length ∧ s'.booted = s.booted ∧
      s'.rootStart = s.rootStart ∧
      ∀ m, s'.heldAt m = if m = caller.slot.toNat then
        (s.heldAt caller.slot.toNat).add .capabilitySlots 1 else s.heldAt m := by
  obtain ⟨cs, j, x, sj, cP, r₁, r₂, a, hsl, hown, href, hx, hfree, hsj, hc₁, hc₂, hT, rfl⟩ :=
    create_ok hs.1 h
  have hP := create_pool_ne_process k
  have hc : caller.slot.toNat < s.held.length := by
    rw [hs.2.1]; exact (slot?_eq_some_iff.1 hsl).1
  refine ⟨cs, (s.table.setSlot k.pool j sj).setCounts k.pool cP, r₂, hsl, hown, href,
    fun i => by rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm hP))],
    by rw [domains_setCounts, domains_setSlot_ne _ _ _ hP], by simp,
    by rw [processRef_setCounts, processRef_setSlot, href], fun q o => ?_, fun q => ?_,
    fun q o ho => ?_, fun q hq => by rw [ownersIn_setCounts, ownersIn_setSlot_ne _ _ _ hq],
    fun i => ?_, fun hw => charge_withinLimits (charge_withinLimits hw hc₁) hc₂, rfl, hT,
    by simp, rfl, rfl, fun m => by rw [heldAt_changeHeld_of_lt _ _ (by exact hc)]; rfl⟩
  · rw [ownedIn_setCounts, ownedIn_setSlot_free hx hfree, hsj]
    by_cases hq : q = k.pool <;> by_cases ho : o = .process caller <;> simp [hq, ho, eq_comm]
  · rw [allocatedIn_setCounts, allocatedIn_setSlot_free hx hfree, hsj]
    simp
  · rw [ownersIn_setCounts] at ho
    rcases mem_ownersIn_setSlot ho with ho | ho
    · exact Or.inl ho
    · rw [hsj] at ho; exact Or.inr (Option.some.inj ho).symm
  · obtain ⟨l₁, u₁, -⟩ := charge_get hc₁ i
    obtain ⟨l₂, u₂, -⟩ := charge_get hc₂ i
    refine ⟨l₂.trans l₁, ?_⟩
    rw [u₂, u₁]
    simp

theorem create_wellFormed_step {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed)
    (h : s.create caller k cls armed = .ok s') : s'.WellFormed := by
  obtain ⟨cs, R, r₂, -, -, -, -, -, hRc, -, -, -, -, -, -, -, htab, hT, hlen, hboot, hroot, -⟩ :=
    create_spec hs h
  exact kernel_wellFormed_frame hs hT (by rw [htab]; simp [hRc]) hlen
    (fun hb => ⟨hboot ▸ hb, hroot⟩)

theorem create_ownersLive {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.OwnersLive := by
  obtain ⟨cs, R, r₂, hsl, hown, href, hRs, hRd, -, -, -, -, hRm, -, -, -, htab, -⟩ :=
    create_spec hs h
  have hRc := (hRs _).trans hsl
  intro p hp o ho
  rw [htab, ownersIn_setSlot_record hRc] at ho
  rw [htab, map_owner_setRecord hRc, hRd]
  rcases hRm p o ho with ho | rfl
  · exact hh.1 p hp o ho
  · rw [← href]
    exact List.mem_map.2 ⟨_, (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩), rfl⟩

theorem create_threadsMatchProcesses {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.ThreadsMatchProcesses := by
  obtain ⟨cs, R, r₂, hsl, -, -, hRs, -, -, -, -, -, -, hRn, -, -, htab, -⟩ := create_spec hs h
  have hRc := (hRs _).trans hsl
  exact threadsMatchProcesses_frame hh.2.1
    (by rw [htab, ownersIn_setSlot_record hRc, hRn _ (Ne.symm (create_pool_ne_process k))])
    (by rw [htab, ownersIn_setSlot_record hRc, hRn _ (Ne.symm (create_pool_ne_thread k))])

theorem create_grantsFree {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.GrantsFree := by
  obtain ⟨cs, R, r₂, hsl, -, -, hRs, -, -, -, -, -, -, hRn, -, -, htab, -⟩ := create_spec hs h
  have hRc := (hRs _).trans hsl
  exact grantsFree_frame hh.2.2.2.1
    (by rw [htab, ownersIn_setSlot_record hRc, hRn _ (Ne.symm (create_pool_ne_deviceGrant k))])

theorem create_heldOnlyLive {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.HeldOnlyLive := by
  obtain ⟨cs, R, r₂, hsl, hown, -, hRs, -, -, -, -, -, -, -, -, -, htab, -, hlen, -, -, hheld⟩ :=
    create_spec hs h
  have hown' : ({ cs with record := r₂ } : Slot).owner?.isSome = true := hown
  intro i hi hn
  rw [hheld]
  rw [hlen] at hi
  split
  · rename_i e
    subst e
    rw [htab, slot?_setSlot_self _ (by rw [hRs, hsl]; rfl)] at hn
    simp [hown'] at hn
  · rename_i hne
    rw [htab, slot?_setSlot_ne _ (Or.inr hne), hRs] at hn
    exact hh.2.2.1 i hi hn

theorem create_recordsWithinLimits {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.RecordsWithinLimits := by
  obtain ⟨cs, R, r₂, hsl, hown, -, hRs, hRd, -, -, -, -, -, -, -, hwl, htab, -⟩ :=
    create_spec hs h
  have hRc := (hRs _).trans hsl
  have hx₀ := hh.2.2.2.2.1 _ ((wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩))
  intro d hd
  rw [htab] at hd
  rcases (mem_domains_setRecord hRc hown r₂).1 hd with ⟨hd, -⟩ | rfl
  · rw [hRd] at hd; exact hh.2.2.2.2.1 d hd
  · exact hwl hx₀

theorem create_usagesOwned {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.UsagesOwned := by
  obtain ⟨cs, R, r₂, hsl, hown, href, hRs, hRd, hRc, hRp, hRo, -, -, -, hrec, -, htab, -, -, -,
    -, hheld⟩ := create_spec hs h
  have hRsl := (hRs _).trans hsl
  intro d hd i _
  rw [htab] at hd
  rcases (mem_domains_setRecord hRsl hown r₂).1 hd with ⟨hd, hne⟩ | rfl
  · rw [hRd] at hd
    have hno : d.owner ≠ .process caller := href ▸ owner_ne_of_slot_ne hs.1 hsl hd hne
    rw [owned_congr (s := s)
      (fun p => by rw [htab, ownedIn_setSlot_record hRsl, hRo]; simp [hno])
      (fun m hm => by rw [hheld, ite_eq_right (fun e => hne (by rw [← e]; exact hm))])
      (by rw [htab]; simp [hRc])]
    exact hh.2.2.2.2.2.1 d hd i (mem_item_all i)
  · have hold := hh.2.2.2.2.2.1 _ ((wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)) i
      (mem_item_all i)
    obtain ⟨-, hu⟩ := hrec i
    rw [href] at hold
    simp only [hRp]
    rw [hu]
    cases k <;> cases i <;>
      simp [Kernel.owned, htab, ownedIn_setSlot_record hRsl, hRo, hheld, hRc, Held.add,
        SimpleKind.item, SimpleKind.pool] at hold ⊢ <;> omega

theorem create_usagesAllocated {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.UsagesAllocated := by
  obtain ⟨cs, R, r₂, hsl, hown, -, hRs, hRd, hRc, -, -, hRa, -, -, hrec, -, htab, -, -, -,
    -, hheld⟩ := create_spec hs h
  have hRsl := (hRs _).trans hsl
  have hH : ∀ fld : Held → Nat,
      (s'.table.domains.map fun d => d.slot.elim 0 fun m => fld (s'.heldAt m)).sum +
          fld (s.heldAt caller.slot.toNat) =
        (s.table.domains.map fun d => d.slot.elim 0 fun m => fld (s.heldAt m)).sum +
          fld (s'.heldAt caller.slot.toNat) := by
    intro fld
    have h1 := sum_domains_setRecord hRsl hown r₂ (fun d => d.slot.elim 0 fun m => fld (s'.heldAt m))
    rw [hRd] at h1
    have h2 := sum_slotElim_update (fun m => fld (s'.heldAt m)) (fun m => fld (s.heldAt m))
      (fun m hm => by rw [hheld, ite_eq_right hm]) hsl hown
    rw [htab]
    simp only [Option.elim] at h1 h2 ⊢
    omega
  have hA : ∀ q, s'.table.allocatedIn q = s.table.allocatedIn q + if q = k.pool then 1 else 0 :=
    fun q => by rw [htab, allocatedIn_setSlot_record hRsl, hRa]
  have hTP : s'.table.caps = s.table.caps := by rw [htab]; simp [hRc]
  have hc : s'.heldAt caller.slot.toNat = (s.heldAt caller.slot.toNat).add .capabilitySlots 1 := by
    rw [hheld, ite_eq_left rfl]
  intro i _
  have hold := hh.2.2.2.2.2.2.1 i (mem_item_all i)
  have hsum := sum_domains_setRecord hRsl hown r₂ (fun d => (d.record.get i).used)
  rw [hRd] at hsum
  obtain ⟨-, hu⟩ := hrec i
  simp only at hsum
  rw [hu, ← htab] at hsum
  cases i
  · simp only [Kernel.allocatedFor, hA] at hold ⊢
    cases k <;> simp [SimpleKind.item, SimpleKind.pool] at hsum ⊢ <;> omega
  · simp only [Kernel.allocatedFor, hA] at hold ⊢
    cases k <;> simp [SimpleKind.item, SimpleKind.pool] at hsum ⊢ <;> omega
  · simp only [Kernel.allocatedFor, hA] at hold ⊢
    cases k <;> simp [SimpleKind.item, SimpleKind.pool] at hsum ⊢ <;> omega
  · have h₁ := hH (·.capabilitySlots)
    simp only [hc, Held.add] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    cases k <;> simp [SimpleKind.item] at hsum <;> omega
  · have h₁ := hH (·.committedPages)
    simp only [hc, Held.add] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    cases k <;> simp [SimpleKind.item] at hsum <;> omega
  · have h₁ := hH (·.loadedPages)
    simp only [hc, Held.add] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    cases k <;> simp [SimpleKind.item] at hsum <;> omega
  · simp only [Kernel.allocatedFor, hA, hTP] at hold ⊢
    cases k <;> simp [SimpleKind.item, SimpleKind.pool] at hsum ⊢ <;> omega

theorem create_limitsConserved {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.create caller k cls armed = .ok s') : s'.LimitsConserved := by
  obtain ⟨cs, R, r₂, hsl, hown, -, hRs, hRd, -, -, -, -, -, -, hrec, -, htab, -, -, -, hroot, -⟩ :=
    create_spec hs h
  have hRsl := (hRs _).trans hsl
  intro j hj
  have hsum := sum_domains_setRecord hRsl hown r₂ (fun d => (d.record.get j.item).limit.toNat)
  rw [hRd, (hrec j.item).1] at hsum
  rw [htab, hroot, ← hh.2.2.2.2.2.2.2 j hj]
  simp only at hsum
  omega

/-- `create` keeps the state well-formed and the eight functional invariants. -/
theorem create_holds {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.create caller k cls armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  obtain ⟨-, h⟩ := apply_create_ok.1 h
  exact ⟨create_wellFormed_step hs h, create_ownersLive hs hh h,
      create_threadsMatchProcesses hs hh h,
    create_heldOnlyLive hs hh h, create_grantsFree hs hh h, create_recordsWithinLimits hs hh h,
    create_usagesOwned hs hh h, create_usagesAllocated hs hh h, create_limitsConserved hs hh h⟩

/-- `create` keeps the state well-formed, without the functional invariants. -/
theorem create_wellFormed {s s' : Kernel} {caller : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {armed : Bool} :
    s.WellFormed → s.apply (.create caller k cls armed) = some (.ok s') → s'.WellFormed :=
  fun hs h => create_wellFormed_step hs (apply_create_ok.1 h).2

end Krepi.Proofs.Objects
