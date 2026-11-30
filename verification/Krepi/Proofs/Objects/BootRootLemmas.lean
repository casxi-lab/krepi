module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.OccupyLemmas
import Krepi.Proofs.Objects.PairLemmas

/-!
# Objects: lemmas about the boot of the root

The boot of the root of the composed layer, taken apart (`bootRoot_ok`): the
free process and thread slots occupied by the kernel domain in the control
class, the kernel domain's control usage of child processes charged, the
root's record started with the limits of `root_limits` and charged with its
private pages and initial capability slots, and the root's starting limits
recorded. `bootRoot_spec` states the result as the invariants read it; from
it, that the transition keeps the state well-formed
(`bootRoot_wellFormed_step`, and `bootRoot_wellFormed` on `Kernel.apply`)
and each of the eight functional invariants, and all of them together
(`bootRoot_holds`). Before the boot the root's starting limits are 0, so the
limits of the live domains add up to 0, and the boot adds the root's limits
on both sides.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-- The live domains after the first, the kernel domain's, are those of the
process slots: the live domains with a slot number. -/
theorem mem_domains_tail {t : ObjectTable} {d : Domain} :
    d ∈ t.domains.tail ↔ d ∈ t.domains ∧ d.slot.isSome = true := by
  rw [domains_eq]
  simp only [List.tail_cons, List.mem_cons]
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 h
    split at hx
    · cases hx; rfl
    · cases hx
  · rintro ⟨rfl | h, hs⟩
    · simp at hs
    · exact h

/-- The boot of the root taken apart: the free process slot `x` at `p` and
thread slot `y` at `q`, occupied by the kernel domain as `sp` and `sq`; the
charge of the kernel domain's record and the entries on the root's record;
the table after the occupation, well-formed; and the state after the
commit. -/
theorem bootRoot_ok {s s' : Kernel} {committed loaded pages caps : UInt64} {armed : Bool}
    (ht : s.table.WellFormed) (h : s.bootRoot committed loaded pages caps armed = .ok s') :
    ∃ (x y sp sq : Slot) (p q : Nat) (cp cq : Counts) (K b₁ b₂ RP : QuotaRecord) (a : Audit),
      s.table.slot? .process p = some x ∧ x.isFree = true ∧
      s.table.slot? .thread q = some y ∧ y.isFree = true ∧
      sp = ⟨.allocated .kernel, x.generation,
        QuotaRecord.start (UInt64.ofNat s.table.caps.record.capabilitySlots.toNat)
          s.table.caps.tablePool⟩ ∧
      sq.owner? = some .kernel ∧
      s.table.kernel.charge .childProcesses 1 .control = .ok K ∧
      sp.record.startRoot (s.table.caps.rootLimits committed loaded) = .ok b₁ ∧
      b₁.charge .loadedPages pages .ordinary = .ok b₂ ∧
      b₂.charge .capabilitySlots caps .ordinary = .ok RP ∧
      ((((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q sq).setCounts
        .thread cq).WellFormed ∧
      s' = (({ s with
          table := ({ (((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q
            sq).setCounts .thread cq with kernel := K } : ObjectTable).setSlot .process p
              { sp with record := RP }
          audit := a
          booted := true
          rootStart := s.table.caps.rootLimits committed loaded } : Kernel).changeHeld p
            (·.add .capabilitySlots caps.toNat)).changeHeld p (·.add .loadedPages pages.toNat) := by
  simp only [Kernel.bootRoot] at h
  rw [except_bind_ok] at h; obtain ⟨pi, hpi, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ti, hti, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws, hws, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, r₁⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, r₂⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h
  dsimp only at h₂ h₃
  obtain ⟨P, p, x, hP, hx, hxf, -, -, hpj⟩ := choose_ok hpi
  rw [wf_poolOf?_number ht, Option.some.injEq] at hP
  subst hP; subst hpj
  obtain ⟨Q, q, y, hQ, hy, hyf, -, -, hqj⟩ := choose_ok hti
  rw [wf_poolOf?_number ht, Option.some.injEq] at hQ
  subst hQ; subst hqj
  obtain ⟨hw, hres, hkeys, hfind⟩ := stageAll_empty hws
  have hcd := hfind _ List.mem_cons_self
  rw [item_slot_iff.2 hx] at hcd
  have hkk : ws.find? .kernel = some (.record s.table.kernel) := hfind .kernel (by simp)
  obtain ⟨P, sx, cx, sp, cp, hP, hsx, -, hcopy, hws₁, hw₁, hres₁⟩ := occupy_result hw h₁
  rw [wf_poolOf?_number ht, Option.some.injEq] at hP
  subst hP
  rw [ws_slot?_eq_some, hcd, Option.some.injEq, Copy.slot.injEq] at hsx
  subst hsx
  obtain ⟨-, -, hsp, -, -⟩ := occupyCopy_ok hcopy
  simp only [ite_true] at hsp
  obtain ⟨Q, sy, cy, sq, cq, hQ, -, -, hcopy₂, hws₂, hw₂, hres₂⟩ := occupy_result hw₁ h₂
  rw [wf_poolOf?_number ht, Option.some.injEq] at hQ
  subst hQ
  obtain ⟨-, -, hsq, -, -⟩ := occupyCopy_ok hcopy₂
  have hF₁ := occupy_fits hw (by show (ws.result s.table).WellFormed; rw [hres]; exact ht) h₁
  have hF₂ := occupy_fits hw₁ hF₁ h₂
  have hR : ((((s.table.setSlot .process pi.toNat sp).setCounts .process cp).setSlot .thread
      ti.toNat sq).setCounts .thread cq).WellFormed := by
    have := hF₂
    unfold WriteSet.Fits at this
    rwa [hres₂, hres₁, hres] at this
  have hsqo : sq.owner? = some .kernel := by rw [hsq]; rfl
  have hmemp : Key.slot .process pi.toNat ∈ ws.keys := (hkeys _).2 List.mem_cons_self
  have hcd₂ : ws₂.find? (.slot .process pi.toNat) = some (.slot sp) := by
    rw [hws₂, find?_update_ne _ (by simp), find?_update_ne _ (by simp), hws₁,
      find?_update_ne _ (by simp), find?_update_self _ hmemp]
  have hkk₂ : ws₂.find? .kernel = some (.record s.table.kernel) := by
    rw [hws₂, find?_update_ne _ (by simp), find?_update_ne _ (by simp), hws₁,
      find?_update_ne _ (by simp), find?_update_ne _ (by simp)]
    exact hkk
  obtain ⟨K, hK, hw₃, -, ho₃, hr₃⟩ := withRecord_kernel hw₂ hkk₂ h₃
  have hp₃ : ws₃.find? (.slot .process pi.toNat) = some (.slot sp) := by
    rw [ho₃ _ (by simp)]; exact hcd₂
  obtain ⟨b₁, hb₁, hw₄, hp₄, -, hr₄⟩ := withRecord_process hw₃ hp₃ h₄
  obtain ⟨b₂, hb₂, hw₅, hp₅, -, hr₅⟩ := withRecord_process hw₄ hp₄ h₅
  obtain ⟨RP, hb₃, -, -, -, hr₆⟩ := withRecord_process hw₅ hp₅ h₆
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  rw [hr₆, hr₅, hr₄, hr₃, hres₂, hres₁, hres, setSlot_setSlot, setSlot_setSlot] at h
  exact ⟨x, y, sp, sq, pi.toNat, ti.toNat, cp, cq, K, b₁, b₂, RP, _, hx, hxf, hy, hyf, hsp, hsqo,
    hK, hb₁, hb₂, hb₃, hR, h.symm⟩

/-- The boot of the root as the invariants read it: the root's slot `sp` at
`p`, free before; the kernel domain's new record `K` and the root's record
`RP`; and the state after the commit: its process slots, live domains and
sums over them, owners, allocated slots, fields and abstract counts, and the
usages and limits of the two records. -/
theorem bootRoot_spec {s s' : Kernel} {committed loaded pages caps : UInt64} {armed : Bool}
    (hs : s.WellFormed) (h : s.bootRoot committed loaded pages caps armed = .ok s') :
    ∃ (sp x : Slot) (p : Nat) (K RP : QuotaRecord),
      s.table.slot? .process p = some x ∧ x.isFree = true ∧ sp.owner?.isSome = true ∧
      (∀ i, s'.table.slot? .process i =
        if i = p then some { sp with record := RP } else s.table.slot? .process i) ∧
      (∀ d, d ∈ s'.table.domains ↔ d = ⟨.kernel, K, none⟩ ∨
        (d ∈ s.table.domains ∧ d.slot.isSome = true ∧ d.slot ≠ some p) ∨
        d = ⟨.process (s.table.processRef p sp), RP, some p⟩) ∧
      (∀ g : Domain → Nat, (s'.table.domains.map g).sum + g ⟨.kernel, s.table.kernel, none⟩ =
        (s.table.domains.map g).sum + g ⟨.kernel, K, none⟩ +
          g ⟨.process (s.table.processRef p sp), RP, some p⟩) ∧
      (∀ r o, s'.table.ownedIn r o =
        s.table.ownedIn r o + if (r = .process ∨ r = .thread) ∧ o = .kernel then 1 else 0) ∧
      (∀ r, s'.table.allocatedIn r =
        s.table.allocatedIn r + if r = .process ∨ r = .thread then 1 else 0) ∧
      (∀ r o, o ∈ s'.table.ownersIn r → o ∈ s.table.ownersIn r ∨ o = .kernel) ∧
      (∀ r, r ≠ .process → r ≠ .thread → s'.table.ownersIn r = s.table.ownersIn r) ∧
      (∀ o, o ∈ s.table.domains.map (·.owner) → o ∈ s'.table.domains.map (·.owner)) ∧
      s'.table.caps = s.table.caps ∧ s'.table.WellFormed ∧
      s'.held.length = s.held.length ∧ s'.booted = true ∧
      s'.rootStart = s.table.caps.rootLimits committed loaded ∧
      (∀ m, s'.heldAt m = if m = p then
          ((s.heldAt p).add .capabilitySlots caps.toNat).add .loadedPages pages.toNat
        else s.heldAt m) ∧
      (∀ k, (K.get k).limit = (s.table.kernel.get k).limit ∧
        (K.get k).used = (s.table.kernel.get k).used + if k = .childProcesses then 1 else 0) ∧
      (∀ k, (RP.get k).used = (if k = .pageTables then s.table.caps.tablePool.toNat else 0) +
        (if k = .loadedPages then pages.toNat else 0) +
        (if k = .capabilitySlots then caps.toNat else 0)) ∧
      (∀ j : SplitItem,
        (RP.get j.item).limit.toNat = ((s.table.caps.rootLimits committed loaded).get j).toNat) ∧
      (s.table.kernel.WithinLimits → K.WithinLimits) ∧ RP.WithinLimits := by
  obtain ⟨x, y, sp, sq, p, q, cp, cq, K, b₁, b₂, RP, a, hx, hxf, hy, hyf, hsp, hsqo, hK, hb₁, hb₂,
    hb₃, hR, hs'⟩ := bootRoot_ok hs.1 h
  have htab := congrArg Kernel.table hs'
  simp only [changeHeld_table] at htab
  have hspo : sp.owner? = some .kernel := by rw [hsp]; rfl
  have hspo' : sp.owner?.isSome = true := by rw [hspo]; rfl
  obtain ⟨R, hRdef⟩ : ∃ R, R = (((s.table.setSlot .process p sp).setCounts .process cp).setSlot
      .thread q sq).setCounts .thread cq := ⟨_, rfl⟩
  rw [← hRdef] at htab hR
  obtain ⟨hRs, hRmem, hRsum, hRo, hRa, hRm, hRn, hRcaps, hRk, hRp⟩ :=
    pair_table hs.1 hx hxf hy hyf hspo hsqo hRdef
  have hRKp : ({ R with kernel := K } : ObjectTable).slot? .process p = some sp := by
    show R.slot? .process p = some sp
    rw [hRs, ite_eq_left rfl]
  have e : ({ R with kernel := K } : ObjectTable).processRef p sp = s.table.processRef p sp := by
    rw [← hRp p sp]; rfl
  have hpl : p < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hx).1
  obtain ⟨hg', hret', -⟩ := wf_shaped hR (by rw [hRs, ite_eq_left rfl])
  have hT := wellFormed_setSlot (s := sp) (s' := { sp with record := RP })
    (wellFormed_setKernel hR K) (by simp) hRKp ⟨hg', hret', Or.inl ⟨rfl, hspo'⟩⟩ rfl rfl rfl
  have hst : ∀ k : Item, (sp.record.get k).used = if k = .pageTables then
      s.table.caps.tablePool.toNat else 0 := by
    intro k; rw [hsp]; cases k <;> simp [start_get, ItemQuota.used, ItemQuota.zero]
  obtain ⟨-, hsr, hsc, hsp'⟩ := startRoot_ok hb₁
  have hb₁u : ∀ k : Item, (b₁.get k).used = (sp.record.get k).used := by
    intro k
    have e₁ := hsr .childProcesses
    have e₂ := hsr .endpoints
    have e₃ := hsr .notifications
    have e₄ := hsr .committedPages
    have e₅ := hsr .loadedPages
    simp only [SplitItem.item] at e₁ e₂ e₃ e₄ e₅
    cases k
    · rw [e₁, hst]; rfl
    · rw [e₂, hst]; rfl
    · rw [e₃, hst]; rfl
    · rw [hsc]
    · rw [e₄, hst]; rfl
    · rw [e₅, hst]; rfl
    · rw [hsp']
  have hdmap : ({ R with kernel := K } : ObjectTable).domains.map (·.owner) =
      R.domains.map (·.owner) := by
    rw [domains_setKernel, domains_eq R]
    simp
  refine ⟨sp, x, p, K, RP, hx, hxf, hspo', fun i => ?_, fun d => ?_, fun g => ?_, fun r o => ?_,
    fun r => ?_, fun r o ho => ?_, fun r h₁ h₂ => ?_, fun o ho => ?_, by rw [htab]; simp [hRcaps],
    by rw [htab]; exact hT, by rw [hs']; simp, by rw [hs']; rfl, by rw [hs']; rfl, fun m => ?_,
    fun k => ?_, fun k => ?_, fun j => ?_, fun hw => charge_withinLimits hw hK, ?_⟩
  · rw [htab]
    by_cases hi : i = p
    · rw [hi, slot?_setSlot_self _ (by rw [hRKp]; rfl), ite_eq_left rfl]
    · rw [slot?_setSlot_ne _ (Or.inr hi), ite_eq_right hi]
      show R.slot? .process i = _
      rw [hRs, ite_eq_right hi]
  · rw [htab, mem_domains_setRecord hRKp hspo' RP, domains_setKernel, List.mem_cons,
      mem_domains_tail, hRmem, e]
    constructor
    · rintro (⟨rfl | ⟨h₁ | rfl, h₂⟩, h₃⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h₁, h₂, h₃⟩)
      · exact absurd rfl h₃
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | ⟨h₁, h₂, h₃⟩ | rfl)
      · exact Or.inl ⟨Or.inl rfl, by simp⟩
      · exact Or.inl ⟨Or.inr ⟨Or.inl h₁, h₂⟩, h₃⟩
      · exact Or.inr rfl
  · have h₁ := sum_domains_setRecord hRKp hspo' RP g
    have h₂ := sum_domains_setKernel R K g
    rw [hRsum g, hRk] at h₂
    rw [e] at h₁
    rw [htab]
    omega
  · rw [htab, ownedIn_setSlot_record hRKp]
    exact hRo r o
  · rw [htab, allocatedIn_setSlot_record hRKp]
    exact hRa r
  · rw [htab, ownersIn_setSlot_record hRKp] at ho
    exact hRm r o ho
  · rw [htab, ownersIn_setSlot_record hRKp]
    exact hRn r h₁ h₂
  · rw [htab, map_owner_setRecord hRKp, hdmap]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ho
    exact List.mem_map.2 ⟨d, (hRmem d).2 (Or.inl hd), rfl⟩
  · rw [hs']
    simp only [heldAt_changeHeld, changeHeld_held_length]
    by_cases hm : m = p
    · subst hm
      simp [hpl, Kernel.heldAt]
    · simp [hm, Kernel.heldAt]
  · obtain ⟨l₁, u₁, -⟩ := charge_get hK k
    refine ⟨l₁, ?_⟩
    rw [u₁]
    simp
  · obtain ⟨-, u₂, -⟩ := charge_get hb₂ k
    obtain ⟨-, u₃, -⟩ := charge_get hb₃ k
    rw [u₃, u₂, hb₁u k, hst k]
  · obtain ⟨l₂, -, -⟩ := charge_get hb₂ j.item
    obtain ⟨l₃, -, -⟩ := charge_get hb₃ j.item
    rw [l₃, l₂, hsr j]
  · have w₀ : sp.record.WithinLimits := by rw [hsp]; exact start_withinLimits _ _
    exact charge_withinLimits (charge_withinLimits (startRoot_withinLimits w₀ hb₁) hb₂) hb₃

theorem bootRoot_wellFormed_step {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.WellFormed := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hcaps, hT, hlen, hboot, -⟩ :=
    bootRoot_spec hs h
  exact kernel_wellFormed_frame hs hT hcaps hlen (fun hb => by rw [hboot] at hb; cases hb)

theorem bootRoot_ownersLive {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.OwnersLive := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, hRm, -, hdom, -⟩ :=
    bootRoot_spec hs h
  intro r hr o ho
  rcases hRm r o ho with ho | rfl
  · exact hdom _ (hh.1 r hr o ho)
  · exact hdom _ (List.mem_map.2 ⟨_, kernel_mem_domains _, rfl⟩)

theorem bootRoot_threadsMatchProcesses {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.ThreadsMatchProcesses := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hRo, -⟩ :=
    bootRoot_spec hs h
  intro o _
  rw [hRo, hRo, threads_eq_processes hh.2.1 o]
  simp

theorem bootRoot_heldOnlyLive {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.HeldOnlyLive := by
  obtain ⟨sp, _, p, _, RP, -, -, hspo, hTs, -, -, -, -, -, -, -, -, -, hlen, -, -, hheld, -⟩ :=
    bootRoot_spec hs h
  have hspo' : ({ sp with record := RP } : Slot).owner?.isSome = true := hspo
  intro i hi hn
  rw [hlen] at hi
  rw [hheld]
  rw [hTs] at hn
  by_cases hip : i = p
  · rw [ite_eq_left hip] at hn
    simp [hspo'] at hn
  · rw [ite_eq_right hip] at hn ⊢
    exact hh.2.2.1 i hi hn

theorem bootRoot_grantsFree {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.GrantsFree := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, hRn, -⟩ :=
    bootRoot_spec hs h
  exact grantsFree_frame hh.2.2.2.1 (hRn _ (by decide) (by decide))

theorem bootRoot_recordsWithinLimits {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.RecordsWithinLimits := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hmem, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hKw,
      hRPw⟩ :=
    bootRoot_spec hs h
  intro d hd
  rcases (hmem d).1 hd with rfl | ⟨hd, -, -⟩ | rfl
  · exact hKw (hh.2.2.2.2.1 _ (kernel_mem_domains _))
  · exact hh.2.2.2.2.1 d hd
  · exact hRPw

theorem bootRoot_usagesOwned {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.UsagesOwned := by
  obtain ⟨sp, x, p, K, RP, hx, hxf, -, -, hmem, -, hRo, -, -, -, -, hcaps, -, -, -, -, hheld, hK,
      hRPu, -⟩ :=
    bootRoot_spec hs h
  have hpl : p < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hx).1
  have hxo : x.owner?.isSome = false := by rw [owner?_none_of_isFree hxf]; rfl
  have hHp : s.heldAt p = .zero := hh.2.2.1 p hpl (by rw [hx]; simp [hxo])
  intro d hd i _
  rcases (hmem d).1 hd with rfl | ⟨hd, hns, hnp⟩ | rfl
  · have hold := hh.2.2.2.2.2.1 _ (kernel_mem_domains _) i (mem_item_all i)
    obtain ⟨-, hu⟩ := hK i
    rw [hu]
    cases i <;> simp [Kernel.owned, hRo] at hold ⊢ <;> omega
  · have hno : d.owner ≠ .kernel := by
      rcases (wf_mem_domains hs.1).1 hd with rfl | ⟨m, y, -, -, rfl⟩
      · simp at hns
      · simp
    rw [owned_congr (s := s) (fun r => by rw [hRo]; simp [hno])
      (fun m hm => by rw [hheld, ite_eq_right (fun e => hnp (by rw [← e]; exact hm))])
      (by rw [hcaps])]
    exact hh.2.2.2.2.2.1 d hd i (mem_item_all i)
  · have hfresh := processRef_not_mem_domains hs.1 hx hxo sp
    have hz := ownedIn_eq_zero_of_not_mem hh.1 hfresh
    rw [hRPu]
    cases i <;> simp [Kernel.owned, hRo, hz, hheld, hcaps, hHp, Held.add, Held.zero]

theorem bootRoot_usagesAllocated {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.bootRoot committed loaded pages caps armed = .ok s') : s'.UsagesAllocated := by
  obtain ⟨sp, x, p, K, RP, hx, hxf, -, -, -, hgsum, -, hRa, -, -, -, hcaps, -, -, -, -, hheld, hK,
      hRPu, -⟩ :=
    bootRoot_spec hs h
  have hpl : p < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hx).1
  have hxo : x.owner?.isSome = false := by rw [owner?_none_of_isFree hxf]; rfl
  have hHp : s.heldAt p = .zero := hh.2.2.1 p hpl (by rw [hx]; simp [hxo])
  have hp' : s'.heldAt p = (Held.zero.add .capabilitySlots caps.toNat).add .loadedPages pages.toNat := by
    rw [hheld, ite_eq_left rfl, hHp]
  have hH : ∀ fld : Held → Nat,
      (s'.table.domains.map fun d => d.slot.elim 0 fun m => fld (s'.heldAt m)).sum =
        (s.table.domains.map fun d => d.slot.elim 0 fun m => fld (s.heldAt m)).sum +
          fld (s'.heldAt p) := by
    intro fld
    have h1 := hgsum (fun d => d.slot.elim 0 fun m => fld (s'.heldAt m))
    have h2 := sum_slotElim_free (fun m => fld (s'.heldAt m)) (fun m => fld (s.heldAt m))
      (fun m hm => by rw [hheld, ite_eq_right hm]) hx hxf
    simp only [Option.elim] at h1 h2 ⊢
    omega
  intro i _
  have hold := hh.2.2.2.2.2.2.1 i (mem_item_all i)
  have hsum := hgsum (fun d => (d.record.get i).used)
  simp only at hsum
  rw [(hK i).2, hRPu] at hsum
  cases i
  · simp only [Kernel.allocatedFor, hRa] at hold ⊢
    simp at hsum ⊢
    omega
  · simp only [Kernel.allocatedFor, hRa] at hold ⊢
    simp at hsum ⊢
    omega
  · simp only [Kernel.allocatedFor, hRa] at hold ⊢
    simp at hsum ⊢
    omega
  · have h₁ := hH (·.capabilitySlots)
    simp only [hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · have h₁ := hH (·.committedPages)
    simp only [hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · have h₁ := hH (·.loadedPages)
    simp only [hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · simp only [Kernel.allocatedFor, hRa, hcaps] at hold ⊢
    simp only [ite_true, true_or, Nat.mul_add, Nat.mul_one]
    simp at hsum
    omega

theorem bootRoot_limitsConserved {s s' : Kernel} {committed loaded pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (hb : s.booted = false) (h : s.bootRoot committed loaded pages caps armed = .ok s') :
    s'.LimitsConserved := by
  obtain ⟨_, _, _, K, RP, -, -, -, -, -, hgsum, -, -, -, -, -, -, -, -, -, hroot, -, hK, -, hRPl,
      -⟩ :=
    bootRoot_spec hs h
  intro j hj
  have hold := hh.2.2.2.2.2.2.2 j hj
  rw [hs.2.2 hb] at hold
  have hsum := hgsum (fun d => (d.record.get j.item).limit.toNat)
  simp only at hsum
  rw [(hK j.item).1, hRPl j] at hsum
  rw [hroot]
  simp only [Limits.zero] at hold
  cases j <;> simp [Limits.get] at hold hsum ⊢ <;> omega

/-- The boot of the root keeps the state well-formed and the eight functional
invariants. -/
theorem bootRoot_holds {s s' : Kernel} {committed loaded pages caps : UInt64} {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.bootRoot committed loaded pages caps armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  obtain ⟨hb, h⟩ := apply_bootRoot_ok.1 h
  exact ⟨bootRoot_wellFormed_step hs h, bootRoot_ownersLive hs hh h,
    bootRoot_threadsMatchProcesses hs hh h, bootRoot_heldOnlyLive hs hh h,
    bootRoot_grantsFree hs hh h, bootRoot_recordsWithinLimits hs hh h,
    bootRoot_usagesOwned hs hh h, bootRoot_usagesAllocated hs hh h,
    bootRoot_limitsConserved hs hh hb h⟩

/-- The boot of the root keeps the state well-formed, without the functional invariants. -/
theorem bootRoot_wellFormed {s s' : Kernel} {committed loaded pages caps : UInt64} {armed : Bool} :
    s.WellFormed → s.apply (.bootRoot committed loaded pages caps armed) = some (.ok s') → s'.WellFormed :=
  fun hs h => bootRoot_wellFormed_step hs (apply_bootRoot_ok.1 h).2

end Krepi.Proofs.Objects
