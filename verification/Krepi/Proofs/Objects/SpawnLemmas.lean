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
# Objects: lemmas about `spawn`

The creation of a process and its thread by a live creator of the composed
layer, taken apart (`spawn_ok`): the free process and thread slots occupied
by the creator, the creator's record charged with one child process and two
capability slots, the five shares split from the creator's record to the
child's, whose starting state `occupy` writes (`spawn_splits`), and the
child's record charged with its private pages and initial capability slots.
`spawn_spec` states the result as the invariants read it; from it, that the
transition keeps the state well-formed (`spawn_wellFormed_step`, and
`spawn_wellFormed` on `Kernel.apply`) and each of the eight functional
invariants, and all of them together (`spawn_holds`). The conservation of
limits rests on the splits: each moves a share from the creator's limit to
the child's, whose split limits start at 0.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-- The splits of `spawn` on two tracked process slots, the creator's at `c`
and the child's at `p`: the buffer keeps tracking them, and the records
after them keep the sum of the limits of each split item, every usage and
their limits. -/
theorem spawn_splits {t B : ObjectTable} {c p : Nat} {cs sp : Slot} {shares : Limits}
    (hcp : c ≠ p) :
    ∀ (L : List SplitItem) (ws ws' : WriteSet) (a b : QuotaRecord),
      ws.WellFormed t → ws.find? (.slot .process c) = some (.slot { cs with record := a }) →
      ws.find? (.slot .process p) = some (.slot { sp with record := b }) →
      ws.result t = (B.setSlot .process c { cs with record := a }).setSlot .process p
        { sp with record := b } →
      L.foldlM (fun ws i => ws.withRecords (.slot .process c) (.slot .process p)
        fun x y => x.split y i (shares.get i)) ws = .ok ws' →
      ∃ a' b', ws'.WellFormed t ∧
        ws'.find? (.slot .process c) = some (.slot { cs with record := a' }) ∧
        ws'.find? (.slot .process p) = some (.slot { sp with record := b' }) ∧
        ws'.result t = (B.setSlot .process c { cs with record := a' }).setSlot .process p
          { sp with record := b' } ∧
        (∀ j : SplitItem, (a'.get j.item).limit.toNat + (b'.get j.item).limit.toNat =
          (a.get j.item).limit.toNat + (b.get j.item).limit.toNat) ∧
        (∀ k : Item, (a'.get k).used = (a.get k).used ∧ (b'.get k).used = (b.get k).used) ∧
        (∀ k : Item, (b'.get k).limit = (b.get k).limit ∨ ∃ j : SplitItem, k = j.item) ∧
        (a.WithinLimits → b.WithinLimits → a'.WithinLimits ∧ b'.WithinLimits)
  | [], ws, ws', a, b, hw, hc, hp, hr, h => by
    simp only [List.foldlM_nil] at h
    rw [except_pure_ok] at h
    subst h
    exact ⟨a, b, hw, hc, hp, hr, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inl rfl,
      fun h₁ h₂ => ⟨h₁, h₂⟩⟩
  | i :: L, ws, ws', a, b, hw, hc, hp, hr, h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨ws₁, h₁, h⟩ := h
    obtain ⟨a₁, b₁, hf, hw₁, hc₁, hp₁, hr₁⟩ := pair_withRecords hcp hw hc hp hr h₁
    obtain ⟨a', b', hw', hc', hp', hr', hl, hu, hk, hwl⟩ :=
      spawn_splits hcp L ws₁ ws' a₁ b₁ hw₁ hc₁ hp₁ hr₁ h
    refine ⟨a', b', hw', hc', hp', hr', fun j => ?_, fun k => ?_, fun k => ?_, fun h₁ h₂ => ?_⟩
    · rw [hl j]; exact (split_keepsLimits hf j).1
    · rw [(hu k).1, (hu k).2]; exact (split_keepsLimits hf i).2 k
    · rcases hk k with hk | hk
      · rw [hk]
        obtain ⟨-, h₂, -⟩ := split_get hf k
        by_cases hki : k = i.item
        · exact Or.inr ⟨i, hki⟩
        · rw [h₂, ite_eq_right hki]; exact Or.inl rfl
      · exact Or.inr hk
    · obtain ⟨w₁, w₂⟩ := split_withinLimits h₁ h₂ hf
      exact hwl w₁ w₂

/-- `spawn` taken apart: the creator's slot `cs`, live; the free process slot
`x` at `p` and thread slot `y` at `q`, occupied by the creator as `sp` and
`sq`; the charges and splits of the records; the table after the
occupation, well-formed; and the state after the commit. -/
theorem spawn_ok {s s' : Kernel} {creator : ObjectRef} {shares : Limits} {pages caps : UInt64}
    {armed : Bool} (ht : s.table.WellFormed) (h : s.spawn creator shares pages caps armed = .ok s') :
    ∃ (cs x y sp sq : Slot) (p q : Nat) (cp cq : Counts) (c₁ c₂ RC b₀ b₁ RP : QuotaRecord)
      (a : Audit),
      s.table.slot? .process creator.slot.toNat = some cs ∧ cs.owner?.isSome = true ∧
      s.table.processRef creator.slot.toNat cs = creator ∧
      s.table.slot? .process p = some x ∧ x.isFree = true ∧
      s.table.slot? .thread q = some y ∧ y.isFree = true ∧ creator.slot.toNat ≠ p ∧
      sp = ⟨.allocated (.process creator), x.generation,
        QuotaRecord.start (UInt64.ofNat s.table.caps.record.capabilitySlots.toNat)
          s.table.caps.tablePool⟩ ∧
      sq.owner? = some (.process creator) ∧
      cs.record.charge .childProcesses 1 .ordinary = .ok c₁ ∧
      c₁.charge .capabilitySlots 2 .ordinary = .ok c₂ ∧
      (∀ j : SplitItem, (RC.get j.item).limit.toNat + (b₀.get j.item).limit.toNat =
        (c₂.get j.item).limit.toNat + (sp.record.get j.item).limit.toNat) ∧
      (∀ k : Item, (RC.get k).used = (c₂.get k).used ∧ (b₀.get k).used = (sp.record.get k).used) ∧
      (c₂.WithinLimits → sp.record.WithinLimits → RC.WithinLimits ∧ b₀.WithinLimits) ∧
      b₀.charge .loadedPages pages .ordinary = .ok b₁ ∧
      b₁.charge .capabilitySlots caps .ordinary = .ok RP ∧
      ((((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q sq).setCounts
        .thread cq).WellFormed ∧
      s' = ((({ s with
          table := (((((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q
            sq).setCounts .thread cq).setSlot .process creator.slot.toNat
              { cs with record := RC }).setSlot .process p { sp with record := RP }
          audit := a } : Kernel).changeHeld creator.slot.toNat (·.add .capabilitySlots 2)).changeHeld
            p (·.add .capabilitySlots caps.toNat)).changeHeld p (·.add .loadedPages pages.toNat) := by
  simp only [Kernel.spawn] at h
  rw [except_bind_ok] at h; obtain ⟨cs, hcs, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨pi, hpi, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ti, hti, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws, hws, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, r₁⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, r₂⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₇, h₇, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h
  dsimp only at h₂ h₃
  obtain ⟨P, hP, -, hsl, hlive⟩ := resolve_ok hcs
  simp only [Kind.pool?, Option.some.injEq] at hP
  subst hP
  have hown := ((liveAt_iff _ _).1 hlive).1
  have href := processRef_of_resolve hcs
  obtain ⟨P, p, x, hP, hx, hxf, -, -, hpj⟩ := choose_ok hpi
  rw [wf_poolOf?_number ht, Option.some.injEq] at hP
  subst hP; subst hpj
  obtain ⟨Q, q, y, hQ, hy, hyf, -, -, hqj⟩ := choose_ok hti
  rw [wf_poolOf?_number ht, Option.some.injEq] at hQ
  subst hQ; subst hqj
  have hcp : creator.slot.toNat ≠ pi.toNat := by
    intro e
    rw [e, hx] at hsl
    cases hsl
    rw [owner?_none_of_isFree hxf] at hown
    cases hown
  obtain ⟨hw, hres, hkeys, hfind⟩ := stageAll_empty hws
  have hck := hfind _ List.mem_cons_self
  rw [item_slot_iff.2 hsl] at hck
  have hcd := hfind (.slot .process pi.toNat) (by simp)
  rw [item_slot_iff.2 hx] at hcd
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
  have hspo : sp.owner? = some (.process creator) := by rw [hsp]; rfl
  have hsqo : sq.owner? = some (.process creator) := by rw [hsq]; rfl
  obtain ⟨hRs, -⟩ := pair_table (cp := cp) (cq := cq) ht hx hxf hy hyf hspo hsqo rfl
  have hR₂c : ((((s.table.setSlot .process pi.toNat sp).setCounts .process cp).setSlot .thread
      ti.toNat sq).setCounts .thread cq).slot? .process creator.slot.toNat = some cs := by
    rw [hRs, ite_eq_right hcp]; exact hsl
  have hR₂p : ((((s.table.setSlot .process pi.toNat sp).setCounts .process cp).setSlot .thread
      ti.toNat sq).setCounts .thread cq).slot? .process pi.toNat = some sp := by
    rw [hRs, ite_eq_left rfl]
  have hmemc : Key.slot .process pi.toNat ∈ ws.keys := (hkeys _).2 (by simp)
  have hck₂ : ws₂.find? (.slot .process creator.slot.toNat) = some (.slot cs) := by
    rw [hws₂, find?_update_ne _ (by simp), find?_update_ne _ (by simp), hws₁,
      find?_update_ne _ (by simp), find?_update_ne _ (by simp [hcp])]
    exact hck
  have hcd₂ : ws₂.find? (.slot .process pi.toNat) = some (.slot sp) := by
    rw [hws₂, find?_update_ne _ (by simp), find?_update_ne _ (by simp), hws₁,
      find?_update_ne _ (by simp), find?_update_self _ hmemc]
  have hr₂ : ws₂.result s.table =
      (((((s.table.setSlot .process pi.toNat sp).setCounts .process cp).setSlot .thread
        ti.toNat sq).setCounts .thread cq).setSlot .process creator.slot.toNat
          { cs with record := cs.record }).setSlot .process pi.toNat { sp with record := sp.record } := by
    rw [hres₂, hres₁, hres]
    show _ = (((((s.table.setSlot .process pi.toNat sp).setCounts .process cp).setSlot .thread
        ti.toNat sq).setCounts .thread cq).setSlot .process creator.slot.toNat cs).setSlot .process
          pi.toNat sp
    rw [setSlot_of_slot? hR₂c, setSlot_of_slot? hR₂p]
  obtain ⟨c₁, hf₁, hw₃, hc₃, hp₃, hr₃⟩ := pair_withRecord_fst hcp hw₂ hck₂ hcd₂ hr₂ h₃
  obtain ⟨c₂, hf₂, hw₄, hc₄, hp₄, hr₄⟩ := pair_withRecord_fst hcp hw₃ hc₃ hp₃ hr₃ h₄
  obtain ⟨RC, b₀, hw₅, hc₅, hp₅, hr₅, hl₅, hu₅, -, hwl₅⟩ :=
    spawn_splits hcp SplitItem.all ws₄ ws₅ c₂ sp.record hw₄ hc₄ hp₄ hr₄ h₅
  obtain ⟨b₁, hg₁, hw₆, hc₆, hp₆, hr₆⟩ := pair_withRecord_snd hcp hw₅ hc₅ hp₅ hr₅ h₆
  obtain ⟨RP, hg₂, -, -, -, hr₇⟩ := pair_withRecord_snd hcp hw₆ hc₆ hp₆ hr₆ h₇
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  rw [hr₇] at h
  exact ⟨cs, x, y, sp, sq, pi.toNat, ti.toNat, cp, cq, c₁, c₂, RC, b₀, b₁, RP, _, hsl, hown, href,
    hx, hxf, hy, hyf, hcp, hsp, hsqo, hf₁, hf₂, hl₅, hu₅, hwl₅, hg₁, hg₂, hR, h.symm⟩

/-- `spawn` as the invariants read it: the creator's slot `cs` at `c`; the
child's slot `sp` at `p`, free before; the new records `RC` of the creator
and `RP` of the child; and the state after the commit: its process slots,
live domains and sums over them, owners, allocated slots, fields and
abstract counts, and the usages and limits of the two records. -/
theorem spawn_spec {s s' : Kernel} {creator : ObjectRef} {shares : Limits} {pages caps : UInt64}
    {armed : Bool} (hs : s.WellFormed) (h : s.spawn creator shares pages caps armed = .ok s') :
    ∃ (cs sp x : Slot) (p : Nat) (RC RP : QuotaRecord),
      s.table.slot? .process creator.slot.toNat = some cs ∧ cs.owner?.isSome = true ∧
      s.table.processRef creator.slot.toNat cs = creator ∧
      s.table.slot? .process p = some x ∧ x.isFree = true ∧ creator.slot.toNat ≠ p ∧
      sp.owner?.isSome = true ∧
      (∀ i, s'.table.slot? .process i = if i = p then some { sp with record := RP }
        else if i = creator.slot.toNat then some { cs with record := RC }
        else s.table.slot? .process i) ∧
      (∀ d, d ∈ s'.table.domains ↔
        (d ∈ s.table.domains ∧ d.slot ≠ some creator.slot.toNat ∧ d.slot ≠ some p) ∨
          d = ⟨.process creator, RC, some creator.slot.toNat⟩ ∨
          d = ⟨.process (s.table.processRef p sp), RP, some p⟩) ∧
      (∀ g : Domain → Nat, (s'.table.domains.map g).sum +
          g ⟨.process creator, cs.record, some creator.slot.toNat⟩ =
        (s.table.domains.map g).sum + g ⟨.process creator, RC, some creator.slot.toNat⟩ +
          g ⟨.process (s.table.processRef p sp), RP, some p⟩) ∧
      (∀ r o, s'.table.ownedIn r o =
        s.table.ownedIn r o + if (r = .process ∨ r = .thread) ∧ o = .process creator then 1 else 0) ∧
      (∀ r, s'.table.allocatedIn r =
        s.table.allocatedIn r + if r = .process ∨ r = .thread then 1 else 0) ∧
      (∀ r o, o ∈ s'.table.ownersIn r → o ∈ s.table.ownersIn r ∨ o = .process creator) ∧
      (∀ r, r ≠ .process → r ≠ .thread → s'.table.ownersIn r = s.table.ownersIn r) ∧
      (∀ o, o ∈ s.table.domains.map (·.owner) → o ∈ s'.table.domains.map (·.owner)) ∧
      s'.table.caps = s.table.caps ∧ s'.table.WellFormed ∧
      s'.held.length = s.held.length ∧ s'.booted = s.booted ∧ s'.rootStart = s.rootStart ∧
      (∀ m, s'.heldAt m = if m = p then
          ((s.heldAt p).add .capabilitySlots caps.toNat).add .loadedPages pages.toNat
        else if m = creator.slot.toNat then (s.heldAt m).add .capabilitySlots 2 else s.heldAt m) ∧
      (∀ k, (RC.get k).used = (cs.record.get k).used + (if k = .childProcesses then 1 else 0) +
        (if k = .capabilitySlots then 2 else 0)) ∧
      (∀ k, (RP.get k).used = (if k = .pageTables then s.table.caps.tablePool.toNat else 0) +
        (if k = .loadedPages then pages.toNat else 0) +
        (if k = .capabilitySlots then caps.toNat else 0)) ∧
      (∀ j : SplitItem, (RC.get j.item).limit.toNat + (RP.get j.item).limit.toNat =
        (cs.record.get j.item).limit.toNat) ∧
      (cs.record.WithinLimits → RC.WithinLimits ∧ RP.WithinLimits) := by
  obtain ⟨cs, x, y, sp, sq, p, q, cp, cq, c₁, c₂, RC, b₀, b₁, RP, a, hsl, hown, href, hx, hxf, hy,
    hyf, hcp, hsp, hsqo, hf₁, hf₂, hl₅, hu₅, hwl₅, hg₁, hg₂, hR, hs'⟩ := spawn_ok hs.1 h
  have htab := congrArg Kernel.table hs'
  simp only [changeHeld_table] at htab
  have hspo : sp.owner? = some (.process creator) := by rw [hsp]; rfl
  have hspo' : sp.owner?.isSome = true := by rw [hspo]; rfl
  obtain ⟨hRs, hRmem, hRsum, hRo, hRa, hRm, hRn, hRcaps, -, hRp⟩ :=
    pair_table (cp := cp) (cq := cq) hs.1 hx hxf hy hyf hspo hsqo rfl
  have hR₂c : ((((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q
      sq).setCounts .thread cq).slot? .process creator.slot.toNat = some cs := by
    rw [hRs, ite_eq_right hcp]; exact hsl
  have hR₂p : ((((s.table.setSlot .process p sp).setCounts .process cp).setSlot .thread q
      sq).setCounts .thread cq).slot? .process p = some sp := by
    rw [hRs, ite_eq_left rfl]
  obtain ⟨hTs, hTmem, hTsum, hTo, hTown, -, hTcaps⟩ :=
    pair_records hcp hR₂c hown hR₂p hspo' RC RP rfl
  have hc : creator.slot.toNat < s.held.length := by
    rw [hs.2.1]; exact (slot?_eq_some_iff.1 hsl).1
  have hpl : p < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hx).1
  obtain ⟨hg, hret, -⟩ := wf_shaped hs.1 hsl
  obtain ⟨hg', hret', -⟩ := wf_shaped hR hR₂p
  have hT₁ := wellFormed_setSlot (s' := { cs with record := RC }) hR (by simp) hR₂c
    ⟨hg, hret, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
  have hT := wellFormed_setSlot (s := sp) (s' := { sp with record := RP }) hT₁ (by simp)
    (by rw [slot?_setSlot_ne _ (Or.inr (Ne.symm hcp))]; exact hR₂p)
    ⟨hg', hret', Or.inl ⟨rfl, hspo'⟩⟩ rfl rfl rfl
  have hst : ∀ k : Item, (sp.record.get k).used = if k = .pageTables then
      s.table.caps.tablePool.toNat else 0 := by
    intro k; rw [hsp]; cases k <;> simp [start_get, ItemQuota.used, ItemQuota.zero]
  have hstl : ∀ j : SplitItem, (sp.record.get j.item).limit.toNat = 0 := by
    intro j; rw [hsp]; cases j <;> simp [start_get, SplitItem.item, ItemQuota.zero]
  refine ⟨cs, sp, x, p, RC, RP, hsl, hown, href, hx, hxf, hcp, hspo', fun i => ?_, fun d => ?_,
    fun g => ?_, fun r o => ?_, fun r => ?_, fun r o ho => ?_, fun r h₁ h₂ => ?_, fun o ho => ?_,
    by rw [htab, hTcaps, hRcaps], by rw [htab]; exact hT, by rw [hs']; simp, by rw [hs']; rfl,
    by rw [hs']; rfl, fun m => ?_, fun k => ?_, fun k => ?_, fun j => ?_, fun hw => ?_⟩
  · rw [htab, hTs]
    by_cases hi : i = p
    · simp [hi]
    · by_cases hic : i = creator.slot.toNat
      · simp [hic]
      · simp [hi, hic, hRs]
  · rw [htab, hTmem, hRmem, hRp, hRp, href]
    constructor
    · rintro (⟨h₁ | rfl, h₂, h₃⟩ | h | h)
      · exact Or.inl ⟨h₁, h₂, h₃⟩
      · exact absurd rfl h₃
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (⟨h₁, h₂, h₃⟩ | h | h)
      · exact Or.inl ⟨Or.inl h₁, h₂, h₃⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · have h₁ := hTsum g
    rw [hRsum g, hRp, hRp, href] at h₁
    rw [htab]
    omega
  · rw [htab, ownedIn_of_ownersIn hTo, hRo]
  · rw [htab, allocatedIn_of_ownersIn hTo, hRa]
  · rw [htab, hTo] at ho; exact hRm r o ho
  · rw [htab, hTo, hRn r h₁ h₂]
  · rw [htab, hTown]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ho
    exact List.mem_map.2 ⟨d, (hRmem d).2 (Or.inl hd), rfl⟩
  · rw [hs']
    simp only [heldAt_changeHeld, changeHeld_held_length, heldAt_with]
    by_cases hm : m = p
    · subst hm
      simp [hpl, Ne.symm hcp]
    · by_cases hmc : m = creator.slot.toNat
      · subst hmc; simp [hm, hc]
      · simp [hm, hmc]
  · obtain ⟨-, u₁, -⟩ := charge_get hf₁ k
    obtain ⟨-, u₂, -⟩ := charge_get hf₂ k
    rw [(hu₅ k).1, u₂, u₁]
    simp
  · obtain ⟨-, u₁, -⟩ := charge_get hg₁ k
    obtain ⟨-, u₂, -⟩ := charge_get hg₂ k
    rw [u₂, u₁, (hu₅ k).2, hst k]
  · obtain ⟨l₁, -, -⟩ := charge_get hf₁ j.item
    obtain ⟨l₂, -, -⟩ := charge_get hf₂ j.item
    obtain ⟨l₃, -, -⟩ := charge_get hg₁ j.item
    obtain ⟨l₄, -, -⟩ := charge_get hg₂ j.item
    have := hl₅ j
    rw [hstl j, l₂, l₁] at this
    rw [l₄, l₃]
    omega
  · have w₂ := charge_withinLimits (charge_withinLimits hw hf₁) hf₂
    obtain ⟨w₃, w₄⟩ := hwl₅ w₂ (by rw [hsp]; exact start_withinLimits _ _)
    exact ⟨w₃, charge_withinLimits (charge_withinLimits w₄ hg₁) hg₂⟩

theorem spawn_wellFormed_step {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.WellFormed := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcaps, hT, hlen, hboot,
      hroot, -⟩ :=
    spawn_spec hs h
  exact kernel_wellFormed_frame hs hT hcaps hlen (fun hb => ⟨hboot ▸ hb, hroot⟩)

theorem spawn_ownersLive {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.OwnersLive := by
  obtain ⟨cs, _, _, _, _, _, hsl, hown, href, -, -, -, -, -, -, -, -, -, hRm, -, hdom, -⟩ :=
    spawn_spec hs h
  intro r hr o ho
  rcases hRm r o ho with ho | rfl
  · exact hdom _ (hh.1 r hr o ho)
  · refine hdom _ ?_
    rw [← href]
    exact List.mem_map.2 ⟨_, (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩), rfl⟩

theorem spawn_threadsMatchProcesses {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.ThreadsMatchProcesses := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hRo, -⟩ :=
    spawn_spec hs h
  intro o _
  rw [hRo, hRo, threads_eq_processes hh.2.1 o]
  simp

theorem spawn_heldOnlyLive {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.HeldOnlyLive := by
  obtain ⟨cs, sp, _, p, RC, RP, -, hown, -, -, -, -, hspo, hTs, -, -, -, -, -, -, -, -, -, hlen, -,
      -, hheld, -⟩ :=
    spawn_spec hs h
  have hown' : ({ cs with record := RC } : Slot).owner?.isSome = true := hown
  have hspo' : ({ sp with record := RP } : Slot).owner?.isSome = true := hspo
  intro i hi hn
  rw [hlen] at hi
  rw [hheld]
  rw [hTs] at hn
  by_cases hip : i = p
  · rw [ite_eq_left hip] at hn
    simp [hspo'] at hn
  · rw [ite_eq_right hip] at hn ⊢
    by_cases hic : i = creator.slot.toNat
    · rw [ite_eq_left hic] at hn
      simp [hown'] at hn
    · rw [ite_eq_right hic] at hn ⊢
      exact hh.2.2.1 i hi hn

theorem spawn_grantsFree {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.GrantsFree := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hRn, -⟩ :=
    spawn_spec hs h
  exact grantsFree_frame hh.2.2.2.1 (hRn _ (by decide) (by decide))

theorem spawn_recordsWithinLimits {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.RecordsWithinLimits := by
  obtain ⟨cs, _, _, _, _, _, hsl, hown, -, -, -, -, -, -, hmem, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, hwl⟩ :=
    spawn_spec hs h
  obtain ⟨w₁, w₂⟩ := hwl (hh.2.2.2.2.1 _ ((wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)))
  intro d hd
  rcases (hmem d).1 hd with ⟨hd, -, -⟩ | rfl | rfl
  · exact hh.2.2.2.2.1 d hd
  · exact w₁
  · exact w₂

theorem spawn_usagesOwned {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.UsagesOwned := by
  obtain ⟨cs, sp, x, p, RC, RP, hsl, hown, href, hx, hxf, hcp, -, -, hmem, -, hRo, -, -, -, -,
      hcaps, -, -, -, -, hheld, hRCu, hRPu, -⟩ :=
    spawn_spec hs h
  have hcl : creator.slot.toNat < s.table.capacity .process := (slot?_eq_some_iff.1 hsl).1
  have hpl : p < s.table.capacity .process := (slot?_eq_some_iff.1 hx).1
  have hxo : x.owner?.isSome = false := by rw [owner?_none_of_isFree hxf]; rfl
  have hHp : s.heldAt p = .zero :=
    hh.2.2.1 p (by rw [hs.2.1]; exact hpl) (by rw [hx]; simp [hxo])
  intro d hd i _
  rcases (hmem d).1 hd with ⟨hd, hnc, hnp⟩ | rfl | rfl
  · have hno : d.owner ≠ .process creator := href ▸ owner_ne_of_slot_ne hs.1 hsl hd hnc
    rw [owned_congr (s := s) (fun r => by rw [hRo]; simp [hno])
      (fun m hm => by
        rw [hheld, ite_eq_right (fun e => hnp (by rw [← e]; exact hm)),
          ite_eq_right (fun e => hnc (by rw [← e]; exact hm))])
      (by rw [hcaps])]
    exact hh.2.2.2.2.2.1 d hd i (mem_item_all i)
  · have hold := hh.2.2.2.2.2.1 _ ((wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)) i
      (mem_item_all i)
    rw [href] at hold
    rw [hRCu]
    cases i <;> simp [Kernel.owned, hRo, hheld, hcaps, Held.add, hcp] at hold ⊢ <;> omega
  · have hfresh := processRef_not_mem_domains hs.1 hx hxo sp
    have hz := ownedIn_eq_zero_of_not_mem hh.1 hfresh
    have hne : Owner.process (s.table.processRef p sp) ≠ .process creator := by
      rw [← href]
      intro e
      simp only [Owner.process.injEq] at e
      exact hcp (processRef_inj hpl hcl e).1.symm
    rw [hRPu]
    cases i <;> simp [Kernel.owned, hRo, hz, hne, hheld, hcaps, hHp, Held.add, Held.zero]

theorem spawn_usagesAllocated {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.UsagesAllocated := by
  obtain ⟨cs, sp, x, p, RC, RP, hsl, hown, -, hx, hxf, hcp, -, -, -, hgsum, -, hRa, -, -, -, hcaps,
      -, -, -, -, hheld, hRCu, hRPu, -⟩ :=
    spawn_spec hs h
  have hpl : p < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hx).1
  have hxo : x.owner?.isSome = false := by rw [owner?_none_of_isFree hxf]; rfl
  have hHp : s.heldAt p = .zero := hh.2.2.1 p hpl (by rw [hx]; simp [hxo])
  have hc' : s'.heldAt creator.slot.toNat =
      (s.heldAt creator.slot.toNat).add .capabilitySlots 2 := by
    rw [hheld, ite_eq_right hcp, ite_eq_left rfl]
  have hp' : s'.heldAt p = (Held.zero.add .capabilitySlots caps.toNat).add .loadedPages pages.toNat := by
    rw [hheld, ite_eq_left rfl, hHp]
  have hH : ∀ fld : Held → Nat,
      (s'.table.domains.map fun d => d.slot.elim 0 fun m => fld (s'.heldAt m)).sum +
          fld (s.heldAt creator.slot.toNat) =
        (s.table.domains.map fun d => d.slot.elim 0 fun m => fld (s.heldAt m)).sum +
          fld (s'.heldAt creator.slot.toNat) + fld (s'.heldAt p) := by
    intro fld
    have h1 := hgsum (fun d => d.slot.elim 0 fun m => fld (s'.heldAt m))
    have h2 := sum_slotElim_free (fun m => fld (s'.heldAt m))
      (fun m => if m = p then fld (s.heldAt m) else fld (s'.heldAt m))
      (fun m hm => by simp [hm]) hx hxf
    have h3 := sum_slotElim_update (fun m => if m = p then fld (s.heldAt m) else fld (s'.heldAt m))
      (fun m => fld (s.heldAt m))
      (fun m hm => by
        by_cases hmp : m = p
        · simp [hmp]
        · simp only [hmp, ite_false]; rw [hheld, ite_eq_right hmp, ite_eq_right hm]) hsl hown
    simp only [Option.elim, hcp, ite_false] at h1 h2 h3 ⊢
    omega
  intro i _
  have hold := hh.2.2.2.2.2.2.1 i (mem_item_all i)
  have hsum := hgsum (fun d => (d.record.get i).used)
  simp only at hsum
  rw [hRCu, hRPu] at hsum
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
    simp only [hc', hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · have h₁ := hH (·.committedPages)
    simp only [hc', hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · have h₁ := hH (·.loadedPages)
    simp only [hc', hp', Held.add, Held.zero] at h₁
    simp only [Kernel.allocatedFor] at hold ⊢
    simp at hsum
    omega
  · simp only [Kernel.allocatedFor, hRa, hcaps] at hold ⊢
    simp only [ite_true, true_or, Nat.mul_add, Nat.mul_one]
    simp at hsum
    omega

theorem spawn_limitsConserved {s s' : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {armed : Bool} (hs : s.WellFormed) (hh : s.Holds)
    (h : s.spawn creator shares pages caps armed = .ok s') : s'.LimitsConserved := by
  obtain ⟨_, _, _, _, RC, RP, -, -, -, -, -, -, -, -, -, hgsum, -, -, -, -, -, -, -, -, -, hroot,
      -, -, -, hlim, -⟩ :=
    spawn_spec hs h
  intro j hj
  have hsum := hgsum (fun d => (d.record.get j.item).limit.toNat)
  simp only at hsum
  have := hlim j
  rw [hroot, ← hh.2.2.2.2.2.2.2 j hj]
  omega

/-- `spawn` keeps the state well-formed and the eight functional invariants. -/
theorem spawn_holds {s s' : Kernel} {creator : ObjectRef} {shares : Limits} {pages caps : UInt64}
    {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.spawn creator shares pages caps armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  obtain ⟨-, h⟩ := apply_spawn_ok.1 h
  exact ⟨spawn_wellFormed_step hs h, spawn_ownersLive hs hh h, spawn_threadsMatchProcesses hs hh h,
    spawn_heldOnlyLive hs hh h, spawn_grantsFree hs hh h, spawn_recordsWithinLimits hs hh h,
    spawn_usagesOwned hs hh h, spawn_usagesAllocated hs hh h, spawn_limitsConserved hs hh h⟩

/-- `spawn` keeps the state well-formed, without the functional invariants. -/
theorem spawn_wellFormed {s s' : Kernel} {creator : ObjectRef} {shares : Limits} {pages caps : UInt64}
    {armed : Bool} :
    s.WellFormed → s.apply (.spawn creator shares pages caps armed) = some (.ok s') → s'.WellFormed :=
  fun hs h => spawn_wellFormed_step hs (apply_spawn_ok.1 h).2

end Krepi.Proofs.Objects
