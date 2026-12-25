module

public import Krepi.Proofs.Creation.ExactLemmas
public import Krepi.SpecProperties.Creation.FirstCaps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
import Krepi.Proofs.Capabilities.TeardownLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Creation.InitLemmas

/-!
# Creation: the other transitions of the layer of the first capabilities

Every transition of the layer that is not one of its four transactions keeps the four invariants
(`other_holds`). What the three on the quota records ask of the object table (`TableExact`) is
followed through each kind of transition:

- a write entry fills an entry with the charge of one capability slot of the process of its table,
  or deletes entries, each with the credit of one, and releases an object with its last capability;
- a step of the objects component writes back a write set whose every copy of a process slot is
  still exact (`WsExact`): a new record keeps the capability slots, and a released slot had none in
  use.

The two facts on the usage of capability slots follow from the invariants (`charge_covered`,
`empty_counts`), and the invariants hold on every reachable state when the four transactions keep
them (`reachable_holds`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.OtherLemmas

open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Capabilities (Composed State)
open Krepi.Spec.Objects (AllocClass Copy Key Kernel ObjectError ObjectRef ObjectTable Pool
  QuotaRecord SimpleKind Slot WriteSet)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Creation.ExactLemmas Krepi.Proofs.Creation.InstallEffectLemmas

/-! ## Records -/

/-- The record `r'` has the capability slots of `r`, and no control usage of the simple objects
when `r` has none. -/
private def Kept (r r' : QuotaRecord) : Prop :=
  r'.get .capabilitySlots = r.get .capabilitySlots ∧
    (ordinaryOnly r = true → ordinaryOnly r' = true)

private theorem ordinaryOnly_iff {r : QuotaRecord} : ordinaryOnly r = true ↔
    (r.get .endpoints).control = 0 ∧ (r.get .notifications).control = 0 ∧
      (r.get .capabilitySlots).control = 0 := by
  simp [ordinaryOnly]

private theorem kept_set {r : QuotaRecord} {i : Krepi.Spec.Objects.Item}
    {q : Krepi.Spec.Objects.ItemQuota} (hi : i ≠ .capabilitySlots)
    (hq : (r.get i).control = 0 → q.control = 0) : Kept r (r.set i q) := by
  have h : ∀ j, (r.get j).control = 0 → ((r.set i q).get j).control = 0 := fun j hj => by
    rw [quota_get_set]
    split
    · rename_i e; exact hq (e ▸ hj)
    · exact hj
  refine ⟨quota_get_set_ne _ _ (Ne.symm hi), fun ho => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ordinaryOnly_iff.1 ho
  exact ordinaryOnly_iff.2 ⟨h _ h1, h _ h2, h _ h3⟩

private theorem kept_charge {r r' : QuotaRecord} {i : Krepi.Spec.Objects.Item} {n : UInt64}
    (hi : i ≠ .capabilitySlots) (h : r.charge i n .ordinary = .ok r') : Kept r r' := by
  obtain ⟨-, rfl⟩ := charge_ordinary_ok.1 h
  exact kept_set hi id

private theorem kept_credit {r r' : QuotaRecord} {i : Krepi.Spec.Objects.Item} {n : UInt64}
    {cls : AllocClass} (hi : i ≠ .capabilitySlots) (h : r.credit i n cls = .ok r') : Kept r r' := by
  cases cls
  · obtain ⟨-, rfl⟩ := credit_ordinary_ok.1 h
    exact kept_set hi id
  · obtain ⟨hn, rfl⟩ := credit_control_ok.1 h
    refine kept_set hi fun h0 => ?_
    rw [h0, UInt64.toNat_zero, Nat.le_zero, ← UInt64.toNat_zero, UInt64.toNat_inj] at hn
    simp [h0, hn]

private theorem kept_merge {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) :
    Kept p p' ∧ Kept c c' := by
  obtain ⟨-, -, h1, h2, h3, -, h4, -⟩ := merge_ok h
  refine ⟨⟨h3, fun ho => ?_⟩, ⟨h4, fun ho => ?_⟩⟩ <;> obtain ⟨a, b, d⟩ := ordinaryOnly_iff.1 ho <;>
    refine ordinaryOnly_iff.2 ⟨?_, ?_, ?_⟩
  · exact (congrArg (·.control) (h1 .endpoints)).trans a
  · exact (congrArg (·.control) (h1 .notifications)).trans b
  · rw [h3]; exact d
  · exact (congrArg (·.control) (h2 .endpoints)).trans a
  · exact (congrArg (·.control) (h2 .notifications)).trans b
  · rw [h4]; exact d

private theorem SlotExact.record {m n : Nat} {x : Slot} {r : QuotaRecord} (h : SlotExact m n x)
    (hr : Kept x.record r) : SlotExact m n { x with record := r } :=
  ⟨(congrArg (·.ordinary.toNat) hr.1).trans h.1, h.2.1,
    fun ho => (congrArg (·.limit.toNat) hr.1).trans (h.2.2.1 ho), fun ho => hr.2 (h.2.2.2 ho)⟩

/-! ## Write sets -/

section WriteSets

variable {m : Nat} {F : Nat → Nat} {t : ObjectTable} {ws ws' : WriteSet}

/-- What the invariants ask of the copy of an item in a buffer. -/
private def CopyExact (m : Nat) (F : Nat → Nat) : Key → Copy → Prop
  | .kernel, .record r => ordinaryOnly r = true
  | .slot .process i, .slot y => SlotExact m (F i) y
  | _, _ => True

/-- Every copy of the buffer is as the invariants ask. -/
private def WsExact (m : Nat) (F : Nat → Nat) (ws : WriteSet) : Prop :=
  ∀ e ∈ ws.entries, CopyExact m F e.1 e.2

private theorem copy_slot {p : Pool} {i : Nat} {y : Slot}
    (h : p = .process → SlotExact m (F i) y) : CopyExact m F (.slot p i) (.slot y) := by
  cases p <;> first | trivial | exact h rfl

private theorem copy_item (h : TableExact m F t) : ∀ k, CopyExact m F k (t.item k)
  | .counts _ | .other _ => trivial
  | .kernel => h.1
  | .slot p i => by
    cases hy : t.slot? p i <;> simp only [ObjectTable.item, hy]
    · cases p <;> trivial
    · exact copy_slot fun hp => h.2.2 i _ (hp ▸ hy)

private theorem ws_find (h : WsExact m F ws) {k : Key} {c : Copy} (hk : ws.find? k = some c) :
    CopyExact m F k c := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
  have h1 := h e (List.mem_of_find?_eq_some he)
  have h2 := List.find?_some he
  rwa [beq_iff_eq.1 h2] at h1

private theorem ws_update (h : WsExact m F ws) {k : Key} {c : Copy} (hc : CopyExact m F k c) :
    WsExact m F (ws.update k c) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  split
  · exact hc
  · exact h e' he'

private theorem ws_stageAll (ht : TableExact m F t) : ∀ (ks : List Key) {ws ws' : WriteSet},
    WsExact m F ws → ws.stageAll t ks = .ok ws' → WsExact m F ws'
  | [], _, _, h, hs => by cases hs; exact h
  | k :: ks, _, _, h, hs => by
    rw [WriteSet.stageAll, except_bind_ok] at hs
    obtain ⟨ws₁, h1, hs⟩ := hs
    refine ws_stageAll ht ks ?_ hs
    unfold WriteSet.stage at h1
    split at h1
    · cases h1; exact h
    · split at h1
      · cases h1
      · cases h1
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton.1 he]; exact copy_item ht k

private theorem ws_empty : WsExact m F .empty := fun _ h => by cases h

private theorem ws_setRecord (h : WsExact m F ws) {k : Key} {r r' : QuotaRecord}
    (hk : ws.record? k = some r) (hr : Kept r r') : WsExact m F (ws.setRecord k r') := by
  rcases ws_record?_eq_some.1 hk with ⟨rfl, hf⟩ | ⟨i, s, rfl, hf, rfl⟩
  · rw [setRecord_kernel hf]; exact ws_update h (hr.2 (ws_find h hf))
  · rw [setRecord_process hf]
    exact ws_update h (SlotExact.record (ws_find h hf) hr)

private theorem ws_withRecord (h : WsExact m F ws) {k : Key}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (hf : ∀ r r', f r = .ok r' → Kept r r')
    (hw : ws.withRecord k f = .ok ws') : WsExact m F ws' := by
  obtain ⟨r, r', hr, hfr, rfl⟩ := withRecord_ok hw
  exact ws_setRecord h hr (hf _ _ hfr)

private theorem ws_merge (h : WsExact m F ws) {k₁ k₂ : Key}
    (hw : ws.withRecords k₁ k₂ QuotaRecord.merge = .ok ws') : WsExact m F ws' := by
  obtain ⟨r₁, r₂, r₁', r₂', h₁, h₂, hne, hm, rfl⟩ := withRecords_ok hw
  exact ws_setRecord (ws_setRecord h h₁ (kept_merge hm).1)
    ((ComposedKernelLemmas.record?_setRecord_ne _ (Ne.symm hne)).trans h₂) (kept_merge hm).2

private theorem ws_release (h : WsExact m F ws) {r : ObjectRef} {k : Krepi.Spec.Objects.Kind}
    (hr : t.release ws r k = .ok ws') : WsExact m F ws' := by
  obtain ⟨p, s, c, s', c', -, -, -, hs, -, hrc, rfl⟩ := release_ok hr
  obtain ⟨-, -, hpr, hcase⟩ := releaseCopy_ok hrc
  refine ws_update (ws_update h (copy_slot fun hp => ?_)) trivial
  subst hp
  have h0 := (ws_find h (ws_slot?_eq_some.1 hs) : SlotExact m _ s).1.symm.trans
    (ComposedKernelLemmas.capUse_onlyTables (hpr rfl))
  rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
    exact ⟨h0.symm, .inr h0, nofun, nofun⟩

private theorem ws_result (hm : t.caps.record.capabilitySlots.toNat = m) (ht : TableExact m F t)
    (h : WsExact m F ws) : TableExact m F (ws.result t) := by
  obtain ⟨l⟩ := ws
  induction l generalizing t with
  | nil => exact ht
  | cons e l ih =>
    have he := h e List.mem_cons_self
    obtain ⟨k, c⟩ := e
    have hs : TableExact m F (t.writeBack k c) ∧ (t.writeBack k c).caps = t.caps := by
      unfold ObjectTable.writeBack
      split
      · rename_i p i s
        refine ⟨?_, setSlot_caps ..⟩
        by_cases hp : p = .process
        · subst hp; exact ht.setSlot (fun _ _ => rfl) he
        · exact ht.step (.setOther hp i s) hm
      · exact ⟨ht.step (.setCounts _ _) hm, rfl⟩
      · exact ⟨⟨he, ht.2⟩, rfl⟩
      · exact ⟨ht, rfl⟩
    rw [result_cons]
    exact ih (by rw [hs.2]; exact hm) hs.1 fun e he => h e (List.mem_cons_of_mem _ he)

end WriteSets

/-! ## The steps of the objects component -/

section Kernel

variable {m : Nat} {F : Nat → Nat} {k k' : Kernel} {cls : AllocClass} {a : Bool}

private theorem commit_exact {ws : WriteSet} (hm : k.table.caps.record.capabilitySlots.toNat = m)
    (ht : TableExact m F k.table) (h : WsExact m F ws) (hc : k.commitWith ws a = .ok k') :
    TableExact m F k'.table := by
  obtain ⟨-, rfl⟩ := commitWith_ok hc
  exact ws_result hm ht h

private theorem releaseObject_exact {r : ObjectRef} {sk : SimpleKind}
    (hm : k.table.caps.record.capabilitySlots.toNat = m) (ht : TableExact m F k.table)
    (h : k.releaseObject r sk cls none a = .ok k') : TableExact m F k'.table := by
  simp only [Kernel.releaseObject] at h
  rw [except_bind_ok] at h; obtain ⟨x, -, h⟩ := h
  split at h
  case h_2 => exact absurd h ComposedKernelLemmas.throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨o', -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ok, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
  rw [except_pure_ok] at hhk; subst hhk
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, hws₃, h⟩ := h
  rw [except_pure_ok] at hws₃; subst hws₃
  rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  exact commit_exact hm ht (ws_withRecord (ws_release (ws_stageAll ht _ ws_empty h₀) h₁)
    (fun _ _ => kept_credit (by cases sk <;> decide)) h₂) hk₁

private theorem reap_exact {target thread : ObjectRef}
    (hm : k.table.caps.record.capabilitySlots.toNat = m) (ht : TableExact m F k.table)
    (h : k.reap target thread cls a = .ok k') : TableExact m F k'.table := by
  simp only [Kernel.reap] at h
  rw [except_bind_ok] at h; obtain ⟨ps, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ts, -, h⟩ := h
  split at h
  case h_2 => exact absurd h ComposedKernelLemmas.throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨o', -, h⟩ := h
  split at h
  · exact absurd h ComposedKernelLemmas.throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨ok, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  exact commit_exact hm ht (ws_withRecord (ws_release (ws_release (ws_merge
    (ws_stageAll ht _ ws_empty h₀) h₁) h₂) h₃) (fun _ _ => kept_credit (by decide)) h₄) h

private theorem count_exact {d : ObjectRef} {i : Krepi.Spec.Objects.CountedItem} {n : UInt64}
    {dir : Krepi.Spec.Objects.Direction} (hi : i ≠ .capabilitySlots) (ht : TableExact m F k.table)
    (h : k.count d i n dir a = .ok k') : TableExact m F k'.table := by
  obtain ⟨x, r', _, hx, -, -, hr, rfl⟩ := count_ok h
  have hi : i.item ≠ .capabilitySlots := by cases i <;> first | exact absurd rfl hi | nofun
  have hx := ht.2.2 _ _ hx
  cases dir
  · exact ht.setSlot (fun _ _ => rfl) (SlotExact.record hx (kept_charge hi hr))
  · exact ht.setSlot (fun _ _ => rfl) (SlotExact.record hx (kept_credit hi hr))

end Kernel

/-! ## The write entries -/

section Entries

variable {s s' : State}

/-- What the invariants ask of the object table of a state, for its own tables. -/
private def StateExact (s : State) : Prop := TableExact s.slots s.filledIn s.objects

private theorem StateExact.congr (h : StateExact s) (ho : s'.objects = s.objects)
    (hf : s'.filledIn = s.filledIn) : StateExact s' := by
  unfold StateExact State.slots; rw [ho, hf]; exact h

private theorem fill_exact {p : ObjectRef} (h : StateExact s) (ha : s.alive p)
    (ho : ∃ sl r', s.objects.slot? .process p.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
        s'.objects = s.objects.setSlot .process p.slot.toNat { sl with record := r' })
    (hf : ∀ q, s'.filledIn q = s.filledIn q + if q = p.slot.toNat then 1 else 0) : StateExact s' :=
  TableExact.charged h ha ho (by decide) hf

/-- The release of an object at its last capability writes a slot that is not of a process, and a
record that keeps its capability slots. -/
private theorem release_exact {m : Nat} {F : Nat → Nat} {sk : SimpleKind} {r : ObjectRef}
    (hm : s.slots = m) (ht : TableExact m F s.objects)
    (h : s.release sk.pool r sk.item = .ok s') : TableExact m F s'.objects := by
  have hi : sk.item ≠ .capabilitySlots := by cases sk <;> decide
  unfold State.release at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i sl' c' _
  have hp : sk.pool ≠ .process := by cases sk <;> decide
  have h1 := ht.step ((TableStep.setOther hp r.slot.toNat sl').trans (.setCounts sk.pool c')) hm
  simp only at h
  split at h
  · split at h
    · rename_i k hk
      cases h
      exact ⟨(kept_credit hi hk).2 h1.1, h1.2⟩
    · cases h
  · split at h
    · obtain ⟨x, r', hx, hr, rfl⟩ := CapFrameLemmas.withRecord_ok h
      exact h1.setSlot (fun _ _ => rfl) (SlotExact.record (h1.2.2 _ _ hx) (kept_credit hi hr))
    · cases h
  · cases h

private theorem remove_exact {p i : Nat} (hw : s.WellFormed) (h : StateExact s)
    (hr : s.remove p i = .ok s') : StateExact s' := by
  have hf := RemoveHoldsLemmas.remove_filledIn hw hr
  have hm : s'.slots = s.slots := by
    unfold State.slots; rw [ComposedEntryLemmas.remove_caps hr]
  rcases RemoveHoldsLemmas.remove_objects hr with
    ⟨rfl, -⟩ | ⟨e, he, hfl, sl, r', hs, hc, t, ho, -, hd⟩
  · exact h
  simp only [he, Option.any_some, hfl, and_true] at hf
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 p sl hs
  have hfp := hf p
  rw [ite_eq_left rfl] at hfp
  have hown : sl.owner?.isSome = true := h2.resolve_right (by omega)
  obtain ⟨hle, rfl⟩ := credit_ordinary_ok.1 hc
  have ht : TableExact s.slots s'.filledIn t.objects := by
    rw [ho]
    refine h.setSlot (fun q hq => by simpa [hq] using hf q)
      ⟨?_, .inl hown, fun _ => ?_, fun _ => h4 hown⟩
    · rw [quota_get_set_self]
      change ((sl.record.get .capabilitySlots).ordinary - 1).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hle), h1, UInt64.toNat_one]
      omega
    · rw [quota_get_set_self]; exact h3 hown
  unfold StateExact
  rw [hm]
  rcases CapReachableLemmas.dropCount_cases hd with e | ⟨sk, x, n, -, hrel⟩
  · rw [e]; exact ht
  · refine release_exact (s := t.setCount _ _ _) ?_ ht hrel
    exact congrArg (·.caps.record.capabilitySlots.toNat) ho |>.trans (by rw [setSlot_caps])

private theorem removes_exact (h : TeardownLemmas.Removes s s') :
    s.WellFormed → StateExact s → StateExact s' := by
  induction h with
  | refl => exact fun _ h => h
  | remove p i h1 _ ih =>
    exact fun hw h => ih (RemoveHoldsLemmas.remove_wellFormed hw h1) (remove_exact hw h h1)
  | clear r _ ih =>
    intro hw h
    obtain ⟨h1, -, h2⟩ := TeardownLemmas.clear_facts r hw
    exact ih h1 (h.congr (CapTableLemmas.update_objects _ r _) (funext h2))

private theorem deletes_exact (h : CommitLemmas.Deletes s s') (hx : StateExact s) :
    StateExact s' := by
  rcases h with ⟨h1, -, h2⟩ | ⟨t, p, i, hw, h1, -, h2, -, hr⟩
  · exact hx.congr h1 h2
  · exact remove_exact hw (hx.congr h1 h2) hr

end Entries

/-! ## The transitions -/

variable {c c' : Composed}

private theorem entry_exact {a : Krepi.Spec.Capabilities.Action} (hc : c.WellFormed) (hh : c.Holds)
    (h : StateExact c.state) (he : c.entry a = .ok c') : StateExact c'.state := by
  have w := hc.1
  have k := hh.1
  cases a <;> simp only [Composed.entry] at he
  case kernel => cases he; exact h
  all_goals
    obtain ⟨ha, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok he
    change StateExact s'
  case close =>
    obtain ⟨_, _, -, h2⟩ := CloseLemmas.close_ok hs
    exact remove_exact w h h2
  all_goals obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
  case install =>
    have hp := ha _ List.mem_cons_self
    exact fill_exact h hp (InstallLemmas.installCall_objects hi).1
      (InstallLemmas.installCall_filledIn w k hp hi)
  case derive =>
    have hp := ha _ List.mem_cons_self
    exact fill_exact h hp (DeriveLemmas.deriveCall_objects hi).1
      (DeriveLemmas.deriveCall_filledIn w k hp hi)
  case copy =>
    have hp := ha _ List.mem_cons_self
    exact fill_exact h hp (DeriveLemmas.copyCall_objects hi).1
      (DeriveLemmas.copyCall_filledIn w k hp hi)
  case reserve =>
    have hp := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact fill_exact h hp (ReserveLemmas.reserveCall_objects hi).1
      (ReserveLemmas.reserveCall_filledIn w k hp hi)
  case revoke =>
    obtain ⟨_, n, _, _, h1, h2, -, h3⟩ := RevokeLemmas.revokeCall_objects hi
    exact (removes_exact (TeardownLemmas.removeLeaves_removes n h1) w h).congr h2 h3
  case commit => exact deletes_exact (CommitLemmas.commitCall_objects w hi) h
  case abort => exact deletes_exact (CommitLemmas.abortCall_objects w hi) h
  case teardownStep => exact removes_exact (TeardownLemmas.teardownStepCall_objects hi) w h

private theorem kernel_exact {a : Krepi.Spec.Objects.Action} (hn : creates (.kernel a) = false)
    (h : StateExact c.state) (he : c.apply (.kernel a) = some (.ok c')) :
    StateExact c'.state := by
  obtain ⟨ha, k, hk, rfl⟩ := ComposedKernelLemmas.apply_kernel_ok he
  have hcaps : k.table.caps = c.kernel.table.caps := (ComposedKernelLemmas.kernel_kstep ha hk).1.1
  have ht : TableExact c.state.slots c.state.filledIn k.table := by
    cases a with
    | bootRoot => cases hn
    | create => cases hn
    | spawn => cases hn
    | releaseObject r sk cls holder armed =>
      cases holder with
      | none => exact releaseObject_exact rfl h (apply_releaseObject_ok.1 hk).2
      | some _ => cases ha
    | reap => exact reap_exact rfl h (apply_reap_ok.1 hk).2
    | count d i n dir armed =>
      exact count_exact (by rintro rfl; cases ha) h (apply_count_ok.1 hk).2
  have hm : (⟨k, c.tables, State.clearReleased ⟨k.table, c.tables, c.counts⟩⟩ :
      Composed).state.slots = c.state.slots :=
    congrArg (·.record.capabilitySlots.toNat) hcaps
  unfold StateExact
  rw [hm]
  exact ht

/-- **Every other transition of the layer keeps its four invariants.** -/
theorem other_holds (h : Holds c) (hs : StepBy .other c c') : Holds c' := by
  obtain ⟨a, ht, ha⟩ := hs
  cases a <;> cases ht
  rename_i a
  simp only [apply] at ha
  split at ha
  · cases ha
  rename_i hn
  have hk := ComposedEntryLemmas.apply_keeps h.1.1 h.1.2 ha
  have hx : StateExact c.state := tableExact h.1.1 h.2
  have hx' : StateExact c'.state := by
    cases a with
    | kernel => exact kernel_exact (by simpa using hn) hx ha
    | _ =>
      exact entry_exact h.1.1 h.1.2 hx
        (ComposedEntryLemmas.apply_entry (fun _ h => by cases h) ha).2
  refine ⟨hk, exact_of_table hx' fun p hp hn => ?_⟩
  have hU := hk.2.1.2.2.2.2.2.2.2.2.1 p hp
  change c'.state.objects.slot? .process p = none at hn
  simpa [State.usageOk, hn] using hU

/-! ## The usage of capability slots -/

/-- The ordinary charge of one capability slot to a live process succeeds when a slot of its table
is vacant. -/
theorem charge_covered (h : Holds c) {p : ObjectRef} {sl : Slot} {i : Nat}
    (hr : c.kernel.table.resolve p .process = .ok sl) (ht : c.state.checkTarget p i = .ok ()) :
    ∃ r : QuotaRecord, sl.record.charge .capabilitySlots 1 AllocClass.ordinary = .ok r := by
  have hf : Fits c.state p.slot.toNat 1 := fits_of_vacant h.1.1 h.1.2 h.2 ⟨sl, hr⟩
    (l := [i]) (by simp) (by simpa using ht)
  obtain ⟨sl', r, hs, hc⟩ := hf.charge
  obtain ⟨q, hq, -, hs', -⟩ := resolve_ok hr
  cases hq
  cases hs.symm.trans hs'
  exact ⟨r, hc⟩

/-- A live process whose table holds no filled entry uses no capability slot, in either class. -/
theorem empty_counts (h : Holds c) {p : ObjectRef} {sl : Slot}
    (hr : c.kernel.table.resolve p .process = .ok sl) (hf : c.state.filledIn p.slot.toNat = 0) :
    (sl.record.get .capabilitySlots).ordinary = 0 ∧
      (sl.record.get .capabilitySlots).control = 0 := by
  obtain ⟨q, hq, -, hs, hl⟩ := resolve_ok hr
  cases hq
  obtain ⟨h1, -, -, h2⟩ := (tableExact h.1.1 h.2).2.2 _ _ hs
  exact ⟨UInt64.toNat_inj.1 (h1.trans hf),
    (ordinaryOnly_iff.1 (h2 ((liveAt_iff _ _).1 hl).1)).2.2⟩

/-! ## Reachable states -/

/-- The invariants hold on every reachable state when each of the four transactions keeps them. -/
theorem reachable_holds
    (hb : ∀ c c' : Composed, Holds c → StepBy .bootRoot c c' → Holds c')
    (he : ∀ c c' : Composed, Holds c → StepBy .createEndpoint c c' → Holds c')
    (hn : ∀ c c' : Composed, Holds c → StepBy .createNotification c c' → Holds c')
    (hs : ∀ c c' : Composed, Holds c → StepBy .spawnCommit c c' → Holds c')
    (h : Reachable c) : Holds c := by
  induction h with
  | init ht ht' =>
    exact ⟨InitLemmas.init_firstCapsHold ht ht', InitLemmas.init_slotsExact ht ht',
      InitLemmas.init_slotLimits ht ht', InitLemmas.init_ordinaryOnly ht _⟩
  | @step _ _ tr _ h ih =>
    cases tr with
    | bootRoot => exact hb _ _ ih h
    | createEndpoint => exact he _ _ ih h
    | createNotification => exact hn _ _ ih h
    | spawnCommit => exact hs _ _ ih h
    | other => exact other_holds ih h

end Krepi.Proofs.Creation.OtherLemmas
