module

public import Krepi.SpecProperties.Objects.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.PropertiesLemmas

/-!
# Objects: the copies of a transition and the table

Lemmas that follow the copies of the slots of a write-set buffer, from the
table that a transition of the composed layer stages them from to the table
that its commit writes, for the properties of the specification of the
`objects` component that concern every transition:

- a copy of a slot keeps the current generation of its slot of the table from
  falling, raises it when the slot stops being allocated, and keeps a retired
  slot retired (`TrackSlot`); a buffer tracks a table when it is well-formed
  and each of its copies of a slot does so (`Tracks`);
- `stage` from the empty buffer, `occupy`, `release`, `setRecord` and the
  quota entries on the copies keep a buffer tracking its table
  (`tracks_stageAll`, `tracks_occupy`, `tracks_release`,
  `tracks_withRecord`, `tracks_withRecords`, `tracks_foldlM`);
- every successful transition commits a buffer that tracks the table before
  it (`track_step`);
- the slots of the result of a tracking buffer (`tracks_slot?`), and the
  audit counters of its commit, whose occupied less released slots of each
  pool follow its allocated slots (`track_audit`);
- the properties: generations grow (`track_generationsGrow`) and no failure
  is counted (`track_noFailureCounted`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## A copy of a slot -/

/-- The copy `c` of a slot whose slot in the table is `s`, as the write
entries change it: its current generation is not below that of `s`, above it
when `s` is allocated and `c` is not, and `c` is retired when `s` is. -/
def TrackSlot (s c : Slot) : Prop :=
  s.current ≤ c.current ∧
    (s.owner?.isSome = true → c.owner?.isSome = false → s.current < c.current) ∧
    (s.isRetired = true → c.isRetired = true)

theorem trackSlot_refl (s : Slot) : TrackSlot s s :=
  ⟨Nat.le_refl _, fun h₁ h₂ => by simp [h₁] at h₂, id⟩

theorem track_current_of_owner {c : Slot} (h : c.owner?.isSome = true) :
    c.current = c.generation.toNat := by
  rcases c with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.owner?, Slot.current]

theorem track_current_of_free {c : Slot} (h : c.isFree = true) :
    c.current = c.generation.toNat := by
  rcases c with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.isFree, Slot.current]

theorem trackSlot_record {s c : Slot} (h : TrackSlot s c) (r : QuotaRecord) :
    TrackSlot s { c with record := r } := h

/-- `occupy` allocates a free copy at its generation. -/
theorem trackSlot_occupy {s c : Slot} (h : TrackSlot s c) (hf : c.isFree = true) (o : Owner)
    (rec : QuotaRecord) : TrackSlot s ⟨.allocated o, c.generation, rec⟩ := by
  obtain ⟨h₁, -, h₃⟩ := h
  refine ⟨?_, fun _ h => by simp [Slot.owner?] at h, fun hr => ?_⟩
  · rw [track_current_of_free hf] at h₁
    exact h₁
  · have := h₃ hr
    rcases c with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.isFree, Slot.isRetired]

/-- `release` frees an allocated copy at the next generation or retires it. -/
theorem trackSlot_release {s c c' : Slot} (h : TrackSlot s c) (ho : c.owner?.isSome = true)
    (hc : (c.generation.toNat < GENERATION_MAX ∧ c' = ⟨.free, c.generation + 1, .zero⟩) ∨
      (GENERATION_MAX ≤ c.generation.toNat ∧ c' = ⟨.retired, c.generation, .zero⟩)) :
    TrackSlot s c' := by
  obtain ⟨h₁, -, h₃⟩ := h
  have hlt : c.current < c'.current := by
    rw [track_current_of_owner ho]
    rcases hc with ⟨hg, rfl⟩ | ⟨-, rfl⟩
    · simp only [Slot.current, UInt64.toNat_add, UInt64.toNat_one]
      simp only [GENERATION_MAX] at hg
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · exact UInt64.toNat_lt _
  have hnr : s.isRetired = false := by
    cases hs : s.isRetired
    · rfl
    · have := h₃ hs
      rcases c with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.owner?, Slot.isRetired]
  exact ⟨by omega, fun _ _ => by omega, fun hr => by simp [hnr] at hr⟩

/-! ## Buffers that track the table -/

/-- A well-formed buffer each of whose copies of a slot is a copy of the slot
of the table as `TrackSlot` relates them. -/
def Tracks (t : ObjectTable) (ws : WriteSet) : Prop :=
  ws.WellFormed t ∧
    ∀ p j c, ws.find? (.slot p j) = some (.slot c) → ∃ s, t.slot? p j = some s ∧ TrackSlot s c

theorem tracks_stageAll {t : ObjectTable} {ks : List Key} {ws : WriteSet}
    (h : WriteSet.empty.stageAll t ks = .ok ws) : Tracks t ws := by
  obtain ⟨hw, -, hk, hf⟩ := stageAll_empty h
  refine ⟨hw, fun p j c hc => ?_⟩
  have hm : Key.slot p j ∈ ks := (hk _).1 (find?_isSome_iff.1 (by simp [hc]))
  rw [hf _ hm, Option.some.injEq] at hc
  exact ⟨c, item_slot_iff.1 hc, trackSlot_refl c⟩

theorem tracks_update_slot {t : ObjectTable} {ws : WriteSet} {p : Pool} {j : Nat} {c c' : Slot}
    (htr : Tracks t ws) (hc : ws.find? (.slot p j) = some (.slot c))
    (h : ∀ s, TrackSlot s c → TrackSlot s c') : Tracks t (ws.update (.slot p j) (.slot c')) := by
  have hf : Copy.fits t (.slot p j) (.slot c') = true := by
    simpa [Copy.fits] using fits_of_find? htr.1 hc
  refine ⟨wellFormed_update htr.1 hf, fun q i x hx => ?_⟩
  by_cases hk : Key.slot q i = Key.slot p j
  · rw [hk, find?_update_self _ (find?_isSome_iff.1 (by simp [hc]))] at hx
    simp only [Option.some.injEq, Copy.slot.injEq] at hx
    subst hx
    simp only [Key.slot.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨s, hs, hts⟩ := htr.2 q i c hc
    exact ⟨s, hs, h s hts⟩
  · rw [find?_update_ne _ hk] at hx
    exact htr.2 q i x hx

theorem tracks_update_counts {t : ObjectTable} {ws : WriteSet} (htr : Tracks t ws) (p : Pool)
    (n : Counts) : Tracks t (ws.update (.counts p) (.counts n)) := by
  refine ⟨wellFormed_update htr.1 rfl, fun q i x hx => ?_⟩
  rw [find?_update_ne _ (by simp)] at hx
  exact htr.2 q i x hx

theorem tracks_update_kernel {t : ObjectTable} {ws : WriteSet} (htr : Tracks t ws)
    (r : QuotaRecord) : Tracks t (ws.update .kernel (.record r)) := by
  refine ⟨wellFormed_update htr.1 rfl, fun q i x hx => ?_⟩
  rw [find?_update_ne _ (by simp)] at hx
  exact htr.2 q i x hx

theorem tracks_occupy {t : ObjectTable} {ws ws' : WriteSet} {n : UInt64} {i : UInt32} {o : Owner}
    {r : ObjectRef} (htr : Tracks t ws) (h : t.occupy ws n i o = .ok (ws', r)) : Tracks t ws' := by
  obtain ⟨p, s, c, s', c', -, hs, -, hcopy, rfl⟩ := occupy_ok h
  obtain ⟨-, hf, rfl, -, -⟩ := occupyCopy_ok hcopy
  exact tracks_update_counts
    (tracks_update_slot htr (ws_slot?_eq_some.1 hs) fun _ h => trackSlot_occupy h hf _ _) _ _

theorem tracks_release {t : ObjectTable} {ws ws' : WriteSet} {r : ObjectRef} {k : Kind}
    (htr : Tracks t ws) (h : t.release ws r k = .ok ws') : Tracks t ws' := by
  obtain ⟨p, s, c, s', c', -, -, -, hs, -, hcopy, rfl⟩ := release_ok h
  obtain ⟨hl, -, -, hc⟩ := releaseCopy_ok hcopy
  have ho := ((liveAt_iff _ _).1 hl).1
  have hc' : (s.generation.toNat < GENERATION_MAX ∧ s' = ⟨.free, s.generation + 1, .zero⟩) ∨
      (GENERATION_MAX ≤ s.generation.toNat ∧ s' = ⟨.retired, s.generation, .zero⟩) := by
    rcases hc with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
  exact tracks_update_counts
    (tracks_update_slot htr (ws_slot?_eq_some.1 hs) fun _ h => trackSlot_release h ho hc') _ _

theorem tracks_setRecord {t : ObjectTable} {ws : WriteSet} (htr : Tracks t ws) (k : Key)
    (r : QuotaRecord) : Tracks t (ws.setRecord k r) := by
  unfold WriteSet.setRecord
  split
  · exact tracks_update_kernel htr r
  · rename_i i s₀ h
    exact tracks_update_slot htr h fun _ h => trackSlot_record h r
  · exact htr

theorem tracks_withRecord {t : ObjectTable} {ws ws' : WriteSet} {k : Key}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (htr : Tracks t ws)
    (h : ws.withRecord k f = .ok ws') : Tracks t ws' := by
  obtain ⟨-, r', -, -, rfl⟩ := withRecord_ok h
  exact tracks_setRecord htr k r'

theorem tracks_withRecords {t : ObjectTable} {ws ws' : WriteSet} {k₁ k₂ : Key}
    {f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)}
    (htr : Tracks t ws) (h : ws.withRecords k₁ k₂ f = .ok ws') : Tracks t ws' := by
  obtain ⟨-, -, r₁', r₂', -, -, -, -, rfl⟩ := withRecords_ok h
  exact tracks_setRecord (tracks_setRecord htr k₁ r₁') k₂ r₂'

theorem tracks_foldlM {t : ObjectTable} {k₁ k₂ : Key}
    {f : SplitItem → QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)} :
    ∀ (l : List SplitItem) {ws ws' : WriteSet}, Tracks t ws →
      l.foldlM (fun ws i => ws.withRecords k₁ k₂ (f i)) ws = .ok ws' → Tracks t ws'
  | [], ws, ws', htr, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ htr
  | i :: l, ws, ws', htr, h => by
    rw [List.foldlM_cons, except_bind_ok] at h
    obtain ⟨ws₁, h₁, h⟩ := h
    exact tracks_foldlM l (tracks_withRecords htr h₁) h

/-! ## The transitions -/

/-- What a successful transition writes: the table and the audit counters of
the commit of a buffer that tracks the table before it. -/
def TrackStep (s s' : Kernel) : Prop :=
  ∃ ws, Tracks s.table ws ∧ s'.table = ws.result s.table ∧
    s'.audit = ws.entries.foldl (fun a e => a.count s.table e.1 e.2) s.audit

theorem track_bootRoot {s s' : Kernel} {c l p n : UInt64} {armed : Bool}
    (h : s.bootRoot c l p n armed = .ok s') : TrackStep s s' := by
  simp only [Kernel.bootRoot] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, _⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  refine ⟨ws₆, ?_, rfl, rfl⟩
  exact tracks_withRecord (tracks_withRecord (tracks_withRecord (tracks_withRecord
    (tracks_occupy (tracks_occupy (tracks_stageAll h₀) h₁) h₂) h₃) h₄) h₅) h₆

theorem track_create {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {armed : Bool} (h : s.create r k cls armed = .ok s') : TrackStep s s' := by
  simp only [Kernel.create] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  case' isTrue => rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  all_goals
    rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h; subst h
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    exact ⟨ws₃, tracks_withRecord (tracks_withRecord
      (tracks_occupy (tracks_stageAll h₀) h₁) h₂) h₃, rfl, rfl⟩

theorem track_spawn {s s' : Kernel} {r : ObjectRef} {sh : Limits} {p n : UInt64} {armed : Bool}
    (h : s.spawn r sh p n armed = .ok s') : TrackStep s s' := by
  simp only [Kernel.spawn] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, _⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₇, h₇, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  refine ⟨ws₇, ?_, rfl, rfl⟩
  exact tracks_withRecord (tracks_withRecord (tracks_foldlM _ (tracks_withRecord
    (tracks_withRecord (tracks_occupy (tracks_occupy (tracks_stageAll h₀) h₁) h₂) h₃) h₄) h₅)
      h₆) h₇

theorem track_releaseObject {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {armed : Bool} (h : s.releaseObject r k cls holder armed = .ok s') :
    TrackStep s s' := by
  simp only [Kernel.releaseObject] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  rotate_left
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [pure_bind] at h
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h; subst h
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    exact ⟨ws₂, tracks_withRecord (tracks_release (tracks_stageAll h₀) h₁) h₂, rfl, rfl⟩
  · rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    simp only [pure_bind] at h
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h; subst h
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    exact ⟨ws₃, tracks_withRecord (tracks_withRecord (tracks_release (tracks_stageAll h₀) h₁)
      h₂) h₃, rfl, rfl⟩

theorem track_reap {s s' : Kernel} {r th : ObjectRef} {cls : AllocClass} {armed : Bool}
    (h : s.reap r th cls armed = .ok s') : TrackStep s s' := by
  simp only [Kernel.reap] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  rotate_left
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  obtain ⟨-, rfl⟩ := commitWith_ok h
  exact ⟨ws₄, tracks_withRecord (tracks_release (tracks_release
    (tracks_withRecords (tracks_stageAll h₀) h₁) h₂) h₃) h₄, rfl, rfl⟩

theorem track_count {s s' : Kernel} {d : ObjectRef} {i : CountedItem} {n : UInt64}
    {dir : Direction} {armed : Bool} (h : s.count d i n dir armed = .ok s') : TrackStep s s' := by
  simp only [Kernel.count] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  exact ⟨ws₁, tracks_withRecord (tracks_stageAll h₀) h₁, by cases dir <;> rfl,
    by cases dir <;> rfl⟩

/-- Every successful transition commits a buffer that tracks the table
before it. -/
theorem track_step {s s' : Kernel} {a : Action} (h : s.apply a = some (.ok s')) :
    TrackStep s s' := by
  cases a with
  | bootRoot c l p n armed => exact track_bootRoot (apply_bootRoot_ok.1 h).2
  | create r k cls armed => exact track_create (apply_create_ok.1 h).2
  | spawn r sh p n armed => exact track_spawn (apply_spawn_ok.1 h).2
  | releaseObject r k cls holder armed => exact track_releaseObject (apply_releaseObject_ok.1 h).2
  | reap r th cls armed => exact track_reap (apply_reap_ok.1 h).2
  | count d i n dir armed => exact track_count (apply_count_ok.1 h).2

/-! ## The result of a tracking buffer -/

theorem track_item_none {t : ObjectTable} {p : Pool} {j : Nat} :
    t.item (.slot p j) = .none ↔ t.slot? p j = none := by
  simp only [ObjectTable.item]
  split <;> simp_all

/-- Each slot of the result of a tracking buffer: none where the table has
none, otherwise a copy of the slot of the table. -/
theorem tracks_slot? {t : ObjectTable} {ws : WriteSet} (htr : Tracks t ws) (p : Pool) (j : Nat) :
    (t.slot? p j = none ∧ (ws.result t).slot? p j = none) ∨
      ∃ s c, t.slot? p j = some s ∧ (ws.result t).slot? p j = some c ∧ TrackSlot s c := by
  cases hf : ws.find? (.slot p j) with
  | none =>
    have he := props_slot?_of_item (item_result_of_not_mem (t := t) (find?_eq_none_iff.1 hf))
    rw [he]
    cases hs : t.slot? p j with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some s => exact Or.inr ⟨s, s, rfl, rfl, trackSlot_refl s⟩
  | some x =>
    have hr := item_result htr.1 hf
    have hfit := fits_of_find? htr.1 hf
    rcases x with c | _ | _ | _
    · obtain ⟨s, hs, hts⟩ := htr.2 p j c hf
      exact Or.inr ⟨s, c, hs, item_slot_iff.1 hr, hts⟩
    · simp [Copy.fits] at hfit
    · simp [Copy.fits] at hfit
    · simp only [Copy.fits, Option.isNone_iff_eq_none] at hfit
      exact Or.inl ⟨hfit, track_item_none.1 hr⟩

/-- The pools of the result of a buffer are those of the table. -/
theorem track_result_poolOf? (ws : WriteSet) (t : ObjectTable) (n : UInt64) :
    (ws.result t).poolOf? n = t.poolOf? n := by
  obtain ⟨-, hf⟩ := props_result_caps ws t
  simp only [ObjectTable.poolOf?, ObjectTable.numberNat, hf]

/-! ## Generations grow -/

theorem track_generationsGrow : GenerationsGrow := by
  intro s s' hs ⟨a, ha⟩ p _ j
  obtain ⟨ws, htr, htab, -⟩ := track_step ha
  rw [htab]
  rcases tracks_slot? htr p j with ⟨h₁, h₂⟩ | ⟨x, c, h₁, h₂, hx⟩
  · refine ⟨by simp [ObjectTable.currentAt, h₁, h₂], by simp [ObjectTable.allocatedAt, h₁], ?_⟩
    intro r _ _ hg
    simp [ObjectTable.currentAt, h₁] at hg
  · obtain ⟨hle, hlt, -⟩ := hx
    simp only [ObjectTable.currentAt, ObjectTable.allocatedAt, h₁, h₂, Option.elim_some,
      Option.any_some]
    refine ⟨hle, hlt, fun r hr hj hg => ?_⟩
    simp only [ObjectTable.live, track_result_poolOf?, hr, wf_poolOf?_number hs.1, hj, h₂]
    cases ho : c.owner?.isSome
    · simp [Slot.liveAt, ho]
    · have hc := track_current_of_owner ho
      have hne : c.generation ≠ r.generation := by
        intro e
        rw [e] at hc
        omega
      simp [Slot.liveAt, hne]

/-! ## No failure is counted -/

/-- The audit counts of a pool follow its allocated slots: the occupied are
the released and the allocated slots, modulo $2^{64}$. -/
def TrackAudit (t : ObjectTable) (a : Audit) (p : Pool) : Prop :=
  (a.get p).occupied = (a.get p).released + UInt64.ofNat (t.allocatedIn p)

theorem track_allocatedIn_setSlot_ne (t : ObjectTable) {p q : Pool} (i : Nat) (s : Slot)
    (h : q ≠ p) : (t.setSlot q i s).allocatedIn p = t.allocatedIn p := by
  unfold ObjectTable.allocatedIn
  rw [slots_setSlot, ite_eq_right (fun e => h e.1.symm)]

theorem track_allocatedIn_setCounts (t : ObjectTable) (p q : Pool) (n : Counts) :
    (t.setCounts q n).allocatedIn p = t.allocatedIn p := by
  simp [ObjectTable.allocatedIn]

theorem track_succ {O R : UInt64} {A : Nat} (h : O = R + UInt64.ofNat A) :
    O + 1 = R + UInt64.ofNat (A + 1) := by
  rw [UInt64.ofNat_add, ← UInt64.add_assoc, ← h]
  rfl

theorem track_pred {O R : UInt64} {A : Nat} (hA : 1 ≤ A) (h : O = R + UInt64.ofNat A) :
    O = R + 1 + UInt64.ofNat (A - 1) := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  rw [h, Nat.add_sub_cancel, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat B)]
  rfl

/-- One write-back of a copy of a slot over a slot `s` of the running table,
counted against the same slot of the committed table. -/
theorem track_audit_slot {t : ObjectTable} {a : Audit} {p q : Pool} {j : Nat} {s c : Slot}
    (hs : t.slot? q j = some s) (hr : s.isRetired = true → c.isRetired = true)
    (h : TrackAudit t a p) :
    TrackAudit (t.setSlot q j c)
      (if s.isFree && c.owner?.isSome then a.set q { a.get q with occupied := (a.get q).occupied + 1 }
        else if s.owner?.isSome && c.owner?.isNone then
          a.set q { a.get q with released := (a.get q).released + 1 }
        else a) p := by
  unfold TrackAudit at h ⊢
  by_cases hq : q = p
  · subst hq
    rw [allocatedIn_setSlot hs]
    have hle := allocatedIn_le_of_slot? hs
    rcases s with ⟨_ | _ | _, gs, rs⟩ <;> rcases c with ⟨_ | _ | _, gc, rc⟩ <;>
      simp only [Slot.isFree, Slot.owner?, Slot.isRetired, Option.isSome_some, Option.isSome_none,
        Option.isNone_some, Option.isNone_none, Bool.and_true, Bool.and_false, ite_true, ite_false,
        Bool.false_eq_true, perPool_get_set_self,
        Nat.sub_zero, Nat.add_zero] at hr hle ⊢ <;>
      first
        | exact h
        | exact (hr trivial).elim
        | exact track_succ h
        | exact track_pred (hle trivial) h
        | (rw [Nat.sub_add_cancel (hle trivial)]; exact h)
  · rw [track_allocatedIn_setSlot_ne t j c hq]
    split
    · rw [perPool_get_set_ne _ _ (Ne.symm hq)]; exact h
    · split
      · rw [perPool_get_set_ne _ _ (Ne.symm hq)]; exact h
      · exact h

theorem track_audit_list (t₀ : ObjectTable) (p : Pool) :
    ∀ (l : List (Key × Copy)) (t : ObjectTable) (a : Audit), (l.map (·.1)).Nodup →
      (∀ e ∈ l, Copy.fits t₀ e.1 e.2 = true) →
      (∀ q j c s, (Key.slot q j, Copy.slot c) ∈ l → t₀.slot? q j = some s →
        s.isRetired = true → c.isRetired = true) →
      (∀ e ∈ l, t.item e.1 = t₀.item e.1) → TrackAudit t a p →
      TrackAudit (l.foldl (fun t' e => t'.writeBack e.1 e.2) t)
        (l.foldl (fun a' e => a'.count t₀ e.1 e.2) a) p
  | [], _, _, _, _, _, _, h => h
  | e :: l, t, a, hn, hf, hr, hi, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons, List.foldl_cons]
    refine track_audit_list t₀ p l _ _ hn.2 (fun e' he' => hf e' (List.mem_cons_of_mem _ he'))
      (fun q j c s he' => hr q j c s (List.mem_cons_of_mem _ he')) (fun e' he' => ?_) ?_
    · have hk : e'.1 ≠ e.1 := fun h' => hn.1 (h' ▸ List.mem_map.2 ⟨e', he', rfl⟩)
      rw [item_writeBack_ne _ _ hk]
      exact hi e' (List.mem_cons_of_mem _ he')
    · have hfe := hf e List.mem_cons_self
      have hie := hi e List.mem_cons_self
      rcases e with ⟨⟨q, j⟩ | q | _ | _, c | n | r | _⟩ <;>
        simp only [Copy.fits, Bool.false_eq_true] at hfe <;>
        simp only [ObjectTable.writeBack, Audit.count]
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hfe
        have hs' : t.slot? q j = some s := by rw [props_slot?_of_item hie, hs]
        rw [hs]
        exact track_audit_slot hs' (hr q j c s List.mem_cons_self hs) h
      all_goals first
        | exact h
        | (unfold TrackAudit at h ⊢; rw [track_allocatedIn_setCounts]; exact h)

/-- The audit counters of the commit of a tracking buffer follow the allocated
slots of its result. -/
theorem track_audit {t : ObjectTable} {ws : WriteSet} {a : Audit} {p : Pool} (htr : Tracks t ws)
    (h : TrackAudit t a p) :
    TrackAudit (ws.result t) (ws.entries.foldl (fun a' e => a'.count t e.1 e.2) a) p := by
  refine track_audit_list t p ws.entries t a htr.1.2.1 htr.1.2.2 (fun q j c s he hs hret => ?_)
    (fun _ _ => rfl) h
  obtain ⟨s', hs', hts⟩ := htr.2 q j c (find?_of_mem htr.1.2.1 he)
  rw [hs] at hs'
  cases hs'
  exact hts.2.2 hret

theorem track_noFailureCounted : NoFailureCounted := by
  intro s hr
  induction hr with
  | @init _ _ _ t h =>
    intro p _ hp
    have h0 : (Kernel.init t).table.allocatedIn p = 0 := by
      simp only [Kernel.init, allocatedIn_eq_length, new_ownersIn h, hp, ite_false,
        List.length_nil]
    have ha : (Kernel.init t).audit = Audit.zero := rfl
    rw [h0, ha]
    cases p <;> decide
  | step _ hstep ih =>
    intro p hp hd
    obtain ⟨a, ha⟩ := hstep
    obtain ⟨ws, htr, htab, haud⟩ := track_step ha
    have h₁ : TrackAudit _ _ p := UInt64.sub_eq_iff_eq_add.1 (ih p hp hd) |>.trans
      (UInt64.add_comm _ _)
    have h₂ := track_audit htr h₁
    rw [← htab, ← haud] at h₂
    unfold TrackAudit at h₂
    rw [UInt64.sub_eq_iff_eq_add, h₂, UInt64.add_comm]

end Krepi.Proofs.Objects
