module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas

/-!
# Objects: lemmas about write sets

Lemmas about the write-set buffers of the specification of the `objects`
component, for general buffers and tables:

- tables equal field by field (`table_ext`), and the commutation of the
  write-backs of different keys (`writeBack_comm`), a second write-back of
  one key (`writeBack_writeBack`), the item of a table after a write-back
  (`item_writeBack_self`, `item_writeBack_ne`) and the write-back of the
  item of the table itself (`writeBack_item`);
- the copies of a buffer: `find?` after `update` (`find?_update_self`,
  `find?_update_ne`), `slot?`, `counts?` and `record?` of a buffer through
  `find?`, `setRecord` as an `update` (`setRecord_kernel`,
  `setRecord_process`);
- `WriteSet.result`, the table that the copies give: the result of a buffer
  staged from the table is the table (`result_of_staged`), an `update`
  writes its copy back last (`result_update`), and the item of a key of the
  buffer in the result is its copy (`item_result`);
- what each entry on the copies gives when it succeeds, with the buffer
  well-formed and its copies fitting afterwards: `stage_ok`, `stageAll_ok`,
  `stageAll_empty`, `occupyCopy_ok`, `occupy_result`, `releaseCopy_ok`,
  `release_result`, `withRecord_ok`, `withRecords_ok`, `commit_ok`, with
  `stage_wellFormed`, `stage_fits`, `occupy_wellFormed`, `occupy_fits`,
  `release_wellFormed`, `release_fits`, `setRecord_wellFormed` and
  `setRecord_fits`; the empty buffer (`empty_wellFormed`, `empty_fits`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## Tables field by field -/

theorem poolState_ext {q₁ q₂ : PoolState} (hs : q₁.slots = q₂.slots) (hn : q₁.counts = q₂.counts) :
    q₁ = q₂ := by
  cases q₁; cases q₂; simp_all

theorem perPool_ext {α : Type} {v w : PerPool α} (h : ∀ p, v.get p = w.get p) : v = w := by
  have h1 := h .process; have h2 := h .thread; have h3 := h .endpoint
  have h4 := h .notification; have h5 := h .deviceDirectory; have h6 := h .deviceGrant
  cases v; cases w
  simp_all [PerPool.get]

theorem table_ext {t₁ t₂ : ObjectTable} (hc : t₁.caps = t₂.caps) (hf : t₁.first = t₂.first)
    (hk : t₁.kernel = t₂.kernel) (hs : ∀ p, (t₁.pools.get p).slots = (t₂.pools.get p).slots)
    (hn : ∀ p, t₁.counts p = t₂.counts p) : t₁ = t₂ := by
  have hp : t₁.pools = t₂.pools := perPool_ext fun p => poolState_ext (hs p) (hn p)
  cases t₁; cases t₂
  simp_all

theorem setSlot_comm (t : ObjectTable) {p q : Pool} {i j : Nat} (s s' : Slot) (h : p ≠ q ∨ i ≠ j) :
    (t.setSlot p i s).setSlot q j s' = (t.setSlot q j s').setSlot p i s := by
  refine table_ext (by simp) (by simp) (by simp) (fun r => ?_) (fun r => by simp)
  simp only [slots_setSlot, capacity_setSlot]
  by_cases hr : r = p
  · subst hr
    by_cases hq : r = q
    · subst hq
      have hij : i ≠ j := by simpa using h
      by_cases hi : i < t.capacity r <;> by_cases hj : j < t.capacity r <;>
        simp [hi, hj, List.set_comm _ _ hij]
    · simp [hq]
  · by_cases hq : r = q
    · subst hq; simp [hr]
    · simp [hr, hq]

theorem setSlot_setCounts_comm (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (q : Pool)
    (n : Counts) : (t.setSlot p i s).setCounts q n = (t.setCounts q n).setSlot p i s :=
  table_ext (by simp) (by simp) (by simp) (fun r => by simp [slots_setSlot])
    (fun r => by simp [counts_setCounts])

theorem setSlot_setKernel_comm (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) (r : QuotaRecord) :
    ({ t.setSlot p i s with kernel := r } : ObjectTable) =
      ({ t with kernel := r } : ObjectTable).setSlot p i s := by
  by_cases hi : i < t.capacity p
  · rw [setSlot_of_lt s hi, setSlot_of_lt (t := { t with kernel := r }) s hi]
  · rw [setSlot_of_not_lt s hi, setSlot_of_not_lt (t := { t with kernel := r }) s hi]

theorem setCounts_comm (t : ObjectTable) {p q : Pool} (n m : Counts) (h : p ≠ q) :
    (t.setCounts p n).setCounts q m = (t.setCounts q m).setCounts p n := by
  refine table_ext (by simp) (by simp) (by simp) (fun r => by simp) (fun r => ?_)
  simp only [counts_setCounts]
  by_cases hr : r = q
  · subst hr; simp [Ne.symm h]
  · simp [hr]

theorem setCounts_setKernel_comm (t : ObjectTable) (p : Pool) (n : Counts) (r : QuotaRecord) :
    ({ t.setCounts p n with kernel := r } : ObjectTable) =
      ({ t with kernel := r } : ObjectTable).setCounts p n := rfl

/-! ## Write-backs -/

theorem writeBack_setSlot_comm (t : ObjectTable) (p : Pool) (i : Nat) (s : Slot) {k : Key}
    (c : Copy) (h : k ≠ .slot p i) :
    (t.setSlot p i s).writeBack k c = (t.writeBack k c).setSlot p i s := by
  rcases k with ⟨q, j⟩ | q | _ | _ <;> rcases c with x | n | r | _ <;>
    simp only [ObjectTable.writeBack]
  · exact setSlot_comm t s x (by
      by_cases hq : p = q
      · subst hq; exact Or.inr (fun e => h (by rw [e]))
      · exact Or.inl hq)
  · exact setSlot_setCounts_comm t p i s q n
  · exact setSlot_setKernel_comm t p i s r

theorem writeBack_setCounts_comm (t : ObjectTable) (p : Pool) (n : Counts) {k : Key} (c : Copy)
    (h : k ≠ .counts p) : (t.setCounts p n).writeBack k c = (t.writeBack k c).setCounts p n := by
  rcases k with ⟨q, j⟩ | q | _ | _ <;> rcases c with x | m | r | _ <;>
    simp only [ObjectTable.writeBack]
  · exact (setSlot_setCounts_comm t q j x p n).symm
  · exact setCounts_comm t n m (fun e => h (by rw [e]))
  · exact setCounts_setKernel_comm t p n r

theorem writeBack_setKernel_comm (t : ObjectTable) (r : QuotaRecord) {k : Key} (c : Copy)
    (h : k ≠ .kernel) :
    ({ t with kernel := r } : ObjectTable).writeBack k c = { t.writeBack k c with kernel := r } := by
  rcases k with ⟨q, j⟩ | q | _ | _ <;> rcases c with x | m | r' | _ <;>
    simp only [ObjectTable.writeBack]
  · exact (setSlot_setKernel_comm t q j x r).symm
  · exact (setCounts_setKernel_comm t q m r).symm
  · exact absurd rfl h

/-- The write-backs of different keys commute. -/
theorem writeBack_comm (t : ObjectTable) {k₁ k₂ : Key} (c₁ c₂ : Copy) (h : k₁ ≠ k₂) :
    (t.writeBack k₁ c₁).writeBack k₂ c₂ = (t.writeBack k₂ c₂).writeBack k₁ c₁ := by
  rcases k₁ with ⟨p, i⟩ | p | _ | _ <;> rcases c₁ with x | n | r | _ <;>
    simp only [ObjectTable.writeBack]
  · exact writeBack_setSlot_comm t p i x c₂ (Ne.symm h)
  · exact writeBack_setCounts_comm t p n c₂ (Ne.symm h)
  · exact writeBack_setKernel_comm t r c₂ (Ne.symm h)

theorem slot?_isSome_writeBack (t : ObjectTable) (k : Key) (c : Copy) (q : Pool) (j : Nat) :
    ((t.writeBack k c).slot? q j).isSome = (t.slot? q j).isSome := by
  rcases k with ⟨p, i⟩ | p | _ | _ <;> rcases c with x | n | r | _ <;>
    simp only [ObjectTable.writeBack]
  · rw [slot?_setSlot]
    split
    · rename_i h; obtain ⟨rfl, rfl, h⟩ := h; simp [h]
    · rfl
  · simp
  · rfl

theorem fits_writeBack (t : ObjectTable) (k' : Key) (c' : Copy) (k : Key) (c : Copy) :
    Copy.fits (t.writeBack k' c') k c = Copy.fits t k c := by
  have h := slot?_isSome_writeBack t k' c'
  have hn : ∀ q j, ((t.writeBack k' c').slot? q j).isNone = (t.slot? q j).isNone := by
    intro q j
    have := h q j
    revert this
    cases (t.writeBack k' c').slot? q j <;> cases t.slot? q j <;> simp
  rcases k with ⟨q, j⟩ | q | _ | _ <;> rcases c with x | n | r | _ <;> simp only [Copy.fits, h, hn]

theorem writeBack_writeBack {t : ObjectTable} {k : Key} {c₁ c₂ : Copy}
    (h₁ : Copy.fits t k c₁ = true) (h₂ : Copy.fits t k c₂ = true) :
    (t.writeBack k c₁).writeBack k c₂ = t.writeBack k c₂ := by
  rcases k with ⟨p, i⟩ | p | _ | _ <;> rcases c₁ with x | n | r | _ <;>
    rcases c₂ with y | m | r' | _ <;>
    simp_all [ObjectTable.writeBack, Copy.fits, setSlot_setSlot, Option.isSome_iff_ne_none]

theorem item_slot_iff {t : ObjectTable} {p : Pool} {i : Nat} {s : Slot} :
    t.item (.slot p i) = .slot s ↔ t.slot? p i = some s := by
  simp only [ObjectTable.item]
  split <;> simp_all

theorem fits_item (t : ObjectTable) (k : Key) : Copy.fits t k (t.item k) = true := by
  rcases k with ⟨p, i⟩ | p | _ | _
  · cases h : t.slot? p i <;> simp [ObjectTable.item, Copy.fits, h]
  all_goals rfl

theorem writeBack_item (t : ObjectTable) (k : Key) : t.writeBack k (t.item k) = t := by
  rcases k with ⟨p, i⟩ | p | _ | _
  · simp only [ObjectTable.item]
    split
    · rename_i s h; simp only [ObjectTable.writeBack]; exact setSlot_of_slot? h
    · simp only [ObjectTable.writeBack]
  · simp [ObjectTable.item, ObjectTable.writeBack]
  · rfl
  · rfl

theorem item_writeBack_ne (t : ObjectTable) {k k' : Key} (c : Copy) (h : k ≠ k') :
    (t.writeBack k' c).item k = t.item k := by
  rcases k' with ⟨p, i⟩ | p | _ | _ <;> rcases c with x | n | r | _ <;>
    simp only [ObjectTable.writeBack]
  · rcases k with ⟨q, j⟩ | q | _ | _ <;> simp only [ObjectTable.item]
    · rw [slot?_setSlot_ne x (by
        by_cases hq : q = p
        · subst hq; exact Or.inr (fun e => h (by rw [e]))
        · exact Or.inl hq)]
    · simp
    · simp
  · rcases k with ⟨q, j⟩ | q | _ | _ <;> simp only [ObjectTable.item]
    · simp
    · rw [counts_setCounts, ite_eq_right (fun e => h (by rw [e]))]
    · simp
  · rcases k with ⟨q, j⟩ | q | _ | _ <;> simp only [ObjectTable.item]
    · rfl
    · rfl
    · exact absurd rfl h

theorem item_writeBack_self {t : ObjectTable} {k : Key} {c : Copy} (h : Copy.fits t k c = true) :
    (t.writeBack k c).item k = c := by
  rcases k with ⟨p, i⟩ | p | _ | _ <;> rcases c with x | n | r | _ <;>
    simp_all [Copy.fits, ObjectTable.writeBack, ObjectTable.item, slot?_setSlot,
      Option.isNone_iff_eq_none]

/-! ## Copies of a buffer -/

theorem find?_cons (e : Key × Copy) (l : List (Key × Copy)) (k : Key) :
    (⟨e :: l⟩ : WriteSet).find? k = if e.1 = k then some e.2 else (⟨l⟩ : WriteSet).find? k := by
  show ((e :: l).find? (·.1 == k)).map (·.2) = _
  by_cases h : e.1 = k
  · rw [ite_eq_left h]
    have : (e.1 == k) = true := by simp [h]
    simp [this]
  · rw [ite_eq_right h]
    have : (e.1 == k) = false := by simp [h]
    simp only [List.find?_cons, this]
    rfl

theorem find?_mem {ws : WriteSet} {k : Key} {c : Copy} (h : ws.find? k = some c) :
    (k, c) ∈ ws.entries := by
  simp only [WriteSet.find?, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hk : e.1 = k := by simpa using List.find?_some he
  rw [← hk]
  exact List.mem_of_find?_eq_some he

theorem find?_eq_none_iff {ws : WriteSet} {k : Key} : ws.find? k = none ↔ k ∉ ws.keys := by
  simp only [WriteSet.find?, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq, WriteSet.keys,
    List.mem_map, not_exists, not_and]

theorem find?_isSome_iff {ws : WriteSet} {k : Key} : (ws.find? k).isSome = true ↔ k ∈ ws.keys := by
  rw [Option.isSome_iff_ne_none, Ne, find?_eq_none_iff, Decidable.not_not]

theorem find?_of_mem {ws : WriteSet} {k : Key} {c : Copy} (hn : ws.keys.Nodup)
    (h : (k, c) ∈ ws.entries) : ws.find? k = some c := by
  rcases ws with ⟨l⟩
  induction l with
  | nil => simp at h
  | cons e l ih =>
    simp only [WriteSet.keys, List.map_cons, List.nodup_cons] at hn
    rw [find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hk : e.1 ≠ k := fun e' => hn.1 (by rw [e']; exact List.mem_map.2 ⟨_, h, rfl⟩)
      rw [ite_eq_right hk]
      exact ih hn.2 h

theorem fits_of_find? {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) {k : Key} {c : Copy}
    (h : ws.find? k = some c) : Copy.fits t k c = true :=
  hw.2.2 (k, c) (find?_mem h)

@[simp] theorem keys_update (ws : WriteSet) (k : Key) (c : Copy) : (ws.update k c).keys = ws.keys := by
  simp only [WriteSet.keys, WriteSet.update, List.map_map]
  apply List.map_congr_left
  intro e _
  by_cases h : e.1 = k <;> simp [h]

@[simp] theorem length_update (ws : WriteSet) (k : Key) (c : Copy) :
    (ws.update k c).entries.length = ws.entries.length := by
  simp [WriteSet.update]

theorem find?_update_self {ws : WriteSet} {k : Key} (c : Copy) (h : k ∈ ws.keys) :
    (ws.update k c).find? k = some c := by
  rcases ws with ⟨l⟩
  induction l with
  | nil => simp [WriteSet.keys] at h
  | cons e l ih =>
    have hu : (⟨e :: l⟩ : WriteSet).update k c =
        ⟨(if e.1 == k then (k, c) else e) :: ((⟨l⟩ : WriteSet).update k c).entries⟩ := rfl
    rw [hu, find?_cons]
    by_cases he : e.1 = k
    · simp [he]
    · simp only [he, beq_iff_eq, ite_false]
      simp only [WriteSet.keys, List.map_cons, List.mem_cons] at h
      exact ih (h.resolve_left (Ne.symm he))

theorem find?_update_ne {ws : WriteSet} {k k' : Key} (c : Copy) (h : k' ≠ k) :
    (ws.update k c).find? k' = ws.find? k' := by
  rcases ws with ⟨l⟩
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hu : (⟨e :: l⟩ : WriteSet).update k c =
        ⟨(if e.1 == k then (k, c) else e) :: ((⟨l⟩ : WriteSet).update k c).entries⟩ := rfl
    rw [hu, find?_cons, find?_cons]
    by_cases he : e.1 = k
    · subst he; simp [Ne.symm h, ih]
    · simp [he, ih]

theorem wellFormed_update {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) {k : Key}
    {c : Copy} (hc : Copy.fits t k c = true) : (ws.update k c).WellFormed t := by
  refine ⟨by simpa using hw.1, by simpa using hw.2.1, ?_⟩
  intro e he
  simp only [WriteSet.update, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  by_cases h : e₀.1 = k
  · simp [h, hc]
  · simp only [h, beq_iff_eq, ite_false]
    exact hw.2.2 e₀ he₀

theorem ws_slot?_eq_some {ws : WriteSet} {p : Pool} {i : Nat} {s : Slot} :
    ws.slot? p i = some s ↔ ws.find? (.slot p i) = some (.slot s) := by
  simp only [WriteSet.slot?]
  split <;> simp_all

theorem ws_counts?_eq_some {ws : WriteSet} {p : Pool} {c : Counts} :
    ws.counts? p = some c ↔ ws.find? (.counts p) = some (.counts c) := by
  simp only [WriteSet.counts?]
  split <;> simp_all

theorem ws_record?_eq_some {ws : WriteSet} {k : Key} {r : QuotaRecord} :
    ws.record? k = some r ↔
      (k = .kernel ∧ ws.find? .kernel = some (.record r)) ∨
        ∃ i s, k = .slot .process i ∧ ws.find? k = some (.slot s) ∧ s.record = r := by
  unfold WriteSet.record?
  split <;> simp_all

theorem setRecord_kernel {ws : WriteSet} {r₀ : QuotaRecord} (h : ws.find? .kernel = some (.record r₀))
    (r : QuotaRecord) : ws.setRecord .kernel r = ws.update .kernel (.record r) := by
  simp [WriteSet.setRecord, h]

theorem setRecord_process {ws : WriteSet} {i : Nat} {s : Slot}
    (h : ws.find? (.slot .process i) = some (.slot s)) (r : QuotaRecord) :
    ws.setRecord (.slot .process i) r = ws.update (.slot .process i) (.slot { s with record := r }) := by
  simp [WriteSet.setRecord, h]

theorem setRecord_of_none {ws : WriteSet} {k : Key} (h : ws.record? k = none) (r : QuotaRecord) :
    ws.setRecord k r = ws := by
  unfold WriteSet.record? at h
  unfold WriteSet.setRecord
  split <;> simp_all

/-! ## Results -/

@[simp] theorem result_empty (t : ObjectTable) : WriteSet.empty.result t = t := rfl

theorem empty_wellFormed (t : ObjectTable) : WriteSet.empty.WellFormed t :=
  ⟨by simp [WriteSet.empty, W], by simp [WriteSet.empty, WriteSet.keys], by simp [WriteSet.empty]⟩

theorem empty_fits {t : ObjectTable} (ht : t.WellFormed) : WriteSet.empty.Fits t := ht

theorem result_cons (e : Key × Copy) (l : List (Key × Copy)) (t : ObjectTable) :
    (⟨e :: l⟩ : WriteSet).result t = (⟨l⟩ : WriteSet).result (t.writeBack e.1 e.2) := rfl

theorem result_append_single (l : List (Key × Copy)) (e : Key × Copy) (t : ObjectTable) :
    (⟨l ++ [e]⟩ : WriteSet).result t = ((⟨l⟩ : WriteSet).result t).writeBack e.1 e.2 := by
  simp [WriteSet.result, List.foldl_append]

theorem fits_result (ws : WriteSet) (t : ObjectTable) (k : Key) (c : Copy) :
    Copy.fits (ws.result t) k c = Copy.fits t k c := by
  rcases ws with ⟨l⟩
  induction l generalizing t with
  | nil => rfl
  | cons e l ih => rw [result_cons, ih, fits_writeBack]

theorem item_result_of_not_mem {ws : WriteSet} {t : ObjectTable} {k : Key} (h : k ∉ ws.keys) :
    (ws.result t).item k = t.item k := by
  rcases ws with ⟨l⟩
  induction l generalizing t with
  | nil => rfl
  | cons e l ih =>
    simp only [WriteSet.keys, List.map_cons, List.mem_cons, not_or] at h
    rw [result_cons, ih h.2, item_writeBack_ne _ _ h.1]

theorem result_writeBack_comm {ws : WriteSet} {t : ObjectTable} {k : Key} (c : Copy)
    (h : k ∉ ws.keys) : ws.result (t.writeBack k c) = (ws.result t).writeBack k c := by
  rcases ws with ⟨l⟩
  induction l generalizing t with
  | nil => rfl
  | cons e l ih =>
    simp only [WriteSet.keys, List.map_cons, List.mem_cons, not_or] at h
    rw [result_cons, result_cons, writeBack_comm _ _ _ h.1, ih h.2]

/-- The result of a buffer whose every copy is the item of the table is the
table. -/
theorem result_of_staged {ws : WriteSet} {t : ObjectTable} (h : ∀ e ∈ ws.entries, e.2 = t.item e.1) :
    ws.result t = t := by
  rcases ws with ⟨l⟩
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [result_cons, h e List.mem_cons_self, writeBack_item]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

private theorem item_result_aux {k : Key} {c : Copy} :
    ∀ (l : List (Key × Copy)) (t : ObjectTable), (l.map (·.1)).Nodup →
      (∀ e ∈ l, Copy.fits t e.1 e.2 = true) → (⟨l⟩ : WriteSet).find? k = some c →
      ((⟨l⟩ : WriteSet).result t).item k = c
  | [], _, _, _, h => by simp [WriteSet.find?] at h
  | e :: l, t, hn, hf, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [result_cons]
    rw [find?_cons] at h
    by_cases he : e.1 = k
    · simp only [he, ite_true, Option.some.injEq] at h
      subst he h
      have hk : e.1 ∉ (⟨l⟩ : WriteSet).keys := hn.1
      rw [item_result_of_not_mem hk, item_writeBack_self (hf e List.mem_cons_self)]
    · rw [ite_eq_right he] at h
      refine item_result_aux l _ hn.2 (fun e' he' => ?_) h
      rw [fits_writeBack]
      exact hf e' (List.mem_cons_of_mem _ he')

/-- In the result of a well-formed buffer, the item of a key of the buffer is
its copy. -/
theorem item_result {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) {k : Key} {c : Copy}
    (h : ws.find? k = some c) : (ws.result t).item k = c :=
  item_result_aux ws.entries t hw.2.1 hw.2.2 h

private theorem map_update_of_not_mem {k : Key} {c : Copy} :
    ∀ {l : List (Key × Copy)}, k ∉ l.map (·.1) →
      l.map (fun e => if e.1 == k then (k, c) else e) = l
  | [], _ => rfl
  | e :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.map_cons]
    rw [map_update_of_not_mem h.2]
    simp [Ne.symm h.1]

private theorem result_update_aux {k : Key} {c : Copy} :
    ∀ (l : List (Key × Copy)) (t : ObjectTable), (l.map (·.1)).Nodup →
      (∀ e ∈ l, Copy.fits t e.1 e.2 = true) → k ∈ l.map (·.1) → Copy.fits t k c = true →
      ((⟨l⟩ : WriteSet).update k c).result t = ((⟨l⟩ : WriteSet).result t).writeBack k c
  | [], _, _, _, hk, _ => by simp at hk
  | e :: l, t, hn, hf, hk, hc => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hu : (⟨e :: l⟩ : WriteSet).update k c =
        ⟨(if e.1 == k then (k, c) else e) :: ((⟨l⟩ : WriteSet).update k c).entries⟩ := rfl
    rw [hu, result_cons, result_cons]
    by_cases he : e.1 = k
    · subst he
      have hl : ((⟨l⟩ : WriteSet).update e.1 c).entries = l := map_update_of_not_mem hn.1
      simp only [beq_self_eq_true, ite_true, hl]
      have hnk : e.1 ∉ (⟨l⟩ : WriteSet).keys := hn.1
      rw [result_writeBack_comm _ hnk, result_writeBack_comm _ hnk,
        writeBack_writeBack (by rw [fits_result]; exact hf e List.mem_cons_self)
          (by rw [fits_result]; exact hc)]
    · simp only [beq_iff_eq, he, ite_false]
      refine result_update_aux l _ hn.2 (fun e' he' => ?_)
        ((List.mem_cons.1 hk).resolve_left (Ne.symm he)) (by rw [fits_writeBack]; exact hc)
      rw [fits_writeBack]
      exact hf e' (List.mem_cons_of_mem _ he')

/-- The result of a buffer after an `update` of one of its keys is its result
with the new copy written back last. -/
theorem result_update {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) {k : Key} {c : Copy}
    (hk : k ∈ ws.keys) (hc : Copy.fits t k c = true) :
    (ws.update k c).result t = (ws.result t).writeBack k c :=
  result_update_aux ws.entries t hw.2.1 hw.2.2 hk hc

/-! ## `stage` -/

theorem stage_ok {ws ws' : WriteSet} {t : ObjectTable} {k : Key} (h : ws.stage t k = .ok ws') :
    (k ∈ ws.keys ∧ ws' = ws) ∨
      (k ∉ ws.keys ∧ ws.entries.length < W ∧ ws' = ⟨ws.entries ++ [(k, t.item k)]⟩) := by
  unfold WriteSet.stage at h
  by_cases hk : k ∈ ws.keys
  · simp only [List.contains_iff_mem.2 hk, ite_true, Except.ok.injEq] at h
    exact Or.inl ⟨hk, h.symm⟩
  · have hk' : ws.keys.contains k = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false] at h
    by_cases hw : W ≤ ws.entries.length
    · simp [hw] at h
    · simp only [hw, ite_false, Except.ok.injEq] at h
      exact Or.inr ⟨hk, by omega, h.symm⟩

theorem stage_wellFormed {ws ws' : WriteSet} {t : ObjectTable} {k : Key} (hw : ws.WellFormed t)
    (h : ws.stage t k = .ok ws') : ws'.WellFormed t := by
  rcases stage_ok h with ⟨-, rfl⟩ | ⟨hk, hl, rfl⟩
  · exact hw
  · refine ⟨by simp; omega, ?_, ?_⟩
    · simp only [WriteSet.keys, List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.2 ⟨hw.2.1, by simp, by
        intro a ha b hb; simp at hb; subst hb; exact fun e => hk (e ▸ ha)⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hw.2.2 e he
      · simp at he; subst he; exact fits_item t k

theorem stage_result {ws ws' : WriteSet} {t : ObjectTable} {k : Key} (h : ws.stage t k = .ok ws') :
    ws'.result t = ws.result t := by
  rcases stage_ok h with ⟨-, rfl⟩ | ⟨hk, -, rfl⟩
  · rfl
  · rw [result_append_single]
    simp only
    rw [← item_result_of_not_mem hk, writeBack_item]

theorem stage_fits {ws ws' : WriteSet} {t : ObjectTable} {k : Key} (hf : ws.Fits t)
    (h : ws.stage t k = .ok ws') : ws'.Fits t := by
  show (ws'.result t).WellFormed
  rw [stage_result h]; exact hf

/-- The facts that `stageAll` gives: the buffer stays well-formed, its copies
stay those of the table, and its keys are those it had and the staged ones. -/
theorem stageAll_ok {t : ObjectTable} :
    ∀ {ks : List Key} {ws ws' : WriteSet}, ws.stageAll t ks = .ok ws' → ws.WellFormed t →
      (∀ e ∈ ws.entries, e.2 = t.item e.1) →
      ws'.WellFormed t ∧ (∀ e ∈ ws'.entries, e.2 = t.item e.1) ∧
        ∀ k, k ∈ ws'.keys ↔ k ∈ ws.keys ∨ k ∈ ks
  | [], ws, ws', h, hw, hs => by
    simp only [WriteSet.stageAll, Except.ok.injEq] at h
    subst h
    exact ⟨hw, hs, by simp⟩
  | k :: ks, ws, ws', h, hw, hs => by
    simp only [WriteSet.stageAll] at h
    rw [except_bind_ok] at h
    obtain ⟨w₁, h₁, h₂⟩ := h
    have hw₁ := stage_wellFormed hw h₁
    have hs₁ : ∀ e ∈ w₁.entries, e.2 = t.item e.1 := by
      rcases stage_ok h₁ with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · exact hs
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hs e he
        · simp at he; subst he; rfl
    have hk₁ : ∀ k', k' ∈ w₁.keys ↔ k' ∈ ws.keys ∨ k' = k := by
      rcases stage_ok h₁ with ⟨hk, rfl⟩ | ⟨-, -, rfl⟩
      · intro k'; constructor
        · exact Or.inl
        · rintro (h | rfl) <;> assumption
      · intro k'; simp [WriteSet.keys]
    obtain ⟨hw', hs', hk'⟩ := stageAll_ok h₂ hw₁ hs₁
    refine ⟨hw', hs', fun k' => ?_⟩
    rw [hk', hk₁]
    simp only [List.mem_cons]
    exact or_assoc

theorem find?_staged {ws : WriteSet} {t : ObjectTable} (h : ∀ e ∈ ws.entries, e.2 = t.item e.1)
    {k : Key} (hk : k ∈ ws.keys) : ws.find? k = some (t.item k) := by
  have hs : (ws.find? k).isSome = true := find?_isSome_iff.2 hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  have := h _ (find?_mem hc)
  simp only at this
  rw [hc, this]

/-- A buffer staged from the empty buffer: well-formed, its result the table,
its keys the staged ones, and the copy of each the item of the table. -/
theorem stageAll_empty {t : ObjectTable} {ks : List Key} {ws : WriteSet}
    (h : WriteSet.empty.stageAll t ks = .ok ws) :
    ws.WellFormed t ∧ ws.result t = t ∧ (∀ k, k ∈ ws.keys ↔ k ∈ ks) ∧
      ∀ k ∈ ks, ws.find? k = some (t.item k) := by
  obtain ⟨hw, hs, hk⟩ := stageAll_ok h (empty_wellFormed t) (by simp [WriteSet.empty])
  have hk' : ∀ k, k ∈ ws.keys ↔ k ∈ ks := fun k => by
    rw [hk]; simp [WriteSet.empty, WriteSet.keys]
  exact ⟨hw, result_of_staged hs, hk', fun k hk'' => find?_staged hs ((hk' k).2 hk'')⟩

/-! ## `occupy` and `release` -/

theorem occupyCopy_ok {t : ObjectTable} {p : Pool} {i : Nat} {o : Owner} {s : Slot} {c : Counts}
    {s' : Slot} {c' : Counts} {r : ObjectRef} (h : t.occupyCopy p i o s c = .ok (s', c', r)) :
    i < t.capacity p ∧ s.isFree = true ∧
      s' = ⟨.allocated o, s.generation,
        if p = .process then
          QuotaRecord.start (UInt64.ofNat t.caps.record.capabilitySlots.toNat) t.caps.tablePool
        else s.record⟩ ∧
      c' = { c with free := c.free - 1, allocated := c.allocated + 1 } ∧
      r = ⟨t.number p, UInt32.ofNat i, s.generation⟩ := by
  unfold ObjectTable.occupyCopy at h
  by_cases hc : i < t.capacity p ∧ s.isFree = true
  · simp only [hc, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
      Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · have : (!(decide (i < t.capacity p) && s.isFree)) = true := by
      by_cases h1 : i < t.capacity p <;> simp_all
    simp [this] at h

theorem occupy_ok {t : ObjectTable} {ws ws' : WriteSet} {n : UInt64} {i : UInt32} {o : Owner}
    {r : ObjectRef} (h : t.occupy ws n i o = .ok (ws', r)) :
    ∃ p s c s' c', t.poolOf? n = some p ∧ ws.slot? p i.toNat = some s ∧ ws.counts? p = some c ∧
      t.occupyCopy p i.toNat o s c = .ok (s', c', r) ∧
      ws' = (ws.update (.slot p i.toNat) (.slot s')).update (.counts p) (.counts c') := by
  unfold ObjectTable.occupy at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    split at h
    · rename_i s c hs hc
      rw [except_bind_ok] at h
      obtain ⟨⟨s', c', r'⟩, h₁, h₂⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨p, s, c, s', c', hp, hs, hc, h₁, rfl⟩
    · exact absurd h (by simp)

theorem shaped_occupy {p : Pool} {s : Slot} (hs : s.Shaped p) (o : Owner)
    (rec : QuotaRecord) (hr : p ≠ .process → rec = s.record) :
    (⟨.allocated o, s.generation, rec⟩ : Slot).Shaped p := by
  obtain ⟨hg, -, hrec⟩ := hs
  refine ⟨hg, by simp [Slot.isRetired], ?_⟩
  by_cases hp : p = .process
  · exact Or.inl ⟨hp, by simp [Slot.owner?]⟩
  · refine Or.inr ?_
    rw [hr hp]
    rcases hrec with ⟨hp', -⟩ | h
    · exact absurd hp' hp
    · exact h

/-- `occupy` that succeeds on a well-formed buffer: the buffer stays
well-formed, and its result is the result before it with the new copies of
the slot and of the counts written back. -/
theorem occupy_result {t : ObjectTable} {ws ws' : WriteSet} {n : UInt64} {i : UInt32} {o : Owner}
    {r : ObjectRef} (hw : ws.WellFormed t) (h : t.occupy ws n i o = .ok (ws', r)) :
    ∃ p s c s' c', t.poolOf? n = some p ∧ ws.slot? p i.toNat = some s ∧ ws.counts? p = some c ∧
      t.occupyCopy p i.toNat o s c = .ok (s', c', r) ∧
      ws' = (ws.update (.slot p i.toNat) (.slot s')).update (.counts p) (.counts c') ∧
      ws'.WellFormed t ∧ ws'.result t = ((ws.result t).setSlot p i.toNat s').setCounts p c' := by
  obtain ⟨p, s, c, s', c', hp, hs, hc, hcopy, rfl⟩ := occupy_ok h
  refine ⟨p, s, c, s', c', hp, hs, hc, hcopy, rfl, ?_⟩
  have hfs := fits_of_find? hw (ws_slot?_eq_some.1 hs)
  have hfc := fits_of_find? hw (ws_counts?_eq_some.1 hc)
  have hks : Key.slot p i.toNat ∈ ws.keys := find?_isSome_iff.1 (by simp [ws_slot?_eq_some.1 hs])
  have hkc : Key.counts p ∈ ws.keys := find?_isSome_iff.1 (by simp [ws_counts?_eq_some.1 hc])
  have hfs' : Copy.fits t (.slot p i.toNat) (.slot s') = true := by simpa [Copy.fits] using hfs
  have hw₁ := wellFormed_update hw hfs'
  refine ⟨wellFormed_update hw₁ rfl, ?_⟩
  rw [result_update hw₁ (by simpa using hkc) rfl, result_update hw hks hfs']
  rfl

theorem occupy_wellFormed {t : ObjectTable} {ws ws' : WriteSet} {n : UInt64} {i : UInt32}
    {o : Owner} {r : ObjectRef} (hw : ws.WellFormed t) (h : t.occupy ws n i o = .ok (ws', r)) :
    ws'.WellFormed t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw', _⟩ := occupy_result hw h
  exact hw'

theorem occupy_fits {t : ObjectTable} {ws ws' : WriteSet} {n : UInt64} {i : UInt32} {o : Owner}
    {r : ObjectRef} (hw : ws.WellFormed t) (hf : ws.Fits t) (h : t.occupy ws n i o = .ok (ws', r)) :
    ws'.Fits t := by
  obtain ⟨p, s, c, s', c', -, hs, hc, hcopy, -, -, hres⟩ := occupy_result hw h
  obtain ⟨-, hfree, rfl, rfl, -⟩ := occupyCopy_ok hcopy
  show (ws'.result t).WellFormed
  rw [hres]
  have hR : (ws.result t).WellFormed := hf
  have hs' : (ws.result t).slot? p i.toNat = some s :=
    item_slot_iff.1 (item_result hw (ws_slot?_eq_some.1 hs))
  have hc' : (ws.result t).counts p = c := by
    have := item_result hw (ws_counts?_eq_some.1 hc)
    simpa [ObjectTable.item] using this
  have hsh := wf_shaped hR hs'
  have hpd : p ≠ .deviceDirectory := by
    rintro rfl
    have hm := List.mem_of_getElem? (slot?_eq_some_iff.1 hs').2
    rw [wf_directory hR] at hm
    simp at hm; subst hm; simp [Slot.isFree] at hfree
  refine wellFormed_setSlot_setCounts hR hpd hs'
    (shaped_occupy hsh o _ (fun hp => by simp [hp])) ?_
  rw [tally_set (slot?_eq_some_iff.1 hs').2, ← wf_counts hR, hc']
  rcases s with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired]

theorem releaseCopy_ok {p : Pool} {r : ObjectRef} {s : Slot} {c : Counts} {s' : Slot} {c' : Counts}
    (h : ObjectTable.releaseCopy p r s c = .ok (s', c')) :
    s.liveAt r.generation = true ∧ p ≠ .deviceDirectory ∧ (p = .process → s.record.onlyTables = true) ∧
      ((s.generation.toNat < GENERATION_MAX ∧ s' = ⟨.free, s.generation + 1, .zero⟩ ∧
          c' = { c with allocated := c.allocated - 1, free := c.free + 1 }) ∨
        (GENERATION_MAX ≤ s.generation.toNat ∧ s' = ⟨.retired, s.generation, .zero⟩ ∧
          c' = { c with allocated := c.allocated - 1, retired := c.retired + 1 })) := by
  unfold ObjectTable.releaseCopy at h
  split at h
  · exact absurd h (by simp)
  · rename_i h₁
    split at h
    · exact absurd h (by simp)
    · rename_i h₂
      split at h
      · exact absurd h (by simp)
      · rename_i h₃
        have h₁' : s.liveAt r.generation = true := by simpa using h₁
        have h₃' : p = .process → s.record.onlyTables = true := by
          intro hp; simpa [hp] using h₃
        refine ⟨h₁', h₂, h₃', ?_⟩
        split at h
        · rename_i hg
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨hg, h.1.symm, h.2.symm⟩
        · rename_i hg
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact Or.inr ⟨by omega, h.1.symm, h.2.symm⟩

theorem release_ok {t : ObjectTable} {ws ws' : WriteSet} {r : ObjectRef} {k : Kind}
    (h : t.release ws r k = .ok ws') :
    ∃ p s c s' c', k.pool? = some p ∧ t.numberNat p = r.pool.toNat ∧ r.slot.toNat < t.capacity p ∧
      ws.slot? p r.slot.toNat = some s ∧ ws.counts? p = some c ∧
      ObjectTable.releaseCopy p r s c = .ok (s', c') ∧
      ws' = (ws.update (.slot p r.slot.toNat) (.slot s')).update (.counts p) (.counts c') := by
  unfold ObjectTable.release at h
  split at h
  · exact absurd h (by simp)
  · rename_i p hp
    by_cases h₁ : t.numberNat p ≠ r.pool.toNat
    · simp [h₁] at h
    · rw [ite_eq_right h₁] at h
      by_cases h₂ : t.capacity p ≤ r.slot.toNat
      · simp [h₂] at h
      · rw [ite_eq_right h₂] at h
        split at h
        · rename_i s c hs hc
          rw [except_bind_ok] at h
          obtain ⟨⟨s', c'⟩, h₃, h₄⟩ := h
          simp only [pure, Except.pure, Except.ok.injEq] at h₄
          exact ⟨p, s, c, s', c', hp, by simpa using h₁, by omega, hs, hc, h₃, h₄.symm⟩
        · exact absurd h (by simp)

/-- `release` that succeeds on a well-formed buffer: the buffer stays
well-formed, and its result is the result before it with the new copies of
the slot and of the counts written back. -/
theorem release_result {t : ObjectTable} {ws ws' : WriteSet} {r : ObjectRef} {k : Kind}
    (hw : ws.WellFormed t) (h : t.release ws r k = .ok ws') :
    ∃ p s c s' c', k.pool? = some p ∧ t.numberNat p = r.pool.toNat ∧ r.slot.toNat < t.capacity p ∧
      ws.slot? p r.slot.toNat = some s ∧ ws.counts? p = some c ∧
      ObjectTable.releaseCopy p r s c = .ok (s', c') ∧
      ws' = (ws.update (.slot p r.slot.toNat) (.slot s')).update (.counts p) (.counts c') ∧
      ws'.WellFormed t ∧ ws'.result t = ((ws.result t).setSlot p r.slot.toNat s').setCounts p c' := by
  obtain ⟨p, s, c, s', c', hk, hn, hi, hs, hc, hcopy, rfl⟩ := release_ok h
  refine ⟨p, s, c, s', c', hk, hn, hi, hs, hc, hcopy, rfl, ?_⟩
  have hfs := fits_of_find? hw (ws_slot?_eq_some.1 hs)
  have hks : Key.slot p r.slot.toNat ∈ ws.keys :=
    find?_isSome_iff.1 (by simp [ws_slot?_eq_some.1 hs])
  have hkc : Key.counts p ∈ ws.keys := find?_isSome_iff.1 (by simp [ws_counts?_eq_some.1 hc])
  have hfs' : Copy.fits t (.slot p r.slot.toNat) (.slot s') = true := by simpa [Copy.fits] using hfs
  have hw₁ := wellFormed_update hw hfs'
  refine ⟨wellFormed_update hw₁ rfl, ?_⟩
  rw [result_update hw₁ (by simpa using hkc) rfl, result_update hw hks hfs']
  rfl

theorem release_wellFormed {t : ObjectTable} {ws ws' : WriteSet} {r : ObjectRef} {k : Kind}
    (hw : ws.WellFormed t) (h : t.release ws r k = .ok ws') : ws'.WellFormed t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw', _⟩ := release_result hw h
  exact hw'

theorem release_fits {t : ObjectTable} {ws ws' : WriteSet} {r : ObjectRef} {k : Kind}
    (hw : ws.WellFormed t) (hf : ws.Fits t) (h : t.release ws r k = .ok ws') : ws'.Fits t := by
  obtain ⟨p, s, c, s', c', -, -, -, hs, hc, hcopy, -, -, hres⟩ := release_result hw h
  obtain ⟨hlive, hpd, -, hcase⟩ := releaseCopy_ok hcopy
  show (ws'.result t).WellFormed
  rw [hres]
  have hR : (ws.result t).WellFormed := hf
  have hs' : (ws.result t).slot? p r.slot.toNat = some s :=
    item_slot_iff.1 (item_result hw (ws_slot?_eq_some.1 hs))
  have hc' : (ws.result t).counts p = c := by
    have := item_result hw (ws_counts?_eq_some.1 hc)
    simpa [ObjectTable.item] using this
  obtain ⟨hg, -, -⟩ := wf_shaped hR hs'
  have hown : s.owner?.isSome = true := ((liveAt_iff s _).1 hlive).1
  have hgl := UInt64.toNat_lt s.generation
  rcases hcase with ⟨hlt, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
  · refine wellFormed_setSlot_setCounts hR hpd hs' ⟨?_, by simp [Slot.isRetired], Or.inr rfl⟩ ?_
    · rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by simp [GENERATION_MAX] at hlt; omega)]
      omega
    · rw [tally_set (slot?_eq_some_iff.1 hs').2, ← wf_counts hR, hc']
      rcases s with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired]
  · refine wellFormed_setSlot_setCounts hR hpd hs' ⟨hg, fun _ => ?_, Or.inr rfl⟩ ?_
    · simp only [GENERATION_MAX] at hge ⊢; omega
    · rw [tally_set (slot?_eq_some_iff.1 hs').2, ← wf_counts hR, hc']
      rcases s with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired]

/-! ## Records of the copies -/

theorem withRecord_ok {ws ws' : WriteSet} {k : Key} {f : QuotaRecord → Except ObjectError QuotaRecord}
    (h : ws.withRecord k f = .ok ws') :
    ∃ r r', ws.record? k = some r ∧ f r = .ok r' ∧ ws' = ws.setRecord k r' := by
  unfold WriteSet.withRecord at h
  split at h
  · rename_i r hr
    rw [except_bind_ok] at h
    obtain ⟨r', h₁, h₂⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h₂
    exact ⟨r, r', hr, h₁, h₂.symm⟩
  · exact absurd h (by simp)

theorem withRecords_ok {ws ws' : WriteSet} {k₁ k₂ : Key}
    {f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)}
    (h : ws.withRecords k₁ k₂ f = .ok ws') :
    ∃ r₁ r₂ r₁' r₂', ws.record? k₁ = some r₁ ∧ ws.record? k₂ = some r₂ ∧ k₁ ≠ k₂ ∧
      f r₁ r₂ = .ok (r₁', r₂') ∧ ws' = (ws.setRecord k₁ r₁').setRecord k₂ r₂' := by
  unfold WriteSet.withRecords at h
  split at h
  · rename_i r₁ r₂ h₁ h₂
    by_cases hk : k₁ = k₂
    · simp [hk] at h
    · rw [ite_eq_right hk, except_bind_ok] at h
      obtain ⟨⟨r₁', r₂'⟩, h₃, h₄⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq] at h₄
      exact ⟨r₁, r₂, r₁', r₂', h₁, h₂, hk, h₃, h₄.symm⟩
  · exact absurd h (by simp)

theorem setRecord_wellFormed {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) (k : Key)
    (r : QuotaRecord) : (ws.setRecord k r).WellFormed t := by
  unfold WriteSet.setRecord
  split
  · exact wellFormed_update hw rfl
  · rename_i i s₀ h
    exact wellFormed_update hw (by simpa [Copy.fits] using fits_of_find? hw h)
  · exact hw

/-- `setRecord` keeps the copies of a buffer fitting when the record goes to
the kernel domain or to a process slot that holds a process, or is the record
of 0. -/
theorem setRecord_fits {ws : WriteSet} {t : ObjectTable} (hw : ws.WellFormed t) (hf : ws.Fits t)
    (k : Key) (r : QuotaRecord)
    (ho : ∀ s, ws.find? k = some (.slot s) → s.owner?.isSome = true ∨ r = .zero) :
    (ws.setRecord k r).Fits t := by
  have hR : (ws.result t).WellFormed := hf
  unfold WriteSet.setRecord
  split
  · rename_i r₀ h
    show ((ws.update .kernel (.record r)).result t).WellFormed
    rw [result_update hw (find?_isSome_iff.1 (by simp [h])) rfl]
    exact wellFormed_setKernel hR r
  · rename_i i s h
    have hfs : Copy.fits t (.slot .process i) (.slot { s with record := r }) = true := by
      simpa [Copy.fits] using fits_of_find? hw h
    show ((ws.update (.slot .process i) (.slot { s with record := r })).result t).WellFormed
    rw [result_update hw (find?_isSome_iff.1 (by simp [h])) hfs]
    have hs' : (ws.result t).slot? .process i = some s := item_slot_iff.1 (item_result hw h)
    obtain ⟨hg, hret, -⟩ := wf_shaped hR hs'
    refine wellFormed_setSlot hR (by simp) hs' ⟨hg, hret, ?_⟩ rfl rfl rfl
    rcases ho s h with h' | h'
    · exact Or.inl ⟨rfl, h'⟩
    · exact Or.inr h'
  · exact hf

/-! ## `commit` -/

theorem commit_ok {ws : WriteSet} {t t' : ObjectTable} {a a' : Audit} {armed : Bool}
    (h : ws.commit t a armed = .ok (t', a')) :
    armed = false ∧ t' = ws.result t ∧ a' = ws.entries.foldl (fun a' e => a'.count t e.1 e.2) a := by
  unfold WriteSet.commit at h
  cases armed
  · simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  · simp at h

end Krepi.Proofs.Objects
