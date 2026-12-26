module

public import Krepi.Proofs.Waits.Refinement.BufferLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the keys that an entry stages

The entries stage their keys one after the other and pass over the results. For `stageEach`: what it
adds and what it keeps, and that a key staged again changes nothing. For `Staged`: one more staging
(`stage_next_spec`), the composition (`staged_trans`) and what the conclusions of the statements
take from it, `Kept` and `Stages`. From the premise `Room` of an entry: that every key that it
stages is in the buffer then (`Room.staged`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Waits (itemsOf keysOf Kept Stages newKeys Room stageEach Staged)
open Krepi.Statements.Waits.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Objects

namespace Krepi.Proofs.Waits.Refinement.ObjectsLemmas

/-! ## Lists without repetition -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups, List.mem_filter]
    exact ⟨fun h => by simp at h, nodup_eraseDups _⟩
  termination_by l => l.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- A list has at most as many distinct items as a list that holds them all. -/
theorem eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] {l m : List α}
    (h : ∀ a ∈ l, a ∈ m) : l.eraseDups.length ≤ m.length :=
  (nodup_eraseDups l).length_le_of_subset fun a ha => h a (List.mem_eraseDups.1 ha)

/-! ## The buffer of the specification -/

theorem stageEach_append (B : WriteSet) (T : ObjectTable) (ks ks' : List Key) :
    stageEach B T (ks ++ ks') = stageEach (stageEach B T ks) T ks' :=
  List.foldl_append

/-- One staging adds the item of the key in the table, unless the buffer holds
the key or is full. -/
theorem stageEach_one (B : WriteSet) (T : ObjectTable) (k : Key) :
    stageEach B T [k] =
      if k ∈ B.keys ∨ W ≤ B.entries.length then B else ⟨B.entries ++ [(k, T.item k)]⟩ := by
  simp only [stageEach, List.foldl_cons, List.foldl_nil, WriteSet.stage, List.contains_eq_mem,
    decide_eq_true_eq]
  by_cases hk : k ∈ B.keys
  · simp only [hk, true_or, ↓reduceIte]
  · by_cases hw : W ≤ B.entries.length <;> simp only [hk, hw, or_true, or_false, ↓reduceIte]

/-- What each staging that succeeds keeps, all of them keep. -/
theorem stageEach_induction {T : ObjectTable} {P : WriteSet → Prop}
    (h : ∀ B B' k, B.stage T k = .ok B' → P B → P B') (ks : List Key) :
    ∀ {B : WriteSet}, P B → P (stageEach B T ks) := by
  induction ks with
  | nil => exact id
  | cons k ks ih =>
    intro B hB
    refine ih (B := stageEach B T [k]) ?_
    simp only [stageEach, List.foldl_cons, List.foldl_nil]
    split
    · exact h _ _ _ ‹_› hB
    · exact hB

theorem stageEach_wellFormed {B : WriteSet} {T : ObjectTable} (h : B.WellFormed T)
    (ks : List Key) : (stageEach B T ks).WellFormed T :=
  stageEach_induction (P := (·.WellFormed T)) (fun _ _ _ hs hw => stage_wellFormed hw hs) ks h

theorem stageEach_result (B : WriteSet) (T : ObjectTable) (ks : List Key) :
    (stageEach B T ks).result T = B.result T :=
  stageEach_induction (P := (·.result T = B.result T))
    (fun _ _ _ hs hw => (stage_result hs).trans hw) ks rfl

/-- The items that the stagings add are of their keys, as the table has them. -/
theorem stageEach_entries (T : ObjectTable) (ks : List Key) : ∀ B : WriteSet,
    ∃ es, (stageEach B T ks).entries = B.entries ++ es ∧ ∀ e ∈ es, e.1 ∈ ks ∧ e.2 = T.item e.1 := by
  induction ks with
  | nil => exact fun B => ⟨[], (List.append_nil _).symm, nofun⟩
  | cons k ks ih =>
    intro B
    rw [show k :: ks = [k] ++ ks from rfl, stageEach_append, stageEach_one]
    split
    · obtain ⟨es, he, hs⟩ := ih B
      exact ⟨es, he, fun e h => ⟨List.mem_cons_of_mem _ (hs e h).1, (hs e h).2⟩⟩
    · obtain ⟨es, he, hs⟩ := ih ⟨B.entries ++ [(k, T.item k)]⟩
      refine ⟨(k, T.item k) :: es, by rw [he, List.append_assoc]; rfl, fun e h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨List.mem_cons_self, rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (hs e h).1, (hs e h).2⟩

/-- A key that the buffer holds stays in it. -/
theorem stageEach_sub {B : WriteSet} {T : ObjectTable} {ks : List Key} {k : Key} (h : k ∈ B.keys) :
    k ∈ (stageEach B T ks).keys := by
  obtain ⟨es, he, -⟩ := stageEach_entries T ks B
  rw [WriteSet.keys, he, List.map_append]
  exact List.mem_append_left _ h

/-- A key that the buffer holds, or for which it is full, may be left out. -/
theorem stageEach_fill {T : ObjectTable} {a : Key} (ks : List Key) : ∀ {B : WriteSet},
    a ∈ B.keys ∨ W ≤ B.entries.length → stageEach B T ks = stageEach B T (ks.filter (· ≠ a)) := by
  induction ks with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro B h
    rw [show k :: ks = [k] ++ ks from rfl, stageEach_append, List.filter_append]
    by_cases hk : k = a
    · subst hk
      rw [stageEach_one, ite_eq_left h, ih h, List.filter_cons_of_neg (by simp)]
      rfl
    · rw [List.filter_cons_of_pos (by simpa using hk), List.filter_nil, stageEach_append]
      refine ih ?_
      rw [stageEach_one]
      split
      · exact h
      · refine h.imp (fun h => ?_) fun h => ?_
        · rw [WriteSet.keys, List.map_append]
          exact List.mem_append_left _ h
        · rw [List.length_append]
          exact Nat.le_add_right_of_le h

/-- A key staged first may be left out wherever it comes again, also when there was no room. -/
theorem stageEach_own {B : WriteSet} {T : ObjectTable} {a : Key} {ks ks' : List Key}
    (h : ks.filter (· ≠ a) = ks'.filter (· ≠ a)) :
    stageEach B T (a :: ks) = stageEach B T (a :: ks') := by
  have ha : a ∈ (stageEach B T [a]).keys ∨ W ≤ (stageEach B T [a]).entries.length := by
    rw [stageEach_one]
    split
    · assumption
    · exact .inl (by simp [WriteSet.keys])
  change stageEach (stageEach B T [a]) T ks = stageEach (stageEach B T [a]) T ks'
  rw [stageEach_fill ks ha, h, ← stageEach_fill ks' ha]

/-! ## The buffer of the code -/

section Staged

variable {t : objects.ObjectTable} {T : ObjectTable} {ws ws₁ ws' : objects.WriteSet}
  {B : WriteSet} {ks ks' : List Key} {key : objects.WriteKey} {k : Key}

theorem staged_len_le (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks) :
    ws.len.val ≤ ws'.len.val := by
  obtain ⟨es, he, -⟩ := stageEach_entries T ks B
  rw [← writeSetRepr_len hB, ← writeSetRepr_len h.1, he, List.length_append]
  exact Nat.le_add_right ..

theorem staged_refl (hB : WriteSetRepr ws B) : Staged ws ws B T [] := ⟨hB, rfl⟩

/-- `Staged` reads the keys through the buffer that they give alone. -/
theorem staged_congr (h : stageEach B T ks = stageEach B T ks') (hs : Staged ws ws' B T ks) :
    Staged ws ws' B T ks' := ⟨h ▸ hs.1, hs.2⟩

/-- The items that the buffer held stay at their places. -/
theorem kept_of_staged (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks) : Kept ws ws' := by
  intro i x hi
  have hl := staged_len_le hB h
  rw [itemsOf, ← h.2, List.getElem?_take] at hi
  rw [itemsOf, List.getElem?_take]
  split at hi
  · rwa [ite_eq_left (by omega)]
  · cases hi

/-- The stagings of `ks` and then those of `ks'`. -/
theorem staged_trans (hB : WriteSetRepr ws B) (h : Staged ws ws₁ B T ks)
    (h' : Staged ws₁ ws' (stageEach B T ks) T ks') : Staged ws ws' B T (ks ++ ks') := by
  refine ⟨by rw [stageEach_append]; exact h'.1, ?_⟩
  have h2 := congrArg (List.take ws.len.val) h'.2
  rw [List.take_take, List.take_take, Nat.min_eq_left (staged_len_le hB h)] at h2
  exact h2.trans h.2

/-- `WriteSet::stage` of one key, its result not read. -/
theorem stage_staged_spec (hB : WriteSetRepr ws B) (ht : tableOf t = T) (hk : keyOf key = k)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ _r ws' => Staged ws ws' B T [k] ⦄ := by
  subst ht hk
  rw [stage_eq ws t key hU]
  refine (spec_ok _).2 ?_
  have hl := writeSetRepr_len hB
  unfold Staged
  rw [stageEach_one, writeSetRepr_keysOf hB, hl]
  by_cases hk : keyOf key ∈ keysOf ws
  · rw [ite_eq_left hk, ite_eq_left (.inl hk)]
    exact ⟨hB, rfl⟩
  by_cases hf : 64 ≤ ws.len.val
  · rw [ite_eq_right hk, ite_eq_left hf, ite_eq_left (.inr hf)]
    exact ⟨hB, rfl⟩
  have hlt := Nat.not_le.1 hf
  rw [ite_eq_right hk, ite_eq_right hf, ite_eq_right (show ¬ (keyOf key ∈ keysOf ws ∨
    W ≤ ws.len.val) from not_or.2 ⟨hk, hf⟩)]
  refine ⟨writeSetRepr_pushItem hB t hlt key, ?_⟩
  have h := congrArg (List.take ws.len.val) (itemsOf_pushItem t hlt key)
  change List.take _ (List.take (pushItem t ws key).len.val _) = _ at h
  rw [List.take_take, pushItem_len t hlt, Nat.min_eq_left (Nat.le_succ _),
    List.take_left' (by rw [← hl, writeSetRepr_entries hB, List.length_map])] at h
  exact h

/-- One more staging, on the buffer that the stagings before it left. -/
theorem stage_next_spec (hB : WriteSetRepr ws B) (hw : Staged ws ws₁ B T ks)
    (ht : tableOf t = T) (hk : keyOf key = k) (hU : Usize64) :
    objects.write_set.WriteSet.stage ws₁ t key ⦃ _r ws' => Staged ws ws' B T (ks ++ [k]) ⦄ :=
  spec_mono (stage_staged_spec hw.1 ht hk hU) fun ⟨_, _⟩ h => staged_trans hB hw h

end Staged

variable {B : WriteSet} {K K' L : List Key} {m n : Nat}
  {ws ws' : objects.WriteSet}

/-! ## Room -/

/-- Room for keys that the buffer does not hold is room for a part of them. -/
theorem Room.mono (h : Room B K n) (hs : ∀ k ∈ K', k ∈ B.keys ∨ k ∈ K) (hn : m ≤ n) :
    Room B K' m := by
  have : newKeys B K' ≤ newKeys B K := (nodup_eraseDups _).length_le_of_subset fun k hk => by
    simp only [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hk ⊢
    exact ⟨(hs k hk.1).resolve_left hk.2, hk.2⟩
  unfold Room at h ⊢
  omega

/-- Room for `K` and `n` more is room for `K'` and `m` more, when `K'` has besides keys of `K`
those of `L`, which with `m` are at most `n`. -/
theorem Room.beside (h : Room B K n) (hs : ∀ k ∈ K', k ∈ K ∨ k ∈ L) (hm : L.length + m ≤ n) :
    Room B K' m := by
  have hl : newKeys B K' ≤ _ := eraseDups_length_le (l := K'.filter (· ∉ B.keys))
    (m := (K.filter (· ∉ B.keys)).eraseDups ++ L) fun k hk => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
      exact (hs k h1).elim (fun h' => List.mem_append_left _
        (List.mem_eraseDups.2 (List.mem_filter.2 ⟨h', h2⟩))) (List.mem_append_right _)
  rw [List.length_append] at hl
  unfold Room newKeys at *
  omega

/-- Room for `k` and `ks`: `k` is in the buffer once staged, with room for `ks`. -/
theorem room_step {T : ObjectTable} {k : Key} {ks : List Key} (h : Room B (k :: ks) n) :
    Room (stageEach B T [k]) ks n ∧ ∀ x, x ∈ (stageEach B T [k]).keys ↔ x ∈ B.keys ∨ x = k := by
  unfold Room at h ⊢
  rw [stageEach_one]
  by_cases hk : k ∈ B.keys
  · rw [ite_eq_left (.inl hk)]
    rw [newKeys, List.filter_cons_of_neg (by simpa using hk)] at h
    exact ⟨h, fun x => ⟨.inl, fun h => h.elim id fun e => e ▸ hk⟩⟩
  · have hs : ∀ x, x ∈ (WriteSet.mk (B.entries ++ [(k, T.item k)])).keys ↔ x ∈ B.keys ∨ x = k :=
      fun x => by simp only [WriteSet.keys, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
    have hn : newKeys B (k :: ks) = newKeys ⟨B.entries ++ [(k, T.item k)]⟩ ks + 1 := by
      rw [newKeys, newKeys, List.filter_cons_of_pos (by simpa using hk), List.eraseDups_cons,
        List.length_cons, List.filter_filter]
      congr 3
      refine List.filter_congr fun x _ => ?_
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hs]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, not_or, and_comm, ne_eq]
    rw [hn] at h
    rw [ite_eq_right (not_or.2 ⟨hk, by omega⟩)]
    exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hs⟩

/-- Room for `ks`, `ks'` and `n` more: the keys `ks` staged are in the buffer beside those that it
held, and there is room for `ks'` and `n` more. -/
theorem Room.staged {T : ObjectTable} {ks ks' : List Key} (h : Room B (ks ++ ks') n) :
    Room (stageEach B T ks) ks' n ∧ ∀ x, x ∈ (stageEach B T ks).keys ↔ x ∈ B.keys ∨ x ∈ ks := by
  induction ks generalizing B with
  | nil => exact ⟨h, fun x => (or_iff_left List.not_mem_nil).symm⟩
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := room_step (T := T) h
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, fun x => by rw [List.mem_cons, ← or_assoc, ← h2]; exact h4 x⟩

/-- The keys of the buffer after the stagings, for any list with the keys `K`. -/
theorem stages_of_staged {T : ObjectTable} {ks : List Key} (hB : WriteSetRepr ws B)
    (hR : Room B K 0) (h : Staged ws ws' B T ks) (hk : ∀ k, k ∈ ks ↔ k ∈ K) : Stages ws ws' K := by
  intro k
  have hR' : Room B (ks ++ []) 0 := Room.mono hR
    (fun k h => .inr ((hk k).1 (List.append_nil ks ▸ h))) (Nat.le_refl 0)
  have hs := (Room.staged (T := T) hR').2 k
  rwa [writeSetRepr_keysOf h.1, writeSetRepr_keysOf hB, hk] at hs

end Krepi.Proofs.Waits.Refinement.ObjectsLemmas
