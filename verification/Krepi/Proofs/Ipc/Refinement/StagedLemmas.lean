module

public import Krepi.Statements.Ipc.LedgerRepresentation
public import Krepi.Proofs.Ipc.Refinement.BufferLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the stagings whose results are not read

The functions of the ledger, the waits, the scheduler and `ipc` stage their
keys one after the other and pass over the results. For `stageEach` of the
statements: what it adds (`stageEach_entries`, `stageEach_items`), what it
keeps (`stageEach_wellFormed`, `stageEach_result`), and, in a buffer with room
for the keys, the keys of the buffer and the room that is left
(`stageEach_keys`, `room_subset`). For `Staged`: one more staging
(`stage_next_spec`), the composition (`staged_trans`), and what it means for
the readers of the capabilities (`kept_of_staged`, `staged_readEntry`,
`capsRepr_staged`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Ipc.Caps (itemsOf keysOf Kept isEntry readEntry itemKey)
open Krepi.Statements.Ipc.Ledger (stageEach Staged)
open Krepi.Statements.Ipc.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Objects

namespace Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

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

/-- A buffer whose copies are those of the table keeps them so. -/
theorem stageEach_items {B : WriteSet} {T : ObjectTable} (h : ∀ e ∈ B.entries, e.2 = T.item e.1)
    (ks : List Key) : ∀ e ∈ (stageEach B T ks).entries, e.2 = T.item e.1 := by
  obtain ⟨es, he, hs⟩ := stageEach_entries T ks B
  intro e h'
  rw [he] at h'
  exact (List.mem_append.1 h').elim (h e) fun h' => (hs e h').2

/-- A key staged again finds the buffer that holds it, or that is full. -/
theorem stageEach_again (B : WriteSet) (T : ObjectTable) (k : Key) :
    stageEach B T [k, k, k] = stageEach B T [k] := by
  have h : stageEach (stageEach B T [k]) T [k] = stageEach B T [k] := by
    rw [stageEach_one (stageEach B T [k]), stageEach_one]
    by_cases hk : k ∈ B.keys ∨ W ≤ B.entries.length
    · rw [ite_eq_left hk]; exact ite_eq_left hk
    · rw [ite_eq_right hk]; exact ite_eq_left (.inl (by simp [WriteSet.keys]))
  change stageEach (stageEach (stageEach B T [k]) T [k]) T [k] = _
  rw [h, h]

/-! ## Room

A buffer has room for the keys of `K` and for `n` more when its items, the
keys of `K` that it lacks, each once, and `n` are at most $W$. -/

section Room

variable {T : ObjectTable} {K : List Key} {n : Nat}

/-- Room for `K` and `n` more is room for `K'` and `m` more, when `K'` has
besides keys of `K` those of `xs`, which with `m` are at most `n`. -/
theorem room_subset {B : WriteSet} {K' xs : List Key} {m : Nat}
    (h : B.entries.length + (K.filter (· ∉ B.keys)).eraseDups.length + n ≤ W)
    (hs : ∀ k ∈ K', k ∈ K ∨ k ∈ xs) (hm : xs.length + m ≤ n) :
    B.entries.length + (K'.filter (· ∉ B.keys)).eraseDups.length + m ≤ W := by
  have hl := eraseDups_length_le (l := K'.filter (· ∉ B.keys))
    (m := (K.filter (· ∉ B.keys)).eraseDups ++ xs) fun k hk => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
      exact (hs k h1).elim (fun h' => List.mem_append_left _
        (List.mem_eraseDups.2 (List.mem_filter.2 ⟨h', h2⟩))) (List.mem_append_right _)
  rw [List.length_append] at hl
  omega

/-- In a buffer with room for `K`, the stagings of keys of `K` all succeed, and
leave the room for the rest. -/
theorem stageEach_keys {ks : List Key} (hs : ∀ k ∈ ks, k ∈ K) : ∀ {B : WriteSet},
    B.entries.length + (K.filter (· ∉ B.keys)).eraseDups.length + n ≤ W →
      (∀ k, k ∈ (stageEach B T ks).keys ↔ k ∈ B.keys ∨ k ∈ ks) ∧
        (stageEach B T ks).entries.length +
          (K.filter (· ∉ (stageEach B T ks).keys)).eraseDups.length + n ≤ W := by
  induction ks with
  | nil => exact fun h => ⟨fun k => ⟨.inl, fun h => h.elim id nofun⟩, h⟩
  | cons k ks ih =>
    intro B h
    replace ih := @ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rw [show k :: ks = [k] ++ ks from rfl, stageEach_append, stageEach_one]
    by_cases hk : k ∈ B.keys
    · rw [ite_eq_left (.inl hk)]
      refine ⟨fun x => ?_, (ih h).2⟩
      rw [(ih h).1, List.mem_append, List.mem_singleton]
      exact ⟨Or.imp_right .inr, fun h => h.elim .inl fun h => h.elim (fun e => .inl (e ▸ hk)) .inr⟩
    · have hl : (⟨B.entries ++ [(k, T.item k)]⟩ : WriteSet).entries.length =
        B.entries.length + 1 := List.length_append
      have hm : ∀ x, x ∈ (⟨B.entries ++ [(k, T.item k)]⟩ : WriteSet).keys ↔
        x ∈ B.keys ∨ x = k := by simp [WriteSet.keys]
      generalize (⟨B.entries ++ [(k, T.item k)]⟩ : WriteSet) = B' at hl hm ⊢
      have hc := (List.nodup_cons.2 ⟨fun h' : k ∈ (K.filter (· ∉ B'.keys)).eraseDups => by
          simpa [hm] using (List.mem_filter.1 (List.mem_eraseDups.1 h')).2,
        nodup_eraseDups _⟩).length_le_of_subset (l₂ := (K.filter (· ∉ B.keys)).eraseDups)
          fun x hx => List.mem_eraseDups.2 (List.mem_filter.2 (by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨hs _ List.mem_cons_self, by simpa using hk⟩
            · obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_eraseDups.1 hx)
              simp only [hm, decide_eq_true_eq, not_or] at h2
              exact ⟨h1, by simpa using h2.1⟩))
      rw [List.length_cons] at hc
      rw [ite_eq_right (by rintro (h' | h'); exacts [hk h', by omega])]
      obtain ⟨h1, h2⟩ := ih (B := B') (by omega)
      refine ⟨fun x => ?_, h2⟩
      rw [h1, hm, List.mem_append, List.mem_singleton, or_assoc]

end Room

/-! ## The buffer of the code -/

section Staged

variable {t : objects.ObjectTable} {T : ObjectTable} {ws ws₁ ws' : objects.WriteSet}
  {B : WriteSet} {ks ks' : List Key} {key : objects.WriteKey} {k : Key}

/-- No staging. -/
theorem staged_nil (hB : WriteSetRepr ws B) : Staged ws ws B T [] := ⟨hB, rfl⟩

theorem staged_len_le (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks) :
    ws.len.val ≤ ws'.len.val := by
  obtain ⟨es, he, -⟩ := stageEach_entries T ks B
  rw [← writeSetRepr_len hB, ← writeSetRepr_len h.1, he, List.length_append]
  exact Nat.le_add_right ..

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

/-- The items that the buffer holds after the stagings: those that it held,
and items under the staged keys. -/
theorem staged_items (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks) :
    ∃ xs, itemsOf ws' = itemsOf ws ++ xs ∧ ∀ x ∈ xs, keyOf x.1 ∈ ks := by
  obtain ⟨es, he, hs⟩ := stageEach_entries T ks B
  have ht : (itemsOf ws').take ws.len.val = itemsOf ws := by
    unfold itemsOf
    rw [List.take_take, Nat.min_eq_left (staged_len_le hB h)]; exact h.2
  refine ⟨(itemsOf ws').drop ws.len.val, by rw [← ht, List.take_append_drop], fun x hx => ?_⟩
  have hx' := List.mem_map_of_mem
    (f := fun x : objects.WriteKey × objects.WriteCopy => (keyOf x.1, copyOf x.2)) hx
  rw [List.map_drop, ← writeSetRepr_entries h.1, he, ← writeSetRepr_len hB,
    List.drop_left] at hx'
  exact (hs _ hx').1

theorem kept_of_staged (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks) : Kept ws ws' [] := by
  obtain ⟨xs, hx, -⟩ := staged_items hB h
  intro i k c hi
  refine ⟨c, ?_, fun _ => rfl⟩
  rw [hx, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
  exact hi

/-- Stagings of other keys than those of entries change no entry that a write
entry reads. -/
theorem staged_readEntry (hB : WriteSetRepr ws B) (h : Staged ws ws' B T ks)
    (hk : ∀ k ∈ ks, ∀ p i, k ≠ itemKey (.entry p i)) (p i : Nat) :
    readEntry t ws' p i = readEntry t ws p i := by
  obtain ⟨xs, hx, hs⟩ := staged_items hB h
  have hn : xs.find? (isEntry p i ·.1) = none := by
    rw [List.find?_eq_none]
    intro x hx' he
    by_cases hi : i < 2 ^ 32
    · rw [isEntry_eq hi, beq_iff_eq] at he
      exact hk _ (hs x hx') p i he
    · rw [isEntry_eq_false hi] at he
      cases he
  unfold readEntry
  rw [hx, List.find?_append, hn, Option.or_none]

/-- The relation of the capabilities past stagings of other keys than those of
entries. -/
theorem capsRepr_staged {C : capabilities.Tables} {s : Krepi.Spec.Capabilities.State}
    (h : Krepi.Statements.Ipc.Caps.StateRepr C t ws B s) (hw : Staged ws ws' B (tableOf t) ks)
    (hk : ∀ k ∈ ks, ∀ p i, k ≠ itemKey (.entry p i)) :
    Krepi.Statements.Ipc.Caps.StateRepr C t ws' (stageEach B (tableOf t) ks) s where
  toTablesRepr := by
    rw [show readEntry t ws' = readEntry t ws from
      funext fun p => funext fun i => staged_readEntry h.buffer_eq hw hk p i]
    exact h.toTablesRepr
  buffer_eq := hw.1
  buffer_shaped := stageEach_wellFormed h.buffer_shaped ks
  objects_eq := (stageEach_result ..).trans h.objects_eq
  changes_shaped := by
    obtain ⟨es, he, -⟩ := stageEach_entries (tableOf t) ks B
    refine ⟨h.changes_shaped.1, h.changes_shaped.2.1, fun k hk => ?_⟩
    rw [WriteSet.keys, he, List.map_append]
    exact List.mem_append_left _ (h.changes_shaped.2.2 k hk)

end Staged

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
