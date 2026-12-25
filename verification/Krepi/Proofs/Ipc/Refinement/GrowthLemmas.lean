module

public import Krepi.Proofs.Ipc.Refinement.RelationLemmas
public import Krepi.Proofs.Ipc.Refinement.BufferLemmas
import Krepi.Proofs.Ipc.Refinement.StagedLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the growth of the buffer

How a write set grows while an entry runs, in steps that compose (`Grown.trans`,
`Staging.trans`): the staging of one key (`stage_step`) and that of the keys of an
assumption or of the ledger (`staged_of`). `Grown.room` gives the room for the next
step from the premise `Room` of the entry, whatever was staged in between, since a
key counts once. The copies go over to a buffer with more keys (`IpcHeld.mono` and
the others, with `Grown.sub`), and `Grown.stages` and `Grown.exactKeys` give the
keys that the statements name.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Objects (Key ObjectTable WriteSet W)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (keyOf tableOf)
open Krepi.Statements.Ipc.Caps (itemsOf keysOf Kept)
open Krepi.Proofs.Objects Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

variable {t : objects.ObjectTable} {ws ws' ws₁ ws₂ : objects.WriteSet} {A : ObjectTable}
  {B B' B₁ B₂ : WriteSet} {K K' L L' M ks ks' changed : List Key} {m n : Nat}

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

/-- The room that is left in the buffer `B₁`, which is `B` with the keys `L`: for
keys of `K` and of `L`, when the keys of `L` beyond `K` are among `M`. -/
theorem room_of_grown (hR : Room B K n) (hd : B₁.keys.Nodup)
    (hL : ∀ k, k ∈ B₁.keys ↔ k ∈ B.keys ∨ k ∈ L) (hs : ∀ k ∈ L, k ∈ B.keys ∨ k ∈ K ∨ k ∈ M)
    (hk : ∀ k ∈ ks, k ∈ B.keys ∨ k ∈ K ∨ k ∈ L) (hn : M.length + m ≤ n) : Room B₁ ks m := by
  have hl : ∀ C : WriteSet, C.entries.length = C.keys.length := fun C => (List.length_map _).symm
  have hnd : (B₁.keys ++ (ks.filter (· ∉ B₁.keys)).eraseDups).Nodup :=
    List.nodup_append.2 ⟨hd, nodup_eraseDups _, fun a ha b hb e => by
      simp only [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hb
      exact hb.2 (e ▸ ha)⟩
  have h := hnd.length_le_of_subset (l₂ := B.keys ++ (K.filter (· ∉ B.keys)).eraseDups ++ M)
    fun x hx => by
      simp only [List.mem_append, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hx ⊢
      have h₁ := hL x
      have h₂ := hs x
      have h₃ := hk x
      tauto
  simp only [List.length_append] at h
  simp only [Room, newKeys, hl] at hR ⊢
  omega

/-! ## Growth -/

theorem Buffered.keysOf (h : Buffered t ws B) : Caps.keysOf ws = B.keys :=
  (writeSetRepr_keysOf h.repr).symm

/-- No key is lost. -/
theorem Grown.sub (h : Grown t ws ws' B B' L changed) : ∀ k ∈ B.keys, k ∈ B'.keys :=
  fun k hk => (h.keys k).2 (.inl hk)

/-- `room_of_grown` after a growth. -/
theorem Grown.room (h : Grown t ws ws₁ B B₁ L changed) (hR : Room B K n)
    (hs : ∀ k ∈ L, k ∈ B.keys ∨ k ∈ K ∨ k ∈ M) (hk : ∀ k ∈ ks, k ∈ B.keys ∨ k ∈ K ∨ k ∈ L)
    (hn : M.length + m ≤ n) : Room B₁ ks m :=
  room_of_grown hR h.buffered.formed.2.1 h.keys hs hk hn

theorem Grown.trans (h : Grown t ws ws₁ B B₁ L ks) (h' : Grown t ws₁ ws₂ B₁ B₂ L' ks') :
    Grown t ws ws₂ B B₂ (L ++ L') (ks ++ ks') :=
  ⟨h'.buffered, fun k => by rw [h'.keys, h.keys, List.mem_append, or_assoc],
    kept_trans (kept_mono h.kept fun _ => List.mem_append_left _)
      (kept_mono h'.kept fun _ => List.mem_append_right _)⟩

theorem Staging.trans (h : Staging t ws ws₁ B B₁ L) (h' : Staging t ws₁ ws₂ B₁ B₂ L') :
    Staging t ws ws₂ B B₂ (L ++ L') :=
  ⟨h.toGrown.trans h'.toGrown, h'.result.trans h.result⟩

/-- Keys that the buffer holds change nothing. -/
theorem Staging.held (h : Buffered t ws B) (hL : ∀ k ∈ L, k ∈ B.keys) : Staging t ws ws B B L :=
  ⟨⟨h, fun k => ⟨.inl, fun hk => hk.elim id (hL k)⟩, kept_refl ws _⟩, rfl⟩

theorem Staging.refl (h : Buffered t ws B) : Staging t ws ws B B [] :=
  .held h fun _ hk => absurd hk List.not_mem_nil

theorem Staging.congr (h : Staging t ws ws' B B' L) (hL : ∀ k, k ∈ L ↔ k ∈ L') :
    Staging t ws ws' B B' L' :=
  ⟨⟨h.buffered, fun k => by rw [h.keys, hL], h.kept⟩, h.result⟩

/-! ## The staging of one key -/

/-- With room for it, a key is staged. -/
theorem stage_of_room {k : Key} (h : Room B [k] 0) :
    ∃ B', B.stage A k = .ok B' ∧ ∀ x, x ∈ B'.keys ↔ x ∈ B.keys ∨ x ∈ [k] := by
  by_cases hm : k ∈ B.keys
  · refine ⟨B, by simp only [WriteSet.stage, List.contains_iff_mem.2 hm, ↓reduceIte],
      fun x => ⟨.inl, fun hx => hx.elim id fun hx => ?_⟩⟩
    rw [List.mem_singleton.1 hx]; exact hm
  · have hl : ¬ W ≤ B.entries.length := by
      simp [Room, newKeys, hm, List.eraseDups_cons] at h; omega
    refine ⟨⟨B.entries ++ [(k, A.item k)]⟩, ?_, fun x => ?_⟩
    · simp only [WriteSet.stage, List.contains_iff_mem, hm, hl, ↓reduceIte]
    · simp only [WriteSet.keys, List.map_append, List.mem_append, List.map_cons, List.map_nil]

/-- `WriteSet::stage` of the key `K` of the specification. -/
theorem stage_step (hU : Usize64) (hb : Buffered t ws B) (k : objects.WriteKey) (K : Key)
    (hK : keyOf k = K) (hR : Room B [K] 0) :
    ∃ ws' B', objects.write_set.WriteSet.stage ws t k = ok (.Ok (), ws') ∧
      Staging t ws ws' B B' [K] := by
  subst hK
  rw [stage_eq ws t k hU, hb.keysOf]
  by_cases hm : keyOf k ∈ B.keys
  · rw [ite_eq_left hm]
    exact ⟨ws, B, rfl, .held hb fun x hx => by rw [List.mem_singleton.1 hx]; exact hm⟩
  · obtain ⟨B', hs, hk⟩ := stage_of_room (A := tableOf t) hR
    have hl : ws.len.val < 64 := by
      rcases stage_ok hs with h | h
      · exact absurd h.1 hm
      · rw [← writeSetRepr_len hb.repr]; exact h.2.1
    obtain ⟨B₁, hr, hs₁⟩ := writeSetRepr_push hb.repr t hl (hb.keysOf ▸ hm)
    cases hs.symm.trans hs₁
    rw [ite_eq_right hm, ite_eq_right (Nat.not_le.2 hl)]
    exact ⟨_, B', rfl, ⟨⟨hr, stage_wellFormed hb.formed hs⟩, hk, kept_pushItem t hl k _⟩,
      stage_result hs⟩

/-! ## The staging of the keys of a list -/

theorem stageEach_formed (hB : B.WellFormed A) (ks : List Key) :
    (Ledger.stageEach B A ks).WellFormed A ∧
      (Ledger.stageEach B A ks).result A = B.result A := by
  induction ks generalizing B with
  | nil => exact ⟨hB, rfl⟩
  | cons k ks ih =>
    simp only [Ledger.stageEach, List.foldl_cons] at ih ⊢
    cases hs : B.stage A k with
    | error e => exact ih hB
    | ok B' => rw [← stage_result hs]; exact ih (stage_wellFormed hB hs)

/-- With room for them, all keys of the list are staged. -/
theorem stageEach_keys (hB : B.WellFormed A) (hR : Room B ks 0) :
    ∀ k, k ∈ (Ledger.stageEach B A ks).keys ↔ k ∈ B.keys ∨ k ∈ ks := by
  induction ks generalizing B with
  | nil => exact fun k => (or_iff_left List.not_mem_nil).symm
  | cons a ks ih =>
    obtain ⟨B', hs, hk⟩ := stage_of_room (A := A) (Room.mono (K' := [a]) hR (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact .inr List.mem_cons_self) (Nat.le_refl 0))
    have hB' := stage_wellFormed hB hs
    have h := ih hB' (room_of_grown (M := []) hR hB'.2.1 hk
      (fun x hx => .inr (.inl (List.mem_singleton.1 hx ▸ List.mem_cons_self)))
      (fun x hx => .inr (.inl (List.mem_cons_of_mem _ hx))) (Nat.le_refl 0))
    intro k
    have he : Ledger.stageEach B A (a :: ks) = Ledger.stageEach B' A ks := by
      simp only [Ledger.stageEach, List.foldl_cons, hs]
    rw [he, h, hk, List.mem_singleton, List.mem_cons, or_assoc]

/-- A buffer whose first items are those of another keeps them. -/
theorem kept_of_prefix (h : (ws'.keys.val.zip ws'.copies.val).take ws.len.val =
      (ws.keys.val.zip ws.copies.val).take ws.len.val) (hl : ws.len.val ≤ ws'.len.val) :
    Kept ws ws' changed := by
  have he : itemsOf ws = (itemsOf ws').take ws.len.val := by
    rw [itemsOf, itemsOf, List.take_take, Nat.min_eq_left hl]; exact h.symm
  intro i k c hi
  rw [he, List.getElem?_take] at hi
  split at hi
  · exact ⟨c, hi, fun _ => rfl⟩
  · cases hi

/-- What the assumptions and the ledger say of the buffer, as a step. -/
theorem staged_of (hb : Buffered t ws B) (h : Ledger.Staged ws ws' B (tableOf t) ks)
    (hR : Room B ks 0) : Staging t ws ws' B (Ledger.stageEach B (tableOf t) ks) ks := by
  have hf := stageEach_formed hb.formed ks
  have hk := stageEach_keys hb.formed hR
  refine ⟨⟨⟨h.1, hf.1⟩, hk, kept_of_prefix h.2 ?_⟩, hf.2⟩
  have := hb.formed.2.1.length_le_of_subset fun x hx => (hk x).2 (.inl hx)
  rw [← writeSetRepr_len hb.repr, ← writeSetRepr_len h.1]
  simpa only [WriteSet.keys, List.length_map] using this

/-! ## The keys that a statement names -/

/-- The keys of the growth are those of `named` and the thread slots `near`. -/
theorem Grown.stages (h : Grown t ws ws' B B' L changed) (hb : Buffered t ws B)
    {named : List Key} (near : List Nat) (hn : near.length ≤ n)
    (hL : ∀ k, k ∈ B.keys ∨ k ∈ L ↔ k ∈ B.keys ∨ k ∈ named ∨ ∃ i ∈ near, k = T i) :
    Stages ws ws' named n :=
  ⟨near, hn, fun k => by rw [h.buffered.keysOf, hb.keysOf, h.keys, hL]⟩

/-- The keys of a write set that began empty. -/
theorem Grown.exactKeys (h : Grown t ws ws' .empty B' L changed) {named : List Key}
    (hL : ∀ k, k ∈ L ↔ k ∈ named) : ∀ k, k ∈ keysOf ws' ↔ k ∈ named := fun k => by
  rw [h.buffered.keysOf, h.keys, hL]
  exact or_iff_right List.not_mem_nil

/-! ## The copies of a buffer with more keys -/

theorem IpcHeld.mono {c : ipc.IpcCopies} (h : IpcHeld c K) (hs : ∀ k ∈ K, k ∈ K') :
    IpcHeld c K' :=
  { h with
    endpoint_key := fun i hi => hs _ (h.endpoint_key i hi)
    reply_key := fun i hi => hs _ (h.reply_key i hi) }

theorem WaitsHeld.mono {wc : waits.WaitCopies} (h : WaitsHeld wc B)
    (hs : ∀ k ∈ B.keys, k ∈ B'.keys) : WaitsHeld wc B' :=
  ⟨h.shaped, fun i hi => hs _ (h.staged.1 i hi), fun i hi => hs _ (h.staged.2 i hi)⟩

theorem RunHeld.mono {q : scheduler.RunQueues} (h : RunHeld q B)
    (hs : ∀ k ∈ B.keys, k ∈ B'.keys) : RunHeld q B' :=
  ⟨h.shaped, fun i hi => hs _ (h.staged i hi)⟩

theorem LedgerHeld.mono {l : ledger.Ledger} (h : LedgerHeld l B)
    (hs : ∀ k ∈ B.keys, k ∈ B'.keys) : LedgerHeld l B' :=
  fun i hi => hs _ (h i hi)

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
