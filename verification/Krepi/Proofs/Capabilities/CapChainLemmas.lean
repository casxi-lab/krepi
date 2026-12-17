module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: lemmas about the sibling chains

`State.chainFrom` follows the live next siblings from a reference, at most a
bound of them. The lemmas:

- the elements of a chain are live (`live_of_mem_chainFrom`), a chain is at
  most its bound long (`length_chainFrom_le`) and grows with it
  (`mem_chainFrom_mono`); a chain shorter than its bound has ended
  (`chainFrom_eq_of_lt`);
- on a well-formed state where the links match, a chain with a bound of at
  most one more than the filled entries repeats no reference
  (`chainFrom_nodup`), so it holds at most the filled entries
  (`length_chainFrom_le_filled`) and a larger bound than the filled entries
  gives the same chain (`chainFrom_stable`): the acyclicity that
  `State.linkOk` states, bounded by the filled count;
- two states whose live references and next siblings agree, but for one
  reference that no live entry has as its next sibling, have the same chains
  from every other reference (`chainFrom_congr`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapChainLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas

theorem chainFrom_zero (s : State) (q : EntryRef) : s.chainFrom q 0 = [] := rfl

theorem chainFrom_succ (s : State) (q : EntryRef) (n : Nat) :
    s.chainFrom q (n + 1) = if s.live q then q :: s.chainFrom (s.entryOf q).next n else [] := rfl

theorem chainFrom_of_live {s : State} {q : EntryRef} (h : s.live q = true) (n : Nat) :
    s.chainFrom q (n + 1) = q :: s.chainFrom (s.entryOf q).next n := by
  simp [chainFrom_succ, h]

theorem chainFrom_of_not_live {s : State} {q : EntryRef} (h : s.live q = false) (n : Nat) :
    s.chainFrom q n = [] := by
  cases n <;> simp [State.chainFrom, h]

theorem live_of_mem_chainFrom {s : State} {q x : EntryRef} {n : Nat}
    (h : x ∈ s.chainFrom q n) : s.live x = true := by
  induction n generalizing q with
  | zero => simp [State.chainFrom] at h
  | succ n ih =>
    by_cases hl : s.live q = true
    · rw [chainFrom_of_live hl, List.mem_cons] at h
      rcases h with rfl | h
      · exact hl
      · exact ih h
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hl)] at h; simp at h

theorem length_chainFrom_le (s : State) (q : EntryRef) (n : Nat) :
    (s.chainFrom q n).length ≤ n := by
  induction n generalizing q with
  | zero => simp [State.chainFrom]
  | succ n ih =>
    by_cases hl : s.live q = true
    · rw [chainFrom_of_live hl, List.length_cons]; have := ih (s.entryOf q).next; omega
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hl)]; simp

theorem mem_chainFrom_mono {s : State} {q x : EntryRef} {n m : Nat} (hnm : n ≤ m)
    (h : x ∈ s.chainFrom q n) : x ∈ s.chainFrom q m := by
  induction n generalizing q m with
  | zero => simp [State.chainFrom] at h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hl : s.live q = true
    · rw [chainFrom_of_live hl, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (ih (by omega) h)
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hl)] at h; simp at h

/-- A chain that holds at most `n` references with the bound `n + 1` has
ended within `n`. -/
theorem chainFrom_succ_of_length {s : State} {q : EntryRef} {n : Nat}
    (h : (s.chainFrom q (n + 1)).length ≤ n) : s.chainFrom q (n + 1) = s.chainFrom q n := by
  induction n generalizing q with
  | zero =>
    have : s.chainFrom q (0 + 1) = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    rw [this]; rfl
  | succ n ih =>
    by_cases hl : s.live q = true
    · rw [chainFrom_of_live hl, List.length_cons] at h
      rw [chainFrom_of_live hl, chainFrom_of_live hl, ih (by omega)]
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hl),
        chainFrom_of_not_live (Bool.eq_false_iff.2 hl)]

/-- A chain shorter than its bound has ended. -/
theorem chainFrom_succ_of_lt {s : State} {q : EntryRef} {n : Nat}
    (h : (s.chainFrom q n).length < n) : s.chainFrom q (n + 1) = s.chainFrom q n := by
  induction n generalizing q with
  | zero => simp at h
  | succ n ih =>
    by_cases hl : s.live q = true
    · rw [chainFrom_of_live hl, List.length_cons] at h
      rw [chainFrom_of_live hl, chainFrom_of_live hl, ih (by omega)]
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hl),
        chainFrom_of_not_live (Bool.eq_false_iff.2 hl)]

theorem chainFrom_eq_of_lt {s : State} {q : EntryRef} {n : Nat}
    (h : (s.chainFrom q n).length < n) {m : Nat} (hm : n ≤ m) : s.chainFrom q m = s.chainFrom q n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    rw [← Nat.add_assoc, chainFrom_succ_of_lt (by rw [ih']; omega), ih']

/-- On a well-formed state where the links match, a chain with a bound of at
most one more than the filled entries repeats no reference. -/
theorem chainFrom_nodup {s : State} (hl : s.LinksMatch) :
    ∀ n, n ≤ s.filledCount + 1 → ∀ q, (s.chainFrom q n).Nodup := by
  intro n
  induction n with
  | zero => intro _ q; exact List.nodup_nil
  | succ n ih =>
    intro hn q
    by_cases hq : s.live q = true
    · rw [chainFrom_of_live hq, List.nodup_cons]
      refine ⟨?_, ih (by omega) _⟩
      intro hmem
      obtain ⟨e, -, hf, hc, href, he⟩ := live_cell hq
      have hlk := hl _ hc hf
      simp only [State.linkOk, Bool.and_eq_true, Bool.not_eq_true'] at hlk
      have h2 := hlk.2
      simp only [href] at h2
      have hm := mem_chainFrom_mono (m := s.filledCount) (by omega) hmem
      rw [he] at hm
      simp [hm] at h2
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hq)]; exact List.nodup_nil

theorem length_chainFrom_le_filled {s : State} (hl : s.LinksMatch) {n : Nat}
    (hn : n ≤ s.filledCount + 1) (q : EntryRef) : (s.chainFrom q n).length ≤ s.filledCount := by
  have hnd := chainFrom_nodup hl n hn q
  have hsub : s.chainFrom q n ⊆ s.filledCells.map Cell.ref := by
    intro x hx
    obtain ⟨e, -, hf, hc, href, -⟩ := live_cell (live_of_mem_chainFrom hx)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hc, hf⟩, href⟩
  have := hnd.length_le_of_subset hsub
  rwa [List.length_map, State.filledCells, ← List.countP_eq_length_filter,
    ← filledCount_cells] at this

/-- On a state where the links match, a bound above the filled entries gives
the chain of the filled count. -/
theorem chainFrom_stable {s : State} (hl : s.LinksMatch) (q : EntryRef) {m : Nat}
    (hm : s.filledCount ≤ m) : s.chainFrom q m = s.chainFrom q s.filledCount := by
  have h1 := length_chainFrom_le_filled hl (Nat.le_refl _) q
  have h2 := chainFrom_succ_of_length h1
  rcases Nat.lt_or_eq_of_le hm with hlt | rfl
  · have h3 : (s.chainFrom q (s.filledCount + 1)).length < s.filledCount + 1 := by omega
    rw [chainFrom_eq_of_lt h3 hlt, h2]
  · rfl

/-- Two states whose liveness agrees but at `R`, whose live entries have the
same next siblings and none of them `R`, have the same chains from every
reference other than `R`. -/
theorem chainFrom_congr {s s' : State} {R : EntryRef}
    (hlive : ∀ x, x ≠ R → s'.live x = s.live x)
    (hnext : ∀ x, s.live x = true → (s'.entryOf x).next = (s.entryOf x).next)
    (hR : ∀ x, s.live x = true → (s.entryOf x).next ≠ R) :
    ∀ n q, q ≠ R → s'.chainFrom q n = s.chainFrom q n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    rw [chainFrom_succ, chainFrom_succ, hlive q hq]
    by_cases hl : s.live q = true
    · simp only [hl, ite_true, hnext q hl, ih _ (hR q hl)]
    · simp [hl]

end Krepi.Proofs.Capabilities.CapChainLemmas
