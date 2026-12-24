module

public import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: the deletions of a step of a teardown

The specification deletes the filled entries of the slots of a step one after
the other, each on the state that the one before it left. The code chooses
all of them on the state before the step, each with the nearest live ancestor
that the deletions before it leave (`planClose`, `leftOf_eq`). The two are the
same deletions (`closeBatch_deletes`):
an earlier deletion of the step changes of a later entry neither whether it
is filled nor its generation or path, and takes from the live ancestors only
the deleted entries. None of them fails, since the owners of the objects are
known (`Closable`).
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The state between the deletions -/

/-- What the deletions of a teardown take, and keep. -/
structure Closable (s : State) : Prop where
  wf : s.WellFormed
  holds : s.Holds
  table : s.objects.WellFormed
  covers : CreditCovers s.objects
  known : OwnersKnown s.objects

theorem Closable.removable {s : State} (h : Closable s) {p i : Nat} {e : Entry}
    (he : s.entry? p i = some e) (hf : e.filled = true) : Removable s p i e where
  wf := h.wf
  entry := he
  filled := hf
  links := h.holds.2.2.2.1
  usage := h.holds.2.2.2.2.2.2.2.2.1
  table := h.table
  covers := Or.inl h.covers

/-- The deletion of a filled entry succeeds and leaves such a state. -/
theorem Closable.remove {s : State} (h : Closable s) {p i : Nat} {e : Entry}
    (he : s.entry? p i = some e) (hf : e.filled = true) :
    ∃ u, s.remove p i = .ok u ∧ Closable u := by
  obtain ⟨u, hu, hK⟩ := remove_succeeds (h.removable he hf) h.known
  exact ⟨u, hu, remove_wellFormed h.wf hu, remove_holds h.wf h.holds hu, hK.wf,
    hK.covers h.covers, hK.known h.known⟩

/-- A filled entry in the view of a process is an entry of its table, named by
the reference at its generation. -/
theorem teardown_view {s : State} {process : ObjectRef} {i : Nat} (hw : s.WellFormed)
    (hf : (s.view process i).filled = true) :
    i < s.slots ∧ s.entry? process.slot.toNat i = some (s.view process i) ∧
      (s.view process i).ref process.slot.toNat i = refAt process i (s.view process i).generation ∧
      (UInt16.ofNat i).toNat = i := by
  have he : s.entry? process.slot.toNat i = some (s.view process i) ∧
      (s.view process i).epoch = process.generation := by
    unfold State.view at hf ⊢
    cases hx : s.entry? process.slot.toNat i with
    | none => rw [hx] at hf; cases hf
    | some x =>
      rw [hx] at hf
      simp only at hf ⊢
      split at hf
      · rename_i h; rw [ite_eq_left h]; exact ⟨rfl, beq_iff_eq.1 h⟩
      · cases hf
  have hi := (entry?_lt hw he.1).2
  refine ⟨hi, he.1, ?_, toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw))⟩
  unfold Entry.ref refAt
  rw [he.2, UInt32.ofNat_toNat]

/-- A deletion changes the entry of another slot of the table only in its links
and its `moving`. -/
theorem teardown_keep {s u : State} {process : ObjectRef} {i j : Nat} {e : Entry}
    (h : At s process.slot.toNat i e) (hu : s.remove process.slot.toNat i = .ok u) (hj : j ≠ i) :
    Keep (s.view process j) (u.view process j) := by
  have he : u.entry? process.slot.toNat j =
      (rmState s process.slot.toNat i e).entry? process.slot.toNat j := by
    rw [entry?_of_tables (tables_remove h hu).1]
    exact entry?_setEntry_ne _ _ (Or.inr hj)
  unfold State.view
  rw [he]
  rcases (kept_rmState s process.slot.toNat i e).cases process.slot.toNat j with
    ⟨h1, h2⟩ | ⟨x, y, h1, h2, k⟩
  · rw [h1, h2]; exact keep_refl _
  · rw [h1, h2]
    simp only [k.2.2.1]
    split
    · exact k
    · exact keep_refl _

/-! ## The plan -/

/-- What `t` keeps of `s` once the entries of `gone`, of slots below `i` of the
table of `process`, are deleted: the number of slots, the live references but
those of `gone`, and the entries of the table from slot `i` on but for their
links and `moving`. -/
structure ClosedTo (s t : State) (process : ObjectRef) (i : Nat) (gone : List EntryRef) : Prop where
  slots : t.slots = s.slots
  live : ∀ y, t.live y = (s.live y && decide (y ∉ gone))
  view : ∀ j, i ≤ j → Keep (s.view process j) (t.view process j)

/-- The ancestor of the plan is the nearest live one when its deletion starts. -/
theorem leftOf_eq {s t : State} {gone : List EntryRef}
    (h : ∀ y, t.live y = (s.live y && decide (y ∉ gone))) (path : List EntryRef) :
    leftOf s path gone = t.nearest path := by
  unfold leftOf State.nearest
  rw [List.find?_filter]
  congr 2
  funext y
  rw [h]
  cases s.live y <;> simp

theorem closeBatch_plan {s : State} {process : ObjectRef} : ∀ (k i : Nat) (gone : List EntryRef)
    (t : State), Closable t → ClosedTo s t process i gone →
      ∃ u ks, Deletes t (planClose s process i k gone) u ks ∧
        t.closeBatch process (List.range' i (min k (s.slots - i))) = .ok (u, ks)
  | 0, _, _, t, _, _ => ⟨t, [], .nil t, by rw [Nat.zero_min]; rfl⟩
  | k + 1, i, gone, t, hc, h => by
    have hk := h.view i (Nat.le_refl i)
    unfold planClose
    simp only
    cases hf : (s.view process i).filled
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨u, ks, h1, h2⟩ := closeBatch_plan k (i + 1) gone t hc
        ⟨h.slots, h.live, fun j hj => h.view j (by omega)⟩
      refine ⟨u, ks, .skip rfl h1, ?_⟩
      by_cases hi : i < s.slots
      · rw [show min (k + 1) (s.slots - i) = min k (s.slots - (i + 1)) + 1 by omega, List.range'_succ]
        simp only [State.closeBatch, hk.filled, hf, Bool.false_eq_true, ite_false]
        exact h2
      · rw [show min (k + 1) (s.slots - i) = 0 by omega]
        rw [show min k (s.slots - (i + 1)) = 0 by omega] at h2
        exact h2
    · simp only [ite_true]
      have hf' : (t.view process i).filled = true := hk.filled.trans hf
      obtain ⟨hi, he, hr, hs⟩ := teardown_view hc.wf hf'
      have hR := hc.removable he hf'
      obtain ⟨t', hrm, hc'⟩ := hc.remove he hf'
      rw [leftOf_eq h.live, ← hk.path, ← hk.2.1]
      have h' : ClosedTo s t' process (i + 1)
          (refAt process i (t.view process i).generation :: gone) := by
        refine ⟨Eq.trans ?_ h.slots, fun y => ?_, fun j hj => (h.view j (by omega)).trans
          (teardown_keep hR.toAt hrm (by omega))⟩
        · unfold State.slots; rw [(tables_remove hR.toAt hrm).2]
        · rw [live_remove hR.toAt hrm, h.live, hr, Bool.and_assoc]
          congr 1
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.mem_cons, not_or]
          exact and_comm
      obtain ⟨u, ks, h1, h2⟩ := closeBatch_plan k (i + 1) _ t' hc' h'
      refine ⟨u, t.removeKeys process.slot.toNat i ++ ks, ?_, ?_⟩
      · have hd := Deletes.delete (s := t) (r := refAt process i (t.view process i).generation)
          (by rw [← hr]; exact hR.live)
          (by rw [deref?_eq]; simp only [refAt, hs]; exact he)
          (by simp only [refAt, hs]; exact hR) rfl
          (by simp only [refAt, hs]; exact hrm) h1
        simp only [refAt, hs] at hd ⊢
        exact hd
      · rw [h.slots] at hi
        rw [show min (k + 1) (s.slots - i) = min k (s.slots - (i + 1)) + 1 by omega, List.range'_succ]
        simp only [State.closeBatch, hf', ite_true]
        rw [cap_bind_ok]
        refine ⟨t', hrm, ?_⟩
        rw [cap_bind_ok]
        exact ⟨(u, ks), h2, rfl⟩

/-- The deletions of a step of a teardown: those that the code plans on the
state before the step, one after the other, are those of the specification. -/
theorem closeBatch_deletes {s : State} (h : Closable s) (process : ObjectRef) (n : Nat) :
    ∃ u ks, Deletes s (planClose s process n 4 []) u ks ∧
      s.closeBatch process (s.batch n) = .ok (u, ks) :=
  closeBatch_plan 4 n [] s h ⟨rfl, fun y => by simp, fun _ _ => keep_refl _⟩

end Krepi.Proofs.Capabilities.Refinement
