module

public import Krepi.Proofs.Vm.RangeLemmas
public import Krepi.SpecProperties.Loader.Invariants
import Krepi.Proofs.Loader.PlanLemmas
import Krepi.Proofs.Loader.StepLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: lemmas about the images of the loading component

- `segments_below`: with limits that the boot accepts, the image window ends at or below the VM
  window, and so does every segment of a plan;
- `child_tables`: such an image leaves two tables of a child to its VM window;
- `outOfTables_of_commit`: a commit refused with `OutOfTables` is one whose tables are too many;
- `newTables_le_two`: a range within one 2 MiB slot needs two tables at most.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.ImageLemmas

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Vm.RangeLemmas

/-- The segments of a plan that the steps form with accepted limits, and the image window, end at
or below the start of the VM window. -/
theorem segments_below {plan : Option Loader.Plan} {b : Loader.Boot} {l : Loader.Limits}
    (h : Loader.validate plan (.limits b) l = .ok (.limits l)) :
    l.top ≤ WINDOW.start ∧ ∀ p : Loader.Plan, Loader.Plan.Reachable l p → ∀ t ∈ p.segments,
      t.memoryEnd ≤ WINDOW.start := by
  obtain ⟨-, c, -⟩ := Krepi.Proofs.Loader.limits_ok h
  have top : l.top ≤ WINDOW.start := by
    have := c.1.2
    simp only [Loader.Limits.top, Loader.IMAGE_BASE, Loader.PAGE, WINDOW, VM_START]
    omega
  refine ⟨top, fun p hp t ht => ?_⟩
  have := ((Krepi.Proofs.Loader.reachable_holds hp).2.2.1 t ht).2
  simp only [Loader.Limits.top, Loader.IMAGE_BASE, Loader.PAGE] at top
  simp only [Loader.Segment.memoryEnd]
  omega

/-- The tables of the lower kernel set and of the largest image leave two tables of a segment. -/
theorem child_tables {plan : Option Loader.Plan} {b : Loader.Boot} {l : Loader.Limits} {k : Nat}
    (h : Loader.validate plan (.limits b) l = .ok (.limits l)) (hk : k + b.tables.toNat = 32) :
    k + 1 + (l.imageWindowPages.toNat + 511) / 512 + 2 ≤ 32 := by
  have := (Krepi.Proofs.Loader.limits_ok h).2.2.2.1
  omega

/-- An error of a sequence is that of its first part, or of the rest after a success. -/
private theorem bind_error {α β : Type} {x : Except Error α} {f : α → Except Error β} {e : Error}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => exact .inl (congrArg _ (Except.error.inj h))
  | ok a => exact .inr ⟨a, rfl, h⟩

private theorem ofObject_ne (e : Objects.ObjectError) : Error.ofObject e ≠ .outOfTables := by
  cases e <;> nofun

private theorem checkRange_ne {a n : UInt64} : checkRange WINDOW a n ≠ .error .outOfTables := by
  unfold checkRange checkAlignment
  by_cases ha : a.toNat % PageTables.PAGE_SIZE = 0 <;>
    simp only [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
      ite_true, ite_false]
  · repeat' split
    all_goals nofun
  · nofun

/-- A commit refused with `OutOfTables` has passed the checks of the range, and the tables in use
with those that it needs are more than a segment has. -/
theorem outOfTables_of_commit {s : State} {p : ObjectRef} {a n : UInt64} {armed : Bool}
    (h : s.commit p a n armed = .error .outOfTables) : checkRange WINDOW a n = .ok () ∧
      TABLES_PER_SPACE < (s.spaceAt p.slot.toNat).tables +
        (s.spaceAt p.slot.toNat).head.newTables a.toNat n.toNat := by
  unfold State.commit at h
  obtain h | ⟨⟨⟩, h1, h⟩ := bind_error h
  · exact absurd h checkRange_ne
  refine ⟨h1, ?_⟩
  obtain h | ⟨i, hi, h⟩ := bind_error h
  · unfold State.resolve at h
    split at h
    · nomatch h
    · exact absurd (Except.error.inj h) (ofObject_ne _)
  have : i = p.slot.toNat := by
    unfold State.resolve at hi
    split at hi
    · exact (Except.ok.inj hi).symm
    · nomatch hi
  subst this
  obtain h | ⟨r, -, h⟩ := bind_error h
  · unfold Regions.checkRegion at h
    repeat' split at h
    all_goals nomatch h
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold Region.checkLive at h; split at h <;> nomatch h
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold Regions.checkIdle at h; split at h <;> nomatch h
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold Space.checkNoneCommitted at h; split at h <;> nomatch h
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold State.checkQuota at h
    cases e : (s.recordAt p.slot.toNat).check .committedPages n <;>
      simp only [e, Except.mapError, Except.error.injEq, reduceCtorEq] at h
    exact absurd h (ofObject_ne _)
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold State.checkCap at h; split at h <;> nomatch h
  obtain h | ⟨⟨⟩, -, h⟩ := bind_error h
  · unfold Space.checkTables at h
    split at h
    · nomatch h
    · next h' => exact Nat.not_le.mp h'
  obtain h | ⟨top, -, h⟩ := bind_error h
  · unfold Pool.checkFree at h
    repeat' split at h
    all_goals nomatch h
  obtain h | ⟨t, -, h⟩ := bind_error h
  · unfold State.count at h
    split at h
    · nomatch h
    · exact absurd (Except.error.inj h) (ofObject_ne _)
  cases armed <;> nomatch h

/-- A range within one 2 MiB slot has one new slot at most, and needs at most the level 2 table of
the window with it. -/
theorem newTables_le_two (h : Regions) {a n : Nat} (hn : a % 0x200000 + 4096 * n ≤ 0x200000) :
    h.newTables a n ≤ 2 := by
  have one : (h.newSlots a n).length ≤ 1 := by
    have nd := newSlots_nodup h a n
    have same : ∀ k ∈ h.newSlots a n, k = slotOf (pageOf a) := by
      intro k hk
      obtain ⟨⟨p, h1, h2, rfl⟩, -⟩ := mem_newSlots.1 hk
      simp only [slotOf, pageOf, PageTables.PAGE_SIZE, PageTables.ENTRIES] at *
      have : p / 512 = a / 4096 / 512 := by omega
      rw [this]
    match hl : h.newSlots a n with
    | [] => simp
    | [_] => simp
    | k :: k' :: rest =>
      rw [hl] at nd same
      have := (same k (by simp)).trans (same k' (by simp)).symm
      simp [this] at nd
  unfold Regions.newTables
  split <;> omega

end Krepi.Proofs.Vm.ImageLemmas
