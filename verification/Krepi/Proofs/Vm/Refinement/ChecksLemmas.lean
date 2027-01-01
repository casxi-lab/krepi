module

public import Krepi.Proofs.Vm.Refinement.RowsLemmas
public import Krepi.Statements.Vm.Representation
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.RangeLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the checks of the arguments, of the cursor and of the phase

Checks of `vm/checks.rs` that walk neither the region table nor the table set: the range of a call
in the window, `range_call` against `checkRange` and `range_placement` against `checkPlacement`,
both by way of `rangeOf`; that no plan is in flight (`idle_spec`); and that a region is live
(`live_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.Vm.RangeLemmas (holds_window)
open Krepi.Proofs.Vm.Refinement.TryLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

/-! ## The range -/

/-- `in_window`: whether the pages lie in the window. -/
theorem in_window_eq (a n : U64) :
    vm.checks.in_window a n = ok (WINDOW.holds a.val n.val) := by
  have k := holds_window a.val n.val
  have k : WINDOW.holds a.val n.val = true ↔
    275951648768 ≤ a.val ∧ a.val + 4096 * n.val ≤ 277025390592 := k
  rw [vm.checks.in_window, vm_start_eq, vm_end_eq, page_size_eq]
  by_cases h1 : 275951648768 ≤ a.val
  · by_cases h2 : a.val ≤ 277025390592
    · obtain ⟨d, hd, vd⟩ := spec_iff.mp (UScalar.sub_spec (x := 277025390592#u64) (y := a) h2)
      have vd : d.val = 277025390592 - a.val := by
        have := vd.1
        scalar_tac
      obtain ⟨m, hm, vm⟩ := spec_iff.mp (U64.div_spec d (y := 4096#u64) (by decide))
      have vm : m.val = d.val / 4096 := vm
      rw [ite_eq_left (show a ≥ 275951648768#u64 from h1),
        ite_eq_left (show a ≤ 277025390592#u64 from h2), hd, bind_ok, hm, bind_ok]
      refine congrArg ok ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff, k]
      change n.val ≤ m.val ↔ _
      omega
    · rw [ite_eq_left (show a ≥ 275951648768#u64 from h1),
        ite_eq_right (show ¬ a ≤ 277025390592#u64 from h2)]
      exact congrArg ok (Bool.eq_false_iff.2 fun h => by have := k.1 h; omega).symm
  · rw [ite_eq_right (show ¬ a ≥ 275951648768#u64 from h1)]
    exact congrArg ok (Bool.eq_false_iff.2 fun h => h1 (k.1 h).1).symm

/-- The checks of a range of at most `limit` pages, in the order of both specifications. -/
def rangeOf (a n limit : Nat) : Except Krepi.Spec.Vm.Error Unit :=
  if a % PAGE_SIZE = 0 then
    if n < 1 ∨ limit < n then .error .length
    else if WINDOW.holds a n then .ok () else .error .window
  else .error .alignment

theorem checkRange_eq (a n : UInt64) :
    checkRange WINDOW a n = rangeOf a.toNat n.toNat MAX_CALL_PAGES := by
  unfold checkRange checkAlignment rangeOf
  by_cases h1 : a.toNat % PAGE_SIZE = 0 <;>
    by_cases h2 : n.toNat < 1 ∨ MAX_CALL_PAGES < n.toNat <;>
    cases WINDOW.holds a.toNat n.toNat <;>
    simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem checkPlacement_eq (a n : UInt64) {s limit : Nat}
    (hs : s = if a = 0 then VM_START else a.toNat) (hl : n.toNat ≤ limit) :
    checkPlacement WINDOW a n = rangeOf s n.toNat limit := by
  have h1 : s % PAGE_SIZE = 0 ↔ a.toNat % PAGE_SIZE = 0 := by
    rw [hs]
    by_cases h : a = 0
    · rw [ite_eq_left h, h]
      decide
    · rw [ite_eq_right h]
  have h2 : ¬ limit < n.toNat := Nat.not_lt.2 hl
  have e : (if a = 0 then WINDOW.start else a.toNat) = s := hs.symm
  unfold checkPlacement checkAlignment rangeOf
  by_cases k1 : a.toNat % PAGE_SIZE = 0 <;> by_cases k2 : n.toNat < 1 <;>
    cases k3 : WINDOW.holds s n.toNat <;>
    simp only [h1, h2, e, k1, k2, k3, or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure]

/-- The bits of an address below its page. -/
theorem page_mask_eq : vm.PAGE_SIZE - 1#u64 = ok 4095#u64 := by
  obtain ⟨m, hm, vm⟩ := spec_iff.mp (UScalar.sub_spec (x := 4096#u64) (y := 1#u64) (by decide))
  rw [page_size_eq, hm]
  exact congrArg ok (UScalar.eq_of_val_eq (by
    have := vm.1
    scalar_tac))

theorem masked_eq (a : U64) :
    (a &&& 4095#u64 != 0#u64) = decide (a.val % 4096 ≠ 0) := by
  have k := and_4095 a
  have e : a &&& 4095#u64 = 0#u64 ↔ a.val % 4096 = 0 :=
    ⟨fun h => k.symm.trans (congrArg UScalar.val h), fun h => UScalar.eq_of_val_eq (k.trans h)⟩
  exact Bool.eq_iff_iff.2 (bne_iff_ne.trans ((not_congr e).trans decide_eq_true_iff.symm))

/-- `range`: the page after the range, or the refusal. -/
theorem range_spec (a n limit : U64) : vm.checks.range a n limit ⦃ r =>
    Agrees (fun q _ => q.val = pageOf a.val + n.val) errorOf r
      (rangeOf a.val n.val limit.val) ⦄ := by
  rw [vm.checks.range, page_mask_eq, page_size_eq, bind_ok, lift, bind_ok, masked_eq,
    in_window_eq]
  by_cases h1 : a.val % 4096 = 0
  · rw [ite_eq_right (show ¬ decide (a.val % 4096 ≠ 0) = true from fun h =>
      of_decide_eq_true h h1)]
    have e : rangeOf a.val n.val limit.val = if n.val < 1 ∨ limit.val < n.val then .error .length
        else if WINDOW.holds a.val n.val then .ok () else .error .window := ite_eq_left h1
    rw [e]
    by_cases h2 : n.val = 0
    · rw [ite_eq_left (show n = 0#u64 from UScalar.eq_of_val_eq h2), spec_ok,
        ite_eq_left (.inl (by omega))]
      rfl
    · rw [ite_eq_right (show ¬ n = 0#u64 from fun h => h2 (congrArg UScalar.val h))]
      by_cases h3 : limit.val < n.val
      · rw [ite_eq_left (show n > limit from h3), spec_ok, ite_eq_left (.inr h3)]
        rfl
      · rw [ite_eq_right (show ¬ n > limit from h3),
          ite_eq_right (show ¬ (n.val < 1 ∨ limit.val < n.val) by omega), bind_ok]
        cases h4 : WINDOW.holds a.val n.val with
        | false =>
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, spec_ok]
          rfl
        | true =>
          have h4 : 275951648768 ≤ a.val ∧ a.val + 4096 * n.val ≤ 277025390592 :=
            (holds_window _ _).1 h4
          obtain ⟨b, hb, vb⟩ := spec_iff.mp (U64.div_spec a (y := 4096#u64) (by decide))
          have vb : b.val = a.val / 4096 := vb
          obtain ⟨q, hq, vq⟩ := spec_iff.mp (U64.add_spec (x := b) (y := n) (by scalar_tac))
          rw [ite_eq_left rfl, ite_eq_left rfl, hb, bind_ok, hq, bind_ok, spec_ok]
          exact (show q.val = b.val + n.val from vq).trans (congrArg (· + n.val) vb)
  · rw [ite_eq_left (decide_eq_true h1), spec_ok,
      show rangeOf a.val n.val limit.val = .error .alignment from ite_eq_right h1]
    rfl

/-- `range` of a commit, a decommit or an `mprotect`. -/
theorem range_call (a n : U64) : vm.checks.range a n vm.MAX_CALL_PAGES ⦃ r =>
    Agrees (fun q _ => q.val = pageOf a.val + n.val) errorOf r
      (checkRange WINDOW (word64 a) (word64 n)) ⦄ := by
  rw [max_call_pages_eq, checkRange_eq, word64_toNat, word64_toNat]
  exact range_spec a n 512#u64

/-- `range` of a reserve, whose range starts at the window for the address 0. -/
theorem range_placement (a n : U64) :
    ∃ s, (if a = 0#u64 then ok vm.VM_START else ok a) = ok s ∧
      vm.checks.range s n core.num.U64.MAX ⦃ r =>
        Agrees (fun _ _ => True) errorOf r (checkPlacement WINDOW (word64 a) (word64 n)) ⦄ := by
  have zero : word64 a = 0 ↔ a = 0#u64 := by
    rw [← UInt64.toNat_inj, word64_toNat]
    exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg UScalar.val h⟩
  have run (s : U64) (hs : s.val = if word64 a = 0 then VM_START else (word64 a).toNat) :
      vm.checks.range s n core.num.U64.MAX ⦃ r =>
        Agrees (fun _ _ => True) errorOf r (checkPlacement WINDOW (word64 a) (word64 n)) ⦄ := by
    obtain ⟨r, hr, k⟩ := spec_iff.mp (range_spec s n core.num.U64.MAX)
    have top : n.val ≤ core.num.U64.MAX.val := by
      have : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
      have := n.hBounds
      scalar_tac
    rw [checkPlacement_eq _ _ hs (limit := core.num.U64.MAX.val)
      (by rw [word64_toNat]; exact top), word64_toNat]
    refine spec_iff.mpr ⟨r, hr, ?_⟩
    revert k
    cases r <;> cases rangeOf s.val n.val core.num.U64.MAX.val <;> intro k
    · exact k
    · trivial
    · exact k
    · exact k
  by_cases h : a = 0#u64
  · exact ⟨275951648768#u64, by rw [ite_eq_left h, vm_start_eq],
      run _ (ite_eq_left (zero.2 h)).symm⟩
  · exact ⟨a, ite_eq_right h, run _ ((ite_eq_right (mt zero.1 h)).trans (word64_toNat a)).symm⟩

/-! ## The VM head and the region -/

section Heads

variable {r : vm.Regions} {rows : Slice vm.Row} {P : Pool}

/-- `idle`: that no plan is in flight. -/
theorem idle_spec {c : vm.Cursor} {h : Regions} (hc : CursorRepr r rows P c h.cursor) :
    vm.checks.idle c ⦃ o => Agrees (fun _ _ => c = .None ∧ h.cursor = none) errorOf o
      h.checkIdle ⦄ := by
  have k := in_flight_of hc
  cases e : h.cursor with
  | none =>
    rw [e] at hc k
    have k : vm.regions.in_flight c = ok false := k
    rw [vm.checks.idle, k, bind_ok, ite_eq_right Bool.false_ne_true, spec_ok,
      OperationLemmas.checkIdle_ok.2 e]
    cases c with
    | None => exact ⟨rfl, rfl⟩
    | _ => exact False.elim hc
  | some cu =>
    rw [e] at k
    have k : vm.regions.in_flight c = ok true := k
    have h1 : h.checkIdle = .error .invalidState := by
      rw [Regions.checkIdle, Regions.inFlight, e]
      rfl
    rw [vm.checks.idle, k, bind_ok, ite_eq_left rfl, spec_ok, h1]
    exact (rfl : errorOf .InvalidState = _)

/-- `live`: that the region is not in release. -/
theorem live_spec {row : vm.Row} {x : Region} (h : regionOfRow row = some x) :
    vm.checks.live row ⦃ o => Agrees (fun _ _ => x.phase = .live) errorOf o x.checkLive ⦄ := by
  have k := (region_fields h).2.2.2.2.1
  cases hp : row.phase with
  | Live =>
    have p : vm.regions.is_pending .Live = ok false := is_pending_eq .Live
    have n : x.isPending = false := Bool.eq_false_iff.2 fun o => nomatch hp.symm.trans (k.1 o)
    have h1 : x.checkLive = .ok () := by
      rw [Region.checkLive, n]
      rfl
    rw [vm.checks.live, hp, p, bind_ok, ite_eq_right Bool.false_ne_true, spec_ok, h1]
    exact OperationLemmas.checkLive_ok.1 h1
  | Pending =>
    have p : vm.regions.is_pending .Pending = ok true := is_pending_eq .Pending
    have h1 : x.checkLive = .error .pending := by
      rw [Region.checkLive, k.2 hp]
      rfl
    rw [vm.checks.live, hp, p, bind_ok, ite_eq_left rfl, spec_ok, h1]
    exact (rfl : errorOf .Pending = _)

end Heads

end Krepi.Proofs.Vm.Refinement.EntryLemmas
