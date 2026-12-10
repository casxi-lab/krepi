module

public import Krepi.Spec.Objects.Capacities
import Mathlib.Util.CountHeartbeats

/-!
# Objects: lemmas of the capacity record of the specification

Lemmas about the capacity record of `Krepi.Spec.Objects`, in the forms that
the triples of the generated functions of `objects::capacities` need, for
the proofs below `Krepi.Proofs.Objects.Refinement`. The module imports no
generated definitions and no refinement statement, so it is built once and
not again for every mutant of the code.

- Checked sums of pages: `capsFit n`, the value `n` when it fits 64 bits
  and none otherwise, the value of a sum or product that the code computes
  with `checked_add` or `checked_mul`; `capsFit_of_lt`, `capsFit_of_le`,
  `capsFit_eq_none`, `capsFit_eq_some`.
- Bit operations: `caps_or_add`, the `|||` of a number below `2 ^ k` and a
  multiple of `2 ^ k` as their sum.
- Pages: `pagesOf_split` (the pages of `n` items of `size` bytes, rounded
  up to pages of 4096 bytes, as the code computes them: whole pages of
  items and a rest of fewer than 4096 items), `storagePages_eq` (the pages
  of the eight allocations as one sum).
- Check 5: `validateCapacities_check5`, the sum of check 5 of capacities
  that `validateCapacities` gave is at most the free pages.
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Checked sums of pages -/

/-- `n` when it fits 64 bits, none otherwise: the value of a sum or a
product of pages that the code computes with `checked_add` and
`checked_mul`, none on an overflow. -/
def capsFit (n : Nat) : Option Nat := if n < 2 ^ 64 then some n else none

theorem capsFit_of_lt {n : Nat} (h : n < 2 ^ 64) : capsFit n = some n := by
  simp only [capsFit, h, ↓reduceIte]

theorem capsFit_of_le {n : Nat} (h : 2 ^ 64 ≤ n) : capsFit n = none := by
  simp only [capsFit, Nat.not_lt.mpr h, ↓reduceIte]

theorem capsFit_eq_none {n : Nat} : capsFit n = none ↔ 2 ^ 64 ≤ n := by
  by_cases h : n < 2 ^ 64
  · rw [capsFit_of_lt h]
    exact ⟨(fun h' => nomatch h'), fun h' => absurd h (Nat.not_lt.mpr h')⟩
  · rw [capsFit_of_le (Nat.not_lt.mp h)]
    exact ⟨fun _ => Nat.not_lt.mp h, fun _ => rfl⟩

theorem capsFit_eq_some {n m : Nat} : capsFit n = some m ↔ n < 2 ^ 64 ∧ n = m := by
  by_cases h : n < 2 ^ 64
  · rw [capsFit_of_lt h, Option.some.injEq]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [capsFit_of_le (Nat.not_lt.mp h)]
    exact ⟨(fun h' => nomatch h'), fun h' => absurd h'.1 h⟩

/-! ## Bit operations -/

/-- The `|||` of a number below `2 ^ k` and a multiple of `2 ^ k` is their
sum. -/
theorem caps_or_add {a b : Nat} (k : Nat) (hb : b < 2 ^ k) :
    b ||| a * 2 ^ k = a * 2 ^ k + b := by
  rw [Nat.or_comm, Nat.mul_comm a, ← Nat.two_pow_add_eq_or_of_lt hb]

/-! ## Pages -/

/-- The pages of `n` items of `size` bytes, rounded up to pages of 4096
bytes, as the code computes them: the whole pages of items, `n / 4096`
pages of items of `size` pages, and the rest of `n % 4096` items rounded up
to pages. -/
theorem pagesOf_split (n size : Nat) :
    pagesOf 4096 n size =
      n / 4096 * size + (n % 4096 * size / 4096 + if n % 4096 * size % 4096 = 0 then 0 else 1) := by
  have e : n * size = n / 4096 * size * 4096 + n % 4096 * size := by
    rw [Nat.mul_right_comm, ← Nat.add_mul, Nat.div_add_mod']
  rw [pagesOf, e]
  split <;> omega

/-- The pages of the eight allocations as one sum. -/
theorem storagePages_eq (c : Capacities) (z : Sizes) :
    c.storagePages z =
      pagesOf z.page c.record.processes.toNat z.process +
      pagesOf z.page c.record.threads.toNat z.thread +
      pagesOf z.page c.record.endpoints.toNat z.endpoint +
      pagesOf z.page c.record.notifications.toNat z.notification +
      pagesOf z.page c.record.deviceGrants.toNat z.deviceGrant +
      pagesOf z.page (c.record.processes.toNat * c.record.capabilitySlots.toNat)
        z.capabilityEntry +
      pagesOf z.page (c.record.processes.toNat * c.record.vmRegions.toNat) z.regionRow +
      pagesOf z.page c.cpus.toNat z.writeSetBuffer := by
  simp only [Capacities.storagePages, Capacities.allocations, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-! ## Check 5 -/

/-- Capacities that `validateCapacities` gave pass check 5: the pages of
the eight allocations, of the table pools and for other holders are at most
the free pages. -/
theorem validateCapacities_check5 {z : Sizes} {bytes : List UInt8}
    {free tp cpus others : UInt64} {c : Capacities}
    (h : validateCapacities z bytes free tp cpus others = .ok c) :
    c.storagePages z + c.tablePool.toNat * c.record.processes.toNat + others.toNat ≤
      free.toNat := by
  unfold validateCapacities at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i h5
        cases h
        exact of_decide_eq_true h5
      · cases h

end Krepi.Proofs.Objects.Refinement
