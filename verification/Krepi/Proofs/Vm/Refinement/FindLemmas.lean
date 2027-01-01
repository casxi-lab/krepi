module

public import Krepi.Proofs.Vm.Refinement.SetsLemmas
public import Krepi.Proofs.Vm.Refinement.WriteLemmas
public import Krepi.Proofs.Vm.StandsLemmas
import Krepi.Proofs.PageTables.BitLemmas
import Krepi.Proofs.PageTables.MapCheckLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the pages of an operation in the table set

The functions of `vm/checks.rs` that read the table set, for a set that stands for the space of a
process: the leaf of a page (`leaf_of_spec`), whether an operation has work at it
(`has_work_eq`), the pages with the plan of one in flight (`planned_spec`), and the two walks over
the pages of a range, upwards to the next page with work (`find_spec`) and downwards over all of
them (`all_committed_spec`), against `Space.next`. Then the slot of a page and the count of the
tables that a commit needs (`slot_of_spec`, `missing_tables_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.PageTables (ADDRESS_MASK descriptor outputAddress)
open Krepi.SpecProperties.Vm (frameAddress pageAddress)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.PageTables (descriptor_outputAddress ofPage_descriptor outputAddress_descriptor)
open Krepi.Proofs.PageTables.Refinement (lt_usize_pow word64_and word64_inj)
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.StandsLemmas
open Krepi.Proofs.Vm.Refinement.RowsLemmas

namespace Krepi.Proofs.Vm.Refinement.TablesLemmas

/-! ## The next page of the specification -/

section Next

variable {x : Space} {q : Leaf → Bool} {region p stop : Nat}

/-- The walk of `Space.next` looks at one page and goes on. -/
theorem next_step (h : p < stop) : x.next q region p stop =
    (((x.leafAt p).filter q).map fun l => (⟨region, p, stop, l.frame⟩ : Work)).or
      (x.next q region (p + 1) stop) := by
  unfold Space.next
  rw [show stop - p = stop - (p + 1) + 1 by omega, List.range'_succ, List.findSome?_cons]
  generalize (((x.leafAt p).filter q).map fun l => (⟨region, p, stop, l.frame⟩ : Work)) = o
  cases o <;> rfl

theorem next_done (h : stop ≤ p) : x.next q region p stop = none := by
  unfold Space.next
  rw [Nat.sub_eq_zero_of_le h]
  rfl

end Next

/-! ## One page -/

/-- The leaves that an operation changes: all, or those of another kind than the one kept. -/
def wanted : Option page_tables.Kind → Leaf → Bool
  | none => fun _ => true
  | some k => (·.kind != kindOf k)

/-- The pages of the code that a walk found, in the row `row`, for those of the specification. -/
def Found (P : Pool) (row : U32) : Option vm.Work → Option Work → Prop
  | none, none => True
  | some c, some w => c.row = row ∧ c.next.val = w.page + 1 ∧ c.stop.val = w.stop ∧
      c.frame.val = P.addressOf w.frame
  | _, _ => False

/-- The frame bits of a descriptor are its output address. -/
theorem frame_bits_val (d : U64) :
    (d &&& vm.checks.FRAME_BITS).val = (outputAddress (word64 d)).toNat := by
  have mask : word64 281474976706560#u64 = ADDRESS_MASK := by decide
  rw [← word64_toNat, word64_and, TryLemmas.frame_bits_eq, mask]
  rfl

/-- `has_work`: whether the descriptor of the leaf `l` is one that the operation changes. -/
theorem has_work_eq {d : U64} {l : Leaf} {a : UInt64} (hd : word64 d = descriptor l.kind a)
    (kept : Option page_tables.Kind) : vm.checks.has_work d kept = ok (wanted kept l) := by
  cases kept with
  | none => rfl
  | some k =>
    obtain ⟨e, he, ve⟩ := spec_iff.mp (descriptor_spec k d)
    have same : e = d ↔ l.kind = kindOf k := by
      rw [← word64_inj, ve, hd]
      constructor
      · intro h
        have h := congrArg Krepi.Spec.PageTables.Kind.ofPage h
        rw [ofPage_descriptor, ofPage_descriptor] at h
        exact (Option.some.inj h).symm
      · intro h
        rw [← h]
        exact ((descriptor_outputAddress _ _).symm.trans (congrArg (descriptor l.kind)
          (outputAddress_descriptor l.kind a))).trans (descriptor_outputAddress _ _)
    simp only [vm.checks.has_work, he, bind_ok]
    refine congrArg ok ?_
    rw [Bool.eq_iff_iff, bne_iff_ne]
    exact (not_congr same).trans bne_iff_ne.symm

/-- `planned`: the pages of an operation with the plan of `page` in flight. -/
theorem planned_spec (work : vm.Work) {page : U64} (frame : U64) (h : page.val < U64.max) :
    vm.checks.planned work page frame ⦃ w =>
      w = { work with next := w.next, frame } ∧ w.next.val = page.val + 1 ⦄ := by
  obtain ⟨n, hn, vn⟩ := spec_iff.mp (U64.add_spec (x := page) (y := 1#u64) (by scalar_tac))
  refine spec_iff.mpr ⟨{ work with next := n, frame }, ?_, rfl, vn⟩
  simp only [vm.checks.planned, hn, bind_ok]

/-! ## The walks -/

section Walks

variable {t : LowerTables} {base : U64} {bits : U8} {P : Pool} {x : Space}
  {n : Nat} {c : List Holding}

/-- `leaf_of`: the descriptor of the page, with the kind and the frame of its leaf, or none. -/
theorem leaf_of_spec (S : Stands (lowerOf t) (word64 base) (byte bits) P x) (sh : Shape n x c)
    (hf : ∀ l ∈ x.leaves, l.frame < P.frames) {page : U64} (h1 : VM_START ≤ addressOf page.val)
    (h2 : addressOf page.val < VM_END) : vm.checks.leaf_of t base bits page ⦃ o =>
      match o, x.leafAt page.val with
      | none, none => True
      | some d, some l => word64 d = descriptor l.kind (frameAddress P l.frame) ∧
          (d &&& vm.checks.FRAME_BITS).val = P.addressOf l.frame
      | _, _ => False ⦄ := by
  have small : page.val * 4096 < 277025390592 := by
    rw [Nat.mul_comm]
    exact h2
  obtain ⟨a, ha, va⟩ := spec_iff.mp (U64.mul_spec (x := page) (y := 4096#u64) (by scalar_tac))
  have e : word64 a = pageAddress page.val :=
    congrArg UInt64.ofNat (va.trans (Nat.mul_comm page.val 4096))
  obtain ⟨r, hr, k⟩ : ∃ r, page_tables.walk.Tables.lookup_page t a base bits = ok r ∧
      Agrees (fun d D => word64 d = D) tableErrorOf r
        ((lowerOf t).lookupPage (pageAddress page.val) (word64 base) (byte bits)) := by
    rw [← e]
    exact spec_iff.mp (lower_lookup_page t a base bits)
  have look := lookup_stands S sh hf h1 h2
  simp only [vm.checks.leaf_of, TryLemmas.page_size_eq, ha, hr, bind_ok]
  cases hl : x.leafAt page.val with
  | none =>
    simp only [hl] at look
    rw [look] at k
    cases r with
    | Ok d => exact False.elim k
    | Err y => simp only [spec_ok]
  | some l =>
    simp only [hl] at look
    obtain ⟨found, -, frame⟩ := look
    rw [found] at k
    cases r with
    | Err y => exact False.elim k
    | Ok d =>
      have k : word64 d = descriptor l.kind (frameAddress P l.frame) := k
      simp only [spec_ok]
      refine ⟨k, ?_⟩
      have at_frame := List.find?_some
        (show (List.range P.frames).find? _ = some l.frame from frame)
      rw [frame_bits_val, k]
      exact (beq_iff_eq.1 at_frame).symm

/-- `find`: the next page from `next` below `stop` at which the operation has work. -/
theorem find_spec (S : Stands (lowerOf t) (word64 base) (byte bits) P x) (sh : Shape n x c)
    (hf : ∀ l ∈ x.leaves, l.frame < P.frames) {work : vm.Work}
    (h1 : VM_START ≤ addressOf work.next.val) (h2 : addressOf work.stop.val ≤ VM_END)
    (kept : Option page_tables.Kind) (region : Nat) : vm.checks.find t base bits work kept ⦃ o =>
      Found P work.row o (x.next (wanted kept) region work.next.val work.stop.val) ⦄ := by
  unfold vm.checks.find vm.checks.find_loop
  apply loop.spec_decr_nat (measure := fun page : U64 => work.stop.val - page.val)
    (inv := fun page => work.next.val ≤ page.val ∧
      x.next (wanted kept) region page.val work.stop.val =
        x.next (wanted kept) region work.next.val work.stop.val)
  · rintro page ⟨low, same⟩
    show spec (vm.checks.find_loop.body t base bits work.row work.next work.stop work.frame kept
      page) _
    unfold vm.checks.find_loop.body
    by_cases lt : page.val < work.stop.val
    · have step := next_step (x := x) (q := wanted kept) (region := region) lt
      obtain ⟨o, ho, k⟩ := spec_iff.mp (leaf_of_spec S sh hf
        (Nat.le_trans h1 (Nat.mul_le_mul_left _ low))
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by decide)) h2))
      obtain ⟨j, hj, vj⟩ := spec_iff.mp (U64.add_spec (x := page) (y := 1#u64) (by scalar_tac))
      have vj : j.val = page.val + 1 := vj
      rw [ite_eq_left (show page < work.stop from lt), ho, bind_ok]
      have on (none : (x.leafAt page.val).filter (wanted kept) = none) :
          (work.next.val ≤ j.val ∧ x.next (wanted kept) region j.val work.stop.val =
            x.next (wanted kept) region work.next.val work.stop.val) ∧
          work.stop.val - j.val < work.stop.val - page.val := by
        rw [none] at step
        exact ⟨⟨by omega, by rw [vj, ← same, step]; rfl⟩, by omega⟩
      cases hl : x.leafAt page.val with
      | none =>
        simp only [hl] at k
        cases o with
        | some d => exact False.elim k
        | none =>
          simp only [hj, bind_ok, spec_ok]
          exact on (by rw [hl]; rfl)
      | some l =>
        simp only [hl] at k
        cases o with
        | none => exact False.elim k
        | some d =>
          simp only [has_work_eq k.1 kept, bind_ok, lift]
          cases work_at : wanted kept l with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hj, bind_ok, spec_ok]
            exact on (by rw [hl, Option.filter_some, work_at]; rfl)
          | true =>
            obtain ⟨w, hw, e, v⟩ := spec_iff.mp (planned_spec ⟨work.row, work.next, work.stop,
              work.frame⟩ (page := page) (d &&& vm.checks.FRAME_BITS) (by scalar_tac))
            simp only [↓reduceIte, hw, bind_ok, spec_ok]
            rw [← same, step, hl, Option.filter_some, work_at, e]
            exact ⟨rfl, v, rfl, k.2⟩
    · rw [ite_eq_right (show ¬ page < work.stop from lt), spec_ok, ← same,
        next_done (Nat.not_lt.mp lt)]
      trivial
  · exact ⟨Nat.le_refl _, rfl⟩

/-- `all_committed`: that every page of the range has a leaf, with the next page at which the
operation has work; or the refusal when one has none. -/
theorem all_committed_spec (S : Stands (lowerOf t) (word64 base) (byte bits) P x)
    (sh : Shape n x c) (hf : ∀ l ∈ x.leaves, l.frame < P.frames) {work : vm.Work}
    (h1 : VM_START ≤ addressOf work.next.val) (h2 : addressOf work.stop.val ≤ VM_END)
    (h3 : work.next.val ≤ work.stop.val) (kept : Option page_tables.Kind) (region : Nat) :
    vm.checks.all_committed t base bits work kept ⦃ r => match r with
      | .Ok o => (∀ p, work.next.val ≤ p → p < work.stop.val → ∃ l, x.leafAt p = some l) ∧
          Found P work.row o (x.next (wanted kept) region work.next.val work.stop.val)
      | .Err e => e = .NotCommitted ∧
          ∃ p, work.next.val ≤ p ∧ p < work.stop.val ∧ x.leafAt p = none ⦄ := by
  unfold vm.checks.all_committed vm.checks.all_committed_loop
  apply loop.spec_decr_nat (measure := fun v : Option vm.Work × U64 => v.2.val)
    (inv := fun v => (work.next.val ≤ v.2.val ∧ v.2.val ≤ work.stop.val) ∧
      (∀ p, v.2.val ≤ p → p < work.stop.val → ∃ l, x.leafAt p = some l) ∧
      Found P work.row v.1 (x.next (wanted kept) region v.2.val work.stop.val))
  · rintro ⟨found, page⟩ ⟨⟨low, high⟩, leaves, sofar⟩
    simp only at low high leaves sofar
    show spec (vm.checks.all_committed_loop.body t base bits work.row work.next work.stop
      work.frame kept found page) _
    unfold vm.checks.all_committed_loop.body
    by_cases lt : work.next.val < page.val
    · obtain ⟨j, hj, vj⟩ := spec_iff.mp (UScalar.sub_spec (x := page) (y := 1#u64)
        (show 1 ≤ page.val by omega))
      have vj : j.val + 1 = page.val := by
        have := vj.1
        scalar_tac
      have below : j.val < work.stop.val := by omega
      have step := next_step (x := x) (q := wanted kept) (region := region) below
      rw [vj] at step
      obtain ⟨o, ho, k⟩ := spec_iff.mp (leaf_of_spec S sh hf (page := j)
        (Nat.le_trans h1 (Nat.mul_le_mul_left _ (by omega)))
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left below (by decide)) h2))
      rw [ite_eq_left (show page > work.next from lt), hj, bind_ok, ho, bind_ok]
      cases hl : x.leafAt j.val with
      | none =>
        simp only [hl] at k
        cases o with
        | some d => exact False.elim k
        | none =>
          simp only [spec_ok]
          exact ⟨trivial, j.val, by omega, below, hl⟩
      | some l =>
        simp only [hl] at k
        have all : ∀ p, j.val ≤ p → p < work.stop.val → ∃ l, x.leafAt p = some l :=
          fun p p1 p2 => by
            rcases Nat.eq_or_lt_of_le p1 with e | p1
            · exact ⟨l, e ▸ hl⟩
            · exact leaves p (by omega) p2
        cases o with
        | none => exact False.elim k
        | some d =>
          simp only [has_work_eq k.1 kept, bind_ok, lift]
          cases work_at : wanted kept l with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            refine ⟨⟨⟨by omega, by omega⟩, all, ?_⟩, by omega⟩
            rw [step, hl, Option.filter_some, work_at]
            exact sofar
          | true =>
            obtain ⟨w, hw, e, v⟩ := spec_iff.mp (planned_spec ⟨work.row, work.next, work.stop,
              work.frame⟩ (page := j) (d &&& vm.checks.FRAME_BITS) (by scalar_tac))
            simp only [↓reduceIte, hw, bind_ok, spec_ok]
            refine ⟨⟨⟨by omega, by omega⟩, all, ?_⟩, by omega⟩
            rw [step, hl, Option.filter_some, work_at, e]
            exact ⟨rfl, v, rfl, k.2⟩
    · have e : page.val = work.next.val := by omega
      rw [ite_eq_right (show ¬ page > work.next from lt), spec_ok]
      rw [e] at leaves sofar
      exact ⟨leaves, sofar⟩
  · refine ⟨⟨h3, Nat.le_refl _⟩, fun p p1 p2 => absurd p2 (Nat.not_lt.mpr p1), ?_⟩
    rw [next_done (Nat.le_refl _)]
    trivial

end Walks

/-! ## The slots -/

/-- `slot_of`: the 2 MiB slot of a page of the window. -/
theorem slot_of_spec {page : U64} (h1 : VM_START ≤ addressOf page.val)
    (h2 : addressOf page.val < VM_END) :
    vm.checks.slot_of page ⦃ k => k.val = slotOf page.val ∧ k.val < 512 ⦄ := by
  have h1 : 275951648768 ≤ 4096 * page.val := h1
  have h2 : 4096 * page.val < 277025390592 := h2
  obtain ⟨a, ha, va⟩ := spec_iff.mp (U64.div_spec 275951648768#u64 (y := 4096#u64) (by decide))
  have va : a.val = 67371008 := va
  obtain ⟨b, hb, vb⟩ := spec_iff.mp (UScalar.sub_spec (x := page) (y := a)
    (show a.val ≤ page.val by omega))
  have vb : b.val = page.val - 67371008 := by
    have := vb.1
    omega
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (U64.div_spec b (y := 512#u64) (by decide))
  have vd : d.val = b.val / 512 := vd
  refine spec_iff.mpr ⟨UScalar.cast .Usize d, ?_, ?_⟩
  · simp only [vm.checks.slot_of, TryLemmas.vm_start_eq, TryLemmas.page_size_eq,
      TryLemmas.slot_pages_eq, ha, hb, hd, bind_ok]
  · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_usize_pow (by omega))]
    simp only [slotOf, Krepi.Spec.PageTables.ENTRIES]
    omega

/-- `missing_tables`: the level 3 tables of two slots that are not recorded, and the level 2
table when none is. -/
theorem missing_tables_spec {slots : Array U64 8#usize} {l : List Nat}
    (hs : ∀ k, bitAt slots k = true ↔ k ∈ l) {first last : Usize} (h1 : first.val < 512)
    (h2 : last.val < 512) : vm.checks.missing_tables slots first last ⦃ n =>
      n.val = (if first.val ∈ l then 0 else 1) +
        (if last.val ≠ first.val ∧ last.val ∉ l then 1 else 0) + if l = [] then 1 else 0 ⦄ := by
  have bit (k : Nat) : bitAt slots k = decide (k ∈ l) := by
    rw [Bool.eq_iff_iff, hs, decide_eq_true_iff]
  obtain ⟨b, hb, eb⟩ := spec_iff.mp (is_empty_spec slots)
  have empty : b = decide (l = []) := by
    rw [Bool.eq_iff_iff, eb, decide_eq_true_iff, List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun k => by rw [bit, decide_eq_false_iff_not]
  have other : (last != first) = decide (last.val ≠ first.val) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
    exact not_congr ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have plus (m : U64) (h : m.val ≤ 2) : ∃ k, m + 1#u64 = ok k ∧ k.val = m.val + 1 :=
    spec_iff.mp (U64.add_spec (x := m) (y := 1#u64) (by scalar_tac))
  have v0 : (0#u64).val = 0 := rfl
  obtain ⟨one, e1, v1⟩ := plus 0#u64 (by decide)
  obtain ⟨two, e2, v2⟩ := plus one (by omega)
  obtain ⟨three, e3, v3⟩ := plus two (by omega)
  simp only [vm.checks.missing_tables, holds_eq slots first (show first.val < 64 * 8 from h1),
    holds_eq slots last (show last.val < 64 * 8 from h2), hb, bit, empty, other, bind_ok]
  by_cases m4 : l = []
  · subst m4
    by_cases m3 : last.val = first.val <;>
      simp only [List.not_mem_nil, m3, decide_true, decide_false, ne_eq, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, ↓reduceIte, bind_ok, e1, e2, e3, spec_ok, v0, v1,
        v2, v3, false_and, and_self]
  · by_cases m1 : first.val ∈ l <;> by_cases m2 : last.val ∈ l <;>
      by_cases m3 : last.val = first.val <;>
      simp only [m1, m2, m3, m4, decide_true, decide_false, ne_eq, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, ↓reduceIte, bind_ok, e1, e2, spec_ok, v0, v1, v2,
        false_and, and_false, and_self]

end Krepi.Proofs.Vm.Refinement.TablesLemmas
