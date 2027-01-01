module

public import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the words of the page pool

The functions of `kernel/src/vm/pool.rs` that read and write the metadata as words, for any words:

- `word`, the word of a slice at a place, with what a read gives and what a write leaves of it;
- the places: `words_of`, `head_of` and the four words of a frame;
- `frame_at`, `address_of` and `address_or_none`, between a frame and its physical address;
- `kind_in`, `linked` and `set_previous`, on each of their paths.

None of them needs the width of `usize`: a place below the length of a slice fits it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.PoolLemmas

/-! ## Words -/

/-- The word `k` of some metadata, 0 beyond them: `wordAt` of a pool that holds them. -/
def word (m : Slice U32) (k : Nat) : Nat := (m.val.getD k 0#u32).val

theorem word_index (m : Slice U32) {i : Usize} (h : i.val < m.val.length) :
    ∃ x, Slice.index_usize m i = ok x ∧ x.val = word m i.val :=
  ⟨_, slice_index_eq m i h, by
    rw [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]⟩

theorem word_set (m : Slice U32) {i : Usize} (x : U32) (h : i.val < m.val.length) (k : Nat) :
    word (m.set i x) k = if k = i.val then x.val else word m k := by
  simp only [word, Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i.val = k
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem word_update (m : Slice U32) {i : Usize} (x : U32) (h : i.val < m.val.length) :
    ∃ m', Slice.update m i x = ok m' ∧ m'.val.length = m.val.length ∧
      ∀ k, word m' k = if k = i.val then x.val else word m k :=
  ⟨_, slice_update_eq m i x h, by rw [Slice.set_val_eq, List.length_set], word_set m x h⟩

/-! ## Numbers of 32 bits -/

theorem add_one (x : U32) (h : x.val < 4294967295) :
    ∃ y, x + 1#u32 = ok y ∧ y.val = x.val + 1 :=
  spec_iff.mp (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))

theorem sub_one (x : U32) (h : 0 < x.val) : ∃ y, x - 1#u32 = ok y ∧ y.val + 1 = x.val := by
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (U32.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
  exact ⟨y, hy, by scalar_tac⟩

theorem no_frame_eq : NO_FRAME = 4294967295 := rfl

theorem eq_none_iff {f : U32} : f = vm.pool.NONE ↔ f.val = NO_FRAME :=
  ⟨fun e => by rw [e, none_val], fun e => UScalar.eq_of_val_eq (e.trans none_val.symm)⟩

/-- A number below another one of 32 bits is not that of no frame. -/
theorem ne_none {f n : U32} (h : f.val < n.val) : f ≠ vm.pool.NONE := fun e => by
  have h1 := eq_none_iff.mp e
  have h2 := u32_lt n
  have h3 := no_frame_eq
  omega

theorem free_val : vm.pool.FREE.val = 0 := by rw [free_eq]; rfl
theorem next_val : vm.pool.NEXT.val = 0 := by rw [next_eq]; rfl
theorem previous_val : vm.pool.PREVIOUS.val = 1 := by rw [previous_eq]; rfl
theorem kind_val : vm.pool.KIND.val = 2 := by rw [kind_eq]; rfl
theorem unused_val : vm.pool.UNUSED.val = 3 := by rw [unused_eq]; rfl

/-! ## Places -/

/-- `words_of`: the place of the first word of a frame. -/
theorem words_of_spec (f : U32) (h : 4 * f.val ≤ Usize.max) :
    vm.pool.words_of f ⦃ w => w.val = 4 * f.val ⦄ := by
  have c : (4#usize : Usize).val = 4 := rfl
  obtain ⟨w, hw, vw⟩ := spec_iff.mp (Usize.mul_spec (x := UScalar.cast .Usize f) (y := 4#usize)
    (by rw [u32_cast_usize_val, c]; omega))
  rw [u32_cast_usize_val, c] at vw
  refine spec_of_eq (a := w) ?_ (by omega)
  simp only [vm.pool.words_of, frame_words_eq, lift, bind_ok, hw]

/-- `head_of`: the place of the head of the chain of a process slot. -/
theorem head_of_spec (frames slot : U32) (h : 4 * frames.val + 2 * slot.val ≤ Usize.max) :
    vm.pool.head_of frames slot ⦃ d => d.val = 4 * frames.val + 2 * slot.val ⦄ := by
  have c : (2#usize : Usize).val = 2 := rfl
  obtain ⟨w, hw, vw⟩ := spec_iff.mp (words_of_spec frames (by omega))
  obtain ⟨s, hs, vs⟩ := spec_iff.mp (Usize.mul_spec (x := UScalar.cast .Usize slot) (y := 2#usize)
    (by rw [u32_cast_usize_val, c]; omega))
  rw [u32_cast_usize_val, c] at vs
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := s) (by omega))
  refine spec_of_eq (a := d) ?_ (by omega)
  simp only [vm.pool.head_of, head_words_eq, hw, lift, bind_ok, hs, hd]

/-- The places of the four words of a frame, from that of the first. -/
theorem places {f : U32} (h : 4 * f.val + 3 ≤ Usize.max) : ∃ w n q k u : Usize,
    vm.pool.words_of f = ok w ∧ w + vm.pool.NEXT = ok n ∧ w + vm.pool.PREVIOUS = ok q ∧
      w + vm.pool.KIND = ok k ∧ w + vm.pool.UNUSED = ok u ∧ n.val = 4 * f.val ∧
      q.val = 4 * f.val + 1 ∧ k.val = 4 * f.val + 2 ∧ u.val = 4 * f.val + 3 := by
  obtain ⟨w, hw, vw⟩ := spec_iff.mp (words_of_spec f (by omega))
  have c0 := next_val
  have c1 := previous_val
  have c2 := kind_val
  have c3 := unused_val
  obtain ⟨n, hn, vn⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := vm.pool.NEXT) (by omega))
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := vm.pool.PREVIOUS) (by omega))
  obtain ⟨k, hk, vk⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := vm.pool.KIND) (by omega))
  obtain ⟨u, hu, vu⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := vm.pool.UNUSED) (by omega))
  exact ⟨w, n, q, k, u, hw, hn, hq, hk, hu, by omega, by omega, by omega, by omega⟩

/-! ## Physical addresses -/

theorem div_page (x : U64) : (x / 4096#u64 : Result U64) ⦃ q => q.val = x.val / 4096 ⦄ := by
  step*

/-- `frame_at`: the frame of the pool at the address, or `NONE` when no frame is there. -/
theorem frame_at_spec (base : U64) (frames : U32) (a : U64) :
    vm.pool.frame_at base frames a ⦃ f =>
      (f.val < frames.val ∧ a.val = base.val + 4096 * f.val) ∨
        (f = vm.pool.NONE ∧ ∀ g < frames.val, a.val ≠ base.val + 4096 * g) ⦄ := by
  by_cases h : a < base
  · have hl : a.val < base.val := by scalar_tac
    refine spec_of_eq (a := vm.pool.NONE) ?_ (.inr ⟨rfl, fun g _ => by omega⟩)
    simp only [vm.pool.frame_at, h, ↓reduceIte]
  · have hl : base.val ≤ a.val := by scalar_tac
    obtain ⟨o, ho, vo⟩ := spec_iff.mp (U64.sub_spec (x := a) (y := base) (by scalar_tac))
    have vo : o.val = a.val - base.val := by scalar_tac
    have hi : (4096#u64 - 1#u64 : Result U64) = ok 4095#u64 := by
      obtain ⟨i, hi, vi⟩ := spec_iff.mp (U64.sub_spec (x := 4096#u64) (y := 1#u64) (by scalar_tac))
      rw [hi]; exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
    obtain ⟨q, hq, vq⟩ := spec_iff.mp (div_page o)
    have hm := and_4095 o
    have hf := u32_lt frames
    by_cases h0 : (o &&& 4095#u64) = 0#u64
    · have h0' : o.val % 4096 = 0 := by rw [← hm, h0]; rfl
      by_cases h1 : q ≥ UScalar.cast .U64 frames
      · refine spec_of_eq (a := vm.pool.NONE) ?_ (.inr ⟨rfl, fun g hg => ?_⟩)
        · simp only [vm.pool.frame_at, page_size_eq, h, ↓reduceIte, ho, hi, lift, bind_ok,
            bne_iff_ne, ne_eq, h0, not_true_eq_false, hq, h1]
        · rw [ge_iff_le, UScalar.le_equiv, U32.cast_U64_val_eq] at h1
          omega
      · refine spec_of_eq (a := UScalar.cast .U32 q) ?_ (.inl ?_)
        · simp only [vm.pool.frame_at, page_size_eq, h, ↓reduceIte, ho, hi, lift, bind_ok,
            bne_iff_ne, ne_eq, h0, not_true_eq_false, hq, h1]
        · rw [ge_iff_le, UScalar.le_equiv, U32.cast_U64_val_eq] at h1
          have hv : (UScalar.cast .U32 q).val = q.val := by
            rw [UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (show q.val < 2 ^ 32 by omega)
          rw [hv]; omega
    · refine spec_of_eq (a := vm.pool.NONE) ?_
        (.inr ⟨rfl, fun g _ e => h0 (UScalar.eq_of_val_eq ?_)⟩)
      · simp only [vm.pool.frame_at, page_size_eq, h, ↓reduceIte, ho, hi, lift, bind_ok,
          bne_iff_ne, ne_eq, h0, not_false_eq_true]
      · rw [hm]
        show o.val % 4096 = 0
        omega

/-- `frame_at` of the address of a frame. -/
theorem frame_at_held {base : U64} {frames : U32} {a : U64} {f : Nat} (hf : f < frames.val)
    (ha : a.val = base.val + 4096 * f) :
    ∃ g, vm.pool.frame_at base frames a = ok g ∧ g.val = f := by
  obtain ⟨g, hg, ⟨-, h⟩ | ⟨-, h⟩⟩ := spec_iff.mp (frame_at_spec base frames a)
  · exact ⟨g, hg, by omega⟩
  · exact absurd ha (h f hf)

/-- `address_of`, for a frame whose address fits 64 bits. -/
theorem address_of_spec (base : U64) (f : U32) (h : base.val + 4096 * f.val < 2 ^ 64) :
    vm.pool.address_of base f ⦃ a => a.val = base.val + 4096 * f.val ⦄ := by
  have c : (4096#u64 : U64).val = 4096 := rfl
  obtain ⟨i, hi, vi⟩ := spec_iff.mp (U64.mul_spec (x := UScalar.cast .U64 f) (y := 4096#u64)
    (by rw [U32.cast_U64_val_eq, c, U64.max_eq]; omega))
  rw [U32.cast_U64_val_eq, c] at vi
  obtain ⟨a, ha, va⟩ := spec_iff.mp (U64.add_spec (x := base) (y := i)
    (by rw [U64.max_eq]; omega))
  refine spec_of_eq (a := a) ?_ (by omega)
  simp only [vm.pool.address_of, page_size_eq, lift, bind_ok, hi, ha]

/-- `address_or_none`: none for no frame, and else the address, which has to fit 64 bits. -/
theorem address_or_none_spec (base : U64) (f : U32)
    (h : f.val ≠ NO_FRAME → base.val + 4096 * f.val < 2 ^ 64) :
    vm.pool.address_or_none base f ⦃ o => o.map (·.val) =
      if f.val = NO_FRAME then none else some (base.val + 4096 * f.val) ⦄ := by
  by_cases e : f = vm.pool.NONE
  · refine spec_of_eq (a := none) ?_ (ite_eq_left (eq_none_iff.mp e)).symm
    simp only [vm.pool.address_or_none, e, ↓reduceIte]
  · have e' := mt eq_none_iff.mpr e
    obtain ⟨a, ha, va⟩ := spec_iff.mp (address_of_spec base f (h e'))
    refine spec_of_eq (a := some a) ?_ (((ite_eq_right e').trans (congrArg some va.symm)).symm)
    simp only [vm.pool.address_or_none, e, ↓reduceIte, ha, bind_ok]

/-! ## The words of the frame at an address -/

/-- `kind_in`: the word of the kind of the frame at the address, or `FREE` when no frame is
there. -/
theorem kind_in_spec (m : Slice U32) (base : U64) (frames : U32) (a : U64)
    (h : 4 * frames.val ≤ m.val.length) : vm.pool.kind_in m base frames a ⦃ k =>
      (∃ f < frames.val, a.val = base.val + 4096 * f ∧ k.val = word m (4 * f + 2)) ∨
        (k = vm.pool.FREE ∧ ∀ f < frames.val, a.val ≠ base.val + 4096 * f) ⦄ := by
  have hM : m.val.length ≤ Usize.max := m.property
  obtain ⟨f, hf, ⟨hl, ha⟩ | ⟨rfl, hn⟩⟩ := spec_iff.mp (frame_at_spec base frames a)
  · obtain ⟨w, _, _, k, _, hw, -, -, hk, -, -, -, vk, -⟩ := places (f := f) (by omega)
    obtain ⟨x, hx, vx⟩ := word_index m (i := k) (by omega)
    refine spec_of_eq (a := x) ?_ (.inl ⟨f.val, hl, ha, vx.trans (congrArg (word m) vk)⟩)
    simp only [vm.pool.kind_in, hf, bind_ok, ne_none hl, ↓reduceIte, hw, hk, hx]
  · refine spec_of_eq (a := vm.pool.FREE) ?_ (.inr ⟨rfl, hn⟩)
    simp only [vm.pool.kind_in, hf, bind_ok, ↓reduceIte]

section Linked

variable {m : Slice U32} {base : U64} {frames : U32} {a : U64} {l : Usize}

/-- `linked` of an address at which no frame is, or a free one: none. -/
theorem linked_none (h : 4 * frames.val ≤ m.val.length)
    (hk : ∀ f < frames.val, a.val = base.val + 4096 * f → word m (4 * f + 2) = 0) :
    vm.pool.linked m base frames a l = ok none := by
  obtain ⟨k, e, hv⟩ := spec_iff.mp (kind_in_spec m base frames a h)
  have hz : k = vm.pool.FREE := by
    rcases hv with ⟨f, hf, ha, hv⟩ | ⟨hv, -⟩
    · exact UScalar.eq_of_val_eq (by rw [hv, hk f hf ha, free_val])
    · exact hv
  simp only [vm.pool.linked, e, hz, bind_ok, ↓reduceIte]

/-- `linked` of the address of a frame that is not free: the address of the frame of its word
`l`, or none when that is the link of no frame. -/
theorem linked_held (h : 4 * frames.val ≤ m.val.length) {f : Nat} (hf : f < frames.val)
    (ha : a.val = base.val + 4096 * f) (hk : word m (4 * f + 2) ≠ 0) (hl : l.val ≤ 3)
    (hx : word m (4 * f + l.val) ≠ NO_FRAME →
      base.val + 4096 * word m (4 * f + l.val) < 2 ^ 64) :
    vm.pool.linked m base frames a l ⦃ o => o.map (·.val) =
      if word m (4 * f + l.val) = NO_FRAME then none
      else some (base.val + 4096 * word m (4 * f + l.val)) ⦄ := by
  have hM : m.val.length ≤ Usize.max := m.property
  obtain ⟨k, e, hv⟩ := spec_iff.mp (kind_in_spec m base frames a h)
  have hz : k ≠ vm.pool.FREE := by
    rcases hv with ⟨g, -, hb, hv⟩ | ⟨-, hv⟩
    · have hg : g = f := by omega
      exact fun c => hk (by rw [← hg, ← hv, c, free_val])
    · exact absurd ha (hv f hf)
  obtain ⟨g, hg, vg⟩ := frame_at_held hf ha
  obtain ⟨w, hw, vw⟩ := spec_iff.mp (words_of_spec g (by omega))
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (Usize.add_spec (x := w) (y := l) (by omega))
  obtain ⟨x, hr, vx⟩ := word_index m (i := d) (by omega)
  have vx : x.val = word m (4 * f + l.val) :=
    vx.trans (congrArg (word m) (show d.val = 4 * f + l.val by omega))
  rw [← vx] at hx ⊢
  obtain ⟨o, ho, vo⟩ := spec_iff.mp (address_or_none_spec base x hx)
  exact spec_of_eq (by simp only [vm.pool.linked, e, hz, bind_ok, ↓reduceIte, hg, hw, hd, hr, ho])
    vo

end Linked

/-- `set_previous`: the word of the link towards the head, and nothing for no frame. -/
theorem set_previous_spec (m : Slice U32) (f q : U32)
    (h : f.val = NO_FRAME ∨ 4 * f.val + 3 < m.val.length) :
    vm.pool.set_previous m f q ⦃ m' => m'.val.length = m.val.length ∧ ∀ k, word m' k =
      if f.val ≠ NO_FRAME ∧ k = 4 * f.val + 1 then q.val else word m k ⦄ := by
  by_cases e : f.val = NO_FRAME
  · refine spec_of_eq (a := m) ?_ ⟨rfl, fun k => (ite_eq_right fun c => c.1 e).symm⟩
    simp only [vm.pool.set_previous, bne_iff_ne, ne_eq, eq_none_iff.mpr e, not_true_eq_false,
      ↓reduceIte]
  · have hM : m.val.length ≤ Usize.max := m.property
    have hl := h.resolve_left e
    obtain ⟨w, _, i, _, _, hw, -, hi, -, -, -, vi, -, -⟩ := places (f := f) (by omega)
    obtain ⟨m', hm, lm, um⟩ := word_update m (i := i) q (by omega)
    refine spec_of_eq (a := m') ?_ ⟨lm, fun k => ?_⟩
    · simp only [vm.pool.set_previous, bne_iff_ne, ne_eq, mt eq_none_iff.mp e, not_false_eq_true,
        ↓reduceIte, hw, bind_ok, hi, hm]
    · rw [um k, vi]
      simp only [ne_eq, e, not_false_eq_true, true_and]

end Krepi.Proofs.Vm.Refinement.PoolLemmas
