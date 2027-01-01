module

public import Krepi.Statements.Vm.Config
public import Krepi.Proofs.Vm.Refinement.TryLemmas
import Krepi.Proofs.Objects.Refinement.CapacitiesSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the check of the capacity record

- `le32_spec`: the little-endian value of four bytes of the record.
- `metadata_pages_spec`: the pages of the frame metadata, whose products fit 64 bits for any two
  numbers of 32 bits.
- `check_config_spec`: `vm::check_config` on each path: a short record, each of the three counts
  at 0, too many frames, a reserved field that is not 0, and the `Config`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Objects (le32)
open Krepi.Spec.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ConfigLemmas

/-- A byte of a slice as the specification reads it from the bytes of the slice. -/
theorem byte_read {l : List U8} {k : Nat} {h : k < l.length} {x : U8} (hx : x = l[k]) :
    ((l.map byte).getD k 0).toNat = x.val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, ← hx,
    Option.map_some, Option.getD_some, byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

/-- `le32(bytes, index)`, for four bytes at `index` that lie in the slice. -/
theorem le32_spec (bytes : Slice U8) (off : Usize) (h : off.val + 4 ≤ bytes.length) :
    vm.le32 bytes off ⦃ v => word32 v = le32 (bytes.val.map byte) off.val ⦄ := by
  unfold vm.le32
  step*
  have g0 := byte_read i_post
  have g1 := byte_read i3_post
  have g2 := byte_read i8_post
  have g3 := byte_read i13_post
  rw [i2_post] at g1
  rw [i7_post] at g2
  rw [i12_post] at g3
  rw [le32, ← UInt32.toNat_inj, word32_toNat, UInt32.toNat_ofNat', g0, g1, g2, g3]
  have b0 : i.val < 2 ^ 8 := i.hmax
  have b1 : i3.val < 2 ^ 8 := i3.hmax
  have b2 : i8.val < 2 ^ 8 := i8.hmax
  have b3 : i13.val < 2 ^ 8 := i13.hmax
  have e5 : i5.val = i3.val * 2 ^ 8 := by
    rw [i5_post, i4_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  have e6 : i6.val = i3.val * 2 ^ 8 + i.val := by
    rw [i6_post, UScalar.val_or, e5, i1_post, U8.cast_U32_val_eq, caps_or_add 8 b0]
  have e10 : i10.val = i8.val * 2 ^ 16 := by
    rw [i10_post, i9_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  have e11 : i11.val = i8.val * 2 ^ 16 + (i3.val * 2 ^ 8 + i.val) := by
    rw [i11_post, UScalar.val_or, e6, e10, caps_or_add 16 (by omega)]
  have e15 : i15.val = i13.val * 2 ^ 24 := by
    rw [i15_post, i14_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_or, e11, e15, caps_or_add 24 (by omega)]
  omega

/-- `metadata_pages`, of any two numbers of 32 bits. -/
theorem metadata_pages_spec (f q : U32) :
    vm.metadata_pages f q ⦃ n => n.val = metadataPages f.val q.val ⦄ := by
  have hf := u32_lt f
  have hq := u32_lt q
  have f1 := U32.cast_U64_val_eq f
  have q1 := U32.cast_U64_val_eq q
  have c4 : (UScalar.cast .U64 (4#usize : Usize)).val = 4 :=
    (UScalar.cast_val_eq .U64 (4#usize : Usize)).trans rfl
  have c2 : (UScalar.cast .U64 (2#usize : Usize)).val = 2 :=
    (UScalar.cast_val_eq .U64 (2#usize : Usize)).trans rfl
  have c : (4#u64 : U64).val = 4 := rfl
  have c1 : (1#u64 : U64).val = 1 := rfl
  have cM := U64.max_eq
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (U64.mul_spec (x := UScalar.cast .U64 f)
    (y := UScalar.cast .U64 (4#usize : Usize)) (by rw [f1, c4]; omega))
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (U64.mul_spec (x := UScalar.cast .U64 q)
    (y := UScalar.cast .U64 (2#usize : Usize)) (by rw [q1, c2]; omega))
  rw [f1, c4] at vx
  rw [q1, c2] at vy
  obtain ⟨w, hw, vw⟩ := spec_iff.mp (U64.add_spec (x := x) (y := y) (by omega))
  obtain ⟨b, hb, vb⟩ := spec_iff.mp (U64.mul_spec (x := w) (y := 4#u64) (by rw [c]; omega))
  rw [c] at vb
  have rem : (b % 4096#u64 : Result U64) ⦃ r => r.val = b.val % 4096 ⦄ := by step*
  have div : (b / 4096#u64 : Result U64) ⦃ d => d.val = b.val / 4096 ⦄ := by step*
  obtain ⟨r, hr, vr⟩ := spec_iff.mp rem
  obtain ⟨d, hd, vd⟩ := spec_iff.mp div
  have e : metadataPages f.val q.val = (16 * f.val + 8 * q.val + 4095) / 4096 := rfl
  rw [e]
  by_cases z : r = 0#u64
  · have z' : r.val = 0 := congrArg UScalar.val z
    refine spec_of_eq (a := d) ?_ (by omega)
    simp only [vm.metadata_pages, frame_words_eq, head_words_eq, word_bytes_eq, page_size_eq, lift,
      bind_ok, hx, hy, hw, hb, hr, z, ↓reduceIte, hd]
  · have z' : r.val ≠ 0 := fun o => z (UScalar.eq_of_val_eq o)
    obtain ⟨n, hn, vn⟩ := spec_iff.mp (U64.add_spec (x := d) (y := 1#u64) (by omega))
    refine spec_of_eq (a := n) ?_ (by omega)
    simp only [vm.metadata_pages, frame_words_eq, head_words_eq, word_bytes_eq, page_size_eq, lift,
      bind_ok, hx, hy, hw, hb, hr, z, ↓reduceIte, hd, hn]

/-- `checkConfig` by its checks on the numbers of a decoded part. -/
theorem checkConfig_eq {B : List UInt8} {q : UInt32} {x y z w : U32}
    (hd : Part.decode B = some ⟨word32 x, word32 y, word32 z, word32 w⟩) : checkConfig B q =
      if (1 ≤ x.val ∧ 1 ≤ y.val ∧ 1 ≤ z.val ∧ z.val ≤ 4194304) ∧ w.val = 0 then
        .ok ⟨word32 x, word32 y, word32 z, z.val, metadataPages z.val q.toNat⟩
      else .error .invalidConfiguration := by
  have hp : Part.check2 ⟨word32 x, word32 y, word32 z, word32 w⟩ = true ↔
      1 ≤ x.val ∧ 1 ≤ y.val ∧ 1 ≤ z.val ∧ z.val ≤ MAX_POOL_PAGES := by
    simp only [Part.check2, word32_toNat, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hw : Part.check3 ⟨word32 x, word32 y, word32 z, word32 w⟩ = true ↔ w.val = 0 := by
    change (word32 w == 0) = true ↔ _
    exact beq_iff_eq.trans word32_eq_iff
  by_cases h2 : Part.check2 ⟨word32 x, word32 y, word32 z, word32 w⟩ = true
  · by_cases h3 : Part.check3 ⟨word32 x, word32 y, word32 z, word32 w⟩ = true
    · refine Eq.trans ?_ (ite_eq_left ⟨hp.mp h2, hw.mp h3⟩).symm
      simp only [checkConfig, hd, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        word32_toNat]
    · refine Eq.trans ?_ (ite_eq_right fun o => h3 (hw.mpr o.2)).symm
      simp only [checkConfig, hd, h2, Bool.eq_false_iff.mpr h3, Bool.not_true, Bool.false_eq_true,
        Bool.not_false, ↓reduceIte]
  · refine Eq.trans ?_ (ite_eq_right fun o => h2 (hp.mpr o.1)).symm
    simp only [checkConfig, hd, Bool.eq_false_iff.mpr h2, Bool.not_false, ↓reduceIte]

/-- `check_config` of any bytes and any process capacity. -/
theorem check_config_spec (record : Slice U8) (processes : U32) :
    vm.check_config record processes ⦃ r => Agrees (fun c C => configOf c = C) errorOf r
      (checkConfig (record.val.map byte) (word32 processes)) ⦄ := by
  have hl : (Slice.len record).val = record.val.length := Slice.len_val record
  by_cases hs : Slice.len record < 64#usize
  · have hs' : record.val.length < 64 := by scalar_tac
    have e : checkConfig (record.val.map byte) (word32 processes) =
        .error .invalidConfiguration := by
      have hd : Part.decode (record.val.map byte) = none := by
        unfold Part.decode
        exact ite_eq_left (by rw [List.length_map]; exact hs')
      simp only [checkConfig, hd]
    exact spec_of_eq (a := .Err .InvalidConfiguration)
      (by simp only [vm.check_config, record_end_eq, hs, ↓reduceIte]) (agrees_err_iff.mpr e)
  have hs' : 64 ≤ record.val.length := by scalar_tac
  have at4 : ∀ k : Usize, k.val + 4 ≤ 64 → ∃ v, vm.le32 record k = ok v ∧
      word32 v = le32 (record.val.map byte) k.val := fun k hk =>
    spec_iff.mp (le32_spec record k (Nat.le_trans hk hs'))
  obtain ⟨x, hx, vx⟩ := at4 48#usize (by decide)
  obtain ⟨y, hy, vy⟩ := at4 52#usize (by decide)
  obtain ⟨z, hz, vz⟩ := at4 56#usize (by decide)
  obtain ⟨w, hw, vw⟩ := at4 60#usize (by decide)
  have hd : Part.decode (record.val.map byte) =
      some ⟨word32 x, word32 y, word32 z, word32 w⟩ := by
    rw [vx, vy, vz, vw]
    unfold Part.decode
    exact ite_eq_right (by rw [List.length_map]; exact Nat.not_lt_of_le hs')
  have e := checkConfig_eq (q := word32 processes) hd
  have val0 : ∀ v : U32, v = 0#u32 ↔ v.val = 0 := fun v =>
    ⟨congrArg UScalar.val, fun o => UScalar.eq_of_val_eq o⟩
  have bad (h : ¬ ((1 ≤ x.val ∧ 1 ≤ y.val ∧ 1 ≤ z.val ∧ z.val ≤ 4194304) ∧ w.val = 0)) :
      Agrees (fun c C => configOf c = C) errorOf (.Err .InvalidConfiguration)
        (checkConfig (record.val.map byte) (word32 processes)) :=
    agrees_err_iff.mpr (e.trans (ite_eq_right h))
  by_cases h1 : x = 0#u32
  · have v1 := (val0 x).mp h1
    exact spec_of_eq (by simp only [vm.check_config, record_end_eq, hs, ↓reduceIte, hx, hy, hz,
      bind_ok, h1]) (bad (by omega))
  by_cases h2 : y = 0#u32
  · have v2 := (val0 y).mp h2
    exact spec_of_eq (by simp only [vm.check_config, record_end_eq, hs, ↓reduceIte, hx, hy, hz,
      bind_ok, h1, h2]) (bad (by omega))
  by_cases h3 : z = 0#u32
  · have v3 := (val0 z).mp h3
    exact spec_of_eq (by simp only [vm.check_config, record_end_eq, hs, ↓reduceIte, hx, hy, hz,
      bind_ok, h1, h2, h3]) (bad (by omega))
  by_cases h4 : z > 4194304#u32
  · have v4 : 4194304 < z.val := by scalar_tac
    exact spec_of_eq (by simp only [vm.check_config, record_end_eq, max_pool_pages_eq, hs,
      ↓reduceIte, hx, hy, hz, bind_ok, h1, h2, h3, h4]) (bad (by omega))
  by_cases h5 : w = 0#u32
  · obtain ⟨n, hn, vn⟩ := spec_iff.mp (metadata_pages_spec z processes)
    have v1 := mt (val0 x).mpr h1
    have v2 := mt (val0 y).mpr h2
    have v3 := mt (val0 z).mpr h3
    have v4 : z.val ≤ 4194304 := by scalar_tac
    have v5 := (val0 w).mp h5
    refine spec_of_eq (a := .Ok ⟨x, y, z, n⟩) ?_
      (agrees_ok_iff.mpr ⟨_, e.trans (ite_eq_left (by omega)), ?_⟩)
    · simp only [vm.check_config, record_end_eq, max_pool_pages_eq, hs, ↓reduceIte, hx, hy, hz,
        hw, bind_ok, h1, h2, h3, h4, bne_iff_ne, ne_eq, h5, not_true_eq_false, hn]
    · exact congrArg (fun k => (⟨word32 x, word32 y, word32 z, z.val, k⟩ : Krepi.Spec.Vm.Config))
        (vn.trans (by rw [word32_toNat]))
  · have v5 := mt (val0 w).mpr h5
    exact spec_of_eq (by simp only [vm.check_config, record_end_eq, max_pool_pages_eq, hs,
      ↓reduceIte, hx, hy, hz, hw, bind_ok, h1, h2, h3, h4, bne_iff_ne, ne_eq, h5,
      not_false_eq_true]) (bad (by omega))

end Krepi.Proofs.Vm.Refinement.ConfigLemmas
