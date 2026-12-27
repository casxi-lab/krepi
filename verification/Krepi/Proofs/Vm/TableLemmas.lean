module

public import Krepi.SpecProperties.PageTables.Properties
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.PageTables.AfterMapLemmas
import Krepi.Proofs.PageTables.BitLemmas
import Krepi.Proofs.PageTables.EntryLemmas
import Krepi.Proofs.PageTables.MapCheckLemmas
import Krepi.Proofs.PageTables.MapWriteLemmas
import Krepi.Proofs.PageTables.PoolLemmas
import Krepi.Proofs.PageTables.WalkLemmas
import Krepi.Proofs.PageTables.WellFormedLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the page entries of a well-formed table set

What the alignment with the page tables needs of `Tables::map_page`, `Tables::unmap_page` and
`Tables::lookup_page` on a well-formed table set:

- `walk_ends`: a walk never meets a bad descriptor;
- `mapPage_ok`: the map of a page that is not mapped succeeds when the tables that it takes are
  free, and `mapPage_after` gives the mapping and the slots with tables after it;
- `unmapPage_ok`: the unmap of a mapped page succeeds and gives its physical page, with the mapping
  and the slots with tables after it;
- `lookupPage_none` and `lookupPage_some`: the lookup by the mapping;
- `mem_gSlots` and `mem_pSlots`: the lists of the slots with tables of a set of the lower region.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.TableLemmas

open Krepi.Spec.PageTables
open Krepi.Proofs.PageTables

variable {r : Region} {N : Nat} {s : Tables r N} {base v p : UInt64} {bits : UInt8}

/-! ## The walk of a well-formed set -/

/-- Where the walk of an address ends in a well-formed set. -/
inductive Ends (s : Tables r N) (base v : UInt64) (bits : UInt8) : Prop where
  | root (h : s.walk2 base v = .ok none) (w : s.walk base v = .ok .root)
  | level2 {t2 : Nat} (h : s.walk2 base v = .ok (some (t2, 0)))
      (w : s.walk base v = .ok (.level2 t2))
  | block {t2 : Nat} {d : UInt64} (h : isReadWriteBlock d = true)
      (lt : (blockAddress d).toNat < 2 ^ bits.toNat) (w : s.walk base v = .ok (.block t2 d))
  | level3 {t2 t3 : Nat} {d : UInt64} (h : d = 0 ∨ ∃ k, d = descriptor k (outputAddress d))
      (w : s.walk base v = .ok (.level3 t2 t3 d))

/-- The walk of an address in a well-formed set meets no bad descriptor. -/
theorem walk_ends (hs : s.WellFormed base bits) (v : UInt64) : Ends s base v bits := by
  rcases hs.2.2.2.2.1 (index1 v) (index1_lt v) with h0 | ⟨t2, hp⟩
  · have h : s.walk2 base v = .ok none := walk2_ok.2 (.inl ⟨by rw [h0]; exact isValid_zero, rfl⟩)
    exact .root h (by unfold Tables.walk; rw [h]; rfl)
  · have h := walk2_of_pointsAt hp
    have hl : s.IsLevel2 base t2 := ⟨_, hp⟩
    rcases hs.2.2.2.2.2.1 t2 hl (index2 v) (index2_lt v) with h0 | ⟨t3, hq⟩ | ⟨hb, lt⟩
    · rw [h0] at h
      refine .level2 h ?_
      unfold Tables.walk
      simp only [h, bind, Except.bind, isValid_zero, Bool.not_false, ite_true, pure, Except.pure]
    · refine .level3 ?_ (walk_ok_level3.2 ⟨_, h, isValid_of_isPlain hq.2.1,
        by rw [typeBits_of_isPlain hq.2.1]; decide, hq.2.2, rfl⟩)
      exact (hs.2.2.2.2.2.2.1 t3 ⟨t2, _, hl, hq⟩ (index3 v) (index3_lt v)).imp_right (·.1)
    · have ht := typeBits_of_isReadWriteBlock hb
      exact .block hb lt (walk_ok_block.2 ⟨h, by unfold isValid; rw [ht]; decide,
        by rw [ht]; decide⟩)

/-- A page descriptor at the end of a walk is a page of the mapping. -/
private theorem M_of_walk (hr : r.holds v = true) (hv : v.toNat % PAGE_SIZE = 0) {t2 t3 : Nat}
    {d : UInt64} {k : Kind} (w : s.walk base v = .ok (.level3 t2 t3 d))
    (h : d = descriptor k (outputAddress d)) : s.M base v ⟨outputAddress d, k, .page⟩ :=
  ⟨hr, hv, .inl ⟨t2, t3, d, w, by rw [h]; exact typeBits_descriptor _ _,
    by rw [h]; exact ofPage_descriptor _ _, rfl, rfl⟩⟩

/-- The walk of a page of the mapping ends at its page descriptor. -/
private theorem walk_of_M {l : Leaf} (h : s.M base v l) (hf : l.form = .page) :
    ∃ t2 t3, s.walk base v = .ok (.level3 t2 t3 (descriptor l.kind l.pa)) ∧
      outputAddress (descriptor l.kind l.pa) = l.pa := by
  obtain ⟨-, -, ⟨t2, t3, d, w, -, hk, ha, -⟩ | ⟨-, -, -, -, -, hb, -⟩⟩ := h
  · have hd := List.find?_some hk
    rw [beq_iff_eq, ← ha] at hd
    rw [hd]
    exact ⟨t2, t3, w, ha.symm⟩
  · rw [hf] at hb; cases hb

/-- Without a page or a block of the mapping the walk ends at no valid leaf. -/
private theorem not_mapped (hs : s.WellFormed base bits) (hr : r.holds v = true)
    (hv : v.toNat % PAGE_SIZE = 0) (hn : s.Unmapped base v) :
    (∀ t2 d, s.walk base v ≠ .ok (.block t2 d)) ∧
      ∀ t2 t3 d, s.walk base v = .ok (.level3 t2 t3 d) → d = 0 := by
  rcases walk_ends hs v with ⟨-, w⟩ | ⟨-, w⟩ | ⟨h, lt, w⟩ | ⟨h, w⟩ <;> rw [w]
  · exact ⟨nofun, nofun⟩
  · exact ⟨nofun, nofun⟩
  · next d =>
    refine absurd ⟨hr, hv, .inr ⟨_, d, w, h, rfl, rfl, ?_⟩⟩
      (hn ⟨UInt64.ofNat ((blockAddress d).toNat + v.toNat % BLOCK_SIZE), .readWrite, .block⟩)
    have := (pool_ok_facts hs.1).2.2.2
    refine UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 from ?_)
    simp only [BLOCK_SIZE]
    omega
  · refine ⟨nofun, fun t2 t3 d e => ?_⟩
    cases e
    exact h.resolve_right fun ⟨k, hk⟩ => hn _ (M_of_walk hr hv w hk)

/-! ## The lookup -/

private theorem entry_ok (hs : s.WellFormed base bits) (hr : r.holds v = true)
    (hv : v.toNat % PAGE_SIZE = 0) : checkEntry r N v PAGE_SIZE base bits = .ok () :=
  checkEntry_ok.2 ⟨hv, hs.1.1, hr, hs.1.2.1, hs.1.2.2⟩

/-- The lookup of a page that is not mapped. -/
theorem lookupPage_none (hs : s.WellFormed base bits) (hr : r.holds v = true)
    (hv : v.toNat % PAGE_SIZE = 0) (hn : s.Unmapped base v) :
    s.lookupPage v base bits = .error .notMapped := by
  have h : s.pageLeaf base v = .error .notMapped := by
    obtain ⟨h1, h2⟩ := not_mapped hs hr hv hn
    unfold Tables.pageLeaf
    rcases walk_ends hs v with ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, -, w⟩ | ⟨-, w⟩
    · rw [w]; rfl
    · rw [w]; rfl
    · exact absurd w (h1 _ _)
    · obtain rfl := h2 _ _ _ w
      rw [w]; rfl
  unfold Tables.lookupPage
  rw [entry_ok hs hr hv, h]
  rfl

/-- The lookup of a mapped page gives its page descriptor. -/
theorem lookupPage_some (hs : s.WellFormed base bits) {l : Leaf} (h : s.M base v l)
    (hf : l.form = .page) : s.lookupPage v base bits = .ok (descriptor l.kind l.pa) ∧
      Kind.ofPage (descriptor l.kind l.pa) = some l.kind ∧
      outputAddress (descriptor l.kind l.pa) = l.pa := by
  obtain ⟨t2, t3, w, ha⟩ := walk_of_M h hf
  refine ⟨?_, ofPage_descriptor _ _, ha⟩
  unfold Tables.lookupPage
  rw [entry_ok hs h.1 h.2.1, pageLeaf_ok.2 ⟨t2, w, typeBits_descriptor _ _⟩]
  rfl

/-! ## The map of a page -/

/-- **The map of a page that is not mapped succeeds** when the tables that it takes are free: a
level 2 table unless the walk of the page finds one, and a level 3 table unless it finds one. -/
theorem mapPage_ok (hs : s.WellFormed base bits) (hr : r.holds v = true)
    (hv : v.toNat % PAGE_SIZE = 0) (hp : p.toNat % PAGE_SIZE = 0) (hb : p.toNat < 2 ^ bits.toNat)
    (hn : s.Unmapped base v) (k : Kind) {g b : Bool}
    (h2 : g = true ↔ ∃ t2 e2, s.walk2 base v = .ok (some (t2, e2)))
    (h3 : b = true ↔ ∃ t2 t3 d, s.walk base v = .ok (.level3 t2 t3 d))
    (hN : s.used + ((!g).toNat + (!b).toNat) ≤ N) :
    ∃ s' plan, s.mapPage v p k base bits = .ok (s', plan) ∧
      s'.used = s.used + ((!g).toNat + (!b).toNat) := by
  obtain ⟨n1, n2⟩ := not_mapped hs hr hv hn
  have hq : checkPhysical p PAGE_SIZE bits = .ok () := checkPhysical_ok.2 ⟨hp, hb⟩
  unfold Tables.mapPage
  rcases walk_ends hs v with ⟨h, w⟩ | ⟨h, w⟩ | ⟨-, -, w⟩ | ⟨-, w⟩
  · obtain rfl : g = false := by simpa [h] using h2
    obtain rfl : b = false := by simpa [w] using h3
    have hlt : ¬ N - s.used < 2 := by change s.used + 2 ≤ N at hN; omega
    simp only [entry_ok hs hr hv, hq, h, hlt, bind, Except.bind, pure, Except.pure, ite_false]
    exact ⟨_, _, rfl, rfl⟩
  · obtain rfl : g = true := by simpa [h] using h2
    obtain rfl : b = false := by simpa [w] using h3
    have hlt : ¬ N - s.used < 1 := by change s.used + 1 ≤ N at hN; omega
    simp only [entry_ok hs hr hv, hq, h, hlt, isValid_zero, Bool.not_false, bind, Except.bind, pure,
      Except.pure, ite_true, ite_false]
    exact ⟨_, _, rfl, rfl⟩
  · exact absurd w (n1 _ _)
  · obtain ⟨e2, h, hv2, hb2, hc, hd⟩ := walk_ok_level3.1 w
    rw [n2 _ _ _ w] at hd
    obtain rfl : g = true := by simpa [h] using h2
    obtain rfl : b = true := by simpa [w] using h3
    simp only [entry_ok hs hr hv, hq, h, hv2, hb2, hc, ← hd, isValid_zero, Bool.not_true, bind,
      Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    exact ⟨_, _, rfl, rfl⟩

/-- **The set after the map of a page**, once its plan has run: it is well-formed, its mapping has
the page more, and the 1 GiB slot and the 2 MiB slot of the page have their tables. -/
theorem mapPage_after {k : Kind} {s₁ : Tables r N} {plan : Plan} (hs : s.WellFormed base bits)
    (h : s.mapPage v p k base bits = .ok (s₁, plan)) :
    (s₁.apply plan).WellFormed base bits ∧
      (∀ v' l, (s₁.apply plan).M base v' l ↔ s.M base v' l ∨ (v' = v ∧ l = ⟨p, k, .page⟩)) ∧
      (∀ g, (s₁.apply plan).G base g ↔ s.G base g ∨ g = gib v) ∧
      ∀ b, (s₁.apply plan).P base b ↔ s.P base b ∨ b = blk v := by
  obtain ⟨pl, hl, happ, hN, -, hpa, hpb, -⟩ := mapPage_single hs h
  rw [happ]
  have hal : v.toNat % PAGE_SIZE = 0 := hl.align _ List.mem_cons_self
  have hout : outputAddress (descriptor k p) = p := by
    have := (pool_ok_facts hs.1).2.2.2
    rw [outputAddress_descriptor, outputAddress_of_aligned hpa (by omega)]
  refine ⟨final_wf hs hl hN, fun v' l => ?_, fun g => ?_, fun b => ?_⟩
  · rw [final_M_iff hs hl hN]
    refine or_congr_right ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left, Form.size, hout,
      ofPage_descriptor, reduceCtorEq, false_implies, and_true, forall_const, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨UInt64.toNat_inj.1 ?_, ?_⟩
      · simp only [PAGE_SIZE] at h1 h2 h3 hal; omega
      · obtain ⟨pa, kd, fm⟩ := l
        simp only at h4 h5 h6
        rw [h4, h5, h6]
    · rintro ⟨rfl, rfl⟩
      exact ⟨hal, Nat.le_refl _, by simp only [PAGE_SIZE]; omega, rfl, rfl, rfl⟩
  · rw [final_G_iff hs hl hN]
    simp
  · rw [final_P_iff hs hl hN]
    simp

/-! ## The unmap of a page -/

/-- A set whose entries are those of a well-formed set but the page leaf of `v`, cleared. -/
private theorem unmap_after {s' : Tables r N} (hs : s.WellFormed base bits) {t2 t3 : Nat}
    {d : UInt64} (hw : s.walk base v = .ok (.level3 t2 t3 d)) (hreg : r.holds v = true)
    (hv : v.toNat % PAGE_SIZE = 0) (hu : s'.used = s.used)
    (hent : ∀ t i, s'.entry t i = if t = t3 ∧ i = index3 v then 0 else s.entry t i) :
    (∀ v' l, s'.M base v' l ↔ v' ≠ v ∧ s.M base v' l) ∧
    (∀ g, s'.G base g ↔ s.G base g) ∧ (∀ b, s'.P base b ↔ s.P base b) := by
  have huniq := hs.2.2.2.2.2.2.2.2.2
  obtain ⟨hl2, hp2, hl3, -⟩ := wf_walk_level3 hs hw
  obtain ⟨e2v, hw2v, -⟩ := walk_ok_level3.1 hw
  have hp1 := (wf_walk2_some hs hw2v).1
  have hchild : ∀ e, s'.child? base e = s.child? base e := fun e => by
    unfold Tables.child?; rw [hu]
  have hroot : ∀ i, s'.entry 0 i = s.entry 0 i := fun i => by
    rw [hent, ite_of_neg (fun h => wf_level3_ne_zero hs hl3 h.1.symm)]
  have hw2 : ∀ w, s'.walk2 base w = s.walk2 base w := by
    intro w
    unfold Tables.walk2
    simp only [hroot, hchild]
    cases hvw : isValid (s.entry 0 (index1 w)) with
    | false => rfl
    | true =>
      cases hc : s.child? base (s.entry 0 (index1 w)) with
      | none => rfl
      | some c =>
        have hne : c ≠ t3 := by
          rintro rfl
          rcases hs.2.2.2.2.1 (index1 w) (index1_lt w) with h0 | ⟨c', hc'⟩
          · rw [h0, isValid_zero] at hvw; cases hvw
          · obtain rfl : c' = c := Option.some.inj (hc'.2.2.symm.trans hc)
            exact wf_not_level2_level3 hs ⟨_, hc'⟩ hl3
        simp only [hent, ite_of_neg fun h : c = t3 ∧ index2 w = index3 v => hne h.1]
  have hw3 : ∀ w a c x, s'.walk base w = .ok (.level3 a c x) ↔
      ∃ y, s.walk base w = .ok (.level3 a c y) ∧
        x = if c = t3 ∧ index3 w = index3 v then 0 else y := by
    intro w a c x
    simp only [walk_ok_level3, hw2, hchild, hent]
    constructor
    · rintro ⟨e2, h1, h2, h3, h4, h5⟩; exact ⟨_, ⟨e2, h1, h2, h3, h4, rfl⟩, h5⟩
    · rintro ⟨-, ⟨e2, h1, h2, h3, h4, rfl⟩, h5⟩; exact ⟨e2, h1, h2, h3, h4, h5⟩
  have hsame : ∀ w a c x, r.holds w = true → w.toNat % PAGE_SIZE = 0 →
      s.walk base w = .ok (.level3 a c x) → ((c = t3 ∧ index3 w = index3 v) ↔ w = v) := by
    intro w a c x hr' ha' h
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, h3eq⟩
      obtain ⟨hl2', hp2', -, -⟩ := wf_walk_level3 hs h
      obtain ⟨e2, h1, -⟩ := walk_ok_level3.1 h
      obtain ⟨rfl, e2eq⟩ := huniq _ _ _ _ _ (.inr hl2') (.inr hl2) hp2' hp2
      obtain ⟨-, e1eq⟩ := huniq _ _ _ _ _ (.inl rfl) (.inl rfl) (wf_walk2_some hs h1).1 hp1
      exact eq_of_index hr' hreg e1eq e2eq h3eq ha' hv
    · rintro rfl
      rw [hw, Except.ok.injEq, Reach.level3.injEq] at h
      exact ⟨h.2.1.symm, rfl⟩
  refine ⟨fun w l => ?_, fun g => by simp only [Tables.G, hw2], fun b => ?_⟩
  · unfold Tables.M
    constructor
    · rintro ⟨hr', ha', ⟨a, c, x, h, h1, h2⟩ | ⟨a, x, h, h1⟩⟩
      · obtain ⟨y, hy, rfl⟩ := (hw3 ..).1 h
        have hi := hsame w a c y hr' ha' hy
        by_cases e : w = v
        · rw [ite_of_pos (hi.2 e)] at h1; exact absurd h1 (by decide)
        · rw [ite_of_neg (mt hi.1 e)] at h1 h2
          exact ⟨e, hr', ha', .inl ⟨a, c, y, hy, h1, h2⟩⟩
      · have hy : s.walk base w = .ok (.block a x) := by
          rw [walk_ok_block, ← hw2]; exact walk_ok_block.1 h
        refine ⟨?_, hr', ha', .inr ⟨a, x, hy, h1⟩⟩
        rintro rfl
        rw [hw] at hy; cases hy
    · rintro ⟨e, hr', ha', ⟨a, c, x, h, h1⟩ | ⟨a, x, h, h1⟩⟩
      · exact ⟨hr', ha', .inl ⟨a, c, x, (hw3 ..).2
          ⟨x, h, (ite_of_neg (mt (hsame w a c x hr' ha' h).1 e)).symm⟩, h1⟩⟩
      · refine ⟨hr', ha', .inr ⟨a, x, ?_, h1⟩⟩
        rw [walk_ok_block, hw2]; exact walk_ok_block.1 h
  · unfold Tables.P
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [hw3]
    exact ⟨fun ⟨a, c, _, y, h, _⟩ => ⟨a, c, y, h⟩, fun ⟨a, c, y, h⟩ => ⟨a, c, _, y, h, rfl⟩⟩

/-- **The unmap of a mapped page succeeds** and gives its physical page. Once its plan has run the
set is well-formed, its mapping has lost the page, and its tables stay. -/
theorem unmapPage_ok (hs : s.WellFormed base bits) {l : Leaf} (h : s.M base v l)
    (hf : l.form = .page) : ∃ plan, s.unmapPage v base bits = .ok (plan, l.pa) ∧
      (s.apply plan).WellFormed base bits ∧
      (∀ v' l, (s.apply plan).M base v' l ↔ v' ≠ v ∧ s.M base v' l) ∧
      (∀ g, (s.apply plan).G base g ↔ s.G base g) ∧
      ∀ b, (s.apply plan).P base b ↔ s.P base b := by
  obtain ⟨t2, t3, w, ha⟩ := walk_of_M h hf
  have hl := (wf_walk_level3 hs w).2.2.1
  refine ⟨[.store t3 (index3 v) INVALID, .invalidate v], ?_, ?_, ?_⟩
  · unfold Tables.unmapPage
    rw [entry_ok hs h.1 h.2.1, pageLeaf_ok.2 ⟨t2, w, typeBits_descriptor _ _⟩]
    exact congrArg (fun a => Except.ok (_, a)) ha
  · exact wf_setLeaf hs (wf_level3_ne_zero hs hl) (wf_level3_lt hl).1 (index3_lt v)
      (wf_level3_not_plain hs hl (index3_lt v)) isPlain_zero (fun _ => .inl rfl) fun _ => .inl rfl
  · exact unmap_after hs w h.1 h.2.1 rfl fun t i =>
      entry_store (s := s) (u := s.used) (d := 0) (wf_level3_lt hl).2 (index3_lt v) t i

/-! ## The slots with tables of a set of the lower region -/

section Lower

variable {s : Tables .lower N}

private theorem holds_lower : Region.lower.holds v = true ↔ v.toNat < 549755813888 := by
  rw [Region.holds, decide_eq_true_eq]
  exact Iff.rfl

private theorem toNat_down (m : Nat) : (UInt64.ofNat (v.toNat / m * m)).toNat = v.toNat / m * m :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) v.toNat_lt)

private theorem walk2_some {a : UInt64} :
    (∃ t2 e2, s.walk2 base a = .ok (some (t2, e2))) ↔
      isValid (s.entry 0 (index1 a)) = true ∧
        ∃ t, s.child? base (s.entry 0 (index1 a)) = some t := by
  constructor
  · rintro ⟨t2, e2, h⟩
    rcases walk2_ok.1 h with ⟨-, h⟩ | ⟨t, h1, h2, -⟩
    · cases h
    · exact ⟨h1, t, h2⟩
  · rintro ⟨h1, t, h2⟩
    exact ⟨t, _, walk2_ok.2 (.inr ⟨t, h1, h2, rfl⟩)⟩

/-- The 1 GiB slot of an address has its level 2 table when the walk of the address finds one. -/
theorem G_gib (hr : Region.lower.holds v = true) :
    s.G base (gib v) ↔ ∃ t2 e2, s.walk2 base v = .ok (some (t2, e2)) := by
  have hv := holds_lower.1 hr
  have hg : (gib v).toNat = v.toNat / GIB_SIZE * GIB_SIZE := toNat_down GIB_SIZE
  have h1 : index1 (gib v) = index1 v := by
    simp only [index1, hg, GIB_SIZE, ENTRIES]; omega
  unfold Tables.G
  rw [walk2_some, walk2_some, h1, holds_lower, hg]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, Nat.mul_mod_left _ _, h⟩⟩
  simp only [GIB_SIZE]; omega

/-- The 2 MiB slot of an address has its level 3 table when the walk of the address finds one. -/
theorem P_blk (hr : Region.lower.holds v = true) :
    s.P base (blk v) ↔ ∃ t2 t3 d, s.walk base v = .ok (.level3 t2 t3 d) := by
  have hv := holds_lower.1 hr
  have hg : (blk v).toNat = v.toNat / BLOCK_SIZE * BLOCK_SIZE := toNat_down BLOCK_SIZE
  have h2 : s.walk2 base (blk v) = s.walk2 base v := by
    have h1 : index1 (blk v) = index1 v := by
      simp only [index1, hg, GIB_SIZE, BLOCK_SIZE, ENTRIES]; omega
    have h2 : index2 (blk v) = index2 v := by
      simp only [index2, hg, BLOCK_SIZE, ENTRIES]; omega
    unfold Tables.walk2; rw [h1, h2]
  unfold Tables.P
  rw [holds_lower, hg]
  simp only [walk_ok_level3, h2]
  constructor
  · rintro ⟨-, -, t2, t3, -, e2, h1, h2, h3, h4, -⟩
    exact ⟨t2, t3, _, e2, h1, h2, h3, h4, rfl⟩
  · rintro ⟨t2, t3, -, e2, h1, h2, h3, h4, -⟩
    exact ⟨by simp only [BLOCK_SIZE]; omega, Nat.mul_mod_left _ _, t2, t3, _, e2, h1, h2, h3, h4,
      rfl⟩

/-- The list of the 1 GiB slots with a level 2 table. -/
theorem mem_gSlots {g : UInt64} : g ∈ s.gSlots base ↔ s.G base g := by
  unfold Tables.gSlots Tables.G
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi := List.mem_range.1 hi
    dsimp only at h
    split at h
    · next x e =>
      obtain rfl := Option.some.inj h
      have n : (UInt64.ofNat (Region.lower.first + i * GIB_SIZE)).toNat = 1073741824 * i := by
        rw [UInt64.toNat_ofNat_of_lt'] <;> simp only [Region.first, GIB_SIZE, ENTRIES] at *
        · omega
        · show _ < 2 ^ 64; omega
      simp only [ENTRIES] at hi
      exact ⟨holds_lower.2 (by omega), by rw [n, GIB_SIZE]; omega, x.1, x.2, e⟩
    · cases h
  · rintro ⟨h1, h2, t2, e2, h⟩
    have h1 := holds_lower.1 h1
    simp only [GIB_SIZE] at h2
    have e : UInt64.ofNat (Region.lower.first + g.toNat / GIB_SIZE * GIB_SIZE) = g := by
      rw [show Region.lower.first + g.toNat / GIB_SIZE * GIB_SIZE = g.toNat by
        simp only [Region.first, GIB_SIZE]; omega]
      exact UInt64.ofNat_toNat
    refine ⟨g.toNat / GIB_SIZE, List.mem_range.2 (by simp only [GIB_SIZE, ENTRIES]; omega), ?_⟩
    dsimp only
    rw [e, h]

/-- The list of the 2 MiB slots with a level 3 table. -/
theorem mem_pSlots {b : UInt64} : b ∈ s.pSlots base ↔ s.P base b := by
  unfold Tables.pSlots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨h1, h2, -⟩ := mem_gSlots.1 hg
    have h1 := holds_lower.1 h1
    obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 h
    have hj := List.mem_range.1 hj
    simp only [GIB_SIZE, ENTRIES] at h2 hj
    dsimp only at h
    split at h
    · next t2 t3 d e =>
      obtain rfl := Option.some.inj h
      have n : (g + UInt64.ofNat (j * BLOCK_SIZE)).toNat = g.toNat + 2097152 * j := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt'] <;> simp only [BLOCK_SIZE]
        · omega
        · show _ < 2 ^ 64; omega
      exact ⟨holds_lower.2 (by omega), by rw [n, BLOCK_SIZE]; omega, t2, t3, d, e⟩
    · cases h
  · rintro ⟨h1, h2, t2, t3, d, h⟩
    have hb := holds_lower.1 h1
    simp only [BLOCK_SIZE] at h2
    obtain ⟨e2, hw, -⟩ := walk_ok_level3.1 h
    refine ⟨gib b, mem_gSlots.2 ((G_gib h1).2 ⟨t2, e2, hw⟩), List.mem_filterMap.2
      ⟨index2 b, List.mem_range.2 (index2_lt b), ?_⟩⟩
    have e : gib b + UInt64.ofNat (index2 b * BLOCK_SIZE) = b := by
      apply UInt64.toNat_inj.1
      have hg : (gib b).toNat = b.toNat / GIB_SIZE * GIB_SIZE := toNat_down GIB_SIZE
      rw [UInt64.toNat_add, hg, UInt64.toNat_ofNat_of_lt'] <;>
        simp only [index2, GIB_SIZE, BLOCK_SIZE, ENTRIES]
      · omega
      · show _ < 2 ^ 64; omega
    dsimp only
    rw [e, h]

end Lower

end Krepi.Proofs.Vm.TableLemmas
