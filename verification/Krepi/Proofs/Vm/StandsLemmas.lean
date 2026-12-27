module

public import Krepi.Proofs.Vm.SlotLemmas
public import Krepi.SpecProperties.Vm.AlignPages
import Krepi.Proofs.PageTables.PoolLemmas
import Krepi.Proofs.PageTables.WalkLemmas
import Krepi.Proofs.PageTables.WellFormedLemmas
import Krepi.Proofs.Vm.RangeLemmas
import Krepi.Proofs.Vm.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: a table set that stands for a space

`Stands` is `Krepi.SpecProperties.Vm.Represents` for the space of one process and a pool, without
the state. It reads of them the range of the pool, the leaves, the slots, the number of the tables
and the pages that a commit has still to map (`stands_congr`), and it stays when both sides change
together:

- `map_stands`: the map of a page without a leaf succeeds, for its tables are free, and gives a set
  that stands for the space with the leaf;
- `unmap_stands`: the unmap of the page of a leaf succeeds, gives its frame, and leaves a set that
  stands for the space without the leaf;
- `commit_stands`: the write-back of a commit, which counts the tables of its new slots ahead of
  the set;
- `new_stands`: the set of `Tables::new`, for the space of a new process;
- `lookup_stands`: the lookup of a page of the window reads the leaves.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.StandsLemmas

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.PageTables (BLOCK_SIZE ENTRIES Kind PAGE_SIZE PoolOk Tables blk descriptor gib
  outputAddress)
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.TableLemmas

variable {T : Tables .lower 32} {base : UInt64} {bits : UInt8} {p : Pool} {x : Space}
  {rows : Nat} {c : List Holding} {s : State} {i : Nat}

/-- What `Represents` says of the space `x` of a process and of the pool `p`. -/
structure Stands (T : Tables .lower 32) (base : UInt64) (bits : UInt8) (p : Pool) (x : Space) :
    Prop where
  formed : T.WellFormed base bits
  within : p.base.toNat + PAGE_SIZE * p.frames ≤ 2 ^ bits.toNat
  leaf : ∀ l ∈ x.leaves, T.M base (pageAddress l.page) (mappingOf p l)
  only : ∀ (v : UInt64) (m : PageTables.Leaf), T.M base v m →
    (WINDOW.contains v.toNat = true ∨ p.base.toNat ≤ m.pa.toNat ∧
      m.pa.toNat < p.base.toNat + PAGE_SIZE * p.frames) →
    ∃ l ∈ x.leaves, v = pageAddress l.page ∧ m = mappingOf p l
  level3 : ∀ k < 512, T.P base (slotAddress k) → k ∈ x.head.slots
  slots : ∀ k ∈ x.head.slots, T.P base (slotAddress k) ∨ Mapping x.head k
  level2 : T.G base (slotAddress 0) → ∃ k ∈ x.head.slots, T.P base (slotAddress k)
  used : T.usedTables + toBuild T base x.head = x.tables

/-- `Represents` holds of a table set and a process slot exactly when the slot is occupied, its
tables have not been reset, and the set stands for its space. -/
theorem represents_iff : Represents T base bits s i ↔ s.occupied i = true ∧
    (s.spaceAt i).reset = false ∧ Stands T base bits s.pool (s.spaceAt i) :=
  ⟨fun ⟨h1, h2, a, b, c, d, e, f, g, h⟩ => ⟨h1, h2, a, b, c, d, e, f, g, h⟩,
    fun ⟨h1, h2, a, b, c, d, e, f, g, h⟩ => ⟨h1, h2, a, b, c, d, e, f, g, h⟩⟩

/-- A set stands for every space and pool that agree in what `Stands` reads. -/
theorem stands_congr {p' : Pool} {x' : Space} (H : Stands T base bits p x) (hb : p'.base = p.base)
    (hf : p'.frames = p.frames) (hl : x'.leaves = x.leaves) (hs : x'.head.slots = x.head.slots)
    (ht : x'.tables = x.tables) (hm : ∀ k, Mapping x.head k → Mapping x'.head k) :
    Stands T base bits p' x' := by
  have e : ∀ l, mappingOf p' l = mappingOf p l := fun l => by
    simp only [mappingOf, frameAddress, Pool.addressOf, hb]
  refine ⟨H.formed, by rw [hb, hf]; exact H.within, ?_, ?_, by rw [hs]; exact H.level3, ?_,
    by rw [hs]; exact H.level2, ?_⟩
  · simpa only [hl, e] using H.leaf
  · simpa only [hl, e, hb, hf] using H.only
  · rw [hs]; exact fun k hk => (H.slots k hk).imp_right (hm k)
  · rw [ht, ← H.used]; unfold toBuild; rw [hs]

/-- Only a commit has pages that it has still to map. -/
theorem not_mapping {h : Regions} (hc : ∀ w, h.cursor ≠ some (.commit w)) (k : Nat) :
    ¬ Mapping h k := fun ⟨w, e, _⟩ => hc w e

/-! ## Addresses -/

private theorem window_iff (a : Nat) : WINDOW.contains a = true ↔ VM_START ≤ a ∧ a < VM_END := by
  rw [Window.contains, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rfl

private theorem toNat_page {q : Nat} (h : addressOf q < VM_END) :
    (pageAddress q).toNat = 4096 * q :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))

private theorem page_inj {q u : Nat} (h : addressOf q < VM_END) (h' : addressOf u < VM_END)
    (e : pageAddress q = pageAddress u) : q = u := by
  have := congrArg UInt64.toNat e
  rw [toNat_page h, toNat_page h'] at this
  omega

private theorem toNat_slot {k : Nat} (h : k < 512) :
    (slotAddress k).toNat = 275951648768 + 2097152 * k :=
  UInt64.toNat_ofNat_of_lt' (show 275951648768 + 2097152 * k < 2 ^ 64 by omega)

private theorem slot_inj {j k : Nat} (h : j < 512) (h' : k < 512)
    (e : slotAddress j = slotAddress k) : j = k := by
  have := congrArg UInt64.toNat e
  rw [toNat_slot h, toNat_slot h'] at this
  omega

/-- The address of a page of the window, with its slots. -/
private theorem page_facts {q : Nat} (h1 : VM_START ≤ addressOf q) (h2 : addressOf q < VM_END) :
    PageTables.Region.lower.holds (pageAddress q) = true ∧
      (pageAddress q).toNat % PAGE_SIZE = 0 ∧ WINDOW.contains (pageAddress q).toNat = true ∧
      blk (pageAddress q) = slotAddress (slotOf q) ∧ gib (pageAddress q) = slotAddress 0 := by
  have e := toNat_page h2
  refine ⟨?_, by rw [e]; exact Nat.mul_mod_right 4096 q,
    (window_iff _).2 (by rw [e]; exact ⟨h1, h2⟩), ?_, ?_⟩
  · refine decide_eq_true (Nat.lt_trans (e ▸ h2 : (pageAddress q).toNat < VM_END) (by decide))
  · unfold blk slotAddress
    rw [e]
    refine congrArg UInt64.ofNat ?_
    simp only [addressOf, PAGE_SIZE, VM_START, VM_END, BLOCK_SIZE, WINDOW, slotOf, ENTRIES] at *
    omega
  · unfold gib slotAddress
    rw [e]
    refine congrArg UInt64.ofNat ?_
    simp only [addressOf, PAGE_SIZE, VM_START, VM_END, BLOCK_SIZE, WINDOW,
      PageTables.GIB_SIZE] at *
    omega

/-- The address of a frame of the pool. -/
private theorem frame_facts (hw : p.base.toNat + PAGE_SIZE * p.frames ≤ 2 ^ 48) {f : Nat}
    (hf : f < p.frames) : (frameAddress p f).toNat = p.base.toNat + 4096 * f :=
  UInt64.toNat_ofNat_of_lt' (show p.base.toNat + 4096 * f < 2 ^ 64 by
    simp only [PAGE_SIZE] at hw; omega)

private theorem low (h : Shape rows x c) : ∀ l ∈ x.leaves, addressOf l.page < VM_END :=
  fun l hl => (h.held l hl).elim (·.2.1) fun h => Nat.lt_trans h.1 (by decide)

private theorem width (H : Stands T base bits p x) :
    p.base.toNat + PAGE_SIZE * p.frames ≤ 2 ^ 48 :=
  Nat.le_trans H.within (PageTables.pool_ok_facts H.formed.1).2.2.2

/-! ## The tables still to build -/

private theorem has_p {b : UInt64} : (T.pSlots base).contains b = true ↔ T.P base b := by
  rw [List.contains_iff_mem, mem_pSlots]

private theorem has_g {g : UInt64} : (T.gSlots base).contains g = true ↔ T.G base g := by
  rw [List.contains_iff_mem, mem_gSlots]

/-- With a slot in the region table, the tables to build are those of the slots without a level 3
table and the level 2 table of the window. -/
private theorem toBuild_eq {h : Regions} (hs : h.slots ≠ []) : toBuild T base h =
    h.slots.countP (fun k => !(T.pSlots base).contains (slotAddress k)) +
      (!(T.gSlots base).contains (slotAddress 0)).toNat := by
  unfold toBuild
  cases (T.gSlots base).contains (slotAddress 0) <;> simp [hs]

private theorem countP_drop {k : Nat} {f g : Nat → Bool} (e : g k = false) : ∀ {l : List Nat},
    l.Nodup → k ∈ l → (∀ j ∈ l, j ≠ k → f j = g j) → l.countP f = l.countP g + (f k).toNat
  | a :: l, hd, hk, h => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    rw [List.countP_cons, List.countP_cons]
    by_cases q : a = k
    · subst q
      have : l.countP f = l.countP g := List.countP_congr fun j hj => by
        rw [h j (List.mem_cons_of_mem _ hj) fun q => hn (q ▸ hj)]
      rw [this, e]
      cases f a <;> simp
    · rw [countP_drop e hd ((List.mem_cons.1 hk).resolve_left (Ne.symm q)) fun j hj =>
        h j (List.mem_cons_of_mem _ hj), h a List.mem_cons_self q]
      omega

/-! ## The map of a page -/

/-- A page of the window without a leaf is not mapped. -/
private theorem unmapped (H : Stands T base bits p x) (sh : Shape rows x c) {q : Nat}
    (h1 : VM_START ≤ addressOf q) (h2 : addressOf q < VM_END) (hq : x.leafAt q = none) :
    T.Unmapped base (pageAddress q) := fun m hm => by
  obtain ⟨l, hl, e, -⟩ := H.only _ m hm (.inl (page_facts h1 h2).2.2.1)
  exact leafAt_eq_none.1 hq l hl (page_inj (low sh l hl) h2 e.symm)

/-- **The map of a page of the window without a leaf, in a recorded slot, to a frame of the pool**
succeeds, and the set after its plan stands for the space with the leaf, when each other slot in
which a commit had a page still to map has one in that space too. -/
theorem map_stands (H : Stands T base bits p x) (sh : Shape rows x c) (hx : x.reset = false)
    (ha : p.base.toNat % PAGE_SIZE = 0) {q f : Nat} (h1 : VM_START ≤ addressOf q)
    (h2 : addressOf q < VM_END) (hq : x.leafAt q = none) (hk : slotOf q ∈ x.head.slots)
    (hf : f < p.frames) (k : Kind) : ∃ T' plan,
      T.mapPage (pageAddress q) (frameAddress p f) k base bits = .ok (T', plan) ∧
      ∀ x' : Space, x'.leaves = ⟨q, f, k⟩ :: x.leaves → x'.head.slots = x.head.slots →
        x'.tables = x.tables → (∀ j, Mapping x.head j → j = slotOf q ∨ Mapping x'.head j) →
        Stands (T'.apply plan) base bits p x' := by
  have cn := sh.counted hx
  obtain ⟨w1, w2, w3, w4, w5⟩ := page_facts h1 h2
  have hfa := frame_facts (width H) hf
  have un := unmapped H sh h1 h2 hq
  have ne : x.head.slots ≠ [] := List.ne_nil_of_mem hk
  have hg : (T.gSlots base).contains (slotAddress 0) = true ↔
      ∃ t2 e2, T.walk2 base (pageAddress q) = .ok (some (t2, e2)) := by rw [has_g, ← w5, G_gib w1]
  have hp : (T.pSlots base).contains (slotAddress (slotOf q)) = true ↔
      ∃ t2 t3 d, T.walk base (pageAddress q) = .ok (.level3 t2 t3 d) := by
    rw [has_p, ← w4, P_blk w1]
  have pos : (!(T.pSlots base).contains (slotAddress (slotOf q))).toNat ≤
      x.head.slots.countP (fun k => !(T.pSlots base).contains (slotAddress k)) := by
    cases e : (T.pSlots base).contains (slotAddress (slotOf q)) with
    | true => exact Nat.zero_le _
    | false => exact List.countP_pos_iff.2 ⟨_, hk, by rw [e]; rfl⟩
  have hu : T.used + _ = _ := H.used
  have hb := cn.bound
  rw [toBuild_eq ne] at hu
  simp only [TABLES_PER_SPACE] at hb
  have hw := H.within
  simp only [PAGE_SIZE] at hw ha
  obtain ⟨T', plan, e, hu'⟩ := mapPage_ok H.formed w1 w2
    (show (frameAddress p f).toNat % PAGE_SIZE = 0 by rw [hfa]; simp only [PAGE_SIZE]; omega)
    (by omega) un k hg hp (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := mapPage_after H.formed e
  have p4 : ∀ j < 512, (T'.apply plan).P base (slotAddress j) ↔
      T.P base (slotAddress j) ∨ j = slotOf q := fun j hj => by
    rw [a4, w4]
    exact or_congr_right ⟨slot_inj hj (slotOf_lt q), congrArg _⟩
  have mine := (p4 _ (slotOf_lt q)).2 (.inr rfl)
  refine ⟨T', plan, e, fun x' el es et hm => ⟨a1, H.within, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl
    rw [el] at hl
    rw [a2]
    rcases List.mem_cons.1 hl with rfl | hl
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (H.leaf l hl)
  · intro v m hm hv
    rw [el]
    rcases (a2 v m).1 hm with hm | ⟨rfl, rfl⟩
    · obtain ⟨l, hl, h⟩ := H.only v m hm hv
      exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
    · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
  · intro j hj h
    rw [es]
    rcases (p4 j hj).1 h with h | rfl
    · exact H.level3 j hj h
    · exact hk
  · intro j hj
    rw [es] at hj
    have hl := cn.small j hj
    rcases H.slots j hj with h | h
    · exact .inl ((p4 j hl).2 (.inl h))
    · rcases hm j h with rfl | h
      · exact .inl mine
      · exact .inr h
  · exact fun _ => ⟨_, es ▸ hk, mine⟩
  · have g1 : ((T'.apply plan).gSlots base).contains (slotAddress 0) = true :=
      has_g.2 ((a3 _).2 (.inr w5.symm))
    have g2 := countP_drop (f := fun k => !(T.pSlots base).contains (slotAddress k))
      (g := fun k => !((T'.apply plan).pSlots base).contains (slotAddress k))
      (by rw [has_p.2 mine]; rfl) cn.nodup hk fun j hj hn => by
        refine congrArg _ (Bool.eq_iff_iff.2 ?_)
        rw [has_p, has_p, p4 j (cn.small j hj), or_iff_left hn]
    rw [toBuild_eq (es ▸ ne), et, es, g1]
    change T'.used + (_ + 0) = _
    omega

/-! ## The unmap of a page -/

/-- **The unmap of the page of a leaf** succeeds and gives the address of its frame, and the set
after its plan stands for the space without the leaf. -/
theorem unmap_stands (H : Stands T base bits p x) (sh : Shape rows x c) {q : Nat} {l : Leaf}
    (hl : x.leafAt q = some l) : ∃ plan,
      T.unmapPage (pageAddress q) base bits = .ok (plan, frameAddress p l.frame) ∧
      ∀ x' : Space, x'.leaves = x.leaves.filter (·.page != q) → x'.head.slots = x.head.slots →
        x'.tables = x.tables → (∀ j, Mapping x.head j → Mapping x'.head j) →
        Stands (T.apply plan) base bits p x' := by
  obtain ⟨hm, rfl⟩ := (leafAt_eq_some sh.pages).1 hl
  obtain ⟨plan, e, a1, a2, a3, a4⟩ := unmapPage_ok H.formed (H.leaf l hm) rfl
  refine ⟨plan, e, fun x' el es et hc => ⟨a1, H.within, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g hg
    rw [el, List.mem_filter, bne_iff_ne] at hg
    exact (a2 _ _).2 ⟨fun e => hg.2 (page_inj (low sh g hg.1) (low sh l hm) e), H.leaf g hg.1⟩
  · intro v m h hv
    obtain ⟨hn, h⟩ := (a2 v m).1 h
    obtain ⟨g, hg, rfl, rfl⟩ := H.only v m h hv
    refine ⟨g, ?_, rfl, rfl⟩
    rw [el, List.mem_filter, bne_iff_ne]
    exact ⟨hg, fun e => hn (congrArg pageAddress e)⟩
  · simpa only [a4, es] using H.level3
  · simp only [a4, es]
    exact fun k hk => (H.slots k hk).imp_right (hc k)
  · simpa only [a3, a4, es] using H.level2
  · have ep : ∀ b, ((T.apply plan).pSlots base).contains b = (T.pSlots base).contains b :=
      fun b => Bool.eq_iff_iff.2 (by rw [has_p, has_p, a4])
    have eg : ∀ b, ((T.apply plan).gSlots base).contains b = (T.gSlots base).contains b :=
      fun b => Bool.eq_iff_iff.2 (by rw [has_g, has_g, a3])
    rw [et, ← H.used]
    simp only [toBuild, ep, eg, es]
    rfl

/-! ## The write-back of a commit -/

/-- **A set stands for the space after the write-back of a commit** of the `n` pages from `a` when
it stood for the space before it: the tables of the new slots are still to build. -/
theorem commit_stands {x' : Space} {w : Work} {a n : Nat} (H : Stands T base bits p x)
    (hc : x.head.cursor = none) (hn : 1 ≤ n) (el : x'.leaves = x.leaves)
    (es : x'.head.slots = x.head.slots ++ x.head.newSlots a n)
    (et : x'.tables = x.tables + x.head.newTables a n)
    (ec : x'.head.cursor = some (.commit w)) (h1 : w.page = pageOf a) (h2 : w.stop = pageOf a + n) :
    Stands T base bits p x' := by
  have old : ∀ k ∈ x.head.slots, T.P base (slotAddress k) := fun k hk =>
    (H.slots k hk).resolve_right (not_mapping (by simp [hc]) k)
  have new : (x.head.newSlots a n).countP
      (fun k => !(T.pSlots base).contains (slotAddress k)) = (x.head.newSlots a n).length := by
    refine List.countP_eq_length.2 fun k hk => ?_
    obtain ⟨⟨q, -, -, rfl⟩, h⟩ := mem_newSlots.1 hk
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, has_p]
    exact fun hp => h (H.level3 _ (slotOf_lt q) hp)
  refine ⟨H.formed, H.within, el ▸ H.leaf, el ▸ H.only, fun k hk h => ?_, fun k hk => ?_,
    fun h => ?_, ?_⟩
  · exact es ▸ List.mem_append_left _ (H.level3 k hk h)
  · rw [es] at hk
    rcases List.mem_append.1 hk with hk | hk
    · exact .inl (old k hk)
    · obtain ⟨⟨q, h3, h4, rfl⟩, -⟩ := mem_newSlots.1 hk
      exact .inr ⟨w, ec, q, h1 ▸ h3, h2 ▸ h4, rfl⟩
  · obtain ⟨k, hk, h⟩ := H.level2 h
    exact ⟨k, es ▸ List.mem_append_left _ hk, h⟩
  · have hu := H.used
    rw [et, ← hu]
    unfold toBuild Regions.newTables
    rw [es, List.countP_append, new]
    cases e : x.head.slots with
    | nil =>
      have hg : (T.gSlots base).contains (slotAddress 0) = false := by
        rw [Bool.eq_false_iff, ne_eq, has_g]
        intro h
        obtain ⟨k, hk, -⟩ := H.level2 h
        rw [e] at hk; cases hk
      have hm : slotOf (pageOf a) ∈ x.head.newSlots a n :=
        mem_newSlots.2 ⟨⟨_, Nat.le_refl _, by omega, rfl⟩, by rw [e]; exact List.not_mem_nil⟩
      simp only [List.nil_append, List.ne_nil_of_mem hm, hg, List.countP_nil, List.isEmpty_nil,
        Bool.false_eq_true, or_false, ite_true, ite_false]
      omega
    | cons k t =>
      simp only [List.cons_append, reduceCtorEq, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      omega

/-! ## The space of a new process -/

/-- **The set of `Tables::new` on zero tables stands for the space of a new process.** -/
theorem new_stands (hp : PoolOk 32 base bits)
    (hw : p.base.toNat + PAGE_SIZE * p.frames ≤ 2 ^ bits.toNat) (e1 : x.leaves = [])
    (e2 : x.head.slots = []) (e3 : x.tables = 1) : Stands (.new (.zero 32)) base bits p x := by
  have h0 : ∀ t i, (PageTables.Pool.zero 32).get t i = 0 := fun t i => by
    simp [PageTables.Pool.zero, PageTables.Pool.get, PageTables.Table.zero]
  obtain ⟨m, g, b⟩ := PageTables.root_zero (s := (.new (.zero 32) : Tables .lower 32))
    (base := base) fun i => (PageTables.entry_eq_get ..).trans (h0 0 i)
  refine ⟨PageTables.wf_zero hp h0 rfl, hw, by simp [e1], fun v l h => absurd h (m v l),
    fun k _ h => absurd h (b _), by simp [e2], fun h => absurd h (g _), ?_⟩
  simp [toBuild, e2, e3, Tables.usedTables, Tables.new]

/-! ## The lookup -/

/-- **The lookup of a page of the window** gives the page descriptor of its leaf, or `NotMapped`
when it has none; and the descriptor gives back the kind and the frame of the leaf. -/
theorem lookup_stands (H : Stands T base bits p x) (sh : Shape rows x c)
    (hf : ∀ l ∈ x.leaves, l.frame < p.frames) {q : Nat} (h1 : VM_START ≤ addressOf q)
    (h2 : addressOf q < VM_END) :
    match x.leafAt q with
    | none => T.lookupPage (pageAddress q) base bits = .error .notMapped
    | some l =>
      let d := descriptor l.kind (frameAddress p l.frame)
      T.lookupPage (pageAddress q) base bits = .ok d ∧ Kind.ofPage d = some l.kind ∧
        p.frameAt (outputAddress d) = some l.frame := by
  cases e : x.leafAt q with
  | none =>
    obtain ⟨w1, w2, -⟩ := page_facts h1 h2
    exact lookupPage_none H.formed w1 w2 (unmapped H sh h1 h2 e)
  | some l =>
    obtain ⟨hm, rfl⟩ := (leafAt_eq_some sh.pages).1 e
    obtain ⟨a1, a2, a3⟩ := lookupPage_some H.formed (H.leaf l hm) rfl
    refine ⟨a1, a2, ?_⟩
    rw [show outputAddress (descriptor l.kind (frameAddress p l.frame)) = _ from a3]
    change p.frameAt (frameAddress p l.frame) = _
    have hl := hf l hm
    unfold Pool.frameAt
    rw [frame_facts (width H) hl, List.find?_range_eq_some]
    refine ⟨beq_self_eq_true _, List.mem_range.2 hl, fun j hj => ?_⟩
    simp only [Pool.addressOf, PAGE_SIZE, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    omega

end Krepi.Proofs.Vm.StandsLemmas
