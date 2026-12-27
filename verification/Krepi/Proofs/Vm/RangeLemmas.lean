module

public import Krepi.Proofs.Vm.SlotLemmas
public import Krepi.SpecProperties.Vm.Properties
import Mathlib.Util.CountHeartbeats

/-!
# VM: lemmas about pages, regions, ranges and slots

What the checks and the walks of the operations find, as propositions on numbers and memberships:

- the page of an address and the address of a page, and the pages of a region;
- the region that holds an address or starts at one, for rows that are regions apart
  (`SlotLemmas.Rows`), and the rows after an insertion, a change and a removal;
- the checks of the form of the arguments and of the region of a range;
- the leaf of a page, and the next page of an operation (`Space.next`);
- the 2 MiB slots of a range and the tables that a commit of it needs;
- the place of a new region.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.RangeLemmas

open Krepi.Spec.Vm
open Krepi.Spec.PageTables (ENTRIES PAGE_SIZE)
open Krepi.SpecProperties.Vm (covers inRange rangeSlots)
open Krepi.Proofs.Vm.SlotLemmas

/-! ## Pages -/

/-- The page of the address of a page. -/
theorem pageOf_addressOf (p : Nat) : pageOf (addressOf p) = p :=
  Nat.mul_div_cancel_left p (by decide)

/-- The address of the page of a multiple of 4096. -/
theorem addressOf_pageOf {a : Nat} (h : a % PAGE_SIZE = 0) : addressOf (pageOf a) = a := by
  simp only [addressOf, pageOf, PAGE_SIZE] at *
  omega

/-- An address in a region, as bounds. -/
theorem contains_iff (r : Region) (a : Nat) :
    r.contains a = true ↔ r.start ≤ a ∧ a < r.start + 4096 * r.pages := by
  rw [Region.contains, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

/-- The rows of the statements hold an address exactly when the region does. -/
theorem covers_eq (r : Region) (a : Nat) : covers r a = r.contains a := rfl

/-- The pages of a region, by their numbers. -/
theorem contains_page {r : Region} (h : r.start % PAGE_SIZE = 0) (p : Nat) :
    r.contains (addressOf p) = true ↔ pageOf r.start ≤ p ∧ p < pageOf r.start + r.pages := by
  rw [contains_iff]
  simp only [addressOf, pageOf, PAGE_SIZE] at *
  omega

/-- The pages of a range from a multiple of 4096, by their numbers. -/
theorem inRange_iff {a : Nat} (h : a % PAGE_SIZE = 0) (n p : Nat) :
    inRange a n p = true ↔ pageOf a ≤ p ∧ p < pageOf a + n := by
  rw [inRange, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [pageOf, PAGE_SIZE] at *
  omega

/-- Whether a range of pages lies in the window, by its bounds. -/
theorem holds_window (a n : Nat) :
    WINDOW.holds a n = true ↔ VM_START ≤ a ∧ a + 4096 * n ≤ VM_END := by
  rw [Window.holds, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

/-- The bounds of a region of the window, by addresses and by pages. -/
theorem window_of_rows {l : List Region} (h : Rows l) {r : Region} (hr : r ∈ l) :
    VM_START ≤ r.start ∧ r.start + 4096 * r.pages ≤ VM_END ∧
      pageOf VM_START ≤ pageOf r.start ∧ pageOf r.start + r.pages ≤ pageOf VM_END := by
  obtain ⟨h1, -, h3, -⟩ := h.shape r hr
  have h3 := (holds_window _ _).mp h3
  simp only [pageOf, PAGE_SIZE, VM_START, VM_END] at *
  omega

/-! ## The rows of a region table -/

variable {l : List Region} {h : Regions}

private theorem find?_eq_some_of_unique {α : Type} {l : List α} {q : α → Bool}
    (u : ∀ a ∈ l, ∀ b ∈ l, q a = true → q b = true → a = b) {r : α} :
    l.find? q = some r ↔ r ∈ l ∧ q r = true := by
  refine ⟨fun e => ⟨List.mem_of_find?_eq_some e, List.find?_some e⟩, fun ⟨hr, hq⟩ => ?_⟩
  cases e : l.find? q with
  | none => exact absurd hq (List.find?_eq_none.mp e r hr)
  | some b => rw [u b (List.mem_of_find?_eq_some e) r hr (List.find?_some e) hq]

/-- An address lies in at most one row. -/
theorem eq_of_contains (hl : Rows l) {a b : Region} (ha : a ∈ l) (hb : b ∈ l) {v : Nat}
    (ea : a.contains v = true) (eb : b.contains v = true) : a = b := by
  have h := List.pairwise_iff_getElem.mp hl.apart
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [contains_iff] at ea eb
  simp only [Region.stop, PAGE_SIZE] at h
  rcases Nat.lt_trichotomy m n with o | o | o
  · exact absurd (h m n hm hn o) (by omega)
  · simp only [o]
  · exact absurd (h n m hn hm o) (by omega)

/-- A start names one row. -/
theorem eq_of_start (hl : Rows l) {a b : Region} (ha : a ∈ l) (hb : b ∈ l)
    (e : a.start = b.start) : a = b := by
  have pa := (hl.shape a ha).2.1
  have pb := (hl.shape b hb).2.1
  exact eq_of_contains hl ha hb (v := a.start) ((contains_iff _ _).mpr (by omega))
    ((contains_iff _ _).mpr (by omega))

/-- The region of an address. -/
theorem regionAt_eq_some (hl : Rows h.regions) {v : Nat} {r : Region} :
    h.regionAt v = some r ↔ r ∈ h.regions ∧ r.contains v = true :=
  find?_eq_some_of_unique fun _ ha _ hb => eq_of_contains hl ha hb

/-- No region holds an address. -/
theorem regionAt_eq_none {v : Nat} :
    h.regionAt v = none ↔ ∀ r ∈ h.regions, r.contains v = false := by
  simp only [Regions.regionAt, List.find?_eq_none, Bool.not_eq_true]

/-- The region that starts at an address. -/
theorem startingAt_eq_some (hl : Rows h.regions) {v : Nat} {r : Region} :
    h.startingAt v = some r ↔ r ∈ h.regions ∧ r.start = v := by
  rw [Regions.startingAt, find?_eq_some_of_unique, beq_iff_eq]
  intro a ha b hb ea eb
  exact eq_of_start hl ha hb ((beq_iff_eq.mp ea).trans (beq_iff_eq.mp eb).symm)

/-- The rows after a change of one of them that keeps its start and its pages. -/
theorem rows_change (hl : Rows h.regions) {v : Nat} {f : Region → Region}
    (hf : ∀ r ∈ h.regions, r.start = v → (f r).start = r.start ∧ (f r).pages = r.pages ∧
      (f r).count ≤ r.pages ∧ (f r).progress ≤ r.pages) : Rows (h.change v f).regions := by
  have k : ∀ r ∈ h.regions, (if r.start = v then f r else r).start = r.start ∧
      (if r.start = v then f r else r).pages = r.pages ∧
      (if r.start = v then f r else r).count ≤ r.pages ∧
      (if r.start = v then f r else r).progress ≤ r.pages := fun r hr => by
    split
    · exact hf r hr ‹_›
    · exact ⟨rfl, rfl, (hl.shape r hr).2.2.2⟩
  refine ⟨fun q hq => ?_, List.pairwise_map.mpr (hl.apart.imp_of_mem fun {a b} ha hb o => ?_)⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨s1, s2, s3, -⟩ := hl.shape r hr
    obtain ⟨k1, k2, k3, k4⟩ := k r hr
    rw [k1, k2]
    exact ⟨s1, s2, s3, k3, k4⟩
  · rw [Region.stop, (k a ha).1, (k a ha).2.1, (k b hb).1]
    exact o

/-- The rows after a removal. -/
theorem rows_remove (hl : Rows h.regions) (v : Nat) : Rows (h.remove v).regions :=
  ⟨fun r hr => hl.shape r (List.mem_filter.mp hr).1, hl.apart.filter _⟩

/-- The members of the rows with a new one. -/
theorem mem_insertRegion {r q : Region} : q ∈ insertRegion r l ↔ q = r ∨ q ∈ l := by
  induction l with
  | nil => simp [insertRegion]
  | cons x t ih =>
    rw [insertRegion]
    split
    · exact List.mem_cons
    · rw [List.mem_cons, ih, List.mem_cons, or_left_comm]

/-- A new row is one more. -/
theorem length_insertRegion (r : Region) (l : List Region) :
    (insertRegion r l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [insertRegion]
    split
    · rfl
    · rw [List.length_cons, ih, List.length_cons]

private theorem apart_insertRegion {r : Region} (p : 1 ≤ r.pages) : ∀ {l : List Region},
    (∀ q ∈ l, 1 ≤ q.pages) → (∀ q ∈ l, q.stop ≤ r.start ∨ r.stop ≤ q.start) →
    l.Pairwise (fun a b => a.stop ≤ b.start) →
    (insertRegion r l).Pairwise fun a b => a.stop ≤ b.start
  | [], _, _, _ => List.pairwise_singleton _ _
  | x :: t, hp, ha, hl => by
    have h1 := hp x (.head _)
    have h2 := ha x (.head _)
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hl
    simp only [Region.stop, PAGE_SIZE] at h2
    rw [insertRegion]
    split
    · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hl⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Region.stop, PAGE_SIZE]
        omega
      · have := hx q hq
        simp only [Region.stop, PAGE_SIZE] at this ⊢
        omega
    · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, apart_insertRegion p
        (fun q hq => hp q (.tail _ hq)) (fun q hq => ha q (.tail _ hq)) ht⟩
      rcases mem_insertRegion.mp hq with rfl | hq
      · simp only [Region.stop, PAGE_SIZE]
        omega
      · exact hx q hq

/-- The rows with a new region apart from them. -/
theorem rows_insert (hl : Rows l) {r : Region} (hr : r.start % PAGE_SIZE = 0 ∧ 1 ≤ r.pages ∧
      WINDOW.holds r.start r.pages = true ∧ r.count ≤ r.pages ∧ r.progress ≤ r.pages)
    (ha : ∀ q ∈ l, q.stop ≤ r.start ∨ r.stop ≤ q.start) : Rows (insertRegion r l) :=
  ⟨fun q hq => (mem_insertRegion.mp hq).elim (fun e => e ▸ hr) (hl.shape q),
    apart_insertRegion hr.2.1 (fun q hq => (hl.shape q hq).2.1) ha hl.apart⟩

/-- The rows of a new region and of the others, picked by the start. -/
theorem filter_insertRegion {r : Region} (hr : ∀ q ∈ l, q.start ≠ r.start) :
    (insertRegion r l).filter (·.start == r.start) = [r] ∧
      (insertRegion r l).filter (·.start != r.start) = l := by
  have h0 : ∀ t : List Region, (∀ q ∈ t, q.start ≠ r.start) →
      t.filter (·.start == r.start) = [] ∧ t.filter (·.start != r.start) = t := fun t ht =>
    ⟨List.filter_eq_nil_iff.mpr fun q hq => by simpa using ht q hq,
      List.filter_eq_self.mpr fun q hq => by simpa using ht q hq⟩
  induction l with
  | nil => simp [insertRegion]
  | cons x t ih =>
    have hx := hr x (.head _)
    have ht : ∀ q ∈ t, q.start ≠ r.start := fun q hq => hr q (.tail _ hq)
    rw [insertRegion]
    split
    · simp [hx, h0 t ht]
    · simp [hx, ih ht]

/-! ## The checks of a range -/

/-- The range of a commit, a decommit or an `mprotect` that passes its checks. -/
theorem checkRange_ok {a n : UInt64} : checkRange WINDOW a n = .ok () ↔
    a.toNat % PAGE_SIZE = 0 ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 512 ∧ VM_START ≤ a.toNat ∧
      a.toNat + 4096 * n.toNat ≤ VM_END := by
  rw [← holds_window, checkRange, checkAlignment]
  have h2 : (n.toNat < 1 ∨ MAX_CALL_PAGES < n.toNat) ↔ ¬ (1 ≤ n.toNat ∧ n.toNat ≤ 512) := by
    simp only [MAX_CALL_PAGES]
    omega
  simp only [h2]
  by_cases h1 : a.toNat % PAGE_SIZE = 0 <;> by_cases h2 : 1 ≤ n.toNat ∧ n.toNat ≤ 512 <;>
    cases WINDOW.holds a.toNat n.toNat <;>
    simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-- The region of a range that passes its checks, with the pages of the range among its own. -/
theorem checkRegion_ok (hl : Rows h.regions) {a n : UInt64} {r : Region}
    (ha : a.toNat % PAGE_SIZE = 0) : h.checkRegion a n = .ok r ↔
      r ∈ h.regions ∧ r.contains a.toNat = true ∧ pageOf r.start ≤ pageOf a.toNat ∧
        pageOf a.toNat + n.toNat ≤ pageOf r.start + r.pages := by
  unfold Regions.checkRegion
  cases e : h.regionAt a.toNat with
  | none =>
    refine ⟨fun h => (nomatch h), fun ⟨hr, hc, _⟩ => ?_⟩
    rw [regionAt_eq_none.mp e r hr] at hc
    cases hc
  | some q =>
    obtain ⟨hq, hc⟩ := (regionAt_eq_some hl).mp e
    have hs := (hl.shape q hq).1
    have hb := (contains_iff q _).mp hc
    have k : a.toNat + PAGE_SIZE * n.toNat ≤ q.stop ↔
        pageOf a.toNat + n.toNat ≤ pageOf q.start + q.pages := by
      simp only [Region.stop, pageOf, PAGE_SIZE] at *
      omega
    simp only [k]
    constructor
    · intro he
      split at he
      · cases he
        exact ⟨hq, hc, Nat.div_le_div_right hb.1, ‹_›⟩
      · cases he
    · rintro ⟨hr, hc', -, ho⟩
      cases eq_of_contains hl hr hq hc' hc
      rw [ite_eq_left ho]

/-! ## The leaves -/

variable {x : Space}

private theorem eq_of_map_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  have h := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h)
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
  rcases Nat.lt_trichotomy m n with o | o | o
  · exact absurd e (h m n hm hn o)
  · simp only [o]
  · exact absurd e.symm (h n m hn hm o)

/-- The leaf of a page, for leaves of different pages. -/
theorem leafAt_eq_some (hx : (x.leaves.map (·.page)).Nodup) {p : Nat} {m : Leaf} :
    x.leafAt p = some m ↔ m ∈ x.leaves ∧ m.page = p := by
  rw [Space.leafAt, find?_eq_some_of_unique, beq_iff_eq]
  intro a ha b hb ea eb
  exact eq_of_map_nodup hx ha hb ((beq_iff_eq.mp ea).trans (beq_iff_eq.mp eb).symm)

/-- A page without a leaf. -/
theorem leafAt_eq_none {p : Nat} : x.leafAt p = none ↔ ∀ m ∈ x.leaves, m.page ≠ p := by
  simp only [Space.leafAt, List.find?_eq_none, beq_iff_eq, ne_eq]

/-- No page of a commit is committed. -/
theorem checkNoneCommitted_ok {a n : UInt64} : x.checkNoneCommitted a n = .ok () ↔
    ∀ p, pageOf a.toNat ≤ p → p < pageOf a.toNat + n.toNat → x.leafAt p = none := by
  have k : (pagesFrom a.toNat n.toNat).any x.committed = false ↔
      ∀ p, pageOf a.toNat ≤ p → p < pageOf a.toNat + n.toNat → x.leafAt p = none := by
    simp only [List.any_eq_false, pagesFrom, List.mem_range'_1, Space.committed,
      Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_imp]
  rw [← k, Space.checkNoneCommitted]
  cases (pagesFrom a.toNat n.toNat).any x.committed <;> simp

/-- Every page of a decommit or an `mprotect` is committed. -/
theorem checkAllCommitted_ok {a n : UInt64} : x.checkAllCommitted a n = .ok () ↔
    ∀ p, pageOf a.toNat ≤ p → p < pageOf a.toNat + n.toNat → ∃ m, x.leafAt p = some m := by
  have k : (pagesFrom a.toNat n.toNat).all x.committed = true ↔
      ∀ p, pageOf a.toNat ≤ p → p < pageOf a.toNat + n.toNat → ∃ m, x.leafAt p = some m := by
    simp only [List.all_eq_true, pagesFrom, List.mem_range'_1, Space.committed,
      Option.isSome_iff_exists, and_imp]
  rw [← k, Space.checkAllCommitted]
  cases (pagesFrom a.toNat n.toNat).all x.committed <;> simp

/-- There is no next page: no page of the range has a leaf that is wanted. -/
theorem next_eq_none {q : Leaf → Bool} {region page stop : Nat} :
    x.next q region page stop = none ↔
      ∀ p, page ≤ p → p < stop → ∀ m, x.leafAt p = some m → q m = false := by
  simp only [Space.next, List.findSome?_eq_none_iff, List.mem_range'_1, Option.map_eq_none_iff,
    Option.filter_eq_none_iff, Bool.not_eq_true]
  exact ⟨fun h p h1 h2 => h p ⟨h1, by omega⟩, fun h p hp => h p hp.1 (by omega)⟩

/-- The next page of an operation: the first of the range whose leaf is wanted. -/
theorem next_eq_some {q : Leaf → Bool} {region page stop : Nat} {w : Work}
    (e : x.next q region page stop = some w) :
    ∃ m, w = ⟨region, m.page, stop, m.frame⟩ ∧ page ≤ m.page ∧ m.page < stop ∧
      x.leafAt m.page = some m ∧ q m = true ∧
      ∀ p, page ≤ p → p < m.page → ∀ m', x.leafAt p = some m' → q m' = false := by
  obtain ⟨l₁, p, l₂, hl, hp, hb⟩ := List.findSome?_eq_some_iff.mp e
  obtain ⟨k, hk, rfl, hr⟩ := List.range'_eq_append_iff.mp hl
  obtain ⟨rfl, h0, -⟩ := List.range'_eq_cons_iff.mp hr.symm
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hm, hq⟩ := Option.filter_eq_some_iff.mp hm
  have hf : x.leaves.find? (·.page == page + k * 1) = some m := hm
  have hf := List.find?_some hf
  have hpage : m.page = page + k * 1 := beq_iff_eq.mp hf
  rw [← hpage] at hm
  refine ⟨m, by rw [hpage], by omega, by omega, hm, hq, fun p h1 h2 m' hm' => ?_⟩
  have := hb p (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simpa [hm'] using this

/-! ## The 2 MiB slots -/

/-- A slot is one of 512. -/
theorem slotOf_lt (p : Nat) : slotOf p < ENTRIES :=
  Nat.mod_lt _ (by decide)

private theorem nodup_eraseDups : ∀ l : List Nat, l.eraseDups.Nodup
  | [] => by simp
  | a :: t => by
    rw [List.eraseDups_cons]
    exact List.nodup_cons.mpr ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The new slots of a range, each once: those of its pages that the region table has not. -/
theorem newSlots_nodup (h : Regions) (a n : Nat) : (h.newSlots a n).Nodup :=
  (nodup_eraseDups _).filter _

@[inherit_doc newSlots_nodup] theorem mem_newSlots {a n k : Nat} : k ∈ h.newSlots a n ↔
    (∃ p, pageOf a ≤ p ∧ p < pageOf a + n ∧ slotOf p = k) ∧ k ∉ h.slots := by
  simp only [Regions.newSlots, List.mem_filter, List.mem_eraseDups, List.mem_map, pagesFrom,
    List.mem_range'_1, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

/-- The slots that a range of the window with a page meets are those of its pages. -/
theorem mem_rangeSlots {a n k : Nat} (ha : a % PAGE_SIZE = 0) (hn : 1 ≤ n) (hs : VM_START ≤ a)
    (he : a + 4096 * n ≤ VM_END) : k ∈ rangeSlots a n ↔
      ∃ p, pageOf a ≤ p ∧ p < pageOf a + n ∧ slotOf p = k := by
  rw [rangeSlots, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  simp only [slotOf, pageOf, PAGE_SIZE, ENTRIES, VM_START, VM_END] at *
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases c : 0x4040000000 + 0x200000 * k ≤ a
    · exact ⟨a / 4096, by omega⟩
    · exact ⟨0x4040000 + 512 * k, by omega⟩
  · rintro ⟨p, h1, h2, rfl⟩
    omega

/-- The number of the tables that a commit of a range of the window needs. -/
theorem newTables_eq {a n : Nat} (ha : a % PAGE_SIZE = 0) (hn : 1 ≤ n) (hs : VM_START ≤ a)
    (he : a + 4096 * n ≤ VM_END) : h.newTables a n =
      ((rangeSlots a n).filter (!h.slots.contains ·)).length + if h.slots = [] then 1 else 0 := by
  have d : (rangeSlots a n).Nodup := List.nodup_range.filter _
  have k : (h.newSlots a n).Perm ((rangeSlots a n).filter (!h.slots.contains ·)) :=
    (List.perm_ext_iff_of_nodup (newSlots_nodup h a n) (d.filter _)).mpr fun k => by
      rw [mem_newSlots, List.mem_filter, mem_rangeSlots ha hn hs he]
      simp
  simp only [Regions.newTables, k.length_eq, List.isEmpty_iff]

/-! ## The place of a new region -/

/-- Whether a range of `n` pages from `a` meets a region. -/
theorem isFree_eq_false {a n : Nat} : h.isFree a n = false ↔
    ∃ r ∈ h.regions, a < r.stop ∧ r.start < a + 4096 * n := by
  simp only [Regions.isFree, Bool.not_eq_false', List.any_eq_true, Region.meets, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Iff.rfl

/-- Whether a range of `n` pages from `a` lies outside every region. -/
theorem isFree_iff {a n : Nat} : h.isFree a n = true ↔
    ∀ r ∈ h.regions, r.stop ≤ a ∨ a + 4096 * n ≤ r.start := by
  rw [← Bool.not_eq_false, isFree_eq_false]
  refine ⟨fun k r hr => ?_, fun k ⟨r, hr, _⟩ => ?_⟩
  · have : ¬ (a < r.stop ∧ r.start < a + 4096 * n) := fun o => k ⟨r, hr, o⟩
    omega
  · have := k r hr
    omega

/-- The form of the arguments of a `reserve` that pass their checks. -/
theorem checkPlacement_ok {a n : UInt64} : checkPlacement WINDOW a n = .ok () ↔
    a.toNat % PAGE_SIZE = 0 ∧ 1 ≤ n.toNat ∧
      VM_START ≤ (if a = 0 then VM_START else a.toNat) ∧
      (if a = 0 then VM_START else a.toNat) + 4096 * n.toNat ≤ VM_END := by
  rw [← holds_window, checkPlacement, checkAlignment, ← Nat.not_lt]
  by_cases h1 : a.toNat % PAGE_SIZE = 0 <;> by_cases h2 : n.toNat < 1 <;>
    cases h3 : WINDOW.holds (if a = 0 then VM_START else a.toNat) n.toNat <;>
    simp [h1, h2, h3, show WINDOW.start = VM_START from rfl, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, pure, Except.pure]

private theorem exists_greatest {s a : Nat} (hs : s ≤ a) : ∀ t : List Nat,
    ∃ c ∈ s :: t, c ≤ a ∧ ∀ b ∈ s :: t, b ≤ a → b ≤ c
  | [] => ⟨s, .head _, hs, fun b hb _ => by simp_all⟩
  | x :: t => by
    obtain ⟨c, hc, ha, hb⟩ := exists_greatest hs t
    have hm : ∀ b, b ∈ s :: x :: t ↔ b = x ∨ b ∈ s :: t := fun b => by
      simp only [List.mem_cons, or_left_comm]
    simp only [hm]
    by_cases hx : x ≤ a ∧ c < x
    · refine ⟨x, .inl rfl, hx.1, fun b h h' => ?_⟩
      rcases h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (hb b h h') (Nat.le_of_lt hx.2)
    · refine ⟨c, .inr hc, ha, fun b h h' => ?_⟩
      rcases h with rfl | h
      · omega
      · exact hb b h h'

/-- At or below a place at which the pages fit there is one that `Regions.lowest` tries. -/
private theorem exists_tried {a n : Nat} (hs : VM_START ≤ a) (he : a + 4096 * n ≤ VM_END)
    (hf : h.isFree a n = true) : ∃ c ∈ VM_START :: h.regions.map (·.stop), c ≤ a ∧
      (WINDOW.holds c n && h.isFree c n) = true := by
  obtain ⟨c, hc, hca, hb⟩ := exists_greatest hs (h.regions.map (·.stop))
  have h0 := hb _ (.head _) hs
  refine ⟨c, hc, hca, Bool.and_eq_true_iff.mpr ⟨(holds_window _ _).mpr ⟨h0, by omega⟩,
    isFree_iff.mpr fun r hr => ?_⟩⟩
  rcases isFree_iff.mp hf r hr with o | o
  · exact .inl (hb _ (.tail _ (List.mem_map_of_mem hr)) o)
  · exact .inr (by omega)

private theorem find?_le {l : List Nat} (hl : l.Pairwise (· ≤ ·)) {q : Nat → Bool} {b : Nat}
    (e : l.find? q = some b) {c : Nat} (hc : c ∈ l) (hq : q c = true) : b ≤ c := by
  obtain ⟨-, l₁, l₂, rfl, hn⟩ := List.find?_eq_some_iff_append.mp e
  rcases List.mem_append.mp hc with hc | hc
  · have := hn c hc
    simp [hq] at this
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).1 c hc

/-- There is no lowest place exactly when the pages fit at no address of the window. -/
theorem lowest_eq_none {n : Nat} : h.lowest WINDOW n = none ↔
    ∀ a, VM_START ≤ a → a + 4096 * n ≤ VM_END →
      ∃ r ∈ h.regions, a < r.stop ∧ r.start < a + 4096 * n := by
  show (VM_START :: h.regions.map (·.stop)).find? (fun a => WINDOW.holds a n && h.isFree a n) =
    none ↔ _
  rw [List.find?_eq_none]
  constructor
  · intro k a hs he
    cases e : h.isFree a n with
    | false => exact isFree_eq_false.mp e
    | true =>
      obtain ⟨c, hc, -, hq⟩ := exists_tried hs he e
      exact absurd hq (k c hc)
  · intro k c _ hq
    obtain ⟨hw, hf⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨hs, he⟩ := (holds_window _ _).mp hw
    rw [isFree_eq_false.mpr (k c hs he)] at hf
    cases hf

/-- The lowest place: a multiple of 4096 of the window at which the pages fit, and at no address
below it. -/
theorem lowest_eq_some (hl : Rows h.regions) {n start : Nat} (e : h.lowest WINDOW n = some start) :
    start % PAGE_SIZE = 0 ∧ VM_START ≤ start ∧ start + 4096 * n ≤ VM_END ∧
      (∀ r ∈ h.regions, r.stop ≤ start ∨ start + 4096 * n ≤ r.start) ∧
      ∀ a, VM_START ≤ a → a < start → ∃ r ∈ h.regions, a < r.stop ∧ r.start < a + 4096 * n := by
  change (VM_START :: h.regions.map (·.stop)).find? (fun a => WINDOW.holds a n && h.isFree a n) =
    some start at e
  have hb := List.find?_some e
  obtain ⟨hw, hf⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hs, he⟩ := (holds_window _ _).mp hw
  refine ⟨?_, hs, he, isFree_iff.mp hf, fun a ha hlt => ?_⟩
  · rcases List.mem_cons.mp (List.mem_of_find?_eq_some e) with rfl | hm
    · decide
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      have := (hl.shape r hr).1
      simp only [Region.stop, PAGE_SIZE] at this ⊢
      omega
  · cases ea : h.isFree a n with
    | false => exact isFree_eq_false.mp ea
    | true =>
      obtain ⟨c, hc, hca, hq⟩ := exists_tried ha (by omega) ea
      have ho : (VM_START :: h.regions.map (·.stop)).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_map.mpr
          (hl.apart.imp fun o => Nat.le_trans o (Nat.le_add_right _ _))⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
        exact Nat.le_trans (window_of_rows hl hr).1 (Nat.le_add_right _ _)
      exact absurd (find?_le ho e hc hq) (by omega)

/-- The place of a `reserve` that passes the checks of its form and of its place. -/
theorem place_ok (hl : Rows h.regions) {a n : UInt64} {start : Nat}
    (hc : checkPlacement WINDOW a n = .ok ()) (e : h.place WINDOW a n = .ok start) :
    1 ≤ n.toNat ∧ (a ≠ 0 → start = a.toNat) ∧ start % PAGE_SIZE = 0 ∧ VM_START ≤ start ∧
      start + 4096 * n.toNat ≤ VM_END ∧
      (∀ r ∈ h.regions, r.stop ≤ start ∨ start + 4096 * n.toNat ≤ r.start) ∧
      (a = 0 → ∀ b, VM_START ≤ b → b < start →
        ∃ r ∈ h.regions, b < r.stop ∧ r.start < b + 4096 * n.toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := checkPlacement_ok.mp hc
  unfold Regions.place at e
  by_cases h0 : a = 0
  · rw [ite_eq_left h0] at e
    cases el : h.lowest WINDOW n.toNat with
    | none => simp only [el] at e; cases e
    | some b =>
      simp only [el] at e
      cases e
      obtain ⟨k1, k2, k3, k4, k5⟩ := lowest_eq_some hl el
      exact ⟨h2, fun k => absurd h0 k, k1, k2, k3, k4, fun _ => k5⟩
  · rw [ite_eq_right h0] at e h3 h4
    split at e
    · cases e
      exact ⟨h2, fun _ => rfl, h1, h3, h4, isFree_iff.mp ‹_›, fun k => absurd k h0⟩
    · cases e

end Krepi.Proofs.Vm.RangeLemmas
