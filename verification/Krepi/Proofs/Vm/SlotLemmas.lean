module

public import Krepi.SpecProperties.Vm.Invariants
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.PoolLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the invariants, one process slot at a time

The eleven invariants quantify over the process slots of a state, and all but the bounds of the
state, the frames of the pool and the usages read of a slot its space and its chain alone. `Fits`
is what they say of an occupied slot, for its space `x` and its chain `c`, in the form in which a
step uses it: a frame with its kind is a member of the chain, a leaf a member of the leaves, and
`Settled` a case for each cursor. `holds_iff` splits the invariants into the parts `Base`,
`Frames`, `Fits` for each slot and `Usage` for each slot, and `holds_of_only` puts them together
again after a step that writes for one process slot alone (`Only`), from what is new of that slot.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.SlotLemmas

open Krepi.Spec.Vm
open Krepi.Spec.PageTables (ENTRIES MAX_BITS PAGE_SIZE)
open Krepi.Proofs.Vm.PoolLemmas (kindOf_eq_some)

/-! ## One slot -/

/-- The frames in transit of a space with the chain `c`. -/
def transit (x : Space) (c : List Holding) : List Nat := x.head.cursor.elim [] (·.inTransit c)

/-- A committed frame of the chain that no leaf maps. -/
def Taken (x : Space) (c : List Holding) (f : Nat) : Prop :=
  ⟨f, .committed⟩ ∈ c ∧ ∀ l ∈ x.leaves, l.frame ≠ f

/-- What a leaf may map (`State.leafHeld`): in the window a page of a region and a committed
frame, read-write or read-only; below it a loaded frame, read-write. -/
def LeafIn (x : Space) (c : List Holding) (l : Leaf) : Prop :=
  (VM_START ≤ addressOf l.page ∧ addressOf l.page < VM_END ∧ ⟨l.frame, .committed⟩ ∈ c ∧
    (∃ r ∈ x.head.regions, r.contains (addressOf l.page) = true) ∧
    (l.kind = .userReadWrite ∨ l.kind = .userReadOnly)) ∨
  (addressOf l.page < VM_START ∧ ⟨l.frame, .loaded⟩ ∈ c ∧ l.kind = .userReadWrite)

/-- The rows of a region table: regions of the window, in address order and apart. -/
structure Rows (l : List Region) : Prop where
  shape : ∀ r ∈ l, r.start % PAGE_SIZE = 0 ∧ 1 ≤ r.pages ∧ WINDOW.holds r.start r.pages = true ∧
    r.count ≤ r.pages ∧ r.progress ≤ r.pages
  apart : l.Pairwise fun a b => a.stop ≤ b.start

/-- The tables of the window of a space whose tables have not been reset (`Space.windowCounted`). -/
structure Counted (x : Space) : Prop where
  nodup : x.head.slots.Nodup
  small : ∀ k ∈ x.head.slots, k < ENTRIES
  mapped : ∀ l ∈ x.leaves, VM_START ≤ addressOf l.page → addressOf l.page < VM_END →
    slotOf l.page ∈ x.head.slots
  used : x.head.windowTables + 1 ≤ x.tables
  bound : x.tables ≤ TABLES_PER_SPACE

/-- The part of the invariants of a slot that does not read the cursor. -/
structure Shape (rows : Nat) (x : Space) (c : List Holding) : Prop where
  length : x.head.regions.length ≤ rows
  rows : Rows x.head.regions
  chain : (c.map (·.frame)).Nodup
  pages : (x.leaves.map (·.page)).Nodup
  frames : (x.leaves.map (·.frame)).Nodup
  held : ∀ l ∈ x.leaves, LeafIn x c l
  unmapped : x.reset = true → x.leaves = []
  root : x.reset = true → x.tables = 1
  counted : x.reset = false → Counted x

/-- The pages of an operation in progress lie in its region, one that satisfies `q`. -/
def Works (h : Regions) (w : Work) (q : Region → Prop) : Prop :=
  ∃ r ∈ h.regions, r.start = w.region ∧ q r ∧ pageOf r.start ≤ w.page ∧ w.page < w.stop ∧
    w.stop ≤ pageOf r.start + r.pages

/-- The frame of an operation in progress is that of its page: mapped by it, or taken once the
page is `unmapped`. -/
def InFlight (x : Space) (c : List Holding) (w : Work) (unmapped : Bool) : Prop :=
  if unmapped then x.leafAt w.page = none ∧ Taken x c w.frame
  else ∃ l, x.leafAt w.page = some l ∧ l.frame = w.frame

/-- What a cursor says of its slot (`State.cursorSettled`). -/
def Settled (x : Space) (c : List Holding) : Prop :=
  match x.head.cursor with
  | none => True
  | some (.commit w) =>
    x.reset = false ∧ Works x.head w (·.phase = .live) ∧
      (∀ p, w.page ≤ p → p < w.stop → x.leafAt p = none ∧ slotOf p ∈ x.head.slots) ∧
      w.page + (transit x c).length = w.stop ∧ ∀ f ∈ transit x c, Taken x c f
  | some (.decommit w zeroing) =>
    x.reset = false ∧ Works x.head w (·.phase = .live) ∧ InFlight x c w zeroing ∧
      ∀ p, w.page < p → p < w.stop → ∃ l, x.leafAt p = some l
  | some (.mprotect w kind mapping) =>
    x.reset = false ∧ Works x.head w (·.phase = .live) ∧ InFlight x c w mapping ∧
      (∀ p, w.page < p → p < w.stop → ∃ l, x.leafAt p = some l) ∧
      slotOf w.page ∈ x.head.slots ∧ (kind = .userReadWrite ∨ kind = .userReadOnly) ∧
      (mapping = false → ∀ l, x.leafAt w.page = some l → l.kind ≠ kind)
  | some (.release w zeroing) =>
    x.reset = false ∧
      Works x.head w (fun r => r.isPending = true ∧ w.stop = pageOf r.start + r.progress) ∧
      InFlight x c w zeroing
  | some (.revoke f left) =>
    x.reset = true ∧ (∃ h rest, c = h :: rest ∧ h.frame = f) ∧ 1 ≤ left ∧ left ≤ RELEASE_BATCH

/-- The frames in transit of a region: all of them for that of the operation in progress. -/
def transitOf (x : Space) (c : List Holding) (r : Region) : Nat :=
  if x.head.cursor.bind (·.region) = some r.start then (transit x c).length else 0

/-- What the invariants say of the space and the chain of an occupied process slot, in a state whose
region tables have `rows` rows. -/
structure Fits (rows : Nat) (x : Space) (c : List Holding) : Prop where
  shape : Shape rows x c
  mapped : x.reset = false → ∀ f, ⟨f, .committed⟩ ∈ c →
    (∃ l ∈ x.leaves, l.frame = f) ∨ f ∈ transit x c
  counts : x.reset = false → ∀ r ∈ x.head.regions, r.count = x.mappedIn r + transitOf x c r
  swept : x.reset = false → ∀ r ∈ x.head.regions, ∀ l ∈ x.leaves,
    r.contains (addressOf l.page) = true → x.head.sweptTo r ≤ l.page
  settled : Settled x c

/-! ## The parts of the invariants -/

/-- The bounds of a state: `State.WellFormed` without its last clause. -/
structure Base (s : State) : Prop where
  kernel : s.kernel.WellFormed
  booted : s.kernel.booted = true ∨ ∀ i < s.kernel.table.capacity .process, s.occupied i = false
  spaces : s.spaces.length = s.kernel.table.capacity .process
  chains : s.pool.chains.length = s.kernel.table.capacity .process
  contents : s.contents.length = s.pool.frames
  frames : s.pool.frames = s.config.poolPages.toNat
  root : 1 ≤ s.config.rootVmPages.toNat
  cap : 1 ≤ s.config.vmPageCap.toNat
  least : 1 ≤ s.config.poolPages.toNat
  most : s.config.poolPages.toNat ≤ MAX_POOL_PAGES
  aligned : s.pool.base.toNat % PAGE_SIZE = 0
  within : s.pool.base.toNat + PAGE_SIZE * s.pool.frames ≤ 2 ^ MAX_BITS

/-- The frames of a state: each on the stack or on one chain, those of the stack zero, and so those
in transit of a commit. -/
structure Frames (s : State) : Prop where
  perm : (s.pool.stack ++ s.pool.chains.flatMap (·.map (·.frame))).Perm (List.range s.pool.frames)
  stack : ∀ f ∈ s.pool.stack, s.contentAt f = 0
  commit : ∀ i < s.spaces.length, ∀ w, (s.spaceAt i).head.cursor = some (.commit w) →
    ∀ f ∈ transit (s.spaceAt i) (s.pool.chainAt i), s.contentAt f = 0

/-- The usages of process slot `i` are the pages that it holds (`State.UsageCounted`). -/
def Usage (s : State) (i : Nat) : Prop :=
  s.Uses i .committedPages (s.pool.heldBy i .committed) ∧
    s.pool.heldBy i .committed ≤ s.config.vmPageCap.toNat ∧
    s.Uses i .loadedPages
      (s.pool.heldBy i .loaded + (s.spaceAt i).untaken + (s.spaceAt i).outside) ∧
    if s.ownerAt i = some .kernel then (s.spaceAt i).untaken = 0 else (s.spaceAt i).outside = 0

/-- Process slot `i` holds a process whose space and chain fit, or it is empty. -/
def SlotOk (s : State) (i : Nat) : Prop :=
  (s.occupied i = true ∧ Fits s.rows (s.spaceAt i) (s.pool.chainAt i)) ∨
    (s.occupied i = false ∧ s.spaceAt i = .empty ∧ s.pool.chainAt i = [])

/-! ### Each part as the component states it -/

variable {s s' : State} {i : Nat}

private theorem space_get (hi : i < s.spaces.length) : s.spaces[i]? = some (s.spaceAt i) := by
  simp [State.spaceAt, List.getD_eq_getElem?_getD, hi]

private theorem chain_get (hi : i < s.pool.chains.length) :
    s.pool.chains[i]? = some (s.pool.chainAt i) := by
  simp [Pool.chainAt, List.getD_eq_getElem?_getD, hi]

private theorem chain_none (hi : ¬ i < s.pool.chains.length) : s.pool.chainAt i = [] := by
  simp [Pool.chainAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem start_inj : ∀ {l : List Region}, Rows l → ∀ {a b : Region}, a ∈ l → b ∈ l →
    a.start = b.start → a = b
  | r :: l, hl, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl.apart
    have key : ∀ c ∈ l, r.start < c.start := fun c hc => by
      have := h1 c hc
      have := (hl.shape r List.mem_cons_self).2.1
      simp only [Region.stop, PAGE_SIZE] at *
      omega
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · have := key b hb
      rw [ha] at e
      omega
    · have := key a ha
      rw [hb] at e
      omega
    · exact start_inj ⟨fun c hc => hl.shape c (List.mem_cons_of_mem _ hc), h2⟩ ha hb e

private theorem window_contains (a : Nat) :
    WINDOW.contains a = true ↔ VM_START ≤ a ∧ a < VM_END := by
  unfold Window.contains
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

private theorem leafHeld_iff (hc : ((s.pool.chainAt i).map (·.frame)).Nodup) (l : Leaf) :
    s.leafHeld i l = true ↔ LeafIn (s.spaceAt i) (s.pool.chainAt i) l := by
  unfold State.leafHeld LeafIn
  by_cases hw : WINDOW.contains (addressOf l.page) = true
  · have hv := (window_contains _).mp hw
    simp only [hw, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, kindOf_eq_some hc,
      Regions.regionAt, List.find?_isSome]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact .inl ⟨hv.1, hv.2, h1, h2, h3⟩
    · rintro (⟨-, -, h1, h2, h3⟩ | ⟨h, -⟩)
      · exact ⟨⟨h1, h2⟩, h3⟩
      · exact absurd hv.1 (Nat.not_le_of_lt h)
  · simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      kindOf_eq_some hc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact .inr ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩)
      · exact absurd ((window_contains _).mpr ⟨h1, h2⟩) hw
      · exact ⟨⟨h1, h2⟩, h3⟩

private theorem counted_iff (x : Space) : x.windowCounted = true ↔ Counted x := by
  unfold Space.windowCounted
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, fun l hl ha hb => (h3 l hl).resolve_left fun h => ?_, h4, h5⟩
    rw [(window_contains _).mpr ⟨ha, hb⟩] at h
    cases h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, fun l hl => ?_⟩, h4⟩, h5⟩
    cases hw : WINDOW.contains (addressOf l.page) with
    | false => exact .inl rfl
    | true =>
      have hv := (window_contains _).mp hw
      exact .inr (h3 l hl hv.1 hv.2)

private theorem works_iff {h : Regions} (hr : Rows h.regions) (w : Work) {q : Region → Bool}
    {p : Region → Prop} (hq : ∀ r, q r = true ↔ p r) : h.works w q = true ↔ Works h w p := by
  unfold Regions.works Works
  rw [Option.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hq, Regions.startingAt]
  constructor
  · rintro ⟨r, e, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨r, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, h1, h2, h3, h4⟩
  · rintro ⟨r, hm, e, h1, h2, h3, h4⟩
    refine ⟨r, ?_, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    cases e' : h.regions.find? (·.start == w.region) with
    | none => exact absurd (List.find?_eq_none.mp e' r hm) (by simp [e])
    | some r' =>
      have hs : r'.start = w.region := by simpa using List.find?_some e'
      rw [start_inj hr (List.mem_of_find?_eq_some e') hm (hs.trans e.symm)]

private theorem taken_iff (hc : ((s.pool.chainAt i).map (·.frame)).Nodup) (f : Nat) :
    s.taken i f = true ↔ Taken (s.spaceAt i) (s.pool.chainAt i) f := by
  unfold State.taken Taken Space.mapsFrame
  simp only [Bool.and_eq_true, beq_iff_eq, kindOf_eq_some hc, Bool.not_eq_true', List.any_eq_false,
    ne_eq]

private theorem pageInFlight_iff (hc : ((s.pool.chainAt i).map (·.frame)).Nodup) (w : Work)
    (b : Bool) : s.pageInFlight i w b = true ↔
      InFlight (s.spaceAt i) (s.pool.chainAt i) w b := by
  unfold State.pageInFlight InFlight Space.committed
  cases b
  · simp only [Bool.false_eq_true, ite_false, Option.any_eq_true, beq_iff_eq]
  · simp only [ite_true, Bool.and_eq_true, taken_iff hc, Bool.not_eq_true',
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

private theorem later_iff (x : Space) (w : Work) :
    (List.range' (w.page + 1) (w.stop - (w.page + 1))).all x.committed = true ↔
      ∀ p, w.page < p → p < w.stop → ∃ l, x.leafAt p = some l := by
  simp only [List.all_eq_true, List.mem_range'_1, Space.committed, Option.isSome_iff_exists]
  exact ⟨fun h p h1 h2 => h p ⟨h1, by omega⟩, fun h p hp => h p hp.1 (by omega)⟩

private theorem phase_iff (r : Region) : (!r.isPending) = true ↔ r.phase = .live := by
  unfold Region.isPending
  cases r.phase <;> simp

private theorem settled_iff (hr : Rows (s.spaceAt i).head.regions)
    (hc : ((s.pool.chainAt i).map (·.frame)).Nodup) :
    s.cursorSettled i = true ↔ Settled (s.spaceAt i) (s.pool.chainAt i) := by
  have live := fun w => works_iff hr w phase_iff
  have pend := fun w : Work => works_iff hr w
    (q := fun r => r.isPending && w.stop == pageOf r.start + r.progress)
    (p := fun r => r.isPending = true ∧ w.stop = pageOf r.start + r.progress) (by simp)
  have ht : s.inTransit i = transit (s.spaceAt i) (s.pool.chainAt i) := rfl
  unfold State.cursorSettled Settled
  rw [ht]
  rcases e : (s.spaceAt i).head.cursor with _ | (w | ⟨w, b⟩ | ⟨w, k, b⟩ | ⟨w, b⟩ | ⟨f, n⟩) <;>
    simp only [e]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', live, List.all_eq_true, List.mem_range'_1,
      beq_iff_eq, taken_iff hc, List.contains_eq_mem, decide_eq_true_eq, Space.committed,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, fun p a b => h3 p ⟨a, by omega⟩, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, fun p hp => h3 p hp.1 (by omega)⟩, h4⟩, h5⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', live, pageInFlight_iff hc, later_iff, and_assoc]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', live, pageInFlight_iff hc, later_iff,
      Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, Option.any_eq_true,
      bne_iff_ne, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h3 =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro (h | ⟨l, e1, h⟩) hb l' e2
      · rw [h] at hb
        cases hb
      · rw [e1] at e2
        cases e2
        exact h
    · intro h
      cases b with
      | true => exact .inl rfl
      | false =>
        obtain ⟨l, e1, -⟩ := h3
        exact .inr ⟨l, e1, h rfl l e1⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', pend, pageInFlight_iff hc, and_assoc]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, beq_iff_eq, and_assoc]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    cases s.pool.chainAt i <;> simp

/-! ### The frames of the chains -/

private theorem flatMap_split : ∀ (l : List (List Holding)) (i : Nat), i < l.length →
    (l.flatMap (·.map (·.frame))).Perm
      ((l.getD i []).map (·.frame) ++ (l.eraseIdx i).flatMap (·.map (·.frame)))
  | c :: l, 0, _ => by
    rw [List.flatMap_cons, List.eraseIdx_cons_zero, List.getD_cons_zero]
  | c :: l, i + 1, h => by
    rw [List.flatMap_cons, List.eraseIdx_cons_succ, List.flatMap_cons, List.getD_cons_succ]
    exact ((flatMap_split l i (Nat.lt_of_succ_lt_succ h)).append_left _).trans
      (List.perm_append_comm_assoc _ _ _)

private theorem nodup_split (h : Frames s) (hi : i < s.pool.chains.length) :
    (s.pool.stack ++ ((s.pool.chainAt i).map (·.frame) ++
      (s.pool.chains.eraseIdx i).flatMap (·.map (·.frame)))).Nodup :=
  (((flatMap_split _ i hi).append_left _).symm.trans h.perm).nodup_iff.mpr List.nodup_range

private theorem chain_nodup (h : Frames s) (i : Nat) :
    ((s.pool.chainAt i).map (·.frame)).Nodup := by
  by_cases hi : i < s.pool.chains.length
  · have hn := nodup_split h hi
    rw [List.nodup_append, List.nodup_append] at hn
    exact hn.2.1.1
  · rw [chain_none hi]
    exact List.nodup_nil

/-! ### The invariants together -/

/-- The eleven invariants by their parts. -/
theorem holds_iff {s : State} : s.Holds ↔
    Base s ∧ Frames s ∧ ∀ i < s.spaces.length, SlotOk s i ∧ Usage s i := by
  constructor
  · rintro ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩, rd, oh, fz, lh, cm, ce, uc,
      tc, ps, cs⟩
    have hf : Frames s := ⟨oh.1, fz.1, fun i hi w e => fz.2 i hi (by rw [e]; rfl)⟩
    refine ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩, hf, fun i hi => ⟨?_, uc i hi⟩⟩
    have hc := chain_nodup hf i
    cases ho : s.occupied i with
    | false =>
      have hn : ¬ s.occupied i = true := by simp [ho]
      exact .inr ⟨ho, (w13 i hi).resolve_left hn, (oh.2 i (by omega)).resolve_left hn⟩
    | true =>
      obtain ⟨r1, r2, r3⟩ := rd _ (List.mem_of_getElem? (space_get hi))
      obtain ⟨l1, l2, l3, l4⟩ := lh i hi
      have ht := tc i hi ho
      have hr : Rows (s.spaceAt i).head.regions := ⟨r2, r3⟩
      refine .inl ⟨ho, ⟨⟨r1, hr, hc, l1, l2, fun l hl => (leafHeld_iff hc l).mp (l3 l hl), l4,
        fun e => ?_, fun e => ?_⟩, fun e f hm => ?_, fun e => ?_, fun e => ?_,
        (settled_iff hr hc).mp (cs i hi)⟩⟩
      · simpa [e] using ht
      · exact (counted_iff _).mp (by simpa [e] using ht)
      · exact ((cm i hi).resolve_left (by simp [e]) _ hm rfl).imp_left
          (by simp [Space.mapsFrame])
      · exact (ce i hi).resolve_left (by simp [e])
      · exact (ps i hi).resolve_left (by simp [e])
  · rintro ⟨b, f, sl⟩
    refine ⟨⟨b.kernel, b.booted, b.spaces, b.chains, b.contents, b.frames, b.root, b.cap, b.least,
      b.most, b.aligned, b.within, fun i hi => ?_⟩, fun x hx => ?_, ⟨f.perm, fun i hi => ?_⟩,
      ⟨f.stack, fun i hi hc => ?_⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => (sl i hi).2, fun i hi ho => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases (sl i hi).1 with ⟨o, -⟩ | ⟨-, e, -⟩
      · exact .inl o
      · exact .inr e
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have e : s.spaces[i] = s.spaceAt i := by simp [State.spaceAt, List.getD_eq_getElem?_getD, hi]
      rw [e]
      rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, e, -⟩
      · exact ⟨h.shape.length, h.shape.rows.shape, h.shape.rows.apart⟩
      · simp [e, Space.empty, Regions.new]
    · rcases (sl i (by have := b.spaces; have := b.chains; omega)).1 with ⟨o, -⟩ | ⟨-, -, e⟩
      · exact .inl o
      · exact .inr e
    · obtain ⟨c, e, hc⟩ := (Option.any_eq_true _ _).mp hc
      cases c with
      | commit w => exact f.commit i hi w e
      | _ => cases hc
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, e, -⟩
      · exact ⟨h.shape.pages, h.shape.frames,
          fun l hl => (leafHeld_iff (chain_nodup f i) l).mpr (h.shape.held l hl), h.shape.unmapped⟩
      · simp [e, Space.empty]
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, -, e⟩
      · cases e : (s.spaceAt i).reset with
        | true => exact .inl rfl
        | false =>
          refine .inr fun q hq hk => (h.mapped e q.frame (hk ▸ hq)).imp_left ?_
          simp [Space.mapsFrame]
      · simp [e]
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, e, -⟩
      · cases e : (s.spaceAt i).reset with
        | true => exact .inl rfl
        | false => exact .inr (h.counts e)
      · simp [e, Space.empty, Regions.new]
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨o, -⟩
      · cases e : (s.spaceAt i).reset with
        | true => simpa using h.shape.root e
        | false => simpa using (counted_iff _).mpr (h.shape.counted e)
      · rw [o] at ho
        cases ho
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, e, -⟩
      · cases e : (s.spaceAt i).reset with
        | true => exact .inl rfl
        | false => exact .inr (h.swept e)
      · simp [e, Space.empty]
    · rcases (sl i hi).1 with ⟨-, h⟩ | ⟨-, e, -⟩
      · exact (settled_iff h.shape.rows (chain_nodup f i)).mpr h.settled
      · simp [State.cursorSettled, e, Space.empty, Regions.new]

/-- What the invariants say of an occupied slot. -/
theorem fits_of_holds (h : s.Holds) (hi : i < s.spaces.length) (ho : s.occupied i = true) :
    Fits s.rows (s.spaceAt i) (s.pool.chainAt i) := by
  rcases ((holds_iff.mp h).2.2 i hi).1 with ⟨-, hf⟩ | ⟨hn, -⟩
  · exact hf
  · rw [ho] at hn
    cases hn

/-- A slot is occupied exactly when it has an owner. -/
theorem occupied_eq (s : State) (i : Nat) : s.occupied i = (s.ownerAt i).isSome := by
  unfold State.occupied State.ownerAt
  cases s.kernel.table.slot? .process i <;> rfl

/-- An occupied slot is one of the spaces and of the chains. -/
theorem lt_of_occupied (h : s.Holds) (ho : s.occupied i = true) :
    i < s.spaces.length ∧ i < s.pool.chains.length := by
  have b := (holds_iff.mp h).1
  rw [b.spaces, b.chains, and_self]
  obtain ⟨x, e, -⟩ := (Option.any_eq_true _ _).mp ho
  exact (Krepi.Proofs.Objects.slot?_eq_some_iff.mp e).1

/-- A reference that resolves names an occupied slot by its number. -/
theorem resolve_ok (h : s.Holds) {p : Krepi.Spec.Objects.ObjectRef} {j : Nat}
    (e : s.resolve p = .ok j) : j = p.slot.toNat ∧ s.occupied j = true ∧ j < s.spaces.length := by
  unfold State.resolve at e
  cases hr : s.kernel.table.resolve p .process with
  | error x => simp [hr] at e
  | ok x =>
    simp only [hr, Except.ok.injEq] at e
    obtain ⟨q, hq, -, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok hr
    cases hq
    have ho : s.occupied j = true := by
      rw [← e, State.occupied, hs]
      exact ((Krepi.Proofs.Objects.liveAt_iff _ _).mp hl).1
    exact ⟨e.symm, ho, (lt_of_occupied h ho).1⟩

/-- With a process there is a booted kernel. -/
theorem booted_of_occupied (h : s.Holds) (ho : s.occupied i = true) : s.kernel.booted = true := by
  have b := (holds_iff.mp h).1
  refine b.booted.resolve_right fun hn => ?_
  rw [hn i (b.spaces ▸ (lt_of_occupied h ho).1)] at ho
  cases ho

/-! ## The frames of the pool -/

/-- A frame of a chain is a frame of the pool, on no other chain and not free. -/
theorem frame_of_chain (h : Frames s) {f : Nat} (hf : f ∈ (s.pool.chainAt i).map (·.frame)) :
    f < s.pool.frames ∧ f ∉ s.pool.stack ∧
      ∀ j, j ≠ i → f ∉ (s.pool.chainAt j).map (·.frame) := by
  have hi : i < s.pool.chains.length := Decidable.byContradiction fun hn => by
    simp [chain_none hn] at hf
  have hn := nodup_split h hi
  rw [List.nodup_append, List.nodup_append] at hn
  obtain ⟨-, ⟨-, -, hc⟩, hs⟩ := hn
  refine ⟨List.mem_range.mp (h.perm.mem_iff.mp (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_of_getElem? (chain_get hi), hf⟩))),
    fun hm => hs f hm f (List.mem_append_left _ hf) rfl, fun j hj hm => ?_⟩
  have hl : j < s.pool.chains.length := Decidable.byContradiction fun hn => by
    simp [chain_none hn] at hm
  exact hc f hf f (List.mem_flatMap.mpr
    ⟨_, List.mem_eraseIdx_iff_getElem?.mpr ⟨j, hj, chain_get hl⟩, hm⟩) rfl

/-- A free frame is a frame of the pool, on no chain; and the stack holds each once. -/
theorem frame_of_stack (h : Frames s) : s.pool.stack.Nodup ∧
    ∀ f ∈ s.pool.stack, f < s.pool.frames ∧ ∀ j, f ∉ (s.pool.chainAt j).map (·.frame) := by
  have hn := h.perm.nodup_iff.mpr List.nodup_range
  rw [List.nodup_append] at hn
  exact ⟨hn.1, fun f hf => ⟨List.mem_range.mp (h.perm.mem_iff.mp (List.mem_append_left _ hf)),
    fun _ hm => (frame_of_chain h hm).2.1 hf⟩⟩

/-! ## A step that writes for one slot -/

/-- From `s` to `s'` nothing is written but for process slot `i`: of the state of the objects
component what this component reads of the others, of the pool their chains, and their spaces. -/
structure Only (s s' : State) (i : Nat) : Prop where
  kernel : s'.kernel.WellFormed
  booted : s'.kernel.booted = s.kernel.booted
  caps : s'.kernel.table.caps = s.kernel.table.caps
  config : s'.config = s.config
  base : s'.pool.base = s.pool.base
  frames : s'.pool.frames = s.pool.frames
  contents : s'.contents.length = s.contents.length
  chains : s'.pool.chains.length = s.pool.chains.length
  spaces : s'.spaces.length = s.spaces.length
  owner : ∀ j, s'.ownerAt j = s.ownerAt j
  space : ∀ j, j ≠ i → s'.spaceAt j = s.spaceAt j
  chain : ∀ j, j ≠ i → s'.pool.chainAt j = s.pool.chainAt j
  record : ∀ j, j ≠ i → s'.recordAt j = s.recordAt j
  held : ∀ j, j ≠ i → s'.kernel.heldAt j = s.kernel.heldAt j

/-- **The invariants after a step that writes for one occupied slot.** The frames of the stack and
of the chain of the slot are the same together; the free frames read 0, and so do those that a
commit of the slot has in transit; the bytes of the frames of the other processes stay; and the
slot fits and counts its usages. -/
theorem holds_of_only (h : s.Holds) (o : Only s s' i) (ho : s.occupied i = true)
    (perm : (s'.pool.stack ++ (s'.pool.chainAt i).map (·.frame)).Perm
      (s.pool.stack ++ (s.pool.chainAt i).map (·.frame)))
    (stack : ∀ f ∈ s'.pool.stack, s'.contentAt f = 0)
    (bytes : ∀ f, f ∉ s.pool.stack → f ∉ (s.pool.chainAt i).map (·.frame) →
      s'.contentAt f = s.contentAt f)
    (commit : ∀ w, (s'.spaceAt i).head.cursor = some (.commit w) →
      ∀ f ∈ transit (s'.spaceAt i) (s'.pool.chainAt i), s'.contentAt f = 0)
    (fits : Fits s.rows (s'.spaceAt i) (s'.pool.chainAt i)) (usage : Usage s' i) : s'.Holds := by
  obtain ⟨b, f, sl⟩ := holds_iff.mp h
  have hc : s'.kernel.table.capacity .process = s.kernel.table.capacity .process := by
    unfold Krepi.Spec.Objects.ObjectTable.capacity
    rw [o.caps]
  have hro : s'.rows = s.rows := by
    unfold State.rows
    rw [o.caps]
  have hoc : ∀ j, s'.occupied j = s.occupied j := fun j => by
    rw [occupied_eq, occupied_eq, o.owner]
  have hi := lt_of_occupied h ho
  have split := flatMap_split s.pool.chains i hi.2
  have split' := flatMap_split s'.pool.chains i (o.chains ▸ hi.2)
  have rest : s'.pool.chains.eraseIdx i = s.pool.chains.eraseIdx i := by
    have get : ∀ j, j ≠ i → s'.pool.chains[j]? = s.pool.chains[j]? := fun j hj => by
      by_cases hl : j < s.pool.chains.length
      · rw [chain_get hl, chain_get (o.chains ▸ hl), o.chain j hj]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl),
          List.getElem?_eq_none (o.chains ▸ Nat.le_of_not_lt hl)]
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
    split
    · exact get j (by omega)
    · exact get (j + 1) (by omega)
  refine holds_iff.mpr ⟨⟨o.kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, stack, ?_⟩, ?_⟩
  · rw [o.booted, hc]
    simp only [hoc]
    exact b.booted
  · rw [o.spaces, hc, b.spaces]
  · rw [o.chains, hc, b.chains]
  · rw [o.contents, o.frames, b.contents]
  · rw [o.frames, o.config, b.frames]
  · exact o.config ▸ b.root
  · exact o.config ▸ b.cap
  · exact o.config ▸ b.least
  · exact o.config ▸ b.most
  · exact o.base ▸ b.aligned
  · rw [o.base, o.frames]
    exact b.within
  · rw [o.frames]
    refine .trans ?_ f.perm
    refine (split'.append_left _).trans (.trans ?_ (split.append_left _).symm)
    rw [rest, ← List.append_assoc, ← List.append_assoc]
    exact perm.append_right _
  · intro j hj w e g hg
    by_cases hji : j = i
    · subst hji
      exact commit w e g hg
    · rw [o.space j hji] at e hg
      rw [o.chain j hji] at hg
      have hj' : j < s.spaces.length := o.spaces ▸ hj
      rcases (sl j hj').1 with ⟨-, hf⟩ | ⟨-, he, -⟩
      · have hs := hf.settled
        simp only [Settled, e] at hs
        have hm := frame_of_chain f (List.mem_map.mpr ⟨_, (hs.2.2.2.2 g hg).1, rfl⟩)
        rw [bytes g hm.2.1 (hm.2.2 i (Ne.symm hji))]
        exact f.commit j hj' w e g hg
      · rw [he] at e
        cases e
  · intro j hj
    by_cases hji : j = i
    · subst hji
      exact ⟨.inl ⟨(hoc j).trans ho, hro ▸ fits⟩, usage⟩
    · obtain ⟨h1, h2⟩ := sl j (o.spaces ▸ hj)
      unfold SlotOk Usage State.Uses Pool.heldBy at *
      rw [hoc, hro, o.space j hji, o.chain j hji, o.record j hji, o.held j hji, o.owner, o.config]
      exact ⟨h1, h2⟩

/-- The space of a slot after a change of that of slot `i`. -/
theorem spaceAt_changeSpace (s : State) (i : Nat) (f : Space → Space) (j : Nat) :
    (s.changeSpace i f).spaceAt j =
      if j = i ∧ i < s.spaces.length then f (s.spaceAt i) else s.spaceAt j := by
  simp only [State.changeSpace, State.spaceAt, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : j = i
  · subst h
    by_cases hl : j < s.spaces.length <;> simp [hl]
  · simp [h, Ne.symm h]

/-- A change of the space of slot `i` writes for that slot alone. -/
theorem only_changeSpace (h : s.Holds) (f : Space → Space) : Only s (s.changeSpace i f) i :=
  ⟨h.1.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_modify .., fun _ => rfl,
    fun j hj => by rw [spaceAt_changeSpace, ite_eq_right fun e => hj e.1], fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The invariants after a change of the space of an occupied slot** that keeps its private pages
to take and outside the pool. -/
theorem holds_changeSpace (h : s.Holds) (ho : s.occupied i = true) {f : Space → Space}
    (untaken : (f (s.spaceAt i)).untaken = (s.spaceAt i).untaken)
    (outside : (f (s.spaceAt i)).outside = (s.spaceAt i).outside)
    (commit : ∀ w, (f (s.spaceAt i)).head.cursor = some (.commit w) →
      ∀ g ∈ transit (f (s.spaceAt i)) (s.pool.chainAt i), s.contentAt g = 0)
    (fits : Fits s.rows (f (s.spaceAt i)) (s.pool.chainAt i)) : (s.changeSpace i f).Holds := by
  have hi := (lt_of_occupied h ho).1
  have e : (s.changeSpace i f).spaceAt i = f (s.spaceAt i) := by
    rw [spaceAt_changeSpace, ite_eq_left ⟨rfl, hi⟩]
  obtain ⟨-, fr, sl⟩ := holds_iff.mp h
  refine holds_of_only h (only_changeSpace h f) ho (.refl _) fr.stack (fun _ _ _ => rfl) ?_ ?_ ?_
  · rw [e]
    exact commit
  · rw [e]
    exact fits
  · have hu := (sl i hi).2
    unfold Usage at hu ⊢
    rw [e, untaken, outside]
    exact hu

end Krepi.Proofs.Vm.SlotLemmas
