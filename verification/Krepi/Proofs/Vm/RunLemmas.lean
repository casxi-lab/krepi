module

public import Krepi.Proofs.Vm.CallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the runs of a commit and of an `mprotect`

- `Runs` is a run without its bound: it holds of a call, its plans and its end when `runOf` gives
  them for every number of plans that is large enough. A run is built from its end, one
  acknowledgement at a time (`runs_plan`), and keeps the invariants and the reference
  (`runs_keep`);
- `found` lists the leaves of a range of pages, in the order of the pages, and `found_next` compares
  it with the next page that an operation finds there;
- `commit_run` and `mprotect_run`: the run from any state in the middle of a commit or of an
  `mprotect`, by an induction on the pages left; and `commit_maps_zero_pages`, `mprotect_changes`:
  that of a call.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.RunLemmas

open Krepi.Spec.Vm Krepi.SpecProperties.Vm
open Krepi.Spec.Objects (Kernel ObjectRef)
open Krepi.Spec.PageTables (Kind)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas Krepi.Proofs.Vm.CommitLemmas
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.ReturnLemmas hiding stepOf

variable {s t : State} {p : ObjectRef} {i : Nat} {x y : Space} {f : Leaf → Bool} {k : Kind}
  {g : State × Step} {ps : List Plan} {last step : Step} {w : Work} {q q' stop : Nat}

/-! ## Runs without a bound -/

/-- The run from `g` gives the plans `ps` in their order and ends in `t` with `last`, for every
bound of at least as many plans. -/
def Runs (p : ObjectRef) (g : State × Step) (ps : List Plan) (t : State) (last : Step) : Prop :=
  ∀ n, ps.length ≤ n → runOf p n g = some ⟨t, last, ps⟩

/-- The run of a call that gives its result has no plan. -/
theorem runs_done (s : State) : Runs p (s, .done) [] s .done := fun n _ => by cases n <;> rfl

/-- The run of a call that gives `Again` has no plan. -/
theorem runs_again (s : State) : Runs p (s, .again) [] s .again := fun n _ => by cases n <;> rfl

/-- A run from its first plan: the acknowledgement of the plan, and the run from what it gives. -/
theorem runs_plan (e : s.acknowledge p = .ok g) (h : Runs p g ps t last) (a : Plan) :
    Runs p (s, .plan a) (a :: ps) t last := by
  intro n hn
  cases n with
  | zero => cases hn
  | succ n =>
    show (match s.acknowledge p with
      | .ok next => (runOf p n next).map fun r : Run => { r with plans := a :: r.plans }
      | .error _ => none) = _
    rw [e]
    show (runOf p n g).map _ = _
    rw [h n (Nat.le_of_succ_le_succ hn)]
    rfl

/-- What the runs of a process keep: the invariants, the reference, and whether the tables have been
reset, the private pages to take and those outside the pool. -/
structure Keeps (p : ObjectRef) (s t : State) : Prop where
  holds : t.Holds
  resolve : ∀ i, s.resolve p = .ok i → t.resolve p = .ok i
  space : (t.spaceAt p.slot.toNat).reset = (s.spaceAt p.slot.toNat).reset ∧
    (t.spaceAt p.slot.toNat).untaken = (s.spaceAt p.slot.toNat).untaken ∧
    (t.spaceAt p.slot.toNat).outside = (s.spaceAt p.slot.toNat).outside

/-- What two runs in a row keep. -/
theorem Keeps.trans {u : State} (h : Keeps p s t) (h' : Keeps p t u) : Keeps p s u :=
  ⟨h'.holds, fun i e => h'.resolve i (h.resolve i e), h'.space.1.trans h.space.1,
    h'.space.2.1.trans h.space.2.1, h'.space.2.2.trans h.space.2.2⟩

/-- An acknowledgement keeps what a run keeps. -/
theorem acknowledge_keeps (h : s.Holds) (e : s.acknowledge p = .ok (t, step)) : Keeps p s t := by
  obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ :=
    writes_within s t (.acknowledge p) h trivial (map_fst_ok.2 ⟨step, e⟩)
  refine ⟨acknowledge_holds h e, ?_, h1, h3.resolve_left nofun, h2⟩
  obtain ⟨-, g, -, ⟨-, rfl⟩ | ⟨f, k, kernel, -, -, hk, rfl, -⟩⟩ := acknowledge_moved h hi hc e
  · exact fun _ e => e
  · exact fun _ => resolve_count hk

/-- A run keeps the invariants and the reference. -/
theorem runs_keep : ∀ {ps : List Plan} {s : State} {step : Step}, s.Holds →
    Runs p (s, step) ps t last → Keeps p s t := by
  intro ps
  induction ps with
  | nil =>
    intro s step h r
    have r := r 0 (Nat.le_refl _)
    cases step <;> cases r <;> exact ⟨h, fun _ e => e, rfl, rfl, rfl⟩
  | cons a ps ih =>
    intro s step h r
    have r' n (hn : ps.length ≤ n) := r (n + 1) (Nat.succ_le_succ hn)
    cases step with
    | again | done => cases r' _ (Nat.le_refl _)
    | plan b =>
      simp only [runOf] at r'
      cases e : s.acknowledge p with
      | error => rw [e] at r'; cases r' _ (Nat.le_refl _)
      | ok next =>
        have k := acknowledge_keeps (t := next.1) (step := next.2) h e
        refine k.trans (ih (s := next.1) (step := next.2) k.holds fun n hn => ?_)
        have := r' n hn
        rw [e] at this
        obtain ⟨⟨t', last', ps'⟩, hr, e⟩ := Option.map_eq_some_iff.1 this
        cases e
        exact hr

/-! ## The leaves of a range of pages -/

/-- The leaf of a page is one of that page. -/
theorem page_of_leafAt {u : Nat} {m : Leaf} (h : x.leafAt u = some m) :
    m ∈ x.leaves ∧ m.page = u :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The leaves of the pages from `q` below `stop`, in the order of the pages. -/
def found (x : Space) (q stop : Nat) : List Leaf :=
  (List.range' q (stop - q)).filterMap x.leafAt

/-- The leaves of a range of `n` pages, as the statements list them. -/
theorem found_all (x : Space) (q n : Nat) :
    ((List.range n).filterMap fun k => x.leafAt (q + k)) = found x q (q + n) := by
  rw [found, Nat.add_sub_cancel_left, List.range'_eq_map_range, List.filterMap_map]
  rfl

/-- A leaf of a range is that of a page of the range. -/
theorem mem_found {m : Leaf} : m ∈ found x q stop ↔
    (q ≤ m.page ∧ m.page < stop) ∧ x.leafAt m.page = some m := by
  simp only [found, List.mem_filterMap, List.mem_range'_1]
  constructor
  · rintro ⟨u, hu, hm⟩
    obtain rfl := (page_of_leafAt hm).2
    exact ⟨⟨hu.1, by omega⟩, hm⟩
  · rintro ⟨hu, hm⟩
    exact ⟨_, ⟨hu.1, by omega⟩, hm⟩

/-- A range has at most a leaf for each page. -/
theorem length_found (x : Space) (q stop : Nat) : (found x q stop).length ≤ stop - q :=
  Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (List.length_range' ..))

/-- A range whose pages are all mapped has a leaf for each page. -/
theorem length_found_all (h : ∀ u, q ≤ u → u < stop → ∃ m, x.leafAt u = some m) :
    (found x q stop).length = stop - q := by
  refine (List.length_filterMap_eq_countP ..).trans ?_
  rw [List.countP_eq_length.2 fun u hu => ?_, List.length_range']
  have := List.mem_range'_1.1 hu
  obtain ⟨m, hm⟩ := h u this.1 (by omega)
  rw [hm]; rfl

/-- The leaves of a range depend on those of its pages alone. -/
theorem found_congr (h : ∀ u, q ≤ u → u < stop → x.leafAt u = y.leafAt u) :
    found x q stop = found y q stop := by
  have e (z : Space) : found z q stop = ((List.range' q (stop - q)).map z.leafAt).filterMap id := by
    rw [List.filterMap_map]; rfl
  rw [e, e, List.map_congr_left fun u hu => ?_]
  have := List.mem_range'_1.1 hu
  exact h u this.1 (by omega)

/-- The leaves of a range from that of its first page. -/
theorem found_cons {m : Leaf} (hq : q < stop) (hm : x.leafAt q = some m) :
    found x q stop = m :: found x (q + 1) stop := by
  rw [found, show stop - q = stop - (q + 1) + 1 by omega, List.range'_succ, List.filterMap_cons, hm]
  rfl

/-- **The next page of an operation** is that of the first leaf of its range that it admits. -/
theorem found_next (f : Leaf → Bool) (x : Space) (v q stop : Nat) :
    match x.next f v q stop with
    | none => (found x q stop).filter f = []
    | some w => ∃ m, w = ⟨v, m.page, stop, m.frame⟩ ∧ q ≤ m.page ∧ m.page < stop ∧
        x.leafAt m.page = some m ∧ f m = true ∧
        (∀ u, q ≤ u → u < m.page → ∀ m', x.leafAt u = some m' → f m' = false) ∧
        (found x q stop).filter f = m :: (found x (m.page + 1) stop).filter f := by
  have no {b : Nat} (h : ∀ u, q ≤ u → u < b → ∀ m, x.leafAt u = some m → f m = false) :
      (found x q b).filter f = [] := List.filter_eq_nil_iff.2 fun m hm => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_found.1 hm
    simp [h _ h1 h2 m h3]
  cases e : x.next f v q stop with
  | none => exact no (next_eq_none.1 e)
  | some w =>
    obtain ⟨m, rfl, h1, h2, h3, h4, h5⟩ := next_eq_some e
    refine ⟨m, rfl, h1, h2, h3, h4, h5, ?_⟩
    have split : found x q stop = found x q m.page ++ found x m.page stop := by
      rw [found, found, found, ← List.filterMap_append, show stop - q = (m.page - q) +
        (stop - m.page) by omega, ← List.range'_append_1, show q + (m.page - q) = m.page by omega]
    rw [split, List.filter_append, no h5, List.nil_append, found_cons h2 h3,
      List.filter_cons_of_pos h4]

/-- The next mapped page is that of the first leaf of its range. -/
theorem found_first (x : Space) (v q stop : Nat) :
    match x.next (fun _ => true) v q stop with
    | none => found x q stop = []
    | some w => ∃ m : Leaf, w = ⟨v, m.page, stop, m.frame⟩ ∧ q ≤ m.page ∧ m.page < stop ∧
        found x q stop = found x m.page stop := by
  have all (l : List Leaf) : l.filter (fun _ => true) = l := List.filter_eq_self.2 fun _ _ => rfl
  have := found_next (fun _ => true) x v q stop
  simp only [all] at this
  cases o : x.next (fun _ => true) v q stop with
  | none => rwa [o] at this
  | some w =>
    rw [o] at this
    obtain ⟨m, e, h1, h2, h3, -, -, h4⟩ := this
    exact ⟨m, e, h1, h2, h4.trans (found_cons h2 h3).symm⟩

/-- A run that has two plans for each leaf has twice as many plans as leaves. -/
theorem length_pairs {α : Type} (l : List Leaf) (a b : Leaf → α) :
    (l.flatMap fun m => [a m, b m]).length = 2 * l.length := by
  simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-! ## The run of a commit -/

/-- The leaves of the pages from `q` on, mapped read-write to the frames `l` in their order. -/
def placed (q : Nat) (l : List Nat) : List Leaf :=
  (l.zipIdx q).map fun (f, u) => ⟨u, f, .userReadWrite⟩

/-- The leaves of a commit, as `committedAs` counts their pages. -/
theorem placed_eq (l : List Nat) (q n : Nat) :
    (l.zipIdx n).map (fun (f, u) => Leaf.mk (q + u) f .userReadWrite) = placed (q + n) l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [placed, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons, ih (n + 1)]
    rfl

/-- The pages of the leaves of a commit. -/
theorem mem_placed {l : List Nat} {m : Leaf} (h : m ∈ placed q l) :
    q ≤ m.page ∧ m.page < q + l.length := by
  obtain ⟨⟨a, u⟩, hu, rfl⟩ := List.mem_map.1 h
  exact ⟨List.le_snd_of_mem_zipIdx hu, List.snd_lt_add_of_mem_zipIdx hu⟩

/-- **The run of a commit from any of its pages**: one plan for each page left, to the frames in
transit in their order. -/
theorem commit_run : ∀ (m : Nat) {s : State} {w : Work}, s.Holds → s.resolve p = .ok i →
    (s.spaceAt i).head.cursor = some (.commit w) → w.stop = w.page + m + 1 →
    ∀ l, placed w.page (transit (s.spaceAt i) (s.pool.chainAt i)) = l →
      Runs p (s, .plan (.map (addressOf w.page) w.frame .userReadWrite))
        (l.map fun a => .map (addressOf a.page) a.frame .userReadWrite)
        (s.changeSpace i fun x => withCursor { x with leaves := l.reverse ++ x.leaves } none)
        .done := by
  intro m
  induction m with
  | zero =>
    rintro s w h e hc hw l rfl
    have ht : transit (s.spaceAt i) (s.pool.chainAt i) = [w.frame] := by
      simp [transit, hc, Cursor.inTransit, show w.stop - w.page = 0 + 1 by omega, framesFrom,
        Option.elim]
      split <;> rfl
    rw [ht]
    exact runs_plan (acknowledge_commit_last e hc (by omega)) (runs_done _) _
  | succ m ih =>
    rintro s w h e hc hw l rfl
    obtain ⟨-, -, hl⟩ := resolve_ok h e
    obtain ⟨a, -, ht, he⟩ := acknowledge_commit_next h e hc (by omega)
    have hx := spaceAt_self hl (fun x => withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩)
      (some (.commit { w with page := w.page + 1, frame := a })))
    obtain ⟨fs, hfs⟩ : ∃ l, framesFrom (s.pool.chainAt i) a (w.stop - (w.page + 1)) = l := ⟨_, rfl⟩
    have r := ih (w := { w with page := w.page + 1, frame := a }) (acknowledge_holds h he) e
      (by rw [hx]; rfl) (by simp only; omega) (placed (w.page + 1) fs) (by rw [hx, ← hfs]; rfl)
    rw [changeSpace_changeSpace] at r
    rw [ht, hfs, show placed w.page (w.frame :: fs) = ⟨w.page, w.frame, .userReadWrite⟩ ::
      placed (w.page + 1) fs from rfl, List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]
    exact runs_plan he r _

/-- A change of the row of the region that holds the address `a`, as the statements count it. -/
theorem change_eq_recounted {h : Regions} (hx : Rows h.regions) {r : Region} (hr : r ∈ h.regions)
    {a : Nat} (hc : r.contains a = true) {b : Region → Region} {c : Nat → Nat}
    (hb : b r = { r with count := c r.count }) :
    (h.change r.start b).regions = recounted h a c := by
  refine List.map_congr_left fun q hq => ?_
  by_cases e : q.start = r.start
  · obtain rfl := eq_of_start hx hq hr e
    rw [ite_eq_left e, ite_eq_left (show covers q a = true from hc), hb]
  · rw [ite_eq_right e, ite_eq_right fun hc' : covers q a = true =>
      e (congrArg _ (eq_of_contains hx hq hr hc' hc))]

/-- **Proves `CommitMapsZeroPages`.** -/
theorem commit_maps_zero_pages : CommitMapsZeroPages := by
  intro s p a n ⟨s', st⟩ h hp e
  have h' := commit_holds h hp e
  obtain ⟨-, i, hi, -⟩ := commit_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨-, r, top, kernel, k, hk, hs', rfl⟩ := commit_ok h e
  have b := k.range
  -- The state after the call.
  have hx : s'.spaceAt p.slot.toNat = written r a.toNat n.toNat top (s.spaceAt p.slot.toNat) := by
    rw [hs']; exact spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) hl _
  have hc : s'.contents = s.contents := by rw [hs']; rfl
  obtain ⟨hs, hch, -⟩ := takes_eq (lt_of_occupied h ho).2 k.free
  rw [← show s'.pool = s.pool.takeCommitted p.slot.toNat n.toNat by rw [hs']; rfl] at hs hch
  replace hk : s.kernel.count p .committedPages n .charge false = .ok s'.kernel := by
    rw [hs']; exact hk
  have hi' := resolve_count hk hi
  have hn : (s.pool.stack.take n.toNat).length = n.toNat := by simp [k.free]
  have ht : transit (s'.spaceAt p.slot.toNat) (s'.pool.chainAt p.slot.toNat) =
      s.pool.stack.take n.toNat := by
    have hc := (fits_of_resolve h' hi').shape.chain
    rw [hch] at hc
    rw [hx, hch]
    refine transit_written hc ?_ hn
    rw [List.head?_take, ite_eq_right (Nat.ne_of_gt b.least), k.first]
  -- The run and its end.
  have run := commit_run (n.toNat - 1) h' hi' (w := ⟨r.start, pageOf a.toNat,
    pageOf a.toNat + n.toNat, top⟩) (by rw [hx]; rfl) (by have := b.least; simp only; omega) _ rfl
  rw [ht] at run
  have keep := runs_keep h' run
  have fy := spaceAt_self (resolve_ok h' hi').2.2 fun x => withCursor { x with
    leaves := (placed (pageOf a.toNat) (s.pool.stack.take n.toNat)).reverse ++ x.leaves } none
  have pages := (fits_of_resolve keep.holds (keep.resolve _ hi')).shape.pages
  rw [hx] at fy
  rw [fy] at pages
  refine ⟨_, run 1024 ?_, ?_⟩
  · rw [List.length_map, placed, List.length_map, List.length_zipIdx, hn]
    have := b.most
    omega
  · have hp : ((s.pool.stack.take n.toNat).zipIdx.map fun (f, k) =>
        Leaf.mk (a.toNat / 4096 + k) f .userReadWrite) =
        placed (pageOf a.toNat) (s.pool.stack.take n.toNat) := placed_eq ..
    unfold committedAs
    dsimp only
    rw [fy, hp]
    refine ⟨rfl, hn, rfl, fun l hm => ?_, ?_, fun f hf => ?_, hc, hs, hch, ?_, rfl, ?_,
      fun k _ => ?_, ?_⟩
    · exact (leafAt_eq_some pages).2 ⟨List.mem_append_left _ (List.mem_reverse.2 hm), rfl⟩
    · refine (List.filter_append ..).trans ?_
      rw [List.filter_eq_nil_iff.2 fun l hm => ?_]
      · rfl
      · have := mem_placed (List.mem_reverse.1 hm)
        rw [hn] at this
        simp [(inRange_iff b.aligned n.toNat l.page).2 this]
    · exact (congrArg (·.getD f 0) hc).trans
        ((holds_iff.mp h).2.1.stack f (List.mem_of_mem_take hf))
    · exact change_eq_recounted (fits_of_holds h hl ho).shape.rows b.mem b.contains
        (c := (· + n.toNat)) rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, q, -⟩ := count_effect (holds_iff.mp h).1.kernel hk
      exact q
    · show k ∈ _ ++ _ ↔ _
      rw [List.mem_append, mem_newSlots, mem_rangeSlots b.aligned b.least b.start b.stop]
      by_cases hm : k ∈ (s.spaceAt p.slot.toNat).head.slots <;> simp [hm]
    · have (u v : List Nat) (y : Nat) : y + (v.length + if u.isEmpty then 1 else 0) + u.length =
          y + (u ++ v).length + if u = [] then 1 else 0 := by
        cases u <;> simp <;> omega
      exact this _ _ _

/-! ## The run of an `mprotect` -/

/-- The space `y` is `x` with the kind `k` for the leaves of the pages from `q` below `stop`: each
page has the leaf that it had but for this kind, and the leaves of the other pages, however they are
picked by their pages, stay in their order. -/
structure Rekinded (k : Kind) (q stop : Nat) (x y : Space) : Prop where
  leaf : ∀ u, y.leafAt u =
    if q ≤ u ∧ u < stop then (x.leafAt u).map ({ · with kind := k }) else x.leafAt u
  rest : ∀ f : Nat → Bool, (∀ u, q ≤ u → u < stop → f u = false) →
    y.leaves.filter (f ·.page) = x.leaves.filter (f ·.page)

/-- For an empty range of pages the space is as it was. -/
theorem rekinded_refl (k : Kind) (stop : Nat) (x : Space) : Rekinded k stop stop x x :=
  ⟨fun u => (ite_eq_right (by omega)).symm, fun _ _ => rfl⟩

/-- Pages before the range that have the kind already belong to it. -/
theorem rekinded_skip (h : Rekinded k q' stop x y) (h1 : q ≤ q')
    (h2 : ∀ u, q ≤ u → u < q' → ∀ m, x.leafAt u = some m → m.kind = k) :
    Rekinded k q stop x y := by
  refine ⟨fun u => ?_, fun f hf => h.rest f fun u hu => hf u (Nat.le_trans h1 hu)⟩
  rw [h.leaf u]
  by_cases a : q ≤ u ∧ u < q'
  · rw [ite_eq_right (by omega)]
    split
    · cases e : x.leafAt u with
      | none => rfl
      | some m => obtain rfl := h2 u a.1 a.2 m e; rfl
    · rfl
  · by_cases b : q' ≤ u ∧ u < stop
    · rw [ite_eq_left b, ite_eq_left (by omega)]
    · rw [ite_eq_right b, ite_eq_right (by omega)]

/-- The page before the range, unmapped and mapped again with its frame and the kind. -/
theorem rekinded_step {m : Leaf} (hm : x.leafAt q = some m) (hq : q < stop)
    (h : Rekinded k (q + 1) stop ((x.unmap q).map ⟨q, m.frame, k⟩) y) :
    Rekinded k q stop x y := by
  constructor
  · intro u
    rw [h.leaf u, leafAt_map, leafAt_unmap]
    by_cases e : q = u
    · subst e
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), hm]
      obtain rfl := (page_of_leafAt hm).2
      rfl
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
      by_cases a : q + 1 ≤ u ∧ u < stop
      · rw [ite_eq_left a, ite_eq_left (by omega)]
      · rw [ite_eq_right a, ite_eq_right (by omega)]
  · intro f hf
    refine (h.rest f fun u hu => hf u (by omega)).trans ?_
    show (⟨q, m.frame, k⟩ :: x.leaves.filter _).filter _ = _
    have hq := hf q (Nat.le_refl _) hq
    rw [List.filter_cons_of_neg (by simp [hq]), List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    by_cases e : l.page = q <;> simp [e, hq]

/-- The plans of an `mprotect` to the kind `k` for the pages from `q` below `stop`: two for each
leaf of another kind, its unmap and its map with the same frame. -/
def rekinds (k : Kind) (x : Space) (q stop : Nat) : List Plan :=
  ((found x q stop).filter (·.kind != k)).flatMap fun l =>
    [.unmap (addressOf l.page), .map (addressOf l.page) l.frame k]

/-- **The run of an `mprotect` from any of its pages**: from the state whose cursor is that of the
next page of another kind, two plans for each such page left. -/
theorem mprotect_run {v : Nat} (h : s.Holds) (e : s.resolve p = .ok i) (hq : q ≤ stop)
    (hc : (s.spaceAt i).head.cursor =
      ((s.spaceAt i).next (·.kind != k) v q stop).map (Cursor.mprotect · k false)) :
    ∃ l, Rekinded k q stop (s.spaceAt i) { s.spaceAt i with leaves := l } ∧
      Runs p (s, ReturnLemmas.stepOf .done (s.spaceAt i).head.cursor)
        (rekinds k (s.spaceAt i) q stop)
        (s.changeSpace i fun x => withCursor { x with leaves := l } none) .done := by
  induction hn : stop - q using Nat.strongRecOn generalizing s q with
  | ind n ih =>
    subst hn
    have hl := (resolve_ok h e).2.2
    have nx := found_next (·.kind != k) (s.spaceAt i) v q stop
    cases o : (s.spaceAt i).next (·.kind != k) v q stop with
    | none =>
      rw [o] at nx hc
      refine ⟨(s.spaceAt i).leaves, rekinded_skip (rekinded_refl ..) hq fun u hu hu' m hm =>
        by simpa using next_eq_none.1 o u hu hu' m hm, ?_⟩
      rw [hc, rekinds, nx, changeSpace_self (withCursor_self hc)]
      exact runs_done _
    | some w =>
      rw [o] at nx hc
      obtain ⟨m, rfl, a1, a2, a3, a4, a5, a6⟩ := nx
      -- The two acknowledgements of the page.
      have e1 := acknowledge_mprotect_unmap e hc
      have h1 := acknowledge_holds h e1
      have x1 := spaceAt_self hl fun x => withCursor (x.unmap m.page)
        (some (.mprotect ⟨v, m.page, stop, m.frame⟩ k true))
      have e2 := acknowledge_mprotect_map (p := p) (i := i) h1 e (k := k) (by rw [x1]; rfl)
      dsimp only at e2
      have stays (u : Nat) (hu : m.page + 1 ≤ u) :
          ((s.spaceAt i).unmap m.page).leafAt u = (s.spaceAt i).leafAt u ∧
          (((s.spaceAt i).unmap m.page).map ⟨m.page, m.frame, k⟩).leafAt u =
            (s.spaceAt i).leafAt u := by
        rw [leafAt_map, leafAt_unmap, ite_eq_right (by omega), ite_eq_right (by simp; omega)]
        exact ⟨rfl, rfl⟩
      rw [changeSpace_changeSpace, show Space.next _ _ _ _ _ = (s.spaceAt i).next (·.kind != k) v
        (m.page + 1) stop from (congrArg (Space.next · _ _ _ _) x1).trans
          (next_congr fun u hu _ => (stays u hu).1)] at e2
      have x2 := spaceAt_self hl fun x => withCursor ((withCursor (x.unmap m.page)
        (some (.mprotect ⟨v, m.page, stop, m.frame⟩ k true))).map ⟨m.page, m.frame, k⟩)
          (((s.spaceAt i).next (·.kind != k) v (m.page + 1) stop).map (Cursor.mprotect · k false))
      -- The pages left.
      have hc2 := congrArg (Option.map (Cursor.mprotect · k false)) (next_congr
        (q := (·.kind != k)) (region := v) (stop := stop) fun u hu _ => (stays u hu).2.symm)
      obtain ⟨l, b1, b2⟩ := ih (stop - (m.page + 1)) (by omega) (acknowledge_holds h1 e2) e a2
        (by rw [x2]; exact hc2) rfl
      rw [x2] at b1 b2
      rw [changeSpace_changeSpace] at b2
      refine ⟨l, rekinded_skip (q' := m.page) (rekinded_step a3 a2 ⟨b1.leaf, b1.rest⟩) a1
        fun u hu hu' m hm => by simpa using a5 u hu hu' m hm, ?_⟩
      rw [hc, rekinds, a6, found_congr fun u hu _ => (stays u hu).2.symm]
      exact runs_plan e1 (runs_plan e2 b2 _) _

/-- For a valid protection without the execute bit, the kind that the statements read of it is that
of the entry. -/
theorem kindAsked_eq {m : UInt64} (h1 : protectionValid m = true)
    (h2 : protectionExecutes m = false) : kindAsked m = protectionKind m := by
  simp only [protectionValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  simp only [protectionExecutes, beq_eq_false_iff_ne] at h2
  have h3 : m = 3 ↔ m.toNat / 2 % 2 = 1 := by
    rw [← UInt64.toNat_inj, show (3 : UInt64).toNat = 3 from rfl]
    omega
  simp only [kindAsked, protectionKind, h3]

/-- The part of `RangesChangeAsAsked` on an `mprotect`. -/
theorem mprotect_changes {a n b : UInt64} (h : s.Holds) (hp : s.Running p)
    (e : s.mprotect p a n b false = .ok g) :
    ∃ r ∈ runOf p MOST_PLANS g, protectedAs s p.slot.toNat a.toNat n.toNat b r := by
  obtain ⟨s', st⟩ := g
  have h' := mprotect_holds h hp e
  obtain ⟨-, -, i, hi, -⟩ := mprotect_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨c1, c2, r, k, hm, o⟩ := mprotect_ok h e
  -- The state after the call, with or without a page to change.
  obtain ⟨rfl, rfl⟩ : s' = s.changeSpace p.slot.toNat (withCursor ·
        (((s.spaceAt p.slot.toNat).next (·.kind != protectionKind b) r.start (pageOf a.toNat)
          (pageOf a.toNat + n.toNat)).map (Cursor.mprotect · (protectionKind b) false))) ∧
      st = ReturnLemmas.stepOf .done (((s.spaceAt p.slot.toNat).next (·.kind != protectionKind b)
        r.start (pageOf a.toNat) (pageOf a.toNat + n.toNat)).map
          (Cursor.mprotect · (protectionKind b) false)) := by
    rcases o with ⟨o, rfl, rfl⟩ | ⟨-, w, o, rfl, rfl⟩ <;> rw [o]
    · exact ⟨(changeSpace_self (withCursor_self k.idle)).symm, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hx := spaceAt_self hl (withCursor · (((s.spaceAt p.slot.toNat).next
    (·.kind != protectionKind b) r.start (pageOf a.toNat) (pageOf a.toNat + n.toNat)).map
      (Cursor.mprotect · (protectionKind b) false)))
  obtain ⟨l, b1, b2⟩ := mprotect_run h' hi (Nat.le_add_right ..) (by rw [hx]; rfl)
  rw [hx] at b1 b2
  rw [changeSpace_changeSpace] at b2
  have hy := spaceAt_self hl fun x => { x with leaves := l }
  have e2 : (s.changeSpace p.slot.toNat fun x => withCursor { x with leaves := l } none) =
      s.changeSpace p.slot.toNat fun x => { x with leaves := l } :=
    changeSpace_congr (withCursor_self (x := { s.spaceAt p.slot.toNat with leaves := l }) k.idle)
  replace b2 : Runs p _ _ (s.changeSpace p.slot.toNat fun x => withCursor { x with leaves := l }
    none) _ := b2
  rw [e2] at b2
  refine ⟨_, b2 1024 ?_, ?_⟩
  · rw [rekinds, length_pairs]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (List.length_filter_le ..)
      (length_found ..))) ?_
    have := k.most
    omega
  · have hf : ((List.range n.toNat).filterMap fun j =>
        (s.spaceAt p.slot.toNat).leafAt (a.toNat / 4096 + j)) = _ :=
      found_all (s.spaceAt p.slot.toNat) (pageOf a.toNat) n.toNat
    unfold protectedAs
    dsimp only
    rw [hy, hf, kindAsked_eq c1 c2]
    refine ⟨rfl, (length_found_all hm).trans (Nat.add_sub_cancel_left ..), rfl, fun m hm => ?_, ?_,
      rfl⟩
    · obtain ⟨h1, h2⟩ := mem_found.1 hm
      exact (b1.leaf _).trans ((ite_eq_left h1).trans (congrArg (Option.map _) h2))
    · exact b1.rest (!inRange a.toNat n.toNat ·) fun u h1 h2 => by
        simp [(inRange_iff k.aligned n.toNat u).2 ⟨h1, h2⟩]

end Krepi.Proofs.Vm.RunLemmas
