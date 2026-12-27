module

public import Krepi.Proofs.Vm.CallLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the runs of a commit and of an `mprotect`

- `Runs` is a run without its bound: it holds of a call, its plans and its end when `runOf` gives
  them for every number of plans that is large enough. A run is built from its end, one
  acknowledgement at a time (`runs_plan`), and keeps the invariants and the reference
  (`runs_keep`);
- `found` lists the leaves of a range of pages that an operation works on, in the order of the
  pages, and `found_next` compares it with the next page that the operation finds;
- `commit_run` and `mprotect_run`: the run from any state in the middle of a commit or of an
  `mprotect`, by an induction on the pages left; and `commit_maps`, `mprotect_changes`: that of a
  call.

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
  resolve : ∀ q, t.resolve q = s.resolve q
  space : (t.spaceAt p.slot.toNat).reset = (s.spaceAt p.slot.toNat).reset ∧
    (t.spaceAt p.slot.toNat).untaken = (s.spaceAt p.slot.toNat).untaken ∧
    (t.spaceAt p.slot.toNat).outside = (s.spaceAt p.slot.toNat).outside

/-- An acknowledgement keeps what a run keeps. -/
theorem acknowledge_keeps (h : s.Holds) (e : s.acknowledge p = .ok (t, step)) : Keeps p s t := by
  obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ :=
    writes_within s t (.acknowledge p) h trivial (map_fst_ok.2 ⟨step, e⟩)
  refine ⟨acknowledge_holds h e, ?_, h1, h3.resolve_left nofun, h2⟩
  obtain ⟨-, g, -, ⟨-, rfl⟩ | ⟨f, k, kernel, -, -, hk, rfl, -⟩⟩ := acknowledge_moved h hi hc e
  · exact fun _ => rfl
  · exact resolve_count hk

/-- A run keeps the invariants and the reference. -/
theorem runs_keep : ∀ {ps : List Plan} {s : State} {step : Step}, s.Holds →
    Runs p (s, step) ps t last → Keeps p s t := by
  intro ps
  induction ps with
  | nil =>
    intro s step h r
    have r := r 0 (Nat.le_refl _)
    cases step <;> cases r <;> exact ⟨h, fun _ => rfl, rfl, rfl, rfl⟩
  | cons a ps ih =>
    intro s step h r
    cases step with
    | again => cases r _ (Nat.le_refl _)
    | done => cases r _ (Nat.le_refl _)
    | plan b =>
      have r' : ∀ n, ps.length ≤ n → (match s.acknowledge p with
          | .ok next => (runOf p n next).map fun r : Run => { r with plans := b :: r.plans }
          | .error _ => none) = some ⟨t, last, a :: ps⟩ := fun n hn =>
        r (n + 1) (Nat.succ_le_succ hn)
      cases e : s.acknowledge p with
      | error => rw [e] at r'; cases r' _ (Nat.le_refl _)
      | ok next =>
        have k := acknowledge_keeps (t := next.1) (step := next.2) h e
        have k' := ih (s := next.1) (step := next.2) k.holds fun n hn => by
          have := r' n hn
          rw [e] at this
          obtain ⟨⟨t', last', ps'⟩, hr, e⟩ := Option.map_eq_some_iff.1 this
          cases e
          exact hr
        exact ⟨k'.holds, fun q => (k'.resolve q).trans (k.resolve q),
          k'.space.1.trans k.space.1, k'.space.2.1.trans k.space.2.1,
          k'.space.2.2.trans k.space.2.2⟩

/-! ## The leaves of a range of pages -/

/-- The leaf of a page is one of that page. -/
theorem page_of_leafAt {u : Nat} {m : Leaf} (h : x.leafAt u = some m) :
    m ∈ x.leaves ∧ m.page = u :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The leaves of the pages from `q` below `stop` that `f` admits, in the order of the pages. -/
def found (f : Leaf → Bool) (x : Space) (q stop : Nat) : List Leaf :=
  (List.range' q (stop - q)).filterMap fun u => (x.leafAt u).filter f

private theorem filterMap_congr {α β : Type} {h h' : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, h a = h' a) → l.filterMap h = l.filterMap h'
  | [], _ => rfl
  | a :: l, e => by
    rw [List.filterMap_cons, List.filterMap_cons, e a (.head _),
      filterMap_congr fun b hb => e b (.tail _ hb)]

/-- The leaves of a range depend on those of its pages alone. -/
theorem found_congr (h : ∀ u, q ≤ u → u < stop → x.leafAt u = y.leafAt u) :
    found f x q stop = found f y q stop := by
  refine filterMap_congr fun u hu => ?_
  have := List.mem_range'_1.1 hu
  rw [h u this.1 (by omega)]

/-- The leaves of a range whose first pages, up to `u`, have none that `f` admits. -/
theorem found_split {u : Nat} (h1 : q ≤ u) (h2 : u < stop)
    (h : ∀ v, q ≤ v → v < u → ∀ m, x.leafAt v = some m → f m = false) :
    found f x q stop = ((x.leafAt u).filter f).toList ++ found f x (u + 1) stop := by
  have e : List.range' q (stop - q) =
      List.range' q (u - q) ++ u :: List.range' (u + 1) (stop - (u + 1)) := by
    rw [show stop - q = (u - q) + ((stop - (u + 1)) + 1) by omega, ← List.range'_append_1,
      show q + (u - q) = u by omega, List.range'_succ]
  have n : (List.range' q (u - q)).filterMap (fun v => (x.leafAt v).filter f) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun v hv => ?_
    have := List.mem_range'_1.1 hv
    exact Option.filter_eq_none_iff.2 fun m hm => by simp [h v this.1 (by omega) m hm]
  rw [found, e, List.filterMap_append, n, List.nil_append, List.filterMap_cons]
  cases (x.leafAt u).filter f <;> rfl

/-- **The next page of an operation** is that of the first leaf of its range. -/
theorem found_next (f : Leaf → Bool) (x : Space) (v q stop : Nat) :
    match x.next f v q stop with
    | none => found f x q stop = []
    | some w => ∃ m, w = ⟨v, m.page, stop, m.frame⟩ ∧ q ≤ m.page ∧ m.page < stop ∧
        x.leafAt m.page = some m ∧ f m = true ∧
        (∀ u, q ≤ u → u < m.page → ∀ m', x.leafAt u = some m' → f m' = false) ∧
        found f x q stop = m :: found f x (m.page + 1) stop := by
  cases e : x.next f v q stop with
  | none =>
    refine List.filterMap_eq_nil_iff.2 fun u hu => ?_
    have := List.mem_range'_1.1 hu
    exact Option.filter_eq_none_iff.2 fun m hm => by
      simp [next_eq_none.1 e u this.1 (by omega) m hm]
  | some w =>
    obtain ⟨m, rfl, h1, h2, h3, h4, h5⟩ := next_eq_some e
    refine ⟨m, rfl, h1, h2, h3, h4, h5, ?_⟩
    rw [found_split h1 h2 h5, h3, Option.filter_some, ite_eq_left h4]
    rfl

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
    have r := ih (w := { w with page := w.page + 1, frame := a }) (acknowledge_holds h he) e
      (by rw [hx]; rfl) (by simp only; omega)
      (placed (w.page + 1) (framesFrom (s.pool.chainAt i) a (w.stop - (w.page + 1))))
      (by rw [hx]; rfl)
    rw [ht, show placed w.page (w.frame :: framesFrom (s.pool.chainAt i) a
      (w.stop - (w.page + 1))) = ⟨w.page, w.frame, .userReadWrite⟩ :: placed (w.page + 1)
        (framesFrom (s.pool.chainAt i) a (w.stop - (w.page + 1))) from rfl]
    rw [changeSpace_changeSpace] at r
    rw [List.reverse_cons]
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
  obtain ⟨-, r, top, kernel, k, hk, rfl, rfl⟩ := commit_ok h e
  have b := k.range
  have hx := spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) hl
    (written r a.toNat n.toNat top)
  change _ = written r a.toNat n.toNat top (s.spaceAt p.slot.toNat) at hx
  obtain ⟨hs, hch, -⟩ := takes_eq (lt_of_occupied h ho).2 k.free
  change ((charged s p.slot.toNat n.toNat kernel).changeSpace p.slot.toNat
    (written r a.toNat n.toNat top)).pool.chainAt _ = _ at hch
  have hn : (s.pool.stack.take n.toNat).length = n.toNat := by simp [k.free]
  have hi' := (resolve_count (s' := (charged s p.slot.toNat n.toNat kernel).changeSpace
    p.slot.toNat (written r a.toNat n.toNat top)) hk p).trans hi
  have ht : transit (((charged s p.slot.toNat n.toNat kernel).changeSpace p.slot.toNat
      (written r a.toNat n.toNat top)).spaceAt p.slot.toNat)
      (((charged s p.slot.toNat n.toNat kernel).changeSpace p.slot.toNat
        (written r a.toNat n.toNat top)).pool.chainAt p.slot.toNat) =
      s.pool.stack.take n.toNat := by
    have hc := (fits_of_holds h' (resolve_ok h' hi').2.2 (resolve_ok h' hi').2.1).shape.chain
    rw [hch] at hc
    rw [hx, hch]
    refine transit_written hc ?_ hn
    rw [List.head?_take, ite_eq_right (Nat.ne_of_gt b.least), k.first]
  have run := commit_run (n.toNat - 1) h' hi' (w := ⟨r.start, pageOf a.toNat,
    pageOf a.toNat + n.toNat, top⟩) (by rw [hx]; rfl) (by have := b.least; simp only; omega) _ rfl
  rw [ht, changeSpace_changeSpace] at run
  have keep := runs_keep h' run
  have fy := spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) hl fun x =>
    withCursor { written r a.toNat n.toNat top x with
      leaves := (placed (pageOf a.toNat) (s.pool.stack.take n.toNat)).reverse ++
        (written r a.toNat n.toNat top x).leaves } none
  change _ = (fun x => withCursor { written r a.toNat n.toNat top x with
      leaves := (placed (pageOf a.toNat) (s.pool.stack.take n.toNat)).reverse ++
        (written r a.toNat n.toNat top x).leaves } none) (s.spaceAt p.slot.toNat) at fy
  have pages := (fits_of_holds keep.holds (resolve_ok keep.holds ((keep.resolve p).trans hi')).2.2
    (resolve_ok keep.holds ((keep.resolve p).trans hi')).2.1).shape.pages
  rw [fy] at pages
  have rows := (fits_of_holds h hl ho).shape.rows
  have hr : ∀ k, k ∈ (s.spaceAt p.slot.toNat).head.newSlots a.toNat n.toNat ↔
      k ∈ rangeSlots a.toNat n.toNat ∧ k ∉ (s.spaceAt p.slot.toNat).head.slots := fun k => by
    rw [mem_newSlots, mem_rangeSlots b.aligned b.least b.start b.stop]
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
    refine ⟨rfl, hn, rfl, fun l hm => ?_, ?_, fun f hf => ?_, rfl, hs, hch, ?_, rfl, ?_,
      fun k _ => ?_, ?_⟩
    · exact (leafAt_eq_some pages).2 ⟨List.mem_append_left _ (List.mem_reverse.2 hm), rfl⟩
    · refine (List.filter_append ..).trans ?_
      rw [List.filter_eq_nil_iff.2 fun l hm => ?_]
      · rfl
      · have := mem_placed (List.mem_reverse.1 hm)
        rw [hn] at this
        simp [(inRange_iff b.aligned n.toNat l.page).2 this]
    · exact (holds_iff.mp h).2.1.stack f (List.mem_of_mem_take hf)
    · exact change_eq_recounted rows b.mem b.contains (c := (· + n.toNat)) rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, q, -⟩ := count_effect (holds_iff.mp h).1.kernel hk
      exact q
    · show k ∈ _ ++ _ ↔ _
      rw [List.mem_append, hr]
      by_cases hm : k ∈ (s.spaceAt p.slot.toNat).head.slots <;> simp [hm]
    · have (u v : List Nat) (y : Nat) : y + (v.length + if u.isEmpty then 1 else 0) + u.length =
          y + (u ++ v).length + if u = [] then 1 else 0 := by
        cases u <;> simp <;> omega
      exact this _ _ _

/-! ## The run of an `mprotect` -/

/-- The space `y` is `x` with the kind `k` for the leaves of the pages from `q` below `stop`: each
page has the leaf that it had but for this kind, and the leaves of the other pages stay in their
order. -/
structure Rekinded (k : Kind) (q stop : Nat) (x y : Space) : Prop where
  leaf : ∀ u, y.leafAt u =
    if q ≤ u ∧ u < stop then (x.leafAt u).map ({ · with kind := k }) else x.leafAt u
  rest : y.leaves.filter (fun l => !(decide (q ≤ l.page) && decide (l.page < stop))) =
    x.leaves.filter fun l => !(decide (q ≤ l.page) && decide (l.page < stop))

/-- Nothing changes on no page. -/
theorem rekinded_refl (k : Kind) (stop : Nat) (x : Space) : Rekinded k stop stop x x :=
  ⟨fun u => (ite_eq_right (by omega)).symm, rfl⟩

private theorem filter_wider {l l' : List Leaf} (h : q ≤ q')
    (e : l.filter (fun l => !(decide (q' ≤ l.page) && decide (l.page < stop))) =
      l'.filter fun l => !(decide (q' ≤ l.page) && decide (l.page < stop))) :
    l.filter (fun l => !(decide (q ≤ l.page) && decide (l.page < stop))) =
      l'.filter fun l => !(decide (q ≤ l.page) && decide (l.page < stop)) := by
  have (l : List Leaf) : l.filter (fun l => !(decide (q ≤ l.page) && decide (l.page < stop))) =
      (l.filter fun l => !(decide (q' ≤ l.page) && decide (l.page < stop))).filter
        fun l => !(decide (q ≤ l.page) && decide (l.page < stop)) := by
    rw [List.filter_filter]
    refine List.filter_congr fun m _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_true]
    omega
  rw [this l, this l', e]

/-- Pages before the range that have the kind already belong to it. -/
theorem rekinded_skip (h : Rekinded k q' stop x y) (h1 : q ≤ q')
    (h2 : ∀ u, q ≤ u → u < q' → ∀ m, x.leafAt u = some m → m.kind = k) :
    Rekinded k q stop x y := by
  refine ⟨fun u => ?_, filter_wider h1 h.rest⟩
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
  · refine (filter_wider (Nat.le_succ q) h.rest).trans ?_
    show (⟨q, m.frame, k⟩ :: x.leaves.filter _).filter _ = _
    rw [List.filter_cons_of_neg (by simp [hq]), List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_iff_ne,
      decide_eq_false_iff_not]
    omega

/-- The plans of an `mprotect` for the leaves of the pages from `q` below `stop`. -/
def rekinds (k : Kind) (x : Space) (q stop : Nat) : List Plan :=
  (found (·.kind != k) x q stop).flatMap fun l =>
    [.unmap (addressOf l.page), .map (addressOf l.page) l.frame k]

/-- **The run of an `mprotect` from any page whose unmap is in flight**: two plans for that page and
for each later one of another kind. -/
theorem mprotect_run : ∀ (n : Nat) {s : State} {w : Work}, s.Holds → s.resolve p = .ok i →
    (s.spaceAt i).head.cursor = some (.mprotect w k false) → w.stop - w.page ≤ n →
    ∃ l, Rekinded k w.page w.stop (s.spaceAt i) { s.spaceAt i with leaves := l } ∧
      Runs p (s, .plan (.unmap (addressOf w.page))) (rekinds k (s.spaceAt i) w.page w.stop)
        (s.changeSpace i fun x => withCursor { x with leaves := l } none) .done := by
  intro n
  induction n with
  | zero =>
    intro s w h e hc hn
    obtain ⟨-, ho, hl⟩ := resolve_ok h e
    have hs := (fits_of_holds h hl ho).settled
    simp only [Settled, hc] at hs
    obtain ⟨-, ⟨r, -, -, -, -, h2, -⟩, -⟩ := hs
    omega
  | succ n ih =>
    intro s w h e hc hn
    obtain ⟨-, ho, hl⟩ := resolve_ok h e
    have hs := (fits_of_holds h hl ho).settled
    simp only [Settled, hc, InFlight, Bool.false_eq_true, ite_false] at hs
    obtain ⟨-, ⟨r, -, -, -, -, hlt, -⟩, ⟨m, hm, hf⟩, -, -, -, hk⟩ := hs
    have hk := hk trivial m hm
    have hp := (page_of_leafAt hm).2
    -- The two acknowledgements of the page.
    have e1 := acknowledge_mprotect_unmap e hc
    have h1 := acknowledge_holds h e1
    have x1 := spaceAt_self hl fun x => withCursor (x.unmap w.page) (some (.mprotect w k true))
    have e2 := acknowledge_mprotect_map h1 (p := p) (i := i) e (w := w) (k := k) (by rw [x1]; rfl)
    dsimp only at e2
    rw [changeSpace_changeSpace] at e2
    have h2 := acknowledge_holds h1 e2
    have x2 := spaceAt_self hl fun x => withCursor ((withCursor (x.unmap w.page)
      (some (.mprotect w k true))).map ⟨w.page, w.frame, k⟩)
        ((((s.changeSpace i fun x => withCursor (x.unmap w.page)
          (some (.mprotect w k true))).spaceAt i).next (·.kind != k) w.region (w.page + 1)
            w.stop).map (Cursor.mprotect · k false))
    have plans : rekinds k (s.spaceAt i) w.page w.stop = .unmap (addressOf w.page) ::
        .map (addressOf w.page) w.frame k :: rekinds k
          (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩) (w.page + 1) w.stop := by
      rw [rekinds, found_split (Nat.le_refl _) hlt (fun _ _ _ => by omega), hm,
        Option.filter_some, ite_eq_left (bne_iff_ne.2 hk), rekinds]
      rw [found_congr (y := ((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩) fun u hu _ => by
        rw [leafAt_map, leafAt_unmap, ite_eq_right (by simp; omega), ite_eq_right (by omega)]]
      simp [hp, hf]
    have nx := found_next (·.kind != k) (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩)
      w.region (w.page + 1) w.stop
    have en : ((s.changeSpace i fun x => withCursor (x.unmap w.page)
          (some (.mprotect w k true))).spaceAt i).next (·.kind != k) w.region (w.page + 1) w.stop =
        (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩).next (·.kind != k) w.region
          (w.page + 1) w.stop := by
      rw [x1]
      exact next_congr fun u hu _ =>
        ((leafAt_map ..).trans (ite_eq_right (by simp; omega))).symm
    rw [en] at e2 h2 x2
    rw [plans]
    cases o : (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩).next (·.kind != k) w.region
      (w.page + 1) w.stop with
    | none =>
      rw [o] at e2 nx
      refine ⟨(((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩).leaves,
        rekinded_step hm hlt ?_, ?_⟩
      · rw [hf]
        exact rekinded_skip (rekinded_refl k w.stop _) hlt fun u hu hu' m' hm' => by
          have := next_eq_none.1 o u hu hu' m' hm'
          simpa using this
      · rw [rekinds, nx]
        rw [show (s.changeSpace i fun x => withCursor { x with
          leaves := (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩).leaves } none) =
          s.changeSpace i fun x => withCursor ((withCursor (x.unmap w.page)
            (some (.mprotect w k true))).map ⟨w.page, w.frame, k⟩) none from changeSpace_congr rfl]
        exact runs_plan e1 (runs_plan e2 (runs_done _) _) _
    | some w' =>
      rw [o] at e2 h2 x2 nx
      obtain ⟨m', rfl, a1, a2, a3, a4, a5, a6⟩ := nx
      obtain ⟨l, b1, b2⟩ := ih h2 e (by rw [x2]; rfl) (by simp only; omega)
      rw [x2] at b1 b2
      rw [changeSpace_changeSpace] at b2
      refine ⟨l, rekinded_step hm hlt ?_, ?_⟩
      · rw [hf]
        refine rekinded_skip (q' := m'.page) ⟨b1.leaf, b1.rest⟩ a1 fun u hu hu' m hm => ?_
        simpa using a5 u hu hu' m hm
      · refine runs_plan e1 (runs_plan e2 ?_ _) _
        have : rekinds k (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩) (w.page + 1)
            w.stop = rekinds k (((s.spaceAt i).unmap w.page).map ⟨w.page, w.frame, k⟩) m'.page
              w.stop := by
          rw [rekinds, a6, rekinds, found_split (Nat.le_refl _) a2 (fun _ _ _ => by omega), a3,
            Option.filter_some, ite_eq_left a4]
          rfl
        rw [this]
        exact b2

/-! ## The leaves of a range, as the statements list them -/

/-- The leaves of a range of `n` pages, one page after the other. -/
theorem found_all (x : Space) (q n : Nat) :
    ((List.range n).filterMap fun k => x.leafAt (q + k)) = found (fun _ => true) x q (q + n) := by
  rw [found, Nat.add_sub_cancel_left, List.range'_eq_map_range, List.filterMap_map]
  refine filterMap_congr fun k _ => ?_
  simp only [Function.comp_apply]
  cases x.leafAt (q + k) <;> rfl

/-- The leaves of a range that `f` admits are among those of the range. -/
theorem found_filter (f : Leaf → Bool) (x : Space) (q stop : Nat) :
    (found (fun _ => true) x q stop).filter f = found f x q stop := by
  rw [found, found, List.filter_filterMap]
  refine filterMap_congr fun u _ => ?_
  cases x.leafAt u <;> rfl

/-- A leaf of a range is that of a page of the range. -/
theorem mem_found {m : Leaf} : m ∈ found (fun _ => true) x q stop ↔
    (q ≤ m.page ∧ m.page < stop) ∧ x.leafAt m.page = some m := by
  simp only [found, List.mem_filterMap, List.mem_range'_1, Option.filter_eq_some_iff, and_true]
  constructor
  · rintro ⟨u, hu, hm⟩
    obtain rfl := (page_of_leafAt hm).2
    exact ⟨⟨hu.1, by omega⟩, hm⟩
  · rintro ⟨hu, hm⟩
    exact ⟨_, ⟨hu.1, by omega⟩, hm⟩

/-- A range has at most a leaf for each page. -/
theorem length_found (f : Leaf → Bool) (x : Space) (q stop : Nat) :
    (found f x q stop).length ≤ stop - q :=
  Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (List.length_range' ..))

/-- A range whose pages are all mapped has a leaf for each page. -/
theorem length_found_all (h : ∀ u, q ≤ u → u < stop → ∃ m, x.leafAt u = some m) :
    (found (fun _ => true) x q stop).length = stop - q := by
  have aux : ∀ l : List Nat, (∀ u ∈ l, ∃ m, x.leafAt u = some m) →
      (l.filterMap fun u => (x.leafAt u).filter fun _ => true).length = l.length := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons u l ih =>
      intro hl
      obtain ⟨m, hm⟩ := hl u (.head _)
      rw [List.filterMap_cons, hm]
      exact congrArg Nat.succ (ih fun v hv => hl v (.tail _ hv))
  exact (aux _ fun u hu => h u (List.mem_range'_1.1 hu).1
    (by have := List.mem_range'_1.1 hu; omega)).trans (List.length_range' ..)

/-- The leaves outside a range, by the numbers of the pages. -/
theorem outsideRange_eq (x : Space) {a : Nat} (ha : a % Krepi.Spec.PageTables.PAGE_SIZE = 0)
    (n : Nat) : outsideRange x a n = x.leaves.filter fun l =>
      !(decide (pageOf a ≤ l.page) && decide (l.page < pageOf a + n)) := by
  refine List.filter_congr fun l _ => congrArg _ ?_
  rw [Bool.eq_iff_iff, inRange_iff ha, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- The plans of a run that has two for each leaf. -/
theorem length_pairs {α : Type} (l : List Leaf) (a b : Leaf → α) :
    (l.flatMap fun m => [a m, b m]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    omega

/-- The kind that the statements read of a protection is that of the entry. -/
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
  have run : ∃ l, Rekinded (protectionKind b) (pageOf a.toNat) (pageOf a.toNat + n.toNat)
        (s.spaceAt p.slot.toNat) { s.spaceAt p.slot.toNat with leaves := l } ∧
      Runs p (s', st) (rekinds (protectionKind b) (s.spaceAt p.slot.toNat) (pageOf a.toNat)
        (pageOf a.toNat + n.toNat)) (s.changeSpace p.slot.toNat fun x => { x with leaves := l })
          .done := by
    have nx := found_next (·.kind != protectionKind b) (s.spaceAt p.slot.toNat) r.start
      (pageOf a.toNat) (pageOf a.toNat + n.toNat)
    rcases o with ⟨o, rfl, rfl⟩ | ⟨-, w, o, rfl, rfl⟩ <;> rw [o] at nx
    · refine ⟨(s'.spaceAt p.slot.toNat).leaves, rekinded_skip (rekinded_refl _ _ _)
        (Nat.le_add_right ..) fun u hu hu' m' hm' => ?_, ?_⟩
      · simpa using next_eq_none.1 o u hu hu' m' hm'
      · rw [rekinds, nx, changeSpace_self rfl]
        exact runs_done _
    · obtain ⟨m, rfl, a1, a2, a3, a4, a5, a6⟩ := nx
      have hx := spaceAt_self hl (withCursor · (some (.mprotect
        ⟨r.start, m.page, pageOf a.toNat + n.toNat, m.frame⟩ (protectionKind b) false)))
      obtain ⟨l, b1, b2⟩ := mprotect_run _ h' hi (by rw [hx]; rfl) (Nat.le_refl _)
      rw [hx] at b1 b2
      rw [changeSpace_changeSpace] at b2
      refine ⟨l, rekinded_skip (q' := m.page) ⟨b1.leaf, b1.rest⟩ a1
        fun u hu hu' m' hm' => by simpa using a5 u hu hu' m' hm', ?_⟩
      have e1 : rekinds (protectionKind b) (s.spaceAt p.slot.toNat) (pageOf a.toNat)
          (pageOf a.toNat + n.toNat) = rekinds (protectionKind b) (s.spaceAt p.slot.toNat) m.page
            (pageOf a.toNat + n.toNat) := by
        rw [rekinds, a6, rekinds, found_split (Nat.le_refl _) a2 (fun _ _ _ => by omega), a3,
          Option.filter_some, ite_eq_left a4]
        rfl
      have e2 : (s.changeSpace p.slot.toNat fun x => { x with leaves := l }) =
          s.changeSpace p.slot.toNat fun x => withCursor { withCursor x (some (.mprotect
            ⟨r.start, m.page, pageOf a.toNat + n.toNat, m.frame⟩ (protectionKind b) false)) with
              leaves := l } none :=
        changeSpace_congr (withCursor_self (x := { s.spaceAt p.slot.toNat with leaves := l })
          k.idle).symm
      rw [e1, e2]
      exact b2
  obtain ⟨l, b1, b2⟩ := run
  have hx := spaceAt_self hl fun x => { x with leaves := l }
  refine ⟨_, b2 1024 ?_, ?_⟩
  · have := length_found (·.kind != protectionKind b) (s.spaceAt p.slot.toNat) (pageOf a.toNat)
      (pageOf a.toNat + n.toNat)
    have := k.most
    rw [rekinds, length_pairs]
    omega
  · have hf : ((List.range n.toNat).filterMap fun j =>
        (s.spaceAt p.slot.toNat).leafAt (a.toNat / 4096 + j)) = _ :=
      found_all (s.spaceAt p.slot.toNat) (pageOf a.toNat) n.toNat
    unfold protectedAs
    dsimp only
    rw [hx, hf, kindAsked_eq c1 c2, found_filter]
    refine ⟨rfl, (length_found_all hm).trans (Nat.add_sub_cancel_left ..), rfl, fun m hm => ?_, ?_,
      rfl⟩
    · obtain ⟨h1, h2⟩ := mem_found.1 hm
      rw [b1.leaf, ite_eq_left h1, h2]
      rfl
    · rw [outsideRange_eq _ k.aligned, outsideRange_eq _ k.aligned]
      exact b1.rest

end Krepi.Proofs.Vm.RunLemmas
