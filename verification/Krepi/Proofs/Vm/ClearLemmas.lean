module

public import Krepi.Proofs.Vm.RunLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the runs that unmap pages and return their frames

A decommit and a step of a release work alike: for each page, its unmap and the zero plan of its
frame, whose acknowledgement returns the frame. This module proves the two together:

- `Cleared` says what the return of the frames of a list of leaves leaves of a state, whatever the
  cursor; `cleared_trans` puts two such lists together;
- `clear_page`: the two acknowledgements of one page, and what the second gives: the next page of
  the operation, or its end (`Ending`);
- `clear_run`: the run from any page whose unmap is in flight, by an induction on the pages left;
- `decommit_clears`: that of a decommit; `release_clears`: that of a call of `release`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.ClearLemmas

open Krepi.Spec.Vm Krepi.SpecProperties.Vm
open Krepi.Spec.Objects (Kernel ObjectRef)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.RunLemmas
open Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.ReturnLemmas hiding stepOf

variable {s t u : State} {p : ObjectRef} {i v : Nat} {w : Work} {l l' : List Leaf}
  {g : State × Step} {b : Bool}

/-! ## Frames returned -/

/-- What `t` is after the pages of the leaves `l`, of the region of process slot `i` that starts at
`v`, have been unmapped and their frames returned one after the other, from `s`; the cursors are
left out. The rows of `s` are those of `t` with the pages counted again. -/
structure Cleared (s t : State) (i v : Nat) (l : List Leaf) : Prop where
  rows : (s.spaceAt i).head.regions =
    ((t.spaceAt i).head.change v fun r => { r with count := r.count + l.length }).regions
  slots : (t.spaceAt i).head.slots = (s.spaceAt i).head.slots
  leaves : (t.spaceAt i).leaves =
    (s.spaceAt i).leaves.filter fun m => !(l.map (·.page)).contains m.page
  tables : (t.spaceAt i).tables = (s.spaceAt i).tables
  stack : t.pool.stack = (l.map (·.frame)).reverse ++ s.pool.stack
  chain : t.pool.chainAt i = (s.pool.chainAt i).filter fun h => !(l.map (·.frame)).contains h.frame
  length : t.contents.length = s.contents.length
  contents : ∀ f, t.contentAt f = if f ∈ l.map (·.frame) then 0 else s.contentAt f
  use : committedUse t i + l.length = committedUse s i

/-- Nothing is returned. -/
theorem cleared_refl (s : State) (i v : Nat) : Cleared s s i v [] where
  rows := by simp [Regions.change]
  slots := rfl
  leaves := (List.filter_eq_self.2 fun _ _ => rfl).symm
  tables := rfl
  stack := rfl
  chain := (List.filter_eq_self.2 fun _ _ => rfl).symm
  length := rfl
  contents _ := (ite_eq_right List.not_mem_nil).symm
  use := rfl

/-- The frames of two lists returned one after the other. -/
theorem cleared_trans (h : Cleared s t i v l) (h' : Cleared t u i v l') :
    Cleared s u i v (l ++ l') where
  rows := by
    rw [h.rows]
    simp only [Regions.change, h'.rows, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    by_cases e : r.start = v
    · simp only [Function.comp_apply, e, ite_true, List.length_append]
      congr 1
      omega
    · simp only [Function.comp_apply, e, ite_false]
  slots := h'.slots.trans h.slots
  leaves := by
    rw [h'.leaves, h.leaves, List.filter_filter]
    refine List.filter_congr fun m _ => ?_
    rw [List.map_append, List.contains_append, Bool.not_or, Bool.and_comm]
  tables := h'.tables.trans h.tables
  stack := by rw [h'.stack, h.stack, List.map_append, List.reverse_append, List.append_assoc]
  chain := by
    rw [h'.chain, h.chain, List.filter_filter]
    refine List.filter_congr fun m _ => ?_
    rw [List.map_append, List.contains_append, Bool.not_or, Bool.and_comm]
  length := h'.length.trans h.length
  contents f := by
    rw [h'.contents, h.contents, List.map_append]
    by_cases a : f ∈ l.map (·.frame) <;> by_cases b : f ∈ l'.map (·.frame) <;>
      simp only [List.mem_append, a, b, or_self, or_true, true_or, ite_true, ite_false]
  use := by
    have := h.use
    have := h'.use
    rw [List.length_append]
    omega

/-- A cursor before or after the returns changes nothing of what they leave. -/
theorem cleared_cursor (hl : i < s.spaces.length) (hl' : i < t.spaces.length)
    {o o' : Option Cursor} (h : Cleared s t i v l) :
    Cleared (s.changeSpace i (withCursor · o)) (t.changeSpace i (withCursor · o')) i v l := by
  have h1 := spaceAt_self hl (withCursor · o)
  have h2 := spaceAt_self hl' (withCursor · o')
  exact ⟨by rw [h1, h2]; exact h.rows, by rw [h1, h2]; exact h.slots,
    by rw [h1, h2]; exact h.leaves, by rw [h1, h2]; exact h.tables, h.stack, h.chain, h.length,
    h.contents, h.use⟩

/-- What is returned from a state with a new cursor is returned from the state. -/
theorem cleared_start (hl : i < s.spaces.length) (hl' : i < t.spaces.length) {o : Option Cursor}
    (h : Cleared (s.changeSpace i (withCursor · o)) t i v l) : Cleared s t i v l := by
  have := cleared_cursor (o := (s.spaceAt i).head.cursor) (o' := (t.spaceAt i).head.cursor)
    ((List.length_modify ..).symm ▸ hl) hl' h
  rw [changeSpace_changeSpace, changeSpace_self rfl, changeSpace_self rfl] at this
  exact this

/-- The leaf of a page of which no frame was returned. -/
theorem leafAt_cleared (h : Cleared s t i v l) {a : Nat} (ha : a ∉ l.map (·.page)) :
    (t.spaceAt i).leafAt a = (s.spaceAt i).leafAt a := by
  rw [Space.leafAt, Space.leafAt, h.leaves, List.find?_filter]
  congr 1
  funext m
  by_cases e : m.page = a
  · subst e; simp [ha]
  · simp [e]

/-! ## One page -/

/-- The cursor of a decommit or of a step of a release. -/
def clearing (b : Bool) (w : Work) (zeroing : Bool) : Cursor :=
  match b with
  | false => .decommit w zeroing
  | true => .release w zeroing

/-- What the last acknowledgement gives, for the state `t` after the return of the last frame: the
result of a decommit; or the end of a step of a release, for the row of the region, whose count is
that of the pages left mapped. -/
def Ending (b : Bool) (t : State) (i v : Nat) (g : State × Step) : Prop :=
  match b with
  | false => g = (t.changeSpace i (withCursor · none), .done)
  | true => Rows (t.spaceAt i).head.regions ∧ ∃ r ∈ (t.spaceAt i).head.regions, r.start = v ∧
      r.count = (t.spaceAt i).mappedIn r ∧
      g = (t.changeSpace i (ended r), if r.pages ≤ r.progress ∨ r.count = 0 then .done else .again)

/-- An end has no plan. -/
theorem runs_ending (h : Ending b t i v g) : Runs p g [] g.1 g.2 := by
  cases b with
  | false => rw [show g = _ from h]; exact runs_done _
  | true =>
    obtain ⟨-, r, -, -, -, rfl⟩ := h
    dsimp only
    split
    · exact runs_done _
    · exact runs_again _

/-- **The two acknowledgements of a page**: its frame is returned, and the operation goes on with
the unmap of the next page or ends. -/
theorem clear_page (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (clearing b w false)) :
    ∃ m t s₁ g, (s.spaceAt i).leafAt w.page = some m ∧ w.page < w.stop ∧
      i < t.spaces.length ∧ Cleared s t i w.region [m] ∧
      s.acknowledge p = .ok (s₁, .plan (.zero m.frame)) ∧ s₁.Holds ∧ s₁.acknowledge p = .ok g ∧
      match (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
      | none => Ending b t i w.region g
      | some w' => g = (t.changeSpace i (withCursor · (some (clearing b w' false))),
          .plan (.unmap (addressOf w'.page))) := by
  obtain ⟨hi, ho, hl⟩ := resolve_ok h e
  have fits := fits_of_holds h hl ho
  -- The page in flight.
  obtain ⟨hr, m, hm, hf, hlt⟩ : (s.spaceAt i).reset = false ∧ ∃ m,
      (s.spaceAt i).leafAt w.page = some m ∧ m.frame = w.frame ∧ w.page < w.stop := by
    have hs := fits.settled
    cases b with
    | false =>
      simp only [Settled, hc, clearing, InFlight, Bool.false_eq_true, ite_false] at hs
      obtain ⟨hr, ⟨r, -, -, -, -, h2, -⟩, ⟨m, hm, hf⟩, -⟩ := hs
      exact ⟨hr, m, hm, hf, h2⟩
    | true =>
      simp only [Settled, hc, clearing, InFlight, Bool.false_eq_true, ite_false] at hs
      obtain ⟨hr, ⟨r, -, -, -, -, h2, -⟩, ⟨m, hm, hf⟩⟩ := hs
      exact ⟨hr, m, hm, hf, h2⟩
  have hp := (page_of_leafAt hm).2
  -- Its unmap, which leaves the state `s₁`.
  have e1 : s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.unmap w.page) (some (clearing b w true)), .plan (.zero w.frame)) := by
    cases b with
    | false => exact acknowledge_decommit_unmap e hc
    | true => exact acknowledge_release_unmap e hc
  have x1 := spaceAt_self hl fun x => withCursor (x.unmap w.page) (some (clearing b w true))
  have e' : (s.changeSpace i fun x =>
    withCursor (x.unmap w.page) (some (clearing b w true))).resolve p = .ok i := e
  have k1 : (s.changeSpace i fun x => withCursor (x.unmap w.page)
    (some (clearing b w true))).kernel = s.kernel := rfl
  have p1 : (s.changeSpace i fun x => withCursor (x.unmap w.page)
    (some (clearing b w true))).pool = s.pool := rfl
  have c1 : (s.changeSpace i fun x => withCursor (x.unmap w.page)
    (some (clearing b w true))).contents = s.contents := rfl
  generalize (s.changeSpace i fun x => withCursor (x.unmap w.page)
    (some (clearing b w true))) = s₁ at e1 x1 e' k1 p1 c1
  have h1 := acknowledge_holds h e1
  obtain ⟨-, ho1, hl1⟩ := resolve_ok h1 e'
  have f1 := fits_of_holds h1 hl1 ho1
  have r1 : (s₁.spaceAt i).reset = false := by rw [x1]; exact hr
  have hc1 : (s₁.spaceAt i).head.cursor = some (clearing b w true) := by rw [x1]; rfl
  have ht : transit (s₁.spaceAt i) (s₁.pool.chainAt i) = [w.frame] := by
    rw [x1]; cases b <;> rfl
  have hv : (s₁.spaceAt i).head.cursor.bind (·.region) = some w.region := by
    rw [x1]; cases b <;> rfl
  have hn : (s₁.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop =
      (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop := by
    rw [x1]
    exact next_congr fun u hu _ => (leafAt_unmap ..).trans (ite_eq_right (by omega))
  -- What the return leaves.
  have cleared {kernel : Kernel}
      (hk : s₁.kernel.count p .committedPages 1 .credit false = .ok kernel) :
      Cleared s ((returned s₁ i w.frame kernel).changeSpace i (lowered w.region)) i w.region
        [m] := by
    have hx := spaceAt_self (s := returned s₁ i w.frame kernel) hl1 (lowered w.region)
    change _ = lowered w.region (s₁.spaceAt i) at hx
    rw [x1] at hx
    have counts : ∀ r ∈ (s.spaceAt i).head.regions, r.start = w.region → 1 ≤ r.count := by
      intro r hm e
      have := f1.counts r1 r (by rw [x1]; exact hm)
      unfold transitOf at this
      rw [hv, ht, e, ite_eq_left rfl, List.length_singleton] at this
      omega
    refine ⟨?_, by rw [hx]; rfl, ?_, by rw [hx]; rfl, by rw [← hf, ← p1]; rfl, ?_,
      (List.length_set ..).trans (congrArg _ c1), fun f => ?_, ?_⟩
    · rw [hx]
      refine Eq.symm ?_
      simp only [lowered, Regions.change, withCursor, Space.unmap, List.map_map,
        List.length_singleton]
      refine (List.map_congr_left (g := id) fun r hm => ?_).trans (List.map_id _)
      by_cases e : r.start = w.region
      · have := counts r hm e
        simp only [Function.comp_apply, e, ite_true, id_eq]
        rw [Nat.sub_add_cancel this, ← e]
      · simp only [Function.comp_apply, e, ite_false, id_eq]
    · rw [hx, ← hp]
      exact List.filter_congr fun a _ => by
        simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
          Bool.or_false]; rfl
    · refine (chainAt_returned s₁ i w.frame kernel).trans ?_
      rw [← hf, p1]
      exact List.filter_congr fun a _ => by
        simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
          Bool.or_false]; rfl
    · refine (contentAt_returned s₁ i w.frame f kernel).trans ?_
      simp only [List.map_cons, List.map_nil, List.mem_singleton, hf, State.contentAt, c1]
    · obtain ⟨-, -, -, -, -, -, -, -, -, q, -⟩ := count_effect (holds_iff.mp h1).1.kernel hk
      rw [k1, ← hi] at q
      exact q
  cases b with
  | false =>
    obtain ⟨-, kernel, hk, e2⟩ := acknowledge_decommit_zero h1 e' hc1
    refine ⟨m, _, s₁, _, hm, hlt, ?_, cleared hk, hf ▸ e1, h1, e2, ?_⟩
    · exact (List.length_modify ..).symm ▸ hl1
    · rw [hn]
      cases (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop <;>
        exact Eq.trans (by rfl) (congrArg (·, _) (changeSpace_changeSpace ..).symm)
  | true =>
    obtain ⟨-, kernel, hk, r, hm1, er, -, -, e2⟩ := acknowledge_release_zero h1 e' hc1
    refine ⟨m, _, s₁, _, hm, hlt, ?_, cleared hk, hf ▸ e1, h1, e2, ?_⟩
    · exact (List.length_modify ..).symm ▸ hl1
    · rw [hn]
      cases (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
      | some w' => exact Eq.trans (by rfl) (congrArg (·, _) (changeSpace_changeSpace ..).symm)
      | none =>
        have hs := f1.settled
        simp only [Settled, hc1, clearing, InFlight, ite_true] at hs
        have q := quiet_return f1 r1 ht hv hs.2.2.2.2
        have hx := spaceAt_self (s := returned s₁ i w.frame kernel) hl1 (lowered w.region)
        change _ = lowered w.region (s₁.spaceAt i) at hx
        have hr' : { r with count := r.count - 1 } ∈
            (lowered w.region (s₁.spaceAt i)).head.regions :=
          mem_change.2 ⟨r, hm1, ite_eq_left er⟩
        refine ⟨by rw [hx]; exact q.shape.rows, { r with count := r.count - 1 },
          by rw [hx]; exact hr', er, by rw [hx]; exact q.counts r1 _ hr', ?_⟩
        exact Eq.trans (by rfl) (congrArg (·, _) (changeSpace_changeSpace ..).symm)

/-- The plans of the leaves `l`: for each its unmap and the zero plan of its frame. -/
def clears (l : List Leaf) : List Plan :=
  l.flatMap fun m => [.unmap (addressOf m.page), .zero m.frame]

/-- **The run of a decommit or of a step of a release from any page whose unmap is in flight**: the
pages of the range that are mapped, one after the other, and then the end. -/
theorem clear_run : ∀ (n : Nat) {s : State} {w : Work}, s.Holds → s.resolve p = .ok i →
    (s.spaceAt i).head.cursor = some (clearing b w false) → w.stop - w.page ≤ n →
    ∃ t g, i < t.spaces.length ∧
      Cleared s t i w.region (found (fun _ => true) (s.spaceAt i) w.page w.stop) ∧
      Ending b t i w.region g ∧ Runs p (s, .plan (.unmap (addressOf w.page)))
        (clears (found (fun _ => true) (s.spaceAt i) w.page w.stop)) g.1 g.2 := by
  intro n
  induction n with
  | zero =>
    intro s w h e hc hn
    obtain ⟨m, t, s₁, g, -, hlt, -⟩ := clear_page h e hc
    omega
  | succ n ih =>
    intro s w h e hc hn
    obtain ⟨m, t, s₁, ⟨s₂, st⟩, hm, hlt, hl, c, e1, h1, e2, next⟩ := clear_page h e hc
    have hp := (page_of_leafAt hm).2
    have nx := found_next (fun _ => true) (s.spaceAt i) w.region (w.page + 1) w.stop
    have split : found (fun _ => true) (s.spaceAt i) w.page w.stop =
        m :: found (fun _ => true) (s.spaceAt i) (w.page + 1) w.stop := by
      rw [found_split (Nat.le_refl _) hlt (fun _ _ _ => by omega), hm]; rfl
    rw [split]
    have run {l : List Leaf} {g : State × Step} (r : Runs p (s₂, st) (clears l) g.1 g.2) :
        Runs p (s, .plan (.unmap (addressOf w.page))) (clears (m :: l)) g.1 g.2 := by
      rw [← hp]
      exact runs_plan e1 (runs_plan e2 r _) _
    cases o : (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
    | none =>
      rw [o] at next nx
      rw [nx]
      exact ⟨t, _, hl, c, next, run (runs_ending next)⟩
    | some w' =>
      rw [o] at next nx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj next
      obtain ⟨m', rfl, a1, a2, a3, -, -, a6⟩ := nx
      have hx := spaceAt_self hl (withCursor · (some (clearing b
        ⟨w.region, m'.page, w.stop, m'.frame⟩ false)))
      have k1 := acknowledge_keeps h e1
      have k2 := acknowledge_keeps h1 e2
      obtain ⟨t', g, hl', c', d, r⟩ := ih k2.holds
        (((k2.resolve p).trans (k1.resolve p)).trans e) (by rw [hx]; rfl) (by simp only; omega)
      have same : found (fun _ => true) (s.spaceAt i) (w.page + 1) w.stop =
          found (fun _ => true) ((t.changeSpace i (withCursor · (some (clearing b
            ⟨w.region, m'.page, w.stop, m'.frame⟩ false)))).spaceAt i) m'.page w.stop := by
        rw [hx, a6]
        have := found_split (f := fun _ => true) (x := s.spaceAt i) (Nat.le_refl _) a2
          (fun _ _ _ => by omega)
        rw [a3] at this
        refine this.symm.trans (found_congr fun u hu _ => ?_)
        exact (leafAt_cleared c (by simp [hp]; omega)).symm
      rw [same]
      refine ⟨t', g, hl', cleared_trans c ?_, d, run r⟩
      exact cleared_start hl hl' c'

/-! ## A decommit -/

/-- A mapped page is one of those that a range lists exactly when it lies in the range. -/
theorem mem_pages {x : Space} (h : (x.leaves.map (·.page)).Nodup) {m : Leaf} (hm : m ∈ x.leaves)
    (q stop : Nat) : m.page ∈ (found (fun _ => true) x q stop).map (·.page) ↔
      q ≤ m.page ∧ m.page < stop := by
  rw [List.mem_map]
  constructor
  · rintro ⟨m', hm', e⟩
    exact e ▸ (mem_found.1 hm').1
  · exact fun e => ⟨m, mem_found.2 ⟨e, (leafAt_eq_some h).2 ⟨hm, rfl⟩⟩, rfl⟩

/-- The leaves left after the returns of a range. -/
theorem leaves_left {x : Space} (h : (x.leaves.map (·.page)).Nodup) (q stop : Nat) :
    (x.leaves.filter fun m => !((found (fun _ => true) x q stop).map (·.page)).contains m.page) =
      x.leaves.filter fun m => !(decide (q ≤ m.page) && decide (m.page < stop)) := by
  refine List.filter_congr fun m hm => congrArg _ ?_
  rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_pages h hm, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]

/-- The bytes of the frames after the returns, as the statements list them. -/
theorem contents_left (h : Cleared s t i v l) : t.contents = s.contents.zipIdx.map
    fun (n, f) => if (l.map (·.frame)).contains f then 0 else n := by
  refine List.ext_getElem (by simp [h.length]) fun f h1 h2 => ?_
  have := h.contents f
  simp only [State.contentAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (h.length ▸ h1), Option.getD_some] at this
  rw [this, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  simp only [List.contains_iff_mem]

/-- The part of `RangesChangeAsAsked` on a decommit. -/
theorem decommit_clears {a n : UInt64} (h : s.Holds) (hp : s.Running p)
    (e : s.decommit p a n false = .ok g) :
    ∃ r ∈ runOf p MOST_PLANS g, decommittedAs s p.slot.toNat a.toNat n.toNat r := by
  obtain ⟨s', st⟩ := g
  have h' := decommit_holds h hp e
  obtain ⟨-, i, hi, -⟩ := decommit_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨-, r, m, k, hm, -, -, rfl, rfl⟩ := decommit_ok h e
  have hx := spaceAt_self hl (withCursor · (some (.decommit
    ⟨r.start, pageOf a.toNat, pageOf a.toNat + n.toNat, m.frame⟩ false)))
  obtain ⟨t, g, hl', c, d, run⟩ := clear_run (b := false) _ h' hi (by rw [hx]; rfl) (Nat.le_refl _)
  have c := cleared_start hl hl' c
  rw [hx] at c run
  change g = _ at d
  subst d
  change Cleared s t p.slot.toNat r.start (found (fun _ => true) (s.spaceAt p.slot.toNat)
    (pageOf a.toNat) (pageOf a.toNat + n.toNat)) at c
  have fits := fits_of_holds h hl ho
  have hn := (length_found_all hm).trans (Nat.add_sub_cancel_left ..)
  have hy := spaceAt_self hl' (withCursor · none)
  have keep := runs_keep h' run
  have hi' := (keep.resolve p).trans hi
  have rows := (fits_of_holds keep.holds (resolve_ok keep.holds hi').2.2
    (resolve_ok keep.holds hi').2.1).shape.rows
  refine ⟨_, run 1024 ?_, ?_⟩
  · rw [clears, length_pairs]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 (length_found ..)) ?_
    have := k.most
    dsimp only
    omega
  · have hf : ((List.range n.toNat).filterMap fun j =>
        (s.spaceAt p.slot.toNat).leafAt (a.toNat / 4096 + j)) = _ :=
      found_all (s.spaceAt p.slot.toNat) (pageOf a.toNat) n.toNat
    dsimp only at rows
    unfold decommittedAs
    dsimp only
    rw [hy] at rows ⊢
    rw [hf]
    have c1 := c.rows
    have c2 := c.use
    rw [hn] at c1 c2
    refine ⟨rfl, hn, rfl, ?_, c.stack, c.chain,
      show t.contents = _ from contents_left c, ?_, rfl, c2, c.slots, c.tables⟩
    · rw [outsideRange_eq _ k.aligned, ← leaves_left fits.shape.pages]
      exact c.leaves
    · have hm := k.mem
      rw [c1] at hm
      obtain ⟨q, hq, e⟩ := mem_change.1 hm
      have e1 : q.start = r.start := by rw [← e]; split <;> rfl
      have e2 : q.pages = r.pages := by rw [← e]; split <;> rfl
      rw [c1, ← e1]
      exact change_eq_recounted rows hq ((contains_congr e1 e2 _).trans k.contains)
        (c := (· + n.toNat)) rfl

/-- **Proves `RangesChangeAsAsked`.** -/
theorem ranges_change_as_asked : RangesChangeAsAsked :=
  fun _ _ _ _ _ h hp => ⟨decommit_clears h hp, fun _ => mprotect_changes h hp⟩

/-! ## A step of a release -/

/-- **The run of a call of `release`** for the region `r`: the pages after its progress, at most 64,
and then the end of the step. -/
theorem release_clears {a : UInt64} {r : Region} (h : s.Holds) (hp : s.Running p)
    (hc : (s.spaceAt p.slot.toNat).head.cursor = none)
    (hr : r ∈ (s.spaceAt p.slot.toNat).head.regions) (ha : r.start = a.toNat) :
    ∃ given t g, s.release p a false = .ok given ∧
      (∀ q ∈ (given.1.spaceAt p.slot.toNat).head.regions, q.start = r.start → q = begun r) ∧
      p.slot.toNat < t.spaces.length ∧
      Cleared (s.changeSpace p.slot.toNat (marked r)) t p.slot.toNat r.start
        (found (fun _ => true) (s.spaceAt p.slot.toNat) (pageOf r.start + r.progress)
          (pageOf r.start + (begun r).progress)) ∧
      Ending true t p.slot.toNat r.start g ∧
      Runs p given (clears (found (fun _ => true) (s.spaceAt p.slot.toNat)
        (pageOf r.start + r.progress) (pageOf r.start + (begun r).progress))) g.1 g.2 ∧
      Keeps p s g.1 := by
  obtain ⟨⟨s', st⟩, e⟩ := release_total h hp.1 hc hr ha
  have h' := release_holds h hp e
  obtain ⟨-, i, hi, -⟩ := release_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨-, r', k, o⟩ := release_ok h e
  have fits := fits_of_holds h hl ho
  obtain rfl := eq_of_start fits.shape.rows hr k.mem (ha.trans k.start.symm)
  have q := quiet_marked (idle_quiet h ho hc).1 hr
  have hm := spaceAt_self hl (marked r)
  have one : ∀ q ∈ (marked r (s.spaceAt p.slot.toNat)).head.regions, q.start = r.start →
      q = begun r := by
    intro g hg e
    exact eq_of_start q.shape.rows hg (mem_marked hr) e
  have nx := found_next (fun _ => true) (s.spaceAt p.slot.toNat) r.start
    (pageOf r.start + r.progress) (pageOf r.start + (begun r).progress)
  have hs := spaceAt_self hl
  rcases o with ⟨o, rfl, rfl⟩ | ⟨w, o, rfl, rfl⟩ <;> rw [o] at nx
  · have d : Ending true (s.changeSpace p.slot.toNat (marked r)) p.slot.toNat r.start
        (s.changeSpace p.slot.toNat (fun x => ended (begun r) (marked r x)),
          if r.pages ≤ (begun r).progress ∨ r.count = 0 then .done else .again) := by
      refine ⟨by rw [hm]; exact q.shape.rows, begun r, by rw [hm]; exact mem_marked hr, rfl,
        by rw [hm]; exact q.counts hp.2 _ (mem_marked hr), ?_⟩
      exact congrArg (·, _) (changeSpace_changeSpace ..).symm
    rw [nx]
    refine ⟨_, _, _, e, ?_, (List.length_modify ..).symm ▸ hl, cleared_refl .., d, runs_ending d,
      h', fun _ => rfl, ?_⟩
    · intro g hg e'
      rw [show (s.changeSpace p.slot.toNat _).spaceAt _ = _ from hs _,
        (ended_eq _ _).2.2.2.2.2.2.2] at hg
      split at hg
      · exact one g (List.mem_filter.1 hg).1 e'
      · exact one g hg e'
    · rw [show (s.changeSpace p.slot.toNat _).spaceAt _ = _ from hs _]
      exact ⟨(ended_eq _ _).2.2.2.2.1, (ended_eq _ _).2.2.2.2.2.1, (ended_eq _ _).2.2.2.2.2.2.1⟩
  · obtain ⟨m, rfl, a1, a2, a3, -, -, a6⟩ := nx
    have hx := hs fun x => withCursor (marked r x) (some (.release
      ⟨r.start, m.page, pageOf r.start + (begun r).progress, m.frame⟩ false))
    obtain ⟨t, g, hl', c, d, run⟩ := clear_run (b := true) _ h' hi (by rw [hx]; rfl)
      (Nat.le_refl _)
    rw [hx] at c run
    have same : found (fun _ => true) (s.spaceAt p.slot.toNat) (pageOf r.start + r.progress)
        (pageOf r.start + (begun r).progress) = found (fun _ => true) (withCursor (marked r
          (s.spaceAt p.slot.toNat)) (some (.release ⟨r.start, m.page,
            pageOf r.start + (begun r).progress, m.frame⟩ false))) m.page
              (pageOf r.start + (begun r).progress) := by
      rw [a6]
      have := found_split (f := fun _ => true) (x := s.spaceAt p.slot.toNat) (Nat.le_refl _) a2
        (fun _ _ _ => by omega)
      rw [a3] at this
      exact this.symm
    have keep := runs_keep h' run
    rw [same]
    refine ⟨_, t, g, e, ?_, hl', ?_, d, run, keep.holds, keep.resolve, ?_⟩
    · intro g hg e'
      rw [show (s.changeSpace p.slot.toNat _).spaceAt _ = _ from hx] at hg
      exact one g hg e'
    · refine cleared_start (o := some (.release ⟨r.start, m.page,
        pageOf r.start + (begun r).progress, m.frame⟩ false))
          ((List.length_modify ..).symm ▸ hl) hl' ?_
      rw [changeSpace_changeSpace]
      exact c
    · have := keep.space
      rw [hx] at this
      exact this

end Krepi.Proofs.Vm.ClearLemmas
