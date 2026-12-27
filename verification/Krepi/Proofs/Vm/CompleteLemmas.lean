module

public import Krepi.Proofs.Vm.ClearLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the long operations complete

- `release_call`: a call of `release`, its run and the state after it, as `releasedAs` states them,
  with the usage; `release_completes`: the release of a region within the calls of its pages, by an
  induction on the calls over the state after each `Again`;
- `revoke_run`: the run of a step of a revocation from any of its zero plans, by an induction on the
  frames that it may still take; `revoke_call`: that of a call of `revoke_step`;
  `revoke_completes`: the revocation of a process within the calls of its chain;
- `long_operations_complete`: the property `LongOperationsComplete`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.CompleteLemmas

open Krepi.Spec.Vm Krepi.SpecProperties.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas Krepi.Proofs.Vm.ClearLemmas
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.PoolLemmas
open Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.RunLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.ReturnLemmas hiding stepOf

variable {s : State} {p : ObjectRef} {i : Nat} {r : Region} {a : UInt64}

/-! ## The rows and the leaves of a step of a release -/

/-- The rows without that of the region at `v`. -/
private theorem rows_drop (v : Nat) (l : List Region) :
    (l.flatMap fun q => if q.start = v then [] else [q]) = l.filter (·.start != v) := by
  induction l with
  | nil => rfl
  | cons q l ih => by_cases e : q.start = v <;> simp [e, ih]

/-- The rows with the row `r` for the region at `v`. -/
private theorem rows_put (v : Nat) (r : Region) (l : List Region) :
    (l.flatMap fun q => if q.start = v then [r] else [q]) =
      l.map fun q => if q.start = v then r else q := by
  induction l with
  | nil => rfl
  | cons q l ih => by_cases e : q.start = v <;> simp [e, ih]

/-- The other rows stay with a new row for the region at `v`. -/
private theorem filter_put {v : Nat} {r : Region} (hr : r.start = v) (l : List Region) :
    (l.map fun q => if q.start = v then r else q).filter (·.start != v) =
      l.filter (·.start != v) := by
  induction l with
  | nil => rfl
  | cons q l ih => by_cases e : q.start = v <;> simp [e, hr, ih]

/-- The leaves of the pages of a step of a release, as `releasedAs` lists them. -/
private theorem found_from (x : Space) (q : Nat) {m n : Nat} (h : m ≤ n) :
    ((List.range n).filterMap fun k => if k < m then none else x.leafAt (q + k)) =
      found (fun _ => true) x (q + m) (q + n) := by
  have e : List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
    rw [← List.range_add, show m + (n - m) = n by omega]
  rw [e, List.filterMap_append, List.filterMap_eq_nil_iff.2 fun k hk =>
    ite_eq_left (List.mem_range.1 hk), List.nil_append, List.filterMap_map,
    show q + n = q + m + (n - m) by omega, ← found_all]
  congr 1
  funext k
  exact (ite_eq_right (Nat.not_lt.2 (Nat.le_add_right m k))).trans (by rw [Nat.add_assoc])

/-- What a call of `release` for the region `r` leaves: its run is that of `releasedAs`, and the
usage falls by the pages that have left the count of the region. -/
theorem release_call (h : s.Holds) (hp : s.Running p)
    (hc : (s.spaceAt p.slot.toNat).head.cursor = none)
    (hr : r ∈ (s.spaceAt p.slot.toNat).head.regions) (ha : r.start = a.toNat) :
    ∃ given u, s.release p a false = .ok given ∧
      (∀ q ∈ (given.1.spaceAt p.slot.toNat).head.regions, q.start = r.start →
        q.phase = .pending (min r.pages (r.progress + 64))) ∧
      runOf p MOST_PLANS given = some u ∧ releasedAs s p.slot.toNat r r.progress u ∧
      Keeps p s u.state ∧ (u.state.spaceAt p.slot.toNat).head.cursor = none ∧
      committedUse u.state p.slot.toNat + r.count = committedUse s p.slot.toNat +
        (outsideRange (s.spaceAt p.slot.toNat) r.start (min r.pages (r.progress + 64))).countP
          fun l => inRange r.start r.pages l.page := by
  obtain ⟨given, t, g, e, hph, hl', c, d, run, keep⟩ := release_clears h hp hc hr ha
  obtain ⟨rows, r', hr', e1, e2, rfl⟩ := d
  obtain ⟨i, hi⟩ : ∃ i, s.resolve p = .ok i := by
    cases e : s.resolve p with
    | ok i => exact ⟨i, rfl⟩
    | error => have := hp.1; rw [e] at this; cases this
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  have fits := fits_of_holds h hl ho
  obtain ⟨q, sw⟩ := idle_quiet h ho hc
  have shape := fits.shape.rows.shape r hr
  have hm := spaceAt_self hl (marked r)
  have hy := spaceAt_self hl' (ended r')
  have upto : (begun r).progress = min r.pages (r.progress + 64) := rfl
  rw [upto] at c run
  generalize hu : min r.pages (r.progress + 64) = n at *
  generalize hL : found (fun _ => true) (s.spaceAt p.slot.toNat) (pageOf r.start + r.progress)
    (pageOf r.start + n) = l at *
  have c1 := c.rows
  have c2 := c.leaves
  rw [hm] at c1 c2
  -- The row of the region.
  have row : begun r = { r' with count := r'.count + l.length } := by
    have := mem_marked hr
    rw [c1] at this
    obtain ⟨g, hg, e⟩ := mem_change.1 this
    have eg : g.start = r.start := by
      have := congrArg Region.start e
      revert this
      split <;> exact id
    rw [ite_eq_left eg, eq_of_start rows hg hr' (eg.trans e1.symm)] at e
    exact e.symm
  have b1 : r'.pages = r.pages := (congrArg Region.pages row).symm
  have b2 : r'.phase = .pending n := (congrArg Region.phase row).symm.trans (congrArg _ hu)
  have b3 : r'.count + l.length = r.count := (congrArg Region.count row).symm
  have b4 : r'.progress = n := by rw [Region.progress, b2]
  have hr2 : r' = { r with count := r'.count, phase := .pending n } := by
    rw [← b2, ← e1, ← b1]
  -- The other rows.
  have reg : (t.spaceAt p.slot.toNat).head.regions =
      (s.spaceAt p.slot.toNat).head.regions.map fun q => if q.start = r.start then r' else q := by
    have k := congrArg (List.map fun q : Region => if q.start = r.start then r' else q) c1
    simp only [marked, Regions.change, List.map_map] at k
    refine Eq.trans (Eq.trans ?_ k.symm) ?_
    · refine Eq.symm ((List.map_congr_left (g := id) fun q hq => ?_).trans (List.map_id _))
      by_cases e : q.start = r.start
      · simp only [Function.comp_apply, e, ite_true, id_eq]
        exact eq_of_start rows hr' hq (e1.trans e.symm)
      · simp only [Function.comp_apply, e, ite_false, id_eq]
    · refine List.map_congr_left fun q _ => ?_
      by_cases e : q.start = r.start
      · simp only [Function.comp_apply, e, ite_true, show (begun r).start = r.start from rfl]
      · simp only [Function.comp_apply, e, ite_false]
  -- The leaves.
  have left : (t.spaceAt p.slot.toNat).leaves =
      outsideRange (s.spaceAt p.slot.toNat) r.start n := by
    rw [outsideRange_eq _ shape.1, c2, ← hL]
    refine (leaves_left fits.shape.pages _ _).trans (List.filter_congr fun m hm => ?_)
    have := sw hp.2 r hr m hm
    rw [contains_page shape.1] at this
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have count : r'.count = (outsideRange (s.spaceAt p.slot.toNat) r.start n).countP
      fun l => inRange r.start r.pages l.page := by
    rw [e2, ← left]
    exact congrArg (List.countP · _) (funext fun l => contains_congr e1 b1 _)
  have use : committedUse t p.slot.toNat + l.length = committedUse s p.slot.toNat := c.use
  have hend := ended_eq r' (t.spaceAt p.slot.toNat)
  refine ⟨given, _, e, fun q hq e => ?_, run 1024 ?_, ?_, keep, ?_, ?_⟩
  · rw [hph q hq e]; exact congrArg _ hu
  · rw [clears, length_pairs, ← hL]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 (length_found ..)) ?_
    omega
  · have hs : ((List.range n).filterMap fun k => if k < r.progress then none else
        (s.spaceAt p.slot.toNat).leafAt (r.start / 4096 + k)) = _ :=
      found_from (s.spaceAt p.slot.toNat) (pageOf r.start) (by omega)
    unfold releasedAs
    dsimp only
    rw [hy, hu, hs, hL, ← count]
    refine ⟨rfl, hend.2.2.1.trans left, ?_⟩
    rw [hend.2.2.2.2.2.2.2, reg, rows_drop, rows_put, e1, filter_put e1, b1, b4, ← hr2]
    have cond : (r.pages ≤ n ∨ r'.count = 0) ↔ (n = r.pages ∨ r'.count = 0) := by omega
    simp only [cond]
    split <;> exact ⟨rfl, rfl⟩
  · show ((t.changeSpace _ (ended r')).spaceAt _).head.cursor = none
    rw [hy]; exact hend.1
  · show committedUse t _ + _ = _
    rw [← count]
    omega

/-! ## The release of a region -/

/-- **A region is released within the calls of its pages after its progress**, and at least one. -/
theorem release_completes : ∀ (calls : Nat) {s : State} {r : Region}, 1 ≤ calls → s.Holds →
    s.Running p → (s.spaceAt p.slot.toNat).head.cursor = none →
    r ∈ (s.spaceAt p.slot.toNat).head.regions → r.start = a.toNat →
    r.pages ≤ r.progress + 64 * calls →
    ∃ t ∈ completes p (·.release p a false) calls s,
      (t.spaceAt p.slot.toNat).head.regions =
        (s.spaceAt p.slot.toNat).head.regions.filter (·.start != r.start) ∧
      (t.spaceAt p.slot.toNat).leaves =
        outsideRange (s.spaceAt p.slot.toNat) r.start r.pages ∧
      (t.spaceAt p.slot.toNat).head.cursor = none ∧
      committedUse t p.slot.toNat + r.count = committedUse s p.slot.toNat := by
  intro calls
  induction calls with
  | zero => intro s r h; omega
  | succ n ih =>
    intro s r _ h hp hc hr ha hn
    obtain ⟨given, ⟨u, last, ps⟩, e, -, run, rel, keep, cur, use⟩ := release_call h hp hc hr ha
    have step : completes p (·.release p a false) (n + 1) s =
        match (some ⟨u, last, ps⟩ : Option Run) with
        | some ⟨s, .done, _⟩ => some s
        | some ⟨s, .again, _⟩ => completes p (·.release p a false) n s
        | some ⟨_, .plan _, _⟩ | none => none := by
      rw [completes, e]
      exact congrArg (fun o : Option Run => match o with
        | some ⟨s, .done, _⟩ => some s
        | some ⟨s, .again, _⟩ => completes p (·.release p a false) n s
        | some ⟨_, .plan _, _⟩ | none => none) run
    obtain ⟨-, leaves, rel⟩ := rel
    dsimp only at leaves rel keep cur use
    generalize hu : min r.pages (r.progress + 64) = m at *
    -- The leaves of the pages left are those of the whole region that are left.
    have wide : (outsideRange (s.spaceAt p.slot.toNat) r.start m).filter
        (fun l => !inRange r.start r.pages l.page) =
        outsideRange (s.spaceAt p.slot.toNat) r.start r.pages := by
      rw [outsideRange, outsideRange, List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [inRange, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    split at rel
    · next hd =>
      obtain ⟨rfl, regions⟩ := rel
      have zero : (outsideRange (s.spaceAt p.slot.toNat) r.start m).countP
          (fun l => inRange r.start r.pages l.page) = 0 := by
        refine hd.elim (fun hd => ?_) id
        subst hd
        exact List.countP_eq_zero.2 fun l hl => by simpa using (List.mem_filter.1 hl).2
      refine ⟨u, step, regions.trans (rows_drop ..), leaves.trans (Eq.trans ?_ wide), cur,
        by omega⟩
      exact (List.filter_eq_self.2 fun l hl => by
        simpa using List.countP_eq_zero.1 zero l hl).symm
    · next hd =>
      obtain ⟨rfl, regions⟩ := rel
      rw [not_or] at hd
      obtain ⟨q, hq⟩ : ∃ q : Region, q = { r with
        count := (outsideRange (s.spaceAt p.slot.toNat) r.start m).countP
          fun l => inRange r.start r.pages l.page
        phase := .pending m } := ⟨_, rfl⟩
      rw [← hq, rows_put] at regions
      have q1 : q.start = r.start := by rw [hq]
      have q2 : q.pages = r.pages := by rw [hq]
      have q3 : q.progress = m := by rw [hq]; rfl
      have q4 := congrArg Region.count hq
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := ih (r := q) (by omega) keep.holds
        ⟨by rw [keep.resolve]; exact hp.1, keep.space.1.trans hp.2⟩ cur
        (by rw [regions]; exact List.mem_map.2 ⟨r, hr, ite_eq_left rfl⟩) (q1.trans ha) (by omega)
      rw [q1, regions, filter_put q1] at h1
      rw [q1, q2] at h2
      refine ⟨t, step.trans ht, h1, ?_, h3, ?_⟩
      · rw [h2, ← wide, outsideRange, leaves]
      · dsimp only at q4
        omega

/-! ## The revocation of a process -/

/-- **The run of a step of a revocation from any of its zero plans**: the frames of the chain in its
order, at most as many as the step may still take. -/
theorem revoke_run : ∀ (left : Nat) {s : State} {f : Nat}, s.Holds → s.resolve p = .ok i →
    (s.spaceAt i).head.cursor = some (.revoke f left) →
    ∃ t, Runs p (s, .plan (.zero f)) ((((s.pool.chainAt i).map (·.frame)).take left).map .zero) t
        .again ∧ t.pool.chainAt i = (s.pool.chainAt i).drop left ∧
      (t.spaceAt i).head.cursor = none := by
  intro left
  induction left with
  | zero =>
    intro s f h e hc
    obtain ⟨-, ho, hl⟩ := resolve_ok h e
    have hs := (fits_of_holds h hl ho).settled
    simp only [Settled, hc] at hs
    omega
  | succ n ih =>
    intro s f h e hc
    obtain ⟨-, ho, hl⟩ := resolve_ok h e
    obtain ⟨k, rest, hch, kernel, hk, e1⟩ := acknowledge_revoke h e hc
    have keep := acknowledge_keeps h e1
    have hx := spaceAt_self (s := returned s i f kernel) hl
      (withCursor · (revokeNext rest (n + 1)))
    have hd := (fits_of_holds h hl ho).shape.chain
    rw [hch] at hd
    have ch : ((returned s i f kernel).changeSpace i
        (withCursor · (revokeNext rest (n + 1)))).pool.chainAt i = rest :=
      (chainAt_returned s i f kernel).trans (by rw [hch]; exact filter_frame (a := []) hd)
    rw [hch, List.map_cons, List.take_succ_cons, List.map_cons, List.drop_succ_cons]
    cases o : revokeNext rest (n + 1) with
    | none =>
      rw [o] at e1 ch hx
      have : rest = [] ∨ n = 0 := by
        cases rest with
        | nil => exact .inl rfl
        | cons g rest =>
          refine .inr (Nat.eq_zero_of_not_pos fun hn => ?_)
          rw [revokeNext, ite_eq_left (by omega)] at o
          cases o
      refine ⟨_, ?_, ch.trans ?_, by rw [hx]; rfl⟩
      · have : ((rest.map (·.frame)).take n).map Plan.zero = [] := by
          rcases this with rfl | rfl <;> simp
        rw [this]
        exact runs_plan e1 (runs_again _) _
      · rcases this with rfl | rfl <;> simp
    | some cu =>
      rw [o] at e1 ch hx keep
      unfold revokeNext at o
      split at o
      · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 o
        obtain ⟨t, t1, t2, t3⟩ := ih keep.holds ((keep.resolve p).trans e) (by rw [hx]; rfl)
        rw [ch] at t1 t2
        exact ⟨t, runs_plan e1 t1 _, t2, t3⟩
      · cases o

/-- A call of `revoke_step`: the zero plans of the first 64 frames of the chain and `Again`, or the
result and a new VM head for an empty chain. -/
theorem revoke_call (h : s.Holds) (hp : s.Reset p)
    (hc : (s.spaceAt p.slot.toNat).head.cursor = none) :
    ∃ given u, s.revokeStep p = .ok given ∧ runOf p MOST_PLANS given = some u ∧
      u.plans = (((s.pool.chainAt p.slot.toNat).map (·.frame)).take 64).map .zero ∧
      u.last = (if s.pool.chainAt p.slot.toNat = [] then .done else .again) ∧
      u.state.pool.chainAt p.slot.toNat = (s.pool.chainAt p.slot.toNat).drop 64 ∧
      Keeps p s u.state ∧ (u.state.spaceAt p.slot.toNat).head.cursor = none ∧
      (s.pool.chainAt p.slot.toNat = [] →
        (u.state.spaceAt p.slot.toNat).head = ⟨[], [], none⟩) := by
  obtain ⟨⟨s', st⟩, e⟩ := revokeStep_total h hp.1 hc
  have h' := revokeStep_holds h hp e
  obtain ⟨i, hi, -⟩ := revokeStep_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨-, -, -, ⟨hch, rfl, rfl⟩ | ⟨g, rest, hch, rfl, rfl⟩⟩ := revokeStep_ok h e
  · have hx := spaceAt_self hl fun x => { x with head := .new }
    refine ⟨_, _, e, runs_done _ 1024 (Nat.zero_le _), ?_⟩
    rw [hch]
    exact ⟨rfl, rfl, hch, ⟨h', fun _ => rfl, by rw [hx]; exact ⟨rfl, rfl, rfl⟩⟩, by rw [hx]; rfl,
      fun _ => by rw [hx]; rfl⟩
  · have hx := spaceAt_self hl (withCursor · (some (.revoke g.frame RELEASE_BATCH)))
    obtain ⟨t, t1, t2, t3⟩ := revoke_run RELEASE_BATCH h' hi (by rw [hx]; rfl)
    have keep := runs_keep h' t1
    refine ⟨_, _, e, t1 1024 ?_, rfl, ?_, t2, ⟨keep.holds, keep.resolve, ?_⟩, t3, ?_⟩
    · rw [List.length_map, List.length_take]
      exact Nat.le_trans (Nat.min_le_left ..) (by decide)
    · rw [hch]; rfl
    · have := keep.space
      rw [hx] at this
      exact this
    · rw [hch]; exact nofun

/-- **A process is revoked within the calls of its chain** and one more. -/
theorem revoke_completes : ∀ (calls : Nat) {s : State}, s.Holds → s.Reset p →
    (s.spaceAt p.slot.toNat).head.cursor = none →
    (s.pool.chainAt p.slot.toNat).length ≤ 64 * calls →
    ∃ t ∈ completes p (·.revokeStep p) (calls + 1) s, t.pool.chainAt p.slot.toNat = [] ∧
      (t.spaceAt p.slot.toNat).head = ⟨[], [], none⟩ ∧ Keeps p s t := by
  intro calls
  induction calls with
  | zero =>
    intro s h hp hc hn
    obtain ⟨given, ⟨u, last, ps⟩, e, run, -, l, ch, keep, -, new⟩ := revoke_call h hp hc
    have hch := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    simp only [hch, ite_true, List.drop_nil] at l ch
    refine ⟨u, ?_, ch, new hch, keep⟩
    rw [completes, e]
    show (match runOf p MOST_PLANS given with
      | some ⟨s, .done, _⟩ => some s
      | some ⟨s, .again, _⟩ => completes p (·.revokeStep p) 0 s
      | some ⟨_, .plan _, _⟩ | none => none) = some u
    rw [run, l]
  | succ n ih =>
    intro s h hp hc hn
    obtain ⟨given, ⟨u, last, ps⟩, e, run, -, l, ch, keep, cur, new⟩ := revoke_call h hp hc
    dsimp only at l ch keep cur new
    have step : completes p (·.revokeStep p) (n + 1 + 1) s =
        match (some ⟨u, last, ps⟩ : Option Run) with
        | some ⟨s, .done, _⟩ => some s
        | some ⟨s, .again, _⟩ => completes p (·.revokeStep p) (n + 1) s
        | some ⟨_, .plan _, _⟩ | none => none := by
      rw [completes, e]
      exact congrArg (fun o : Option Run => match o with
        | some ⟨s, .done, _⟩ => some s
        | some ⟨s, .again, _⟩ => completes p (·.revokeStep p) (n + 1) s
        | some ⟨_, .plan _, _⟩ | none => none) run
    by_cases hch : s.pool.chainAt p.slot.toNat = []
    · simp only [hch, ite_true, List.drop_nil] at l ch
      subst l
      exact ⟨u, step, ch, new hch, keep⟩
    · rw [ite_eq_right hch] at l
      subst l
      obtain ⟨t, t1, t2, t3, k⟩ := ih keep.holds ⟨by rw [keep.resolve]; exact hp.1,
        keep.space.1.trans hp.2⟩ cur (by rw [ch, List.length_drop]; omega)
      exact ⟨t, step.trans t1, t2, t3, k.holds, fun q => (k.resolve q).trans (keep.resolve q),
        k.space.1.trans keep.space.1, k.space.2.1.trans keep.space.2.1,
        k.space.2.2.trans keep.space.2.2⟩

/-- **Proves `LongOperationsComplete`.** -/
theorem long_operations_complete : LongOperationsComplete := by
  refine ⟨fun s p h => ?_, fun s p f left h hp => ?_⟩
  · intro i x hc
    refine ⟨fun hp a r hr ha => ⟨?_, fun calls h1 hn => ?_⟩, fun hp => ⟨?_, fun calls hn => ?_⟩⟩
    · obtain ⟨given, u, e, ph, run, rel, -⟩ := release_call h hp hc hr ha
      exact ⟨given, by rw [e]; rfl, ph, u, run, rel⟩
    · exact release_completes calls h1 h hp hc hr ha hn
    · obtain ⟨given, u, e, run, h1, h2, h3, -⟩ := revoke_call h hp hc
      refine ⟨given, by rw [e]; rfl, u, run, h1, ?_, ?_⟩
      · rw [h2]; simp only [List.map_eq_nil_iff]; rfl
      · rw [h3, List.map_drop]
    · rw [List.length_map] at hn
      obtain ⟨t, t1, t2, t3, keep⟩ := revoke_completes calls h hp hc hn
      obtain ⟨j, hj⟩ : ∃ j, s.resolve p = .ok j := by
        cases e : s.resolve p with
        | ok j => exact ⟨j, rfl⟩
        | error => have := hp.1; rw [e] at this; cases this
      obtain ⟨rfl, -, hl⟩ := resolve_ok keep.holds ((keep.resolve p).trans hj)
      obtain ⟨⟨u1, -, -⟩, -, ⟨u2, -, -⟩, -⟩ := ((holds_iff.mp keep.holds).2.2 _ hl).2
      rw [Pool.heldBy, t2] at u1 u2
      refine ⟨t, t1, t2, t3, u1, fun ⟨h1, h2⟩ => u2.trans ?_⟩
      rw [keep.space.2.1, keep.space.2.2, h1, h2]
      rfl
  · intro i chain hc
    obtain ⟨j, hj⟩ : ∃ j, s.resolve p = .ok j := by
      cases e : s.resolve p with
      | ok j => exact ⟨j, rfl⟩
      | error => have := hp.1; rw [e] at this; cases this
    obtain rfl := (resolve_ok h hj).1
    obtain ⟨t, t1, t2, t3⟩ := revoke_run left h hj hc
    refine ⟨_, t1 1024 ?_, rfl, rfl, ?_, t3⟩
    · obtain ⟨-, ho, hl⟩ := resolve_ok h hj
      have hs := (fits_of_holds h hl ho).settled
      simp only [Settled, show (s.spaceAt p.slot.toNat).head.cursor = _ from hc,
        RELEASE_BATCH] at hs
      rw [List.length_map, List.length_take]
      omega
    · rw [t2, List.map_drop]

end Krepi.Proofs.Vm.CompleteLemmas
