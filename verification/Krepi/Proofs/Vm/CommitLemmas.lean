module

public import Krepi.Proofs.Vm.OperationLemmas
public import Krepi.Proofs.Vm.ReturnLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `commit`

- `commit_iff`: a commit succeeds exactly when its checks and its charge do, and what it then gives,
  on any state;
- `commit_ok` and `commit_total`: on a state that keeps the invariants, a commit that is not armed
  succeeds exactly when what its checks compare holds (`Committable`), with the state after it as an
  explicit change of the state before, whose write-back is `written`;
- `transit_written`: the frames then in transit are those that the pool gave, in the order of the
  stack;
- `commit_holds` and `commit_step`: the invariants after it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.CommitLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (Kernel ObjectRef)
open Krepi.Proofs.Objects (except_bind_ok except_pure_ok)
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.ReturnLemmas
open Krepi.Proofs.Vm.SlotLemmas

variable {s s' : State} {p : ObjectRef} {i top : Nat} {a n : UInt64} {r : Region} {armed : Bool}
  {step : Step} {kernel : Kernel}

/-! ## The state after a commit -/

/-- The space at the write-back of a commit of the `n` pages from `a` in the region `r`: the count
of the region has the pages more, the slots of the range are recorded and their tables counted, and
the cursor is that of the first page, with the frame `top`. -/
def written (r : Region) (a n top : Nat) (x : Space) : Space :=
  { x with
    head :=
      { x.head.change r.start ({ · with count := r.count + n }) with
        slots := x.head.slots ++ x.head.newSlots a n
        cursor := some (.commit ⟨r.start, pageOf a, pageOf a + n, top⟩) }
    tables := x.tables + x.head.newTables a n }

/-- The state with the pages of a commit charged, which leaves the layer `kernel`, and its `n`
frames taken from the pool. -/
def charged (s : State) (i n : Nat) (kernel : Kernel) : State :=
  { s with kernel, pool := s.pool.takeCommitted i n }

/-- A commit succeeds exactly when its checks and its charge do. -/
theorem commit_iff {g : State × Step} : s.commit p a n armed = .ok g ↔
    checkRange WINDOW a n = .ok () ∧ ∃ i, s.resolve p = .ok i ∧
      ∃ r, (s.spaceAt i).head.checkRegion a n = .ok r ∧ r.checkLive = .ok () ∧
        (s.spaceAt i).head.checkIdle = .ok () ∧ (s.spaceAt i).checkNoneCommitted a n = .ok () ∧
        s.checkQuota i n = .ok () ∧ s.checkCap i n = .ok () ∧
        (s.spaceAt i).checkTables a n = .ok () ∧ ∃ top, s.pool.checkFree n = .ok top ∧
        ∃ kernel, s.kernel.count p .committedPages n .charge false = .ok kernel ∧ armed = false ∧
          ((charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top),
            .plan (.map (addressOf (pageOf a.toNat)) top .userReadWrite)) = g := by
  unfold State.commit
  simp only [except_bind_ok, exists_unit]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun top =>
    and_congr_right fun _ => ?_
  unfold State.count
  cases s.kernel.count p .committedPages n .charge false with
  | error => simp
  | ok kernel => simp only [Except.ok.injEq, exists_eq_left', armed_ok, except_pure_ok]; rfl

/-! ## The checks of the quota, the tables and the free frames -/

/-- The charge is within the limit. -/
theorem checkQuota_ok : s.checkQuota i n = .ok () ↔
    ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat ≤
      ((s.recordAt i).get .committedPages).limit.toNat := by
  unfold State.checkQuota Krepi.Spec.Objects.QuotaRecord.check
  dsimp only
  split <;> simp [Except.mapError, *]

/-- The usage after the charge is within the cap. -/
theorem checkCap_ok : s.checkCap i n = .ok () ↔
    ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat ≤
      s.config.vmPageCap.toNat := by
  unfold State.checkCap
  split <;> simp [*]

/-- The tables that the range needs are within the segment. -/
theorem checkTables_ok {x : Space} : x.checkTables a n = .ok () ↔
    x.tables + x.head.newTables a.toNat n.toNat ≤ TABLES_PER_SPACE := by
  unfold Space.checkTables
  split <;> simp [*]

/-- The pool has the frames, the first of them the top of the stack. -/
theorem checkFree_ok {q : Pool} : q.checkFree n = .ok top ↔
    q.stack.head? = some top ∧ n.toNat ≤ q.stack.length := by
  unfold Pool.checkFree Pool.free
  cases q.stack with
  | nil => simp
  | cons f rest =>
    dsimp only
    split <;> next h => rw [List.length_cons] at h; simp; intros; omega

/-- What the checks of a commit of `n` pages from `a` compare, for the live region `r` of the range
and the top frame `top` of the pool. -/
structure Committable (s : State) (i : Nat) (a n : UInt64) (r : Region) (top : Nat) : Prop where
  range : Ranged s i a n r
  unmapped : ∀ q, pageOf a.toNat ≤ q → q < pageOf a.toNat + n.toNat → (s.spaceAt i).leafAt q = none
  quota : ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat ≤
    ((s.recordAt i).get .committedPages).limit.toNat
  cap : ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat ≤ s.config.vmPageCap.toNat
  tables : (s.spaceAt i).tables + (s.spaceAt i).head.newTables a.toNat n.toNat ≤ TABLES_PER_SPACE
  first : s.pool.stack.head? = some top
  free : n.toNat ≤ s.pool.stack.length

/-- What a commit that succeeds found and did. -/
theorem commit_ok (h : s.Holds) (e : s.commit p a n armed = .ok (s', step)) :
    let i := p.slot.toNat
    armed = false ∧ ∃ r top kernel, Committable s i a n r top ∧
      s.kernel.count p .committedPages n .charge false = .ok kernel ∧
      s' = (charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top) ∧
      step = .plan (.map (addressOf (pageOf a.toNat)) top .userReadWrite) := by
  obtain ⟨c1, i, hi, r, c2, c3, c4, c5, c6, c7, c8, top, c9, kernel, hk, ha, hg⟩ := commit_iff.1 e
  obtain ⟨rfl, k⟩ := ranged h c1 hi c2 c3 c4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  obtain ⟨h1, h2⟩ := checkFree_ok.1 c9
  exact ⟨ha, r, top, kernel, ⟨k, checkNoneCommitted_ok.1 c5, checkQuota_ok.1 c6, checkCap_ok.1 c7,
    checkTables_ok.1 c8, h1, h2⟩, hk, rfl, rfl⟩

/-- A commit whose checks pass succeeds: the charge does after the check of the quota. -/
theorem commit_total (h : s.Holds) (e : s.resolve p = .ok i) (k : Committable s i a n r top) :
    ∃ kernel, s.kernel.count p .committedPages n .charge false = .ok kernel ∧
      s.commit p a n false = .ok
        ((charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top),
          .plan (.map (addressOf (pageOf a.toNat)) top .userReadWrite)) := by
  obtain ⟨hi, ho, hl⟩ := resolve_ok h e
  obtain ⟨kernel, hk⟩ := count_charge (n := n) (c := .committedPages) (holds_iff.mp h).1.kernel
    (isOk_of_resolve e) (hi ▸ k.quota)
  have q := k.range
  exact ⟨kernel, hk, commit_iff.2 ⟨checkRange_ok.2 ⟨q.aligned, q.least, q.most, q.start, q.stop⟩,
    i, e, r, (checkRegion_ok (fits_of_holds h hl ho).shape.rows q.aligned).2
      ⟨q.mem, q.contains, q.first, q.last⟩, checkLive_ok.2 q.live, checkIdle_ok.2 q.idle,
    checkNoneCommitted_ok.2 k.unmapped, checkQuota_ok.2 k.quota, checkCap_ok.2 k.cap,
    checkTables_ok.2 k.tables, top, checkFree_ok.2 ⟨k.first, k.free⟩, kernel, hk, rfl, rfl⟩⟩

/-! ## The space after a commit -/

/-- The frames that a commit has taken, as the chain links them: the last one first. -/
def linked (t : List Nat) : List Holding := t.reverse.map (⟨·, .committed⟩)

/-- The numbers of the frames of `linked`. -/
theorem linked_frames (t : List Nat) (c : List Holding) :
    (linked t ++ c).map (·.frame) = t.reverse ++ c.map (·.frame) := by
  simp [linked, Function.comp_def]

/-- The frames of each kind of a chain with those that a commit has taken. -/
theorem countP_linked (t : List Nat) (c : List Holding) (k : FrameKind) :
    (linked t ++ c).countP (·.kind == k) =
      c.countP (·.kind == k) + if k = .committed then t.length else 0 := by
  have : (linked t).countP (·.kind == k) = if k = .committed then t.length else 0 := by
    cases k
    · rw [List.countP_eq_length.2 (by simp [linked])]; simp [linked]
    · rw [List.countP_eq_zero.2 (by simp [linked])]; simp
  rw [List.countP_append, this, Nat.add_comm]

/-- **The frames in transit after a commit** are those that it has taken, in the order of the
stack. -/
theorem transit_written {x : Space} {c : List Holding} {t : List Nat} {v m : Nat}
    (hc : ((linked t ++ c).map (·.frame)).Nodup) (hf : t.head? = some top) (hm : t.length = m) :
    transit (written r v m top x) (linked t ++ c) = t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = top :: u := by
    cases t with
    | nil => cases hf
    | cons f u => exact ⟨u, by rw [Option.some.inj hf]⟩
  have e : linked (top :: u) ++ c = linked u ++ ⟨top, .committed⟩ :: c := by simp [linked]
  rw [e] at hc ⊢
  change framesFrom _ top (pageOf v + m - pageOf v) = _
  rw [framesFrom_eq hc, Nat.add_sub_cancel_left, ← hm]
  simp [linked, Function.comp_def]

/-- The pages of a region that have a leaf and other pages of it are together at most its pages. -/
theorem mapped_le {rows : Nat} {x : Space} {c : List Holding} (h : Shape rows x c)
    (hr : r ∈ x.head.regions) {page m : Nat} (h1 : pageOf r.start ≤ page)
    (h2 : page + m ≤ pageOf r.start + r.pages)
    (hn : ∀ q, page ≤ q → q < page + m → x.leafAt q = none) : x.mappedIn r + m ≤ r.pages := by
  have nd : ((x.leaves.filter fun l => r.contains (addressOf l.page)).map (·.page) ++
      List.range' page m).Nodup := by
    refine List.nodup_append.2 ⟨h.pages.sublist (List.filter_sublist.map _),
      List.nodup_range', fun q hq u hu e => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq
    have := List.mem_range'_1.1 hu
    exact leafAt_eq_none.1 (hn u this.1 this.2) l (List.mem_filter.1 hl).1 e
  have := nd.length_le_of_subset (l₂ := List.range' (pageOf r.start) r.pages) fun q hq => by
    rw [List.mem_range'_1]
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq
      exact (contains_page (h.rows.shape r hr).1 _).1 (List.mem_filter.1 hl).2
    · have := List.mem_range'_1.1 hq
      omega
  simpa [Space.mappedIn, List.countP_eq_length_filter] using this

/-- **The space and the chain after a commit** of `m` pages from `v`, for the frames `t` that it has
taken. -/
theorem fits_written {rows : Nat} {x : Space} {c : List Holding} {t : List Nat} {v m : Nat}
    (q : Quiet rows x c) (sw : Swept x) (hr : x.reset = false) (hm : r ∈ x.head.regions)
    (live : r.phase = .live) (h0 : 1 ≤ m) (h1 : pageOf r.start ≤ pageOf v)
    (h2 : pageOf v + m ≤ pageOf r.start + r.pages)
    (hn : ∀ u, pageOf v ≤ u → u < pageOf v + m → x.leafAt u = none)
    (tables : x.tables + x.head.newTables v m ≤ TABLES_PER_SPACE)
    (hc : ((linked t ++ c).map (·.frame)).Nodup) (hf : t.head? = some top) (hl : t.length = m) :
    Fits rows (written r v m top x) (linked t ++ c) := by
  have ht := transit_written (r := r) (x := x) (v := v) hc hf hl
  have count := mapped_le q.shape hm h1 h2 hn
  have inC {f : Nat} (hf : f ∈ t) : ∀ l ∈ x.leaves, l.frame ≠ f := by
    rintro l hl rfl
    rw [linked_frames, List.nodup_append] at hc
    refine hc.2.2 _ (List.mem_reverse.2 hf) l.frame ?_ rfl
    rcases q.shape.held l hl with ⟨-, -, hh, -⟩ | ⟨-, hh, -⟩ <;> exact List.mem_map_of_mem hh
  have memT {f : Nat} (hf : f ∈ t) : (⟨f, .committed⟩ : Holding) ∈ linked t ++ c :=
    List.mem_append_left _ (List.mem_map.2 ⟨f, List.mem_reverse.2 hf, rfl⟩)
  have shape := shape_change q.shape (v := r.start) (f := ({ · with count := r.count + m }))
    fun g hg e => by
      obtain rfl := eq_of_start q.shape.rows hg hm e
      have := q.counts hr g hg
      exact ⟨rfl, rfl, by dsimp only; omega, (q.shape.rows.shape g hg).2.2.2.2⟩
  have k := q.shape.counted hr
  have slot (u : Nat) (h3 : pageOf v ≤ u) (h4 : u < pageOf v + m) :
      slotOf u ∈ x.head.slots ++ x.head.newSlots v m := by
    by_cases hs : slotOf u ∈ x.head.slots
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (mem_newSlots.2 ⟨⟨u, h3, h4, rfl⟩, hs⟩)
  refine ⟨⟨shape.length, shape.rows, hc, shape.pages, shape.frames, fun l hl => ?_,
    fun e => absurd (hr.symm.trans e) (by simp), fun e => absurd (hr.symm.trans e) (by simp),
    fun _ => ⟨?_, fun u hu => ?_, fun l hl h3 h4 => List.mem_append_left _ (k.mapped l hl h3 h4),
      ?_, tables⟩⟩, fun _ f hf => ?_, fun _ g hg => ?_, fun _ => ?_, ?_⟩
  · rcases shape.held l hl with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5⟩
    · exact .inl ⟨h3, h4, List.mem_append_right _ h5, h6⟩
    · exact .inr ⟨h3, List.mem_append_right _ h4, h5⟩
  · exact List.nodup_append.2 ⟨k.nodup, newSlots_nodup .., fun u hu w hw e =>
      (mem_newSlots.1 hw).2 (e ▸ hu)⟩
  · rcases List.mem_append.1 hu with hu | hu
    · exact k.small u hu
    · obtain ⟨⟨w, -, -, rfl⟩, -⟩ := mem_newSlots.1 hu
      exact slotOf_lt w
  · have (u w : List Nat) (y : Nat) (h : (if u.isEmpty then 0 else u.length + 1) + 1 ≤ y) :
        (if (u ++ w).isEmpty then 0 else (u ++ w).length + 1) + 1 ≤
          y + (w.length + if u.isEmpty then 1 else 0) := by
      cases u <;> cases w <;> simp at h ⊢ <;> omega
    exact this _ _ _ k.used
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨g, hg, e⟩ := List.mem_map.1 hf
      obtain rfl := congrArg Holding.frame e
      exact .inr (ht.symm ▸ List.mem_reverse.1 hg)
    · exact .inl (q.mapped hr f hf)
  · obtain ⟨g', hg', rfl⟩ := mem_change.1 hg
    have old := q.counts hr g' hg'
    unfold transitOf
    rw [ht, hl]
    change _ = _ + if some r.start = some _ then m else 0
    by_cases e : g'.start = r.start
    · obtain rfl := eq_of_start q.shape.rows hg' hm e
      simp only [ite_true]
      exact congrArg (· + m) old
    · simp only [e, ite_false, Option.some.injEq, Ne.symm e]
      exact old
  · intro g hg l hl hin
    obtain ⟨g', hg', rfl⟩ := mem_change.1 hg
    have := sw g' hg' l hl
    change pageOf (if g'.start = r.start then { g' with count := r.count + m } else g').start +
      (if g'.start = r.start then { g' with count := r.count + m } else g').progress ≤ l.page
    split at hin <;> split <;> exact this hin
  · unfold Settled
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [ht]
    refine ⟨hr, ⟨_, mem_change.2 ⟨r, hm, ite_eq_left rfl⟩, rfl, live, h1,
      Nat.lt_add_of_pos_right h0, h2⟩, fun u h3 h4 => ⟨hn u h3 h4, slot u h3 h4⟩,
      congrArg (pageOf v + ·) hl, fun f hf => ⟨memT hf, inC hf⟩⟩

/-! ## The invariants -/

/-- The pool after the takes of a commit. -/
theorem takes_eq (hs : i < s.pool.chains.length) {m : Nat} (hm : m ≤ s.pool.stack.length) :
    (s.pool.takeCommitted i m).stack = s.pool.stack.drop m ∧
      (s.pool.takeCommitted i m).chainAt i = linked (s.pool.stack.take m) ++ s.pool.chainAt i ∧
      ∀ j, j ≠ i → (s.pool.takeCommitted i m).chainAt j = s.pool.chainAt j := by
  rw [takeCommitted_eq hm]
  refine ⟨rfl, ?_, fun j hj => ?_⟩
  · exact (getD_modify ..).trans (ite_eq_left ⟨rfl, hs⟩)
  · exact (getD_modify ..).trans (ite_eq_right fun hn => hj hn.1)

/-- The usages after a commit: the item of committed VM pages counts the pages more that the chain
holds. -/
theorem usage_charged (h : s.Holds) (e : s.resolve p = .ok i) (k : Committable s i a n r top)
    (hk : s.kernel.count p .committedPages n .charge false = .ok kernel) :
    Usage ((charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top)) i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have held (j : FrameKind) : (s.pool.takeCommitted i n.toNat).heldBy i j =
      s.pool.heldBy i j + if j = .committed then n.toNat else 0 := by
    rw [Pool.heldBy, (takes_eq (lt_of_occupied h ho).2 k.free).2.1, countP_linked,
      List.length_take_of_le k.free]
    rfl
  have use := ((holds_iff.mp h).2.2 _ hl).2.1.1
  exact usage_count (k := .committed) (contents := s.contents) h e hk
    (fun j hj => (held j).trans (congrArg _ (ite_eq_right hj))) (held .committed)
    (Nat.le_trans (Nat.le_of_eq (held .committed)) (use ▸ k.cap)) rfl rfl

/-- **`commit` keeps the invariants.** -/
theorem commit_holds (h : s.Holds) (hp : s.Running p)
    (e : s.commit p a n armed = .ok (s', step)) : s'.Holds := by
  obtain ⟨-, r, top, kernel, k, hk, rfl, -⟩ := commit_ok h e
  obtain ⟨-, i, hi, -⟩ := commit_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨hs, hch, others⟩ := takes_eq (lt_of_occupied h ho).2 k.free
  have hx := spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) hl
    (written r a.toNat n.toNat top)
  have fr := (holds_iff.mp h).2.1
  obtain ⟨q, sw⟩ := idle_quiet h ho k.range.idle
  have split := List.take_append_drop n.toNat s.pool.stack
  have hc : ((linked (s.pool.stack.take n.toNat) ++ s.pool.chainAt p.slot.toNat).map
      (·.frame)).Nodup := by
    rw [linked_frames]
    refine List.nodup_append.2 ⟨List.pairwise_reverse.2 (((frame_of_stack fr).1.sublist
      (List.take_sublist _ _)).imp Ne.symm), q.shape.chain, fun f hf g hg e => ?_⟩
    exact ((frame_of_stack fr).2 f (List.mem_of_mem_take (List.mem_reverse.1 hf))).2 _ (e ▸ hg)
  have hf : (s.pool.stack.take n.toNat).head? = some top := by
    rw [List.head?_take, ite_eq_right (Nat.ne_of_gt k.range.least), k.first]
  have hn : (s.pool.stack.take n.toNat).length = n.toNat := by simp [k.free]
  have only : Only s ((charged s p.slot.toNat n.toNat kernel).changeSpace p.slot.toNat
      (written r a.toNat n.toNat top)) p.slot.toNat :=
    only_count (pool := s.pool.takeCommitted p.slot.toNat n.toNat) (contents := s.contents) h hi hk
      (by rw [takeCommitted_eq k.free]) (by rw [takeCommitted_eq k.free]) rfl
      (by rw [takeCommitted_eq k.free]; exact List.length_modify ..) others _
  refine holds_of_only h only ho ?_ (fun f hf => ?_) (fun _ _ _ => rfl) (fun w _ f hf' => ?_) ?_
    (usage_charged h hi k hk)
  · change ((s.pool.takeCommitted _ _).stack ++
      ((s.pool.takeCommitted _ _).chainAt _).map _).Perm _
    rw [hs, hch, linked_frames, ← List.append_assoc]
    refine List.Perm.append_right _ ((List.perm_append_comm.trans ?_))
    exact ((List.reverse_perm _).append_right _).trans (List.Perm.of_eq split)
  · exact fr.stack f (List.mem_of_mem_drop (hs ▸ hf : f ∈ s.pool.stack.drop n.toNat))
  · rw [hx] at hf'
    change f ∈ transit _ ((s.pool.takeCommitted _ _).chainAt _) at hf'
    rw [hch] at hf'
    have := (transit_written hc hf hn) ▸ hf'
    exact fr.stack f (List.mem_of_mem_take this)
  · rw [hx]
    change Fits _ _ ((s.pool.takeCommitted _ _).chainAt _)
    rw [hch]
    exact fits_written q (sw hp.2) hp.2 k.range.mem k.range.live k.range.least k.range.first
      k.range.last k.unmapped k.tables hc hf hn

/-- `commit` keeps the invariants, as a call. -/
theorem commit_step (h : s.Holds) : State.StepBy .commit s s' → s'.Holds
  | ⟨.commit .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => commit_holds h hp e

end Krepi.Proofs.Vm.CommitLemmas
