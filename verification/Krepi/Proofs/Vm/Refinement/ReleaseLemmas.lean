module

public import Krepi.Proofs.Vm.Refinement.ChecksLemmas
public import Krepi.Proofs.Vm.Refinement.FindLemmas
public import Krepi.Proofs.Vm.Refinement.OutcomeLemmas
public import Krepi.Proofs.Vm.Refinement.PlanLemmas
public import Krepi.Proofs.Vm.Refinement.StageLemmas
public import Krepi.Statements.Vm.Operations
import Krepi.Proofs.Vm.Refinement.PlaceLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `release`

- `checks_release_spec`: the checks of a step of a release refuse what the specification refuses,
  and otherwise give the row and the outcome of the step, with the cursor of a plan and the set of
  the rows in use after a release that is complete (`Begins`);
- `operations_release_spec`: the operation at any fault point; `operations_release_refused`, with
  any buffer, when its write-back is refused, and `operations_release_done`, for the outcome that
  its checks never give;
- `release_spec`: the statement `Release`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (WriteSet)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.RangeLemmas
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.StandsLemmas
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.TablesLemmas Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {tables : LowerTables} {base : U64} {bits : U8}
  {process : objects.ObjectRef} {address : U64} {s : State} {i : Nat}

/-! ## The specification of the checks -/

/-- The form of the address of a release, as the code tests it. -/
theorem checkStart_eq (a : UInt64) : checkStart WINDOW a =
    if a.toNat % 4096 = 0 then if WINDOW.holds a.toNat 1 then .ok () else .error .window
      else .error .alignment := by
  unfold checkStart checkAlignment
  by_cases h : a.toNat % 4096 = 0
  · have e : WINDOW.contains a.toNat = WINDOW.holds a.toNat 1 := by
      have k : WINDOW.contains a.toNat = true ↔
          275951648768 ≤ a.toNat ∧ a.toNat < 277025390592 := by
        rw [Window.contains, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        rfl
      have k' : WINDOW.holds a.toNat 1 = true ↔
          275951648768 ≤ a.toNat ∧ a.toNat + 4096 * 1 ≤ 277025390592 := holds_window _ _
      rw [Bool.eq_iff_iff, k, k']
      omega
    rw [ite_eq_left h, e,
      ite_eq_left (show a.toNat % Krepi.Spec.PageTables.PAGE_SIZE = 0 from h)]
    cases WINDOW.holds a.toNat 1 <;> rfl
  · rw [ite_eq_right h,
      ite_eq_right (show ¬ a.toNat % Krepi.Spec.PageTables.PAGE_SIZE = 0 from h)]
    rfl

/-- The region that starts at an address is the one that holds it, if that starts there. -/
theorem checkStarting_eq {h : Regions} (hl : Rows h.regions) (a : UInt64) :
    h.checkStarting a = match h.regions.find? (·.contains a.toNat) with
      | none => .error .noRegion
      | some x => if x.start = a.toNat then .ok x else .error .noRegion := by
  have all : ∀ r, h.startingAt a.toNat = some r →
      h.regions.find? (·.contains a.toNat) = some r ∧ r.start = a.toNat := fun r k => by
    obtain ⟨hr, hs⟩ := (startingAt_eq_some hl).1 k
    have hp := (hl.shape r hr).2.1
    exact ⟨(regionAt_eq_some hl).2 ⟨hr, (contains_iff r _).2 ⟨by omega, by omega⟩⟩, hs⟩
  unfold Regions.checkStarting
  cases k : h.startingAt a.toNat with
  | some r =>
    rw [(all r k).1]
    exact (ite_eq_left (all r k).2).symm
  | none =>
    cases e : h.regions.find? (·.contains a.toNat) with
    | none => rfl
    | some x =>
      refine (ite_eq_right fun hs => ?_).symm
      have hx := ((regionAt_eq_some hl).1 (show h.regionAt a.toNat = some x from e)).1
      exact nomatch k.symm.trans ((startingAt_eq_some hl).2 ⟨hx, hs⟩)

/-- What the checks of a release give for the region `x` of the process, whose row is `found`.
Nothing is said of the cursor without a plan in flight, nor of the set of the rows in use when the
region is not released: the operation does not read them then. -/
structure Begins (regions : vm.Regions) (rows : Slice vm.Row) (s : State) (i : Nat) (address : U64)
    (c : vm.checks.ReleaseStep) (x : Region) (found : vm.Row) : Prop where
  mem : x ∈ (s.spaceAt i).head.regions
  start : x.start = address.val
  row : rowAt rows c.link.val = some found
  used : bitAt regions.used (c.link.val - 1) = true
  region : regionOfRow found = some x
  links : c.region.start = found.start ∧ c.region.previous = found.previous ∧
    c.region.next = found.next
  begun : regionOfRow c.region = some (begun x)
  outcome :
    let o := (s.spaceAt i).next (fun _ => true) x.start (pageOf x.start + x.progress)
      (pageOf x.start + (OperationLemmas.begun x).progress)
    match c.outcome with
    | .Planned => ∃ w, o = some w ∧
        CursorRepr regions rows s.pool c.cursor (some (.release w false))
    | .Stopped => o = none ∧ ¬ (x.pages ≤ (OperationLemmas.begun x).progress ∨ x.count = 0)
    | .Released => o = none ∧ (x.pages ≤ (OperationLemmas.begun x).progress ∨ x.count = 0) ∧
        ∀ k, bitAt c.used k = (bitAt regions.used k ^^ decide (k = c.link.val - 1))
    | .Done => False

/-! ## The checks -/

/-- The row of a link, as the two reads of the code give it. -/
theorem read_link {link : U32} {row : vm.Row} (h : rowAt rows link.val = some row) :
    ∃ n, vm.regions.index link = ok n ∧ Slice.index_usize rows n = ok row ∧
      n.val + 1 = link.val ∧ n.val < rows.val.length := by
  obtain ⟨n, e, v⟩ := spec_iff.1 (index_spec link (rowAt_some h).1)
  rw [← v] at h
  have h : rows.val[n.val]? = some row := h
  obtain ⟨hl, hr⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨n, e, (slice_index_eq rows n hl).trans (congrArg ok hr), v, hl⟩

/-- The step of a release of the region `x`, from the row `found` on: the code after its checks. -/
theorem step_spec (h : s.Holds) (hl : i < s.spaces.length) (ho : s.occupied i = true)
    (H : Represents (lowerOf tables) (word64 base) (byte bits) s i) {x : Region} {found : vm.Row}
    {link : U32} (hk : link.val ≤ 256) (hx : x ∈ (s.spaceAt i).head.regions)
    (hs : x.start = address.val) (hrow : rowAt rows link.val = some found)
    (hb : bitAt regions.used (link.val - 1) = true) (hf : regionOfRow found = some x) :
    ∃ left, found.pages - found.progress = ok left ∧ ∃ batch : U64,
      (∀ {β : Type} (b : β), (if left < vm.RELEASE_BATCH then ok (left, b)
        else ok (vm.RELEASE_BATCH, b)) = ok (batch, b)) ∧
      ∃ i3, found.progress + batch = ok i3 ∧
      ∃ first, address / vm.PAGE_SIZE = ok first ∧ ∃ i4, first + found.progress = ok i4 ∧
      ∃ i5, first + i3 = ok i5 ∧ ∃ o, vm.checks.find tables base bits
        { row := link, next := i4, stop := i5, frame := 0#u64 } none = ok o ∧
      ∃ cursor, (o = none ∧ cursor = .None ∨
        ∃ work, o = some work ∧ cursor = .Release work false) ∧
      ∃ outcome, vm.checks.outcome_of cursor { found with progress := i3, phase := .Pending } =
        ok outcome ∧
      ∃ used, vm.checks.used_after regions.used link outcome = ok used ∧
        Begins regions rows s i address
          ⟨link, { found with progress := i3, phase := .Pending }, used, cursor, outcome⟩ x
          found := by
  obtain ⟨-, hr, S⟩ := represents_iff.1 H
  have sh := (fits_of_holds h hl ho).shape
  obtain ⟨f1, f2, f3, f4, -, -⟩ := region_fields hf
  obtain ⟨a1, -, -, -, a5⟩ := sh.rows.shape x hx
  obtain ⟨b1, b2, -, -⟩ := window_of_rows sh.rows hx
  have a1 : x.start % 4096 = 0 := a1
  have b1 : 275951648768 ≤ x.start := b1
  have b2 : x.start + 4096 * x.pages ≤ 277025390592 := b2
  have h0 := (rowAt_some hrow).1
  obtain ⟨left, e1, v1⟩ := spec_iff.1 (UScalar.sub_spec (x := found.pages) (y := found.progress)
    (show found.progress.val ≤ found.pages.val by omega))
  have v1 : left.val = x.pages - x.progress := by
    have := v1.1
    omega
  obtain ⟨batch, e2, v2⟩ : ∃ batch : U64,
      (∀ {β : Type} (b : β), (if left < vm.RELEASE_BATCH then ok (left, b)
        else ok (vm.RELEASE_BATCH, b)) = ok (batch, b)) ∧
      batch.val = min (x.pages - x.progress) 64 := by
    rw [release_batch_eq]
    by_cases c : left.val < 64
    · exact ⟨left, fun _ => ite_eq_left c, by omega⟩
    · exact ⟨64#u64, fun _ => ite_eq_right c, show 64 = _ by omega⟩
  obtain ⟨i3, e3, v3⟩ := spec_iff.1 (U64.add_spec (x := found.progress) (y := batch)
    (by scalar_tac))
  have v3 : i3.val = min x.pages (x.progress + 64) := by
    have v3 : i3.val = found.progress.val + batch.val := v3
    omega
  obtain ⟨first, e4, v4⟩ := spec_iff.1 (U64.div_spec address (y := 4096#u64) (by decide))
  have v4 : first.val = x.start / 4096 := by
    rw [hs]
    exact v4
  obtain ⟨i4, e5, v5⟩ := spec_iff.1 (U64.add_spec (x := first) (y := found.progress)
    (by scalar_tac))
  have v5 : i4.val = x.start / 4096 + x.progress := by
    have v5 : i4.val = first.val + found.progress.val := v5
    omega
  obtain ⟨i5, e6, v6⟩ := spec_iff.1 (U64.add_spec (x := first) (y := i3) (by scalar_tac))
  have v6 : i5.val = x.start / 4096 + i3.val := by
    have v6 : i5.val = first.val + i3.val := v6
    omega
  have w1 : VM_START ≤ addressOf i4.val := show 275951648768 ≤ 4096 * i4.val by omega
  have w2 : addressOf i5.val ≤ VM_END := show 4096 * i5.val ≤ 277025390592 by omega
  obtain ⟨o, e7, k⟩ := spec_iff.1 (find_spec S sh (frames_in_pool h hl)
    (work := { row := link, next := i4, stop := i5, frame := 0#u64 }) w1 w2 none x.start)
  have hp : (OperationLemmas.begun x).progress = i3.val := v3.symm
  have v5 : pageOf x.start + x.progress = i4.val := v5.symm
  have v6 : pageOf x.start + (OperationLemmas.begun x).progress = i5.val := by
    rw [hp]
    exact v6.symm
  have region : regionOfRow { found with progress := i3, phase := .Pending } =
      some (OperationLemmas.begun x) := by
    change some (⟨found.start.val, found.pages.val, found.count.val, .pending i3.val⟩ : Region) = _
    rw [← f1, ← f2, ← f3, v3]
    rfl
  have links : ∀ r : vm.Row, r = { found with progress := i3, phase := .Pending } →
      r.start = found.start ∧ r.previous = found.previous ∧ r.next = found.next := by
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨left, e1, batch, e2, i3, e3, first, by rw [TryLemmas.page_size_eq, e4], i4, e5, i5, e6,
    o, e7, ?_⟩
  cases o with
  | some work =>
    cases hn : (s.spaceAt i).next (wanted none) x.start i4.val i5.val with
    | none =>
      rw [hn] at k
      exact False.elim k
    | some w =>
      rw [hn] at k
      obtain ⟨m, rfl, -⟩ := next_eq_some hn
      obtain ⟨kr, k⟩ := k
      refine ⟨_, .inr ⟨work, rfl, rfl⟩, .Planned, outcome_of_eq _ _, regions.used, rfl, hx, hs,
        hrow, hb, hf, links _ rfl, region, ?_⟩
      show ∃ w, _ ∧ _
      rw [v5, v6]
      refine ⟨_, hn, ⟨?_, k⟩, rfl⟩
      rw [show work.row = link from kr]
      exact ⟨(congrArg (Option.map fun q : vm.Row => q.start.val) hrow).trans
        (congrArg some f1.symm), hb⟩
  | none =>
    cases hn : (s.spaceAt i).next (wanted none) x.start i4.val i5.val with
    | some w =>
      rw [hn] at k
      exact False.elim k
    | none =>
      have ho : vm.checks.outcome_of .None { found with progress := i3, phase := .Pending } =
          ok (if found.pages.val ≤ i3.val ∨ found.count.val = 0 then .Released else .Stopped) :=
        outcome_of_eq .None _
      rw [← f2, ← f3] at ho
      by_cases c : x.pages ≤ i3.val ∨ x.count = 0
      · rw [ite_eq_left c] at ho
        obtain ⟨used, e8, hu⟩ := spec_iff.1 (used_after_spec regions.used h0 hk .Released)
        refine ⟨_, .inl ⟨rfl, rfl⟩, _, ho, used, e8, hx, hs, hrow, hb, hf, links _ rfl, region, ?_⟩
        show _ = none ∧ _ ∧ _
        rw [v5, v6, hp]
        exact ⟨hn, c, hu⟩
      · rw [ite_eq_right c] at ho
        refine ⟨_, .inl ⟨rfl, rfl⟩, _, ho, regions.used, rfl, hx, hs, hrow, hb, hf, links _ rfl,
          region, ?_⟩
        show _ = none ∧ _
        rw [v5, v6, hp]
        exact ⟨hn, c⟩

/-- `checks.release`: the refusal of the specification, or what the step does. -/
theorem checks_release_spec (h : s.Holds) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (hG : TablesGiven tables base bits s (refOf process)) :
    vm.checks.release t regions rows tables base bits process address ⦃ c t' back =>
      (t' = t ∧ InPlace t back) ∧ match c with
      | .Err e => ∀ b, s.release (refOf process) (word64 address) b = .error (errorOf e)
      | .Ok c => (checkStart WINDOW (word64 address) = .ok () ∧
          s.resolve (refOf process) = .ok i ∧ (s.spaceAt i).head.cursor = none ∧
          Represents (lowerOf tables) (word64 base) (byte bits) s i) ∧
          ∃ x found, Begins regions rows s i address c x found ⦄ := by
  subst hi
  have h1 := checkStart_eq (word64 address)
  rw [word64_toNat] at h1
  rw [vm.checks.release, page_mask_eq, bind_ok, lift, bind_ok, masked_eq, in_window_eq]
  by_cases c1 : address.val % 4096 = 0
  swap
  · rw [ite_eq_right c1] at h1
    rw [ite_eq_left (decide_eq_true c1), spec_ok]
    show (_ ∧ _) ∧ _
    exact ⟨⟨rfl, inPlace_refl t⟩, fun _ => by
      simp only [State.release, h1, Bind.bind, Except.bind]
      rfl⟩
  rw [ite_eq_left c1] at h1
  rw [ite_eq_right (show ¬ decide (address.val % 4096 ≠ 0) = true from fun o =>
    of_decide_eq_true o c1), bind_ok]
  cases c2 : WINDOW.holds address.val 1 with
  | false =>
    rw [show WINDOW.holds address.val 1 = false from c2, ite_eq_right Bool.false_ne_true] at h1
    rw [show WINDOW.holds address.val (1#u64).val = false from c2,
      ite_eq_right Bool.false_ne_true, spec_ok]
    show (_ ∧ _) ∧ _
    exact ⟨⟨rfl, inPlace_refl t⟩, fun _ => by
      simp only [State.release, h1, Bind.bind, Except.bind]
      rfl⟩
  | true =>
  rw [show WINDOW.holds address.val 1 = true from c2, ite_eq_left rfl] at h1
  rw [show WINDOW.holds address.val (1#u64).val = true from c2, ite_eq_left rfl]
  obtain ⟨⟨r, t', rb⟩, e1, ⟨ht, hp⟩, k⟩ := spec_iff.1 (record_of_spec hT process)
  rw [e1]
  cases r with
  | Err e =>
    cases h2 : s.resolve (refOf process) with
    | ok j =>
      rw [h2] at k
      exact False.elim k
    | error y =>
      rw [h2] at k
      have k : errorOf e = y := k
      simp only [bind_ok, uncurry_apply_pair, branch_err, from_residual_err]
      rw [spec_ok]
      show (_ ∧ _) ∧ _
      exact ⟨⟨ht, inPlace_handed hp⟩, fun _ => by
        simp only [State.release, h1, h2, Bind.bind, Except.bind]
        rw [k]⟩
  | Ok R =>
  cases h2 : s.resolve (refOf process) with
  | error y =>
    rw [h2] at k
    exact False.elim k
  | ok j =>
  rw [h2] at k
  obtain rfl : j = _ := k.1
  obtain ⟨-, ho, hl⟩ := resolve_ok h h2
  have hl' := (fits_of_holds h hl ho).shape.rows
  obtain ⟨hn, hR, -, hC⟩ := hH
  have h3 := checkStarting_eq hl' (word64 address)
  rw [word64_toNat] at h3
  obtain ⟨link, e2, hv⟩ := spec_iff.1 (holding_spec hR hl' address)
  have none_at (h3 : (s.spaceAt (refOf process).slot.toNat).head.checkStarting (word64 address) =
      .error .noRegion) (b : Bool) :
      s.release (refOf process) (word64 address) b = .error (errorOf .NoRegion) := by
    simp only [State.release, h1, h2, h3, Bind.bind, Except.bind]
    rfl
  simp only [bind_ok, uncurry_apply_pair, branch_ok, e2]
  cases c3 : (s.spaceAt (refOf process).slot.toNat).head.regions.find?
      (·.contains address.val) with
  | none =>
    rw [c3] at hv h3
    rw [ite_eq_left (UScalar.eq_of_val_eq (hv.trans (congrArg UScalar.val no_row_eq).symm)),
      spec_ok]
    show (_ ∧ _) ∧ _
    exact ⟨⟨ht, inPlace_handed hp⟩, none_at h3⟩
  | some x =>
  rw [c3] at hv h3
  have hx := ((regionAt_eq_some hl').1 (show Regions.regionAt _ _ = some x from c3)).1
  obtain ⟨h0, hk, found, hrow, hf⟩ := inRow_row hR hl' hx hv
  have f1 := (region_fields hf).1
  have h3 : (s.spaceAt (refOf process).slot.toNat).head.checkStarting (word64 address) =
    if x.start = address.val then .ok x else .error .noRegion := h3
  rw [ite_eq_right (show ¬ link = vm.regions.NO_ROW from fun o => by
    rw [o, no_row_eq] at h0
    exact Nat.lt_irrefl _ h0)]
  obtain ⟨n, e4, e3, -⟩ := read_link hrow
  simp only [e4, e3, bind_ok]
  by_cases c4 : x.start = address.val
  swap
  · rw [ite_eq_right c4] at h3
    rw [ite_eq_left (show (found.start != address) = true from bne_iff_ne.2 fun o =>
      c4 (f1.trans (congrArg UScalar.val o))), spec_ok]
    show (_ ∧ _) ∧ _
    exact ⟨⟨ht, inPlace_handed hp⟩, none_at h3⟩
  rw [ite_eq_left c4] at h3
  rw [ite_eq_right (show ¬ (found.start != address) = true from fun o => bne_iff_ne.1 o
    (UScalar.eq_of_val_eq (f1.symm.trans c4)))]
  obtain ⟨d, e5, hd⟩ := spec_iff.1 (idle_spec hC)
  rw [e5, bind_ok]
  cases h4 : (s.spaceAt (refOf process).slot.toNat).head.checkIdle with
  | error y =>
    rw [h4] at hd
    cases d with
    | Ok u => exact False.elim hd
    | Err e =>
      have hd : errorOf e = y := hd
      simp only [bind_ok, branch_err, from_residual_err]
      rw [spec_ok]
      show (_ ∧ _) ∧ _
      exact ⟨⟨ht, inPlace_handed hp⟩, fun _ => by
        simp only [State.release, h1, h2, h3, h4, Bind.bind, Except.bind]
        rw [hd]⟩
  | ok u =>
  rw [h4] at hd
  cases d with
  | Err e => exact False.elim hd
  | Ok u =>
  have hc := hd.2
  have H := hG h2 hc
  obtain ⟨left, g1, batch, g2, i3, g3, first, g4, i4, g5, i5, g6, o, g7, cursor, g10, outcome, g8,
    used, g9, B⟩ := step_spec (regions := regions) (rows := rows) (address := address) h hl ho H
      ((Nat.le_trans hk (Nat.le_of_eq hn)).trans (rows_le h)) hx c4 hrow hv.2 hf
  rcases g10 with ⟨rfl, rfl⟩ | ⟨work, rfl, rfl⟩
  all_goals
    simp only [branch_ok, bind_ok, g1, g2, uncurry_apply_pair, g3, g4, g5, g6, g7, g8, g9]
    rw [spec_ok]
    show (_ ∧ _) ∧ _
    exact ⟨⟨ht, fun y => by simp only [hp _]⟩, ⟨h1, trivial, hc, H⟩, x, found, B⟩

/-! ## The operation -/

/-- The rows without a region are those of the rows with the region changed. -/
theorem filter_change {l : List Region} {a : Nat} {f : Region → Region}
    (hf : ∀ r ∈ l, r.start = a → (f r).start = a) :
    (l.map fun r => if r.start = a then f r else r).filter (·.start != a) =
      l.filter (·.start != a) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have ih := ih fun r hr => hf r (.tail _ hr)
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
    by_cases c : r.start = a
    · have z : ¬ (a != a) = true := by rw [bne_self_eq_false]; exact Bool.false_ne_true
      rw [ite_eq_left c, hf r (.head _) c, c, ite_eq_right z, ite_eq_right z]
    · rw [ite_eq_right c]

/-- Without a plan in flight a table set that stands for the space is the one after a call. -/
theorem between_idle (H : Represents (lowerOf tables) (word64 base) (byte bits) s i)
    (hc : (s.spaceAt i).head.cursor = none) : TablesBetween tables base bits s i :=
  ⟨lowerOf tables, H, by rw [hc]; rfl⟩

/-- What a success of `release` leaves (the statement `Release`). -/
def Released (regions regions' : vm.Regions) (rows rows' : Slice vm.Row)
    (tables tables' : LowerTables) (base : U64) (bits : U8)
    (buffer buffer' : objects.WriteSet) (t' : objects.ObjectTable) (i : Nat) (address : U64)
    (o : vm.Step) (s' : State) (step : Step) : Prop :=
  TableStep tables tables' base bits s'.pool o step ∧
    tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
    TablesBetween tables' base bits s' i ∧
    ∃ link, InRow regions rows address.val link ∧
      let keys := releaseKeys i rows link step
      Staged buffer buffer' 0 keys ∧
        RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys

/-- The links whose items `operations.release` stages for the result `c` of its checks. -/
def ReleaseLinks (c : vm.checks.ReleaseStep) (v : Std.Array U32 4#usize) : Prop :=
  match c.outcome with
  | .Stopped => v = Array.make 4#usize [c.link, c.link, c.link, c.link]
  | outcome => vm.operations.links_of c.link c.region outcome = ok v

section Paths

variable {t₂ : objects.ObjectTable} {b₁ b₂ : objects.ObjectTable → objects.ObjectTable}
  {buffer ws : objects.WriteSet} {audit au : objects.Audit} {point : objects.FaultPoint}
  {c : vm.checks.ReleaseStep} {v : Std.Array U32 4#usize}

/-- `operations.release` with any buffer, when the checks pass and the write-back is refused, as by
a full buffer: that error, the VM head, the rows and the tables as they were, and the buffer
emptied. -/
theorem operations_release_refused {e : vm.Error}
    (h1 : vm.checks.release t regions rows tables base bits process address =
      ok (.Ok c, t, b₁)) (hb₁ : InPlace t b₁) (hv : ReleaseLinks c v)
    (h2 : vm.operations.write t buffer audit process.slot v point =
      ok (.Err e, t₂, b₂, ws, au)) (hb₂ : InPlace t b₂) :
    ∃ back, vm.operations.release t regions rows tables base bits buffer audit process address
      point = ok (.Err e, t₂, back, regions, rows, tables, { ws with len := 0#usize }, au) ∧
        InPlace t back := by
  obtain ⟨link, region, used, cursor, outcome⟩ := c
  cases outcome
  case Stopped =>
    obtain rfl : v = Array.make 4#usize [link, link, link, link] := hv
    exact ⟨_, by
      simp only [vm.operations.release, h1, h2, bind_ok, uncurry_apply_pair, kept_ok, kept_err,
        branch_ok, branch_err, from_residual_err]
      rfl, fun y => by simp only [hb₁ _, hb₂ _]⟩
  all_goals
    replace hv : vm.operations.links_of link region _ = ok v := hv
    exact ⟨_, by
      simp only [vm.operations.release, h1, h2, hv, bind_ok, uncurry_apply_pair, kept_ok, kept_err,
        branch_ok, branch_err, from_residual_err]
      rfl, fun y => by simp only [hb₁ _, hb₂ _]⟩

/-- `operations.release` for an outcome `Done`, which its checks never give: the row of the region,
and the caller is to call again. -/
theorem operations_release_done {n : Usize}
    (h1 : vm.checks.release t regions rows tables base bits process address =
      ok (.Ok c, t, b₁)) (hb₁ : InPlace t b₁) (hc : c.outcome = .Done)
    (hv : vm.operations.links_of c.link c.region .Done = ok v)
    (h2 : vm.operations.write t buffer audit process.slot v point =
      ok (.Ok (), t₂, b₂, ws, au)) (hb₂ : InPlace t b₂)
    (hn : vm.regions.index c.link = ok n) (hl : n.val < rows.val.length) :
    ∃ back, vm.operations.release t regions rows tables base bits buffer audit process address
      point = ok (.Ok .Again, t₂, back, regions, rows.set n c.region, tables, ws, au) ∧
        InPlace t back := by
  obtain ⟨link, region, used, cursor, outcome⟩ := c
  obtain rfl : outcome = .Done := hc
  exact ⟨_, by
    simp only [vm.operations.release, h1, h2, hv, hn, slice_update_eq _ n region hl, bind_ok,
      uncurry_apply_pair, kept_ok, branch_ok]
    rfl, fun y => by simp only [hb₁ _, hb₂ _]⟩

end Paths

/-- `operations.release` into an empty buffer, at any fault point: the step of the specification,
or its refusal. -/
theorem operations_release_spec (hU : Usize64) {buffer : objects.WriteSet} (audit : objects.Audit)
    (point : objects.FaultPoint) (h : s.Holds) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (hB : WriteSetRepr buffer .empty) (hG : TablesGiven tables base bits s (refOf process)) :
    vm.operations.release t regions rows tables base bits buffer audit process address point ⦃
      r t' back regions' rows' tables' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.release (refOf process) (word64 address) point.armed with
        | .Ok o, .ok (s', step) => Released regions regions' rows rows' tables tables' base bits
            buffer buffer' t' i address o s' step
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables
        | _, _ => False ⦄ := by
  obtain ⟨⟨c, t₁, rb⟩, e1, ⟨ht, hp⟩, k⟩ := spec_iff.1 (checks_release_spec (base := base)
    (bits := bits) (address := address) h hT hi hH hG)
  obtain rfl : t₁ = t := ht
  cases c with
  | Err e =>
    simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_err, branch_err,
      from_residual_err]
    rw [spec_ok, k point.armed]
    show _ ∧ _
    exact ⟨objectsKept_same audit (inPlace_handed hp) rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Ok c =>
  obtain ⟨⟨h1, h2, hc, H⟩, x, found, B⟩ := k
  obtain ⟨-, ho, hl⟩ := resolve_ok h h2
  have hl' := (fits_of_holds h hl ho).shape.rows
  have h3 : (s.spaceAt i).head.checkStarting (word64 address) = .ok x :=
    (checkStarting_ok hl').2 ⟨B.mem, B.start.trans (word64_toNat address).symm⟩
  have h4 := checkIdle_ok.2 hc
  have hs := region_fields B.region
  have hin : InRow regions rows address.val c.link.val :=
    ⟨(congrArg (Option.map fun q : vm.Row => q.start.val) B.row).trans
      (congrArg some (hs.1.symm.trans B.start)), B.used⟩
  have slot : process.slot.val = i := (refOf_slot_toNat process).symm.trans hi
  -- an armed point refuses after the checks
  have armed (hp : point.armed = true) :
      s.release (refOf process) (word64 address) point.armed = .error .injectedFault := by
    simp only [hp, State.release, h1, h2, h3, h4, Bind.bind, Except.bind]
    rfl
  -- the object table after a step that changes the space of the process alone
  have table {f : Space → Space} {t' : objects.ObjectTable} (k : tableOf t' = tableOf t₁) :
      tableOf t' = (s.changeSpace i f).kernel.table := k.trans hT
  have idle : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w) := fun w o =>
    nomatch hc.symm.trans o
  obtain ⟨n, e4, -, vn, hlen⟩ := read_link B.row
  have change r' := rewrite_rows (r := regions) (r' := r') (row' := c.region)
    (f := fun _ => begun x)
    hH.2.rows_eq hl' vn B.row B.used
    ⟨B.links.1, B.links.2.1, B.links.2.2⟩ (fun _ _ _ => B.begun)
  have first := rowAt_some B.row
  obtain ⟨link, region, used, cursor, outcome⟩ := c
  have out := B.outcome
  cases outcome with
  | Done => exact False.elim out
  | Planned =>
    obtain ⟨w, hn, hr⟩ := out
    obtain ⟨v, hv, vv⟩ := links_of_eq link region .Planned
    obtain ⟨⟨r, t', wb, ws', au⟩, e2, ⟨K, S⟩, ha, hok⟩ := spec_iff.1
      (write_empty hU t₁ audit process.slot v point hB)
    cases hp' : point.armed with
    | true =>
      rw [← hp', armed hp']
      obtain ⟨rfl, rfl⟩ := ha hp'
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, hv,
        e2, kept_err, branch_err, from_residual_err]
      rw [spec_ok]
      show _ ∧ _
      exact ⟨⟨repr_emptied ws', fun y => by simp only [hp _, K.in_place _], K.counts_eq,
        K.entries_eq, K.audit_eq⟩, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨rfl, ht'⟩ := hok hp'
      have hg : s.release (refOf process) (word64 address) false = .ok
          (s.changeSpace i (fun y => withCursor (marked x y) (some (.release w false))),
            .plan (.unmap (addressOf w.page))) :=
        release_iff.2 ⟨h1, i, h2, x, h3, h4, rfl, .inr ⟨w, hn, rfl⟩⟩
      have run : s.Running (refOf process) :=
        ⟨congrArg Except.isOk h2, by rw [hi]; exact (represents_iff.1 H).2.1⟩
      have hs' := release_holds h run hg
      have e := spaceAt_self (s := s) hl fun y =>
        withCursor (marked x y) (some (.release w false))
      have H' := represents_changeSpace (f := fun y => withCursor (marked x y)
        (some (.release w false))) H hl idle rfl rfl rfl rfl
      obtain ⟨o, tables', e5, st, bt⟩ := plan_ready hs' H' (cu := .release w false)
        (by rw [e]; rfl) hr
      obtain ⟨R1, R2, R3⟩ := change { regions with cursor } rfl rfl
      rw [← hs.1] at R1
      have keys : Staged buffer ws' 0 [itemKey i 0, itemKey i link.val] := by
        rw [vv] at S
        have q : ((linksOf link region .Planned).map (·.val)).eraseDups = [0, link.val] :=
          eraseDups_row first.1
        rw [q, slot] at S
        exact S
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, hv,
        e2, e4, slice_update_eq _ n region hlen, e5, given_eq]
      rw [spec_ok, hg]
      show _ ∧ _
      refine ⟨⟨K.emptied, fun y => by simp only [hp _, K.in_place _], K.counts_eq, K.entries_eq,
        K.audit_eq⟩, st, table ht', ⟨?_, ?_⟩, bt, link.val, hin, keys, ?_⟩
      · exact (Slice.set_val_eq rows n region ▸ List.length_set).trans hH.1
      · rw [e]
        exact ⟨R1, hH.2.slots_eq, cursorRepr_congr rfl R2 hr⟩
      · exact R3 i _ _ (.tail _ (.head _)) fun o => absurd (List.mem_cons_self) o
  | Stopped =>
    obtain ⟨hn, hd⟩ := out
    obtain ⟨⟨r, t', wb, ws', au⟩, e2, ⟨K, S⟩, ha, hok⟩ := spec_iff.1
      (write_empty hU t₁ audit process.slot (Array.make 4#usize [link, link, link, link]) point hB)
    cases hp' : point.armed with
    | true =>
      rw [← hp', armed hp']
      obtain ⟨rfl, rfl⟩ := ha hp'
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, e2,
        kept_err, branch_err, from_residual_err]
      rw [spec_ok]
      show _ ∧ _
      exact ⟨⟨repr_emptied ws', fun y => by simp only [hp _, K.in_place _], K.counts_eq,
        K.entries_eq, K.audit_eq⟩, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨rfl, ht'⟩ := hok hp'
      have hg : s.release (refOf process) (word64 address) false = .ok
          (s.changeSpace i (fun y => ended (begun x) (marked x y)), .again) :=
        release_iff.2 ⟨h1, i, h2, x, h3, h4, rfl, .inl ⟨hn, by rw [ite_eq_right hd]⟩⟩
      have e := spaceAt_self (s := s) hl (fun y => ended (begun x) (marked x y))
      obtain ⟨d1, d2, d3, d4, d5, -, -, d8⟩ := ended_eq (begun x) (marked x (s.spaceAt i))
      have H' := represents_changeSpace (f := fun y => ended (begun x) (marked x y)) H hl idle
        d5 d3 d2 d4
      obtain ⟨R1, R2, R3⟩ := change regions rfl rfl
      rw [← hs.1] at R1
      have keys : Staged buffer ws' 0 [itemKey i link.val] := by
        have q : [link.val, link.val, link.val, link.val].eraseDups = [link.val] := by
          simp [List.eraseDups_cons]
        have S : Staged buffer ws' 0
          ([link.val, link.val, link.val, link.val].eraseDups.map (itemKey process.slot.val)) := S
        rw [q, slot] at S
        exact S
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, e2,
        e4, slice_update_eq _ n region hlen]
      rw [spec_ok, hg]
      show _ ∧ _
      refine ⟨⟨K.emptied, fun y => by simp only [hp _, K.in_place _], K.counts_eq, K.entries_eq,
        K.audit_eq⟩, ⟨rfl, trivial⟩, table ht', ⟨?_, ?_⟩, between_idle H' (by rw [e]; exact d1),
        link.val, hin, keys, ?_⟩
      · exact (Slice.set_val_eq rows n region ▸ List.length_set).trans hH.1
      · rw [e]
        refine ⟨?_, fun k => by rw [d2]; exact hH.2.slots_eq k, ?_⟩
        · rw [d8, ite_eq_right (show ¬ ((begun x).pages ≤ _ ∨ (begun x).count = 0) from hd)]
          exact R1
        · rw [d1]
          exact cursorRepr_congr rfl R2 (hc ▸ hH.2.cursor_eq)
      · exact R3 i _ _ List.mem_cons_self fun _ => rfl
  | Released =>
    obtain ⟨hn, hd, hu⟩ := out
    obtain ⟨v, hv, vv⟩ := links_of_eq link region .Released
    obtain ⟨⟨r, t', wb, ws', au⟩, e2, ⟨K, S⟩, ha, hok⟩ := spec_iff.1
      (write_empty hU t₁ audit process.slot v point hB)
    cases hp' : point.armed with
    | true =>
      rw [← hp', armed hp']
      obtain ⟨rfl, rfl⟩ := ha hp'
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, hv,
        e2, kept_err, branch_err, from_residual_err]
      rw [spec_ok]
      show _ ∧ _
      exact ⟨⟨repr_emptied ws', fun y => by simp only [hp _, K.in_place _], K.counts_eq,
        K.entries_eq, K.audit_eq⟩, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨rfl, ht'⟩ := hok hp'
      have hg : s.release (refOf process) (word64 address) false = .ok
          (s.changeSpace i (fun y => ended (begun x) (marked x y)), .done) :=
        release_iff.2 ⟨h1, i, h2, x, h3, h4, rfl, .inl ⟨hn, by rw [ite_eq_left hd]⟩⟩
      have e := spaceAt_self (s := s) hl (fun y => ended (begun x) (marked x y))
      obtain ⟨d1, d2, d3, d4, d5, -, -, d8⟩ := ended_eq (begun x) (marked x (s.spaceAt i))
      have H' := represents_changeSpace (f := fun y => ended (begun x) (marked x y)) H hl idle
        d5 d3 d2 d4
      obtain ⟨⟨regions', rows'⟩, e5, l1, l2, l3, -, -, -, l6⟩ := spec_iff.1
        (leave_spec (r₁ := { regions with used }) (g := region) hH.2.rows_eq hl' B.row B.used
          B.links.2.1 B.links.2.2 rfl hu)
      have same : ((marked x (s.spaceAt i)).head.regions.filter (·.start != (begun x).start)) =
          (s.spaceAt i).head.regions.filter (·.start != found.start.val) := by
        rw [← hs.1]
        exact filter_change fun _ _ _ => rfl
      have rows_after : (ended (begun x) (marked x (s.spaceAt i))).head.regions =
          (s.spaceAt i).head.regions.filter (·.start != found.start.val) := by
        rw [d8, ite_eq_left (show (begun x).pages ≤ _ ∨ (begun x).count = 0 from hd), same]
      have keys : Staged buffer ws' 0 (borderKeys i rows link.val) := by
        rw [vv, slot] at S
        have q : (linksOf link region .Released).map (·.val) =
            [0, link.val, previousRow rows link.val, nextRow rows link.val] := by
          rw [(links_of B.row).1, (links_of B.row).2, ← B.links.2.1, ← B.links.2.2]
          rfl
        rw [q] at S
        exact S
      simp only [vm.operations.release, e1, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, hv,
        e2, e5]
      rw [spec_ok, hg]
      show _ ∧ _
      refine ⟨⟨K.emptied, fun y => by simp only [hp _, K.in_place _], K.counts_eq, K.entries_eq,
        K.audit_eq⟩, ⟨rfl, trivial⟩, table ht', ⟨l3.trans hH.1, ?_⟩,
        between_idle H' (by rw [e]; exact d1), link.val, hin, keys, ?_⟩
      · rw [e]
        refine ⟨by rw [rows_after]; exact l2, fun k => by rw [d2, l1]; exact hH.2.slots_eq k, ?_⟩
        have hC := hH.2.cursor_eq
        rw [hc] at hC
        rw [d1, l1]
        revert hC
        cases regions.cursor <;> exact id
      · rw [e]
        exact l6 i _ rows_after

/-- **The statement `Release`.** -/
theorem release_spec : Release := by
  intro hU t regions rows tables base bits buffer audit s process address i h hT hH hB hG
  obtain ⟨⟨r, t', back, regions', rows', tables', ws', au⟩, e, K, k⟩ := spec_iff.1
    (operations_release_spec (address := address) hU audit objects.FaultPoint.NONE h hT rfl hH hB
      hG)
  rw [none_armed] at k
  refine spec_iff.2 ⟨(r, t', handed t back, regions', rows', tables', ws', au), ?_,
    ⟨K.emptied, inPlace_handed K.in_place, K.counts_eq, K.entries_eq, K.audit_eq⟩, k⟩
  simp only [vm.release, e, bind_ok, uncurry_apply_pair]

end Krepi.Proofs.Vm.Refinement.EntryLemmas
