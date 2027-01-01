module

public import Krepi.Proofs.Vm.Refinement.LinksLemmas
public import Krepi.Proofs.Vm.Refinement.SetsLemmas
public import Krepi.Proofs.Vm.RangeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the rows of the region table

The walk of the rows is taken as a list of pairs of a link and its region (`Walked`), so that a
split of the regions is one of the links. On it rest the facts of the entries on the rows: the
row of a region, the number of the rows, and the writes. `join` and `leave` are one function up
to its arguments (`splice_spec`), and a row is written again in its place (`rewrite_rows`); each
comes with what stays of the rows (`RowsKept`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.Objects (Key)
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff u32_cast_usize_val)
open Krepi.Proofs.Vm.SlotLemmas (Rows holds_iff)
open Krepi.Proofs.Vm.RangeLemmas (eq_of_start)
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.RowsLemmas

variable {r r' : vm.Regions} {rows rows' : Slice vm.Row} {l : List Region}

/-- The rows of a process are at most 256. -/
theorem rows_le {s : State} (h : s.Holds) : s.rows ≤ 256 := by
  have hv : s.kernel.table.caps.valid = true := (holds_iff.1 h).1.kernel.1.1
  simp only [Krepi.Spec.Objects.Capacities.valid, Krepi.Spec.Objects.Record.check2,
    Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.2

/-! ## Small functions -/

theorem row_empty : vm.regions.Row.EMPTY.count = 0#u64 ∧ vm.regions.Row.EMPTY.progress = 0#u64 ∧
    vm.regions.Row.EMPTY.phase = .Live := by
  rw [vm.regions.Row.EMPTY]
  exact ⟨rfl, rfl, rfl⟩

/-- `index`: the number of the row of a link. -/
theorem index_spec (link : U32) (h : 0 < link.val) :
    vm.regions.index link ⦃ i => i.val + 1 = link.val ⦄ := by
  obtain ⟨i, hi, vi⟩ := spec_iff.1 (U32.sub_spec (x := link) (y := 1#u32) (by scalar_tac))
  refine spec_iff.2 ⟨UScalar.cast .Usize i, by rw [vm.regions.index, hi, bind_ok], ?_⟩
  rw [u32_cast_usize_val]
  scalar_tac

/-- `end_of`: the end of a region that lies within 64 bits. -/
theorem end_of_spec (row : vm.Row) (h : row.start.val + 4096 * row.pages.val < 2 ^ 64) :
    vm.regions.end_of row ⦃ e => e.val = row.start.val + 4096 * row.pages.val ⦄ := by
  obtain ⟨b, hb, vb⟩ :=
    spec_iff.1 (U64.mul_spec (x := row.pages) (y := 4096#u64) (by scalar_tac))
  have vb : b.val = row.pages.val * 4096 := vb
  obtain ⟨e, he, ve⟩ := spec_iff.1 (U64.add_spec (x := row.start) (y := b) (by scalar_tac))
  have ve : e.val = row.start.val + b.val := ve
  refine spec_iff.2 ⟨e, ?_, by omega⟩
  rw [vm.regions.end_of, page_size_eq, hb, bind_ok, he]

theorem is_pending_eq (p : vm.Phase) : vm.regions.is_pending p =
    ok (match p with | .Live => false | .Pending => true) := by cases p <;> rfl

theorem in_flight_eq (c : vm.Cursor) : vm.regions.in_flight c =
    ok (match c with | .None => false | _ => true) := by cases c <;> rfl

theorem in_flight_of {P : Pool} {c : vm.Cursor} {o : Option Cursor} (h : CursorRepr r rows P c o) :
    vm.regions.in_flight c = ok o.isSome := by
  rw [in_flight_eq]
  cases c <;> rcases o with _ | (_ | _ | _ | _ | _) <;> first | rfl | exact False.elim h

/-- `is_released`: whether the release of a region has passed its pages or its leaves. -/
theorem is_released_eq (row : vm.Row) : vm.regions.is_released row =
    ok (decide (row.pages.val ≤ row.progress.val ∨ row.count.val = 0)) := by
  rw [vm.regions.is_released]
  by_cases h : row.progress ≥ row.pages
  · rw [ite_eq_left h]
    exact congrArg ok (decide_eq_true (Or.inl h)).symm
  · rw [ite_eq_right h]
    exact congrArg ok (decide_eq_decide.2 ⟨fun e => .inr (congrArg UScalar.val e),
      fun o => UScalar.eq_of_val_eq (o.resolve_left h)⟩)

theorem regions_new_spec :
    vm.regions.Regions.new ⦃ r => ∀ rows p, RegionsRepr r rows .new p ⦄ := by
  have h : ∀ (n : Usize) (k : Nat), ¬ bitAt (Std.Array.repeat n 0#u64) k = true := fun n k o => by
    rw [bitAt, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate] at o
    split at o <;> exact Bool.false_ne_true ((Nat.zero_testBit _).symm.trans o)
  rw [vm.regions.Regions.new]
  exact spec_iff.2 ⟨_, rfl, fun rows p => ⟨⟨[], ⟨congrArg UScalar.val no_row_eq, rfl, rfl⟩, rfl,
    fun k => iff_of_false (h _ k) List.not_mem_nil⟩,
    fun k => iff_of_false (h _ k) List.not_mem_nil, trivial⟩⟩

/-! ## Single rows -/

/-- The region of a row, field by field, and that of the row with another count. -/
theorem region_fields {row : vm.Row} {x : Region} (h : regionOfRow row = some x) :
    x.start = row.start.val ∧ x.pages = row.pages.val ∧ x.count = row.count.val ∧
      x.progress = row.progress.val ∧ (x.isPending = true ↔ row.phase = .Pending) ∧
      ∀ n : U64, regionOfRow { row with count := n } = some { x with count := n.val } := by
  obtain ⟨start, pages, count, progress, phase, previous, next, unused⟩ := row
  cases phase with
  | Live =>
    change (if progress.val = 0 then
      some (⟨start.val, pages.val, count.val, .live⟩ : Region) else none) = some x at h
    by_cases h0 : progress.val = 0
    · rw [ite_eq_left h0] at h
      cases h
      exact ⟨rfl, rfl, rfl, h0.symm, ⟨fun o => absurd o Bool.false_ne_true, fun o => nomatch o⟩,
        fun n => show (if progress.val = 0 then
          some (⟨start.val, pages.val, n.val, .live⟩ : Region) else none) = _ from ite_eq_left h0⟩
    · rw [ite_eq_right h0] at h
      cases h
  | Pending =>
    change some (⟨start.val, pages.val, count.val, .pending progress.val⟩ : Region) = some x at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem rowAt_some {k : Nat} {row : vm.Row} (h : rowAt rows k = some row) :
    0 < k ∧ k ≤ rows.val.length := by
  cases k with
  | zero => exact nomatch (show (none : Option vm.Row) = some row from h)
  | succ k =>
    have h : rows.val[k]? = some row := h
    exact ⟨Nat.succ_pos k, (List.getElem?_eq_some_iff.1 h).1⟩

theorem links_of {k : Nat} {row : vm.Row} (h : rowAt rows k = some row) :
    nextRow rows k = row.next.val ∧ previousRow rows k = row.previous.val :=
  ⟨congrArg (fun o : Option vm.Row => o.elim 0 (·.next.val)) h,
    congrArg (fun o : Option vm.Row => o.elim 0 (·.previous.val)) h⟩

theorem rowAt_set {i : Usize} {link : Nat} (hi : i.val + 1 = link) (h : link ≤ rows.val.length)
    (row : vm.Row) (k : Nat) :
    rowAt (rows.set i row) k = if k = link then some row else rowAt rows k := by
  subst hi
  cases k with
  | zero => exact (ite_eq_right (show ¬ 0 = i.val + 1 by omega)).symm
  | succ k =>
    change (rows.set i row).val[k]? = if k + 1 = i.val + 1 then some row else rows.val[k]?
    rw [Slice.set_val_eq, List.getElem?_set]
    by_cases e : i.val = k
    · rw [ite_eq_left e, ite_eq_left (show i.val < rows.val.length from h),
        ite_eq_left (show k + 1 = i.val + 1 by omega)]
    · rw [ite_eq_right e, ite_eq_right (show ¬ k + 1 = i.val + 1 by omega)]

/-- The read of the row of a link, as every function makes it. -/
theorem read_row {α : Type} {link : U32} {row : vm.Row} (h : rowAt rows link.val = some row)
    (K : vm.Row → Result α) :
    (do let i ← vm.regions.index link
        let row ← Slice.index_usize rows i
        K row) = K row := by
  obtain ⟨i, hi, vi⟩ := spec_iff.1 (index_spec link (rowAt_some h).1)
  rw [← vi] at h
  have h : rows.val[i.val]? = some row := h
  obtain ⟨hl, hr⟩ := List.getElem?_eq_some_iff.1 h
  exact bind_of_eq hi (bind_of_eq ((slice_index_eq rows i hl).trans (congrArg ok hr)) rfl)

private theorem sub_one_add {k : Nat} (h : 0 < k) : k - 1 + 1 = k := Nat.sub_add_cancel h

/-! ## The walk as pairs -/

/-- `w` is the walk of the rows: the links in their order, each with the region of its row. -/
structure Walked (r : vm.Regions) (rows : Slice vm.Row) (w : List (Nat × Region)) : Prop where
  linked : Linked 0 r.first.val (nextRow rows) (previousRow rows) (w.map (·.1))
  held : ∀ e ∈ w, (rowAt rows e.1).bind regionOfRow = some e.2
  used : ∀ k, bitAt r.used k = true ↔ k + 1 ∈ w.map (·.1)

private theorem pairs_of {f : Nat → Option Region} : ∀ {links : List Nat} {l : List Region},
    links.map f = l.map some →
      ∃ w : List (Nat × Region), w.map (·.1) = links ∧ w.map (·.2) = l ∧ ∀ e ∈ w, f e.1 = some e.2
  | [], [], _ => ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | k :: _, x :: _, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨w, e1, e2, h3⟩ := pairs_of h2
    refine ⟨(k, x) :: w, congrArg (k :: ·) e1, congrArg (x :: ·) e2, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact h3 e he

theorem rowsRepr_iff : RowsRepr r rows l ↔ ∃ w, w.map (·.2) = l ∧ Walked r rows w := by
  constructor
  · rintro ⟨links, h1, h2, h3⟩
    obtain ⟨w, rfl, rfl, h4⟩ := pairs_of h2
    exact ⟨w, rfl, h1, h4, h3⟩
  · rintro ⟨w, rfl, h1, h2, h3⟩
    refine ⟨w.map (·.1), h1, ?_, h3⟩
    rw [List.map_map, List.map_map]
    exact List.map_congr_left h2

section Walk

variable {w : List (Nat × Region)}

theorem Walked.row (h : Walked r rows w) {e : Nat × Region} (he : e ∈ w) :
    0 < e.1 ∧ e.1 ≤ rows.val.length ∧ ∃ row, rowAt rows e.1 = some row ∧
      regionOfRow row = some e.2 := by
  obtain ⟨row, h1, h2⟩ := Option.bind_eq_some_iff.1 (h.held e he)
  exact ⟨(rowAt_some h1).1, (rowAt_some h1).2, row, h1, h2⟩

/-- The rows of the walk are in use and hold their regions. -/
theorem Walked.inRow (h : Walked r rows w) {e : Nat × Region} (he : e ∈ w) :
    InRow r rows e.2.start e.1 := by
  obtain ⟨h0, -, row, h1, h2⟩ := h.row he
  refine ⟨(congrArg (Option.map fun q : vm.Row => q.start.val) h1).trans
    (congrArg some (region_fields h2).1.symm), (h.used _).2 ?_⟩
  rw [sub_one_add h0]
  exact List.mem_map.2 ⟨e, he, rfl⟩

/-- A row in use is one of the walk. -/
theorem Walked.of_inRow (h : Walked r rows w) {a k : Nat} (hi : InRow r rows a k) :
    ∃ e ∈ w, e.1 = k ∧ e.2.start = a := by
  obtain ⟨row, h1, h2⟩ := Option.map_eq_some_iff.1 hi.1
  have hm := (h.used _).1 hi.2
  rw [sub_one_add (rowAt_some h1).1] at hm
  obtain ⟨e, he, h3⟩ := List.mem_map.1 hm
  obtain ⟨-, -, row', h4, h5⟩ := h.row he
  rw [h3, h1] at h4
  cases h4
  exact ⟨e, he, h3, (region_fields h5).1.trans h2⟩

private theorem starts_nodup (hl : Rows l) : (l.map (·.start)).Nodup :=
  List.pairwise_map.2 (hl.apart.imp_of_mem fun {a b} ha _ o e => by
    have h1 := (hl.shape a ha).2.1
    have e : a.start = b.start := e
    simp only [Region.stop, PAGE_SIZE] at o
    omega)

theorem Walked.nodup (h : Walked r rows w) (hl : Rows (w.map (·.2))) : (w.map (·.1)).Nodup := by
  have hs := List.pairwise_map.1 (List.pairwise_map.1 (starts_nodup hl))
  refine List.pairwise_map.2 (hs.imp_of_mem fun {a b} ha hb o e => o ?_)
  have e : a.1 = b.1 := e
  have k := h.held a ha
  rw [e, h.held b hb] at k
  exact congrArg Region.start (Option.some.inj k).symm

/-- A start names one pair of the walk. -/
private theorem pair_eq (hl : Rows (w.map (·.2))) {e e' : Nat × Region} (he : e ∈ w)
    (he' : e' ∈ w) (o : e.2.start = e'.2.start) : e = e' := by
  have h := List.pairwise_iff_getElem.1 (List.pairwise_map.1 (List.pairwise_map.1
    (starts_nodup hl)))
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he'
  rcases Nat.lt_trichotomy m n with c | c | c
  · exact absurd o (h m n hm hn c)
  · simp only [c]
  · exact absurd o.symm (h n m hn hm c)

/-- The links of the walk are numbers of rows plus 1. -/
theorem Walked.subset (h : Walked r rows w) :
    w.map (·.1) ⊆ List.range' 1 rows.val.length := fun k hk => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  obtain ⟨h0, h1, -⟩ := h.row he
  exact List.mem_range'_1.2 ⟨h0, by omega⟩

end Walk

theorem rowsRepr_congr (hu : r'.used = r.used) (hf : r'.first = r.first)
    (h : RowsRepr r rows l) : RowsRepr r' rows l := by
  rw [RowsRepr, hu, hf]
  exact h

theorem inRow_exists (hR : RowsRepr r rows l) {x : Region} (hx : x ∈ l) :
    ∃ link, InRow r rows x.start link := by
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact ⟨e.1, hw.inRow he⟩

/-- The row in use that holds the start of a region of the table holds that region. -/
theorem inRow_row (hR : RowsRepr r rows l) (hl : Rows l) {x : Region} (hx : x ∈ l) {link : Nat}
    (hi : InRow r rows x.start link) : 0 < link ∧ link ≤ rows.val.length ∧
      ∃ row, rowAt rows link = some row ∧ regionOfRow row = some x := by
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  obtain ⟨e, he, rfl, hs⟩ := hw.of_inRow hi
  have hx : e.2 = x := eq_of_start hl (List.mem_map.2 ⟨e, he, rfl⟩) hx hs
  subst hx
  exact hw.row he

/-- A start is in one row. -/
theorem inRow_inj (hR : RowsRepr r rows l) (hl : Rows l) {a k k' : Nat} (h : InRow r rows a k)
    (h' : InRow r rows a k') : k = k' := by
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  obtain ⟨e, he, h1, h2⟩ := hw.of_inRow h
  obtain ⟨e', he', h3, h4⟩ := hw.of_inRow h'
  rw [← h1, ← h3, pair_eq hl he he' (h2.trans h4.symm)]

theorem rows_length (hR : RowsRepr r rows l) (hl : Rows l) : l.length ≤ rows.val.length := by
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  have h := (hw.nodup hl).length_le_of_subset hw.subset
  simpa only [List.length_map, List.length_range'] using h

/-- Every row is in use exactly when the regions are as many as the rows. -/
theorem rows_full (hR : RowsRepr r rows l) (hl : Rows l) :
    (∀ k < rows.val.length, bitAt r.used k = true) ↔ rows.val.length ≤ l.length := by
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  have hd : (List.range' 1 rows.val.length).Nodup := List.nodup_range'
  constructor
  · intro h
    have hs : List.range' 1 rows.val.length ⊆ w.map (·.1) := fun k hk => by
      obtain ⟨h0, h1⟩ := List.mem_range'_1.1 hk
      have hm := (hw.used (k - 1)).1 (h _ (by omega))
      rwa [sub_one_add h0] at hm
    have h := hd.length_le_of_subset hs
    simpa only [List.length_map, List.length_range'] using h
  · intro h k hk
    have hp := ((hw.nodup hl).subperm hw.subset).perm_of_length_le
      (by simpa only [List.length_map, List.length_range'] using h)
    exact (hw.used k).2 (hp.mem_iff.2 (List.mem_range'_1.2 ⟨Nat.succ_pos k, by omega⟩))

/-! ## The cursor and the VM head -/

/-- The cursor after a write of the rows that leaves each region in its row. -/
theorem cursorRepr_congr {P P' : Pool} {c : vm.Cursor} {o : Option Cursor} (hb : P'.base = P.base)
    (hi : ∀ a k, InRow r rows a k → InRow r' rows' a k) (h : CursorRepr r rows P c o) :
    CursorRepr r' rows' P' c o := by
  have ha : ∀ f, P.addressOf f = P'.addressOf f := fun f =>
    congrArg (fun b : UInt64 => b.toNat + PAGE_SIZE * f) hb.symm
  have hw : ∀ c w, WorkRepr r rows P c w → WorkRepr r' rows' P' c w :=
    fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨hi _ _ h1, h2, h3, h4.trans (ha _)⟩
  cases c <;> rcases o with _ | (_ | _ | _ | _ | _) <;>
    first
    | exact trivial
    | exact False.elim h
    | exact hw _ _ h
    | exact ⟨hw _ _ (And.left h), And.right h⟩
    | exact ⟨(And.left h).trans (ha _), And.right h⟩

/-- The VM head with another cursor. -/
theorem headRepr_cursor {s s' : State} {i : Nat} {cu : vm.Cursor} {o : Option Cursor}
    (H : HeadRepr r rows s i) (hr : s'.rows = s.rows)
    (hh : (s'.spaceAt i).head = { (s.spaceAt i).head with cursor := o })
    (hc : CursorRepr r rows s'.pool cu o) : HeadRepr { r with cursor := cu } rows s' i := by
  refine ⟨H.1.trans hr.symm, ?_⟩
  rw [hh]
  exact ⟨rowsRepr_congr rfl rfl H.2.rows_eq, H.2.slots_eq,
    cursorRepr_congr rfl (fun _ _ k => k) hc⟩

/-- What an entry leaves of the rows when it writes the VM head alone. -/
theorem rowsKept_head {i : Nat} {h : Regions} {keys : List Key} (hk : itemKey i 0 ∈ keys)
    (hp : ∀ x ∈ h.regions, ∀ k, InRow r rows x.start k → InRow r' rows x.start k) :
    RowsKept i r r' rows rows h keys :=
  ⟨rfl, fun _ _ => rfl, fun o => absurd hk o, hp⟩

/-! ## The two links of a row -/

/-- A write through the borrow of the row of a link. -/
private theorem borrow_row {link : U32} (h0 : 0 < link.val) (h : link.val ≤ rows.val.length)
    (f : vm.Row → vm.Row) : ∃ rows' : Slice vm.Row,
      (∀ {α : Type} (K : Slice vm.Row → Result α),
        (do let i ← vm.regions.index link
            let (row, back) ← Slice.index_mut_usize rows i
            K (back (f row))) = K rows') ∧
      rows'.val.length = rows.val.length ∧
      ∀ k, rowAt rows' k = (rowAt rows k).map fun row => if k = link.val then f row else row := by
  obtain ⟨i, hi, vi⟩ := spec_iff.1 (index_spec link h0)
  have hl : i.val < rows.val.length := by omega
  have hm : Slice.index_mut_usize rows i = ok (rows.val[i.val], rows.set i) := by
    obtain ⟨⟨x, back⟩, hx, rfl, rfl⟩ := spec_iff.1 (Slice.index_mut_usize_spec rows i hl)
    exact hx
  refine ⟨rows.set i (f rows.val[i.val]), fun K => bind_of_eq hi (bind_of_eq hm rfl),
    by rw [Slice.set_val_eq, List.length_set], fun k => ?_⟩
  rw [rowAt_set vi h]
  by_cases e : k = link.val
  · have hr : rowAt rows k = some rows.val[i.val] := by
      rw [e, ← vi]
      exact List.getElem?_eq_getElem hl
    rw [ite_eq_left e, hr]
    exact congrArg some (ite_eq_left e).symm
  · rw [ite_eq_right e]
    cases rowAt rows k with
    | none => rfl
    | some row => exact congrArg some (ite_eq_right e).symm

/-- `set_next`: the link after the row of `link`, or the first row when `link` is no row. -/
theorem set_next_spec {link : U32} (h : link.val ≤ rows.val.length) (A : U32) :
    vm.regions.set_next r rows link A ⦃ r' rows' =>
      r' = { r with first := if link.val = 0 then A else r.first } ∧
      rows'.val.length = rows.val.length ∧ ∀ k, rowAt rows' k = (rowAt rows k).map fun row =>
        if k = link.val then { row with next := A } else row ⦄ := by
  rw [vm.regions.set_next, no_row_eq]
  by_cases h0 : link.val = 0
  · have e : link = 0#u32 := UScalar.eq_of_val_eq h0
    refine spec_iff.2 ⟨({ r with first := A }, rows), ite_eq_left e, ?_, rfl, fun k => ?_⟩
    · exact congrArg (fun a => ({ r with first := a } : vm.Regions)) (ite_eq_left h0).symm
    · by_cases c : k = link.val
      · rw [c, h0]
        rfl
      · cases rowAt rows k with
        | none => rfl
        | some row => exact congrArg some (ite_eq_right c).symm
  · obtain ⟨rows', e, hn, hr⟩ :=
      borrow_row (Nat.pos_of_ne_zero h0) h fun row => { row with next := A }
    refine spec_iff.2 ⟨(r, rows'), ?_, ?_, hn, hr⟩
    · rw [ite_eq_right (show ¬ link = 0#u32 from fun o => h0 (congrArg UScalar.val o))]
      exact e fun rows1 => ok (r, rows1)
    · exact congrArg (fun a => ({ r with first := a } : vm.Regions)) (ite_eq_right h0).symm

/-- `set_previous`: the link before the row of `link`, when `link` is a row. -/
theorem set_previous_spec {link : U32} (h : link.val ≤ rows.val.length) (B : U32) :
    vm.regions.set_previous rows link B ⦃ rows' =>
      rows'.val.length = rows.val.length ∧ ∀ k, rowAt rows' k = (rowAt rows k).map fun row =>
        if k = link.val then { row with previous := B } else row ⦄ := by
  rw [vm.regions.set_previous, no_row_eq]
  by_cases h0 : link.val = 0
  · have e : ¬ (link != 0#u32) = true := fun o => bne_iff_ne.1 o (UScalar.eq_of_val_eq h0)
    refine spec_iff.2 ⟨rows, ite_eq_right e, rfl, fun k => ?_⟩
    by_cases c : k = link.val
    · rw [c, h0]
      rfl
    · cases rowAt rows k with
      | none => rfl
      | some row => exact congrArg some (ite_eq_right c).symm
  · obtain ⟨rows', e, hn, hr⟩ :=
      borrow_row (Nat.pos_of_ne_zero h0) h fun row => { row with previous := B }
    refine spec_iff.2 ⟨rows', ?_, hn, hr⟩
    have k : (link != 0#u32) = true := bne_iff_ne.2 fun o => h0 (congrArg UScalar.val o)
    rw [ite_eq_left k]
    exact e ok

/-! ## The splice -/

private theorem two_links {c d : Prop} [ic : Decidable c] [jd : Decidable d] (A B : U32)
    (row : vm.Row) :
    (if d then { (if c then { row with next := A } else row) with previous := B }
      else if c then { row with next := A } else row) =
    ({ row with
        next := if c then A else row.next
        previous := if d then B else row.previous } : vm.Row) := by
  cases ic <;> cases jd <;> rfl

/-- What `join` and `leave` do: the row of `link` becomes `row₀`, and the rows before and after
it are linked to `A` and `B`. -/
theorem splice_spec {link p n : U32} (hk : 0 < link.val ∧ link.val ≤ rows.val.length)
    (hp : p.val ≤ rows.val.length ∧ p.val ≠ link.val)
    (hn : n.val ≤ rows.val.length ∧ n.val ≠ link.val) (row₀ : vm.Row) (A B : U32) :
    (do let i ← vm.regions.index link
        let rows1 ← Slice.update rows i row₀
        let (r1, rows2) ← vm.regions.set_next r rows1 p A
        let rows3 ← vm.regions.set_previous rows2 n B
        ok (r1, rows3)) ⦃ r' rows' =>
      r' = { r with first := if p.val = 0 then A else r.first } ∧
      rows'.val.length = rows.val.length ∧ rowAt rows' link.val = some row₀ ∧
      ∀ k, k ≠ link.val → rowAt rows' k = (rowAt rows k).map fun row =>
        { row with
          next := if k = p.val then A else row.next
          previous := if k = n.val then B else row.previous } ⦄ := by
  obtain ⟨i, hi, vi⟩ := spec_iff.1 (index_spec link hk.1)
  have hu := slice_update_eq rows i row₀ (show i.val < rows.val.length by omega)
  have h1 : (rows.set i row₀).val.length = rows.val.length := by
    rw [Slice.set_val_eq, List.length_set]
  obtain ⟨⟨r1, rows2⟩, e2, a1, a2, a3⟩ := spec_iff.1 (set_next_spec (r := r)
    (rows := rows.set i row₀) (link := p) (by rw [h1]; exact hp.1) A)
  obtain ⟨rows3, e3, b2, b3⟩ := spec_iff.1 (set_previous_spec (rows := rows2) (link := n)
    (by rw [a2, h1]; exact hn.1) B)
  have h3 : ∀ k, rowAt rows3 k = ((rowAt (rows.set i row₀) k).map fun row =>
      if k = p.val then { row with next := A } else row).map fun row =>
        if k = n.val then { row with previous := B } else row := fun k => by rw [b3, a3]
  refine spec_iff.2 ⟨(r1, rows3), bind_of_eq hi (bind_of_eq hu (bind_of_eq e2 (bind_of_eq e3 rfl))),
    a1, b2.trans (a2.trans h1), ?_, fun k hk' => ?_⟩
  · rw [h3, rowAt_set vi hk.2, ite_eq_left (show link.val = link.val from rfl)]
    exact congrArg some ((ite_eq_right (Ne.symm hn.2)).trans (ite_eq_right (Ne.symm hp.2)))
  · rw [h3, rowAt_set vi hk.2, ite_eq_right hk']
    cases rowAt rows k with
    | none => rfl
    | some row => exact congrArg some (two_links (c := k = p.val) (d := k = n.val) A B row)

/-- The walk after a splice, with `m'` in place of `m`. -/
private theorem walked_splice {a m m' b : List (Nat × Region)} {p n : Nat} {A B : U32}
    (h : Walked r rows (a ++ m ++ b)) (nd : (a.map (·.1) ++ b.map (·.1)).Nodup)
    (hp : p = (a.map (·.1)).getLastD 0) (hn : n = (b.map (·.1)).headD 0)
    (hA : A.val = (m'.map (·.1) ++ b.map (·.1)).headD 0)
    (hB : B.val = (a.map (·.1) ++ m'.map (·.1)).getLastD 0)
    (hf : r'.first.val = if p = 0 then A.val else r.first.val)
    (hk : ∀ e ∈ a ++ b, rowAt rows' e.1 = (rowAt rows e.1).map fun row =>
      { row with
        next := if e.1 = p then A else row.next
        previous := if e.1 = n then B else row.previous })
    (hs : Seg (nextRow rows') (previousRow rows') p (m'.map (·.1)) n)
    (hm : ∀ e ∈ m', (rowAt rows' e.1).bind regionOfRow = some e.2)
    (hu : ∀ k, bitAt r'.used k = true ↔ k + 1 ∈ (a ++ m' ++ b).map (·.1)) :
    Walked r' rows' (a ++ m' ++ b) := by
  have hab : ∀ e ∈ a ++ b, e ∈ a ++ m ++ b := fun e he => (List.mem_append.1 he).elim
    (fun o => List.mem_append_left _ (List.mem_append_left _ o)) (List.mem_append_right _)
  have hl : Linked 0 r.first.val (nextRow rows) (previousRow rows)
      (a.map (·.1) ++ m.map (·.1) ++ b.map (·.1)) := by
    have o := h.linked
    rwa [List.map_append, List.map_append] at o
  have old : ∀ e ∈ a ++ b, (rowAt rows' e.1).bind regionOfRow = some e.2 := fun e he => by
    obtain ⟨-, -, row, h1, h2⟩ := h.row (hab e he)
    rw [hk e he, h1]
    exact h2
  have key : ∀ x ∈ a.map (·.1) ++ b.map (·.1),
      nextRow rows' x = (if x = p then A.val else nextRow rows x) ∧
        previousRow rows' x = if x = n then B.val else previousRow rows x := by
    intro x hx
    rw [← List.map_append] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, row, h1, -⟩ := h.row (hab e he)
    have h2 := hk e he
    rw [h1] at h2
    obtain ⟨k1, k2⟩ := links_of h2
    rw [(links_of h1).1, (links_of h1).2]
    exact ⟨k1.trans (apply_ite (fun o : U32 => o.val) (e.1 = p) A row.next),
      k2.trans (apply_ite (fun o : U32 => o.val) (e.1 = n) B row.previous)⟩
  have h0 : 0 ∉ a.map (·.1) ++ b.map (·.1) := fun o => by
    rw [← List.map_append] at o
    obtain ⟨e, he, e0⟩ := List.mem_map.1 o
    have := (h.row (hab e he)).1
    omega
  subst hp hn
  refine ⟨?_, fun e he => ?_, hu⟩
  · rw [List.map_append, List.map_append]
    refine linked_splice hl nd h0 hs ?_ ?_ ?_
    · rw [← hA]
      exact hf
    · rw [← hA]
      exact fun x hx => (key x hx).1
    · rw [← hB]
      exact fun x hx => (key x hx).2
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact old e (List.mem_append_left _ he)
      · exact hm e he
    · exact old e (List.mem_append_right _ he)

/-- The links at the two sides of a gap of the walk: 0, or links of its rows. -/
private theorem sides_bound {a b : List (Nat × Region)} {link N : Nat} (hk : 0 < link)
    (h : ∀ e ∈ a ++ b, e.1 ≤ N ∧ e.1 ≠ link) :
    ((a.map (·.1)).getLastD 0 ≤ N ∧ (a.map (·.1)).getLastD 0 ≠ link) ∧
      (b.map (·.1)).headD 0 ≤ N ∧ (b.map (·.1)).headD 0 ≠ link := by
  have k : ∀ c, (c = 0 ∨ c ∈ a.map (·.1) ++ b.map (·.1)) → c ≤ N ∧ c ≠ link := by
    rintro c (rfl | hc)
    · exact ⟨Nat.zero_le _, Nat.ne_of_lt hk⟩
    · rw [← List.map_append] at hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      exact h e he
  exact ⟨k _ ((last_cases _ 0).imp_right (List.mem_append_left _)),
    k _ ((head_cases _ 0).imp_right (List.mem_append_right _))⟩

/-- A row that is not among the written ones of a splice is as it was. -/
private theorem others_kept {i k link p n : Nat} {A B : U32}
    (h : itemKey i (k + 1) ∉ [0, link, p, n].eraseDups.map (itemKey i))
    (hk : ∀ k, k ≠ link → rowAt rows' k = (rowAt rows k).map fun row =>
      { row with
        next := if k = p then A else row.next
        previous := if k = n then B else row.previous }) : rows'.val[k]? = rows.val[k]? := by
  have hm : ∀ c ∈ [0, link, p, n], k + 1 ≠ c := fun c hc o =>
    h (List.mem_map.2 ⟨c, List.mem_eraseDups.2 hc, by rw [o]⟩)
  have h1 := hm link (.tail _ (.head _))
  have h2 := hm p (.tail _ (.tail _ (.head _)))
  have h3 := hm n (.tail _ (.tail _ (.tail _ (.head _))))
  have o := hk (k + 1) h1
  simp only [h2, h3, ↓reduceIte] at o
  have o : rowAt rows' (k + 1) = rowAt rows (k + 1) :=
    o.trans (by cases rowAt rows (k + 1) <;> rfl)
  exact o

private theorem head_mem (i link : Nat) : itemKey i 0 ∈ borderKeys i rows link :=
  List.mem_map.2 ⟨0, List.mem_eraseDups.2 (.head _), rfl⟩

/-! ## A region joins the table -/

theorem insertRegion_append {x : Region} {b : List Region} : ∀ {a : List Region},
    (∀ y ∈ a, y.start < x.start) → (∀ y ∈ b, x.start < y.start) →
      insertRegion x (a ++ b) = a ++ x :: b
  | [], _, hb => by
    cases b with
    | nil => rfl
    | cons y t =>
      change insertRegion x (y :: t) = x :: y :: t
      rw [insertRegion, ite_eq_left (hb y (.head _))]
  | y :: t, ha, hb => by
    change insertRegion x (y :: (t ++ b)) = y :: (t ++ x :: b)
    rw [insertRegion, ite_eq_right (Nat.lt_asymm (ha y (.head _))),
      insertRegion_append (fun z hz => ha z (.tail _ hz)) hb]

/-- The place of a new region from `start`: between the rows of the links `p` and `n`. -/
def Gap (r : vm.Regions) (rows : Slice vm.Row) (l : List Region) (start p n : Nat) : Prop :=
  ∃ a b : List (Nat × Region), Walked r rows (a ++ b) ∧ (a ++ b).map (·.2) = l ∧
    p = (a.map (·.1)).getLastD 0 ∧ n = (b.map (·.1)).headD 0 ∧
    (∀ e ∈ a, e.2.start < start) ∧ ∀ e ∈ b, start < e.2.start

/-- `join`: the region of the row `g` joins the table at its place, in the free row of `link`,
which the caller has put into the set of the rows in use. -/
theorem join_spec {link : U32} {g : vm.Row} {x : Region} {r₁ : vm.Regions}
    (hg : Gap r rows l x.start g.previous.val g.next.val) (hl : Rows l)
    (hx : regionOfRow g = some x) (hk : 0 < link.val ∧ link.val ≤ rows.val.length)
    (free : bitAt r.used (link.val - 1) = false) (h1 : r₁.first = r.first)
    (hu : ∀ k, bitAt r₁.used k = (bitAt r.used k || decide (k = link.val - 1))) :
    vm.regions.join r₁ rows link g ⦃ r' rows' =>
      r' = { r₁ with first := r'.first } ∧ RowsRepr r' rows' (insertRegion x l) ∧
      InRow r' rows' x.start link.val ∧
      (∀ i, borderKeys i rows' link.val =
        [0, link.val, g.previous.val, g.next.val].eraseDups.map (itemKey i)) ∧
      ∀ i (h : Regions), h.regions = insertRegion x l →
        RowsKept i r r' rows rows' h (borderKeys i rows' link.val) ⦄ := by
  obtain ⟨a, b, hw, rfl, hp, hn, ha, hb⟩ := hg
  have hne : ∀ e ∈ a ++ b, e.1 ≠ link.val := fun e he o => by
    have k := (hw.inRow he).2
    rw [o, free] at k
    cases k
  obtain ⟨hp', hn'⟩ := sides_bound (N := rows.val.length) hk.1 fun e he =>
    ⟨(hw.row he).2.1, hne e he⟩
  rw [← hp] at hp'
  rw [← hn] at hn'
  obtain ⟨⟨r', rows'⟩, e, a1, a2, a3, a4⟩ :=
    spec_iff.1 (splice_spec (r := r₁) hk hp' hn' g link link)
  have hu' : r'.used = r₁.used := by rw [a1]
  have hw' : Walked r' rows' (a ++ [(link.val, x)] ++ b) := by
    refine walked_splice (m := []) (A := link) (B := link) (p := g.previous.val)
      (n := g.next.val) (by rw [List.append_nil]; exact hw)
      (by rw [← List.map_append]; exact hw.nodup hl) hp hn rfl
      (last_append (a.map fun e : Nat × Region => e.1) [link.val] 0).symm ?_
      (fun e he => a4 e.1 (hne e he))
      ⟨(links_of a3).2, (links_of a3).1, trivial⟩ (fun e he => ?_) fun k => ?_
    · rw [a1, ← h1]
      exact apply_ite (fun o : U32 => o.val) (g.previous.val = 0) link r₁.first
    · cases List.mem_singleton.1 he
      exact (congrArg (Option.bind · regionOfRow) a3).trans hx
    · have hk1 : k = link.val - 1 ↔ k + 1 = link.val := by omega
      rw [hu', hu, Bool.or_eq_true, hw.used, decide_eq_true_eq, hk1]
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton]
      exact or_right_comm
  have hi : (a ++ [(link.val, x)] ++ b).map (·.2) = insertRegion x ((a ++ b).map (·.2)) := by
    have hi : insertRegion x (a.map (·.2) ++ b.map (·.2)) = a.map (·.2) ++ x :: b.map (·.2) :=
      insertRegion_append
        (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact ha e he)
        (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hb e he)
    rw [List.map_append, List.map_append, List.map_append, hi]
    exact List.append_assoc _ _ _
  have hkeys : ∀ i, borderKeys i rows' link.val =
      [0, link.val, g.previous.val, g.next.val].eraseDups.map (itemKey i) := fun i => by
    rw [borderKeys, (links_of a3).1, (links_of a3).2]
  refine spec_iff.2 ⟨(r', rows'), by rw [vm.regions.join]; exact e, by rw [a1],
    rowsRepr_iff.2 ⟨_, hi, hw'⟩,
    hw'.inRow (e := (link.val, x)) (List.mem_append_left _ (List.mem_append_right _ (.head _))),
    hkeys, fun i h _ => ⟨a2, fun k o => ?_, fun o => absurd (head_mem i _) o, fun y _ m o => ?_⟩⟩
  · rw [hkeys] at o
    exact others_kept o a4
  · obtain ⟨e, he, rfl, hs⟩ := hw.of_inRow o
    rw [← hs]
    exact hw'.inRow ((List.mem_append.1 he).elim
      (fun o => List.mem_append_left _ (List.mem_append_left _ o)) (List.mem_append_right _))

/-! ## A region leaves the table -/

/-- `leave`: the region of the row of `link` leaves the table, and the row is empty. The caller
has taken the row out of the set of the rows in use, and `g` has the links of the row. -/
theorem leave_spec {link : U32} {row g : vm.Row} {r₁ : vm.Regions} (hR : RowsRepr r rows l)
    (hl : Rows l) (hrow : rowAt rows link.val = some row)
    (hb : bitAt r.used (link.val - 1) = true) (hp : g.previous = row.previous)
    (hn : g.next = row.next) (h1 : r₁.first = r.first)
    (hu : ∀ k, bitAt r₁.used k = (bitAt r.used k ^^ decide (k = link.val - 1))) :
    vm.regions.leave r₁ rows link g ⦃ r' rows' =>
      r' = { r₁ with first := r'.first } ∧
      RowsRepr r' rows' (l.filter (·.start != row.start.val)) ∧
      rows'.val.length = rows.val.length ∧
      (∀ i k, itemKey i (k + 1) ∉ borderKeys i rows link.val →
        rows'.val[k]? = rows.val[k]?) ∧
      (∀ y ∈ l, y.start ≠ row.start.val → ∀ m, InRow r rows y.start m →
        InRow r' rows' y.start m) ∧
      ∀ i (h : Regions), h.regions = l.filter (·.start != row.start.val) →
        RowsKept i r r' rows rows' h (borderKeys i rows link.val) ⦄ := by
  have hk := rowAt_some hrow
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  obtain ⟨⟨k, x⟩, hmem, hk', hs⟩ := hw.of_inRow (a := row.start.val) (k := link.val)
    ⟨congrArg (Option.map fun q : vm.Row => q.start.val) hrow, hb⟩
  obtain rfl : k = link.val := hk'
  have hs : x.start = row.start.val := hs
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
  have hnd := hw.nodup hl
  have hseg := (linked_iff.1 hw.linked).2
  rw [List.map_append, List.map_cons] at hnd hseg
  obtain ⟨hx, nd⟩ := List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hnd)
  have hx : link.val ∉ a.map (·.1) ++ b.map (·.1) := hx
  obtain ⟨s1, s2⟩ := seg_mem hseg
  have hp0 : g.previous.val = (a.map (·.1)).getLastD 0 := by
    rw [hp, ← (links_of hrow).2]
    exact s1
  have hn0 : g.next.val = (b.map (·.1)).headD 0 := by
    rw [hn, ← (links_of hrow).1]
    exact s2
  have hin : ∀ e ∈ a ++ b, e ∈ a ++ (link.val, x) :: b := fun e he => (List.mem_append.1 he).elim
    (List.mem_append_left _) fun o => List.mem_append_right _ (.tail _ o)
  have hne : ∀ e ∈ a ++ b, e.1 ≠ link.val := fun e he o => hx (by
    rw [← o, ← List.map_append]
    exact List.mem_map.2 ⟨e, he, rfl⟩)
  have hsne : ∀ e ∈ a ++ b, e.2.start ≠ row.start.val := fun e he o =>
    hne e he (congrArg Prod.fst (pair_eq hl (hin e he) hmem (o.trans hs.symm)))
  obtain ⟨hp', hn'⟩ := sides_bound (N := rows.val.length) hk.1 fun e he =>
    ⟨(hw.row (hin e he)).2.1, hne e he⟩
  rw [← hp0] at hp'
  rw [← hn0] at hn'
  obtain ⟨⟨r', rows'⟩, e, a1, a2, -, a4⟩ :=
    spec_iff.1 (splice_spec (r := r₁) hk hp' hn' vm.regions.Row.EMPTY g.next g.previous)
  have hu' : r'.used = r₁.used := by rw [a1]
  have hw' : Walked r' rows' (a ++ [] ++ b) := by
    refine walked_splice (m := [(link.val, x)]) (A := g.next) (B := g.previous)
      (p := g.previous.val) (n := g.next.val) (by rw [List.append_assoc]; exact hw) nd hp0 hn0 hn0
      (by rw [List.map_nil, List.append_nil]; exact hp0) ?_ (fun e he => a4 e.1 (hne e he))
      trivial (fun _ o => nomatch o) fun k => ?_
    · rw [a1, ← h1]
      exact apply_ite (fun o : U32 => o.val) (g.previous.val = 0) g.next r₁.first
    · rw [hu', hu, List.append_nil, List.map_append]
      by_cases c : k = link.val - 1
      · subst c
        rw [hb, decide_eq_true (rfl : link.val - 1 = link.val - 1), sub_one_add hk.1]
        exact iff_of_false (by decide) hx
      · have c' : ¬ k + 1 = link.val := by omega
        rw [decide_eq_false c, Bool.xor_false, hw.used]
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, c', false_or]
  have hf : ((a ++ (link.val, x) :: b).map (·.2)).filter (·.start != row.start.val) =
      (a ++ [] ++ b).map fun e : Nat × Region => e.2 := by
    have k : ∀ c : List (Nat × Region), (∀ e ∈ c, e ∈ a ++ b) →
        (c.map (·.2)).filter (·.start != row.start.val) = c.map (·.2) := fun c hc =>
      List.filter_eq_self.2 fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact bne_iff_ne.2 (hsne e (hc e he))
    have c : ¬ (x.start != row.start.val) = true := fun o => bne_iff_ne.1 o hs
    have kb : (((link.val, x) :: b).map (·.2)).filter (·.start != row.start.val) = b.map (·.2) :=
      List.filter_cons.trans ((ite_eq_right c).trans (k b fun _ => List.mem_append_right _))
    have ka := k a fun _ => List.mem_append_left _
    rw [List.map_append, List.filter_append, ka, kb, List.append_nil, List.map_append]
  have hkeys : ∀ i, borderKeys i rows link.val =
      [0, link.val, g.previous.val, g.next.val].eraseDups.map (itemKey i) := fun i => by
    rw [borderKeys, (links_of hrow).1, (links_of hrow).2, hp, hn]
  have others : ∀ i k, itemKey i (k + 1) ∉ borderKeys i rows link.val →
      rows'.val[k]? = rows.val[k]? := fun i k o => by
    rw [hkeys] at o
    exact others_kept o a4
  have place : ∀ y : Region, y.start ≠ row.start.val → ∀ m, InRow r rows y.start m →
      InRow r' rows' y.start m := fun y hy m hm => by
    obtain ⟨e, he, rfl, hs'⟩ := hw.of_inRow hm
    rw [← hs'] at hy ⊢
    refine hw'.inRow ?_
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact absurd hs hy
      · exact List.mem_append_right _ he
  refine spec_iff.2 ⟨(r', rows'), by rw [vm.regions.leave]; exact e, by rw [a1],
    rowsRepr_iff.2 ⟨_, hf.symm, hw'⟩, a2, others, fun y _ => place y, fun i h hh =>
    ⟨a2, others i, fun o => absurd (head_mem i _) o, fun y hy => place y ?_⟩⟩
  rw [hh] at hy
  exact bne_iff_ne.1 (List.mem_filter.1 hy).2

/-! ## A row written in its place -/

/-- The row of a region written again with the same start and links. -/
theorem rewrite_rows {i : Usize} {link : Nat} {row row' : vm.Row} {f : Region → Region}
    {h : Regions} (hR : RowsRepr r rows h.regions) (hl : Rows h.regions) (hi : i.val + 1 = link)
    (hrow : rowAt rows link = some row) (hb : bitAt r.used (link - 1) = true)
    (same : row'.start = row.start ∧ row'.previous = row.previous ∧ row'.next = row.next)
    (hf : ∀ x ∈ h.regions, regionOfRow row = some x → regionOfRow row' = some (f x))
    (h1 : r'.first = r.first) (hu : r'.used = r.used) :
    RowsRepr r' (rows.set i row') (h.change row.start.val f).regions ∧
    (∀ a k, InRow r rows a k → InRow r' (rows.set i row') a k) ∧
    ∀ j (h' : Regions) keys, itemKey j link ∈ keys → (itemKey j 0 ∉ keys → r' = r) →
      RowsKept j r r' rows (rows.set i row') h' keys := by
  have hset := rowAt_set hi (rowAt_some hrow).2 row'
  have hin : ∀ a k, InRow r rows a k → InRow r' (rows.set i row') a k := fun a k o => by
    refine ⟨?_, by rw [hu]; exact o.2⟩
    rw [hset]
    by_cases c : k = link
    · have o := o.1
      rw [c, hrow] at o
      rw [ite_eq_left c]
      exact (congrArg (fun s : U64 => some s.val) same.1).trans o
    · rw [ite_eq_right c]
      exact o.1
  refine ⟨?_, hin, fun j h' keys hk hk0 => ⟨by rw [Slice.set_val_eq, List.length_set],
    fun k o => (hset (k + 1)).trans (ite_eq_right fun c => o (by rw [c]; exact hk)), hk0,
    fun x _ => hin x.start⟩⟩
  obtain ⟨w, hw2, hw⟩ := rowsRepr_iff.1 hR
  have e1 : (w.map fun e => (e.1, if e.2.start = row.start.val then f e.2 else e.2)).map (·.1) =
      w.map (·.1) := by simp only [List.map_map, Function.comp_def]
  refine rowsRepr_iff.2 ⟨w.map fun e => (e.1, if e.2.start = row.start.val then f e.2 else e.2),
    ?_, ?_, fun o ho => ?_, ?_⟩
  · simp only [Regions.change, ← hw2, List.map_map, Function.comp_def]
  · obtain ⟨g1, g2⟩ := linked_iff.1 hw.linked
    rw [e1, h1]
    refine linked_iff.2 ⟨g1, seg_congr g2 fun k _ => ?_⟩
    by_cases c : k = link
    · subst c
      obtain ⟨n1, n2⟩ := links_of ((hset k).trans (ite_eq_left rfl))
      obtain ⟨n3, n4⟩ := links_of hrow
      exact ⟨n1.trans ((congrArg UScalar.val same.2.2).trans n3.symm),
        n2.trans ((congrArg UScalar.val same.2.1).trans n4.symm)⟩
    · have o := (hset k).trans (ite_eq_right c)
      exact ⟨congrArg (fun o : Option vm.Row => o.elim 0 (·.next.val)) o,
        congrArg (fun o : Option vm.Row => o.elim 0 (·.previous.val)) o⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    change (rowAt (rows.set i row') e.1).bind regionOfRow =
      some (if e.2.start = row.start.val then f e.2 else e.2)
    rw [hset]
    by_cases c : e.1 = link
    · obtain ⟨-, -, q, q1, q2⟩ := hw.row he
      rw [c, hrow] at q1
      cases q1
      rw [ite_eq_left c, ite_eq_left (region_fields q2).1]
      exact hf _ (by rw [← hw2]; exact List.mem_map.2 ⟨e, he, rfl⟩) q2
    · have s : ¬ e.2.start = row.start.val := fun o => c (inRow_inj hR hl (hw.inRow he)
        ⟨(congrArg (Option.map fun q : vm.Row => q.start.val) hrow).trans
          (congrArg some o.symm), hb⟩)
      rw [ite_eq_right c, ite_eq_right s]
      exact hw.held e he
  · rw [e1, hu]
    exact hw.used

/-! ## The walk by the links after the rows -/

/-- From the link `k` the walk by the links to the next row passes the rows `w` and arrives at
the link `last`. -/
def Arrives (rows : Slice vm.Row) (last : Nat) : Nat → List (Nat × Region) → Prop
  | k, [] => k = last
  | k, e :: w => k = e.1 ∧ ∃ row, rowAt rows k = some row ∧ regionOfRow row = some e.2 ∧
      Arrives rows last row.next.val w

theorem Walked.arrives {w : List (Nat × Region)} (h : Walked r rows w) :
    Arrives rows 0 r.first.val w := by
  have key : ∀ (v : List (Nat × Region)) (p k : Nat), (∀ e ∈ v, e ∈ w) →
      k = (v.map (·.1)).headD 0 → Seg (nextRow rows) (previousRow rows) p (v.map (·.1)) 0 →
      Arrives rows 0 k v := by
    intro v
    induction v with
    | nil => exact fun _ _ _ hk _ => hk
    | cons e v ih =>
      intro p k hv hk hs
      obtain ⟨-, -, row, h1, h2⟩ := h.row (hv e (.head _))
      obtain ⟨-, hs1, hs2⟩ := hs
      have hk : k = e.1 := hk
      exact ⟨hk, row, by rw [hk]; exact h1, h2, ih e.1 _ (fun o ho => hv o (.tail _ ho))
        ((links_of h1).1.symm.trans hs1) hs2⟩
  obtain ⟨h1, h2⟩ := linked_iff.1 h.linked
  exact key w 0 _ (fun _ o => o) h1 h2

end Krepi.Proofs.Vm.Refinement.RowsLemmas
