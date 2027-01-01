module

public import Krepi.Proofs.Vm.Refinement.RowsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the walks over the region table

`holding` walks the rows to the region of an address, and `place` to the place of a new region.
Each of the two loops counts the rows that it has passed and stops at the number of the rows, so
its theorem is about a walk that ends at any link `last` (`Arrives`): the link 0, or one at which
the count ends the loop. `in_region_spec` gives the region of a range by `holding`. `place_spec`
states the two cases of `Regions.place`, the lowest place for the address 0 and the given one for
any other, with the place of the region in the walk.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat word64_eq_iff)
open Krepi.Proofs.Vm.SlotLemmas (Rows)
open Krepi.Proofs.Vm.RangeLemmas
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.RowsLemmas

variable {r : vm.Regions} {rows : Slice vm.Row} {l : List Region} {last : Nat}

/-! ## A step of a walk -/

private theorem link_ne {link : U32} : (link != 0#u32) = true ↔ link.val ≠ 0 :=
  bne_iff_ne.trans (show link ≠ 0#u32 ↔ link.val ≠ 0 from
    not_congr ⟨fun o => congrArg UScalar.val o, fun o => UScalar.eq_of_val_eq o⟩)

private theorem counted {n : Usize} : n < Slice.len rows ↔ n.val < rows.val.length :=
  ⟨fun h => by rw [UScalar.lt_equiv, Slice.len_val] at h; exact h,
    fun h => by rw [UScalar.lt_equiv, Slice.len_val]; exact h⟩

/-- At a row of the walk: its link is not 0, it is read, and the count goes on. -/
private theorem walk_step {e : Nat × Region} {w : List (Nat × Region)} {link : U32} {n : Usize}
    (ha : Arrives rows last link.val (e :: w))
    (hn : n.val + (e :: w).length ≤ rows.val.length) :
    ∃ (row : vm.Row) (n' : Usize), rowAt rows link.val = some row ∧ link.val = e.1 ∧
      e.2.start = row.start.val ∧ e.2.pages = row.pages.val ∧ Arrives rows last row.next.val w ∧
      (link != 0#u32) = true ∧ n < Slice.len rows ∧ n + 1#usize = ok n' ∧
      n'.val = n.val + 1 := by
  obtain ⟨h0, row, h1, h2, h3⟩ := ha
  obtain ⟨f1, f2, -⟩ := region_fields h2
  have hm : rows.val.length ≤ Usize.max := rows.property
  rw [List.length_cons] at hn
  obtain ⟨n', hn1, hn2⟩ := spec_iff.1 (Usize.add_spec (x := n) (y := 1#usize)
    (show n.val + 1 ≤ Usize.max by omega))
  exact ⟨row, n', h1, h0, f1, f2, h3, link_ne.2 (Nat.ne_of_gt (rowAt_some h1).1),
    counted.2 (by omega), hn1, hn2⟩

/-- At the end of the walk the link is 0, or the count is the number of the rows. -/
private theorem walk_end {link : U32} {n : Usize} (ha : Arrives rows last link.val [])
    (hl : last = 0 ∨ n.val + 0 = rows.val.length) (h0 : (link != 0#u32) = true) :
    ¬ n < Slice.len rows := fun o => by
  have ha : link.val = last := ha
  have h := hl.resolve_left fun z => link_ne.1 h0 (ha.trans z)
  have o := counted.1 o
  omega

/-- The end of a region of the window lies within 64 bits. -/
private theorem end_lt {x : Region} (h : x.start + 4096 * x.pages ≤ VM_END) :
    x.start + 4096 * x.pages < 2 ^ 64 := by
  have h : x.start + 4096 * x.pages ≤ 277025390592 := h
  omega

/-! ## The region of an address -/

/-- The loop from a row of the walk, with `w` from there on. -/
theorem holding_loop_spec (a : U64) : ∀ (w : List (Nat × Region)) (link : U32) (n : Usize),
    Arrives rows last link.val w → (∀ e ∈ w, e.2.stop < 2 ^ 64) →
    n.val + w.length ≤ rows.val.length → (last = 0 ∨ n.val + w.length = rows.val.length) →
    vm.regions.holding_loop rows a link n ⦃ o =>
      o.val = ((w.find? (·.2.contains a.val)).map (·.1)).getD 0 ⦄ := by
  intro w
  induction w with
  | nil =>
    intro link n ha _ _ hl
    have hb : vm.regions.holding_loop.body rows a link n = ok (.done 0#u32) := by
      rw [vm.regions.holding_loop.body, no_row_eq]
      by_cases h0 : (link != 0#u32) = true
      · rw [ite_eq_left h0]
        exact ite_eq_right (walk_end ha hl h0)
      · rw [ite_eq_right h0]
    refine spec_iff.2 ⟨0#u32, ?_, rfl⟩
    rw [vm.regions.holding_loop, loop]
    exact bind_of_eq hb rfl
  | cons e w ih =>
    intro link n ha hs hn hl
    obtain ⟨row, n', h1, h0, f1, f2, h3, h00, hlt, hn1, hn2⟩ := walk_step ha hn
    have he : row.start.val + 4096 * row.pages.val < 2 ^ 64 := by
      rw [← f1, ← f2]
      exact hs e (.head _)
    obtain ⟨s, hs1, hs2⟩ := spec_iff.1 (end_of_spec row he)
    have hb : vm.regions.holding_loop.body rows a link n =
        if row.start ≤ a then
          if a < s then ok (.done link) else ok (.cont (row.next, n'))
        else ok (.cont (row.next, n')) := by
      rw [vm.regions.holding_loop.body, no_row_eq, ite_eq_left h00]
      refine (ite_eq_left hlt).trans ((read_row h1 _).trans ?_)
      simp only [hs1, hn1, bind_ok]
    have hc := contains_iff e.2 a.val
    rw [f1, f2, ← hs2] at hc
    rw [List.length_cons] at hn hl
    cases c : e.2.contains a.val with
    | true =>
      obtain ⟨c1, c2⟩ := hc.1 c
      refine spec_iff.2 ⟨link, ?_, ?_⟩
      · rw [vm.regions.holding_loop, loop]
        exact bind_of_eq (hb.trans ((ite_eq_left (show row.start ≤ a from c1)).trans
          (ite_eq_left (show a < s from c2)))) rfl
      · rw [List.find?_cons, c]
        exact h0
    | false =>
      have hb : vm.regions.holding_loop.body rows a link n = ok (.cont (row.next, n')) := by
        rw [hb]
        by_cases c1 : row.start ≤ a
        · rw [ite_eq_left c1]
          exact ite_eq_right fun c2 => Bool.false_ne_true (c.symm.trans (hc.2 ⟨c1, c2⟩))
        · rw [ite_eq_right c1]
      obtain ⟨o, ho, hq⟩ := spec_iff.1 (ih row.next n' h3 (fun x hx => hs x (.tail _ hx))
        (by omega) (hl.imp_right fun _ => by omega))
      refine spec_iff.2 ⟨o, ?_, ?_⟩
      · rw [vm.regions.holding_loop, loop]
        exact bind_of_eq hb ho
      · rw [List.find?_cons, c]
        exact hq

/-- `holding`: the row of the region in which an address lies, or the link 0. -/
theorem holding_spec (hR : RowsRepr r rows l) (hl : Rows l) (a : U64) :
    vm.regions.holding r rows a ⦃ o => match l.find? (·.contains a.val) with
      | none => o.val = 0
      | some x => InRow r rows x.start o.val ⦄ := by
  have hn := rows_length hR hl
  obtain ⟨w, rfl, hw⟩ := rowsRepr_iff.1 hR
  rw [List.length_map] at hn
  obtain ⟨o, ho, hv⟩ := spec_iff.1 (holding_loop_spec a w r.first 0#usize hw.arrives
    (fun e he => end_lt (window_of_rows hl (List.mem_map.2 ⟨e, he, rfl⟩)).2.1)
    (show 0 + w.length ≤ rows.val.length by omega) (.inl rfl))
  have hf : (w.map (·.2)).find? (·.contains a.val) =
      (w.find? (·.2.contains a.val)).map (·.2) := by
    simp only [List.find?_map, Function.comp_def]
  refine spec_iff.2 ⟨o, ho, ?_⟩
  rw [hf]
  cases c : w.find? (·.2.contains a.val) with
  | none =>
    rw [c] at hv
    exact hv
  | some e =>
    rw [c] at hv
    have hv : o.val = e.1 := hv
    have k := hw.inRow (List.mem_of_find?_eq_some c)
    rw [← hv] at k
    exact k

private theorem page_of (a : U64) : ∃ q : U64, a / 4096#u64 = ok q ∧ q.val = a.val / 4096 := by
  have h : (a / 4096#u64 : Result U64) ⦃ q => q.val = a.val / 4096 ⦄ := by
    step as ⟨q, hq⟩
    exact hq
  exact spec_iff.1 h

/-- `in_region`: the region of a range from a page to the page `stop`, by its row and with no frame,
or the error of `Regions.checkRegion`. -/
theorem in_region_spec {address pages stop : U64} {h : Regions}
    (hR : RowsRepr r rows h.regions) (hl : Rows h.regions) (ha : address.val % 4096 = 0)
    (hs : stop.val = pageOf address.val + pages.val) :
    vm.checks.in_region r rows address stop ⦃ o =>
      match o, h.checkRegion (word64 address) (word64 pages) with
      | .Ok w, .ok x =>
        InRow r rows x.start w.row.val ∧ w.next.val = pageOf address.val ∧ w.stop = stop ∧
          w.frame = 0#u64
      | .Err e, .error y => errorOf e = y
      | _, _ => False ⦄ := by
  obtain ⟨link, hlk, hv⟩ := spec_iff.1 (holding_spec hR hl address)
  cases c : h.regions.find? (·.contains address.val) with
  | none =>
    rw [c] at hv
    have hp : h.checkRegion (word64 address) (word64 pages) = .error .noRegion := by
      rw [Regions.checkRegion, word64_toNat, Regions.regionAt, c]
    refine spec_iff.2 ⟨.Err .NoRegion, ?_, by
      rw [hp]; exact (rfl : errorOf .NoRegion = .noRegion)⟩
    rw [vm.checks.in_region, hlk, bind_ok, no_row_eq]
    exact ite_eq_left (show link = 0#u32 from UScalar.eq_of_val_eq hv)
  | some x =>
    rw [c] at hv
    have hv : InRow r rows x.start link.val := hv
    have hx := List.mem_of_find?_eq_some c
    obtain ⟨h0, -, row, h1, h2⟩ := inRow_row hR hl hx hv
    obtain ⟨f1, f2, -⟩ := region_fields h2
    have hne : ¬ link = 0#u32 := fun o => Nat.ne_of_gt h0 (congrArg UScalar.val o)
    obtain ⟨b, hb, vb⟩ := spec_iff.1 (end_of_spec row (by
      rw [← f1, ← f2]
      exact end_lt (window_of_rows hl hx).2.1))
    obtain ⟨m, hm, mv⟩ := page_of b
    obtain ⟨q, hq, vq⟩ := page_of address
    have hd : vm.checks.in_region r rows address stop = if stop > m then ok (.Err .RegionBounds)
        else ok (.Ok { row := link, next := q, stop := stop, frame := 0#u64 }) := by
      rw [vm.checks.in_region, hlk, bind_ok, no_row_eq, ite_eq_right hne, page_size_eq]
      refine (read_row h1 _).trans ?_
      simp only [hb, hm, hq, bind_ok]
    have hp : h.checkRegion (word64 address) (word64 pages) =
        if address.val + PAGE_SIZE * pages.val ≤ x.stop then .ok x else .error .regionBounds := by
      rw [Regions.checkRegion, word64_toNat, Regions.regionAt, c, word64_toNat]
    have hs : stop.val = address.val / 4096 + pages.val := hs
    have he : x.stop = x.start + 4096 * x.pages := rfl
    by_cases c2 : stop > m
    · have c2' : m.val < stop.val := c2
      have c3 : ¬ address.val + PAGE_SIZE * pages.val ≤ x.stop :=
        show ¬ address.val + 4096 * pages.val ≤ x.stop by omega
      refine spec_iff.2 ⟨.Err .RegionBounds, hd.trans (ite_eq_left c2), ?_⟩
      rw [hp, ite_eq_right c3]
      exact (rfl : errorOf .RegionBounds = .regionBounds)
    · have c2' : ¬ m.val < stop.val := c2
      have c3 : address.val + PAGE_SIZE * pages.val ≤ x.stop :=
        show address.val + 4096 * pages.val ≤ x.stop by omega
      refine spec_iff.2 ⟨_, hd.trans (ite_eq_right c2), ?_⟩
      rw [hp, ite_eq_left c3]
      exact ⟨hv, vq, rfl, rfl⟩

/-! ## The place of a new region -/

/-- What `place_loop` gives from `start` for the rows `w` of the walk after the link `previous`:
a place between two parts of them, the lowest one for the address 0; or why there is none. -/
def PlaceFrom (address bytes : U64) (last : Nat) (w : List (Nat × Region)) (start : U64)
    (previous : U32) : core.result.Result vm.regions.Place vm.Error → Prop
  | .Ok p => start.val ≤ p.start.val ∧ (address ≠ 0#u64 → p.start = start) ∧
      p.start.val + bytes.val ≤ VM_END ∧
      (∃ a b, w = a ++ b ∧ p.previous.val = (a.map (·.1)).getLastD previous.val ∧
        p.next.val = (b.map (·.1)).headD last ∧ (∀ e ∈ a, e.2.stop ≤ p.start.val) ∧
        ∀ e ∈ b, p.start.val + bytes.val ≤ e.2.start) ∧
      (address = 0#u64 → ∀ c, start.val ≤ c → c < p.start.val →
        ∃ e ∈ w, c < e.2.stop ∧ e.2.start < c + bytes.val)
  | .Err .Overlap => address ≠ 0#u64 ∧
      ∃ e ∈ w, start.val < e.2.stop ∧ e.2.start < start.val + bytes.val
  | .Err .WindowFull => (address ≠ 0#u64 → VM_END < start.val + bytes.val) ∧
      (address = 0#u64 → ∀ c, start.val ≤ c → c + bytes.val ≤ VM_END →
        ∃ e ∈ w, c < e.2.stop ∧ e.2.start < c + bytes.val)
  | .Err _ => False

/-- A step over the row `e`, from `start` to `start'` at or after its end. -/
theorem PlaceFrom.step {address bytes start start' : U64} {e : Nat × Region}
    {w : List (Nat × Region)} {previous next : U32}
    {o : core.result.Result vm.regions.Place vm.Error}
    (h : PlaceFrom address bytes last w start' next o) (hn : next.val = e.1)
    (h1 : start.val ≤ start'.val) (h2 : e.2.stop ≤ start'.val)
    (h3 : address ≠ 0#u64 → start' = start)
    (h4 : address = 0#u64 → ∀ c, start.val ≤ c → c < start'.val →
      c < e.2.stop ∧ e.2.start < c + bytes.val) :
    PlaceFrom address bytes last (e :: w) start previous o := by
  have h5 : address = 0#u64 → ∀ c, start.val ≤ c →
      (start'.val ≤ c → ∃ x ∈ w, c < x.2.stop ∧ x.2.start < c + bytes.val) →
      ∃ x ∈ e :: w, c < x.2.stop ∧ x.2.start < c + bytes.val := fun ha c hc k => by
    rcases Nat.lt_or_ge c start'.val with hlt | hge
    · exact ⟨e, .head _, h4 ha c hc hlt⟩
    · obtain ⟨x, hx, k⟩ := k hge
      exact ⟨x, .tail _ hx, k⟩
  cases o with
  | Ok p =>
    obtain ⟨g1, g2, g3, ⟨a, b, rfl, g4, g5, g6, g7⟩, g8⟩ := h
    refine ⟨Nat.le_trans h1 g1, fun ha => (g2 ha).trans (h3 ha), g3,
      ⟨e :: a, b, rfl, ?_, g5, fun x hx => ?_, g7⟩,
      fun ha c hc hlt => h5 ha c hc fun hge => g8 ha c hge hlt⟩
    · rw [g4, hn]
      exact (last_cons e.1 (a.map fun e : Nat × Region => e.1) _).symm
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans h2 g1
      · exact g6 x hx
  | Err y =>
    cases y with
    | Overlap =>
      obtain ⟨g1, x, hx, g2⟩ := h
      rw [h3 g1] at g2
      exact ⟨g1, x, .tail _ hx, g2⟩
    | WindowFull =>
      refine ⟨fun ha => ?_, fun ha c hc hc' => h5 ha c hc fun hge => And.right h ha c hge hc'⟩
      have g := And.left h ha
      rw [h3 ha] at g
      exact g
    | _ => exact False.elim h

/-- The loop from a row of the walk, with `w` from there on. For the address 0 it is at a start
at or below these rows. -/
theorem place_loop_spec (address bytes : U64) (hb : 0 < bytes.val ∧ bytes.val ≤ 2 ^ 32) :
    ∀ (w : List (Nat × Region)) (start : U64) (previous next : U32) (n : Usize),
    Arrives rows last next.val w → Rows (w.map (·.2)) → n.val + w.length ≤ rows.val.length →
    (last = 0 ∨ n.val + w.length = rows.val.length) → start.val ≤ VM_END →
    (address = 0#u64 → ∀ e ∈ w, start.val ≤ e.2.start) →
    vm.regions.place_loop rows address bytes start previous next n
      ⦃ PlaceFrom address bytes last w start previous ⦄ := by
  have total : ∀ start : U64, start.val ≤ VM_END →
      ∃ t : U64, start + bytes = ok t ∧ t.val = start.val + bytes.val := fun start h => by
    have h : start.val ≤ 277025390592 := h
    have h2 : bytes.val ≤ 4294967296 := hb.2
    exact spec_iff.1 (U64.add_spec (x := start) (y := bytes) (by scalar_tac))
  intro w
  induction w with
  | nil =>
    intro start previous next n ha _ _ hl hse _
    obtain ⟨t, ht, vt⟩ := total start hse
    have hd : vm.regions.place_loop.body rows address bytes start previous next n =
        if t > 277025390592#u64 then ok (.done (.Err .WindowFull))
        else ok (.done (.Ok ⟨start, previous, next⟩)) := by
      rw [vm.regions.place_loop.body, no_row_eq, vm_end_eq]
      by_cases h0 : (next != 0#u32) = true
      · rw [ite_eq_left h0]
        refine (ite_eq_right (walk_end ha hl h0)).trans ?_
        rw [ht, bind_ok]
      · rw [ite_eq_right h0, ht, bind_ok]
    by_cases c : t > 277025390592#u64
    · have c' : 277025390592 < start.val + bytes.val := by scalar_tac
      have c' : VM_END < start.val + bytes.val := c'
      refine spec_iff.2 ⟨.Err .WindowFull, ?_, fun _ => c', fun _ _ h1 h2 => absurd h2 (by omega)⟩
      rw [vm.regions.place_loop, loop]
      exact bind_of_eq (hd.trans (ite_eq_left c)) rfl
    · have c' : start.val + bytes.val ≤ 277025390592 := by scalar_tac
      refine spec_iff.2 ⟨.Ok ⟨start, previous, next⟩, ?_, Nat.le_refl _, fun _ => rfl, c',
        ⟨[], [], rfl, rfl, ha, (fun _ o => nomatch o), (fun _ o => nomatch o)⟩,
        fun _ _ h1 h2 => absurd h1 (Nat.not_le_of_lt h2)⟩
      rw [vm.regions.place_loop, loop]
      exact bind_of_eq (hd.trans (ite_eq_right c)) rfl
  | cons e w ih =>
    intro start previous next n ha hr hn hl hse hs
    obtain ⟨row, n', h1, h0, f1, f2, h3, h00, hlt, hn1, hn2⟩ := walk_step ha hn
    obtain ⟨t, ht, vt⟩ := total start hse
    have hw := (window_of_rows hr (r := e.2) (.head _)).2.1
    obtain ⟨hap, hr'⟩ := List.pairwise_cons.1 hr.apart
    have hap : ∀ x ∈ w, e.2.stop ≤ x.2.start := fun x hx => hap x.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    have he : e.2.stop = e.2.start + 4096 * e.2.pages := rfl
    obtain ⟨s, hs1, hs2⟩ := spec_iff.1 (end_of_spec row (by
      rw [← f1, ← f2]
      exact end_lt hw))
    rw [← f1, ← f2, ← he] at hs2
    have hd : vm.regions.place_loop.body rows address bytes start previous next n =
        if t ≤ row.start then ok (.done (.Ok ⟨start, previous, next⟩))
        else if address = 0#u64 then ok (.cont (s, next, row.next, n'))
        else if start < s then ok (.done (.Err .Overlap))
        else ok (.cont (start, next, row.next, n')) := by
      rw [vm.regions.place_loop.body, no_row_eq, ite_eq_left h00]
      refine (ite_eq_left hlt).trans ((read_row h1 _).trans ?_)
      simp only [ht, hs1, hn1, bind_ok]
    rw [List.length_cons] at hn hl
    by_cases c1 : t ≤ row.start
    · have c1' : t.val ≤ row.start.val := c1
      refine spec_iff.2 ⟨.Ok ⟨start, previous, next⟩, ?_, Nat.le_refl _, fun _ => rfl,
        show start.val + bytes.val ≤ VM_END by omega,
        ⟨[], e :: w, rfl, rfl, h0, (fun _ o => nomatch o), fun x hx => ?_⟩,
        fun _ _ h1 h2 => absurd h1 (Nat.not_le_of_lt h2)⟩
      · rw [vm.regions.place_loop, loop]
        exact bind_of_eq (hd.trans (ite_eq_left c1)) rfl
      · change start.val + bytes.val ≤ x.2.start
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := hap x hx
          omega
    · have c1' : ¬ t.val ≤ row.start.val := c1
      have go : ∀ start' : U64, e.2.stop ≤ start'.val → start'.val ≤ VM_END →
          start.val ≤ start'.val → (address ≠ 0#u64 → start' = start) →
          (address = 0#u64 → start' = s) →
          vm.regions.place_loop.body rows address bytes start previous next n =
            ok (.cont (start', next, row.next, n')) →
          vm.regions.place_loop rows address bytes start previous next n
            ⦃ PlaceFrom address bytes last (e :: w) start previous ⦄ := by
        intro start' k1 k2 k3 k4 k5 k6
        obtain ⟨o, ho, hq⟩ := spec_iff.1 (ih start' next row.next n' h3
          ⟨fun x hx => hr.shape x (.tail _ hx), hr'⟩ (by omega) (hl.imp_right fun _ => by omega) k2
          fun ha x hx => by rw [k5 ha, hs2]; exact hap x hx)
        refine spec_iff.2 ⟨o, ?_, hq.step h0 k3 k1 k4 fun ha c hc hlt => ⟨?_, by omega⟩⟩
        · rw [vm.regions.place_loop, loop]
          exact bind_of_eq k6 ho
        · rw [k5 ha, hs2] at hlt
          exact hlt
      have hd := hd.trans (ite_eq_right c1)
      by_cases c2 : address = 0#u64
      · have hse := hs c2 e (.head _)
        exact go s (Nat.le_of_eq hs2.symm) (by omega) (by omega) (fun o => absurd c2 o)
          (fun _ => rfl) (hd.trans (ite_eq_left c2))
      · have hd := hd.trans (ite_eq_right c2)
        by_cases c3 : start < s
        · refine spec_iff.2 ⟨.Err .Overlap, ?_, c2, e, .head _, ?_, by omega⟩
          · rw [vm.regions.place_loop, loop]
            exact bind_of_eq (hd.trans (ite_eq_left c3)) rfl
          · rw [← hs2]
            exact c3
        · exact go start (by rw [← hs2]; exact Nat.le_of_not_lt c3) hse (Nat.le_refl _)
            (fun _ => rfl) (fun o => absurd o c2) (hd.trans (ite_eq_right c3))

/-- `place`, after the checks of the form of the arguments: the start that the specification
gives, with its place among the rows, or its error. -/
theorem place_spec {address pages : U64} {h : Regions} (hR : RowsRepr r rows h.regions)
    (hl : Rows h.regions)
    (hc : checkPlacement WINDOW (word64 address) (word64 pages) = .ok ()) :
    vm.regions.place r rows address pages ⦃ o =>
      match o, h.place WINDOW (word64 address) (word64 pages) with
      | .Ok p, .ok start =>
        p.start.val = start ∧ Gap r rows h.regions start p.previous.val p.next.val
      | .Err y, .error z => errorOf y = z
      | _, _ => False ⦄ := by
  obtain ⟨-, c2, c3, c4⟩ := checkPlacement_ok.1 hc
  rw [word64_toNat] at c2
  have hn := rows_length hR hl
  obtain ⟨w, hw2, hw⟩ := rowsRepr_iff.1 hR
  rw [← hw2, List.length_map] at hn
  have hmem : ∀ e ∈ w, e.2 ∈ h.regions := fun e he => by
    rw [← hw2]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  -- The loop from the first start.
  have run : ∀ start : U64,
      (if address = 0#u64 then ok 275951648768#u64 else ok address : Result U64) = ok start →
      start.val + 4096 * pages.val ≤ VM_END → VM_START ≤ start.val →
      (address = 0#u64 → start.val = VM_START) →
      ∃ o, vm.regions.place r rows address pages = ok o ∧ ∃ bytes : U64,
        bytes.val = 4096 * pages.val ∧ PlaceFrom address bytes 0 w start 0#u32 o := by
    intro start k1 k2 k3 k4
    have k2' : start.val + 4096 * pages.val ≤ 277025390592 := k2
    have k3' : 275951648768 ≤ start.val := k3
    obtain ⟨bytes, hb, vb⟩ :=
      spec_iff.1 (U64.mul_spec (x := pages) (y := 4096#u64) (by scalar_tac))
    have vb : bytes.val = pages.val * 4096 := vb
    obtain ⟨o, ho, hq⟩ := spec_iff.1 (place_loop_spec (rows := rows) (last := 0) address bytes
      ⟨by omega, by omega⟩ w start 0#u32 r.first 0#usize hw.arrives (by rw [hw2]; exact hl)
      (show 0 + w.length ≤ rows.val.length by omega) (.inl rfl) (by omega) fun ha e he => by
        rw [k4 ha]
        exact (window_of_rows hl (hmem e he)).1)
    refine ⟨o, ?_, bytes, by omega, hq⟩
    rw [vm.regions.place, page_size_eq, hb, bind_ok, vm_start_eq, no_row_eq, k1, bind_ok]
    exact ho
  -- A place of the loop is one of the walk, outside every region.
  have gap : ∀ (p : vm.regions.Place) (bytes start : U64), bytes.val = 4096 * pages.val →
      PlaceFrom address bytes 0 w start 0#u32 (.Ok p) →
      Gap r rows h.regions p.start.val p.previous.val p.next.val ∧
        h.isFree p.start.val pages.val = true := by
    rintro p bytes start vb ⟨-, -, -, ⟨a, b, rfl, g1, g2, g3, g4⟩, -⟩
    refine ⟨⟨a, b, hw, hw2, g1, g2, fun e he => ?_, fun e he => ?_⟩, isFree_iff.2 fun x hx => ?_⟩
    · have k1 := g3 e he
      have k2 := (hl.shape e.2 (hmem e (List.mem_append_left _ he))).2.1
      simp only [Region.stop, PAGE_SIZE] at k1
      omega
    · have := g4 e he
      omega
    · rw [← hw2] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 he with he | he
      · exact .inl (g3 e he)
      · exact .inr (by rw [← vb]; exact g4 e he)
  by_cases c0 : address = 0#u64
  · have hz : word64 address = 0 := word64_eq_iff.2 (congrArg UScalar.val c0)
    rw [ite_eq_left hz, word64_toNat] at c4
    obtain ⟨o, ho, bytes, vb, hq⟩ :=
      run 275951648768#u64 (ite_eq_left c0) c4 (Nat.le_refl _) fun _ => rfl
    have meets : ∀ c, (∃ e ∈ w, c < e.2.stop ∧ e.2.start < c + bytes.val) →
        ∃ x ∈ h.regions, c < x.stop ∧ x.start < c + 4096 * pages.val :=
      fun c ⟨e, he, k1, k2⟩ => ⟨e.2, hmem e he, k1, by rw [← vb]; exact k2⟩
    refine spec_iff.2 ⟨o, ho, ?_⟩
    cases o with
    | Ok p =>
      obtain ⟨hg, hf⟩ := gap p bytes _ vb hq
      have hf := isFree_iff.1 hf
      obtain ⟨hs, -, g3, -, g5⟩ := hq
      have hs : VM_START ≤ p.start.val := hs
      rw [vb] at g3
      cases hlo : h.lowest WINDOW pages.val with
      | none =>
        obtain ⟨x, hx, k1, k2⟩ := lowest_eq_none.1 hlo _ hs g3
        exact absurd (hf x hx) (by omega)
      | some s =>
        obtain ⟨-, s1, -, s3, s4⟩ := lowest_eq_some hl hlo
        have e : p.start.val = s := by
          rcases Nat.lt_trichotomy s p.start.val with k | k | k
          · obtain ⟨x, hx, k1, k2⟩ := meets s (g5 c0 s s1 k)
            exact absurd (s3 x hx) (by omega)
          · exact k.symm
          · obtain ⟨x, hx, k1, k2⟩ := s4 _ hs k
            exact absurd (hf x hx) (by omega)
        have hp : h.place WINDOW (word64 address) (word64 pages) = .ok s := by
          rw [Regions.place, ite_eq_left hz, word64_toNat, hlo]
        rw [hp]
        exact ⟨e, by rw [← e]; exact hg⟩
    | Err y =>
      cases y with
      | Overlap => exact absurd c0 (And.left hq)
      | WindowFull =>
        have k : h.lowest WINDOW pages.val = none := lowest_eq_none.2 fun a ha hb =>
          meets a (And.right hq c0 a ha (by rw [vb]; exact hb))
        have hp : h.place WINDOW (word64 address) (word64 pages) = .error .windowFull := by
          rw [Regions.place, ite_eq_left hz, word64_toNat, k]
        rw [hp]
        exact (rfl : errorOf .WindowFull = .windowFull)
      | _ => exact False.elim hq
  · have hz : ¬ word64 address = 0 := fun o => c0 (UScalar.eq_of_val_eq (word64_eq_iff.1 o))
    simp only [ite_eq_right hz, word64_toNat] at c3 c4
    obtain ⟨o, ho, bytes, vb, hq⟩ :=
      run address (ite_eq_right c0) c4 c3 fun o => absurd o c0
    have hp : h.place WINDOW (word64 address) (word64 pages) =
        if h.isFree address.val pages.val then .ok address.val else .error .overlap := by
      rw [Regions.place, ite_eq_right hz, word64_toNat, word64_toNat]
    refine spec_iff.2 ⟨o, ho, ?_⟩
    rw [hp]
    cases o with
    | Ok p =>
      obtain ⟨hg, hf⟩ := gap p bytes _ vb hq
      have e : p.start = address := And.left (And.right hq) c0
      rw [e] at hg hf
      rw [ite_eq_left hf]
      exact ⟨congrArg UScalar.val e, hg⟩
    | Err y =>
      cases y with
      | Overlap =>
        obtain ⟨-, x, hx, k1, k2⟩ := hq
        have k : h.isFree address.val pages.val = false :=
          isFree_eq_false.2 ⟨x.2, hmem x hx, k1, by rw [← vb]; exact k2⟩
        rw [k]
        exact (rfl : errorOf .Overlap = .overlap)
      | WindowFull => exact absurd (And.left hq c0) (by rw [vb]; exact Nat.not_lt_of_le c4)
      | _ => exact False.elim hq

end Krepi.Proofs.Vm.Refinement.RowsLemmas
