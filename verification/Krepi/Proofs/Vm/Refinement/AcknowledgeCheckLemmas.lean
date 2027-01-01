module

public import Krepi.Proofs.Vm.Refinement.AcknowledgePartsLemmas
public import Krepi.Proofs.Vm.Refinement.FindLemmas
public import Krepi.Proofs.Vm.Refinement.QuotaLemmas
public import Krepi.Proofs.Vm.Refinement.StandsAfterLemmas
import Krepi.Proofs.Vm.Refinement.PoolCallsLemmas
import Krepi.Proofs.Vm.Refinement.StageLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the checks of an acknowledgement

`acknowledge_check_spec` fixes what `check` gives on every path on which it returns (`CheckGives`).
The rest is about a state that keeps the invariants, with a plan in flight: for each of the cursors
`check` succeeds with a record from which the later parts of the entry lead to the state and to the
step of the specification (`Settles`, by `Ready`). The cases are those of `State.acknowledge`; those
that return no frame share `settles_moved`, and a page less in a row is `settles_less`, or
`settles_released` when its region leaves the table. `acknowledge_settles` puts them together.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (CountedItem Direction Kernel Key ObjectRef)
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects
open Krepi.Statements.Vm.PageTables (kindOf lowerOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas Krepi.Proofs.Vm.FitsLemmas
open Krepi.Proofs.Vm.KernelLemmas (count_effect)
open Krepi.Proofs.Vm.OperationLemmas (spaceAt_self)
open Krepi.Proofs.Vm.PoolLemmas (after_eq)
open Krepi.Proofs.Vm.RangeLemmas (eq_of_start next_eq_some)
open Krepi.Proofs.Vm.ReturnLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.StandsLemmas (represents_iff)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas (eraseDups_row quotaItemOf)
open Krepi.Proofs.Vm.Refinement.PoolLemmas (committed_val kind_held loaded_val next_held
  previous_held sound_of_holds)
open Krepi.Proofs.Vm.Refinement.RowsLemmas Krepi.Proofs.Vm.Refinement.TablesLemmas
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {tables : LowerTables} {base : U64} {bits : U8} {pool : vm.Pool}
  {regions : vm.Regions} {rows : Slice vm.Row} {s s' : State} {p : ObjectRef} {i : Nat}
  {step : Step} {w : Work} {work : vm.Work}

/-! ## The function -/

/-- What `check` gives, by the result of the reference and by those of the functions that read the
table set, the chain and the row: a refusal, or what the entry writes. -/
def CheckGives (tables : LowerTables) (base : U64) (bits : U8)
    (pool : vm.Pool) (regions : vm.Regions) (rows : Slice vm.Row) :
    core.result.Result objects.QuotaRecord vm.Error →
      core.result.Result vm.acknowledge.Settled vm.Error → Prop
  | .Err e, r => r = .Err e
  | .Ok _, r => ∃ n, Follows tables base bits pool regions.cursor n ∧ match n with
      | .Err e => r = .Err e
      | .Ok cursor => ∃ w b, (∀ a, zeroedFrame regions.cursor = some a →
            vm.pool.Pool.kind pool a = ok w) ∧
          returnedOf w (zeroedFrame regions.cursor) = b ∧ match b with
          | .Err e => r = .Err e
          | .Ok frame => ∃ region used,
              vm.acknowledge.with_page_less rows (zeroedRow regions.cursor) = ok region ∧
              vm.checks.used_after regions.used (zeroedRow regions.cursor)
                (endingOf regions.cursor cursor region) = ok used ∧
              r = .Ok ⟨cursor, frame, zeroedRow regions.cursor, region, used,
                endingOf regions.cursor cursor region⟩

/-- `check`: what `CheckGives` says, with nothing written. -/
theorem acknowledge_check_spec {t : objects.ObjectTable} {process : objects.ObjectRef}
    {q : core.result.Result objects.QuotaRecord vm.Error}
    {b₀ : objects.ObjectTable → objects.ObjectTable}
    {r : core.result.Result vm.acknowledge.Settled vm.Error}
    (h0 : vm.checks.record_of t process = ok (q, t, b₀)) (i0 : InPlace t b₀)
    (h : CheckGives tables base bits pool regions rows q r) :
    vm.acknowledge.check t regions rows tables base bits pool process ⦃
      r' t' back pool' poolBack => r' = r ∧ (t' = t ∧ InPlace t back) ∧
        pool' = pool ∧ PoolInPlace pool pool poolBack ⦄ := by
  cases q with
  | Err e =>
    obtain rfl : r = .Err e := h
    simp only [vm.acknowledge.check, h0, bind_ok, uncurry_apply_pair, branch_err,
      from_residual_err]
    exact spec_of_eq rfl ⟨rfl, ⟨rfl, inPlace_handed i0⟩, rfl, poolInPlace_refl pool⟩
  | Ok R =>
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨⟨n', p₁, b₁⟩, h1, e1, e2, j1⟩ := spec_iff.1 (following_spec hn)
    obtain rfl : n = n' := e1.symm
    obtain rfl : pool = p₁ := e2.symm
    cases n with
    | Err e =>
      obtain rfl : r = .Err e := h
      simp only [vm.acknowledge.check, h0, h1, bind_ok, uncurry_apply_pair, branch_ok,
        branch_err, from_residual_err]
      exact spec_of_eq rfl ⟨rfl, ⟨rfl, inPlace_handed i0⟩, rfl, poolInPlace_handed j1⟩
    | Ok cursor =>
      obtain ⟨v, b, hv, hb, h⟩ := h
      obtain ⟨⟨b', p₂, b₂⟩, h2, e3, e4, j2⟩ := spec_iff.1 (returned_spec hv)
      obtain rfl : b = b' := hb.symm.trans e3.symm
      obtain rfl : pool = p₂ := e4.symm
      cases b with
      | Err e =>
        obtain rfl : r = .Err e := h
        simp only [vm.acknowledge.check, h0, h1, h2, zeroed_eq, bind_ok, uncurry_apply_pair,
          branch_ok, branch_err, from_residual_err]
        exact spec_of_eq rfl ⟨rfl, ⟨rfl, inPlace_handed i0⟩, rfl, poolInPlace_seq j1 j2⟩
      | Ok frame =>
        obtain ⟨region, used, h3, h4, rfl⟩ := h
        simp only [vm.acknowledge.check, h0, h1, h2, h3, h4, zeroed_eq, ending_eq, bind_ok,
          uncurry_apply_pair, branch_ok]
        exact spec_of_eq rfl ⟨rfl, ⟨rfl, inPlace_handed i0⟩, rfl, poolInPlace_seq j1 j2⟩

/-! ## What a success of the checks means -/

/-- The outcome, with the cursor after the call, gives the step. -/
def GoesOn : vm.checks.Outcome → Option Cursor → Step → Prop
  | .Planned, some cu, step => step = .plan cu.plan
  | .Stopped, none, step => step = .again
  | .Done, none, step => step = .done
  | .Released, none, step => step = .done
  | _, _, _ => False

/-- The frame that returns is one of the chain, whose credit gives `kernel` and whose return gives
`P`; without one both stay. -/
def Returns (s : State) (p : ObjectRef) (i : Nat) (kernel : Kernel) (P : Pool) :
    Option vm.acknowledge.Returned → Prop
  | none => kernel = s.kernel ∧ P = s.pool
  | some b => ∃ f k, ⟨f, k⟩ ∈ s.pool.chainAt i ∧ b.frame.val = s.pool.addressOf f ∧
      quotaItemOf b.item = k.item.item ∧
      s.kernel.count p k.item 1 .credit false = .ok kernel ∧ P = s.pool.giveBack i f

/-- The record `d` of `check` leads from `s` to `s'` and to the step, with the write set `keys`. The
plan is made before the rows are written, so the cursor is related to the rows as they were. -/
structure Ready (regions : vm.Regions) (rows : Slice vm.Row) (s s' : State) (p : ObjectRef)
    (i : Nat) (keys : List Key) (step : Step) (d : vm.acknowledge.Settled) : Prop where
  cursor : CursorRepr regions rows s'.pool d.cursor (s'.spaceAt i).head.cursor
  goes : GoesOn d.outcome (s'.spaceAt i).head.cursor step
  frame : Returns s p i s'.kernel s'.pool d.returned
  write : vm.acknowledge.write_row { regions with used := d.used, cursor := d.cursor } rows d.link
      d.region d.outcome ⦃ regions' rows' => HeadRepr regions' rows' s' i ∧
        RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys ⦄
  staged : (((linksOf d.link d.region d.outcome).map (·.val)).eraseDups.map (itemKey i) ++
    d.returned.elim [] fun _ => [recordKey i]).Perm keys

/-- For a reference that resolves `check` succeeds, with a record that is `Ready`. -/
def Settles (tables : LowerTables) (base : U64) (bits : U8)
    (pool : vm.Pool) (regions : vm.Regions) (rows : Slice vm.Row) (s s' : State) (p : ObjectRef)
    (i : Nat) (keys : List Key) (step : Step) : Prop :=
  ∃ d, (∀ R, CheckGives tables base bits pool regions rows (.Ok R) (.Ok d)) ∧
    Ready regions rows s s' p i keys step d

/-- The word of the kind of the frame in flight is there, and `returned` gives the frame `b`. -/
def FrameGiven (pool : vm.Pool) (executed : vm.Cursor) (b : Option vm.acknowledge.Returned) :
    Prop :=
  ∃ w, (∀ a, zeroedFrame executed = some a → vm.pool.Pool.kind pool a = ok w) ∧
    returnedOf w (zeroedFrame executed) = .Ok b

/-- The end of an operation that keeps the region, or of a step of a release or of a revocation,
after which the same call is made again. -/
abbrev Ends (outcome : vm.checks.Outcome) (last : Step) : Prop :=
  (outcome = .Done ∧ last = .done) ∨ (outcome = .Stopped ∧ last = .again)

/-- The next cursor decides between its plan and the end, and no region is released. -/
theorem goes_of {P : Pool} {executed cursor : vm.Cursor} {region : vm.Row} {o : Option Cursor}
    {last : Step} (hr : CursorRepr regions rows P cursor o)
    (hd : o = none → Ends (endOf executed region) last) :
    endingOf executed cursor region ≠ .Released ∧
      GoesOn (endingOf executed cursor region) o (stepOf last o) := by
  cases cursor with
  | None =>
    cases o with
    | some cu => exact False.elim hr
    | none =>
      have k : endingOf executed .None region = endOf executed region := rfl
      rcases hd rfl with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rw [k, a] <;> exact ⟨nofun, rfl⟩
  | _ =>
    cases o with
    | none => exact False.elim hr
    | some cu => exact ⟨(show (.Planned : vm.checks.Outcome) ≠ .Released from nofun), rfl⟩

theorem settles_of {cursor : vm.Cursor} {b : Option vm.acknowledge.Returned} {region : vm.Row}
    {used : Std.Array U64 4#usize} {keys : List Key}
    (hF : Follows tables base bits pool regions.cursor (.Ok cursor))
    (hb : FrameGiven pool regions.cursor b)
    (h3 : vm.acknowledge.with_page_less rows (zeroedRow regions.cursor) = ok region)
    (h4 : vm.checks.used_after regions.used (zeroedRow regions.cursor)
      (endingOf regions.cursor cursor region) = ok used)
    (hR : Ready regions rows s s' p i keys step ⟨cursor, b, zeroedRow regions.cursor, region, used,
      endingOf regions.cursor cursor region⟩) :
    Settles tables base bits pool regions rows s s' p i keys step := by
  obtain ⟨v, hv, hb⟩ := hb
  exact ⟨_, fun _ => ⟨.Ok cursor, hF, v, .Ok b, hv, hb, region, used, h3, h4, rfl⟩, hR⟩

/-! ## The VM head alone -/

/-- A step that writes no row, with the frame `b` that it returns or none. -/
theorem settles_head {cursor : vm.Cursor} {b : Option vm.acknowledge.Returned}
    {o : Option Cursor} {last : Step} (hH : HeadRepr regions rows s i)
    (h0 : zeroedRow regions.cursor = vm.regions.NO_ROW)
    (hF : Follows tables base bits pool regions.cursor (.Ok cursor))
    (hb : FrameGiven pool regions.cursor b) (hR : Returns s p i s'.kernel s'.pool b)
    (hs : (s'.spaceAt i).head = { (s.spaceAt i).head with cursor := o }) (hn : s'.rows = s.rows)
    (hr : CursorRepr regions rows s'.pool cursor o)
    (hd : o = none → Ends (endOf regions.cursor vm.regions.Row.EMPTY) last) :
    Settles tables base bits pool regions rows s s' p i
      ((b.elim [] fun _ => [recordKey i]) ++ [itemKey i 0]) (stepOf last o) := by
  obtain ⟨ne, goes⟩ := goes_of hr hd
  have hc : (s'.spaceAt i).head.cursor = o := by rw [hs]
  refine settles_of hF hb (with_page_less_none h0) (used_after_same ne _ _)
    ⟨?_, ?_, hR, spec_of_eq (write_row_none h0 _ _) ⟨headRepr_cursor hH hn hs hr,
      rowsKept_head (List.mem_append_right _ List.mem_cons_self) fun _ _ _ k => k⟩, ?_⟩
  · rw [hc]
    exact hr
  · rw [hc]
    exact goes
  · show (((linksOf (zeroedRow regions.cursor) vm.regions.Row.EMPTY (endingOf regions.cursor cursor
      vm.regions.Row.EMPTY)).map (·.val)).eraseDups.map (itemKey i) ++ _).Perm _
    rw [linksOf_same ne, (no_row_iff _).1 h0,
      show ([0, 0, 0, 0] : List Nat).eraseDups = [0] by simp [List.eraseDups_cons]]
    exact List.perm_append_comm

/-- The VM head of the slot after a change of its space. -/
theorem head_changed {g : Space → Space} {head : Regions} (hl : i < s.spaces.length)
    (k : (g (s.spaceAt i)).head = head) : ((s.changeSpace i g).spaceAt i).head = head := by
  rw [spaceAt_self hl]
  exact k

/-- A step that returns no frame: the space gets the cursor `o`, and what it keeps of its VM head
says that no row is written. -/
theorem settles_moved {cursor : vm.Cursor} {o : Option Cursor} {g : Space → Space}
    (hH : HeadRepr regions rows s i) (hl : i < s.spaces.length)
    (h0 : zeroedRow regions.cursor = vm.regions.NO_ROW) (h1 : zeroedFrame regions.cursor = none)
    (hF : Follows tables base bits pool regions.cursor (.Ok cursor))
    (hs : (g (s.spaceAt i)).head = { (s.spaceAt i).head with cursor := o })
    (hr : CursorRepr regions rows s.pool cursor o)
    (hd : o = none → endOf regions.cursor vm.regions.Row.EMPTY = .Done) :
    Settles tables base bits pool regions rows s (s.changeSpace i g) p i [itemKey i 0]
      (stepOf .done o) :=
  settles_head (b := none) hH h0 hF
    ⟨vm.pool.FREE, fun _ k => (nomatch h1.symm.trans k), by rw [h1]; rfl⟩ ⟨rfl, rfl⟩
    (head_changed hl hs) rfl hr fun k => Or.inl ⟨hd k, rfl⟩

/-! ## The frame -/

theorem returnedOf_kind {v : U32} {k : FrameKind} (h : v.val = wordOfKind k) (a : U64) :
    ∃ b, returnedOf v (some a) = .Ok (some b) ∧ b.frame = a ∧
      quotaItemOf b.item = k.item.item := by
  cases k with
  | committed =>
    have e : v = vm.pool.COMMITTED := UScalar.eq_of_val_eq (h.trans committed_val.symm)
    exact ⟨⟨a, .CommittedPages⟩, ite_eq_left e, rfl, rfl⟩
  | loaded =>
    have e : v = vm.pool.LOADED := UScalar.eq_of_val_eq (h.trans loaded_val.symm)
    have ne : ¬ v = vm.pool.COMMITTED := fun o =>
      absurd (h.symm.trans ((congrArg UScalar.val o).trans committed_val)) (by decide)
    exact ⟨⟨a, .LoadedPages⟩, (ite_eq_right ne).trans (ite_eq_left e), rfl, rfl⟩

/-- The frame of a zero plan in flight, for the process that holds it. -/
theorem frame_given {f : Nat} {k : FrameKind} {a : U64} {kernel : Kernel} (h : s.Holds)
    (hR : PoolRepr pool s.pool) (hf : ⟨f, k⟩ ∈ s.pool.chainAt i)
    (ha : a.val = s.pool.addressOf f) (hz : zeroedFrame regions.cursor = some a)
    (hk : s.kernel.count p k.item 1 .credit false = .ok kernel) :
    ∃ b, FrameGiven pool regions.cursor (some b) ∧
      Returns s p i kernel (s.pool.giveBack i f) (some b) := by
  obtain ⟨v, hv, e⟩ := spec_iff.1 (kind_held hR (sound_of_holds h) hf ha)
  obtain ⟨b, hb, e1, e2⟩ := returnedOf_kind e a
  refine ⟨b, ⟨v, fun a' o => ?_, by rw [hz]; exact hb⟩,
    f, k, hf, by rw [e1]; exact ha, e2, hk, rfl⟩
  obtain rfl := Option.some.inj (hz.symm.trans o)
  exact hv

/-- A charge or a credit keeps the number of the rows. -/
theorem rows_count {c : CountedItem} {n : UInt64} {d : Direction} (h : s.Holds)
    (hk : s.kernel.count p c n d false = .ok s'.kernel) : s'.rows = s.rows := by
  unfold State.rows
  rw [(count_effect (holds_iff.1 h).1.kernel hk).2.1]

/-! ## A page less in a row -/

/-- The row of `link` holds the region `r` from `v`, and `g` is that row with a page less. -/
structure PageRow (regions : vm.Regions) (rows : Slice vm.Row) (l : List Region) (v : Nat)
    (link : U32) (row g : vm.Row) (r : Region) : Prop where
  mem : r ∈ l
  start : r.start = v
  used : bitAt regions.used (link.val - 1) = true
  found : rowAt rows link.val = some row
  region : regionOfRow row = some r
  less : vm.acknowledge.with_page_less rows link = ok g
  links : g.start = row.start ∧ g.previous = row.previous ∧ g.next = row.next
  after : regionOfRow g = some { r with count := r.count - 1 }

/-- The row of the page whose zero plan is in flight: the frame in transit is counted, so the count
is not 0. -/
theorem page_row {cu : Cursor} {q : Region → Prop} {link : U32} (h : s.Holds)
    (e : s.resolve p = .ok i) (hH : HeadRepr regions rows s i)
    (hx : (s.spaceAt i).reset = false) (hc : (s.spaceAt i).head.cursor = some cu)
    (hv : cu.region = some w.region)
    (ht : transit (s.spaceAt i) (s.pool.chainAt i) = [w.frame])
    (hw : Works (s.spaceAt i).head w q) (hi : InRow regions rows w.region link.val) :
    ∃ row g r, PageRow regions rows (s.spaceAt i).head.regions w.region link row g r := by
  have fits := fits_of_resolve h e
  obtain ⟨r, hm, er, -⟩ := hw
  obtain ⟨-, -, row, h1, h2⟩ := inRow_row (link := link.val) hH.2.rows_eq fits.shape.rows hm
    (by rw [er]; exact hi)
  obtain ⟨-, -, f3, -, -, f6⟩ := region_fields h2
  have hq := fits.counts hx r hm
  simp only [transitOf, hc, Option.bind_some, hv, er, ↓reduceIte, ht,
    List.length_singleton] at hq
  obtain ⟨n, h3, hn⟩ := with_page_less_row h1 (by omega)
  refine ⟨row, _, r, hm, er, hi.2, h1, h2, h3, ⟨rfl, rfl, rfl⟩, (f6 n).trans ?_⟩
  rw [show n.val = r.count - 1 by omega]

/-- The pages behind the page in flight lie in the window. -/
theorem works_window {q : Region → Prop} (h : s.Holds) (e : s.resolve p = .ok i)
    (hw : Works (s.spaceAt i).head w q) :
    VM_START ≤ addressOf (w.page + 1) ∧ addressOf w.stop ≤ VM_END := by
  have sh := (fits_of_resolve h e).shape.rows
  have lt : w.page < w.stop := hw.elim fun _ k => k.2.2.2.2.1
  have h1 := (window_of_works sh hw (Nat.le_refl _) lt).1
  have h2 := (window_of_works sh hw (u := w.stop - 1) (by omega) (by omega)).2
  simp only [addressOf, VM_START, VM_END, PAGE_SIZE] at h1 h2 ⊢
  omega

/-- `find` from the page after the one in flight, on a table set that stands for the space of `s'`,
whose pages there are those of `x`. -/
theorem find_after {x : Space} (h' : s'.Holds)
    (H : Represents (lowerOf tables) (word64 base) (byte bits) s' i)
    (hn : work.next.val = w.page + 1) (hs : work.stop.val = w.stop)
    (hv : VM_START ≤ addressOf (w.page + 1) ∧ addressOf w.stop ≤ VM_END)
    (hu : ∀ u, w.page + 1 ≤ u → u < w.stop → (s'.spaceAt i).leafAt u = x.leafAt u)
    (kept : Option page_tables.Kind) :
    ∃ o, vm.checks.find tables base bits work kept = ok o ∧
      Found s'.pool work.row o (x.next (wanted kept) w.region (w.page + 1) w.stop) := by
  obtain ⟨ho, -, S⟩ := represents_iff.1 H
  have hl := (lt_of_occupied h' ho).1
  obtain ⟨o, e, k⟩ := spec_iff.1 (find_spec S (fits_of_holds h' hl ho).shape
    (frames_in_pool h' hl) (work := work) (by rw [hn]; exact hv.1) (by rw [hs]; exact hv.2)
    kept w.region)
  rw [hn, hs, next_congr hu] at k
  exact ⟨o, e, k⟩

/-- The cursor of the page that `find` gives, in the row of the operation. -/
theorem found_cursor {P : Pool} {row : U32} {o : Option vm.Work} {C : vm.Work → vm.Cursor}
    {D : Work → Cursor} {x : Space} {q : Leaf → Bool} {v a z : Nat}
    (hf : Found P row o (x.next q v a z)) (hi : InRow regions rows v row.val)
    (hC : ∀ c w, WorkRepr regions rows P c w → CursorRepr regions rows P (C c) (some (D w))) :
    CursorRepr regions rows P (o.elim .None C) ((x.next q v a z).map D) := by
  cases hn : x.next q v a z with
  | none =>
    rw [hn] at hf
    cases o with
    | none => exact trivial
    | some c => exact False.elim hf
  | some w =>
    rw [hn] at hf
    cases o with
    | none => exact False.elim hf
    | some c =>
      obtain ⟨h1, h2, h3, h4⟩ := hf
      obtain ⟨m, rfl, -⟩ := next_eq_some hn
      exact hC c _ ⟨by rw [h1]; exact hi, h2, h3, h4⟩

/-- What both operations that return a page have in common: the row, the frame, and the next page
of the step. -/
theorem zeroed_page_facts {cu : Cursor} {kernel : Kernel} {g : Space → Space} (h : s.Holds)
    (e : s.resolve p = .ok i) (hH : HeadRepr regions rows s i) (hR : PoolRepr pool s.pool)
    (hc : (s.spaceAt i).head.cursor = some cu)
    (hcu : cu = .decommit w true ∨ cu = .release w true)
    (hw : WorkRepr regions rows s.pool work w) (hz : zeroedFrame regions.cursor = some work.frame)
    (hf : ⟨w.frame, .committed⟩ ∈ s.pool.chainAt i)
    (hk : s.kernel.count p .committedPages 1 .credit false = .ok kernel)
    (h' : ((returned s i w.frame kernel).changeSpace i g).Holds)
    (H : (s.spaceAt i).reset = false → Represents (lowerOf tables) (word64 base) (byte bits)
      ((returned s i w.frame kernel).changeSpace i g) i)
    (hg : (g (s.spaceAt i)).leaves = (s.spaceAt i).leaves) :
    (∃ row g r, PageRow regions rows (s.spaceAt i).head.regions w.region work.row row g r) ∧
    (∃ b, FrameGiven pool regions.cursor (some b) ∧
      Returns s p i kernel (s.pool.giveBack i w.frame) (some b)) ∧
    ∃ o, vm.checks.find tables base bits work none = ok o ∧
      Found (s.pool.giveBack i w.frame) work.row o
        ((s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop) := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  have ht : transit (s.spaceAt i) (s.pool.chainAt i) = [w.frame] := by
    rcases hcu with rfl | rfl <;> simp [transit, hc, Cursor.inTransit]
  have hv : cu.region = some w.region := by rcases hcu with rfl | rfl <;> rfl
  obtain ⟨hx, q, hq⟩ : (s.spaceAt i).reset = false ∧ ∃ q, Works (s.spaceAt i).head w q := by
    have hs := (fits_of_resolve h e).settled
    rcases hcu with rfl | rfl <;> simp only [Settled, hc] at hs <;> exact ⟨hs.1, _, hs.2.1⟩
  refine ⟨page_row h e hH hx hc hv ht hq hw.1, frame_given h hR hf hw.2.2.2 hz hk, ?_⟩
  refine find_after h' (H hx) hw.2.1 hw.2.2.1 (works_window h e hq) (fun u _ _ => ?_) none
  rw [spaceAt_self (s := returned s i w.frame kernel) hl]
  exact (congrArg (fun l : List Leaf => l.find? (·.page == u)) hg :)

/-- A step that returns a page of a region that stays: its row counts a page less. -/
theorem settles_less {cursor : vm.Cursor} {b : vm.acknowledge.Returned} {o : Option Cursor}
    {last : Step} {link : U32} {row g : vm.Row} {r : Region} {v : Nat}
    (hH : HeadRepr regions rows s i) (hl : Rows (s.spaceAt i).head.regions)
    (hz : zeroedRow regions.cursor = link)
    (L : PageRow regions rows (s.spaceAt i).head.regions v link row g r)
    (hF : Follows tables base bits pool regions.cursor (.Ok cursor))
    (hb : FrameGiven pool regions.cursor (some b)) (hR : Returns s p i s'.kernel s'.pool (some b))
    (hs : (s'.spaceAt i).head = { (s.spaceAt i).head.change v
      (fun r => { r with count := r.count - 1 }) with cursor := o }) (hn : s'.rows = s.rows)
    (hr : CursorRepr regions rows s'.pool cursor o)
    (hd : o = none → Ends (endOf regions.cursor g) last) :
    Settles tables base bits pool regions rows s s' p i
      [recordKey i, itemKey i 0, itemKey i link.val] (stepOf last o) := by
  subst hz
  obtain ⟨ne, goes⟩ := goes_of hr hd
  have hk := rowAt_some L.found
  have hc : (s'.spaceAt i).head.cursor = o := by rw [hs]
  have hv : row.start.val = v := (region_fields L.region).1.symm.trans L.start
  obtain ⟨j, hj, hw⟩ := write_row_same (regions := { regions with cursor := cursor }) ne hk g
  obtain ⟨a1, a2, a3⟩ := rewrite_rows (h := (s.spaceAt i).head)
    (r' := { regions with cursor := cursor }) (f := fun r => { r with count := r.count - 1 })
    hH.2.rows_eq hl hj L.found L.used L.links (fun y _ hy => by
      obtain rfl := Option.some.inj (L.region.symm.trans hy)
      exact L.after) rfl rfl
  rw [hv] at a1
  refine settles_of hF hb L.less (used_after_same ne _ _)
    ⟨?_, ?_, hR, spec_of_eq hw ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hc]
    exact hr
  · rw [hc]
    exact goes
  · rw [Slice.set_val_eq, List.length_set]
    exact hH.1.trans hn.symm
  · rw [hs]
    exact ⟨a1, hH.2.slots_eq, cursorRepr_congr rfl a2 hr⟩
  · exact a3 i _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      fun k => absurd (List.mem_cons_of_mem _ List.mem_cons_self) k
  · show (((linksOf (zeroedRow regions.cursor) g (endingOf regions.cursor cursor g)).map
      (·.val)).eraseDups.map (itemKey i) ++ _).Perm _
    rw [linksOf_same ne, eraseDups_row hk.1]
    exact List.perm_append_comm

/-- The rows without a region are those of the rows in which it counts a page less. -/
theorem remove_less (v : Nat) (l : List Region) :
    (l.map fun r => if r.start = v then { r with count := r.count - 1 } else r).filter
      (·.start != v) = l.filter (·.start != v) := by
  induction l with
  | nil => rfl
  | cons r l ih => by_cases c : r.start = v <;> simp [c, ih]

theorem rowsKept_mono {r r' : vm.Regions} {rows' : Slice vm.Row} {head : Regions}
    {keys keys' : List Key} (k : ∀ a ∈ keys, a ∈ keys')
    (K : RowsKept i r r' rows rows' head keys) : RowsKept i r r' rows rows' head keys' :=
  ⟨K.length_eq, fun n o => K.others_eq n fun m => o (k _ m),
    fun o => K.head_eq fun m => o (k _ m), K.place_eq⟩

/-- The step that returns the last page of a release: the region leaves the table. -/
theorem settles_released {b : vm.acknowledge.Returned} {link : U32} {row g : vm.Row} {r : Region}
    {v : Nat} (h : s.Holds) (hH : HeadRepr regions rows s i)
    (hl : Rows (s.spaceAt i).head.regions) (hz : zeroedRow regions.cursor = link)
    (L : PageRow regions rows (s.spaceAt i).head.regions v link row g r)
    (hF : Follows tables base bits pool regions.cursor (.Ok .None))
    (hb : FrameGiven pool regions.cursor (some b)) (hR : Returns s p i s'.kernel s'.pool (some b))
    (hs : (s'.spaceAt i).head = { ((s.spaceAt i).head.change v
      (fun r => { r with count := r.count - 1 })).remove v with cursor := none })
    (hn : s'.rows = s.rows) (hd : endOf regions.cursor g = .Released) :
    Settles tables base bits pool regions rows s s' p i
      (recordKey i :: borderKeys i rows link.val) .done := by
  subst hz
  have hk := rowAt_some L.found
  have hc : (s'.spaceAt i).head.cursor = none := by rw [hs]
  have hv : row.start.val = v := (region_fields L.region).1.symm.trans L.start
  have out : endingOf regions.cursor .None g = .Released := hd
  obtain ⟨used, hu, bits'⟩ := spec_iff.1 (used_after_spec regions.used hk.1
    (Nat.le_trans hk.2 (Nat.le_trans (Nat.le_of_eq hH.1) (rows_le h))) .Released)
  obtain ⟨⟨regions', rows'⟩, hw, b1, b2, b3, -, -, -, b4⟩ := spec_iff.1 (leave_spec
    (r₁ := { regions with used := used, cursor := .None }) hH.2.rows_eq hl L.found L.used
    L.links.2.1 L.links.2.2 rfl bits')
  rw [hv] at b2 b4
  have hreg : (s'.spaceAt i).head.regions =
      (s.spaceAt i).head.regions.filter (·.start != v) := by
    rw [hs]
    exact remove_less v _
  have cur : regions'.cursor = .None := (congrArg vm.Regions.cursor b1 :)
  have slots : regions'.slots = regions.slots := (congrArg vm.Regions.slots b1 :)
  have hw' : vm.acknowledge.write_row { regions with used := used, cursor := .None } rows
      (zeroedRow regions.cursor) g (endingOf regions.cursor .None g) = ok (regions', rows') := by
    rw [out, write_row_released hk.1]
    exact hw
  refine settles_of hF hb L.less (by rw [out]; exact hu)
    ⟨?_, ?_, hR, spec_of_eq hw' ⟨⟨b3.trans (hH.1.trans hn.symm), ?_, ?_, ?_⟩,
      rowsKept_mono (fun _ => List.mem_cons_of_mem _) (b4 i _ hreg)⟩, ?_⟩
  · rw [hc]
    exact trivial
  · show GoesOn (endingOf regions.cursor .None g) _ _
    rw [hc, out]
    exact rfl
  · rw [hreg]
    exact b2
  · rw [slots, hs]
    exact hH.2.slots_eq
  · rw [cur, hc]
    exact trivial
  · have e : borderKeys i rows (zeroedRow regions.cursor).val =
        ((linksOf (zeroedRow regions.cursor) g .Released).map (·.val)).eraseDups.map
          (itemKey i) := by
      rw [borderKeys, (links_of L.found).1, (links_of L.found).2, ← L.links.2.1, ← L.links.2.2]
      rfl
    show (((linksOf (zeroedRow regions.cursor) g (endingOf regions.cursor .None g)).map
      (·.val)).eraseDups.map (itemKey i) ++ _).Perm _
    rw [out, e]
    exact List.perm_append_comm

/-! ## The cases -/

theorem acknowledged {t : State} {u : Step} (he : s.acknowledge p = .ok (s', step))
    (k : s.acknowledge p = .ok (t, u)) : s' = t ∧ step = u :=
  Prod.mk.inj (Except.ok.inj (he.symm.trans k))

/-- After the map of a page of a commit. -/
theorem settles_commit (h : s.Holds) (e : s.resolve p = .ok i) (hH : HeadRepr regions rows s i)
    (hR : PoolRepr pool s.pool) (hc : (s.spaceAt i).head.cursor = some (.commit w))
    (code : regions.cursor = .Commit work) (hw : WorkRepr regions rows s.pool work w)
    (he : s.acknowledge p = .ok (s', step)) :
    Settles tables base bits pool regions rows s s' p i [itemKey i 0] step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  obtain ⟨hi, hn, hs, hf⟩ := hw
  by_cases lt : w.page + 1 < w.stop
  · obtain ⟨g, hg, ht, k⟩ := acknowledge_commit_next h e hc lt
    obtain ⟨rfl, rfl⟩ := acknowledged he k
    have hq := (fits_of_resolve h e).settled
    simp only [Settled, hc] at hq
    obtain ⟨-, -, -, -, taken⟩ := hq
    have hm := (taken w.frame (by rw [ht]; exact List.mem_cons_self)).1
    obtain ⟨o, ho, hv⟩ := spec_iff.1 (previous_held hR (sound_of_holds h) hm hf)
    rw [hg] at hv
    cases o with
    | none => exact nomatch (show (none : Option Nat) = some (s.pool.addressOf g) from hv)
    | some a =>
      have ha : a.val = s.pool.addressOf g := Option.some.inj hv
      have lt' : work.next.val < work.stop.val := by omega
      obtain ⟨n, -, vn⟩ := spec_iff.1 (U64.add_spec (x := work.next) (y := 1#u64)
        (by scalar_tac))
      have vn : n.val = work.next.val + 1 := vn
      exact settles_moved (cursor := .Commit { work with next := n, frame := a })
        (o := some (.commit { w with page := w.page + 1, frame := g })) hH hl
        (by rw [code]; rfl) (by rw [code]; rfl)
        (by rw [code]; exact Or.inr ⟨lt', some a, ho, n, vn, rfl⟩) rfl
        ⟨hi, vn.trans (congrArg (· + 1) hn), hs, ha⟩ nofun
  · obtain ⟨rfl, rfl⟩ := acknowledged he (acknowledge_commit_last e hc (Nat.not_lt.1 lt))
    exact settles_moved (cursor := .None) (o := none) hH hl (by rw [code]; rfl)
      (by rw [code]; rfl) (by rw [code]; exact Or.inl ⟨by omega, rfl⟩) rfl trivial
      fun _ => by rw [code]; rfl

/-- After the map of a page of an `mprotect`. -/
theorem settles_remap {kind : page_tables.Kind} (h : s.Holds) (e : s.resolve p = .ok i)
    (hH : HeadRepr regions rows s i)
    (hc : (s.spaceAt i).head.cursor = some (.mprotect w (kindOf kind) true))
    (code : regions.cursor = .Mprotect work kind true) (hw : WorkRepr regions rows s.pool work w)
    (he : s.acknowledge p = .ok (s', step))
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i) :
    Settles tables base bits pool regions rows s s' p i [itemKey i 0] step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  obtain ⟨rfl, rfl⟩ := acknowledged he (acknowledge_mprotect_map h e hc)
  have hs := (fits_of_resolve h e).settled
  simp only [Settled, hc] at hs
  obtain ⟨o, ho, hv⟩ := find_after (x := s.spaceAt i) (acknowledge_holds h he) (H hs.1) hw.2.1
    hw.2.2.1 (works_window h e hs.2.1) (fun u hu _ => by
      rw [spaceAt_self hl]
      exact (leafAt_map (s.spaceAt i) ⟨w.page, w.frame, kindOf kind⟩ u).trans
        (ite_eq_right (show ¬ w.page = u by omega))) (some kind)
  exact settles_moved (cursor := o.elim .None (.Mprotect · kind false)) hH hl (by rw [code]; rfl)
    (by rw [code]; rfl) (by rw [code]; exact ⟨o, ho, rfl⟩) rfl
    (found_cursor hv hw.1 fun _ _ k => ⟨k, rfl, rfl⟩) fun _ => by rw [code]; rfl

/-- After the zero plan of a page of a decommit. -/
theorem settles_decommit (h : s.Holds) (e : s.resolve p = .ok i) (hH : HeadRepr regions rows s i)
    (hR : PoolRepr pool s.pool) (hc : (s.spaceAt i).head.cursor = some (.decommit w true))
    (code : regions.cursor = .Decommit work true) (hw : WorkRepr regions rows s.pool work w)
    (he : s.acknowledge p = .ok (s', step))
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i) :
    Settles tables base bits pool regions rows s s' p i
      [recordKey i, itemKey i 0, itemKey i work.row.val] step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  obtain ⟨hf, kernel, hk, k⟩ := acknowledge_decommit_zero h e hc
  obtain ⟨rfl, rfl⟩ := acknowledged he k
  obtain ⟨⟨row, g, r, L⟩, ⟨b, hb, hB⟩, o, ho, hv⟩ := zeroed_page_facts h e hH hR hc (.inl rfl) hw
    (by rw [code]; rfl) hf hk (acknowledge_holds h he) H rfl
  exact settles_less (cursor := o.elim .None (.Decommit · false)) hH
    (fits_of_resolve h e).shape.rows (by rw [code]; rfl) L (by rw [code]; exact ⟨o, ho, rfl⟩) hb hB
    (head_changed (s := returned s i w.frame kernel) hl rfl) (rows_count h hk)
    (found_cursor hv hw.1 fun _ _ k => ⟨k, rfl⟩) fun _ => Or.inl ⟨by rw [code]; rfl, rfl⟩

/-- The end of a step of a release, by the region of the row. -/
theorem endOf_release {g : vm.Row} {r : Region} {zeroing : Bool} (h : regionOfRow g = some r) :
    endOf (.Release work zeroing) g =
      if r.pages ≤ r.progress ∨ r.count = 0 then .Released else .Stopped := by
  obtain ⟨-, h1, h2, h3, -⟩ := region_fields h
  rw [h1, h2, h3]
  rfl

/-- After the zero plan of a page of a step of a release. -/
theorem settles_release (h : s.Holds) (e : s.resolve p = .ok i) (hH : HeadRepr regions rows s i)
    (hR : PoolRepr pool s.pool) (hc : (s.spaceAt i).head.cursor = some (.release w true))
    (code : regions.cursor = .Release work true) (hw : WorkRepr regions rows s.pool work w)
    (he : s.acknowledge p = .ok (s', step))
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i) :
    Settles tables base bits pool regions rows s s' p i
      (acknowledgeKeys i rows work.row.val (.release w true) step) step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  obtain ⟨hf, kernel, hk, r, hm, hr, -, -, k⟩ := acknowledge_release_zero h e hc
  have sh := (fits_of_resolve h e).shape.rows
  have h' := acknowledge_holds h he
  have hz : zeroedRow regions.cursor = work.row := by rw [code]; rfl
  have hz' : zeroedFrame regions.cursor = some work.frame := by rw [code]; rfl
  cases hn : (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
  | some w' =>
    rw [hn] at k
    obtain ⟨rfl, rfl⟩ := acknowledged he k
    obtain ⟨⟨row, g, r', L⟩, ⟨b, hb, hB⟩, o, ho, hv⟩ :=
      zeroed_page_facts h e hH hR hc (.inr rfl) hw hz' hf hk h' H rfl
    have cur := found_cursor (C := (.Release · false)) (D := (.release · false)) hv hw.1
      fun _ _ k => ⟨k, rfl⟩
    rw [hn] at cur
    exact settles_less (o := some (.release w' false)) (last := .again) hH sh hz L
      (by rw [code]; exact ⟨o, ho, rfl⟩) hb hB
      (head_changed (s := returned s i w.frame kernel) hl rfl) (rows_count h hk) cur nofun
  | none =>
    obtain ⟨r', hr'⟩ : ∃ r' : Region, r' = { r with count := r.count - 1 } := ⟨_, rfl⟩
    have k : s.acknowledge p = .ok ((returned s i w.frame kernel).changeSpace i fun x =>
        ended r' (lowered w.region x),
        if r'.pages ≤ r'.progress ∨ r'.count = 0 then .done else .again) := by
      rw [hn] at k
      rw [hr']
      exact k
    obtain ⟨rfl, rfl⟩ := acknowledged he k
    obtain ⟨⟨row, g, r₁, L⟩, ⟨b, hb, hB⟩, o, ho, hv⟩ := zeroed_page_facts h e hH hR hc (.inr rfl)
      hw hz' hf hk h' H (ended_eq r' (lowered w.region (s.spaceAt i))).2.2.1
    rw [hn] at hv
    cases o with
    | some c => exact False.elim hv
    | none =>
      obtain rfl : r = r₁ := eq_of_start sh hm L.mem (hr.trans L.start.symm)
      have out : endOf regions.cursor g =
          if r'.pages ≤ r'.progress ∨ r'.count = 0 then .Released else .Stopped := by
        rw [code, hr']
        exact endOf_release L.after
      have hF : Follows tables base bits pool regions.cursor (.Ok .None) := by
        rw [code]
        exact ⟨none, ho, rfl⟩
      have start : r'.start = w.region := by rw [hr']; exact hr
      by_cases hd : r'.pages ≤ r'.progress ∨ r'.count = 0
      · rw [ite_eq_left hd] at out ⊢
        refine settles_released h hH sh hz L hF hb hB
          (head_changed (s := returned s i w.frame kernel) hl ?_) (rows_count h hk) out
        show (ended r' (lowered w.region (s.spaceAt i))).head = _
        rw [ended, ite_eq_left hd, start]
        rfl
      · rw [ite_eq_right hd] at out ⊢
        refine settles_less (o := none) (last := .again) hH sh hz L hF hb hB
          (head_changed (s := returned s i w.frame kernel) hl ?_) (rows_count h hk) trivial
          fun _ => Or.inr ⟨out, rfl⟩
        show (ended r' (lowered w.region (s.spaceAt i))).head = _
        rw [ended, ite_eq_right hd]
        rfl

/-- After a zero plan of a step of a revocation. -/
theorem settles_revoke {f left : Nat} {x n : U64} (h : s.Holds) (e : s.resolve p = .ok i)
    (hH : HeadRepr regions rows s i) (hR : PoolRepr pool s.pool)
    (hc : (s.spaceAt i).head.cursor = some (.revoke f left))
    (code : regions.cursor = .Revoke x n) (hx : x.val = s.pool.addressOf f) (hn : n.val = left)
    (he : s.acknowledge p = .ok (s', step)) :
    Settles tables base bits pool regions rows s s' p i [recordKey i, itemKey i 0] step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  obtain ⟨k, rest, hch, kernel, hk, q⟩ := acknowledge_revoke h e hc
  obtain ⟨rfl, rfl⟩ := acknowledged he q
  have hf : ⟨f, k⟩ ∈ s.pool.chainAt i := hch ▸ List.mem_cons_self
  obtain ⟨b, hb, hB⟩ := frame_given (regions := regions) h hR hf hx (by rw [code]; rfl) hk
  obtain ⟨o, ho, hv⟩ := spec_iff.1 (next_held hR (sound_of_holds h) hf hx)
  have ha : after f (s.pool.chainAt i) = rest.head?.map (·.frame) := by
    have nd := (fits_of_resolve h e).shape.chain
    rw [hch] at nd ⊢
    exact after_eq (a := []) nd
  rw [ha] at hv
  suffices q : ∃ cursor, Follows tables base bits pool (.Revoke x n) (.Ok cursor) ∧
      CursorRepr regions rows (s.pool.giveBack i f) cursor (revokeNext rest left) from
    q.elim fun cursor q => settles_head (b := some b) hH (by rw [code]; rfl)
      (by rw [code]; exact q.1) hb hB (head_changed (s := returned s i f kernel) hl rfl)
      (rows_count h hk) q.2 fun _ => Or.inr ⟨by rw [code]; rfl, rfl⟩
  cases rest with
  | nil =>
    cases o with
    | some y => exact nomatch (show some y.val = none from hv)
    | none =>
      refine ⟨.None, ⟨none, ho, rfl⟩, ?_⟩
      rw [revokeNext]
      split <;> exact trivial
  | cons g rest =>
    cases o with
    | none => exact nomatch (show (none : Option Nat) = some (s.pool.addressOf g.frame) from hv)
    | some y =>
      have hy : y.val = s.pool.addressOf g.frame := Option.some.inj hv
      by_cases h2 : 2 ≤ left
      · obtain ⟨m, -, hm⟩ := count_less n (by omega)
        refine ⟨.Revoke y m, ⟨some y, ho, Or.inr ⟨m, hm, by omega, rfl⟩⟩, ?_⟩
        rw [revokeNext, ite_eq_left h2]
        exact ⟨hy, show m.val = left - 1 by omega⟩
      · refine ⟨.None, ⟨some y, ho, Or.inl ⟨by omega, rfl⟩⟩, ?_⟩
        rw [revokeNext, ite_eq_right h2]
        exact trivial

theorem in_row_of {v a link : Nat} (hi : InRow regions rows v link) (o : some v = some a) :
    InRow regions rows a link := Option.some.inj o ▸ hi

/-- **The checks of an acknowledgement** of a plan in flight succeed, and their record leads to the
state and to the step of the specification, with the write set of `acknowledgeKeys`. -/
theorem acknowledge_settles {cu : Cursor} (h : s.Holds) (e : s.resolve p = .ok i)
    (hH : HeadRepr regions rows s i) (hR : PoolRepr pool s.pool)
    (hc : (s.spaceAt i).head.cursor = some cu) (he : s.acknowledge p = .ok (s', step))
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i) :
    ∃ link, (∀ start, cu.region = some start → InRow regions rows start link) ∧
      Settles tables base bits pool regions rows s s' p i (acknowledgeKeys i rows link cu step)
        step := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  have hr := hH.2.cursor_eq
  rw [hc] at hr
  cases code : regions.cursor with
  | None =>
    rw [code] at hr
    exact False.elim hr
  | Commit work =>
    rw [code] at hr
    cases cu with
    | commit w =>
      have hw : WorkRepr regions rows s.pool work w := hr
      refine ⟨work.row.val, fun _ => in_row_of hw.1, ?_⟩
      rw [show acknowledgeKeys i rows work.row.val (.commit w) step = [itemKey i 0] by
        cases step <;> rfl]
      exact settles_commit h e hH hR hc code hw he
    | _ => exact False.elim hr
  | Decommit work z =>
    rw [code] at hr
    cases cu with
    | decommit w zeroing =>
      obtain ⟨hw, rfl⟩ : WorkRepr regions rows s.pool work w ∧ z = zeroing := hr
      refine ⟨work.row.val, fun _ => in_row_of hw.1, ?_⟩
      cases z with
      | false =>
        obtain ⟨rfl, rfl⟩ := acknowledged he (acknowledge_decommit_unmap e hc)
        exact settles_moved (cursor := .Decommit work true) (o := some (.decommit w true)) hH hl
          (by rw [code]; rfl) (by rw [code]; rfl) (by rw [code]; exact rfl) rfl ⟨hw, rfl⟩ nofun
      | true =>
        rw [show acknowledgeKeys i rows work.row.val (.decommit w true) step =
          [recordKey i, itemKey i 0, itemKey i work.row.val] by cases step <;> rfl]
        exact settles_decommit h e hH hR hc code hw he H
    | _ => exact False.elim hr
  | Mprotect work kind m =>
    rw [code] at hr
    cases cu with
    | mprotect w k mapping =>
      obtain ⟨hw, rfl, rfl⟩ : WorkRepr regions rows s.pool work w ∧ kindOf kind = k ∧
        m = mapping := hr
      refine ⟨work.row.val, fun _ => in_row_of hw.1, ?_⟩
      cases m with
      | false =>
        obtain ⟨rfl, rfl⟩ := acknowledged he (acknowledge_mprotect_unmap e hc)
        exact settles_moved (cursor := .Mprotect work kind true)
          (o := some (.mprotect w (kindOf kind) true)) hH hl (by rw [code]; rfl)
          (by rw [code]; rfl) (by rw [code]; exact rfl) rfl ⟨hw, rfl, rfl⟩ nofun
      | true =>
        rw [show acknowledgeKeys i rows work.row.val (.mprotect w (kindOf kind) true) step =
          [itemKey i 0] by cases step <;> rfl]
        exact settles_remap h e hH hc code hw he H
    | _ => exact False.elim hr
  | Release work z =>
    rw [code] at hr
    cases cu with
    | release w zeroing =>
      obtain ⟨hw, rfl⟩ : WorkRepr regions rows s.pool work w ∧ z = zeroing := hr
      refine ⟨work.row.val, fun _ => in_row_of hw.1, ?_⟩
      cases z with
      | false =>
        obtain ⟨rfl, rfl⟩ := acknowledged he (acknowledge_release_unmap e hc)
        exact settles_moved (cursor := .Release work true) (o := some (.release w true)) hH hl
          (by rw [code]; rfl) (by rw [code]; rfl) (by rw [code]; exact rfl) rfl ⟨hw, rfl⟩ nofun
      | true => exact settles_release h e hH hR hc code hw he H
    | _ => exact False.elim hr
  | Revoke x n =>
    rw [code] at hr
    cases cu with
    | revoke f left =>
      obtain ⟨hx, hn⟩ : x.val = s.pool.addressOf f ∧ n.val = left := hr
      refine ⟨0, fun a o => (nomatch (show (none : Option Nat) = some a from o)), ?_⟩
      rw [show acknowledgeKeys i rows 0 (.revoke f left) step = [recordKey i, itemKey i 0] by
        cases step <;> rfl]
      exact settles_revoke h e hH hR hc code hx hn he
    | _ => exact False.elim hr

end Krepi.Proofs.Vm.Refinement.EntryLemmas
