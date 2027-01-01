module

public import Krepi.Proofs.Vm.OperationLemmas
public import Krepi.Proofs.Vm.Refinement.FindLemmas
public import Krepi.Proofs.Vm.Refinement.ReserveLemmas
public import Krepi.Proofs.Vm.Refinement.StartLemmas
import Krepi.Proofs.Vm.Refinement.PlaceLemmas
import Krepi.Proofs.Vm.Refinement.StandsAfterLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `decommit`

- `checks_decommit_spec`: the checks of a `decommit` refuse what `State.decommit` refuses, in its
  order, and otherwise give the cursor that it starts with (`Begun`); `checks_decommit_none`, for
  the result without a page, which `all_committed` never gives there;
- `operations_decommit_spec`: the operation at any fault-injection point (`Written`), and
  `operations_decommit_refused`, with any buffer, when its write-back is refused;
- `decommit_refines`: the statement `Decommit`.

Before them stands what `commit`, `decommit` and `mprotect` share: a check of a body against a check
of the specification (`spec_check`) and the region of a range with its row (`region_read`). The
pages of a committed range (`committed_read`) and the start of an operation (`start_written`) are
for `decommit` and `mprotect` alone.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (Key ObjectRef)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat agrees_ok_iff agrees_err_iff)
open Krepi.Proofs.Vm.FitsLemmas (withCursor)
open Krepi.Proofs.Vm.OperationLemmas (decommit_holds)
open Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.StandsLemmas
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok fits_of_holds)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.TablesLemmas Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {t t' : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {tables : LowerTables} {base : U64} {bits : U8} {buffer buffer' : objects.WriteSet}
  {audit audit' : objects.Audit} {process : objects.ObjectRef} {address pages stop : U64}
  {s : State} {i : Nat}

/-! ## Steps of a body -/

section Steps

variable {T α β γ : Type} {p : β → Prop} {g : Bool → Except Krepi.Spec.Vm.Error γ}

/-- The error that leaves a body through the operator `?`. -/
theorem spec_out {x : vm.Error} {G : core.result.Result T vm.Error → Result β} {v : β}
    (h : G (.Err x) = ok v) (k : p v) :
    Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame vm.Error) (.Err x)) G ⦃ p ⦄ :=
  spec_bind_eq (from_residual_err x) (spec_of_eq h k)

/-- A check of a body that agrees with the next check `e` of the specification `g`, which takes a
fault-injection point: its error is that of `g`, and its value goes on. -/
theorem spec_check {m : Result (core.result.Result T vm.Error)} {e : Except Krepi.Spec.Vm.Error α}
    {rel : T → α → Prop} {F : Bool → α → Except Krepi.Spec.Vm.Error γ}
    {K : core.ops.control_flow.ControlFlow (core.result.Result Never vm.Error) T → Result β}
    (he : ∀ armed, g armed = e.bind (F armed))
    (h : m ⦃ r => Agrees rel errorOf r e ⦄)
    (bad : ∀ x, (∀ armed, g armed = .error (errorOf x)) → K (.Break (.Err x)) ⦃ p ⦄)
    (good : ∀ v b, e = .ok b → (∀ armed, g armed = F armed b) → rel v b →
      K (.Continue v) ⦃ p ⦄) :
    Std.bind m (fun r => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) K) ⦃ p ⦄ := by
  refine spec_bind_of h fun r k => ?_
  cases r with
  | Ok v =>
    obtain ⟨b, hb, k⟩ := agrees_ok_iff.mp k
    exact spec_bind_eq (branch_ok v)
      (good v b hb (fun armed => (he armed).trans (check_ok hb _)) k)
  | Err x =>
    exact spec_bind_eq (branch_err x)
      (bad x fun armed => (he armed).trans (check_error (agrees_err_iff.mp k) _))

/-- The resolution of the reference, as the first check of a body that borrows the table. -/
theorem spec_record {F : Bool → Nat → Except Krepi.Spec.Vm.Error γ}
    {K : objects.ObjectTable → (objects.ObjectTable → objects.ObjectTable) →
      core.ops.control_flow.ControlFlow (core.result.Result Never vm.Error) objects.QuotaRecord →
      Result β}
    (he : ∀ armed, g armed = (s.resolve (refOf process)).bind (F armed))
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (bad : ∀ back x, InPlace t back → (∀ armed, g armed = .error (errorOf x)) →
      K t back (.Break (.Err x)) ⦃ p ⦄)
    (good : ∀ back R, InPlace t back → s.resolve (refOf process) = .ok i →
      recordOf R = s.recordAt i → (∀ armed, g armed = F armed i) →
      K t back (.Continue R) ⦃ p ⦄) :
    Std.bind (vm.checks.record_of t process) (Std.uncurry fun r => Std.uncurry fun u back =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (K u back)) ⦃ p ⦄ := by
  refine spec_bind_of (record_of_spec hT process) ?_
  rintro ⟨r, u, back⟩ ⟨⟨hu, hb⟩, k⟩
  obtain rfl : t = u := hu.symm
  rw [uncurry_apply_pair, uncurry_apply_pair]
  cases hr : s.resolve (refOf process) with
  | ok j =>
    rw [hr] at k
    cases r with
    | Err e => exact False.elim k
    | Ok R =>
      obtain ⟨hj, hR⟩ := k
      obtain rfl : i = j := (hj.trans hi).symm
      exact spec_bind_eq (branch_ok R)
        (good back R hb hr hR fun armed => (he armed).trans (check_ok hr _))
  | error y =>
    rw [hr] at k
    cases r with
    | Ok R => exact False.elim k
    | Err e =>
      obtain rfl : errorOf e = y := k
      exact spec_bind_eq (branch_err e)
        (bad back e hb fun armed => (he armed).trans (check_error hr _))

end Steps

/-! ## The range and its region -/

/-- The range of a call that passes its check. -/
theorem range_fields (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ()) :
    address.val % 4096 = 0 ∧ 1 ≤ pages.val ∧ pages.val ≤ 512 ∧
      275951648768 ≤ address.val ∧ address.val + 4096 * pages.val ≤ 277025390592 := by
  have k := checkRange_ok.1 c
  rw [word64_toNat, word64_toNat] at k
  exact k

/-- The pages `w` of a call from `address` to before `stop`, in the row of the region `x`, which
the code reads. -/
structure Located (regions : vm.Regions) (rows : Slice vm.Row) (s : State) (i : Nat)
    (address stop : U64) (w : vm.Work) (x : Region) : Prop where
  mem : x ∈ (s.spaceAt i).head.regions
  inRow : InRow regions rows x.start w.row.val
  next : w.next.val = pageOf address.val
  last : w.stop = stop
  row : ∃ n row, vm.regions.index w.row = ok n ∧ Slice.index_usize rows n = ok row ∧
    n.val + 1 = w.row.val ∧ rowAt rows w.row.val = some row ∧ regionOfRow row = some x

/-- `in_region` of a range that has passed its check. -/
theorem region_read (h : s.Holds) (ho : s.occupied i = true) (hl : i < s.spaces.length)
    (hH : HeadRepr regions rows s i)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val) :
    vm.checks.in_region regions rows address stop ⦃ o =>
      Agrees (Located regions rows s i address stop) errorOf o
        ((s.spaceAt i).head.checkRegion (word64 address) (word64 pages)) ⦄ := by
  have hW := (fits_of_holds h hl ho).shape.rows
  obtain ⟨o, e, k⟩ := spec_iff.1 (in_region_spec hH.2.rows_eq hW (range_fields c).1 hs)
  refine spec_iff.2 ⟨o, e, ?_⟩
  cases hx : (s.spaceAt i).head.checkRegion (word64 address) (word64 pages) with
  | error y =>
    rw [hx] at k
    cases o with
    | Ok w => exact False.elim k
    | Err e => exact k
  | ok x =>
    rw [hx] at k
    cases o with
    | Err e => exact False.elim k
    | Ok w =>
      obtain ⟨k1, k2, k3, -⟩ := k
      have hx := ((checkRegion_ok hW (checkRange_ok.1 c).1).1 hx).1
      obtain ⟨h0, -, row, hr, hf⟩ := inRow_row hH.2.rows_eq hW hx k1
      obtain ⟨n, e1, v⟩ := spec_iff.1 (index_spec w.row h0)
      have hr' : rowAt rows (n.val + 1) = some row := by rw [v]; exact hr
      obtain ⟨hn, er⟩ := List.getElem?_eq_some_iff.1 (show rows.val[n.val]? = some row from hr')
      exact agrees_ok_iff.2 ⟨x, rfl, hx, k1, k2, k3, n, row, e1,
        (slice_index_eq rows n hn).trans (congrArg ok er), v, hr, hf⟩

/-- The pages of a range by their numbers, all in the window. -/
theorem Located.bounds {w : vm.Work} {x : Region}
    (L : Located regions rows s i address stop w x)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val) :
    pageOf (word64 address).toNat = w.next.val ∧
      pageOf (word64 address).toNat + (word64 pages).toNat = w.stop.val ∧
      VM_START ≤ addressOf w.next.val ∧ addressOf w.stop.val ≤ VM_END ∧
      w.next.val + 1 ≤ w.stop.val ∧ w.stop.val ≤ w.next.val + 512 := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := range_fields c
  have e1 := L.next
  have e2 : w.stop.val = pageOf address.val + pages.val :=
    (congrArg UScalar.val L.last).trans hs
  rw [word64_toNat, word64_toNat]
  have a : pageOf address.val = address.val / 4096 := rfl
  have b1 : VM_START ≤ addressOf w.next.val ↔ 275951648768 ≤ 4096 * w.next.val := Iff.rfl
  have b2 : addressOf w.stop.val ≤ VM_END ↔ 4096 * w.stop.val ≤ 277025390592 := Iff.rfl
  rw [b1, b2]
  omega

/-! ## The tables of the process -/

/-- The table set of a call whose reference resolves and that finds no plan in flight stands for the
space of the process, whose tables have not been reset. -/
theorem given_at (hi : (refOf process).slot.toNat = i) (c : s.resolve (refOf process) = .ok i)
    (hc : (s.spaceAt i).head.cursor = none)
    (hG : TablesGiven tables base bits s (refOf process)) :
    Represents (lowerOf tables) (word64 base) (byte bits) s i ∧ s.Running (refOf process) := by
  subst hi
  have H := hG c hc
  exact ⟨H, congrArg Except.isOk c, (represents_iff.1 H).2.1⟩

/-- `all_committed` of a range: the first page that the operation changes, when every page is
committed. -/
theorem committed_read {w : vm.Work} {x : Region} (h : s.Holds) (ho : s.occupied i = true)
    (hl : i < s.spaces.length) (H : Represents (lowerOf tables) (word64 base) (byte bits) s i)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val)
    (L : Located regions rows s i address stop w x) (kept : Option page_tables.Kind)
    (region : Nat) : vm.checks.all_committed tables base bits w kept ⦃ o =>
      Agrees (fun o _ => Found s.pool w.row o ((s.spaceAt i).next (wanted kept) region
          (pageOf (word64 address).toNat)
          (pageOf (word64 address).toNat + (word64 pages).toNat))) errorOf o
        ((s.spaceAt i).checkAllCommitted (word64 address) (word64 pages)) ⦄ := by
  obtain ⟨-, -, S⟩ := represents_iff.1 H
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := L.bounds c hs
  obtain ⟨o, e, k⟩ := spec_iff.1 (all_committed_spec S (fits_of_holds h hl ho).shape
    (frames_in_pool h hl) p3 p4 (Nat.le_of_succ_le p5) kept region)
  refine spec_iff.2 ⟨o, e, ?_⟩
  cases o with
  | Ok o =>
    refine agrees_ok_iff.2 ⟨(), checkAllCommitted_ok.2 fun q h1 h2 => ?_, ?_⟩
    · exact k.1 q (by rw [← p1]; exact h1) (by rw [← p2]; exact h2)
    · show Found s.pool w.row o ((s.spaceAt i).next (wanted kept) region _ _)
      rw [p2, p1]
      exact k.2
  | Err y =>
    obtain ⟨rfl, q, h1, h2, h3⟩ := k
    refine agrees_err_iff.2 (ite_eq_right fun a => ?_)
    have a : (s.spaceAt i).checkAllCommitted (word64 address) (word64 pages) = .ok () :=
      ite_eq_left a
    obtain ⟨m, hm⟩ := checkAllCommitted_ok.1 a q (by rw [p1]; exact h1) (by rw [p2]; exact h2)
    exact nomatch h3.symm.trans hm

/-- The pages that a walk found, in the row of the region, are those of the specification. -/
theorem work_of_found {P : Pool} {x : Space} {q : Leaf → Bool} {region a b : Nat} {row : U32}
    {c : vm.Work} {w : Work} (hi : InRow regions rows region row.val)
    (hn : x.next q region a b = some w) (hf : Found P row (some c) (some w)) :
    WorkRepr regions rows P c w := by
  obtain ⟨m, rfl, -⟩ := next_eq_some hn
  obtain ⟨h1, h2, h3, h4⟩ := hf
  exact ⟨by rw [h1]; exact hi, h2, h3, h4⟩

/-! ## The start of an operation -/

/-- The end of a call by its first page: without one the result `e`, otherwise the cursor `cu` of
the page with its plan, which an armed fault-injection point refuses. -/
def startAt (s : State) (i : Nat) (armed : Bool) (e : Except Krepi.Spec.Vm.Error (State × Step))
    (cu : Work → Cursor) : Option Work → Except Krepi.Spec.Vm.Error (State × Step)
  | none => e
  | some w => if armed = true then .error .injectedFault
      else .ok (s.changeSpace i (withCursor · (some (cu w))), .plan (cu w).plan)

/-- What the checks of a call `g` of process slot `i` leave to `start`, for the cursor `c` of the
code and `cu` of the specification. -/
structure Begun (regions : vm.Regions) (rows : Slice vm.Row) (tables : LowerTables) (base : U64)
    (bits : U8) (s : State) (i : Nat) (c : vm.Cursor) (cu : Cursor)
    (g : Bool → Except Krepi.Spec.Vm.Error (State × Step)) : Prop where
  slot : i < s.spaces.length
  idle : (s.spaceAt i).head.cursor = none
  stands : Represents (lowerOf tables) (word64 base) (byte bits) s i
  cursor : CursorRepr regions rows s.pool c (some cu)
  holds : (s.changeSpace i (withCursor · (some cu))).Holds
  starts : ∀ armed, g armed = if armed = true then .error .injectedFault
    else .ok (s.changeSpace i (withCursor · (some cu)), .plan cu.plan)

/-- What an operation of process slot `i` leaves, for the result `e` of the specification: its
state and its step, with a write set of the keys `keys`, or its error with nothing changed. -/
def Written (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : LowerTables) (base : U64) (bits : U8) (buffer : objects.WriteSet)
    (audit : objects.Audit) (i : Nat) (keys : Step → List Key)
    (e : Except Krepi.Spec.Vm.Error (State × Step)) (r : core.result.Result vm.Step vm.Error)
    (t' : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable)
    (regions' : vm.Regions) (rows' : Slice vm.Row) (tables' : LowerTables)
    (buffer' : objects.WriteSet) (audit' : objects.Audit) : Prop :=
  ObjectsKept t t' back buffer' audit audit' ∧
    ((∃ o s' step, r = .Ok o ∧ e = .ok (s', step) ∧
        TableStep tables tables' base bits s'.pool o step ∧
        tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
        TablesBetween tables' base bits s' i ∧ Staged buffer buffer' 0 (keys step) ∧
        RowsKept i regions regions' rows rows' (s'.spaceAt i).head (keys step)) ∨
      ∃ x, r = .Err x ∧ e = .error (errorOf x) ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧
        tables' = tables)

/-- What a call leaves, with the borrow of another function. -/
theorem kept_back {f f' : objects.ObjectTable → objects.ObjectTable}
    (K : ObjectsKept t t' f buffer' audit audit') (h : InPlace t f') :
    ObjectsKept t t' f' buffer' audit audit' :=
  ⟨K.emptied, h, K.counts_eq, K.entries_eq, K.audit_eq⟩

/-- An operation that its checks refuse. -/
theorem written_refused {keys : Step → List Key} {e : Except Krepi.Spec.Vm.Error (State × Step)}
    {x : vm.Error} {back : objects.ObjectTable → objects.ObjectTable} (hb : InPlace t back)
    (he : e = .error (errorOf x)) :
    Written t regions rows tables base bits buffer audit i keys e (.Err x) t back regions rows
      tables { buffer with len := 0#usize } audit :=
  ⟨objectsKept_same audit hb rfl, .inr ⟨x, rfl, he, rfl, rfl, rfl, rfl⟩⟩

/-- `start` after the checks of a call, at any fault-injection point. -/
theorem start_written {c : vm.Cursor} {cu : Cursor} {keys : Step → List Key}
    {g : Bool → Except Krepi.Spec.Vm.Error (State × Step)} (hU : Usize64) (audit : objects.Audit)
    (point : objects.FaultPoint) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (h0 : WriteSetRepr buffer .empty) (B : Begun regions rows tables base bits s i c cu g)
    (hk : keys (.plan cu.plan) = [itemKey i 0]) :
    vm.operations.start t regions tables base bits buffer audit process c point ⦃
      r t' back regions' tables' buffer' audit' =>
      Written t regions rows tables base bits buffer audit i keys (g point.armed) r t' back
        regions' rows tables' buffer' audit' ⦄ := by
  have idle : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w) := fun w o =>
    nomatch B.idle.symm.trans o
  obtain ⟨⟨r, t', back, regions', tables', ws', au⟩, hx, ⟨k, hs⟩, ha, hn⟩ := spec_iff.1
    (start_spec (t := t) hU audit point hH h0 ((refOf_slot_toNat process).symm.trans hi) B.slot idle
      B.stands B.cursor B.holds)
  refine spec_iff.2 ⟨_, hx, k, ?_⟩
  by_cases hp : point.armed = true
  · obtain ⟨r1, r2, r3, r4⟩ := ha hp
    exact .inr ⟨.InjectedFault, r1, (B.starts _).trans (ite_eq_left hp), r2, r3, rfl, r4⟩
  · obtain ⟨o, r1, k1, k2, k3, k4, k5⟩ := hn (Bool.eq_false_iff.2 hp)
    exact .inl ⟨o, _, _, r1, (B.starts _).trans (ite_eq_right hp), k1, k2.trans hT, k3, k4,
      by rw [hk]; exact hs, by rw [hk]; exact k5⟩

/-! ## The specification of a call -/

/-- Two blocks of a specification that begin with the same check. -/
theorem bind_same {ε α β : Type} {x : Except ε α} {f f' : α → Except ε β}
    (h : ∀ a, f a = f' a) : x.bind f = x.bind f' :=
  congrArg x.bind (funext h)

/-- `State.decommit` as its checks in their order and the start at the first page. -/
theorem decommit_eq (s : State) (p : ObjectRef) (a n : UInt64) (armed : Bool) :
    s.decommit p a n armed =
      (checkRange WINDOW a n).bind fun _ => (s.resolve p).bind fun i =>
        ((s.spaceAt i).head.checkRegion a n).bind fun r => r.checkLive.bind fun _ =>
          (s.spaceAt i).head.checkIdle.bind fun _ =>
            ((s.spaceAt i).checkAllCommitted a n).bind fun _ =>
              startAt s i armed (.error .notCommitted) (.decommit · false)
                ((s.spaceAt i).next (wanted none) r.start (pageOf a.toNat)
                  (pageOf a.toNat + n.toNat)) := by
  unfold State.decommit
  refine bind_same fun _ => bind_same fun i => bind_same fun r => bind_same fun _ =>
    bind_same fun _ => bind_same fun _ => ?_
  show _ = startAt s i armed (.error .notCommitted) (.decommit · false)
    ((s.spaceAt i).next (fun _ => true) r.start (pageOf a.toNat) (pageOf a.toNat + n.toNat))
  dsimp only
  cases (s.spaceAt i).next (fun _ => true) r.start (pageOf a.toNat) (pageOf a.toNat + n.toNat) <;>
    cases armed <;> rfl

/-! ## The checks -/

/-- `checks.decommit`: the first error of `State.decommit`, whatever its fault-injection point, or
the cursor of the first page. -/
theorem checks_decommit_spec (address pages : U64) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (hG : TablesGiven tables base bits s (refOf process)) :
    vm.checks.decommit t regions rows tables base bits process address pages ⦃ r t' back =>
      (t' = t ∧ InPlace t back) ∧ match r with
        | .Err e => ∀ armed, s.decommit (refOf process) (word64 address) (word64 pages) armed =
            .error (errorOf e)
        | .Ok c => ∃ w, Begun regions rows tables base bits s i c (.decommit w false)
            (s.decommit (refOf process) (word64 address) (word64 pages)) ⦄ := by
  have he := decommit_eq s (refOf process) (word64 address) (word64 pages)
  unfold vm.checks.decommit
  refine spec_check he (range_call address pages)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_refl t⟩, he⟩) fun _ _ c1 he hs => ?_
  refine spec_record he hT hi
    (fun _ _ hb he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ hb c2 _ he => ?_
  obtain ⟨-, ho, hl⟩ := resolve_ok h c2
  refine spec_check he (region_read h ho hl hH c1 hs)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ x _ he L => ?_
  obtain ⟨n, row, e1, e2, -, -, hr⟩ := L.row
  refine spec_bind_eq e1 (spec_bind_eq e2 (spec_check he (live_spec hr)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ _ he _ => ?_))
  refine spec_check he (idle_spec hH.2.cursor_eq)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ _ he hc => ?_
  obtain ⟨H, hp⟩ := given_at hi c2 hc.2 hG
  refine spec_check he (committed_read h ho hl H c1 hs L none x.start)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun o _ _ he hf => ?_
  cases hn : (s.spaceAt i).next (wanted none) x.start (pageOf (word64 address).toNat)
      (pageOf (word64 address).toNat + (word64 pages).toNat) with
  | none =>
    rw [hn] at hf
    cases o with
    | some c => exact False.elim hf
    | none =>
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_handed hb⟩,
        fun armed => (he armed).trans (congrArg (startAt s i armed _ _) hn)⟩
  | some v =>
    rw [hn] at hf
    cases o with
    | none => exact False.elim hf
    | some c =>
      have he := fun armed => (he armed).trans (congrArg (startAt s i armed _ _) hn)
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_handed hb⟩, v, hl, hc.2, H,
        ⟨work_of_found L.inRow hn hf, rfl⟩,
        decommit_holds h hp ((he false).trans (ite_eq_right Bool.false_ne_true)), he⟩

/-- `checks.decommit` when `all_committed` gives no page, which it does for no range that passes the
checks before it. -/
theorem checks_decommit_none {b : objects.ObjectTable → objects.ObjectTable} {w : vm.Work}
    {R : objects.QuotaRecord} {n : Usize} {row : vm.Row}
    (h1 : vm.checks.range address pages vm.MAX_CALL_PAGES = ok (.Ok stop))
    (h2 : vm.checks.record_of t process = ok (.Ok R, t, b)) (hb : InPlace t b)
    (h3 : vm.checks.in_region regions rows address stop = ok (.Ok w))
    (h4 : vm.regions.index w.row = ok n) (h5 : Slice.index_usize rows n = ok row)
    (h6 : vm.checks.live row = ok (.Ok ())) (h7 : vm.checks.idle regions.cursor = ok (.Ok ()))
    (h8 : vm.checks.all_committed tables base bits w none = ok (.Ok none)) :
    ∃ back, vm.checks.decommit t regions rows tables base bits process address pages =
      ok (.Err .NotCommitted, t, back) ∧ InPlace t back :=
  ⟨_, by simp only [vm.checks.decommit, h1, h2, h3, h4, h5, h6, h7, h8, bind_ok,
    uncurry_apply_pair, branch_ok], inPlace_handed hb⟩

/-! ## The operation -/

/-- `operations.decommit` with any buffer, when the checks pass and the write-back is refused, as by
a full buffer: that error, with the VM head, the rows and the tables as they were. -/
theorem operations_decommit_refused {t₂ : objects.ObjectTable}
    {b₁ b₂ : objects.ObjectTable → objects.ObjectTable} {ws : objects.WriteSet}
    {au : objects.Audit} {point : objects.FaultPoint} {c : vm.Cursor} {e : vm.Error}
    (h1 : vm.checks.decommit t regions rows tables base bits process address pages =
      ok (.Ok c, t, b₁)) (hb₁ : InPlace t b₁)
    (h2 : vm.operations.write t buffer audit process.slot vm.operations.HEAD point =
      ok (.Err e, t₂, b₂, ws, au)) (hb₂ : InPlace t b₂) :
    ∃ back, vm.operations.decommit t regions rows tables base bits buffer audit process address
      pages point =
        ok (.Err e, t₂, back, regions, rows, tables, { ws with len := 0#usize }, au) ∧
      InPlace t back := by
  obtain ⟨b, k, hb⟩ := operations_start_refused (regions := regions) (tables := tables)
    (base := base) (bits := bits) (cursor := c) h2 hb₂
  exact ⟨_, by simp only [vm.operations.decommit, h1, k, bind_ok, uncurry_apply_pair, kept_ok,
    branch_ok], inPlace_seq hb₁ hb⟩

/-- `operations.decommit` into an empty buffer, at any fault-injection point: the state and the
step of `State.decommit`, or its error with nothing changed. -/
theorem operations_decommit_spec (hU : Usize64) (audit : objects.Audit) (address pages : U64)
    (point : objects.FaultPoint) (h : s.Holds) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (h0 : WriteSetRepr buffer .empty) (hG : TablesGiven tables base bits s (refOf process)) :
    vm.operations.decommit t regions rows tables base bits buffer audit process address pages
      point ⦃ r t' back regions' rows' tables' buffer' audit' =>
      Written t regions rows tables base bits buffer audit i (fun _ => [itemKey i 0])
        (s.decommit (refOf process) (word64 address) (word64 pages) point.armed) r t' back
        regions' rows' tables' buffer' audit' ⦄ := by
  unfold vm.operations.decommit
  refine spec_bind_of (checks_decommit_spec address pages h hT hi hH hG) ?_
  rintro ⟨o, t1, b1⟩ ⟨⟨ht, hb⟩, k⟩
  obtain rfl : t = t1 := ht.symm
  rw [uncurry_apply_pair, uncurry_apply_pair]
  cases o with
  | Err e =>
    refine spec_bind_eq (kept_err e buffer) ?_
    rw [uncurry_apply_pair]
    exact spec_bind_eq (branch_err e)
      (spec_out rfl (written_refused (inPlace_handed hb) (k point.armed)))
  | Ok c =>
    obtain ⟨v, B⟩ := k
    refine spec_bind_eq (kept_ok c buffer) ?_
    rw [uncurry_apply_pair]
    refine spec_bind_eq (branch_ok c) (spec_bind_of
      (start_written (keys := fun _ => [itemKey i 0]) hU audit point hT hi hH h0 B rfl) ?_)
    rintro ⟨r, t2, b2, regions', tables', buffer', audit'⟩ ⟨K, k⟩
    iterate 6 rw [uncurry_apply_pair]
    exact spec_of_eq rfl ⟨kept_back K (inPlace_seq hb K.in_place), k⟩

/-- **The statement `Decommit`.** -/
theorem decommit_refines : Decommit := by
  intro hU t regions rows tables base bits buffer audit s process address pages i h hT hH h0 hG
  have k := operations_decommit_spec (process := process) hU audit address pages
    objects.FaultPoint.NONE h hT rfl hH h0 hG
  rw [none_armed] at k
  obtain ⟨⟨r, t', back, regions', rows', tables', buffer', audit'⟩, e, K, k⟩ := spec_iff.1 k
  unfold vm.decommit
  refine spec_bind_eq e ?_
  iterate 7 rw [uncurry_apply_pair]
  refine spec_of_eq rfl ⟨kept_back K (inPlace_handed K.in_place), ?_⟩
  rcases k with ⟨o, s', step, rfl, he, k⟩ | ⟨x, rfl, he, k⟩
  · rw [he]
    exact k
  · rw [he]
    exact ⟨rfl, k⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
