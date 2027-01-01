module

public import Krepi.Proofs.Vm.Refinement.ChecksLemmas
public import Krepi.Proofs.Vm.Refinement.StageLemmas
public import Krepi.Statements.Vm.Operations
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.Refinement.PlaceLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `reserve`

- `checks_reserve_spec`: the checks of a `reserve` refuse what `State.reserve` refuses, in its
  order, and otherwise give the row of the new region and the set with that row (`Reservation`);
- `operations_reserve_refused`: the operation with any buffer, when the write-back is refused;
- `operations_reserve_spec`: the operation into an empty buffer, at any fault-injection point;
- `reserve_spec`: the statement `Reserve`.

Before them stand the steps that the proofs of the entries share: a step of a body under a triple
(`spec_bind_eq`, `spec_bind_of`), a check of a specification (`check_ok`, `check_error`), and the
resolution of the reference (`record_of_cases`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat agrees_ok_iff agrees_err_iff)
open Krepi.Proofs.Vm.OperationLemmas (spaceAt_self reserve_ok)
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok fits_of_holds)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

/-! ## Steps and checks -/

section Steps

variable {α β : Type} {m : Result α} {f : α → Result β} {p : β → Prop}

/-- A step of a body under a triple, by the equation of its computation. -/
theorem spec_bind_eq {a : α} (h : m = ok a) (k : f a ⦃ p ⦄) : Std.bind m f ⦃ p ⦄ := by
  rw [bind_of_eq h (rfl : f a = f a)]
  exact k

/-- A step of a body under a triple, by the triple of its computation. -/
theorem spec_bind_of {q : α → Prop} (h : m ⦃ q ⦄) (k : ∀ a, q a → f a ⦃ p ⦄) :
    Std.bind m f ⦃ p ⦄ := by
  obtain ⟨a, e, ha⟩ := spec_iff.mp h
  exact spec_bind_eq e (k a ha)

end Steps

/-- A check of a specification that passes. -/
theorem check_ok {ε α β : Type} {x : Except ε α} {v : α} (h : x = .ok v) (f : α → Except ε β) :
    x.bind f = f v := by
  subst h
  rfl

/-- A check of a specification that refuses. -/
theorem check_error {ε α β : Type} {x : Except ε α} {e : ε} (h : x = .error e)
    (f : α → Except ε β) : x.bind f = .error e := by
  subst h
  rfl

variable {s : State} {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {process : objects.ObjectRef} {i : Nat}

/-- `record_of` succeeds exactly when the reference resolves, which is then to the process slot `i`,
and else gives the error of the resolution. Nothing is said here of the record that it gives. -/
theorem record_of_cases (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i) :
    ∃ r back, vm.checks.record_of t process = ok (r, t, back) ∧ InPlace t back ∧
      s.resolve (refOf process) = match r with
        | .Ok _ => .ok i
        | .Err e => .error (errorOf e) := by
  obtain ⟨⟨r, t', back⟩, e, ⟨ht, hb⟩, k⟩ := spec_iff.mp (record_of_spec hT process)
  obtain rfl : t = t' := ht.symm
  refine ⟨r, back, e, hb, ?_⟩
  cases hr : s.resolve (refOf process) with
  | ok j =>
    rw [hr] at k
    cases r with
    | Ok R => exact congrArg Except.ok ((And.left k).trans hi)
    | Err e => exact False.elim k
  | error y =>
    rw [hr] at k
    cases r with
    | Ok R => exact False.elim k
    | Err e => exact congrArg Except.error (Eq.symm k)

/-! ## The checks -/

/-- `State.reserve` as its checks in their order, the fault-injection point and the new region. -/
theorem reserve_eq (s : State) (p : ObjectRef) (a : UInt64) {n : UInt64} {m : Nat}
    (hm : n.toNat = m) (armed : Bool) : s.reserve p a n armed =
      (checkPlacement WINDOW a n).bind fun _ => (s.resolve p).bind fun i =>
        (s.spaceAt i).head.checkIdle.bind fun _ =>
          ((s.spaceAt i).head.place WINDOW a n).bind fun start =>
            (s.checkRows (s.spaceAt i).head).bind fun _ =>
              if armed = true then .error .injectedFault
              else .ok (s.changeHead i (·.insert ⟨start, m, 0, .live⟩), UInt64.ofNat start) := by
  subst hm
  cases armed <;> rfl

/-- The row of a new region holds it. -/
theorem new_row (start pages : U64) (previous next : U32) :
    regionOfRow { vm.regions.Row.EMPTY with start, pages, previous, next } =
      some ⟨start.val, pages.val, 0, .live⟩ := by
  rw [vm.regions.Row.EMPTY]
  change (if (0#u64 : U64).val = 0 then
    some (⟨start.val, pages.val, (0#u64 : U64).val, .live⟩ : Region) else none) = _
  exact ite_eq_left rfl

/-- What the checks give for the new region `x` of the idle VM head `h`: its row with the links of
its place, the lowest row that is not in use, and the set of the rows in use with that row. -/
structure Reservation (r : vm.Regions) (rows : Slice vm.Row) (h : Regions) (c : vm.checks.Reserved)
    (x : Region) : Prop where
  region : regionOfRow c.region = some x
  gap : Gap r rows h.regions x.start c.region.previous.val c.region.next.val
  link : 0 < c.link.val ∧ c.link.val ≤ rows.val.length
  free : bitAt r.used (c.link.val - 1) = false
  lowest : ∀ k < c.link.val - 1, bitAt r.used k = true
  used : ∀ k, bitAt c.used k = (bitAt r.used k || decide (k = c.link.val - 1))
  idle : r.cursor = .None ∧ h.cursor = none

/-- `checks.reserve`: the first error of `State.reserve`, whatever its fault-injection point, or
the row of the region with which it succeeds when the point is not armed. -/
theorem checks_reserve_spec (address pages : U64) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) :
    vm.checks.reserve t regions rows process address pages ⦃ r t' back =>
      (t' = t ∧ InPlace t back) ∧ match r with
        | .Err e => ∀ armed, s.reserve (refOf process) (word64 address) (word64 pages) armed =
            .error (errorOf e)
        | .Ok c => ∃ x, Reservation regions rows (s.spaceAt i).head c x ∧ ∀ armed,
            s.reserve (refOf process) (word64 address) (word64 pages) armed =
              if armed = true then .error .injectedFault
              else .ok (s.changeHead i (·.insert x), UInt64.ofNat x.start) ⦄ := by
  have he := reserve_eq s (refOf process) (word64 address) (word64_toNat pages)
  obtain ⟨a, e0, k0⟩ := range_placement address pages
  unfold vm.checks.reserve
  refine spec_bind_eq e0 (spec_bind_of k0 ?_)
  intro o k
  cases o with
  | Err e =>
    exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
      ⟨⟨rfl, inPlace_refl t⟩,
        fun armed => (he armed).trans (check_error (agrees_err_iff.mp k) _)⟩))
  | Ok q =>
    obtain ⟨⟨⟩, c1, -⟩ := agrees_ok_iff.mp k
    have he := fun armed => (he armed).trans (check_ok c1 _)
    obtain ⟨o, back, e1, hb, c2⟩ := record_of_cases hT hi
    refine spec_bind_eq (branch_ok q) (spec_bind_eq e1 ?_)
    cases o with
    | Err e =>
      exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
        ⟨⟨rfl, inPlace_handed hb⟩, fun armed => (he armed).trans (check_error c2 _)⟩))
    | Ok v =>
      have c2 : s.resolve (refOf process) = .ok i := c2
      have he := fun armed => (he armed).trans (check_ok c2 _)
      refine spec_bind_eq (branch_ok v) (spec_bind_of (idle_spec hH.2.cursor_eq) ?_)
      intro o k
      cases o with
      | Err e =>
        exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
          ⟨⟨rfl, inPlace_handed hb⟩,
            fun armed => (he armed).trans (check_error (agrees_err_iff.mp k) _)⟩))
      | Ok u =>
        obtain ⟨⟨⟩, c3, hn⟩ := agrees_ok_iff.mp k
        have he := fun armed => (he armed).trans (check_ok c3 _)
        obtain ⟨-, ho, hl⟩ := resolve_ok h c2
        have hR := hH.2.rows_eq
        have hW := (fits_of_holds h hl ho).shape.rows
        refine spec_bind_eq (branch_ok u) (spec_bind_of (place_spec hR hW c1) ?_)
        intro o k
        cases c4 : (s.spaceAt i).head.place WINDOW (word64 address) (word64 pages) with
        | error y =>
          rw [c4] at k
          cases o with
          | Ok p => exact False.elim k
          | Err e =>
            obtain rfl : errorOf e = y := k
            exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
              ⟨⟨rfl, inPlace_handed hb⟩, fun armed => (he armed).trans (check_error c4 _)⟩))
        | ok start =>
          rw [c4] at k
          cases o with
          | Err e => exact False.elim k
          | Ok p =>
            obtain ⟨rfl, hg⟩ := k
            have he := fun armed => (he armed).trans (check_ok c4 _)
            refine spec_bind_eq (branch_ok p)
              (spec_bind_of (free_row_spec regions.used (Slice.len rows)) ?_)
            intro link k
            rw [Slice.len_val] at k
            have k : Lowest regions.used rows.val.length link.val := k
            rcases k with ⟨k0, k⟩ | ⟨k0, k1, k2, k3, k4⟩
            · -- Every row is in use.
              have hf := (rows_full hR hW).1 fun m hm => k m hm
                (Nat.lt_of_lt_of_le hm (Nat.le_trans (Nat.le_of_eq hH.1) (rows_le h)))
              have c5 : s.checkRows (s.spaceAt i).head = .error .regionTableFull :=
                ite_eq_right (Nat.not_lt.2 (Nat.le_trans (Nat.le_of_eq hH.1.symm) hf))
              have hz : link = vm.regions.NO_ROW :=
                UScalar.eq_of_val_eq (k0.trans (congrArg UScalar.val no_row_eq).symm)
              exact spec_of_eq ((ite_eq_left hz).trans rfl) ⟨⟨rfl, inPlace_handed hb⟩,
                fun armed => (he armed).trans (check_error c5 _)⟩
            · have c5 : s.checkRows (s.spaceAt i).head = .ok () :=
                ite_eq_left (Nat.not_le.1 fun o => Bool.false_ne_true (k3.symm.trans
                  ((rows_full hR hW).2 (Nat.le_trans (Nat.le_of_eq hH.1) o) _ k1)))
              have hz : link ≠ vm.regions.NO_ROW := fun o =>
                Nat.ne_of_lt k0 (congrArg UScalar.val (o.trans no_row_eq)).symm
              have hk : link.val ≤ rows.val.length := by omega
              obtain ⟨n, e6, hn'⟩ := spec_iff.mp (index_spec link k0)
              obtain ⟨u, e7, hu⟩ := spec_iff.mp
                (added_spec regions.used n (show n.val < 64 * 4 by omega))
              have hu : ∀ j, bitAt u j = (bitAt regions.used j || decide (j = link.val - 1)) :=
                fun j => by rw [hu j, show n.val = link.val - 1 by omega]
              exact spec_of_eq ((ite_eq_right hz).trans (bind_of_eq e6 (bind_of_eq e7 rfl)))
                ⟨⟨rfl, inPlace_handed hb⟩, ⟨p.start.val, pages.val, 0, .live⟩,
                  ⟨new_row p.start pages p.previous p.next, hg, ⟨k0, hk⟩, k3, k4, hu, hn⟩,
                  fun armed => (he armed).trans (check_ok c5 _)⟩

/-! ## The operation -/

/-- `operations.reserve` with any buffer, when the checks pass and the write-back is refused, as by
a full buffer: that error, the VM head and the rows as they were, and the buffer emptied. -/
theorem operations_reserve_refused {t₂ : objects.ObjectTable}
    {b₁ b₂ : objects.ObjectTable → objects.ObjectTable} {buffer ws : objects.WriteSet}
    {audit au : objects.Audit} {address pages : U64} {point : objects.FaultPoint}
    {c : vm.checks.Reserved} {e : vm.Error}
    (h1 : vm.checks.reserve t regions rows process address pages = ok (.Ok c, t, b₁))
    (hb₁ : InPlace t b₁)
    (h2 : vm.operations.write t buffer audit process.slot (Array.make 4#usize
      [vm.regions.NO_ROW, c.link, c.region.previous, c.region.next]) point =
        ok (.Err e, t₂, b₂, ws, au)) (hb₂ : InPlace t b₂) :
    ∃ back, vm.operations.reserve t regions rows buffer audit process address pages point =
      ok (.Err e, t₂, back, regions, rows, { ws with len := 0#usize }, au) ∧ InPlace t back :=
  ⟨_, by simp only [vm.operations.reserve, h1, h2, bind_ok, uncurry_apply_pair, kept_ok, kept_err,
    branch_ok, branch_err, from_residual_err], inPlace_seq hb₁ hb₂⟩

/-- `operations.reserve` into an empty buffer, at any fault-injection point: the state and the
start of `State.reserve`, or its error with nothing changed. -/
theorem operations_reserve_spec (hU : Usize64) {buffer : objects.WriteSet} (audit : objects.Audit)
    (address pages : U64) (point : objects.FaultPoint) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (h0 : WriteSetRepr buffer .empty) :
    vm.operations.reserve t regions rows buffer audit process address pages point ⦃
      r t' back regions' rows' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.reserve (refOf process) (word64 address) (word64 pages) point.armed with
        | .Ok a, .ok (s', start) =>
          word64 a = start ∧ tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            ∃ n, (bitAt regions.used n = false ∧ ∀ k < n, bitAt regions.used k = true) ∧
              InRow regions' rows' a.val (n + 1) ∧
              let keys := borderKeys i rows' (n + 1)
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y => errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows
        | _, _ => False ⦄ := by
  unfold vm.operations.reserve
  refine spec_bind_of (checks_reserve_spec address pages h hT hi hH) ?_
  rintro ⟨o, t1, b1⟩ ⟨⟨ht, hb1⟩, k⟩
  obtain rfl : t = t1 := ht.symm
  cases o with
  | Err e =>
    have k : s.reserve (refOf process) (word64 address) (word64 pages) point.armed =
      .error (errorOf e) := k _
    refine spec_bind_eq (kept_err e buffer) (spec_bind_eq (branch_err e) (spec_bind_eq
      (from_residual_err e) (spec_of_eq rfl
        ⟨objectsKept_same audit (inPlace_handed hb1) rfl, ?_⟩)))
    rw [k]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | Ok c =>
    obtain ⟨x, R, k⟩ := k
    have ha : s.reserve (refOf process) (word64 address) (word64 pages) false =
        .ok (s.changeHead i (·.insert x), UInt64.ofNat x.start) :=
      (k false).trans (ite_eq_right Bool.false_ne_true)
    obtain ⟨-, q, -⟩ := reserve_ok h ha
    rw [hi] at q
    have hW := (fits_of_holds h q.slot q.occupied).shape.rows
    refine spec_bind_eq (kept_ok c buffer) (spec_bind_eq (branch_ok c)
      (spec_bind_of (write_empty hU t audit process.slot _ point h0) ?_))
    rintro ⟨w, t2, b2, ws, au⟩ ⟨⟨K, hS⟩, w1, w2⟩
    have hS : Staged buffer ws 0 ([vm.regions.NO_ROW.val, c.link.val, c.region.previous.val,
      c.region.next.val].eraseDups.map (itemKey process.slot.val)) := hS
    rw [show vm.regions.NO_ROW.val = 0 from congrArg UScalar.val no_row_eq,
      (refOf_slot_toNat process).symm.trans hi] at hS
    cases hp : point.armed with
    | true =>
      obtain ⟨rfl, ht⟩ := w1 hp
      obtain rfl : t = t2 := ht.symm
      have k : s.reserve (refOf process) (word64 address) (word64 pages) true =
        .error .injectedFault := (k true).trans (ite_eq_left rfl)
      refine spec_bind_eq (kept_err _ ws) (spec_bind_eq (branch_err _) (spec_bind_eq
        (from_residual_err _) (spec_of_eq rfl ⟨⟨repr_emptied ws, inPlace_seq hb1 K.in_place,
          K.counts_eq, K.entries_eq, K.audit_eq⟩, ?_⟩)))
      rw [k]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨rfl, ht⟩ := w2 hp
      refine spec_bind_eq (kept_ok () ws) (spec_bind_eq (branch_ok ()) (spec_bind_of
        (join_spec (r₁ := { regions with used := c.used }) R.gap hW R.region R.link R.free rfl
          R.used) ?_))
      rintro ⟨r', rows'⟩ ⟨j1, j2, j3, j4, j5⟩
      have js : r'.slots = regions.slots := (congrArg vm.Regions.slots j1 :)
      have jc : r'.cursor = .None := (congrArg vm.Regions.cursor j1 :).trans R.idle.1
      have kc : ((s.spaceAt i).head.insert x).cursor = none := R.idle.2
      have hh : ((s.changeHead i (·.insert x)).spaceAt i).head = (s.spaceAt i).head.insert x :=
        (congrArg Space.head
          (spaceAt_self q.slot fun y => { y with head := y.head.insert x }) :)
      have hR : RegionsRepr r' rows' ((s.spaceAt i).head.insert x) s.pool :=
        ⟨j2, fun k => by rw [js]; exact hH.2.slots_eq k, by rw [jc, kc]; exact True.intro⟩
      have hs : c.region.start.val = x.start := (region_fields R.region).1.symm
      have hk : c.link.val - 1 + 1 = c.link.val := Nat.sub_add_cancel R.link.1
      refine spec_of_eq rfl ⟨⟨K.emptied, inPlace_seq hb1 K.in_place, K.counts_eq, K.entries_eq,
        K.audit_eq⟩, ?_⟩
      rw [ha]
      refine ⟨congrArg UInt64.ofNat hs, ht.trans hT,
        ⟨(j5 i ((s.spaceAt i).head.insert x) rfl).length_eq.trans hH.1, by rw [hh]; exact hR⟩,
        c.link.val - 1, ⟨R.free, R.lowest⟩, ?_⟩
      rw [hk, hs]
      exact ⟨j3, by rw [j4]; exact hS, j5 i _ (congrArg Regions.regions hh :)⟩

/-- `vm.reserve` refines `State.reserve`. -/
theorem reserve_spec : Reserve :=
  fun hU t regions rows buffer audit s process address pages h hT hH h0 => by
    have k := operations_reserve_spec hU audit address pages objects.FaultPoint.NONE h hT rfl hH h0
    rw [none_armed] at k
    obtain ⟨⟨r, t', back, regions', rows', buffer', audit'⟩, e, K, k⟩ := spec_iff.mp k
    unfold vm.reserve
    exact spec_bind_eq e (spec_of_eq rfl
      ⟨⟨K.emptied, inPlace_handed K.in_place, K.counts_eq, K.entries_eq, K.audit_eq⟩, k⟩)

end Krepi.Proofs.Vm.Refinement.EntryLemmas
