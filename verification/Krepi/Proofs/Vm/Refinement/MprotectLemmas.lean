module

public import Krepi.Proofs.Vm.Refinement.DecommitLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `mprotect`

- `checks_mprotect_spec`: the checks of an `mprotect` refuse what `State.mprotect` refuses, in its
  order, and otherwise give the cursor that it starts with (`Begun`), or none when every page has
  the kind of the protection;
- `operations_mprotect_spec`: the operation at any fault-injection point (`Written`), and
  `operations_mprotect_refused`, with any buffer, when its write-back is refused;
- `mprotect_refines`: the statement `Mprotect`.

Before them stand the tests that the code makes of the bits of a protection (`spec_protection`,
`spec_execute`, `write_kind`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat)
open Krepi.Proofs.Vm.OperationLemmas (mprotect_holds)
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.TablesLemmas Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {tables : LowerTables} {base : U64} {bits : U8} {buffer : objects.WriteSet}
  {process : objects.ObjectRef} {s : State} {i : Nat}

/-! ## The bits of a protection -/

/-- The three bits of a protection, as the code masks them. -/
theorem protection_bits {m : U64} (h : m.val < 8) :
    (m &&& 1#u64 = 0#u64 ↔ m.val % 2 = 0) ∧ (m &&& 4#u64 = 0#u64 ↔ ¬ m.val / 4 % 2 = 1) ∧
      (m &&& 2#u64 = 0#u64 ↔ ¬ m.val / 2 % 2 = 1) := by
  have zero (b : U64) : m &&& b = 0#u64 ↔ m.val &&& b.val = 0 := by
    rw [← UScalar.val_and]
    exact ⟨fun e => congrArg UScalar.val e, fun e => UScalar.eq_of_val_eq e⟩
  have all : ∀ n : Nat, n < 8 → (n &&& 1 = 0 ↔ n % 2 = 0) ∧
      (n &&& 4 = 0 ↔ ¬ n / 4 % 2 = 1) ∧ (n &&& 2 = 0 ↔ ¬ n / 2 % 2 = 1) := by decide
  obtain ⟨h1, h4, h2⟩ := all m.val h
  exact ⟨(zero 1#u64).trans h1, (zero 4#u64).trans h4, (zero 2#u64).trans h2⟩

section Tests

variable {β : Type} {E R : Result β} {p : β → Prop} {m : U64}

/-- The two tests of the form of a protection, as one check. -/
theorem spec_protection
    (bad : checkProtection (word64 m) = .error (errorOf .Protection) → E ⦃ p ⦄)
    (good : m.val < 8 → checkProtection (word64 m) = .ok () → R ⦃ p ⦄) :
    Std.bind (lift (vm.checks.READ ||| vm.checks.WRITE)) (fun i =>
      Std.bind (lift (i ||| vm.checks.EXECUTE)) fun i1 =>
        if m > i1 then E else Std.bind (lift (m &&& vm.checks.READ)) fun i2 =>
          if i2 = 0#u64 then E else R) ⦃ p ⦄ := by
  have valid : protectionValid (word64 m) = true ↔ m.val < 8 ∧ m.val % 2 = 1 := by
    rw [protectionValid, word64_toNat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have refuse (k : ¬ (m.val < 8 ∧ m.val % 2 = 1)) : E ⦃ p ⦄ :=
    bad (ite_eq_right fun o => k (valid.1 o))
  have mask : (1#u64 ||| 2#u64 ||| 4#u64 : U64) = 7#u64 := by
    have k : (1#u64 ||| 2#u64 ||| 4#u64 : U64).val =
        (1#u64 : U64).val ||| (2#u64 : U64).val ||| (4#u64 : U64).val := by
      rw [UScalar.val_or, UScalar.val_or]
    exact UScalar.eq_of_val_eq (k.trans (by decide))
  rw [read_eq, write_eq, execute_eq]
  refine spec_bind_eq rfl (spec_bind_eq rfl ?_)
  rw [mask]
  by_cases h : m.val < 8
  · have le : ¬ 7 < m.val := by omega
    rw [ite_eq_right (show ¬ m > 7#u64 from le)]
    refine spec_bind_eq rfl ?_
    by_cases o : m.val % 2 = 1
    · have odd : ¬ m &&& 1#u64 = 0#u64 := fun z => by
        have := (protection_bits h).1.1 z
        omega
      rw [ite_eq_right odd]
      exact good h (ite_eq_left (valid.2 ⟨h, o⟩))
    · rw [ite_eq_left ((protection_bits h).1.2 (by omega))]
      exact refuse fun k => o k.2
  · have lt : 7 < m.val := by omega
    rw [ite_eq_left (show m > 7#u64 from lt)]
    exact refuse fun k => h k.1

/-- The test of the execute bit of a protection that has passed the first tests. -/
theorem spec_execute (h : m.val < 8)
    (bad : checkExecute (word64 m) = .error (errorOf .ExecuteDenied) → E ⦃ p ⦄)
    (good : checkExecute (word64 m) = .ok () → R ⦃ p ⦄) :
    Std.bind (lift (m &&& vm.checks.EXECUTE)) (fun i => if i != 0#u64 then E else R) ⦃ p ⦄ := by
  have executes : protectionExecutes (word64 m) = true ↔ m.val / 4 % 2 = 1 := by
    rw [protectionExecutes, word64_toNat, beq_iff_eq]
  have bit := (protection_bits h).2.1
  rw [execute_eq]
  refine spec_bind_eq rfl ?_
  by_cases o : m.val / 4 % 2 = 1
  · have isSet : (m &&& 4#u64 != 0#u64) = true := bne_iff_ne.2 fun z => bit.1 z o
    rw [ite_eq_left isSet]
    exact bad (ite_eq_left (executes.2 o))
  · have isClear : ¬ (m &&& 4#u64 != 0#u64) = true := fun z => bne_iff_ne.1 z (bit.2 o)
    rw [ite_eq_right isClear]
    exact good (ite_eq_right fun k => o (executes.1 k))

end Tests

/-- The kind of leaf that the code takes for the write bit of a protection. -/
theorem write_kind {m : U64} (h : m.val < 8) :
    ∃ k, kindOf k = protectionKind (word64 m) ∧ ∀ {B : Type} (b : B),
      (if (m &&& vm.checks.WRITE) != 0#u64 then ok (page_tables.Kind.UserReadWrite, b)
        else ok (page_tables.Kind.UserReadOnly, b)) = ok (k, b) := by
  have kind : protectionKind (word64 m) =
      if m.val / 2 % 2 = 1 then .userReadWrite else .userReadOnly := by
    rw [protectionKind, word64_toNat]
  have bit := (protection_bits h).2.2
  rw [← write_eq] at bit
  by_cases c : m.val / 2 % 2 = 1
  · exact ⟨.UserReadWrite, (kind.trans (ite_eq_left c)).symm,
      fun _ => ite_eq_left (bne_iff_ne.2 fun z => bit.1 z c)⟩
  · exact ⟨.UserReadOnly, (kind.trans (ite_eq_right c)).symm,
      fun _ => ite_eq_right fun z => bne_iff_ne.1 z (bit.2 c)⟩

/-! ## The checks -/

/-- The borrow of a function that takes the six slices of the table apart. -/
theorem inPlace_fields {f : objects.ObjectTable → objects.ObjectTable} (h : InPlace t f)
    (u : objects.ObjectTable) : InPlace t fun x =>
    let y := f { x with
      capacities := u.capacities, first := u.first, directory := u.directory,
      counts := u.counts, kernel := u.kernel }
    { t with
      processes := y.processes, threads := y.threads, endpoints := y.endpoints,
      notifications := y.notifications, device_grants := y.device_grants,
      capability_tables := y.capability_tables } := fun x => by
  simp only
  rw [h]

/-- `State.mprotect` as its checks in their order and the start at the first page of another
kind. -/
theorem mprotect_eq (s : State) (p : ObjectRef) (a n m : UInt64) (armed : Bool) :
    s.mprotect p a n m armed =
      (checkRange WINDOW a n).bind fun _ => (checkProtection m).bind fun _ =>
        (s.resolve p).bind fun i => ((s.spaceAt i).head.checkRegion a n).bind fun r =>
          (checkExecute m).bind fun _ => r.checkLive.bind fun _ =>
            (s.spaceAt i).head.checkIdle.bind fun _ =>
              ((s.spaceAt i).checkAllCommitted a n).bind fun _ =>
                startAt s i armed (.ok (s, .done)) (.mprotect · (protectionKind m) false)
                  ((s.spaceAt i).next (·.kind != protectionKind m) r.start (pageOf a.toNat)
                    (pageOf a.toNat + n.toNat)) := by
  unfold State.mprotect
  refine bind_same fun _ => bind_same fun _ => bind_same fun i => bind_same fun r =>
    bind_same fun _ => bind_same fun _ => bind_same fun _ => bind_same fun _ => ?_
  dsimp only
  cases (s.spaceAt i).next (·.kind != protectionKind m) r.start (pageOf a.toNat)
    (pageOf a.toNat + n.toNat) <;> cases armed <;> rfl

/-- `checks.mprotect`: the first error of `State.mprotect`, whatever its fault-injection point, the
cursor of the first page of another kind, or none when no page has one. -/
theorem checks_mprotect_spec (address pages protection : U64) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (hG : TablesGiven tables base bits s (refOf process)) :
    vm.checks.mprotect t regions rows tables base bits process address pages protection ⦃
      r t' back => (t' = t ∧ InPlace t back) ∧ match r with
        | .Err e => ∀ armed, s.mprotect (refOf process) (word64 address) (word64 pages)
            (word64 protection) armed = .error (errorOf e)
        | .Ok c => (c = .None ∧ (s.spaceAt i).head.cursor = none ∧
              Represents (lowerOf tables) (word64 base) (byte bits) s i ∧
              ∀ armed, s.mprotect (refOf process) (word64 address) (word64 pages)
                (word64 protection) armed = .ok (s, .done)) ∨
            ∃ w, Begun regions rows tables base bits s i c
              (.mprotect w (protectionKind (word64 protection)) false)
              (s.mprotect (refOf process) (word64 address) (word64 pages)
                (word64 protection)) ⦄ := by
  have he := mprotect_eq s (refOf process) (word64 address) (word64 pages) (word64 protection)
  unfold vm.checks.mprotect
  refine spec_check he (range_call address pages)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_refl t⟩, he⟩) fun _ _ c1 he hs => ?_
  refine spec_protection (m := protection)
    (fun c => spec_of_eq rfl ⟨⟨rfl, inPlace_refl t⟩,
      fun armed => (he armed).trans (check_error c _)⟩) fun h8 c2 => ?_
  have he := fun armed => (he armed).trans (check_ok c2 _)
  refine spec_record he hT hi
    (fun _ _ hb he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ hb c3 _ he => ?_
  obtain ⟨-, ho, hl⟩ := resolve_ok h c3
  refine spec_check he (region_read h ho hl hH c1 hs)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ x _ he L => ?_
  refine spec_execute h8 (fun c => spec_of_eq rfl ⟨⟨rfl, inPlace_handed hb⟩,
    fun armed => (he armed).trans (check_error c _)⟩) fun c5 => ?_
  have he := fun armed => (he armed).trans (check_ok c5 _)
  obtain ⟨n, row, e1, e2, -, -, hr⟩ := L.row
  refine spec_bind_eq e1 (spec_bind_eq e2 (spec_check he (live_spec hr)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ _ he _ => ?_))
  refine spec_check he (idle_spec hH.2.cursor_eq)
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_handed hb⟩, he⟩) fun _ _ _ he hc => ?_
  obtain ⟨H, hp⟩ := given_at hi c3 hc.2 hG
  obtain ⟨k, hk, e3⟩ := write_kind h8
  have same : wanted (some k) = fun l : Leaf => l.kind != protectionKind (word64 protection) :=
    funext fun l => congrArg (l.kind != ·) hk
  have C := committed_read h ho hl H c1 hs L (some k) x.start
  rw [same] at C
  refine spec_bind_eq rfl (spec_bind_eq (e3 _) ?_)
  rw [uncurry_apply_pair]
  refine spec_check he C
    (fun _ he => spec_out rfl ⟨⟨rfl, inPlace_fields hb t⟩, he⟩) fun o _ _ he hf => ?_
  cases hn : (s.spaceAt i).next (fun l : Leaf => l.kind != protectionKind (word64 protection))
      x.start (pageOf (word64 address).toNat)
      (pageOf (word64 address).toNat + (word64 pages).toNat) with
  | none =>
    rw [hn] at hf
    cases o with
    | some c => exact False.elim hf
    | none =>
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_fields hb t⟩, Or.inl ⟨rfl, hc.2, H,
        fun armed => (he armed).trans (congrArg (startAt s i armed _ _) hn)⟩⟩
  | some v =>
    rw [hn] at hf
    cases o with
    | none => exact False.elim hf
    | some c =>
      have he := fun armed => (he armed).trans (congrArg (startAt s i armed _ _) hn)
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_fields hb t⟩, Or.inr ⟨v, hl, hc.2, H,
        ⟨work_of_found L.inRow hn hf, hk, rfl⟩,
        mprotect_holds h hp ((he false).trans (ite_eq_right Bool.false_ne_true)), he⟩⟩

/-! ## The operation -/

/-- `operations.mprotect` with any buffer, when the checks give a cursor and the write-back is
refused, as by a full buffer: that error, with the VM head, the rows and the tables as they were. -/
theorem operations_mprotect_refused {t₂ : objects.ObjectTable} {address pages protection : U64}
    {b₁ b₂ : objects.ObjectTable → objects.ObjectTable} {ws : objects.WriteSet}
    {audit au : objects.Audit} {point : objects.FaultPoint} {c : vm.Cursor} {e : vm.Error}
    (h1 : vm.checks.mprotect t regions rows tables base bits process address pages protection =
      ok (.Ok c, t, b₁)) (hb₁ : InPlace t b₁) (hc : vm.regions.in_flight c = ok true)
    (h2 : vm.operations.write t buffer audit process.slot vm.operations.HEAD point =
      ok (.Err e, t₂, b₂, ws, au)) (hb₂ : InPlace t b₂) :
    ∃ back, vm.operations.mprotect t regions rows tables base bits buffer audit process address
      pages protection point =
        ok (.Err e, t₂, back, regions, rows, tables, { ws with len := 0#usize }, au) ∧
      InPlace t back := by
  obtain ⟨b, k, hb⟩ := operations_start_refused (regions := regions) (tables := tables)
    (base := base) (bits := bits) (cursor := c) h2 hb₂
  exact ⟨_, by simp only [vm.operations.mprotect, h1, hc, k, bind_ok, uncurry_apply_pair, kept_ok,
    branch_ok, ↓reduceIte], inPlace_seq hb₁ hb⟩

/-- `operations.mprotect` into an empty buffer, at any fault-injection point: the state and the
step of `State.mprotect`, or its error with nothing changed. -/
theorem operations_mprotect_spec (hU : Usize64) (audit : objects.Audit)
    (address pages protection : U64) (point : objects.FaultPoint) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (h0 : WriteSetRepr buffer .empty)
    (hG : TablesGiven tables base bits s (refOf process)) :
    vm.operations.mprotect t regions rows tables base bits buffer audit process address pages
      protection point ⦃ r t' back regions' rows' tables' buffer' audit' =>
      Written t regions rows tables base bits buffer audit i
        (fun step => if step = .done then [] else [itemKey i 0])
        (s.mprotect (refOf process) (word64 address) (word64 pages) (word64 protection)
          point.armed) r t' back regions' rows' tables' buffer' audit' ⦄ := by
  unfold vm.operations.mprotect
  refine spec_bind_of (checks_mprotect_spec address pages protection h hT hi hH hG) ?_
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
    refine spec_bind_eq (kept_ok c buffer) ?_
    rw [uncurry_apply_pair]
    refine spec_bind_eq (branch_ok c) ?_
    rcases k with ⟨rfl, hc, H, he⟩ | ⟨v, B⟩
    · have idle : vm.regions.in_flight .None = ok false := in_flight_eq .None
      refine spec_bind_eq idle ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine spec_bind_eq (write_set_discard_eq buffer) (spec_of_eq rfl
        ⟨objectsKept_same audit (inPlace_handed hb) rfl, .inl ⟨.Done, s, .done, rfl, he _,
          ⟨rfl, trivial⟩, hT, hH, ⟨lowerOf tables, H, ?_⟩, ?_, ?_⟩⟩)
      · rw [hc]
        rfl
      · show Staged buffer _ 0 (if Step.done = Step.done then [] else [itemKey i 0])
        rw [ite_eq_left rfl]
        exact ⟨List.Perm.refl [], fun _ _ => rfl⟩
      · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ x => x⟩
    · have flight : vm.regions.in_flight c = ok true := in_flight_of B.cursor
      refine spec_bind_eq flight ?_
      rw [ite_eq_left rfl]
      refine spec_bind_of (start_written hU audit point hT hi hH h0 B
        (keys := fun step => if step = .done then [] else [itemKey i 0])
        (ite_eq_right fun o => nomatch o)) ?_
      rintro ⟨r, t2, b2, regions', tables', buffer', audit'⟩ ⟨K, k⟩
      iterate 6 rw [uncurry_apply_pair]
      exact spec_of_eq rfl ⟨kept_back K (inPlace_seq hb K.in_place), k⟩

/-- **The statement `Mprotect`.** -/
theorem mprotect_refines : Mprotect := by
  intro hU t regions rows tables base bits buffer audit s process address pages protection i h hT hH
    h0 hG
  have k := operations_mprotect_spec (process := process) hU audit address pages protection
    objects.FaultPoint.NONE h hT rfl hH h0 hG
  rw [none_armed] at k
  obtain ⟨⟨r, t', back, regions', rows', tables', buffer', audit'⟩, e, K, k⟩ := spec_iff.1 k
  unfold vm.mprotect
  refine spec_bind_eq e ?_
  iterate 7 rw [uncurry_apply_pair]
  refine spec_of_eq rfl ⟨kept_back K (inPlace_handed K.in_place), ?_⟩
  rcases k with ⟨o, s', step, rfl, he, k⟩ | ⟨x, rfl, he, k⟩
  · rw [he]
    exact k
  · rw [he]
    exact ⟨rfl, k⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
