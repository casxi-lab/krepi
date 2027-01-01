module

public import Krepi.Proofs.Vm.Refinement.StandsAfterLemmas
public import Krepi.Proofs.Vm.Refinement.WriteLemmas
public import Krepi.Statements.Vm.Representation
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the plan in flight

The functions of `vm/operations.rs` that build the plan of a cursor. `map_spec` and `unmap_spec` say
what `operations.map` and `operations.unmap` give for any table set, by the operation of the page
tables that they call, and `unmap_or_zero_eq` that `operations.unmap_or_zero` gives the zero plan of
the frame or what `operations.unmap` gives. The others are about `operations.plan`: without a cursor
there is no plan (`plan_none`), a zero plan concerns no table (`plan_zero`), and for the cursor of a
state that keeps the invariants, with a table set that stands for the space, the plan is there and
the step is that of the specification (`plan_ready`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.SpecProperties.Vm (Represents frameAddress pageAddress)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff)

namespace Krepi.Proofs.Vm.Refinement.TablesLemmas

variable {work : vm.Work} {q : Nat}

/-- `address_of`: the address of the page in flight, the one before the next. -/
theorem address_of_spec (h : work.next.val = q + 1) (hq : addressOf q < 2 ^ 64) :
    vm.operations.address_of work ⦃ a => word64 a = pageAddress q ⦄ := by
  have hq : 4096 * q < 2 ^ 64 := hq
  obtain ⟨a, ha, va⟩ := spec_iff.mp (UScalar.sub_spec (x := work.next) (y := 1#u64)
    (show 1 ≤ work.next.val by omega))
  have va : a.val = q := by
    have := va.1
    scalar_tac
  obtain ⟨b, hb, vb⟩ := spec_iff.mp (U64.mul_spec (x := a) (y := 4096#u64) (by scalar_tac))
  refine spec_iff.mpr ⟨b, ?_, congrArg UInt64.ofNat ((vb : b.val = a.val * 4096).trans ?_)⟩
  · rw [vm.operations.address_of, ha, bind_ok, TryLemmas.page_size_eq, hb]
  · rw [va, Nat.mul_comm]
    rfl

variable {t : LowerTables} {base : U64} {bits : U8}

/-- `operations.map`: the plan of `Tables::map_page` of the page in flight, with its table set. -/
theorem map_spec (h : work.next.val = q + 1) (hq : addressOf q < 2 ^ 64)
    (kind : page_tables.Kind) : vm.operations.map t base bits work kind ⦃ r t' =>
      match (lowerOf t).mapPage (pageAddress q) (word64 work.frame) (kindOf kind) (word64 base)
          (byte bits) with
      | .ok (T', plan) => ∃ w, r = .Ok (.Write w) ∧ lowerOf t' = T' ∧ WritePlanRepr w plan
      | .error _ => r = .Err .InvalidState ∧ t' = t ⦄ := by
  obtain ⟨a, ha, ea⟩ := spec_iff.mp (address_of_spec h hq)
  obtain ⟨⟨r, t'⟩, hm, k⟩ : ∃ v : _ × _,
      page_tables.write.Tables.map_page t a work.frame kind base bits = ok v ∧
        Writes (fun t' T => lowerOf t' = T) WritePlanRepr (tableErrorOf · = ·) t v.1 v.2
          ((lowerOf t).mapPage (pageAddress q) (word64 work.frame) (kindOf kind) (word64 base)
            (byte bits)) := by
    rw [← ea]
    exact spec_iff.mp (lower_map_page t a base bits work.frame kind)
  simp only [vm.operations.map, ha, hm, bind_ok]
  cases e : (lowerOf t).mapPage (pageAddress q) (word64 work.frame) (kindOf kind) (word64 base)
      (byte bits) with
  | error y =>
    rw [e] at k
    cases r with
    | Ok w => exact False.elim k
    | Err x => exact spec_iff.mpr ⟨_, rfl, rfl, k.2⟩
  | ok v =>
    obtain ⟨T', plan⟩ := v
    rw [e] at k
    cases r with
    | Ok w => exact spec_iff.mpr ⟨_, rfl, w, rfl, k.2, k.1⟩
    | Err x => exact False.elim k

/-- `operations.unmap`: the plan of `Tables::unmap_page` of the page in flight. -/
theorem unmap_spec (h : work.next.val = q + 1) (hq : addressOf q < 2 ^ 64) :
    vm.operations.unmap t base bits work ⦃ r t' =>
      match (lowerOf t).unmapPage (pageAddress q) (word64 base) (byte bits) with
      | .ok (plan, _) => ∃ w, r = .Ok (.Write w) ∧ lowerOf t' = lowerOf t ∧ WritePlanRepr w plan
      | .error _ => r = .Err .InvalidState ∧ t' = t ⦄ := by
  obtain ⟨a, ha, ea⟩ := spec_iff.mp (address_of_spec h hq)
  obtain ⟨⟨r, t'⟩, hm, k⟩ : ∃ v : _ × _,
      page_tables.write.Tables.unmap_page t a base bits = ok v ∧
        Writes (fun t' T => lowerOf t' = T)
          (fun (plan, pa) (P, A) => WritePlanRepr plan P ∧ word64 pa = A) (tableErrorOf · = ·) t
          v.1 v.2 (((lowerOf t).unmapPage (pageAddress q) (word64 base) (byte bits)).map
            (lowerOf t, ·)) := by
    rw [← ea]
    exact spec_iff.mp (lower_unmap_page t a base bits)
  simp only [vm.operations.unmap, ha, hm, bind_ok]
  cases e : (lowerOf t).unmapPage (pageAddress q) (word64 base) (byte bits) with
  | error y =>
    rw [e] at k
    cases r with
    | Ok w => exact False.elim k
    | Err x => exact spec_iff.mpr ⟨_, rfl, rfl, k.2⟩
  | ok v =>
    obtain ⟨plan, page⟩ := v
    rw [e] at k
    cases r with
    | Ok w => exact spec_iff.mpr ⟨_, rfl, w.1, rfl, k.2, k.1.1⟩
    | Err x => exact False.elim k

/-- `operations.zero`: the zero plan of a frame. -/
theorem zero_eq (frame : U64) : vm.operations.zero frame = ok (.Frame (.Zero frame)) := rfl

/-- `unmap_or_zero`: the zero plan of the frame, or the plan of `operations.unmap`. -/
theorem unmap_or_zero_eq (zeroing : Bool) : vm.operations.unmap_or_zero t base bits work zeroing =
    if zeroing then ok (.Ok (.Frame (.Zero work.frame)), t)
    else vm.operations.unmap t base bits work := by
  cases zeroing <;>
    simp only [vm.operations.unmap_or_zero, zero_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- `operations.given`: the step, or the failure of the plan as a step. -/
theorem given_eq (r : core.result.Result vm.Step vm.Error) : vm.operations.given r =
    ok (match r with | .Ok step => step | .Err e => .Failed e) := by cases r <;> rfl

/-! ## The plan of a cursor -/

section Plans

variable {s : State} {i : Nat} {r : vm.Regions} {rows : Slice vm.Row} {code : vm.Cursor}
  {cu : Cursor} {P : Pool}

/-- Without a cursor there is no plan. -/
theorem plan_none : vm.operations.plan t base bits .None = ok (.Err .InvalidState, t) := rfl

/-- The plan of a cursor that zeroes a frame concerns no table. -/
theorem plan_zero (hr : CursorRepr r rows P code (some cu)) {f : Nat} (hz : cu.plan = .zero f) :
    ∃ x, vm.operations.plan t base bits code = ok (.Ok (.Frame (.Zero x)), t) ∧
      x.val = P.addressOf f := by
  cases code with
  | None => exact False.elim hr
  | Commit c => cases cu with
    | commit w => exact nomatch hz
    | _ => exact False.elim hr
  | Mprotect c k m => cases cu with
    | mprotect w kind mapping => cases mapping <;> exact nomatch hz
    | _ => exact False.elim hr
  | Decommit c z => cases cu with
    | decommit w zeroing =>
      obtain ⟨hw, rfl⟩ := hr
      cases z with
      | false => exact nomatch hz
      | true =>
        exact ⟨c.frame, by simp only [vm.operations.plan, unmap_or_zero_eq, ↓reduceIte],
          hw.2.2.2.trans (congrArg P.addressOf (Plan.zero.inj hz))⟩
    | _ => exact False.elim hr
  | Release c z => cases cu with
    | release w zeroing =>
      obtain ⟨hw, rfl⟩ := hr
      cases z with
      | false => exact nomatch hz
      | true =>
        exact ⟨c.frame, by simp only [vm.operations.plan, unmap_or_zero_eq, ↓reduceIte],
          hw.2.2.2.trans (congrArg P.addressOf (Plan.zero.inj hz))⟩
    | _ => exact False.elim hr
  | Revoke x n => cases cu with
    | revoke frame left =>
      exact ⟨x, by simp only [vm.operations.plan, zero_eq, bind_ok],
        hr.1.trans (congrArg P.addressOf (Plan.zero.inj hz))⟩
    | _ => exact False.elim hr

/-- After an entry that gives the plan of the cursor, the table set is that of the plan. -/
theorem between_of_step {t' : LowerTables} {o : vm.Step}
    (H : Represents (lowerOf t) (word64 base) (byte bits) s i)
    (hc : (s.spaceAt i).head.cursor = some cu)
    (k : TableStep t t' base bits s.pool o (.plan cu.plan)) : TablesBetween t' base bits s i := by
  refine ⟨lowerOf t, H, ?_⟩
  rw [hc, Option.map_some]
  cases hp : cu.plan with
  | map a f kind =>
    rw [hp] at k
    cases o with
    | Write w =>
      obtain ⟨plan, e, -⟩ := k
      exact ⟨plan, e⟩
    | Frame x => cases x <;> exact False.elim (And.right k)
    | _ => exact False.elim (And.right k)
  | unmap a =>
    rw [hp] at k
    cases o <;> exact And.left k
  | zero f =>
    rw [hp] at k
    cases o <;> exact And.left k

/-- `operations.map` of the page in flight, for a table set that gives its plan. -/
theorem plan_mapped (w : Work) (k : page_tables.Kind) {c : vm.Work}
    (hw : WorkRepr r rows s.pool c w) (hq : addressOf w.page < 2 ^ 64)
    (he : ∃ T' plan, (lowerOf t).mapPage (UInt64.ofNat (addressOf w.page))
      (frameAddress s.pool w.frame) (kindOf k) (word64 base) (byte bits) = .ok (T', plan)) :
    ∃ o t', vm.operations.map t base bits c k = ok (.Ok o, t') ∧ TableStep t t' base bits s.pool o
      (.plan (.map (addressOf w.page) w.frame (kindOf k))) := by
  obtain ⟨T', plan, e⟩ := he
  obtain ⟨⟨x, t'⟩, hm, m⟩ := spec_iff.mp (map_spec (t := t) (base := base) (bits := bits)
    hw.2.1 hq k)
  have hf : word64 c.frame = frameAddress s.pool w.frame := congrArg UInt64.ofNat hw.2.2.2
  have e' : (lowerOf t).mapPage (pageAddress w.page) (word64 c.frame) (kindOf k) (word64 base)
      (byte bits) = .ok (T', plan) := hf ▸ e
  simp only [e'] at m
  obtain ⟨y, rfl, rfl, m⟩ := m
  exact ⟨_, t', hm, plan, e, m⟩

/-- `operations.unmap` of the page in flight, for a table set that gives its plan. -/
theorem plan_unmapped (w : Work) {c : vm.Work} (hw : WorkRepr r rows s.pool c w)
    (hq : addressOf w.page < 2 ^ 64)
    (he : ∃ plan page, (lowerOf t).unmapPage (UInt64.ofNat (addressOf w.page)) (word64 base)
      (byte bits) = .ok (plan, page)) :
    ∃ o t', vm.operations.unmap t base bits c = ok (.Ok o, t') ∧
      TableStep t t' base bits s.pool o (.plan (.unmap (addressOf w.page))) := by
  obtain ⟨plan, page, e⟩ := he
  obtain ⟨⟨x, t'⟩, hm, m⟩ := spec_iff.mp (unmap_spec (t := t) (base := base) (bits := bits)
    hw.2.1 hq)
  have e' : (lowerOf t).unmapPage (pageAddress w.page) (word64 base) (byte bits) =
      .ok (plan, page) := e
  simp only [e'] at m
  obtain ⟨y, rfl, m, n⟩ := m
  exact ⟨_, t', hm, m, plan, page, e, n⟩

/-- **The plan of the cursor** of a state that keeps the invariants, from a table set that stands
for the space: there is one, and it is the step of the specification. -/
theorem plan_ready (h : s.Holds) (H : Represents (lowerOf t) (word64 base) (byte bits) s i)
    (hc : (s.spaceAt i).head.cursor = some cu) (hr : CursorRepr r rows s.pool code (some cu)) :
    ∃ o t', vm.operations.plan t base bits code = ok (.Ok o, t') ∧
      TableStep t t' base bits s.pool o (.plan cu.plan) ∧ TablesBetween t' base bits s i := by
  have given := plan_given h H hc
  suffices k : ∃ o t', vm.operations.plan t base bits code = ok (.Ok o, t') ∧
      TableStep t t' base bits s.pool o (.plan cu.plan) from
    k.elim fun o k => k.elim fun t' k => ⟨o, t', k.1, k.2, between_of_step H hc k.2⟩
  have zero {f : Nat} (hz : cu.plan = .zero f) : ∃ o t',
      vm.operations.plan t base bits code = ok (.Ok o, t') ∧
        TableStep t t' base bits s.pool o (.plan cu.plan) := by
    obtain ⟨x, e, v⟩ := plan_zero (t := t) (base := base) (bits := bits) hr hz
    exact ⟨_, t, e, by rw [hz]; exact ⟨rfl, v⟩⟩
  cases code with
  | None => exact False.elim hr
  | Commit c => cases cu with
    | commit w => exact plan_mapped w .UserReadWrite hr given.1 given.2
    | _ => exact False.elim hr
  | Mprotect c k m => cases cu with
    | mprotect w kind mapping =>
      obtain ⟨hw, rfl, rfl⟩ := hr
      cases m with
      | false => exact plan_unmapped w hw given.1 given.2
      | true => exact plan_mapped w k hw given.1 given.2
    | _ => exact False.elim hr
  | Decommit c z => cases cu with
    | decommit w zeroing =>
      obtain ⟨hw, rfl⟩ := id hr
      cases z with
      | false => exact plan_unmapped w hw given.1 given.2
      | true => exact zero rfl
    | _ => exact False.elim hr
  | Release c z => cases cu with
    | release w zeroing =>
      obtain ⟨hw, rfl⟩ := id hr
      cases z with
      | false => exact plan_unmapped w hw given.1 given.2
      | true => exact zero rfl
    | _ => exact False.elim hr
  | Revoke x n => cases cu with
    | revoke frame left => exact zero rfl
    | _ => exact False.elim hr

end Plans

end Krepi.Proofs.Vm.Refinement.TablesLemmas
