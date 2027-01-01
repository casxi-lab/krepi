module

public import Krepi.Proofs.Vm.Refinement.AcknowledgeCheckLemmas
public import Krepi.Proofs.Vm.Refinement.StageLemmas
public import Krepi.Statements.Vm.Steps
import Krepi.Proofs.Vm.Refinement.PlanLemmas
import Krepi.Proofs.Vm.Refinement.PoolCallsLemmas
import Krepi.Proofs.Vm.Refinement.ReserveLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `acknowledge`

- `write_settled_cases` and `acknowledge_acknowledge_cases`: the two functions on every path, by the
  results of the functions that they call, with any buffer and any record of `check`; the refusals
  of these paths as equations are `write_settled_unstaged` to `acknowledge_acknowledge_refused`, and
  `stage_full` shows that a full buffer leads to the first of them;
- `write_settled_ready`, `return_frame_ready`: what the write-back, the next plan and the return of
  the frame give for a record of `check` that is `Ready`;
- `acknowledge_acknowledge_spec`: the step of `State.acknowledge`, or its refusal;
- `acknowledge_spec`: the statement `Acknowledge`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (Key Kernel ObjectRef WriteSet)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects
open Krepi.Statements.Vm.PageTables (lowerOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq u32_lt)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas
open Krepi.Proofs.Vm.OperationLemmas (spaceAt_self)
open Krepi.Proofs.Vm.ReturnLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas
open Krepi.Proofs.Vm.Refinement.PoolLemmas (give_back_spec sound_of_holds)
open Krepi.Proofs.Vm.Refinement.RowsLemmas (bind_of_eq linksOf links_of_eq)
open Krepi.Proofs.Vm.Refinement.TablesLemmas (LowerTables plan_ready plan_zero
  represents_acknowledged)
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {tables : LowerTables} {base : U64} {bits : U8} {pool : vm.Pool} {regions : vm.Regions}
  {rows : Slice vm.Row} {t : objects.ObjectTable} {buffer : objects.WriteSet}
  {audit : objects.Audit} {process : objects.ObjectRef} {d : vm.acknowledge.Settled}
  {s s' : State} {p : ObjectRef} {i : Nat} {step : Step} {keys : List Key}

/-! ## The functions on every path -/

/-- The backward function of two functions in a row whose last step gives the whole table on. -/
theorem inPlace_then {u : objects.ObjectTable} {f g : objects.ObjectTable → objects.ObjectTable}
    (h : InPlace t f) (k : InPlace u g) : InPlace t fun x => f (handed u g x) := fun x => by
  simp only [handed]
  rw [h, k x]

/-- `write_settled`, for a fact `R` of its results: the error of the first of `stage`, `credit`,
`step_of` and the write-back that refuses, or the step. -/
theorem write_settled_cases {slot : U32} {links : Std.Array U32 4#usize}
    {R : core.result.Result vm.Step vm.Error → objects.ObjectTable → LowerTables →
      objects.WriteSet → objects.Audit → Prop}
    {r₁ : core.result.Result Unit vm.Error} {b₁ : objects.ObjectTable → objects.ObjectTable}
    {ws₁ : objects.WriteSet}
    (h0 : vm.operations.links_of d.link d.region d.outcome = ok links)
    (h1 : vm.operations.stage t buffer slot links = ok (r₁, t, b₁, ws₁)) (i1 : InPlace t b₁)
    (h : match (generalizing := false) r₁ with
      | .Err e => R (.Err e) t tables ws₁ audit
      | .Ok _ => ∃ r₂ b₂ ws₂, vm.acknowledge.credit t ws₁ slot d.returned = ok (r₂, t, b₂, ws₂) ∧
          InPlace t b₂ ∧ match r₂ with
          | .Err e => R (.Err e) t tables ws₂ audit
          | .Ok _ => ∃ r₃ tables',
              vm.acknowledge.step_of tables base bits d.cursor d.outcome = ok (r₃, tables') ∧
              match r₃ with
              | .Err e => R (.Err e) t tables' ws₂ audit
              | .Ok o => ∃ r₄ ws₃ t' b₃ audit', objects.write_set.WriteSet.commit ws₂ t audit
                    objects.FaultPoint.NONE = ok (r₄, ws₃, t', b₃, audit') ∧ InPlace t b₃ ∧
                  match r₄ with
                  | .Err e => R (.Err (refusedOf e)) t' tables' ws₃ audit'
                  | .Ok _ => R (.Ok o) t' tables' ws₃ audit') :
    vm.acknowledge.write_settled t tables base bits buffer audit slot d ⦃
      r t' back tables' buffer' audit' => InPlace t back ∧ R r t' tables' buffer' audit' ⦄ := by
  cases r₁ with
  | Err e =>
    simp only [vm.acknowledge.write_settled, h0, h1, bind_ok, uncurry_apply_pair, branch_err,
      from_residual_err]
    exact spec_of_eq rfl ⟨inPlace_handed i1, h⟩
  | Ok u =>
    obtain ⟨r₂, b₂, ws₂, h2, i2, h⟩ := h
    cases r₂ with
    | Err e =>
      simp only [vm.acknowledge.write_settled, h0, h1, h2, bind_ok, uncurry_apply_pair, branch_ok,
        branch_err, from_residual_err]
      exact spec_of_eq rfl ⟨inPlace_seq i1 i2, h⟩
    | Ok u =>
      obtain ⟨r₃, tables', h3, h⟩ := h
      cases r₃ with
      | Err e =>
        simp only [vm.acknowledge.write_settled, h0, h1, h2, h3, bind_ok, uncurry_apply_pair,
          branch_ok, branch_err, from_residual_err]
        exact spec_of_eq rfl ⟨inPlace_seq i1 i2, h⟩
      | Ok o =>
        obtain ⟨r₄, ws₃, t', b₃, audit', h4, i4, h⟩ := h
        cases r₄ with
        | Err e =>
          simp only [vm.acknowledge.write_settled, h0, h1, h2, h3, h4, carried_eq, carriedOf,
            bind_ok, uncurry_apply_pair, branch_ok, branch_err, from_residual_err]
          exact spec_of_eq rfl ⟨inPlace_seq i1 (inPlace_then i2 i4), h⟩
        | Ok u =>
          simp only [vm.acknowledge.write_settled, h0, h1, h2, h3, h4, carried_eq, carriedOf,
            bind_ok, uncurry_apply_pair, branch_ok]
          exact spec_of_eq rfl ⟨inPlace_seq i1 (inPlace_then i2 i4), h⟩

/-- `acknowledge.acknowledge`, for a fact `R` of its results: a refusal of `check` or of
`write_settled` empties the buffer and keeps the rows and the pool, which else are those of
`write_row` and of `return_frame`. -/
theorem acknowledge_acknowledge_cases
    {R : core.result.Result vm.Step vm.Error → objects.ObjectTable → vm.Regions → Slice vm.Row →
      LowerTables → vm.Pool → objects.WriteSet → objects.Audit → Prop}
    {r₁ : core.result.Result vm.acknowledge.Settled vm.Error}
    {b₁ : objects.ObjectTable → objects.ObjectTable} {pb₁ : vm.Pool → vm.Pool}
    (h1 : vm.acknowledge.check t regions rows tables base bits pool process =
      ok (r₁, t, b₁, pool, pb₁)) (i1 : InPlace t b₁) (j1 : PoolInPlace pool pool pb₁)
    (h : match (generalizing := false) r₁ with
      | .Err e => R (.Err e) t regions rows tables pool { buffer with len := 0#usize } audit
      | .Ok d => ∃ r₂ t' b₂ tables' ws audit',
          vm.acknowledge.write_settled t tables base bits buffer audit process.slot d =
            ok (r₂, t', b₂, tables', ws, audit') ∧ InPlace t b₂ ∧ match r₂ with
          | .Err e => R (.Err e) t' regions rows tables' pool { ws with len := 0#usize } audit'
          | .Ok o => ∃ regions' rows' pool' pb₂,
              vm.acknowledge.write_row { regions with used := d.used, cursor := d.cursor } rows
                d.link d.region d.outcome = ok (regions', rows') ∧
              vm.acknowledge.return_frame pool process.slot d.returned = ok (pool', pb₂) ∧
              PoolInPlace pool pool' pb₂ ∧ R (.Ok o) t' regions' rows' tables' pool' ws audit') :
    vm.acknowledge.acknowledge t regions rows tables base bits pool buffer audit process ⦃
      r t' back regions' rows' tables' pool' poolBack buffer' audit' =>
      (InPlace t back ∧ PoolInPlace pool pool' poolBack) ∧
        R r t' regions' rows' tables' pool' buffer' audit' ⦄ := by
  cases r₁ with
  | Err e =>
    simp only [vm.acknowledge.acknowledge, h1, bind_ok, uncurry_apply_pair, kept_err, branch_err,
      from_residual_err]
    exact spec_of_eq rfl ⟨⟨inPlace_handed i1, poolInPlace_handed j1⟩, h⟩
  | Ok d =>
    obtain ⟨r₂, t', b₂, tables', ws, audit', h2, i2, h⟩ := h
    cases r₂ with
    | Err e =>
      simp only [vm.acknowledge.acknowledge, h1, h2, bind_ok, uncurry_apply_pair, kept_ok,
        kept_err, branch_ok, branch_err, from_residual_err]
      exact spec_of_eq rfl ⟨⟨inPlace_seq i1 i2, poolInPlace_handed j1⟩, h⟩
    | Ok o =>
      obtain ⟨regions', rows', pool', pb₂, h3, h4, j2, h⟩ := h
      simp only [vm.acknowledge.acknowledge, h1, h2, h3, h4, bind_ok, uncurry_apply_pair, kept_ok,
        branch_ok]
      exact spec_of_eq rfl
        ⟨⟨inPlace_seq i1 i2, poolInPlace_seq j1 (poolInPlace_given j2 pool')⟩, h⟩

/-! ## The refusals -/

section Refusals

variable {slot : U32} {e : vm.Error} {o : vm.Step} {t₁ t₂ t₃ : objects.ObjectTable}
  {b₁ b₂ b₃ : objects.ObjectTable → objects.ObjectTable} {ws₁ ws₂ ws₃ : objects.WriteSet}
  {tables' : LowerTables} {audit' : objects.Audit} {pool' : vm.Pool} {pb : vm.Pool → vm.Pool}

/-- `stage` of the rows of an entry into a full buffer without the VM head: `InvalidState`, with the
buffer as it was. -/
theorem stage_full (hU : Usize64) {links : Std.Array U32 4#usize}
    (h0 : links.val = linksOf d.link d.region d.outcome) (hl : 64 ≤ buffer.len.val)
    (hn : itemKey slot.val 0 ∉ keysOf buffer) :
    vm.operations.stage t buffer slot links ⦃ r t' back buffer' =>
      r = .Err .InvalidState ∧ t' = t ∧ InPlace t back ∧ buffer' = buffer ⦄ := by
  obtain ⟨⟨r, t', back, ws⟩, hx, ht, hb, hm⟩ := spec_iff.1 (stage_links_spec hU t buffer slot links)
  obtain ⟨l, hc⟩ : ∃ l, linksOf d.link d.region d.outcome = 0#u32 :: l := by
    cases d.outcome <;> exact ⟨_, rfl⟩
  have hk : ¬ keyOf (keyAt slot 0#u32) ∈ keysOf buffer := by
    rw [keyOf_keyAt]
    exact hn
  rw [h0, hc, List.map_cons, stagedKeys, ite_eq_right hk, ite_eq_left hl] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  exact spec_of_eq hx ⟨rfl, ht, hb, rfl⟩

/-- `write_settled` when the rows are refused, as by a full buffer: that error, and no change of the
tables. -/
theorem write_settled_unstaged {links : Std.Array U32 4#usize}
    (h0 : vm.operations.links_of d.link d.region d.outcome = ok links)
    (h1 : vm.operations.stage t buffer slot links = ok (.Err e, t₁, b₁, ws₁)) :
    ∃ back, vm.acknowledge.write_settled t tables base bits buffer audit slot d =
      ok (.Err e, t₁, back, tables, ws₁, audit) := by
  unfold vm.acknowledge.write_settled
  exact ⟨_, bind_of_eq h0 (bind_of_eq h1 (bind_of_eq (branch_err e) (bind_of_eq
    (from_residual_err e) rfl)))⟩

/-- `write_settled` when the credit is refused: that error, and no change of the tables. -/
theorem write_settled_uncredited {links : Std.Array U32 4#usize}
    (h0 : vm.operations.links_of d.link d.region d.outcome = ok links)
    (h1 : vm.operations.stage t buffer slot links = ok (.Ok (), t₁, b₁, ws₁))
    (h2 : vm.acknowledge.credit t₁ ws₁ slot d.returned = ok (.Err e, t₂, b₂, ws₂)) :
    ∃ back, vm.acknowledge.write_settled t tables base bits buffer audit slot d =
      ok (.Err e, t₂, back, tables, ws₂, audit) := by
  unfold vm.acknowledge.write_settled
  exact ⟨_, bind_of_eq h0 (bind_of_eq h1 (bind_of_eq (branch_ok ()) (bind_of_eq h2 (bind_of_eq
    (branch_err e) (bind_of_eq (from_residual_err e) rfl)))))⟩

/-- `write_settled` when the next plan is refused, as for an outcome `Planned` without a cursor:
that error, before the write-back. -/
theorem write_settled_unplanned {links : Std.Array U32 4#usize}
    (h0 : vm.operations.links_of d.link d.region d.outcome = ok links)
    (h1 : vm.operations.stage t buffer slot links = ok (.Ok (), t₁, b₁, ws₁))
    (h2 : vm.acknowledge.credit t₁ ws₁ slot d.returned = ok (.Ok (), t₂, b₂, ws₂))
    (h3 : vm.acknowledge.step_of tables base bits d.cursor d.outcome = ok (.Err e, tables')) :
    ∃ back, vm.acknowledge.write_settled t tables base bits buffer audit slot d =
      ok (.Err e, t₂, back, tables', ws₂, audit) := by
  unfold vm.acknowledge.write_settled
  exact ⟨_, bind_of_eq h0 (bind_of_eq h1 (bind_of_eq (branch_ok ()) (bind_of_eq h2 (bind_of_eq
    (branch_ok ()) (bind_of_eq h3 (bind_of_eq (branch_err e) (bind_of_eq (from_residual_err e)
      rfl)))))))⟩

/-- `write_settled` for an error of the commit, behind the next plan: that error. No call takes this
arm, since `commit` refuses at an armed point alone, and this is `FaultPoint::NONE`. -/
theorem write_settled_uncommitted {links : Std.Array U32 4#usize} {x : objects.ObjectError}
    (h0 : vm.operations.links_of d.link d.region d.outcome = ok links)
    (h1 : vm.operations.stage t buffer slot links = ok (.Ok (), t₁, b₁, ws₁))
    (h2 : vm.acknowledge.credit t₁ ws₁ slot d.returned = ok (.Ok (), t₂, b₂, ws₂))
    (h3 : vm.acknowledge.step_of tables base bits d.cursor d.outcome = ok (.Ok o, tables'))
    (h4 : objects.write_set.WriteSet.commit ws₂ t₂ audit objects.FaultPoint.NONE =
      ok (.Err x, ws₃, t₃, b₃, audit')) :
    ∃ back, vm.acknowledge.write_settled t tables base bits buffer audit slot d =
      ok (.Err (refusedOf x), t₃, back, tables', ws₃, audit') := by
  unfold vm.acknowledge.write_settled
  exact ⟨_, bind_of_eq h0 (bind_of_eq h1 (bind_of_eq (branch_ok ()) (bind_of_eq h2 (bind_of_eq
    (branch_ok ()) (bind_of_eq h3 (bind_of_eq (branch_ok o) (bind_of_eq h4 (bind_of_eq
      (carried_eq (.Err x)) (bind_of_eq (branch_err (refusedOf x)) (bind_of_eq
        (from_residual_err (refusedOf x)) rfl))))))))))⟩

/-- `acknowledge.acknowledge` with any buffer, when the checks refuse: that error, with the buffer
emptied. -/
theorem acknowledge_acknowledge_unchecked
    (h1 : vm.acknowledge.check t regions rows tables base bits pool process =
      ok (.Err e, t₁, b₁, pool', pb)) :
    ∃ back poolBack, vm.acknowledge.acknowledge t regions rows tables base bits pool buffer audit
      process = ok (.Err e, t₁, back, regions, rows, tables, pool', poolBack,
        { buffer with len := 0#usize }, audit) := by
  unfold vm.acknowledge.acknowledge
  exact ⟨_, _, bind_of_eq h1 (bind_of_eq (kept_err e buffer) (bind_of_eq (branch_err e) (bind_of_eq
    (from_residual_err e) rfl)))⟩

/-- `acknowledge.acknowledge` with any buffer, when the checks pass and `write_settled` refuses, as
by a full buffer: that error, the VM head, the rows and the pool as `check` left them, and the
buffer emptied. -/
theorem acknowledge_acknowledge_refused
    (h1 : vm.acknowledge.check t regions rows tables base bits pool process =
      ok (.Ok d, t₁, b₁, pool', pb))
    (h2 : vm.acknowledge.write_settled t₁ tables base bits buffer audit process.slot d =
      ok (.Err e, t₂, b₂, tables', ws₁, audit')) :
    ∃ back poolBack, vm.acknowledge.acknowledge t regions rows tables base bits pool buffer audit
      process = ok (.Err e, t₂, back, regions, rows, tables', pool', poolBack,
        { ws₁ with len := 0#usize }, audit') := by
  unfold vm.acknowledge.acknowledge
  exact ⟨_, _, bind_of_eq h1 (bind_of_eq (kept_ok d buffer) (bind_of_eq (branch_ok d) (bind_of_eq h2
    (bind_of_eq (kept_err e ws₁) (bind_of_eq (branch_err e) (bind_of_eq (from_residual_err e)
      rfl))))))⟩

end Refusals

/-! ## The next step -/

/-- After an acknowledgement for a process whose tables have been reset only a zero plan follows. -/
theorem reset_plan {cu : Cursor} (h : s.Holds) (e : s.resolve p = .ok i)
    (he : s.acknowledge p = .ok (s', step)) (hx : (s.spaceAt i).reset = true)
    (hc : (s'.spaceAt i).head.cursor = some cu) : ∃ f, cu.plan = .zero f := by
  obtain ⟨j, c, hj, c0⟩ := acknowledge_cursor he
  obtain rfl := Except.ok.inj (e.symm.trans hj)
  have hs := (fits_of_resolve h e).settled
  cases c with
  | revoke f left =>
    obtain ⟨k, rest, -, kernel, -, q⟩ := acknowledge_revoke h e c0
    obtain ⟨rfl, -⟩ := acknowledged he q
    rw [spaceAt_self (s := returned s i f kernel) (resolve_ok h e).2.2] at hc
    have hc : revokeNext rest left = some cu := hc
    unfold revokeNext at hc
    split at hc
    · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨g.frame, rfl⟩
    · exact nomatch hc
  | _ =>
    simp only [Settled, c0] at hs
    exact nomatch hx.symm.trans hs.1

/-- `step_of` for the cursor and the outcome of a success of the checks: the step, with the table
set that stands between the calls. -/
theorem step_ready {cursor : vm.Cursor} {outcome : vm.checks.Outcome} (h' : s'.Holds)
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i)
    (hz : (s.spaceAt i).reset = true → ∀ cu, (s'.spaceAt i).head.cursor = some cu →
      ∃ f, cu.plan = .zero f)
    (hr : CursorRepr regions rows s'.pool cursor (s'.spaceAt i).head.cursor)
    (hg : GoesOn outcome (s'.spaceAt i).head.cursor step) :
    ∃ o tables', vm.acknowledge.step_of tables base bits cursor outcome = ok (.Ok o, tables') ∧
      TableStep tables tables' base bits s'.pool o step ∧
      ((s.spaceAt i).reset = false → TablesBetween tables' base bits s' i) := by
  rw [step_of_eq]
  obtain ⟨c, hc⟩ : ∃ c, (s'.spaceAt i).head.cursor = c := ⟨_, rfl⟩
  rw [hc] at hr hg
  cases c with
  | none =>
    have idle (hx : (s.spaceAt i).reset = false) : TablesBetween tables base bits s' i :=
      ⟨lowerOf tables, H hx, by rw [hc]; rfl⟩
    cases outcome with
    | Planned => exact False.elim hg
    | Stopped =>
      obtain rfl : step = .again := hg
      exact ⟨.Again, tables, rfl, ⟨rfl, trivial⟩, idle⟩
    | _ =>
      obtain rfl : step = .done := hg
      exact ⟨.Done, tables, rfl, ⟨rfl, trivial⟩, idle⟩
  | some cu =>
    cases outcome with
    | Planned =>
      obtain rfl : step = .plan cu.plan := hg
      cases hx : (s.spaceAt i).reset with
      | false =>
        obtain ⟨o, tables', k1, k2, k3⟩ := plan_ready h' (H hx) hc hr
        exact ⟨o, tables', k1, k2, fun _ => k3⟩
      | true =>
        obtain ⟨f, hf⟩ := hz hx cu hc
        obtain ⟨x, k, v⟩ := plan_zero (t := tables) (base := base) (bits := bits) hr hf
        exact ⟨_, tables, k, by rw [hf]; exact ⟨rfl, v⟩, nofun⟩
    | _ => exact False.elim hg

/-! ## The write-back -/

/-- No item of a VM head or of a row is the quota record. -/
theorem recordKey_notMem_items (i j : Nat) (l : List Nat) :
    recordKey i ∉ (itemsAt j l).map (·.1) := fun h => by
  rw [itemsAt_keys] at h
  obtain ⟨x, -, hx⟩ := List.mem_map.1 h
  exact nomatch (show Key.other _ = Key.slot _ _ from hx)

/-- `credit` of the frame that returns, or of none, behind the items of a buffer with room. -/
theorem credit_ready (hU : Usize64) {ws : objects.WriteSet} {B : WriteSet} {K : Kernel} {P : Pool}
    {b : Option vm.acknowledge.Returned} (hT : tableOf t = s.kernel.table)
    (e : s.resolve (refOf process) = .ok i) (hB : WriteSetRepr ws B) (hn : recordKey i ∉ B.keys)
    (hr : B.entries.length < Krepi.Spec.Objects.W) (hR : Returns s (refOf process) i K P b) :
    vm.acknowledge.credit t ws process.slot b ⦃ r t' back ws' =>
      r = .Ok () ∧ t' = t ∧ InPlace t back ∧ ∃ rec, Grown ws ws' B rec ∧
        rec.map (·.1) = (b.elim [] fun _ => [recordKey i]) ∧
        OneRecord s.kernel.table rec K.table ⦄ := by
  cases b with
  | none =>
    obtain ⟨⟨r, t', back, ws'⟩, hx, h1, h2, h3, h4⟩ := spec_iff.1 (credit_none t ws process.slot)
    obtain ⟨rfl, -⟩ := hR
    exact spec_of_eq hx ⟨h1, h2, h3, [], by rw [h4]; exact Grown.refl hB, rfl, .inl ⟨rfl, rfl⟩⟩
  | some b =>
    obtain ⟨f, k, -, -, hi, hk, -⟩ := hR
    exact credit_spec hU hT e hB hn hr hi hk

/-- `write_settled` for a record that is `Ready`, with an empty buffer: the step of the
specification, its object table, and the write set. -/
theorem write_settled_ready (hU : Usize64) (audit : objects.Audit) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (e : s.resolve (refOf process) = .ok i)
    (hp : process.slot.val = i) (hB : WriteSetRepr buffer .empty)
    (he : s.acknowledge (refOf process) = .ok (s', step))
    (H : (s.spaceAt i).reset = false →
      Represents (lowerOf tables) (word64 base) (byte bits) s' i)
    (R : Ready regions rows s s' (refOf process) i keys step d) :
    vm.acknowledge.write_settled t tables base bits buffer audit process.slot d ⦃
      r t' back tables' buffer' audit' => InPlace t back ∧ ∃ o, r = .Ok o ∧
        TableStep tables tables' base bits s'.pool o step ∧
        ((s.spaceAt i).reset = false → TablesBetween tables' base bits s' i) ∧
        tableOf t' = s'.kernel.table ∧ Staged buffer buffer' 0 keys ∧
        ∃ b, ObjectsKept t t' b buffer' audit audit' ⦄ := by
  subst hp
  obtain ⟨links, h0, v0⟩ := links_of_eq d.link d.region d.outcome
  have hl : (links.val.map (·.val)).length ≤ 4 := by simp
  have hL : (links.val.map (·.val)).eraseDups.length ≤ (links.val.map (·.val)).length :=
    eraseDups_length_le fun _ h => h
  obtain ⟨⟨r₁, t₁, b₁, ws₁⟩, h1, rfl, e1, i1, g1⟩ := spec_iff.1 (stage_grown hU t
    (slot := process.slot) (links := links) hB (fun _ _ => List.not_mem_nil)
    (show 0 + _ ≤ 64 by omega))
  obtain rfl : t = t₁ := e1.symm
  have hk : recordKey process.slot.val ∉
      (itemsAt process.slot.val (links.val.map (·.val))).map (·.1) := recordKey_notMem_items _ _ _
  obtain ⟨⟨r₂, t₂, b₂, ws₂⟩, h2, rfl, e2, i2, rec, g2, m2, k2⟩ := spec_iff.1 (credit_ready hU hT e
    g1.repr hk (by
      show (itemsAt process.slot.val (links.val.map (·.val))).length < 64
      unfold itemsAt
      rw [List.length_map]
      omega) R.frame)
  obtain rfl : t = t₂ := e2.symm
  obtain ⟨o, tables', h3, st, tb⟩ := step_ready (acknowledge_holds h he) H
    (fun hx _ hc => reset_plan h e he hx hc) R.cursor R.goes
  obtain ⟨⟨r₃, ws₃, t', b₃, audit'⟩, h4, ⟨K, S⟩, -, k4⟩ := spec_iff.1 (commit_settled
    (keys := keys) hU audit objects.FaultPoint.NONE hT hB (g1.trans g2) List.perm_append_comm k2 hl
    (u32_lt process.slot)
    (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact u32_lt l)
    (by rw [List.map_append, itemsAt_keys, m2, v0]; exact R.staged))
  obtain ⟨rfl, ht⟩ := k4 none_armed
  refine write_settled_cases h0 h1 i1 ?_
  exact ⟨.Ok (), b₂, ws₂, h2, i2, .Ok o, tables', h3, .Ok (), ws₃, t', b₃, audit', h4, K.in_place,
    o, rfl, st, tb, ht, S, b₃, K⟩

/-! ## The frame -/

/-- `return_frame` of the frame that returns, or of none: the pool of the specification. -/
theorem return_frame_ready {K : Kernel} {P : Pool} {b : Option vm.acknowledge.Returned}
    (h : s.Holds) (hR : PoolRepr pool s.pool) (hp : process.slot.val = i)
    (hr : Returns s p i K P b) :
    vm.acknowledge.return_frame pool process.slot b ⦃ pool' back =>
      PoolInPlace pool pool' back ∧ PoolRepr pool' P ∧ (b = none → pool' = pool) ⦄ := by
  subst hp
  refine return_frame_spec (R := fun pool' => PoolRepr pool' P ∧ (b = none → pool' = pool)) ?_
  cases b with
  | none => exact ⟨by rw [hr.2]; exact hR, fun _ => rfl⟩
  | some b =>
    obtain ⟨f, k, hf, ha, -, -, rfl⟩ := hr
    obtain ⟨⟨pool', back⟩, hx, h1, h2, -⟩ := spec_iff.1 (give_back_spec (slot := process.slot) hR
      (sound_of_holds h) (List.mem_map.2 ⟨_, hf, rfl⟩) ha)
    exact spec_of_eq hx ⟨h1, h2, nofun⟩

/-- Without the quota record in the write set no frame returns. -/
theorem Ready.no_frame (R : Ready regions rows s s' p i keys step d) (h : recordKey i ∉ keys) :
    d.returned = none := by
  cases hb : d.returned with
  | none => rfl
  | some b =>
    exact absurd (R.staged.mem_iff.1 (List.mem_append_right _
      (by rw [hb]; exact List.mem_cons_self))) h

/-! ## The entry -/

/-- Without a plan in flight `State.acknowledge` refuses. -/
theorem acknowledge_idle (e : s.resolve p = .ok i) (hc : (s.spaceAt i).head.cursor = none) :
    s.acknowledge p = .error .invalidState := by
  simp [State.acknowledge, e, hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- What `check` decides: the refusal of `State.acknowledge`, or a record that is `Ready` for its
state and its step. -/
theorem check_ready {q : core.result.Result objects.QuotaRecord vm.Error} (h : s.Holds)
    (hi : (refOf process).slot.toNat = i) (hq : s.resolve (refOf process) = match q with
      | .Ok _ => .ok i
      | .Err e => .error (errorOf e))
    (hH : HeadRepr regions rows s i) (hR : PoolRepr pool s.pool)
    (hX : TablesExecuted tables base bits s (refOf process)) :
    ∃ r, CheckGives tables base bits pool regions rows q r ∧ match r with
      | .Err e => s.acknowledge (refOf process) = .error (errorOf e)
      | .Ok d => s.resolve (refOf process) = .ok i ∧ ∃ s' step cu link,
          s.acknowledge (refOf process) = .ok (s', step) ∧
          (s.spaceAt i).head.cursor = some cu ∧
          ((s.spaceAt i).reset = false →
            Represents (lowerOf tables) (word64 base) (byte bits) s' i) ∧
          (∀ start, cu.region = some start → InRow regions rows start link) ∧
          Ready regions rows s s' (refOf process) i (acknowledgeKeys i rows link cu step) step
            d := by
  cases q with
  | Err e =>
    have hq : s.resolve (refOf process) = .error (errorOf e) := hq
    exact ⟨.Err e, rfl, by simp [State.acknowledge, hq, Bind.bind, Except.bind]⟩
  | Ok Q =>
    have e : s.resolve (refOf process) = .ok i := hq
    obtain ⟨o, hc⟩ : ∃ o, (s.spaceAt i).head.cursor = o := ⟨_, rfl⟩
    cases o with
    | none =>
      have hr := hH.2.cursor_eq
      rw [hc] at hr
      cases code : regions.cursor with
      | None =>
        exact ⟨.Err .InvalidState, ⟨.Err .InvalidState, by rw [code]; exact rfl, rfl⟩,
          acknowledge_idle e hc⟩
      | _ =>
        rw [code] at hr
        exact False.elim hr
    | some cu =>
      obtain ⟨s', step, he, -⟩ := acknowledge_ok h e hc
      have hX : s.Running (refOf process) →
          (s.spaceAt (refOf process).slot.toNat).head.cursor ≠ none →
            TablesConfirmed tables base bits s (refOf process).slot.toNat := hX
      have H (hx : (s.spaceAt i).reset = false) :
          Represents (lowerOf tables) (word64 base) (byte bits) s' i := by
        have k := hX ⟨(congrArg Except.isOk e :), by rw [hi]; exact hx⟩
          (by rw [hi, hc]; exact Option.some_ne_none cu)
        rw [hi] at k
        exact represents_acknowledged h e k he
      obtain ⟨link, hl, d, hd, R⟩ := acknowledge_settles h e hH hR hc he H
      exact ⟨.Ok d, hd Q, e, s', step, cu, link, he, hc, H, hl, R⟩

/-- What the statement `Acknowledge` says of the results, without the backward functions. -/
def Acknowledged (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : LowerTables) (base : U64) (bits : U8) (pool : vm.Pool) (buffer : objects.WriteSet)
    (audit : objects.Audit) (s : State) (p : ObjectRef) (i : Nat)
    (r : core.result.Result vm.Step vm.Error) (t' : objects.ObjectTable) (regions' : vm.Regions)
    (rows' : Slice vm.Row) (tables' : LowerTables) (pool' : vm.Pool) (buffer' : objects.WriteSet)
    (audit' : objects.Audit) : Prop :=
  (∃ b, ObjectsKept t t' b buffer' audit audit') ∧ match r, s.acknowledge p with
    | .Ok o, .ok (s', step) =>
      TableStep tables tables' base bits s'.pool o step ∧
        tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧ PoolRepr pool' s'.pool ∧
        ((s.spaceAt i).reset = false → TablesBetween tables' base bits s' i) ∧
        ∃ c link, (s.spaceAt i).head.cursor = some c ∧
          (∀ start, c.region = some start → InRow regions rows start link) ∧
          let keys := acknowledgeKeys i rows link c step
          Staged buffer buffer' 0 keys ∧
            RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys ∧
            (recordKey i ∉ keys → pool' = pool)
    | .Err e, .error y =>
      errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables ∧ pool' = pool
    | _, _ => False

/-- `acknowledge.acknowledge`: the step of `State.acknowledge`, or its error with nothing
changed. -/
theorem acknowledge_acknowledge_spec (hU : Usize64) (audit : objects.Audit) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (hR : PoolRepr pool s.pool)
    (hB : WriteSetRepr buffer .empty) (hX : TablesExecuted tables base bits s (refOf process)) :
    vm.acknowledge.acknowledge t regions rows tables base bits pool buffer audit process ⦃
      r t' back regions' rows' tables' pool' poolBack buffer' audit' =>
      (InPlace t back ∧ PoolInPlace pool pool' poolBack) ∧
        Acknowledged t regions rows tables base bits pool buffer audit s (refOf process) i
          r t' regions' rows' tables' pool' buffer' audit' ⦄ := by
  obtain ⟨q, b₀, h0, i0, hq⟩ := record_of_cases hT hi
  obtain ⟨r, hr, k⟩ := check_ready h hi hq hH hR hX
  obtain ⟨⟨r', t₁, b₁, pool₁, pb₁⟩, h1, e1, ⟨e2, i1⟩, e3, j1⟩ := spec_iff.1
    (acknowledge_check_spec h0 i0 hr)
  obtain rfl : r = r' := e1.symm
  obtain rfl : t = t₁ := e2.symm
  obtain rfl : pool = pool₁ := e3.symm
  refine acknowledge_acknowledge_cases h1 i1 j1 ?_
  cases r with
  | Err e =>
    have k : s.acknowledge (refOf process) = .error (errorOf e) := k
    exact ⟨⟨_, objectsKept_same audit i1 rfl⟩, by rw [k]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | Ok d =>
    obtain ⟨e, s', step, cu, link, he, hc, H, hl, R⟩ := k
    have hp : process.slot.val = i := (refOf_slot_toNat process).symm.trans hi
    obtain ⟨⟨r, t', b₂, tables', ws, audit'⟩, h2, i2, o, rfl, st, tb, ht, S, K⟩ := spec_iff.1
      (write_settled_ready hU audit h hT e hp hB he H R)
    obtain ⟨⟨regions', rows'⟩, h3, hH', hK⟩ := spec_iff.1 R.write
    obtain ⟨⟨pool', pb₂⟩, h4, j2, hP, same⟩ := spec_iff.1 (return_frame_ready h hR hp R.frame)
    refine ⟨.Ok o, t', b₂, tables', ws, audit', h2, i2, regions', rows', pool', pb₂, h3, h4, j2,
      K, ?_⟩
    rw [he]
    exact ⟨st, ht, hH', hP, tb, cu, link, hc, hl, S, hK, fun n => same (R.no_frame n)⟩

/-- `vm.acknowledge` refines `State.acknowledge`. -/
theorem acknowledge_spec : Acknowledge :=
  fun hU t regions rows tables base bits pool buffer audit s process h hT hH hR hB hX => by
    obtain ⟨⟨r, t', back, regions', rows', tables', pool', poolBack, buffer', audit'⟩, e,
      ⟨k1, k2⟩, ⟨b, K⟩, k⟩ := spec_iff.1
      (acknowledge_acknowledge_spec hU audit h hT rfl hH hR hB hX)
    simp only [vm.acknowledge, e, bind_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨⟨⟨K.emptied, inPlace_handed k1, K.counts_eq, K.entries_eq, K.audit_eq⟩,
      poolInPlace_handed k2⟩, k⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
