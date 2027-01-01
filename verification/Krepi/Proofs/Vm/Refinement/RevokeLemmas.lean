module

public import Krepi.Proofs.Vm.Refinement.ReserveLemmas
public import Krepi.Statements.Vm.Steps
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.Refinement.PoolCallsLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `revoke_step`

- `check_revocation_spec`: the checks of a `revoke_step` refuse what `State.revokeStep` refuses,
  in its order, and otherwise give the frame at the head of the chain of the process, or none for
  an empty chain;
- `acknowledge_revoke_step_cases`: what the entry then does with any buffer, the refusal of the
  write-back included;
- `acknowledge_revoke_step_spec`: with the buffer of a composer, the step of `State.revokeStep`;
- `revoke_step_spec`: the statement `RevokeStep`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq eq_of_spec agrees_ok_iff agrees_err_iff
  commit_record_zero)
open Krepi.Proofs.Vm.OperationLemmas (spaceAt_self)
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok lt_of_occupied)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.PoolLemmas (head_spec sound_of_holds)
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {s : State} {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {pool : vm.Pool} {buffer : objects.WriteSet} {process : objects.ObjectRef} {i : Nat}

/-! ## The checks -/

/-- `State.revokeStep` as its checks in their order and its two cases. -/
theorem revokeStep_eq (s : State) (p : ObjectRef) : s.revokeStep p =
    (s.resolve p).bind fun i => (s.spaceAt i).head.checkIdle.bind fun _ =>
      match s.pool.chainAt i with
      | [] => .ok (s.changeHead i fun _ => Regions.new, Step.done)
      | h :: _ => .ok (s.changeHead i ({ · with cursor := some (.revoke h.frame RELEASE_BATCH) }),
          Step.plan (.zero h.frame)) := rfl

/-- `check_revocation`: the error of `State.revokeStep`; or, for a process that has no plan in
flight, the address of the frame at the head of its chain, none when the chain is empty. -/
theorem check_revocation_spec (h : s.Holds) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (hP : PoolRepr pool s.pool) :
    vm.acknowledge.check_revocation t regions pool process ⦃ r t' back pool' poolBack =>
      (t' = t ∧ InPlace t back ∧ pool' = pool ∧ PoolInPlace pool pool' poolBack) ∧ match r with
        | .Err e => s.revokeStep (refOf process) = .error (errorOf e)
        | .Ok o => s.resolve (refOf process) = .ok i ∧ (s.spaceAt i).head.checkIdle = .ok () ∧
            o.map (·.val) = (s.pool.chainAt i).head?.map (s.pool.addressOf ·.frame) ⦄ := by
  have he := revokeStep_eq s (refOf process)
  obtain ⟨o, back, e1, hb, c1⟩ := record_of_cases hT hi
  unfold vm.acknowledge.check_revocation
  refine spec_bind_eq e1 ?_
  cases o with
  | Err e =>
    exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
      ⟨⟨rfl, inPlace_handed hb, rfl, poolInPlace_refl pool⟩, he.trans (check_error c1 _)⟩))
  | Ok v =>
    have c1 : s.resolve (refOf process) = .ok i := c1
    have he := he.trans (check_ok c1 _)
    refine spec_bind_eq (branch_ok v) (spec_bind_of (idle_spec hH.2.cursor_eq) ?_)
    intro o k
    cases o with
    | Err e =>
      exact spec_bind_eq (branch_err e) (spec_bind_eq (from_residual_err e) (spec_of_eq rfl
        ⟨⟨rfl, inPlace_handed hb, rfl, poolInPlace_refl pool⟩,
          he.trans (check_error (agrees_err_iff.mp k) _)⟩))
    | Ok u =>
      obtain ⟨⟨⟩, c2, -⟩ := agrees_ok_iff.mp k
      have hp : process.slot.val = i := (refOf_slot_toNat process).symm.trans hi
      have hc := (lt_of_occupied h (resolve_ok h c1).2.1).2
      rw [← hp] at hc
      refine spec_bind_eq (branch_ok u) (spec_bind_of (head_spec hP (sound_of_holds h) hc) ?_)
      intro o ho
      rw [hp] at ho
      exact spec_of_eq rfl
        ⟨⟨rfl, inPlace_handed hb, rfl, poolInPlace_refl pool⟩, c1, c2, ho⟩

/-! ## The entry -/

/-- `acknowledge.revoke_step` with any buffer, by the result `q` of its checks: an error of them or
of the write-back empties the buffer and keeps the VM head, which else is new or has a cursor. -/
theorem acknowledge_revoke_step_cases (hU : Usize64) (buffer : objects.WriteSet)
    (audit : objects.Audit) {q : core.result.Result (Option U64) vm.Error}
    {b : objects.ObjectTable → objects.ObjectTable} {pb : vm.Pool → vm.Pool}
    (hq : vm.acknowledge.check_revocation t regions pool process = ok (q, t, b, pool, pb))
    (hb : InPlace t b) (hp : PoolInPlace pool pool pb) :
    vm.acknowledge.revoke_step t regions pool buffer audit process ⦃
      r t' back regions' pool' poolBack buffer' audit' =>
      (InPlace t back ∧ pool' = pool ∧ PoolInPlace pool pool' poolBack) ∧ match q with
        | .Err e => r = .Err e ∧ t' = t ∧ regions' = regions ∧
            buffer' = { buffer with len := 0#usize } ∧ audit' = audit
        | .Ok o => ∃ w back₁ ws, vm.operations.write t buffer audit process.slot
              vm.operations.HEAD objects.FaultPoint.NONE = ok (w, t', back₁, ws, audit') ∧
            match w, o with
            | .Err e, _ => r = .Err e ∧ regions' = regions ∧ buffer' = { ws with len := 0#usize }
            | .Ok _, none => r = .Ok .Done ∧ vm.regions.Regions.new = ok regions' ∧ buffer' = ws
            | .Ok _, some f => r = .Ok (.Frame (.Zero f)) ∧
                regions' = { regions with cursor := .Revoke f vm.RELEASE_BATCH } ∧
                buffer' = ws ⦄ := by
  unfold vm.acknowledge.revoke_step
  refine spec_bind_eq hq ?_
  cases q with
  | Err e =>
    exact spec_bind_eq (kept_err e buffer) (spec_bind_eq (branch_err e) (spec_bind_eq
      (from_residual_err e) (spec_of_eq rfl ⟨⟨inPlace_handed hb, rfl, poolInPlace_handed hp⟩,
        rfl, rfl, rfl, rfl, rfl⟩)))
  | Ok o =>
    obtain ⟨⟨w, t2, b2, ws, au⟩, e2, hb2, -⟩ := spec_iff.mp (write_links_spec hU t buffer audit
      process.slot vm.operations.HEAD objects.FaultPoint.NONE)
    refine spec_bind_eq (kept_ok o buffer) (spec_bind_eq (branch_ok o) (spec_bind_eq e2 ?_))
    cases w with
    | Err e =>
      exact spec_bind_eq (kept_err e ws) (spec_bind_eq (branch_err e) (spec_bind_eq
        (from_residual_err e) (spec_of_eq rfl
          ⟨⟨inPlace_seq hb hb2, rfl, poolInPlace_handed hp⟩, .Err e, b2, ws, e2, rfl, rfl, rfl⟩)))
    | Ok u =>
      refine spec_bind_eq (kept_ok u ws) (spec_bind_eq (branch_ok u) ?_)
      cases o with
      | none =>
        obtain ⟨n, e3, -⟩ := spec_iff.mp regions_new_spec
        exact spec_bind_eq e3 (spec_of_eq rfl
          ⟨⟨inPlace_seq hb hb2, rfl, poolInPlace_handed hp⟩, .Ok u, b2, ws, e2, rfl, e3, rfl⟩)
      | some f =>
        exact spec_of_eq rfl
          ⟨⟨inPlace_seq hb hb2, rfl, poolInPlace_handed hp⟩, .Ok u, b2, ws, e2, rfl, rfl, rfl⟩

/-- `acknowledge.revoke_step` with the buffer of a composer: the step of `State.revokeStep` with the
commit of the buffer, or its error with nothing changed. -/
theorem acknowledge_revoke_step_spec (hU : Usize64) {B : WriteSet} (audit : objects.Audit)
    (h : s.Holds) (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (hP : PoolRepr pool s.pool)
    (hB : StagedBefore buffer B t i) :
    vm.acknowledge.revoke_step t regions pool buffer audit process ⦃
      r t' back regions' pool' poolBack buffer' audit' =>
      (WriteSetRepr buffer' .empty ∧ InPlace t back ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.revokeStep (refOf process) with
        | .Ok o, .ok (s', step) =>
          FrameStep s'.pool o step ∧
            (B.commit (tableOf t) (auditOf audit) false = .ok (tableOf t', auditOf audit') ∧
              CapsFrame t B t' ∧
              (NoEntry buffer → t'.capability_tables = t.capability_tables)) ∧
            HeadRepr regions' rows s' i ∧ PoolRepr pool' s'.pool ∧ pool' = pool ∧
            Staged buffer buffer' B.entries.length [itemKey i 0] ∧
            RowsKept i regions regions' rows rows (s'.spaceAt i).head [itemKey i 0]
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ auditOf audit' = auditOf audit ∧ regions' = regions ∧
            pool' = pool
        | _, _ => False ⦄ := by
  obtain ⟨⟨q, t1, b1, pool1, pb⟩, e1, ⟨ht, hb, hp1, hpb⟩, k⟩ := spec_iff.mp
    (check_revocation_spec h hT hi hH hP)
  obtain rfl : t = t1 := ht.symm
  obtain rfl : pool = pool1 := hp1.symm
  obtain ⟨⟨r, t', back, regions', pool', poolBack, buffer', audit'⟩, e, ⟨hI, hp2, hPB⟩, m⟩ :=
    spec_iff.mp (acknowledge_revoke_step_cases hU buffer audit e1 hb hpb)
  obtain rfl : pool = pool' := hp2.symm
  refine spec_of_eq e ?_
  cases q with
  | Err x =>
    obtain ⟨rfl, ht, hr, rfl, ha⟩ := m
    rw [show s.revokeStep (refOf process) = .error (errorOf x) from k]
    exact ⟨⟨repr_emptied buffer, hI, hPB⟩, rfl, ht, congrArg auditOf ha, hr, rfl⟩
  | Ok o =>
    obtain ⟨c1, c2, ho⟩ := k
    obtain ⟨w, b2, ws, e2, m⟩ := m
    obtain ⟨g1, g2, g3, g4, g5⟩ := hB
    have hp : process.slot.val = i := (refOf_slot_toNat process).symm.trans hi
    have hl := (resolve_ok h c1).2.2
    -- The write-back takes the items of the composer and the VM head.
    have hz : (vm.operations.HEAD.val.map (·.val)).eraseDups = [0] := by
      rw [head_val]
      change ([0, 0, 0, 0] : List Nat).eraseDups = [0]
      simp [List.eraseDups_cons]
    have hn : ∀ l ∈ vm.operations.HEAD.val, itemKey process.slot.val l.val ∉ B.keys :=
      fun l hl => by
        have n := List.mem_eraseDups.2 (List.mem_map_of_mem (f := fun x : U32 => x.val) hl)
        rw [hz] at n
        have n : l.val = 0 := List.mem_singleton.1 n
        rw [n, hp]
        exact g4
    obtain ⟨⟨hE, -, hS⟩, -, hw⟩ := eq_of_spec e2 (write_grown hU audit objects.FaultPoint.NONE g1 g2
      (fun _ _ _ => commit_record_zero g2 g3) hn (by rw [hz]; exact g5))
    have hS : Staged buffer ws B.entries.length [itemKey i 0] := by
      rw [hz, hp] at hS
      exact hS
    obtain ⟨rfl, hC⟩ := hw none_armed
    -- The two cases of the chain.
    have hv := ((revokeStep_eq s (refOf process)).trans (check_ok c1 _)).trans (check_ok c2 _)
    cases hc : s.pool.chainAt i with
    | nil =>
      rw [hc] at ho hv
      have hv : s.revokeStep (refOf process) =
        .ok (s.changeHead i fun _ => Regions.new, .done) := hv
      cases o with
      | some f => exact nomatch (show some f.val = (none : Option Nat) from ho)
      | none =>
        obtain ⟨rfl, e3, rfl⟩ := m
        have hN := eq_of_spec e3 regions_new_spec
        have hh : ((s.changeHead i fun _ => Regions.new).spaceAt i).head = Regions.new :=
          (congrArg Space.head (spaceAt_self hl fun y => { y with head := Regions.new }) :)
        rw [hv]
        refine ⟨⟨hE, hI, hPB⟩, True.intro, hC, ⟨hH.1, by rw [hh]; exact hN rows _⟩, hP, rfl, hS,
          rowsKept_head List.mem_cons_self fun x hx => ?_⟩
        rw [hh] at hx
        exact absurd (show x ∈ ([] : List Region) from hx) List.not_mem_nil
    | cons g _ =>
      rw [hc] at ho hv
      have hv : s.revokeStep (refOf process) =
        .ok (s.changeHead i ({ · with cursor := some (.revoke g.frame RELEASE_BATCH) }),
          .plan (.zero g.frame)) := hv
      cases o with
      | none => exact nomatch (show (none : Option Nat) = some (s.pool.addressOf g.frame) from ho)
      | some f =>
        obtain ⟨rfl, rfl, rfl⟩ := m
        have ho : f.val = s.pool.addressOf g.frame := Option.some.inj ho
        have hh := (congrArg Space.head (spaceAt_self hl fun y =>
          { y with head := { y.head with cursor := some (.revoke g.frame RELEASE_BATCH) } }) :)
        rw [hv]
        exact ⟨⟨hE, hI, hPB⟩, ho, hC,
          headRepr_cursor hH rfl hh ⟨ho, (congrArg UScalar.val release_batch_eq :)⟩, hP, rfl, hS,
          rowsKept_head List.mem_cons_self fun _ _ _ k => k⟩

/-- `vm.revoke_step` refines `State.revokeStep`. -/
theorem revoke_step_spec : RevokeStep :=
  fun hU t regions rows pool buffer B audit s process h hT hH hP hB => by
    obtain ⟨⟨r, t', back, regions', pool', poolBack, buffer', audit'⟩, e, ⟨k1, k2, k3⟩, k⟩ :=
      spec_iff.mp (acknowledge_revoke_step_spec hU audit h hT rfl hH hP hB)
    unfold vm.revoke_step
    exact spec_bind_eq e (spec_of_eq rfl ⟨⟨k1, inPlace_handed k2, poolInPlace_handed k3⟩, k⟩)

end Krepi.Proofs.Vm.Refinement.EntryLemmas
