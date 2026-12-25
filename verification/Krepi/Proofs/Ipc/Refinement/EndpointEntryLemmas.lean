module

public import Krepi.Statements.Ipc.Endpoints
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerEntryLemmas
import Krepi.Proofs.Ipc.Refinement.StandsLemmas

/-!
# IPC: the entries on an endpoint alone

`init_endpoint`, `check_receiver` and `has_call`, each in the form of its
statement. The code resolves on its object table and the specification on the
table that the write set would leave; under `SameLive` the two resolutions give
the same answer, and the same error, since a write-back keeps the pool numbers
(`resolve_agrees`). `endpoint_resolved` adds the record that the code reads.
`init_endpoint_code_eq` gives the first entry on every path, also with a buffer that
has no place for the key, which the premises of its statement exclude.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (Kind WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (kindOf refOf tableOf)
open Krepi.Proofs.Objects (props_result_caps)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : WriteSet} {s : State}

/-! ## The resolution of a reference -/

/-- The resolution on the table of the code agrees with that on the table of the
state, by its errors as well. -/
theorem resolve_agrees (ho : B.result (tableOf t) = s.caps.objects) {k : objects.ObjectKind}
    {K : Kind} (hS : SameLive t s K) (hK : kindOf k = K) (r : objects.ObjectRef) :
    ∃ x, objects.table.ObjectTable.resolve t r k = ok x ∧
      Agrees (fun _ _ => True) Objects.errorOf x (s.table.resolve (refOf r) K) := by
  subst hK
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (resolve_spec t r k)
  refine ⟨x, hx, ?_⟩
  have hf : (tableOf t).first = s.table.first :=
    (props_result_caps B _).2.symm.trans (congrArg Krepi.Spec.Objects.ObjectTable.first ho)
  have hl := hS (refOf r)
  cases h1 : (tableOf t).resolve (refOf r) (kindOf k) <;>
    cases h2 : s.table.resolve (refOf r) (kindOf k) <;> rw [h1, h2] at hl <;> rw [h1] at ha
  · cases x with
    | Ok _ => exact ha
    | Err _ => exact Eq.trans ha (LedgerLemmas.resolve_error_eq hf h1 h2)
  · cases hl
  · cases hl
  · cases x with
    | Ok _ => exact True.intro
    | Err _ => exact ha

/-- The resolution of an endpoint: with its slot, the record that the code reads
for the endpoint is that of the state. -/
theorem endpoint_resolved (h : EndpointsRepr I c t ws B s) (hS : SameLive t s .endpoint)
    (r : objects.ObjectRef) :
    ∃ x, objects.table.ObjectTable.resolve t r .Endpoint = ok x ∧ match x with
      | .Ok _ => s.resolveEndpoint (refOf r) = .ok r.slot.val ∧
        endpointVal (endpointFor I c r) = s.endpointAt r.slot.val
      | .Err e => ∃ y, s.resolveEndpoint (refOf r) = .error y ∧ ErrRel (objError e) y := by
  obtain ⟨-, ho, -, -, hs⟩ := endpointsRepr_iff.1 h
  obtain ⟨x, hx, ha⟩ := resolve_agrees (k := .Endpoint) ho hS rfl r
  refine ⟨x, hx, ?_⟩
  unfold State.resolveEndpoint
  cases hr : s.table.resolve (refOf r) .endpoint <;> rw [hr] at ha <;> cases x <;>
    try exact False.elim ha
  · cases ha; exact ⟨_, rfl, errRel_ofObject _⟩
  · exact ⟨congrArg Except.ok (word32_toNat _), (hs.endpointFor (by rw [hr]; rfl)).2⟩

/-! ## The entries -/

/-- `init_endpoint` on every path: the error of the resolution with nothing written, or the new
record of the endpoint, written into the copies whether the buffer took its key or not. -/
theorem init_endpoint_code_eq (ep th : objects.ObjectRef) :
    ipc.init_endpoint c t ws ep th = (do
      let r ← objects.table.ObjectTable.resolve t th .Thread
      match r with
      | .Err e => ok (.Err (objError e), c, t, reborrow t id, ws)
      | .Ok _ => do
        let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Endpoint ep.slot)
        let c' ← ipc.copies.set_endpoint c ⟨ep, th, none, none, none⟩
        ok (.Ok (), c', t, reborrow t id, ws')) := by
  unfold ipc.init_endpoint
  congr 1; funext r
  cases r <;> simp only [resolution_eq, mapResult, branch_ok, branch_err, from_residual_err,
    bind_ok, endpoint_key_eq] <;> rfl

theorem init_endpoint_spec : InitEndpoint := by
  intro hU I c t ws B s endpoint thread result h hS hE hR
  obtain ⟨-, ho, hp, hk, hs⟩ := endpointsRepr_iff.1 h
  obtain ⟨x, hx, ha⟩ := resolve_agrees (k := .Thread) ho hS rfl thread
  have hresult : result = s.initEndpoint (refOf endpoint) (refOf thread) := rfl
  clear_value result
  unfold State.initEndpoint at hresult
  rcases meets_cases (resolveThread_meets ha) with ⟨a, i, hr, hi, -⟩ | ⟨e, y, hr, hi, he⟩
  · rw [hi, exc_ok_bind, exc_pure, show (refOf endpoint).slot.toNat = endpoint.slot.val from
      word32_toNat _] at hresult
    subst hresult
    obtain ⟨h1, h2, h3, -⟩ := endpoint_reads hE
    obtain ⟨ws', B', hst, hg⟩ := stage_step hU ⟨h.buffer_eq, h.buffer_shaped⟩
      (.Slot .Endpoint endpoint.slot) (E endpoint.slot.val) rfl (hR _ rfl)
    obtain ⟨c', hc, r1, r2, hv, hh⟩ := spec_iff.1 (set_endpoint_kept (few_keys hg.buffered)
      ⟨hp, fun i hi => hg.sub _ (hk i hi)⟩ ⟨endpoint, thread, none, none, none⟩
      (Nat.lt_of_lt_of_le h3 hs.le) ((hg.keys _).2 (.inr List.mem_cons_self)))
    refine spec_of_eq (a := (.Ok (), c', t, _, ws')) (by
      simp only [ipc.init_endpoint, hx, bind_ok, resolution_eq, hr, branch_ok, endpoint_key_eq,
        hst, uncurry_apply_pair, hc]
      rfl) ?_
    refine ⟨tableKept_refl t, r1, r2, ⟨B', endpointsRepr_iff.2 ⟨hg.buffered, hg.result.trans ho,
      hh.shaped, hh.key, ?_⟩⟩, fun i hi => by rw [hv]; exact put_ne hi, hg.kept,
      hg.stages ⟨h.buffer_eq, h.buffer_shaped⟩ [] (Nat.le_refl 0) fun k => by simp⟩
    rw [hv]
    exact hs.set h1 h2 rfl
  · rw [hi, exc_error_bind] at hresult
    subst hresult
    refine spec_of_eq (a := (.Err e, c, t, _, ws)) (by
      simp only [ipc.init_endpoint, hx, bind_ok, resolution_eq, hr, branch_err,
        from_residual_err]
      rfl) ?_
    exact ⟨tableKept_refl t, rfl, rfl, he, rfl, rfl⟩

theorem check_receiver_spec : CheckReceiver := by
  intro _ I c t ws B s endpoint thread h hS
  obtain ⟨x, hx, ha⟩ := endpoint_resolved h hS endpoint
  refine spec_of_eq (by rw [ipc.check_receiver, hx, bind_ok, endpoint_of_eq h.shaped, bind_ok,
    receiver_eq]) ?_
  unfold State.checkReceiver
  rcases x with _ | e
  · obtain ⟨hr, hv⟩ := ha
    rw [hr, exc_ok_bind, ← hv]
    by_cases hb : refOf (endpointFor I c endpoint).bound = refOf thread <;>
      simp [endpointVal, hb, ErrRel, exc_pure, exc_throw]
  · obtain ⟨y, hr, he⟩ := ha
    rw [hr, exc_error_bind]; exact he

theorem has_call_spec : HasCall := by
  intro _ I c t ws B s endpoint h hS
  obtain ⟨x, hx, ha⟩ := endpoint_resolved h hS endpoint
  refine spec_of_eq (by rw [ipc.has_call, hx, bind_ok, endpoint_of_eq h.shaped, bind_ok,
    holds_call_eq]) ?_
  unfold State.hasCall
  rcases x with _ | e
  · obtain ⟨hr, hv⟩ := ha
    rw [hr, exc_ok_bind, ← hv]
    exact (Option.isSome_map ..).symm
  · obtain ⟨y, hr, he⟩ := ha
    rw [hr, exc_error_bind]; exact he

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
