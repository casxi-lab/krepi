module

public import Krepi.Proofs.Vm.AcknowledgeLemmas
public import Krepi.Proofs.Vm.CommitLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the entries on the composed layer of the objects component

- `commit_projects`: a commit is one charge;
- `acknowledge_projects`: the acknowledgement of a zero plan is one credit and returns its frame to
  the pool, and that of a map or of an unmap changes neither the layer nor the free frames;
- `other_projects`: the other six entries do not change the layer, on any state;
- `entry_kernel`: so the layer after any call is the same or that of one more step.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.ProjectLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (CountedItem Kernel ObjectRef)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CommitLemmas
open Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.ReturnLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.SlotLemmas

variable {s s' : State} {p : ObjectRef}

/-- A commit charges its pages in one step, and takes as many frames. -/
theorem commit_projects (h : s.Holds) {a n : UInt64} {step : Step}
    (e : s.commit p a n false = .ok (s', step)) :
    1 ≤ n.toNat ∧ s'.pool.stack.length + n.toNat = s.pool.stack.length ∧
      s.kernel.apply (.count p .committedPages n .charge false) = some (.ok s'.kernel) := by
  obtain ⟨c1, i, hi, -⟩ := commit_iff.1 e
  obtain ⟨rfl, ho, -⟩ := resolve_ok h hi
  obtain ⟨-, r, top, kernel, k, hk, rfl, -⟩ := commit_ok h e
  refine ⟨(checkRange_ok.1 c1).2.1, ?_, (apply_count h ho ..).trans (congrArg some hk)⟩
  change (s.pool.takeCommitted p.slot.toNat n.toNat).stack.length + _ = _
  rw [takeCommitted_eq k.free]
  have := k.free
  simp only [List.length_drop]
  omega

/-- The step of an acknowledgement: one credit for a zero plan, whose frame goes to the top of the
stack, and otherwise none. -/
theorem acknowledge_projects (h : s.Holds) {step : Step} (e : s.acknowledge p = .ok (s', step)) :
    match (s.spaceAt p.slot.toNat).head.cursor.map Cursor.plan with
    | some (.zero frame) =>
      s'.pool.stack = frame :: s.pool.stack ∧ ∃ k, ⟨frame, k⟩ ∈ s.pool.chainAt p.slot.toNat ∧
        s.kernel.apply (.count p k.item 1 .credit false) = some (.ok s'.kernel)
    | none | some (.map ..) | some (.unmap _) =>
      s'.pool.stack = s.pool.stack ∧ s'.kernel = s.kernel := by
  obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
  obtain ⟨rfl, ho, -⟩ := resolve_ok h hi
  have done : ∀ {t : State} {u : Step}, s.acknowledge p = .ok (t, u) → s' = t := fun q =>
    (Prod.mk.inj (Except.ok.inj (e.symm.trans q))).1
  rw [hc]
  match cu, hc with
  | .commit w, hc =>
    by_cases hlt : w.page + 1 < w.stop
    · obtain ⟨g, -, -, q⟩ := acknowledge_commit_next h hi hc hlt
      exact done q ▸ ⟨rfl, rfl⟩
    · exact done (acknowledge_commit_last hi hc (Nat.not_lt.mp hlt)) ▸ ⟨rfl, rfl⟩
  | .decommit w false, hc => exact done (acknowledge_decommit_unmap hi hc) ▸ ⟨rfl, rfl⟩
  | .mprotect w k false, hc => exact done (acknowledge_mprotect_unmap hi hc) ▸ ⟨rfl, rfl⟩
  | .release w false, hc => exact done (acknowledge_release_unmap hi hc) ▸ ⟨rfl, rfl⟩
  | .mprotect w k true, hc => exact done (acknowledge_mprotect_map h hi hc) ▸ ⟨rfl, rfl⟩
  | .decommit w true, hc =>
    obtain ⟨hf, kernel, hk, q⟩ := acknowledge_decommit_zero h hi hc
    exact done q ▸ ⟨rfl, .committed, hf, (apply_count h ho ..).trans (congrArg some hk)⟩
  | .release w true, hc =>
    obtain ⟨hf, kernel, hk, r, -, -, -, -, q⟩ := acknowledge_release_zero h hi hc
    split at q <;>
      exact done q ▸ ⟨rfl, .committed, hf, (apply_count h ho ..).trans (congrArg some hk)⟩
  | .revoke f left, hc =>
    obtain ⟨k, rest, hch, kernel, hk, q⟩ := acknowledge_revoke h hi hc
    exact done q ▸ ⟨rfl, k, hch ▸ List.mem_cons_self,
      (apply_count h ho ..).trans (congrArg some hk)⟩

/-- Six entries leave the layer as it was. -/
theorem other_projects {c : Call}
    (hc : c.entry ∈ [EntryPoint.take, .reserve, .decommit, .mprotect, .release, .revokeStep])
    (e : s.call c = .ok s') : s'.kernel = s.kernel := by
  cases c with
  | commit => simp [Call.entry] at hc
  | acknowledge => simp [Call.entry] at hc
  | take p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨i, -, f, rest, -, e⟩ := take_iff.1 e
    cases e; rfl
  | reserve p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, i, -, -, start, -, -, -, e⟩ := reserve_iff.1 e
    cases e; rfl
  | decommit p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, i, -, r, -, -, -, -, w, -, -, e⟩ := decommit_iff.1 e
    cases e; rfl
  | mprotect p a n m =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, -, i, -, r, -, -, -, -, -, ⟨-, e⟩ | ⟨-, w, -, e⟩⟩ := mprotect_iff.1 e <;>
      cases e <;> rfl
  | release p a =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, i, -, r, -, -, -, ⟨-, e⟩ | ⟨w, -, e⟩⟩ := release_iff.1 e <;> cases e <;> rfl
  | revokeStep p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨i, -, -, ⟨-, e⟩ | ⟨h, rest, -, e⟩⟩ := revokeStep_iff.1 e <;> cases e <;> rfl

/-- The layer after a call is that before it, or that of one more step. -/
theorem entry_kernel (h : s.Holds) {c : Call} (e : s.call c = .ok s') :
    s'.kernel = s.kernel ∨ ∃ a, s.kernel.apply a = some (.ok s'.kernel) := by
  cases c with
  | commit p a n =>
    obtain ⟨step, e⟩ := map_fst_ok.1 e
    exact .inr ⟨_, (commit_projects h e).2.2⟩
  | acknowledge p =>
    obtain ⟨step, e⟩ := map_fst_ok.1 e
    have := acknowledge_projects h e
    split at this
    · obtain ⟨-, k, -, hk⟩ := this
      exact .inr ⟨_, hk⟩
    all_goals exact .inl this.2
  | take | reserve | decommit | mprotect | release | revokeStep =>
    exact .inl (other_projects (by simp [Call.entry]) e)

end Krepi.Proofs.Vm.ProjectLemmas
