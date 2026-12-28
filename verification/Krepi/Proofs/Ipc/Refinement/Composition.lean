module

public import Krepi.Statements.Ipc.Composition
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.BudgetsLemmas
import Krepi.Proofs.Ipc.Refinement.DiscardLemmas
import Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas
import Krepi.Proofs.Ipc.Refinement.OutcomeLemmas
import Krepi.Proofs.Ipc.Refinement.RevokedLemmas
import Krepi.Proofs.Ipc.Refinement.TransactEndLemmas
import Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas

/-!
# IPC: what a transaction keeps

One theorem for each statement of `Krepi.Statements.Ipc.Composition`, whose
type is exactly that statement, in the order of that module.

Each proof goes along the code of a transaction: the entry (`enter_spec`),
then `finish`, which writes the copies back (`write_back_kept`), or discards
them after an entry that fails, for a composer that abandons the result or at
an armed point (`transaction_discard_eq`, `write_back_armed_eq`). In each case
`Closed` says what the values and the state are then, and one lemma draws the
conclusion of the statement from it: `lending_of_closed` of `BudgetsLemmas`,
`one_of_closed` of `OutcomeLemmas` and `rev_of_closed` of `RevokedLemmas`. The
three proofs unfold `finish` themselves, so that each depends on its code.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Refinement.Composition

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.BudgetsLemmas Krepi.Proofs.Ipc.Refinement.DiscardLemmas
open Krepi.Proofs.Ipc.Refinement.EntryLemmas Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas
open Krepi.Proofs.Ipc.Refinement.OutcomeLemmas Krepi.Proofs.Ipc.Refinement.RevokedLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEndLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas

private theorem counted_of_sound {own : Homes} {s : State} (h : s.Sound own) :
    s.caps.Counted :=
  h.2.1.1.2.2.2.2.2.2.2.1

/-- Proves `LendingKeepsBudgets`. Feature: `krepi.kernel.ipc`. -/
public theorem lendingKeepsBudgets : LendingKeepsBudgets := by
  intro hU hB hD hC hS hW hL hE hQ own o env keep point x s hR hG
  obtain ⟨⟨a, y⟩, he, hE⟩ := spec_iff.1 (enter_spec hU hB hD hC hS hW hL hE hQ hR hG)
  replace hE : Entered own o env x s a y := hE
  unfold transact ipc.transaction.IpcCopies.finish
  simp only [he, bind_ok, uncurry_apply_pair]
  have hs := hR.2.2.2
  cases hk : a.passed && keep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, transaction_discard_eq, bind_ok,
      uncurry_apply_pair, Bool.false_and]
    exact spec_of_eq rfl (lending_of_closed hR hG (closed_dropped hE (left_sound hs) (.inl hk)))
  | true =>
    obtain ⟨ha, hkp⟩ := (Bool.and_eq_true _ _).mp hk
    rcases Bool.eq_false_or_eq_true point.armed with hp | hp
    · obtain ⟨b, hw, -⟩ := write_back_armed_eq env.bounds env.codes (code y) hp
      simp only [↓reduceIte, hw, transaction_discard_eq, bind_ok, uncurry_apply_pair,
        Bool.and_false]
      exact spec_of_eq rfl (lending_of_closed hR hG (closed_dropped hE (left_sound hs) (.inr hp)))
    · obtain ⟨next, B, hn, hst⟩ := hE.stands ha
      have hs := next_sound hs hG hn
      obtain ⟨z, b, hw, -, hz, hc⟩ :=
        write_back_kept env.codes hU (completionWriteReturns_of hW) hG.1 hp hst hs.1.2.1
          (counted_of_sound hs) hs.1.2.2.1
      simp only [↓reduceIte, hw, bind_ok, uncurry_apply_pair, Bool.and_true]
      exact spec_of_eq rfl (lending_of_closed hR hG (closed_kept hE hkp hp hz hn hs hc))

/-- Proves `OneOutcome`. Feature: `krepi.kernel.ipc`. -/
public theorem oneOutcome : OneOutcome := by
  intro hU hB hD hC hS hW hL hE hQ own o env keep point x s hR hG
  obtain ⟨⟨a, y⟩, he, hE⟩ := spec_iff.1 (enter_spec hU hB hD hC hS hW hL hE hQ hR hG)
  replace hE : Entered own o env x s a y := hE
  unfold transact ipc.transaction.IpcCopies.finish
  simp only [he, bind_ok, uncurry_apply_pair]
  have hs := hR.2.2.2
  cases hk : a.passed && keep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, transaction_discard_eq, bind_ok,
      uncurry_apply_pair, Bool.false_and]
    exact spec_of_eq rfl (one_of_closed hR hG (closed_dropped hE (left_sound hs) (.inl hk)))
  | true =>
    obtain ⟨ha, hkp⟩ := (Bool.and_eq_true _ _).mp hk
    rcases Bool.eq_false_or_eq_true point.armed with hp | hp
    · obtain ⟨b, hw, -⟩ := write_back_armed_eq env.bounds env.codes (code y) hp
      simp only [↓reduceIte, hw, transaction_discard_eq, bind_ok, uncurry_apply_pair,
        Bool.and_false]
      exact spec_of_eq rfl (one_of_closed hR hG (closed_dropped hE (left_sound hs) (.inr hp)))
    · obtain ⟨next, B, hn, hst⟩ := hE.stands ha
      have hs := next_sound hs hG hn
      obtain ⟨z, b, hw, -, hz, hc⟩ :=
        write_back_kept env.codes hU (completionWriteReturns_of hW) hG.1 hp hst hs.1.2.1
          (counted_of_sound hs) hs.1.2.2.1
      simp only [↓reduceIte, hw, bind_ok, uncurry_apply_pair, Bool.and_true]
      exact spec_of_eq rfl (one_of_closed hR hG (closed_kept hE hkp hp hz hn hs hc))

/-- Proves `RevocationSettles`. Feature: `krepi.kernel.ipc`. -/
public theorem revocationSettles : RevocationSettles := by
  intro hU hB hD hC hS hW hL hE hQ own o env keep point x s r hR hG hM
  obtain ⟨⟨a, y⟩, he, hE⟩ := spec_iff.1 (enter_spec hU hB hD hC hS hW hL hE hQ hR hG)
  replace hE : Entered own o env x s a y := hE
  unfold transact ipc.transaction.IpcCopies.finish
  simp only [he, bind_ok, uncurry_apply_pair]
  have hs := hR.2.2.2
  cases hk : a.passed && keep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, transaction_discard_eq, bind_ok,
      uncurry_apply_pair, Bool.false_and]
    exact spec_of_eq rfl (rev_of_closed hR hG hM (closed_dropped hE (left_sound hs) (.inl hk)))
  | true =>
    obtain ⟨ha, hkp⟩ := (Bool.and_eq_true _ _).mp hk
    rcases Bool.eq_false_or_eq_true point.armed with hp | hp
    · obtain ⟨b, hw, -⟩ := write_back_armed_eq env.bounds env.codes (code y) hp
      simp only [↓reduceIte, hw, transaction_discard_eq, bind_ok, uncurry_apply_pair,
        Bool.and_false]
      exact spec_of_eq rfl (rev_of_closed hR hG hM (closed_dropped hE (left_sound hs) (.inr hp)))
    · obtain ⟨next, B, hn, hst⟩ := hE.stands ha
      have hs := next_sound hs hG hn
      obtain ⟨z, b, hw, -, hz, hc⟩ :=
        write_back_kept env.codes hU (completionWriteReturns_of hW) hG.1 hp hst hs.1.2.1
          (counted_of_sound hs) hs.1.2.2.1
      simp only [↓reduceIte, hw, bind_ok, uncurry_apply_pair, Bool.and_true]
      exact spec_of_eq rfl (rev_of_closed hR hG hM (closed_kept hE hkp hp hz hn hs hc))

end Krepi.Proofs.Ipc.Refinement.Composition
