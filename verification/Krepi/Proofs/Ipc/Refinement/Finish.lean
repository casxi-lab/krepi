module

public import Krepi.Statements.Ipc.Finish
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.DiscardLemmas
import Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas
import Krepi.Proofs.Ipc.Refinement.TransactEndLemmas

/-!
# IPC: the end of a write set

One theorem for the statement of `Krepi.Statements.Ipc.Finish`, whose type is
exactly that statement.

The theorem covers the three ends of a write set: it did not pass and is
discarded; it passed and is written back; and it passed, but the commit fails at
the armed point, and it is discarded. No proof module imports this one. Mathlib
is imported so that the gate counts its heartbeats.
-/

namespace Krepi.Proofs.Ipc.Refinement.Finish

open Aeneas Aeneas.Std Result
open Krepi.Statements.Ipc
open Krepi.Proofs.Objects.Refinement (spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.DiscardLemmas Krepi.Proofs.Ipc.Refinement.EntryLemmas
open Krepi.Proofs.Ipc.Refinement.FromWaitsLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEndLemmas

/-- Proves `Finish`. Feature: `krepi.kernel.ipc`. -/
public theorem finish : Finish := by
  intro hU hA I c w wc T q l t ws B s₀ s audit contexts bounds codes passed point hS hC hw hW
    hN hF hb
  have h : (⟨I, c, w, wc, T, q, l, t, ws, audit, contexts⟩ : CodeState).Stands B s :=
    ⟨(stateRepr_parts.1 hS).1, (stateRepr_parts.1 hS).2, hC⟩
  obtain ⟨hd, hf⟩ := dropped_rests h hw
  obtain ⟨d1, d2, d3⟩ := restsAt_iff.1 hd
  unfold KrepiGen.Ipc.ipc.transaction.IpcCopies.finish
  cases passed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, transaction_discard_eq, bind_ok,
      uncurry_apply_pair, Bool.false_and]
    exact spec_of_eq rfl ⟨fun _ => rfl, d3, rfl, ⟨d1, d2⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, hf⟩
  | true =>
    cases hp : point.armed with
    | true =>
      obtain ⟨b, he, hi⟩ := write_back_armed_eq bounds codes
        ⟨I, c, w, wc, T, q, l, t, ws, audit, contexts⟩ hp
      simp only [↓reduceIte, he, transaction_discard_eq, bind_ok, uncurry_apply_pair,
        Bool.not_true, Bool.and_false, Bool.false_eq_true]
      exact spec_of_eq rfl
        ⟨inPlace_wrap hi, d3, rfl, ⟨d1, d2⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, hf⟩
    | false =>
      obtain ⟨z, b, he, hi, hz, hc⟩ :=
        write_back_kept codes hU (completionWriteReturns_of hA) hb hp h hW hN hF
      obtain ⟨z1, z2, z3⟩ := restsAt_iff.1 hz
      simp only [↓reduceIte, he, bind_ok, uncurry_apply_pair, Bool.not_false, Bool.and_true]
      exact spec_of_eq rfl ⟨inPlace_wrap hi, z3, rfl, ⟨z1, z2⟩, hc⟩

end Krepi.Proofs.Ipc.Refinement.Finish
