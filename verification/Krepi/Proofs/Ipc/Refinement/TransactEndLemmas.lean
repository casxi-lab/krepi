module

public import Krepi.Proofs.Ipc.Refinement.WriteBackLemmas
public import Krepi.Statements.Ipc.Finish
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the write-back at the end of a transaction

`write_back` as an equation on each of its two paths: at an unarmed point the code is
at rest for the state that it stood for (`write_back_kept`), and at an armed one the
buffer alone is emptied (`write_back_armed_eq`). Beside them the words of the
statement of the end of a write set: the code of an outcome, the saved contexts, the
object table in place, and the relations of a code at rest (`restsAt_iff`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (InPlace)
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Ipc.Refinement.EntryLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.TransactEndLemmas

variable {bounds : context.Bounds} {codes : ipc.Codes} {point : objects.FaultPoint}

theorem codeOf_eq_codeFor (codes : ipc.Codes) (o : waits.Outcome) :
    codeOf codes o = codeFor codes o := by
  rcases o with _ | _ | _ | (_ | _) | _ | _ <;> rfl

theorem contextsWritten_of_results {o : Option waits.Completion} {y y' : Slice context.Context}
    (h : ResultsWritten bounds codes o y y') : ContextsWritten bounds codes o y y' := by
  refine ⟨h.length, fun j x hx => ?_⟩
  cases o with
  | none => exact (h.other j nofun).trans hx
  | some d =>
    by_cases hj : d.thread.slot.val = j
    · subst hj
      obtain ⟨x', hw, hy⟩ := h.own d x rfl hx
      exact (ite_eq_left rfl).mpr ⟨x', codeOf_eq_codeFor codes d.outcome ▸ hw, hy⟩
    · exact (ite_eq_right hj).mpr ((h.other j fun d' e => by cases e; exact hj).trans hx)

/-- The borrow that a function adds around one that it calls. -/
theorem inPlace_wrap {t : objects.ObjectTable} {b : objects.ObjectTable → objects.ObjectTable}
    (h : InPlace t b) : InPlace t fun x =>
      { b x with
        capacities := t.capacities, first := t.first, directory := t.directory,
        counts := t.counts, kernel := t.kernel } :=
  fun x => by simp only [h x]

/-- A code at rest in the words of the statements. -/
theorem restsAt_iff {x : CodeState} {s : State} : x.RestsAt s ↔
    StateRepr x.I x.c x.w x.wc x.q x.l x.t x.ws .empty s ∧
      Caps.StateRepr x.T x.t x.ws .empty s.caps ∧ AtRest x.c x.wc x.T x.q x.l x.ws :=
  ⟨fun h => ⟨stateRepr_parts.2 ⟨h.parts, h.party⟩, h.caps, h.rest⟩, fun ⟨h, hc, hr⟩ =>
    ⟨⟨(stateRepr_parts.1 h).1, (stateRepr_parts.1 h).2, hc⟩, hr⟩⟩

/-- At an unarmed point the write-back succeeds, and the code rests at its state. -/
theorem write_back_kept (codes : ipc.Codes) (hU : Usize64) (hA : CompletionWriteReturns)
    (hd : BoundsWellFormed bounds) (hp : point.armed = false) {x : CodeState} {B : WriteSet}
    {s : State} (h : x.Stands B s) (hW : s.caps.WellFormed) (hC : s.caps.Counted)
    (hF : s.caps.objects.WellFormed) :
    ∃ (z : CodeState) (b : objects.ObjectTable → objects.ObjectTable),
      ipc.transaction.write_back x.I x.c x.w x.wc x.T x.q x.l x.t x.ws x.a x.y bounds codes
          point =
        ok (.Ok (), z.I, z.c, z.w, z.wc, z.T, z.q, z.l, z.t, b, z.ws, z.a, z.y) ∧
      InPlace x.t b ∧ z.RestsAt s ∧ ContextsWritten bounds codes x.wc.completion x.y z.y := by
  obtain ⟨⟨_, I', c', w', wc', T', q', l', t', b, ws', a', y'⟩, he, rfl, hb, hx, hc, hy⟩ :=
    spec_iff.1 (write_back_spec (codes := codes) x hU hA hd h.parts.buffered
      (by rw [WriteSet.Fits, h.parts.objects]; exact hF) hp)
  exact ⟨⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩, b, he, hb,
    hx ▸ restsAt_after h hc hF hW hC, contextsWritten_of_results hy⟩

/-- At an armed point it fails with the injected fault and empties the buffer alone. -/
theorem write_back_armed_eq (bounds : context.Bounds) (codes : ipc.Codes) (x : CodeState)
    (hp : point.armed = true) : ∃ b : objects.ObjectTable → objects.ObjectTable,
      ipc.transaction.write_back x.I x.c x.w x.wc x.T x.q x.l x.t x.ws x.a x.y bounds codes
          point =
        ok (.Err (.Object .InjectedFault), x.I, x.c, x.w, x.wc, x.T, x.q, x.l, x.t, b,
          { x.ws with len := 0#usize }, x.a, x.y) ∧ InPlace x.t b := by
  obtain ⟨⟨_, I', c', w', wc', T', q', l', t', b, ws', a', y'⟩, he, rfl, hb, hx⟩ :=
    spec_iff.1 (write_back_armed (bounds := bounds) (codes := codes) x hp)
  cases hx
  exact ⟨b, he, hb⟩

end Krepi.Proofs.Ipc.Refinement.TransactEndLemmas
