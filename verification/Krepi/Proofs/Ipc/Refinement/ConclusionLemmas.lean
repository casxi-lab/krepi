module

public import Krepi.Proofs.Ipc.Refinement.RelationLemmas
public import Krepi.Statements.Ipc.Assumptions
import Krepi.Proofs.Ipc.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: what stays

The conclusions of the entries on what the relation does not read:

- `RecordsKept` and `RunKept` are `Moved` at every slot (`moved_iff`), which the
  views at the end of an entry give, with `Moved.same` where a slot kept its records;
- `TableKept` of the backward functions that the translation gives an entry:
  `tableKept_refl` where no function called took the table, `tableKept_wrap` for
  the borrow that the entry adds, `tableKept_comp` for two calls.
-/

@[expose] public section

open Aeneas
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Statements.Ipc

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

/-! ## Records -/

/-- Two waits differ at most in their links in the deadline table. -/
theorem bare_wait_iff {x y : waits.WaitRecord} :
    (bare x).wait = (bare y).wait ↔ ∃ links, x.wait = { y.wait with deadlines := links } :=
  ⟨fun h => ⟨x.wait.deadlines,
      congrArg (fun v : waits.Wait => { v with deadlines := x.wait.deadlines }) h⟩,
    fun ⟨_, h⟩ => by simp only [bare, h]⟩

variable {I I' : ipc.Ipc} {c c' : ipc.IpcCopies} {w w' : waits.Waits}
  {wc wc' : waits.WaitCopies} {q q' : scheduler.RunQueues} {s s' : State}

theorem moved_iff : (∀ i, Moved (rawEndpoint I c) (rawEndpoint I' c') (viewOf I c w wc q)
      (viewOf I' c' w' wc' q') s s' i) ↔
    RecordsKept I I' c c' w w' wc wc' s s' ∧ RunKept q q' s s' := by
  constructor
  · intro h
    exact ⟨fun i => ⟨(h i).endpoint, (h i).reply, (h i).wait.imp_left bare_wait_iff.1,
      (h i).kind⟩, fun i hi => Prod.mk.inj ((h i).run hi)⟩
  · rintro ⟨h, hr⟩ i
    obtain ⟨he, hp, hw, hk⟩ := h i
    exact ⟨he, hp, hw.imp_left bare_wait_iff.2, hk,
      fun hi => Prod.ext (hr i hi).1 (hr i hi).2⟩

/-- A slot that keeps its records but for the links of its wait in a queue. -/
theorem Moved.same {F F' : Nat → ipc.Endpoint} {V V' : View} {i : Nat} (he : F' i = F i)
    (hr : V'.reply i = V.reply i) (hw : (V'.wait i).wait = (V.wait i).wait)
    (hz : V'.run i = V.run i) : Moved F F' V V' s s' i :=
  ⟨.inl he, .inl hr, .inl hw, fun _ => by rw [hw], fun _ => hz⟩

/-! ## The object table -/

variable {t t₁ t₂ : objects.ObjectTable} {b₁ b₂ : objects.ObjectTable → objects.ObjectTable}

theorem tableKept_refl (t : objects.ObjectTable) : TableKept t t fun x =>
    { x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } :=
  ⟨rfl, fun _ => rfl⟩

/-- The borrow that a function adds around one that it calls. -/
theorem tableKept_wrap (h : TableKept t t₁ b₁) : TableKept t t₁ fun x =>
    { b₁ x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } :=
  ⟨h.1, fun x => by simp only [h.2 x]⟩

theorem tableKept_comp (h : TableKept t t₁ b₁) (h' : TableKept t₁ t₂ b₂) :
    TableKept t t₂ fun x => b₁ (b₂ x) :=
  ⟨h'.1.trans h.1, ObjectsLemmas.inPlace_comp h.2 h'.2⟩

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
