module

public import Krepi.Statements.Waits.Premises
public import Krepi.Proofs.Waits.Refinement.ShowsLemmas
public import Krepi.Proofs.Waits.Refinement.RecordsLemmas
public import Krepi.Proofs.Waits.Refinement.ObjectsLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the reference that an entry resolves

An entry resolves its reference on the object table of the code, and the specification on the
table that the write set would leave. Under `SameLive` both give the object of the slot, which is
present (`Present`), or both refuse, and then with the same error, since a write-back keeps the
numbers of the pools. `resolved` is this for a kind of any pool and `resolved_thread` for the
thread of an entry; `present_of_runs` is the thread of a system call, which no entry resolves.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Objects (Kind ObjectError ObjectRef ObjectTable Pool WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf tableOf)
open Krepi.Proofs.Objects (props_result_caps)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_toNat)
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

/-- The table that an entry gives back: `t` with the slices that its caller has written into. -/
def putBack (t x : objects.ObjectTable) : objects.ObjectTable :=
  { x with
    capacities := t.capacities, first := t.first, directory := t.directory,
    counts := t.counts, kernel := t.kernel }

/-- A resolution fails with one of two errors, chosen by the numbers of the pools alone. -/
theorem resolve_error {a : ObjectTable} {r : ObjectRef} {k : Kind} {x : ObjectError}
    (h : a.resolve r k = .error x) :
    x = if k.pool?.any fun p => a.first.toNat + p.offset = r.pool.toNat then .staleReference
      else .wrongPool := by
  unfold ObjectTable.resolve ObjectTable.numberNat at h
  split at h
  · next hk => cases h; rw [hk]; rfl
  next p hk =>
  rw [hk, Option.any_some]
  split at h
  · next hp => cases h; simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
  next hp =>
  rw [ite_eq_left (by simpa using hp)]
  split at h <;> (try split at h) <;> cases h <;> rfl

theorem refusal_eq {e : objects.ObjectError} {c : Prop} [Decidable c]
    (h : Objects.errorOf e = if c then .staleReference else .wrongPool) :
    errorOf (refusal e) = .ofObject (if c then .staleReference else .wrongPool) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢ <;> cases e <;>
    first | rfl | exact absurd h (by decide)

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-- The code and the specification resolve a reference alike: both refuse it, with one error, or
the object is present in its slot. -/
theorem resolved (h : StateRepr w wc t ws B s) {k : objects.ObjectKind} {p : Pool}
    (hk : (kindOf k).pool? = some p) (hL : SameLive t s (kindOf k)) (r : objects.ObjectRef) :
    (∃ e y, objects.table.ObjectTable.resolve t r k = ok (.Err e) ∧
      s.table.resolve (refOf r) (kindOf k) = .error y ∧ errorOf (refusal e) = .ofObject y) ∨
    ∃ x y, objects.table.ObjectTable.resolve t r k = ok (.Ok x) ∧
      s.table.resolve (refOf r) (kindOf k) = .ok y ∧ Present s.table p r.slot.val r := by
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (resolve_spec t r k)
  have hf : (tableOf t).first = s.table.first :=
    (props_result_caps B _).2.symm.trans (congrArg ObjectTable.first h.objects_eq)
  have hl := hL (refOf r)
  cases h1 : (tableOf t).resolve (refOf r) (kindOf k) <;>
    cases h2 : s.table.resolve (refOf r) (kindOf k) <;> rw [h1, h2] at hl <;> rw [h1] at ha <;>
    cases x
  case error.error.Err y z e =>
    have h3 := resolve_error h1
    rw [hf] at h3
    exact .inl ⟨e, z, hx, rfl, by
      rw [resolve_error h2]; exact refusal_eq (Eq.trans ha h3)⟩
  case ok.ok.Ok y z x => exact .inr ⟨x, z, hx, rfl, present_of_isOk hk (by rw [h2]; rfl)⟩
  all_goals first | exact ha.elim | cases hl

/-- The thread of an entry. -/
theorem resolved_thread (h : StateRepr w wc t ws B s) (hL : SameLive t s .thread)
    (r : objects.ObjectRef) :
    (∃ e, objects.table.ObjectTable.resolve t r .Thread = ok (.Err e) ∧
      s.resolveThread (refOf r) = .error (errorOf (refusal e))) ∨
    ∃ x, objects.table.ObjectTable.resolve t r .Thread = ok (.Ok x) ∧
      s.resolveThread (refOf r) = .ok r.slot.val ∧ Present s.table .thread r.slot.val r := by
  unfold State.resolveThread
  rcases resolved h (k := .Thread) rfl hL r with ⟨e, y, hx, hy, he⟩ | ⟨x, y, hx, hy, hp⟩
  · exact .inl ⟨e, hx, by
      simp only [show s.table.resolve (refOf r) .thread = _ from hy, he]⟩
  · exact .inr ⟨x, hx, by
      simp only [show s.table.resolve (refOf r) .thread = _ from hy, refOf_slot_toNat], hp⟩

/-- The running thread that calls an entry is present. -/
theorem present_of_runs {p : waits.Party} (h : s.PartyRuns (partyOf p)) :
    Present s.table .thread p.thread.slot.val p.thread := by
  have hl := h.1
  unfold State.resolveThread at hl
  refine present_of_isOk (k := .thread) rfl ?_
  cases hr : s.table.resolve (refOf p.thread) .thread with
  | ok _ => rfl
  | error _ => rw [show s.table.resolve (partyOf p).thread .thread = _ from hr] at hl; cases hl

end Krepi.Proofs.Waits.Refinement.EntryLemmas
