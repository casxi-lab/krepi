module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
public import Krepi.Proofs.Capabilities.TeardownLemmas
public import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas

/-!
# Capabilities: the transactions of the write entries in the composed layer

A transaction that succeeds checks that its processes are live, runs its entry
on the state of the composed layer and takes the state after it
(`run_ok`). Its entry keeps the state well-formed, every functional invariant
and the capacities of the object table, so the composed state after it is
well-formed and holds its invariants (`after_keeps`, `entry_keeps`); with the
steps of the objects layer, every transition keeps them (`apply_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.ComposedEntryLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities.TeardownLemmas (Removes)

/-- The liveness checks of a transaction that pass give each process live. -/
theorem forM_alive {c : Composed} : ∀ {procs : List ObjectRef},
    (procs.forM fun p => match c.kernel.table.resolve p .process with
      | .ok _ => pure ()
      | .error e => throw (CapabilityError.ofObject e) : Except CapabilityError Unit) = .ok () →
    ∀ p ∈ procs, c.state.alive p
  | [], _ => by simp
  | p :: ps, h => by
    simp only [List.forM, cap_bind_ok] at h
    obtain ⟨_, hu, h⟩ := h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · split at hu
      · exact ⟨_, by assumption⟩
      · cases hu
    · exact forM_alive h q hq

/-- A transaction that succeeds: its processes live, its entry succeeds on the state, and the
state after it. -/
theorem run_ok {c c' : Composed} {procs : List ObjectRef} {f : State → Except CapabilityError State}
    (h : c.run procs f = .ok c') :
    (∀ p ∈ procs, c.state.alive p) ∧ ∃ s', f c.state = .ok s' ∧ c' = c.after s' := by
  unfold Composed.run at h
  rw [cap_bind_ok] at h; obtain ⟨_, hu, h⟩ := h
  rw [cap_bind_ok] at h; obtain ⟨s', hs, h⟩ := h
  exact ⟨forM_alive hu, s', hs, (cap_pure_ok.1 h).symm⟩

/-- The composed state after an entry that keeps the invariants and the capacities. -/
theorem after_keeps {c : Composed} {s' : State} (hw : c.WellFormed) (hh : c.Holds)
    (hw' : s'.WellFormed) (hh' : s'.Holds) (hc : s'.objects.caps = c.state.objects.caps) :
    (c.after s').WellFormed ∧ (c.after s').Holds := by
  have hl : c.kernel.held.length = s'.tables.length := by
    rw [hw.2, hw'.2.1]; simp only [Krepi.Spec.Objects.ObjectTable.capacity, hc]; rfl
  refine ⟨⟨hw', ?_⟩, hh', fun p hp => ?_⟩
  · simp only [Composed.after, List.length_mapIdx, hl]; exact hw'.2.1
  · have hp' : p < c.kernel.held.length := hl ▸ hp
    have h0 := hh.2 p (show p < c.state.tables.length by rw [hw.1.2.1]; exact hw.2 ▸ hp')
    simp only [Krepi.Spec.Objects.Kernel.heldAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hp'] at h0
    show s'.filledIn p ≤ ((c.after s').kernel.heldAt p).capabilitySlots
    simp only [Composed.after, Krepi.Spec.Objects.Kernel.heldAt, List.getD_eq_getElem?_getD,
      List.getElem?_mapIdx, List.getElem?_eq_getElem hp', Option.map_some, Option.getD_some]
    simp only [Option.getD_some] at h0
    omega

/-- A deletion keeps the capacities. -/
theorem remove_caps {s s' : State} {p i : Nat} (h : s.remove p i = .ok s') :
    s'.objects.caps = s.objects.caps := by
  rcases RemoveHoldsLemmas.remove_cases h with ⟨rfl, -⟩ | ⟨_, -, hf, _, h3, hd⟩
  · rfl
  · exact (RemoveHoldsLemmas.remove_tables hf h3 hd).2.1

theorem removes_caps {s s' : State} (h : Removes s s') : s'.objects.caps = s.objects.caps := by
  induction h with
  | refl => rfl
  | remove p i h _ ih => exact ih.trans (remove_caps h)
  | clear r _ ih => exact ih.trans (by rw [update_objects])

theorem deletes_caps {s s' : State} (h : CommitLemmas.Deletes s s') :
    s'.objects.caps = s.objects.caps := by
  rcases h with ⟨h, -⟩ | ⟨_, _, _, -, ht, -, -, -, hr⟩
  · rw [h]
  · rw [remove_caps hr, ht]

theorem charge_caps {s s' : State} {p : Nat} (h : ∃ sl r',
    s.objects.slot? .process p = some sl ∧ sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process p { sl with record := r' }) :
    s'.objects.caps = s.objects.caps := by
  obtain ⟨_, _, -, -, h⟩ := h; rw [h, Krepi.Proofs.Objects.setSlot_caps]

theorem map_ok {α β : Type} {x : Except CapabilityError (α × β)} {a : α}
    (h : x.map (·.1) = .ok a) : ∃ b, x = .ok (a, b) := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v.2, by cases h; rfl⟩

/-- A transaction whose entry keeps the invariants and the capacities keeps the composed
invariants. -/
theorem run_keeps {c c' : Composed} {procs : List ObjectRef}
    {f : State → Except CapabilityError State} (hw : c.WellFormed) (hh : c.Holds)
    (hf : (∀ p ∈ procs, c.state.alive p) → ∀ s', f c.state = .ok s' →
      s'.WellFormed ∧ s'.Holds ∧ s'.objects.caps = c.state.objects.caps)
    (h : c.run procs f = .ok c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨ha, s', hs, rfl⟩ := run_ok h
  obtain ⟨h1, h2, h3⟩ := hf ha s' hs
  exact after_keeps hw hh h1 h2 h3

/-- Each transaction of a write entry keeps the composed state well-formed and its
invariants. -/
theorem entry_keeps {c c' : Composed} {a : Action} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.entry a = .ok c') : c'.WellFormed ∧ c'.Holds := by
  have w := hw.1
  have k := hh.1
  cases a <;> simp only [Composed.entry] at h
  case kernel => cases h; exact ⟨hw, hh⟩
  case install p _ _ _ _ _ =>
    refine run_keeps hw hh (fun ha s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    have hp := ha p (by simp)
    exact ⟨InstallLemmas.installCall_wellFormed w hp hi, InstallLemmas.installCall_holds w k hp hi,
      charge_caps (InstallLemmas.installCall_objects hi).1⟩
  case derive p _ _ _ _ =>
    refine run_keeps hw hh (fun ha s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    have hp := ha p (by simp)
    exact ⟨DeriveLemmas.deriveCall_wellFormed w hp hi, DeriveLemmas.deriveCall_holds w k hp hi,
      charge_caps (DeriveLemmas.deriveCall_objects hi).1⟩
  case copy p _ _ =>
    refine run_keeps hw hh (fun ha s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    have hp := ha p (by simp)
    exact ⟨DeriveLemmas.copyCall_wellFormed w hp hi, DeriveLemmas.copyCall_holds w k hp hi,
      charge_caps (DeriveLemmas.copyCall_objects hi).1⟩
  case close =>
    refine run_keeps hw hh (fun _ s' hi => ?_) h
    obtain ⟨_, _, -, h2⟩ := CloseLemmas.close_ok hi
    exact ⟨CloseLemmas.closeCall_wellFormed w hi, CloseLemmas.closeCall_holds w k hi, remove_caps h2⟩
  case revoke =>
    refine run_keeps hw hh (fun _ s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    obtain ⟨_, n, _, _, h1, h2, -⟩ := RevokeLemmas.revokeCall_objects hi
    exact ⟨RevokeLemmas.revokeCall_wellFormed w hi, RevokeLemmas.revokeCall_holds w k hi,
      by rw [h2]; exact removes_caps (TeardownLemmas.removeLeaves_removes n h1)⟩
  case reserve _ _ _ _ b _ =>
    refine run_keeps hw hh (fun ha s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    have hp := ha b (by simp)
    exact ⟨ReserveLemmas.reserveCall_wellFormed w hp hi, ReserveLemmas.reserveCall_holds w k hp hi,
      charge_caps (ReserveLemmas.reserveCall_objects hi).1⟩
  case commit =>
    refine run_keeps hw hh (fun _ s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    exact ⟨CommitLemmas.commitCall_wellFormed w hi, CommitLemmas.commitCall_holds w k hi,
      deletes_caps (CommitLemmas.commitCall_objects w hi)⟩
  case abort =>
    refine run_keeps hw hh (fun _ s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    exact ⟨CommitLemmas.abortCall_wellFormed w hi, CommitLemmas.abortCall_holds w k hi,
      deletes_caps (CommitLemmas.abortCall_objects w hi)⟩
  case teardownStep =>
    refine run_keeps hw hh (fun _ s' hs => ?_) h
    obtain ⟨_, hi⟩ := map_ok hs
    exact ⟨TeardownLemmas.teardownStepCall_wellFormed w hi,
      TeardownLemmas.teardownStepCall_holds w k hi,
      removes_caps (TeardownLemmas.teardownStepCall_objects hi)⟩

/-- A transition of a write entry that succeeds is its transaction. -/
theorem apply_entry {c c' : Composed} {a : Action} (ha : ∀ k, a ≠ .kernel k)
    (h : c.apply a = some (.ok c')) : c.kernel.booted = true ∧ c.entry a = .ok c' := by
  cases a with
  | kernel k => exact absurd rfl (ha k)
  | _ =>
    simp only [Composed.apply] at h
    split at h
    · exact ⟨by assumption, by simpa using h⟩
    · cases h

/-- Every transition keeps the composed state well-formed and its invariants. -/
theorem apply_keeps {c c' : Composed} {a : Action} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.apply a = some (.ok c')) : c'.WellFormed ∧ c'.Holds := by
  cases a with
  | kernel => exact ComposedKernelLemmas.kernel_keeps hw hh h
  | _ => exact entry_keeps hw hh (apply_entry (fun _ h => by cases h) h).2

/-- A transition of any kind keeps them. -/
theorem stepBy_keeps {tr : Transition} {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy tr c') : c'.WellFormed ∧ c'.Holds :=
  let ⟨_, _, h⟩ := h; apply_keeps hw hh h

end Krepi.Proofs.Capabilities.ComposedEntryLemmas
