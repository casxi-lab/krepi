module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas

/-!
# Capabilities: `Tables::install`

`install` checks its rights mask, its slot, its reference and its record,
then the target slot, and places a root entry (`install_ok`). It keeps the
state well-formed (`install_wellFormed`) and every functional invariant
(`install_holds`), in the shapes of `State.Step`; on a call with its
arguments, it adds one filled entry to the table of the process
(`installCall_filledIn`) and charges one capability slot to its record, the
only change of the object table (`installCall_objects`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.InstallLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.PlaceLemmas

/-- The capability that `install` places. -/
def installCap (k : Kind) (r : ObjectRef) (rights record : UInt64) : Capability :=
  ⟨.usable, k, UInt8.ofNat rights.toNat, r, record, []⟩

theorem install_ok {s s' : State} {process : ObjectRef} {slot : UInt64} {k : Kind}
    {r : ObjectRef} {rights record h : UInt64}
    (hi : s.install process slot k r rights record = .ok (s', h)) :
    rights ≠ 0 ∧ Rights.holds (kindRights k) rights.toNat = true ∧ slot.toNat < s.slots ∧
      (∃ sl, s.objects.resolve r (objectKind k) = .ok sl) ∧ (k = .reply ∨ record = 0) ∧
      s.checkTarget process slot.toNat = .ok () ∧
      ∃ R, s.place process slot.toNat (installCap k r rights record) .none = .ok (s', R) ∧
        h = Handle.make slot.toNat R.generation.toNat := by
  unfold State.install at hi
  simp only at hi
  split at hi
  · exact absurd hi (cap_throw_bind_ne _ _ _)
  rename_i h1
  simp at h1
  split at hi
  · exact absurd hi (cap_throw_bind_ne _ _ _)
  rename_i h2
  split at hi
  · rename_i sl hsl
    split at hi
    · exact absurd hi (cap_throw_bind_ne _ _ _)
    rename_i h3
    rw [cap_bind_ok] at hi
    obtain ⟨u2, hct, hi⟩ := hi
    rw [cap_bind_ok] at hi
    obtain ⟨⟨s2, R⟩, hp, hi⟩ := hi
    simp only [cap_pure_ok, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    refine ⟨h1.1, h1.2, by omega, ⟨sl, hsl⟩, ?_, hct, R, hp, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at h3
    by_cases hk : k = .reply
    · exact Or.inl hk
    · exact Or.inr (h3 hk)
  · exact absurd hi (cap_throw_bind_ne _ _ _)

theorem kindRights_le (k : Kind) : kindRights k ≤ 31 := by
  cases k <;> decide

/-- A mask that holds only bits of a kind fits 8 bits. -/
theorem rights_toNat {k : Kind} {rights : UInt64} (h : Rights.holds (kindRights k) rights.toNat = true) :
    (UInt8.ofNat rights.toNat).toNat = rights.toNat := by
  simp only [Rights.holds, beq_iff_eq] at h
  have h1 : rights.toNat ≤ 31 := by
    rw [← h]; exact Nat.le_trans Nat.and_le_right (kindRights_le k)
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- A call of `install` on a live process keeps the state well-formed. -/
theorem installCall_wellFormed {s s' : State} {process : ObjectRef} {slot : UInt64} {k : Kind}
    {r : ObjectRef} {rights record h : UInt64} (hw : s.WellFormed) (ha : s.alive process)
    (hi : s.install process slot k r rights record = .ok (s', h)) : s'.WellFormed := by
  obtain ⟨hr0, hr, hsl, -, hb, -, R, hp, -⟩ := install_ok hi
  have hrt := rights_toNat hr
  refine placeRoot_wellFormed hw ha hsl (Or.inl rfl) ⟨?_, ?_⟩ (by simp [installCap, MAX_DEPTH])
    ?_ hp
  · simp only [installCap, hrt]
    intro h0; exact hr0 (UInt64.toNat_inj.1 (by simpa using h0))
  · simp only [installCap, hrt]; exact hr
  · rcases hb with hb | hb
    · exact Or.inr (Or.inr hb)
    · exact Or.inl hb

/-- A call of `install` on a live process keeps every functional invariant. -/
theorem installCall_holds {s s' : State} {process : ObjectRef} {slot : UInt64} {k : Kind}
    {r : ObjectRef} {rights record h : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive process) (hi : s.install process slot k r rights record = .ok (s', h)) :
    s'.Holds := by
  obtain ⟨-, -, hsl, hres, -, hct, R, hp, -⟩ := install_ok hi
  exact placeRoot_holds hw hh ha hsl hct (Or.inl rfl) rfl hres hp

/-- A call of `install` adds one filled entry to the table of the process. -/
theorem installCall_filledIn {s s' : State} {process : ObjectRef} {slot : UInt64} {k : Kind}
    {r : ObjectRef} {rights record h : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive process) (hi : s.install process slot k r rights record = .ok (s', h)) (q : Nat) :
    s'.filledIn q = s.filledIn q + if q = process.slot.toNat then 1 else 0 := by
  obtain ⟨-, -, hsl, -, -, hct, R, hp, -⟩ := install_ok hi
  exact placeRoot_filledIn hw hh.1 ha hsl hct (Or.inl rfl) hp q

/-- A call of `install` changes the object table by one charge of one
capability slot on the record of the process slot of the table, and adds the
count of its object. -/
theorem installCall_objects {s s' : State} {process : ObjectRef} {slot : UInt64} {k : Kind}
    {r : ObjectRef} {rights record h : UInt64}
    (hi : s.install process slot k r rights record = .ok (s', h)) :
    (∃ sl r', s.objects.slot? .process process.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process process.slot.toNat { sl with record := r' }) ∧
      s'.counts = (s.addCount r k).counts := by
  obtain ⟨-, -, -, -, -, -, R, hp, -⟩ := install_ok hi
  exact ⟨placeRoot_objects hp, placeRoot_counts hp⟩

/-- `install` keeps the state well-formed (the shape of `InstallWellFormed`). -/
theorem install_wellFormed {s s' : State} (hw : s.WellFormed) (h : State.Step .install s s') :
    s'.WellFormed := by
  obtain ⟨_, _, _, _, _, _, _, ha, hi⟩ := h
  exact installCall_wellFormed hw ha hi

/-- `install` keeps every functional invariant (the shape of the eleven
`Install…` statements). -/
theorem install_holds {s s' : State} (hw : s.WellFormed) (hh : s.Holds)
    (h : State.Step .install s s') : s'.Holds := by
  obtain ⟨_, _, _, _, _, _, _, ha, hi⟩ := h
  exact installCall_holds hw hh ha hi

end Krepi.Proofs.Capabilities.InstallLemmas
