module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas

/-!
# Objects: lemmas about the table of `ObjectTable::new` and the state after it

What a successful `ObjectTable.new` builds (`new_ok`, `new_slots`): every
slot of the five carved pools free at generation 1 with the record of 0,
the device directory with its one slot allocated for the kernel domain, and
the record of 0 of the kernel domain; so the table is well-formed
(`new_wellFormed`), its only owner is the kernel domain, of the device
directory (`new_ownersIn`), and its only live domain is the kernel domain
(`new_domains`). The state after it, `Kernel.init`, is well-formed and keeps
each functional invariant (`init_wellFormed`, `init_ownersLive` to
`init_limitsConserved`), and all of them together (`init_holds`), the base
of an induction over the reachable states.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

theorem new_ok {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) :
    c.valid = true ∧ st.fits c = true ∧ 1 ≤ first.toNat ∧ first.toNat + 5 < 2 ^ 64 ∧
      t =
        { caps := c, first := first,
          pools := ⟨PoolState.fresh (c.capacity .process), PoolState.fresh (c.capacity .thread),
            PoolState.fresh (c.capacity .endpoint), PoolState.fresh (c.capacity .notification),
            PoolState.directory, PoolState.fresh (c.capacity .deviceGrant)⟩,
          kernel := .zero } := by
  unfold ObjectTable.new at h
  split at h
  · exact absurd h (by simp)
  · rename_i h₁
    split at h
    · exact absurd h (by simp)
    · rename_i h₂
      split at h
      · exact absurd h (by simp)
      · rename_i h₃
        simp only [Except.ok.injEq] at h
        exact ⟨by simpa using h₁, by simpa using h₂, by omega, by omega, h.symm⟩

/-- The slots of each pool of the table of `ObjectTable::new`. -/
theorem new_slots {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) (p : Pool) :
    (t.pools.get p).slots =
      if p = .deviceDirectory then [⟨.allocated .kernel, 1, .zero⟩]
      else List.replicate (t.capacity p) Slot.fresh := by
  obtain ⟨-, -, -, -, rfl⟩ := new_ok h
  cases p <;> rfl

theorem new_counts {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) (p : Pool) :
    t.counts p = if p = .deviceDirectory then ⟨0, 1, 0⟩ else ⟨t.capacity p, 0, 0⟩ := by
  obtain ⟨-, -, -, -, rfl⟩ := new_ok h
  cases p <;> rfl

@[simp] theorem new_kernel {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : t.kernel = .zero := by
  obtain ⟨-, -, -, -, rfl⟩ := new_ok h
  rfl

theorem new_wellFormed {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : t.WellFormed := by
  obtain ⟨h₁, -, h₃, h₄, ht⟩ := new_ok h
  have hs := new_slots h
  have hc := new_counts h
  subst ht
  refine ⟨h₁, h₃, h₄, fun p _ => ?_, by rw [hs]; rfl⟩
  rw [hs, hc]
  by_cases hp : p = .deviceDirectory
  · subst hp
    refine ⟨rfl, rfl, ?_⟩
    intro x hx
    simp only [ite_true, List.mem_singleton] at hx
    subst hx
    exact ⟨by decide, by simp [Slot.isRetired], Or.inr rfl⟩
  · simp only [hp, ite_false]
    refine ⟨by simp, by simp [tally_replicate, Slot.fresh, Slot.isFree, Slot.owner?,
      Slot.isRetired], ?_⟩
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact ⟨by decide, by simp [Slot.fresh, Slot.isRetired], Or.inr rfl⟩

theorem new_ownersIn {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) (p : Pool) :
    t.ownersIn p = if p = .deviceDirectory then [.kernel] else [] := by
  unfold ObjectTable.ownersIn
  rw [new_slots h]
  by_cases hp : p = .deviceDirectory
  · simp [hp, Slot.owner?]
  · simp only [hp, ite_false]
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    rfl

theorem new_domains {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : t.domains = [⟨.kernel, .zero, none⟩] := by
  rw [domains_eq, new_kernel h, new_slots h]
  simp only [reduceCtorEq, ite_false, List.cons.injEq, true_and]
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_replicate] at hx
  split at hx
  · simp only [Option.some.injEq] at hx
    rw [← hx]
    rfl
  · simp at hx

theorem new_process_free {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) (i : Nat) :
    (t.slot? .process i).any (·.owner?.isSome) = false := by
  rw [wf_slot? (new_wellFormed h), new_slots h]
  simp only [reduceCtorEq, ite_false, List.getElem?_replicate]
  split <;> rfl

/-! ## The state after `ObjectTable::new` -/

theorem init_wellFormed {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).WellFormed :=
  ⟨new_wellFormed h, by simp [Kernel.init], fun _ => rfl⟩

theorem init_ownersLive {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).OwnersLive := by
  intro p _ o ho
  simp only [Kernel.init, new_ownersIn h, new_domains h] at ho ⊢
  split at ho
  · simp_all
  · simp at ho

theorem init_threadsMatchProcesses {c : Capacities} {first : UInt64} {st : Storage}
    {t : ObjectTable} (h : ObjectTable.new c first st = .ok t) :
    (Kernel.init t).ThreadsMatchProcesses := by
  intro o ho
  simp [Kernel.init, new_ownersIn h] at ho

theorem init_heldOnlyLive {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (_h : ObjectTable.new c first st = .ok t) : (Kernel.init t).HeldOnlyLive := by
  intro i _ _
  simp only [Kernel.heldAt, Kernel.init, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem init_grantsFree {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).GrantsFree := by
  show t.allocatedIn .deviceGrant = 0
  rw [allocatedIn_eq_length, new_ownersIn h]
  rfl

theorem init_recordsWithinLimits {c : Capacities} {first : UInt64} {st : Storage}
    {t : ObjectTable} (h : ObjectTable.new c first st = .ok t) :
    (Kernel.init t).RecordsWithinLimits := by
  intro d hd
  simp only [Kernel.init, new_domains h, List.mem_singleton] at hd
  subst hd
  exact zero_withinLimits

theorem init_usagesOwned {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).UsagesOwned := by
  intro d hd i _
  simp only [Kernel.init, new_domains h, List.mem_singleton] at hd
  subst hd
  cases i <;> simp [Kernel.owned, ObjectTable.ownedIn, Kernel.init, new_ownersIn h]

theorem init_usagesAllocated {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).UsagesAllocated := by
  intro i _
  cases i <;> simp [Kernel.allocatedFor, Kernel.init, new_domains h, allocatedIn_eq_length,
    new_ownersIn h]

theorem init_limitsConserved {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) : (Kernel.init t).LimitsConserved := by
  intro i _
  cases i <;> simp [Kernel.init, new_domains h, Limits.zero, Limits.get, ItemQuota.zero]

/-- The state after a successful `ObjectTable::new` is well-formed and keeps
every functional invariant: the base of an induction over the reachable
states. -/
theorem init_holds {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) :
    (Kernel.init t).WellFormed ∧ (Kernel.init t).Holds :=
  ⟨init_wellFormed h, init_ownersLive h, init_threadsMatchProcesses h, init_heldOnlyLive h,
    init_grantsFree h, init_recordsWithinLimits h, init_usagesOwned h, init_usagesAllocated h,
    init_limitsConserved h⟩

end Krepi.Proofs.Objects
