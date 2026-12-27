module

public import Krepi.SpecProperties.Vm.Invariants
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.SlotLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the states before the boot of the root

`initial_holds`: the eleven invariants hold in every state before the boot of the root. The object
table of `ObjectTable::new` has no process and no usage, `check_config` bounds the counts of the
`Config`, every frame of the pool is on the stack and reads 0, and every process slot has the empty
space and an empty chain.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.InitLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (Capacities Kernel ObjectTable QuotaRecord Storage)
open Krepi.Proofs.Objects (init_wellFormed new_slots slot?_eq_some_iff)
open Krepi.Proofs.Vm.SlotLemmas (holds_iff occupied_eq)

/-- The bounds of the counts of a `Config` that `check_config` gives. -/
theorem checkConfig_ok {record : List UInt8} {processes : UInt32} {c : Config}
    (h : checkConfig record processes = .ok c) :
    1 ≤ c.rootVmPages.toNat ∧ 1 ≤ c.vmPageCap.toNat ∧ 1 ≤ c.poolPages.toNat ∧
      c.poolPages.toNat ≤ MAX_POOL_PAGES := by
  unfold checkConfig at h
  split at h
  · cases h
  · rename_i p _
    cases h2 : p.check2 <;> cases h3 : p.check3 <;> simp [h2, h3] at h
    subst h
    unfold Part.check2 at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

private theorem slot_fresh {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (h : ObjectTable.new c first st = .ok t) (i : Nat) :
    (t.slot? .process i).bind (·.owner?) = none ∧
      (t.slot? .process i).elim QuotaRecord.zero (·.record) = .zero := by
  cases e : t.slot? .process i with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    have hs := List.mem_of_getElem? (slot?_eq_some_iff.mp e).2
    rw [new_slots h, ite_eq_right (by decide)] at hs
    cases List.eq_of_mem_replicate hs
    exact ⟨rfl, rfl⟩

private theorem getD_replicate {α : Type} (n i : Nat) (a : α) :
    (List.replicate n a).getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem space_init (k : Kernel) (c : Config) (b : UInt64) (l : List Nat) (i : Nat) :
    (State.init k c b l).spaceAt i = .empty := getD_replicate _ i _

/-- **The eleven invariants hold in every state before the boot of the root.** -/
theorem initial_holds {s : State} (h : s.Initial) : s.Holds := by
  obtain ⟨ht, hc, ha, hw⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := checkConfig_ok hc
  have ho := fun i => congrArg Option.isSome (slot_fresh ht i).1
  refine holds_iff.mpr ⟨⟨init_wellFormed ht, .inr fun i _ => (occupied_eq _ i).trans (ho i),
    List.length_replicate, List.length_replicate, List.length_replicate, rfl, c1, c2, c3, c4, ha,
    hw⟩, ⟨?_, fun f _ => getD_replicate _ f 0, fun i _ w e => by
      simp [space_init, Space.empty, Regions.new] at e⟩, fun i _ =>
    ⟨.inr ⟨(occupied_eq _ i).trans (ho i), space_init .., getD_replicate _ i _⟩, ?_⟩⟩
  · simp [State.init, Pool.new, List.flatMap_replicate]
  · unfold SlotLemmas.Usage State.Uses Pool.heldBy State.recordAt State.ownerAt Pool.chainAt
    simp only [space_init]
    simp only [State.init, Kernel.init, Pool.new, (slot_fresh ht i).1, (slot_fresh ht i).2,
      getD_replicate, Kernel.heldAt]
    exact ⟨⟨rfl, rfl, rfl⟩, Nat.zero_le _, ⟨rfl, rfl, rfl⟩, by simp [Space.empty]⟩

end Krepi.Proofs.Vm.InitLemmas
