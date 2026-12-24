module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas

/-!
# Waits: the state after the boot

On a state whose notification slots are all cleared and thread slots all
fresh, with an empty deadline table, every functional invariant holds
(`fresh_holds`). The boot gives such a state, whose capability tables have at
most $2^{16}$ slots (`boot_facts`); so it is well-formed and every functional
invariant holds (`boot_wellFormed`, `boot_holds`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitBootLemmas

open Krepi.Spec.Waits
open Krepi.Proofs.Ipc.IpcStateLemmas (getD_replicate)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas

/-- On a state with every notification slot cleared, every thread slot fresh
and an empty deadline table, every functional invariant holds, since no thread
waits and every queue is empty. -/
theorem fresh_holds {s : State} (hn : ∀ i, s.notificationAt i = .cleared)
    (ht : ∀ t, s.threadAt t = .fresh) (hd : s.deadlines = .none) : s.Holds := by
  have hw : ∀ t, s.waitAt t = .fresh := fun t => by simp only [State.waitAt, ht]; rfl
  have hr : ∀ t p, s.registrationAt t p = none := fun t p => by
    simp only [State.registrationAt, ht, ThreadSlot.fresh, getD_replicate]
  have hk : ∀ t, (s.waitAt t).kind = .none := fun t => by rw [hw]; rfl
  have he : ∀ q, s.ends q = .none := fun q => by
    cases q <;> simp only [State.ends, hn, hd] <;> rfl
  have hqs : ∀ t, s.queuesOf t = [] := fun t => queuesOf_of_none (hk t)
  have hl : ∀ q, s.linked q = true := fun q =>
    linked_of_chain (chain_nil (he q)) (by simp) fun t _ => by simp [hqs]
  have hq : ∀ q, s.queue q = [] := fun q => by
    simp only [State.queue, he]; exact queueFrom_none ..
  refine ⟨⟨fun i _ => hl _, fun t _ q h => ?_⟩, ⟨fun i _ => ⟨hl _, ?_⟩, fun t _ _ => ?_⟩,
    ⟨hl _, ?_, fun t _ _ => ?_⟩, fun t _ p _ => ?_, fun t _ => ?_, fun t _ => ⟨?_, fun h => ?_⟩,
    fun i _ _ => ?_, fun t _ _ => hk t⟩
  · rw [hqs] at h; cases h
  · rw [hq, hq]; rfl
  · rw [hw]; rfl
  · rw [hq]; exact .nil
  · rw [hw]; rfl
  · rw [hr]; rfl
  · simp [State.kindMatches, hk]
  · simp only [hr, Option.map_none]; decide
  · rw [hk] at h; cases h
  · rw [hn]; rfl

/-- The state after the boot: a table has at most $2^{16}$ slots, every
notification slot is cleared, every thread slot fresh and the deadline table
empty. -/
theorem boot_facts {s : State} (h : s.Boot) :
    s.caps.slots ≤ Krepi.Spec.Capabilities.HANDLE_SLOTS ∧
      s.notifications = List.replicate (s.table.capacity .notification) .cleared ∧
      s.threads = List.replicate s.threadCapacity .fresh ∧ s.deadlines = .none := by
  obtain ⟨c, first, st, t, n, tables, b, ht, htab, rfl⟩ := h
  exact ⟨(Krepi.Proofs.Capabilities.CapInitLemmas.init_wellFormed ht htab).1, rfl, rfl, rfl⟩

/-- After the boot the state is well-formed. -/
theorem boot_wellFormed {s : State} (h : s.Boot) : s.WellFormed := by
  obtain ⟨hc, hn, ht, hd⟩ := boot_facts h
  refine ⟨hc, by rw [hn, List.length_replicate], by rw [ht, List.length_replicate],
    fun x hx => ?_, fun x hx => ?_, by rw [hd]; rfl⟩
  · rw [hn] at hx; rw [List.eq_of_mem_replicate hx]; rfl
  · rw [ht] at hx; rw [List.eq_of_mem_replicate hx]; rfl

/-- After the boot every functional invariant holds. -/
theorem boot_holds {s : State} (h : s.Boot) : s.Holds := by
  obtain ⟨-, hn, ht, hd⟩ := boot_facts h
  exact fresh_holds (fun i => by unfold State.notificationAt; rw [hn, getD_replicate])
    (fun t => by unfold State.threadAt; rw [ht, getD_replicate]) hd

end Krepi.Proofs.Waits.WaitBootLemmas
