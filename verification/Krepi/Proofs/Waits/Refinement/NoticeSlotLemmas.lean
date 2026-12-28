module

public import Krepi.Statements.Waits.Notices
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: a write of one notification slot

A reference to another slot of the pool resolves as before the write (`resolve_slotSet`). So
the write keeps `NoticesCurrent` when no waiting thread names the slot
(`noticesCurrent_slotSet`). A thread that names it is in its waiter queue, which is empty at a
release (`release_current`), and its reference resolves, which none to a free slot does
(`occupy_current`).
-/

@[expose] public section

open Krepi.Spec.Objects (Counts ObjectRef ObjectTable Owner Slot)
open Krepi.Spec.Waits
open Krepi.Statements.Waits (NoticesCurrent NoticeSlotSet)
open Krepi.Proofs.Waits.WaitStateLemmas (mem_sourceSlots names_iff waiters_mem_queuesOf)

namespace Krepi.Proofs.Waits.Refinement.NoticeSlotLemmas

variable {s s' : State} {i : Nat} {x x' : Slot} {r : ObjectRef}

/-- A reference to another slot of the notification pool resolves as before. -/
theorem resolve_slotSet (hS : NoticeSlotSet s s' i x) (hr : r.slot.toNat ≠ i) :
    s'.table.resolve r .notification = s.table.resolve r .notification := by
  have h : s'.table.slot? .notification r.slot.toNat = s.table.slot? .notification r.slot.toNat :=
    (hS.2.2.2 _).trans (ite_eq_right hr)
  have hN : s'.table.numberNat .notification = s.table.numberNat .notification :=
    congrArg (·.toNat + Krepi.Spec.Objects.Pool.notification.offset) hS.2.2.1
  simp only [ObjectTable.resolve, Krepi.Spec.Objects.Kind.pool?]
  rw [hN, h]

/-- A write of slot `i` keeps the notifications that threads wait on live when no reference that
resolves and whose waiter queue holds a thread names the slot. -/
theorem noticesCurrent_slotSet (hn : NoticesCurrent s) (hS : NoticeSlotSet s s' i x)
    (h : ∀ t < s.threadCapacity, ∀ r : ObjectRef, .waiters r.slot.toNat ∈ s.queuesOf t →
      isOk (s.table.resolve r .notification) = true → r.slot.toNat ≠ i) : NoticesCurrent s' := by
  intro t ht
  have hC : s'.threadCapacity = s.threadCapacity := congrArg (·.capacity .thread) hS.2.1
  have hT : s'.threadAt t = s.threadAt t := congrArg (·.getD t .fresh) hS.1
  have hW : s'.waitAt t = s.waitAt t := congrArg (·.wait) hT
  have hR : ∀ p, s'.registrationAt t p = s.registrationAt t p :=
    fun p => congrArg (·.registrations.getD p none) hT
  rw [hC] at ht
  have key : ∀ r : ObjectRef, .waiters r.slot.toNat ∈ s.queuesOf t →
      isOk (s.table.resolve r .notification) = true →
        isOk (s'.table.resolve r .notification) = true :=
    fun r hq hr => (resolve_slotSet hS (h t ht r hq hr)).symm ▸ hr
  simp only [hW, hR]
  refine ⟨fun hk r hr => key r (waiters_mem_queuesOf.2 (.inl ⟨hk, ?_⟩)) ((hn t ht).1 hk r hr),
    fun hk p hp y hy hyk => key _ (waiters_mem_queuesOf.2 (.inr ⟨hk, ?_⟩))
      ((hn t ht).2 hk p hp y hy hyk)⟩
  · rw [hr]; rfl
  · exact mem_sourceSlots.2 ⟨p, y, hp, hy, names_iff.2 ⟨hyk, rfl⟩⟩

/-- The write of a slot whose waiter queue is linked and empty keeps it. -/
theorem release_current (hn : NoticesCurrent s) (hl : s.WaiterQueuesLinked)
    (hq : s.queue (.waiters i) = []) (hi : i < s.table.capacity .notification)
    (hS : NoticeSlotSet s s' i x) : NoticesCurrent s' :=
  noticesCurrent_slotSet hn hS fun _ ht _ hm _ he => by
    have h := (WaitQueueLemmas.mem_queue_of_linked (hl.1 i hi) ht).2 (he ▸ hm)
    rw [hq] at h
    cases h

/-- The occupation of a slot keeps it. -/
theorem occupy_current {o : Owner} {c c' : Counts} (hn : NoticesCurrent s)
    (hx : s.table.slot? .notification i = some x)
    (ho : s.table.occupyCopy .notification i o x c = .ok (x', c', r))
    (hS : NoticeSlotSet s s' i x') : NoticesCurrent s' :=
  noticesCurrent_slotSet hn hS fun _ _ r _ hr he => by
    have hf := (Krepi.Proofs.Objects.occupyCopy_ok ho).2.1
    cases hy : s.table.resolve r .notification with
    | error e => rw [hy] at hr; cases hr
    | ok y =>
      obtain ⟨p, hp, -, hs, hv⟩ := Krepi.Proofs.Objects.resolve_ok hy
      cases hp
      rw [he, hx] at hs
      cases hs
      unfold Slot.isFree at hf
      unfold Slot.liveAt Slot.owner? at hv
      split at hf
      · rename_i hfree
        rw [hfree] at hv
        cases hv
      · cases hf

end Krepi.Proofs.Waits.Refinement.NoticeSlotLemmas
