module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the state after the boot

On a state whose endpoint slots are all cleared and thread slots all fresh,
with no loan, seven functional invariants hold (`fresh_holds`). The boot
gives such a state, whose ledger has booted the root, whose thread slots
hold no thread of a process and whose capability tables hold only fresh
entries (`boot_facts`); so it is well-formed, every functional invariant holds
over any distinct processes of the threads (`boot_holdsFor`, and `boot_holds` over
the owners) and every transfer is committed (`boot_wellFormed`,
`boot_transfersCommitted`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcBootLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas

variable {own : Homes}

/-- On a state with every endpoint slot cleared, every thread slot fresh and
no loan, the queues are linked, no thread waits or has a call, and the walk
from every thread ends at once. -/
theorem fresh_holds {s : State} (he : ∀ i, s.endpointAt i = .cleared)
    (ht : ∀ i, s.threadAt i = .fresh) (hl : ∀ i, s.ledger.lentAt i = none) :
    s.QueuesLinked ∧ ReceiversWaitFor own s ∧ s.CallsWait ∧ s.WaitsBlock ∧ s.ServingMatches ∧
      s.LoansFollowCalls ∧ s.Acyclic := by
  have hr : ∀ i, s.replyAt i = .fresh := fun i => by simp only [State.replyAt, ht]; rfl
  have hw : ∀ i, s.waitAt i = .fresh := fun i => by simp only [State.waitAt, ht]; rfl
  have hq : ∀ i, s.queue i = [] := fun i => by
    simp only [State.queue, he]
    cases s.threadCapacity <;> rfl
  refine ⟨⟨fun i _ => ?_, fun c _ h => ?_⟩, ⟨fun i _ => ?_, fun r _ h => ?_⟩, fun c _ => ?_,
    fun i _ h => ?_, fun c _ => ?_, fun c _ => ?_, fun i _ => ?_⟩
  · simp [State.queueLinked, hq, he, hr, Endpoint.cleared, ReplyRecord.fresh]
  · simp [hr, ReplyRecord.fresh] at h
  · simp [receiverWaitsFor, he, Endpoint.cleared]
  · simp [hw, WaitRecord.fresh] at h
  · simp [hr, hw, ReplyRecord.fresh, WaitRecord.fresh]
  · simp [hw, WaitRecord.fresh] at h
  · simp [hr, ReplyRecord.fresh]
  · simp [hl]
  · exact walkEnds_of_none (by
      simp [State.walkStep, State.edge?, State.callEndpoint?, hr, ReplyRecord.fresh]) _

/-- The occupation of a thread slot keeps the capacities record. -/
theorem occupyThread_caps {t t' : ObjectTable} {i : UInt32} {o : Krepi.Spec.Objects.Owner}
    {r : ObjectRef} (h : Krepi.Spec.BudgetLedger.occupyThread t i o = .ok (t', r)) :
    t'.caps = t.caps := by
  unfold Krepi.Spec.BudgetLedger.occupyThread at h
  split at h
  · exact absurd h (by simp)
  obtain ⟨⟨sl', c', r'⟩, -, h⟩ := Krepi.Proofs.BudgetLedger.exc_bind_ok.1 h
  simp only [Krepi.Proofs.BudgetLedger.exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  simp

/-- The state after the boot: its composed layer of the budget ledger is
well-formed on a table of the same thread capacity and has booted the root,
with no loan; no thread slot holds a thread of a process; a table has at most
$2^{16}$ slots and holds only fresh entries; every endpoint slot is cleared,
every thread slot fresh, and no thread runs. -/
theorem boot_facts {s : State} (h : s.Boot) :
    s.ledger.WellFormed ∧ s.ledger.state.table.capacity .thread = s.threadCapacity ∧
      s.RootBooted ∧ (∀ i, s.ledger.lentAt i = none) ∧ (∀ i, s.ownerOf i = none) ∧
      s.caps.slots ≤ Krepi.Spec.Capabilities.HANDLE_SLOTS ∧
      (∀ p, ∀ e ∈ s.caps.tables.getD p [], e = Krepi.Spec.Capabilities.Entry.fresh) ∧
      s.endpoints = List.replicate (s.table.capacity .endpoint) .cleared ∧
      s.threads = List.replicate s.threadCapacity .fresh ∧ s.dispatch = none := by
  obtain ⟨caps, first, st, t, n, tables, p, f, now, l, i, c, ht, htab, hl, hb, rfl⟩ := h
  have ha : (Krepi.Spec.BudgetLedger.Composed.init t l).apply (.bootRoot i now) =
      some (.ok c) := by
    simp only [Krepi.Spec.BudgetLedger.Composed.apply]
    rw [show (Krepi.Spec.BudgetLedger.Composed.init t l).state.ledger = l from rfl,
      Krepi.Proofs.BudgetLedger.new_rootAdmitted hl, hb]
    rfl
  have hcw := Krepi.Proofs.BudgetLedger.bootRoot_step_wellFormed
    (Krepi.Proofs.BudgetLedger.composedInit_keeps ht hl).1 ha
  obtain ⟨t', root, s1, ho, had, rfl⟩ := Krepi.Proofs.BudgetLedger.bootRoot_apply_ok ha
  obtain ⟨sl, -, -, -, -, hne, hself, -⟩ := Krepi.Proofs.BudgetLedger.occupyThread_ok ho
  obtain ⟨j, -, -, rfl⟩ := Krepi.Proofs.BudgetLedger.admitRoot_ok had
  have hcaps := occupyThread_caps ho
  refine ⟨hcw, rfl, rfl, fun x => Krepi.Proofs.BudgetLedger.composedInit_lentAt t l x,
    fun x => ?_, ?_, fun q e he => ?_, rfl, rfl, rfl⟩
  · simp only [State.ownerOf, State.table, Krepi.Spec.Capabilities.State.init]
    by_cases hx : x = i.toNat
    · subst hx
      simp only [Krepi.Spec.Ipc.State.init, Krepi.Proofs.BudgetLedger.setRecord_table] at hself ⊢
      rw [hself]
      rfl
    · simp only [Krepi.Spec.Ipc.State.init, Krepi.Proofs.BudgetLedger.setRecord_table]
      rw [hne x hx, show (Krepi.Spec.BudgetLedger.Composed.init t l).state.table = t from rfl]
      have hs := Krepi.Proofs.Objects.new_slots ht .thread
      simp only [reduceCtorEq, ite_false] at hs
      have hx' : (t.slot? .thread x).bind Krepi.Spec.Objects.Slot.owner? = none := by
        simp only [ObjectTable.slot?, hs, List.getElem?_replicate]
        split <;> rfl
      rw [hx']
  · have h1 := (Krepi.Proofs.Capabilities.CapInitLemmas.init_wellFormed ht htab).1
    simpa [Krepi.Spec.Capabilities.State.slots, Krepi.Spec.Capabilities.State.init, hcaps,
      Krepi.Spec.Ipc.State.init, Krepi.Spec.BudgetLedger.Composed.init] using h1
  · have hsh := (Krepi.Proofs.Capabilities.CapInitLemmas.tablesNew_shape htab).2
    simp only [Krepi.Spec.Ipc.State.init, Krepi.Spec.Capabilities.State.init,
      List.getD_eq_getElem?_getD] at he
    cases hq : tables[q]? with
    | none => simp [hq] at he
    | some x =>
      simp only [hq, Option.getD_some] at he
      exact (hsh x (List.mem_of_getElem? hq)).2 e he

/-- After the boot the state is well-formed. -/
theorem boot_wellFormed {s : State} (h : s.Boot) : s.WellFormed := by
  obtain ⟨hcw, hcap, -, -, -, hsl, -, he, ht, hd⟩ := boot_facts h
  refine ⟨hsl, by rw [he]; simp, by rw [ht]; simp, ?_, ?_, ?_, fun e hm => ?_, fun x hm => ?_,
    by rw [hd]; rfl⟩
  · rw [hcw.1.2, hcap]
  · rw [hcw.2.1]; exact hcap
  · rw [hcw.2.2]; exact hcap
  · rw [he] at hm; rw [List.eq_of_mem_replicate hm]; rfl
  · rw [ht] at hm; rw [List.eq_of_mem_replicate hm]; rfl

/-- After the boot every functional invariant holds over distinct processes. -/
theorem boot_holdsFor {s : State} (hd : s.HomesDistinct own) (h : s.Boot) : HoldsFor own s := by
  obtain ⟨-, -, hr, hl, -, -, hf, he, ht, -⟩ := boot_facts h
  obtain ⟨hq, hrw, hc, hwb, hs, hlf, ha⟩ :=
    fresh_holds (fun i => by unfold State.endpointAt; rw [he, getD_replicate])
      (fun i => by unfold State.threadAt; rw [ht, getD_replicate]) hl
  refine ⟨hr, hd, hq, hrw, hc, hwb, hs, hlf, ha,
    fun p _ e hm => ?_⟩
  rw [hf p e hm]
  rfl

/-- After the boot every functional invariant holds. -/
theorem boot_holds {s : State} (h : s.Boot) : s.Holds :=
  boot_holdsFor (own := s.ownerOf)
    (fun i _ _ _ hi => absurd ((boot_facts h).2.2.2.2.1 i) hi) h

/-- After the boot every transfer is committed. -/
theorem boot_transfersCommitted {s : State} (h : s.Boot) : s.TransfersCommitted := by
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := boot_facts h
  intro p _ e hm
  rw [hf p e hm]
  rfl

end Krepi.Proofs.Ipc.IpcBootLemmas
