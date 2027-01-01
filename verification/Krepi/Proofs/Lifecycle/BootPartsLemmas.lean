module

public import Krepi.SpecProperties.Lifecycle.Parts
public import Krepi.Proofs.Lifecycle.CommitLemmas
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.Creation.BootLayerLemmas
import Krepi.Proofs.Ipc.HomesLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Lifecycle.BootLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the IPC and waits components after the boot

After the boot of the root no thread waits, serves or has lent its context, every queue is empty
and no capability is one of a reply, so the invariants of the two components that the statements
about a wait take as a premise hold (`boot_partsHold`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.BootPartsLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Entry)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Ipc.IpcStateLemmas (getD_replicate)
open Krepi.Proofs.Lifecycle.BootLemmas
open Krepi.Proofs.Lifecycle.CommitLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas (getD_set)

variable {s : State}

/-- While no thread waits, calls, serves or has lent its context and no endpoint has a receiver or a
queue, the links and the waits of the IPC component match. -/
private theorem idle_calls {c : Ipc.State} {own : Nat → Option ObjectRef}
    (he : ∀ i, c.endpointAt i = .cleared) (hr : ∀ i, c.replyAt i = .fresh)
    (hw : ∀ i, c.waitAt i = .fresh) (hl : ∀ i, c.ledger.lentAt i = none) :
    c.QueuesLinked ∧ c.ReceiversWaitIn own ∧ c.CallsWait ∧ c.WaitsBlock ∧ c.ServingMatches ∧
      c.LoansFollowCalls ∧ c.Acyclic := by
  have hq : ∀ i, c.queue i = [] := fun i => by
    simp only [Ipc.State.queue, he]
    cases c.threadCapacity <;> rfl
  refine ⟨⟨fun i _ => ?_, fun c _ h => ?_⟩, ⟨fun i _ => ?_, fun r _ h => ?_⟩, fun c _ => ?_,
    fun i _ h => ?_, fun c _ => ?_, fun c _ => ?_, fun i _ => ?_⟩
  · simp [Ipc.State.queueLinked, hq, he, hr, Ipc.Endpoint.cleared, Ipc.ReplyRecord.fresh]
  · simp [hr, Ipc.ReplyRecord.fresh] at h
  · simp [Ipc.State.receiverWaitsIn, he, Ipc.Endpoint.cleared]
  · simp [hw, Ipc.WaitRecord.fresh] at h
  · simp [hr, hw, Ipc.ReplyRecord.fresh, Ipc.WaitRecord.fresh]
  · simp [hw, Ipc.WaitRecord.fresh] at h
  · simp [hr, Ipc.ReplyRecord.fresh]
  · simp [hl]
  · exact Ipc.IpcStateLemmas.walkEnds_of_none (by
      simp [Ipc.State.walkStep, Ipc.State.edge?, Ipc.State.callEndpoint?, hr,
        Ipc.ReplyRecord.fresh]) _

/-- While no thread waits or has a registration, every notification is cleared and the deadline
table is empty, the invariants of the waits component hold. -/
private theorem idle_waits {c : Waits.State} (hn : ∀ i, c.notificationAt i = .cleared)
    (hw : ∀ t, c.waitAt t = .fresh) (hr : ∀ t p, c.registrationAt t p = none)
    (hd : c.deadlines = .none) : c.Holds := by
  have hk : ∀ t, (c.waitAt t).kind = .none := fun t => by rw [hw]; rfl
  have he : ∀ q, c.ends q = .none := fun q => by
    cases q <;> simp only [Waits.State.ends, hn, hd] <;> rfl
  have hqs : ∀ t, c.queuesOf t = [] := fun t => Waits.WaitStateLemmas.queuesOf_of_none (hk t)
  have hl : ∀ q, c.linked q = true := fun q =>
    Waits.WaitQueueLemmas.linked_of_chain (Waits.WaitQueueLemmas.chain_nil (he q)) (by simp)
      fun t _ => by simp [hqs]
  have hq : ∀ q, c.queue q = [] := fun q => by
    simp only [Waits.State.queue, he]; exact Waits.WaitQueueLemmas.queueFrom_none ..
  refine ⟨⟨fun i _ => hl _, fun t _ q h => ?_⟩, ⟨fun i _ => ⟨hl _, ?_⟩, fun t _ _ => ?_⟩,
    ⟨hl _, ?_, fun t _ _ => ?_⟩, fun t _ p _ => ?_, fun t _ => ?_, fun t _ => ⟨?_, fun h => ?_⟩,
    fun i _ _ => ?_, fun t _ _ => hk t⟩
  · rw [hqs] at h; cases h
  · rw [hq, hq]; rfl
  · rw [hw]; rfl
  · rw [hq]; exact .nil
  · rw [hw]; rfl
  · rw [hr]; rfl
  · simp [Waits.State.kindMatches, hk]
  · simp only [hr, Option.map_none]; decide
  · rw [hk] at h; cases h
  · rw [hn]; rfl

/-- **After the boot the invariants of the IPC and waits components hold**: no thread waits, serves
or has lent its context, every queue is empty, and no entry is of the kind reply. -/
theorem boot_partsHold (hs : State.Booted s) : s.PartsHold := by
  have hsh := boot_holds hs
  obtain ⟨z, p, h, hb⟩ := booted_ok hs
  obtain ⟨z1, -, -, z4, -, -, -, -, -, z11⟩ := before_facts hb
  have r := hb.entered.reads z1 z11 z4
  obtain ⟨_, _, _, _, -, -, he⟩ := hb.entered.start
  obtain ⟨m, l, n, x, y, i, j, hbt⟩ := hb.entries
  have hlend := hb.entered.ledger.lentAt
  obtain ⟨t, tables, le, config, base, bounds, rfl, hfresh⟩ := hb.before
  obtain ⟨⟨⟨-, -, -, -, -, -, w7, w8, w9, w10⟩, -⟩, -, -, -, -, -, -, -, -, -, ⟨-, -, hpo⟩, hL⟩ :=
    hsh
  have hend : s.endpoints = List.replicate (t.capacity .endpoint) .cleared := by rw [he]; rfl
  have hnot : s.notifications = List.replicate (t.capacity .notification) .cleared := by
    rw [he]; rfl
  have hdl : s.deadlines = .none := by rw [he]; rfl
  have hdi : s.dispatch = none := by rw [he]; rfl
  have hj := r.thread.2.1
  have hthr : ∀ u, s.ipc.threadAt u = { Ipc.ThreadSlot.fresh with run := .ready } ∨
      s.ipc.threadAt u = .fresh := fun u => by
    by_cases e : u = h.slot.toNat
    · exact .inl (e ▸ r.row)
    · exact .inr ((r.rows u e).1.trans (getD_replicate _ _ _))
  obtain ⟨b, hwa⟩ : ∃ b, s.waiting = (List.replicate (t.capacity .thread) .fresh).set
      h.slot.toNat { Waits.ThreadSlot.fresh with context := b } := by rw [he]; exact ⟨_, rfl⟩
  have hwt : ∀ u, ∃ b, s.waits.threadAt u = { Waits.ThreadSlot.fresh with context := b } :=
    fun u => by
      have e : s.waits.threadAt u = _ := (congrArg (·.getD u .fresh) hwa).trans
        (getD_set _ (by rw [List.length_replicate]; exact hj) _ _ u)
      rw [e, getD_replicate]
      split
      · exact ⟨b, rfl⟩
      · exact ⟨_, rfl⟩
  have h1 : ∀ u, s.ipc.replyAt u = .fresh := fun u => by
    rcases hthr u with e | e <;> rw [Ipc.State.replyAt, e] <;> rfl
  have h2 : ∀ u, s.ipc.waitAt u = .fresh := fun u => by
    rcases hthr u with e | e <;> rw [Ipc.State.waitAt, e] <;> rfl
  have h3 : ∀ u, s.waits.waitAt u = .fresh := fun u => by
    obtain ⟨b, e⟩ := hwt u
    rw [Waits.State.waitAt, e]; rfl
  have h4 : ∀ u v, s.waits.registrationAt u v = none := fun u v => by
    obtain ⟨b, e⟩ := hwt u
    rw [Waits.State.registrationAt, e]
    exact getD_replicate _ _ _
  have hkn : ∀ u, (s.waits.waitAt u).kind = .none := fun u => by rw [h3]; rfl
  have hhome : ∀ u, s.homeAt u ≠ none → u = h.slot.toNat := fun u hu => by
    rw [r.homeAt] at hu
    split at hu
    · assumption
    · exact absurd (getD_replicate _ _ _) hu
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := idle_calls (c := s.ipc) (own := s.homeAt)
    (fun i => (congrArg (fun l : List Ipc.Endpoint => l.getD i .cleared) hend).trans
      (getD_replicate _ _ _)) h1 h2
    (fun i => (congrFun hlend i).trans (BudgetLedger.composedInit_lentAt t le i))
  have hlc : s.ledger.state.table.capacity .thread = s.table.capacity .thread := hpo.2.1
  refine ⟨⟨⟨hL.1.1.1.1.1, w9, w7, hL.2.2.1.1.1.2.trans hlc, hL.2.2.1.1.2.1.trans hlc,
      hL.2.2.1.1.2.2.trans hlc, fun e h => ?_, fun e h => ?_, by rw [State.ipc, hdi]; rfl⟩,
      fun u _ v _ hu huv => ?_, c1, c2, c3, c4, c5, c6, c7, fun q _ e hq => ?_, fun u _ hu => ?_,
      fun u _ hu => ?_, fun u _ hu => ?_⟩,
    ⟨⟨hL.1.1.1.1.1, w10, w8, fun e h => ?_, fun e h => ?_, by rw [State.waits, hdl]; rfl⟩,
      idle_waits (fun i => (congrArg (fun l : List Waits.Notification => l.getD i .cleared)
        hnot).trans (getD_replicate _ _ _)) h3 h4 hdl⟩,
    ⟨w7.trans w8.symm, fun u _ => ?_⟩, fun u _ e h => ?_,
    fun u _ => ⟨fun h => ?_, fun h => ?_⟩, by rw [State.DispatchOwned, hdi]; rfl⟩
  · rw [State.ipc, hend] at h
    rw [List.eq_of_mem_replicate h]; rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 h
    have e : s.ipc.threads[u] = s.ipc.threadAt u := by
      simp [Ipc.State.threadAt, List.getD_eq_getElem?_getD, hu]
    rw [e]
    rcases hthr u with e | e <;> rw [e] <;> rfl
  · rw [hhome u hu, hhome v fun e => hu (by rw [e] at huv; simpa using huv)]
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
    have hk : s.caps.state.entry? q k = some e := hk
    have key : e = Entry.fresh ∨ ∃ r i k r', e = Creation.BootLayerLemmas.firstEntry
        (Capabilities.Composed.init t tables).state r i k r' ∧ (k = .process ∨ k = .thread) := by
      by_cases h5 : Capabilities.Key.entry q k ∈
          Creation.BootLayerLemmas.bootKeys i.toNat j.toNat
      · simp only [Creation.BootLayerLemmas.bootKeys, List.mem_cons, reduceCtorEq,
          Capabilities.Key.entry.injEq, List.not_mem_nil, or_false, false_or] at h5
        rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨_, _, _, _, Option.some.inj (hk.symm.trans hbt.process), .inl rfl⟩
        · exact .inr ⟨_, _, _, _, Option.some.inj (hk.symm.trans hbt.thread), .inr rfl⟩
      · have h6 := (hbt.outside.2.2.2.2.1 q k h5).symm.trans hk
        have h7 : tables.getD q [] ∈ tables := by
          refine Classical.byContradiction fun hx => ?_
          have : tables.getD q [] = [] := by
            rw [List.getD_eq_getElem?_getD] at hx ⊢
            cases hy : tables[q]? with
            | none => rfl
            | some y => rw [hy] at hx; exact absurd (List.mem_of_getElem? hy) hx
          change (tables.getD q [])[k]? = some e at h6
          rw [this] at h6; cases h6
        exact .inl (hfresh _ h7 e (List.mem_of_getElem? h6))
    rcases key with rfl | ⟨_, _, _, _, rfl, rfl | rfl⟩
    · rfl
    · rfl
    · rfl
  · simp [Ipc.State.InFlight, h2, Ipc.WaitRecord.fresh] at hu
  · simp [h1, Ipc.ReplyRecord.fresh] at hu
  · simp [h1, Ipc.ReplyRecord.fresh] at hu
  · rw [State.waits, hnot] at h
    rw [List.eq_of_mem_replicate h]; rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 h
    have e : s.waits.threads[u] = s.waits.threadAt u := by
      simp [Waits.State.threadAt, List.getD_eq_getElem?_getD, hu]
    obtain ⟨b, e'⟩ := hwt u
    rw [e, e']; rfl
  · rw [h2, Waits.State.ipcWait, Waits.State.ipcKind, h3]; rfl
  · rw [Waits.State.waitEntries, hkn] at h; cases h
  · rw [hkn] at h; cases h
  · rw [hkn] at h; cases h

end Krepi.Proofs.Lifecycle.BootPartsLemmas
