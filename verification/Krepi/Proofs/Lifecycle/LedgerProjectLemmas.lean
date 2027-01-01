module

public import Krepi.SpecProperties.Lifecycle.Align
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Lifecycle.DestroyLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.LinkLemmas
import Krepi.Proofs.Lifecycle.OrderLemmas
import Krepi.Proofs.Lifecycle.TableProjectLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the steps of the ends of processes and of destructions on the ledger

- `leave_ledger`: the end of a process leaves the capabilities, and takes on the ledger the steps
  of `leaveSteps`, with the dispatch that `LeaveProjectsLedger` asks for.
- `leave_projectsLedger`, `destroyStep_projectsLedger` and `others_project`: the whole of
  `LeaveProjectsLedger`, of `DestroyStepProjectsLedger` and of `OthersProject`.

All of it holds of any waits: `State.PartsHold` is no premise.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LedgerProjectLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.LedgerLemmas
open Krepi.Proofs.Lifecycle.CallLemmas Krepi.Proofs.Lifecycle.WaitLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.LeaveLemmas
open Krepi.Proofs.Lifecycle.DestroyLemmas

variable {s s' s1 s2 : State} {i w : Nat} {now : UInt64} {c : Cause} {x : Step}
  {l : List BudgetLedger.Action}

/-! ## Steps that end no delivered call -/

/-- A step that keeps the calls of the reply records ends no delivered call. -/
private theorem endedCalls_none (h : ∀ x, (s'.ipc.replyAt x).call = (s.ipc.replyAt x).call) :
    endedCalls s s' = [] :=
  List.filter_eq_nil_iff.2 fun x _ hx => by
    simp only [h, Bool.and_eq_true, beq_iff_eq] at hx
    cases hx.1.symm.trans hx.2

/-- The ledger and the dispatch after a step are those of the steps `l`. -/
private abbrev Projects (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) : Prop :=
  ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now

private theorem uncharged (h : charges l = false) : dispatchAfter s s' l now = s.dispatch := by
  rw [dispatchAfter_eq, h]
  cases s.dispatch <;> rfl

private theorem idle (hl : s'.ledger = s.ledger) (hd : s'.dispatch = s.dispatch) :
    Projects s s' [] now :=
  ⟨congrArg some hl.symm, hd.trans (Eq.symm (uncharged (by rfl)))⟩

/-- A step of phase 2 or 3 that ends no call. -/
private theorem unserved (hl : s'.ledger = s.ledger) (hd : s'.dispatch = s.dispatch)
    (h : ∀ x, (s'.ipc.replyAt x).call = (s.ipc.replyAt x).call) :
    Projects s s' ((servedEnds s s' w).flatMap (endSteps s · now)) now := by
  have e : servedEnds s s' w = [] := by
    simp only [servedEnds, endedCalls_none h, ite_self]
    split <;> rfl
  rw [e]
  exact idle hl hd

/-! ## The end of a process -/

/-- **The end of a process on the ledger**: it leaves the capabilities, the ledger takes the steps
of `leaveSteps` for the thread of the process, and the dispatch is that of these steps. -/
theorem leave_ledger (hs : s.Holds) (h : s.leave i c now false = .ok s') :
    s'.caps = s.caps ∧ ∃ t, s.threadOf (s.processRef i) = some t ∧
      ledgerAfter s.ledger (leaveSteps s s' t now) = some s'.ledger ∧
        s'.dispatch = if s.dispatch.any (·.thread == t) then none
          else dispatchAfter s s' (leaveSteps s s' t now) now := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  have hl := hs.1.1.2.2.2.2.2.2.1
  obtain ⟨-, t, s1, s2, ht, h1, h2, h3⟩ := leave_ok.1 h
  have ⟨R, hn, hc⟩ : LedgerRun s s1 ((endedCalls s s1).flatMap (endSteps s · now)) now ∧
      (((endedCalls s s1).flatMap (endSteps s · now)).length = 2 ↔
        charges ((endedCalls s s1).flatMap (endSteps s · now)) = true) ∧ s1.caps = s.caps := by
    have h1 : s.settle t now = .ok s1 ∨ s.cancel t = .ok s1 := by
      unfold State.endWait at h1
      split at h1 <;> first | exact .inl h1 | exact .inr h1
    rcases h1 with h1 | h1
    · have ⟨a, b⟩ := settle_run hb hl h1
      exact ⟨a, b, (congrArg State.caps (inner_calls hb hl (.inl h1)).frame :)⟩
    · obtain ⟨hf, -, -, -, hr⟩ := entries_keep (.inr (.inr (.inl ⟨_, h1⟩)))
      rw [endedCalls_none (s := s) (s' := s1) fun x =>
        (congrArg Ipc.ReplyRecord.call (hr x).1 :)]
      exact ⟨(LedgerRun.refl hb).congr (congrArg State.ledger hf :) (congrArg State.dispatch hf :)
        (congrArg State.threadRef hf :), by simp [charges], (congrArg State.caps hf :)⟩
  have D := removed_of_ok R.booked h2
  obtain ⟨hf, -, -, -, hr⟩ := entries_keep (.inr (.inl ⟨_, h3⟩))
  have e : endedCalls s s' = endedCalls s s1 := endedCalls_congr rfl (fun _ => rfl) fun x =>
    (congrArg Ipc.ReplyRecord.call (hr x).1 :).trans (congrArg (fun f => (f x).call) D.reply :)
  obtain ⟨g1, g2⟩ := R.remove hn D (m := leaveSteps s s' t now) (by simp only [leaveSteps, e])
  refine ⟨(congrArg State.caps hf :).trans ((congrArg State.caps D.frame :).trans hc), t, ht,
    g1.trans (congrArg some (congrArg State.ledger hf :).symm),
    (congrArg State.dispatch hf :).trans (g2.trans ?_)⟩
  rw [show dispatchAfter s s' (leaveSteps s s' t now) now = _ from
    (congrArg (fun u : State => dispatchAfter s u (leaveSteps s s' t now) now) hf :)]
  rfl

/-- A step on one process of a destruction takes a process from Alive only by its end. -/
private theorem alive_left (hs : s.Holds) (ho : s.occupied .process w = true)
    (h : Worked s s' w now x) (ha : (s.recordAt i).state = .alive)
    (hn : (s'.recordAt i).state ≠ .alive) : s.leave i .kill now false = .ok s' := by
  by_cases e : i = w
  · subst e
    cases h with
    | leave _ _ h => exact h
    | advance hd _ _ => rw [ha] at hd; cases hd
    | release hd _ => rw [ha] at hd; cases hd
  · refine absurd (Eq.trans ?_ ha) hn
    cases h with
    | leave _ _ h => exact congrArg Record.state ((OrderLemmas.left_acts hs h).records i e)
    | advance _ hq h =>
      exact congrArg Record.state ((OrderLemmas.advanced_acts hs ho hq h).1.records i e)
    | release _ R => exact (ReapLemmas.fields_of_unchained ((R.reads hs).records i e)).1

/-- **The steps of the ledger when a process leaves Alive** (`LeaveProjectsLedger`). -/
theorem leave_projectsLedger : LeaveProjectsLedger := by
  intro s s' x now i t hs hp hx h _ ha hn ht
  obtain ⟨c, h⟩ : ∃ c, s.leave i c now false = .ok s' := by
    have self : ∀ {p c z}, s.endSelf p c now false = .ok (s', z) →
        ∃ c, s.leave i c now false = .ok s' := fun {p _ _} h => by
      rcases endSelf_ok h with ⟨-, rfl⟩ | ⟨-, -, h⟩
      · exact absurd ha hn
      · by_cases e : i = p.slot.toNat
        · exact ⟨_, e ▸ h⟩
        · exact absurd ((congrArg Record.state
            ((OrderLemmas.left_acts hs h).records i e)).trans ha) hn
    cases x with
    | exit _ _ u =>
      obtain rfl : u = now := hx
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
      unfold State.exit at h'
      split at h'
      · cases h'
      · exact self h'
    | fault _ _ u =>
      obtain rfl : u = now := hx
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
      exact self h'
    | kill _ _ u =>
      obtain rfl : u = now := hx
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
      rcases kill_worked hs hp.2 h' rfl with ⟨-, rfl⟩ | ⟨-, ho, -, W⟩
      · exact absurd ha hn
      · exact ⟨_, alive_left hs ho W ha hn⟩
    | destroyStep _ u =>
      obtain rfl : u = now := hx
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
      obtain ⟨ho, -, W⟩ := destroyStep_worked hs hp h'
      exact ⟨_, alive_left hs ho W ha hn⟩
    | _ => exact False.elim hx
  obtain ⟨-, u, hu, g⟩ := leave_ledger hs h
  obtain rfl := Option.some.inj (hu.symm.trans ht)
  exact g

/-! ## The steps of a destruction -/

/-- A step of the drain that finds the endpoint drained writes nothing. -/
private theorem drained_same {ep b : ObjectRef} (h : s.drainStep ep now = .ok (s1, .drained b)) :
    s1.ledger = s.ledger ∧ s1.dispatch = s.dispatch ∧ s1.ipc.replyAt = s.ipc.replyAt := by
  obtain ⟨j, w, h', rfl⟩ := LinkLemmas.afterIpc_frame h
  obtain ⟨_, -, ⟨_, -, -, e⟩ | ⟨_, -, -, -, e⟩ | ⟨_, -, -, -, -, e⟩ | ⟨-, -, -, rfl, -⟩⟩ :=
    Ipc.IpcEntryLemmas.drainStep_ok h'
  · cases e
  · cases e
  · cases e
  · exact ⟨rfl, rfl, rfl⟩

/-- The drain of an object and its release write no reply record, and not the ledger. -/
private theorem released_same {d : Waits.DrainTarget} {a : Objects.Action}
    (h : s.drain d = .ok s1) (h' : s1.objectStep a = .ok s2) :
    s2.ledger = s.ledger ∧ s2.dispatch = s.dispatch ∧ s2.ipc.replyAt = s.ipc.replyAt := by
  obtain ⟨hf, -, -, -, hr⟩ := entries_keep (.inr (.inr (.inr (.inr (.inl ⟨_, _, h⟩)))))
  obtain ⟨_, -, -, -, -, rfl⟩ := KernelLemmas.objectStep_ok h'
  exact ⟨(congrArg State.ledger hf :), (congrArg State.dispatch hf :), funext fun x => (hr x).1⟩

/-- A step of phase 2 or 3 that leaves its cursor at the endpoint that it drains. -/
private theorem drain_ledger (hs : s.Holds) (ho : s.occupied .process w = true) {e : Nat}
    (he : s.occupied .endpoint e = true) {r : Ipc.DrainResult}
    (h : s.drainStep (s.refAt .endpoint e) now = .ok (s1, r)) {p : Progress}
    (hp : p = .endpoints e ∨ p = .bindings e) :
    Projects s (s1.setProgress w p)
      ((servedEnds s (s1.setProgress w p) w).flatMap (endSteps s · now)) now := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  have hl := hs.1.1.2.2.2.2.2.2.1
  have R := drainStep_run hb hl h
  rw [refAt_slot (occupied_lt he)] at R
  have hw : w < s1.processes.length := by
    have e : s1.processes = s.processes := (congrArg State.processes
      (inner_calls (t := 0) hb hl (.inr (.inl ⟨_, _, h⟩))).frame :)
    rw [e]
    exact Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have e1 : ((s1.setProgress w p).recordAt w).progress = some p := by
    simp only [State.setProgress, recordAt_modifyRecord hw, ↓reduceIte]
  have e2 : servedEnds s (s1.setProgress w p) w =
      if (s.ipc.endpointAt e).first = none then endedCalls s s1 else [] := by
    unfold servedEnds
    rw [e1]
    rcases hp with rfl | rfl <;> rfl
  rw [e2]
  have R := R.congr (s'' := s1.setProgress w p) rfl rfl rfl
  exact ⟨R.steps, R.dispatchAfter⟩

/-- **The steps of the ledger of a step on one process of a destruction** that is not alive, in
the form of `DestroyStepProjectsLedger`. -/
private theorem worked_ledger (hs : s.Holds) (ho : s.occupied .process w = true)
    (h : Worked s s' w now x) (ha : (s.recordAt w).state ≠ .alive) :
    Projects s s' (if (s.recordAt w).state = .dead then
        (s.threadOf (s.processRef w)).toList.map fun t => .reap (s.threadRef t) now
      else match (s.recordAt w).progress with
        | some (.endpoints _) | some (.bindings _) =>
          (servedEnds s s' w).flatMap (endSteps s · now)
        | some (.table next) =>
          if (batchAt s w next).any (·.revocation == .removing) then []
          else replySteps now (s.putCaps s'.caps) (((batchAt s w next).filter
            (·.kind == .reply)).map fun e => (e.object, e.badge))
        | _ => []) now := by
  have owned : ∀ {n c e}, scan n c (s.ownedBy (s.processRef w) .endpoint) = some e →
      s.occupied .endpoint e = true := fun h =>
    congrArg Option.isSome (beq_iff_eq.1 (scan_some.1 h).2.2.2.1)
  have bound : ∀ {t n c e}, scan n c (s.boundElsewhere (s.processRef w) t) = some e →
      s.occupied .endpoint e = true := fun h =>
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (scan_some.1 h).2.2.2.1).1).1
  cases h with
  | leave h => exact absurd h ha
  | release hd R =>
    rw [ite_eq_left hd, R.found.thread]
    refine ⟨?_, (congrArg State.dispatch R.state :).trans (Eq.symm (uncharged (by rfl)))⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, ledgerAfter, R.ledger]
  | advance hd hq h =>
    rw [ite_eq_right (by rw [hd]; decide), hq]
    cases h with
    | devices | notifications _ | asid _ _ | tables | frame _ | framesDone _ | release _ | dead =>
      exact idle rfl rfl
    | endpoints _ | bindings _ _ => exact unserved rfl rfl fun _ => rfl
    | endpointMore hf h => exact drain_ledger hs ho (owned hf) h (.inl rfl)
    | bindingMore _ hf h => exact drain_ledger hs ho (bound hf) h (.inr rfl)
    | endpointDrained _ h1 h2 h3 =>
      obtain ⟨a1, a2, a3⟩ := drained_same h1
      obtain ⟨b1, b2, b3⟩ := released_same h2 h3
      exact unserved (b1.trans a1) (b2.trans a2) fun x =>
        congrArg (fun f => (f x).call) (b3.trans a3)
    | bindingDrained _ _ h =>
      obtain ⟨a1, a2, a3⟩ := drained_same h
      exact unserved a1 a2 fun x => congrArg (fun f => (f x).call) a3
    | notification _ h1 h2 =>
      obtain ⟨b1, b2, -⟩ := released_same h1 h2
      exact idle b1 b2
    | table h => exact TableProjectLemmas.table_projects_ledger hs ho h

/-- **The steps of a destruction on the ledger** (`DestroyStepProjectsLedger`). -/
theorem destroyStep_projectsLedger : DestroyStepProjectsLedger := fun _ _ _ _ _ hs hq h ha =>
  have ⟨ho, _, W⟩ := destroyStep_worked hs hq h
  worked_ledger hs ho W ha

/-! ## The other calls -/

private theorem link_same (s : State) (a b : Nat) : (s.link a b).caps = s.caps ∧
    (s.link a b).ledger = s.ledger ∧ (s.link a b).dispatch = s.dispatch := by
  unfold State.link
  cases (s.recordAt b).lastChild <;> exact ⟨rfl, rfl, rfl⟩

/-- **The other calls are no step** (`OthersProject`). -/
theorem others_project : OthersProject := by
  intro s hs
  refine ⟨fun p owner => ?_, fun s' h => ?_, fun c hd now s' step _ h p hp => ?_, fun s' h => ?_,
    fun s' h => ?_⟩
  · cases owner with
    | kernel => exact ⟨rfl, rfl, rfl⟩
    | process o => exact link_same (s.modifyRecord p.slot.toNat fun _ => .new) _ _
  · have self : ∀ {p c now z}, s.endSelf p c now false = .ok (s', z) → s'.caps = s.caps :=
      fun h => by
      rcases endSelf_ok h with ⟨-, rfl⟩ | ⟨-, -, h⟩
      · rfl
      · exact (leave_ledger hs h).1
    rcases h with ⟨x, hx, -, h⟩ | ⟨x, hx, -, h⟩ <;> cases x <;> cases hx <;>
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
    · unfold State.exit at h'
      split at h'
      · cases h'
      · exact self h'
    · exact self h'
  · unfold State.kill at h
    obtain ⟨_, hl, h⟩ := exc_bind_ok.1 h
    obtain rfl := Except.ok.inj (hp.symm.trans hl)
    cases hr : s.isRoot p with
    | true =>
      simp only [hr, ↓reduceIte] at h
      obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    | false =>
      cases hst : (s.recordAt p.slot.toNat).state with
      | alive =>
        simp only [hr, hst, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, -, h, -⟩ := killed_ok.1 h
        exact ⟨fun _ => (leave_ledger hs h).1, fun h => h.elim nofun nofun⟩
      | dying => exact ⟨fun h => absurd rfl h, fun h => h.elim nofun nofun⟩
      | dead =>
        simp only [hr, hst, Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
        exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨x, hx, -, h⟩ := h
    cases x with
    | watch c hd hn bits =>
      rcases (watch_ok h rfl rfl).2.2.2 with ⟨-, _, -, rfl⟩ | ⟨-, h⟩
      · exact ⟨rfl, rfl, rfl⟩
      · have F := (entries_keep (.inl ⟨_, _, h⟩)).1
        exact ⟨(congrArg State.caps F :), (congrArg State.ledger F :),
          (congrArg State.dispatch F :)⟩
    | _ => cases hx
  · obtain ⟨x, hx, -, h⟩ := h
    cases x with
    | acknowledge p =>
      obtain ⟨⟨_, _⟩, h', rfl⟩ := ipc_map_ok.1 h
      cases (AcknowledgeLemmas.acknowledge_ok hs h').2 <;> exact ⟨rfl, rfl⟩
    | _ => cases hx

end Krepi.Proofs.Lifecycle.LedgerProjectLemmas
