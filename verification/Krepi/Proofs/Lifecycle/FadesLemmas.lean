module

public import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
public import Krepi.Proofs.Lifecycle.CallLemmas
public import Krepi.Proofs.Lifecycle.WaitLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.EndDeliveredLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Waits.WaitEndLemmas
import Krepi.Proofs.Waits.WaitEntryLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the inner steps of an entry, composed

An entry runs functions of the IPC and waits components one after the other. This module says what
a run of them leaves, and how the invariants follow.

- **From a state whose ledger has its invariants (`Booked`).** `Inner s s'`: what each of these
  functions leaves of the state and of the ledger. It holds of each of them (`inner_calls`, which
  asks for the length of the list of threads too, `inner_waits`, `inner_notify`, `inner_removed`)
  and of one after another (`Inner.trans`). It gives `Acts` and `State.LayersHold`, and so the nine
  invariants that read no wait.
- **From a state that is `Synced`.** `Ends.fades`, `fades_removed` and `fades_unpaused` give `Fades`
  of each, and `Fades.trans` composes. `cleared_kept` and `removed_of_idle` are what the other
  three invariants ask for besides; `swept_early` is the last one for a process before phase 2.

`Keeps s s'` says what a registered entry keeps: the nine invariants always, and the twelve from a
state that satisfies `State.PartsHold`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.FadesLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.SpecProperties.Lifecycle (named)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Ipc.IpcEntryLemmas
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas (Sheds)
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.LinkLemmas
open Krepi.Proofs.Lifecycle.CallLemmas Krepi.Proofs.Lifecycle.EndsLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas

variable {s s' s1 : State} {l : List Ending} {i k t : Nat} {now : UInt64} {wake : Bool}

/-! ## The functions that an entry runs, without a premise on the waits -/

/-- What a function of the IPC or waits component that an entry runs leaves, from a state whose
ledger has its invariants: these invariants (`booked`); all but the threads, the waits, the
endpoints, the notifications, the ledger and the dispatch; the relations of the ledger, in which
loans only end; no new current thread; and the words of the slots without a notification. -/
structure Inner (s s' : State) : Prop where
  frame : { s' with
    ledger := s.ledger, endpoints := s.endpoints, threads := s.threads, dispatch := s.dispatch
    notifications := s.notifications, waiting := s.waiting, deadlines := s.deadlines } = s
  length : s'.threads.length = s.threads.length
  booked : Booked s'
  ledgerTable : s'.ledger.state.table = s.ledger.state.table
  creator : s'.ledger.creator = s.ledger.creator
  source : ∀ x, (s.ledger.state.recordAt x).source = none →
    (s'.ledger.state.recordAt x).source = none
  current : ∀ x, s'.isCurrent x = true → s.isCurrent x = true
  words : ∀ k, s.occupied .notification k = false →
    (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word

/-- No step. -/
theorem Inner.refl (h : Booked s) : Inner s s :=
  ⟨rfl, rfl, h, rfl, rfl, fun _ => id, fun _ => id, fun _ _ => rfl⟩

/-- One step after another. -/
theorem Inner.trans (h : Inner s s1) (h' : Inner s1 s') : Inner s s' where
  frame := (congrArg (fun x : State => { x with
    ledger := s.ledger, endpoints := s.endpoints, threads := s.threads, dispatch := s.dispatch
    notifications := s.notifications, waiting := s.waiting, deadlines := s.deadlines })
    h'.frame).trans h.frame
  length := h'.length.trans h.length
  booked := h'.booked
  ledgerTable := h'.ledgerTable.trans h.ledgerTable
  creator := h'.creator.trans h.creator
  source x e := h'.source x (h.source x e)
  current x e := h.current x (h'.current x e)
  words k e := (h'.words k ((congrArg (fun x : State => x.occupied .notification k)
    h.frame :).trans e)).trans (h.words k e)

private theorem afterIpc_words {α : Type} {r : Except Ipc.IpcError (Ipc.State × α)}
    {o : Waits.Outcome} {a : α} (h : s.afterIpc r o = .ok (s', a)) (k : Nat) :
    (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word := by
  have fold : ∀ (l : List Nat) (w w' : Waits.State), l.foldlM (fun w t =>
      ((w.complete (w.threadRef t) (w.waitAt t).generation o).map (·.1)).mapError
        fun _ => Error.broken .waits) w = .ok w' →
      (w'.notificationAt k).word = (w.notificationAt k).word := fun l => by
    induction l with
    | nil => intro w w' h; cases h; rfl
    | cons t l ih =>
      intro w w' h
      obtain ⟨w1, h1, h2⟩ := exc_bind_ok.1 h
      simp only [exc_mapError_ok, ipc_map_ok] at h1
      obtain ⟨⟨_, b⟩, h1, rfl⟩ := h1
      refine (ih _ _ h2).trans ?_
      obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := Waits.WaitEntryLemmas.complete_ok h1
      · exact Waits.WaitEndLemmas.endWait_word ..
      · rfl
  unfold State.afterIpc at h
  obtain ⟨⟨i, b⟩, -, h⟩ := exc_bind_ok.1 h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨w, hw, h⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok, Prod.mk.injEq] at h
  rw [← h.1]
  exact (fold _ _ _ hw :)

private theorem inner_run {α : Type} {r : Except Ipc.IpcError (Ipc.State × α)}
    {o : Waits.Outcome} {a : α} {m : List BudgetLedger.Action} (h : s.afterIpc r o = .ok (s', a))
    (hl : ∀ i, r = .ok (i, a) → i.threads.length = s.threads.length) (R : LedgerRun s s' m now) :
    Inner s s' where
  frame := by obtain ⟨i, w, -, rfl⟩ := afterIpc_frame h; rfl
  length := by obtain ⟨i, w, e, rfl⟩ := afterIpc_frame h; exact hl i e
  booked := R.booked
  ledgerTable := R.table
  creator := R.creator
  source := R.source
  current x hx := by
    unfold State.isCurrent at hx ⊢
    rw [R.dispatch] at hx
    cases hd : s.dispatch with
    | none => simp [hd] at hx
    | some d => revert hx; rw [hd]; cases charges m <;> exact id
  words k _ := afterIpc_words h k

private theorem delivered_length {i j : Ipc.State} {c : Nat} {r p} (h :
    i.endDelivered c r p wake now = .ok j) : j.threads.length = i.threads.length := by
  obtain ⟨u, hu, rfl⟩ := endDelivered_ok h
  rw [Ipc.EndDeliveredLemmas.endTail_eq]
  simp only [Ipc.EndQueuedLemmas.wakeTail_frame, Ipc.EndQueuedLemmas.modifyReply_frame,
    (Ipc.IpcLedgerLemmas.withdrawChain_frame hu).2.2.1]

private theorem receive_length (i : Ipc.State) (c : Nat) (r p) :
    (i.endReceive c r p wake).threads.length = i.threads.length := by
  rw [Ipc.EndReceiveLemmas.endReceive_eq]
  simp only [Ipc.EndQueuedLemmas.wakeTail_frame, Ipc.EndQueuedLemmas.modifyReply_frame]
  rfl

/-- The functions of the IPC component that an entry runs are such steps. -/
theorem inner_calls (hb : Booked s) (hl : s.threads.length = s.table.capacity .thread)
    (h : s.settle t now = .ok s' ∨ (∃ ep r, s.drainStep ep now = .ok (s', r)) ∨
      ∃ c g, s.replyDeleted c g now = .ok s') : Inner s s' := by
  rcases h with h | ⟨ep, r, h⟩ | ⟨c, g, h⟩
  · have R := (settle_run hb hl h).1
    obtain ⟨⟨_, a⟩, h1, rfl⟩ := ipc_map_ok.1 h
    refine inner_run h1 (fun i e => ?_) R
    obtain ⟨c, -, ⟨-, rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := settle_ok e
    · exact (Ipc.PropStepLemmas.endQueued_frame ..).2.2.2.1
    · exact delivered_length h
    · exact receive_length ..
    · rfl
  · refine inner_run h (fun i e => ?_) (drainStep_run hb hl h)
    obtain ⟨k, -, ⟨_, -, rfl, -⟩ | ⟨_, -, -, rfl, -⟩ | ⟨_, -, -, -, h, -⟩ | ⟨-, -, -, rfl, -⟩⟩ :=
      drainStep_ok e
    · exact receive_length ..
    · exact (Ipc.PropStepLemmas.endQueued_frame ..).2.2.2.1
    · exact delivered_length h
    · rfl
  · have R := replyDeleted_run hb hl h
    obtain ⟨⟨_, a⟩, h1, rfl⟩ := ipc_map_ok.1 h
    refine inner_run h1 (fun i e => ?_) R
    obtain ⟨rfl, -⟩ | ⟨c, -, -, -, h, -⟩ := replyDeleted_ok e
    · rfl
    · exact delivered_length h

private theorem inner_entry (hb : Booked s) (h : (∃ n bits, s.signal n bits = .ok s') ∨
      (∃ ws, s.notify ws = .ok s') ∨ (∃ t, s.cancel t = .ok s') ∨
      (∃ t e, s.unpause t e = .ok s') ∨ (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s')
    (hw : ∀ k, s.occupied .notification k = false →
      (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word) : Inner s s' := by
  obtain ⟨hf, ⟨hl, -, -⟩, -⟩ := entries_keep h
  have e1 : s'.ledger = s.ledger := (congrArg State.ledger hf :)
  have e2 : s'.isCurrent = s.isCurrent := (congrArg State.isCurrent hf :)
  exact ⟨(congrArg (fun x : State => { x with
      ledger := s.ledger, endpoints := s.endpoints, dispatch := s.dispatch }) hf :), hl,
    by obtain ⟨h1, h2, h3⟩ := hb; exact ⟨e1 ▸ h1, e1 ▸ h2, e1 ▸ h3⟩, by rw [e1], by rw [e1],
    fun _ => by rw [e1]; exact id, fun _ => by rw [e2]; exact id, hw⟩

/-- The functions of the waits component but the signals are such steps. -/
theorem inner_waits (hb : Booked s) (h : (∃ t, s.cancel t = .ok s') ∨
    (∃ t e, s.unpause t e = .ok s') ∨ (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') : Inner s s' :=
  inner_entry hb (.inr (.inr h)) fun k _ => words_keep h k

/-- A signal is such a step: it changes the word of a notification that is there. -/
theorem inner_signal (hb : Booked s) {n : ObjectRef} {bits : UInt64}
    (h : s.signal n bits = .ok s') : Inner s s' := by
  refine inner_entry hb (.inl ⟨n, bits, h⟩) fun k ho => ?_
  obtain ⟨⟨s1, o⟩, h1, rfl⟩ := ipc_map_ok.1 h
  have key : ∀ w o, s.waits.signal (.reference n) bits = .ok (w, o) →
      (w.notificationAt k).word = (s.waits.notificationAt k).word := fun w o e => by
    obtain ⟨j, hj, -, -, hw⟩ := Waits.WaitEntryLemmas.signal_ok e
    have hj : s.waits.resolveNotification n = .ok j := hj
    obtain rfl := (Waits.WaitStateLemmas.resolveNotification_ok hj).1
    have hn : named s .notification n = true := by
      rw [named_eq (k := .notification) rfl]
      unfold Waits.State.resolveNotification at hj
      split at hj
      · rename_i x hx
        have hx : s.table.resolve n .notification = .ok x := hx
        rw [hx]; rfl
      · cases hj
    have note : ∀ (w : Waits.State) f, (w.modifyNotification n.slot.toNat f).notificationAt k =
        w.notificationAt k := fun w f => by
      rw [Waits.WaitStateLemmas.notificationAt_modifyNotification, ite_eq_right]
      rintro ⟨rfl, -⟩
      exact absurd ((refAt_of_named hn).2.2.symm.trans ho) (by simp)
    rcases hw with ⟨u, -, rfl, -⟩ | ⟨u, -, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · rw [note, Waits.WaitEndLemmas.endWait_word, Waits.State.addBits, note]
    · rw [Waits.WaitEndLemmas.endWait_word, Waits.State.addBits, note]
    · rw [Waits.State.addBits, note]
  rcases afterCompletion_ok.1 h1 with ⟨w, e, rfl, -⟩ | ⟨w, x, e, -, -, rfl⟩ <;>
    exact (key _ _ e :)

/-- The death notifications are such a step. -/
theorem inner_notify : ∀ (ws : List (Option Registration)) {s : State}, Booked s →
    s.notify ws = .ok s' → Inner s s'
  | [], _, hb, h => by cases h; exact .refl hb
  | w :: ws, s, hb, h => by
    obtain ⟨s1, h1, h2⟩ := exc_bind_ok.1 h
    have g : Inner s s1 := by
      cases w with
      | none => cases h1; exact .refl hb
      | some r =>
        simp only [State.notifyOne] at h1
        split at h1
        · exact inner_signal hb h1
        · cases h1; exact .refl hb
    exact g.trans (inner_notify ws g.booked h2)

/-- The removal of a thread is such a step. -/
theorem inner_removed (h : Removed s s' t now) : Inner s s' where
  frame := congrArg (fun x : State => { x with
    endpoints := s.endpoints, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }) h.frame
  length := h.length
  booked := h.booked
  ledgerTable := h.table
  creator := h.creator
  source x hx := by
    have e := h.steps
    cases hd : s.dispatch.toList.filter (·.thread == t) with
    | nil => rw [hd] at e; rw [← Option.some.inj e]; exact hx
    | cons d m =>
      obtain rfl : m = [] := by
        cases hs : s.dispatch with
        | none => rw [hs] at hd; cases hd
        | some _ =>
          rw [hs, Option.toList_some, List.filter_cons, List.filter_nil] at hd
          split at hd <;> cases hd
          rfl
      rw [hd] at e
      simp only [List.map_cons, List.map_nil, SpecProperties.Lifecycle.ledgerAfter] at e
      split at e
      · rename_i b hb
        rw [← Option.some.inj e]
        exact ((BudgetLedger.account_state hb).2.2.2.2.2.1 x).2.trans hx
      · cases e
  current x hx := by
    unfold State.isCurrent at hx ⊢
    rw [h.dispatch] at hx
    split at hx
    · cases hx
    · exact hx
  words k _ := (congrArg (fun x : State => (x.waits.notificationAt k).word) h.frame :)

/-- Such a step is one on any record. -/
theorem Inner.acts (h : Inner s s') (i : Nat) : Acts s s' i :=
  acts_of_processes (s' := s') (congrArg State.table h.frame :)
    (congrArg State.homes h.frame :) (congrArg State.processes h.frame :) h.creator h.ledgerTable
    (congrArg State.staged h.frame :) i

/-- Such a step keeps the invariants of the layers below. -/
theorem Inner.layers (h : Inner s s') (hl : s.LayersHold) : s'.LayersHold := by
  have hc : s'.caps = s.caps := (congrArg State.caps h.frame :)
  have hv : s'.vm = s.vm := (congrArg State.vm h.frame :)
  have ht : s'.table = s.table := (congrArg State.table h.frame :)
  obtain ⟨l1, l2, -, l4, l5, -, l7⟩ := hl
  exact ⟨hc ▸ l1, hc ▸ l2, ⟨h.booked.wellFormed, h.booked.holds⟩, hv ▸ l4, hc ▸ l5,
    h.booked.root, by rw [ht]; exact l7⟩

/-! ## The relation `Fades` -/

/-- No step. -/
theorem Fades.refl (s : State) : Fades s s :=
  fades_of_sheds (acts_of_sheds (Sheds.refl _) rfl rfl rfl rfl rfl 0) (Sheds.refl _)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => .inl rfl) id

/-- One step after another. -/
theorem Fades.trans (h : Fades s s1) (h' : Fades s1 s') : Fades s s' where
  roles := SameRoles.trans h.roles h'.roles
  alive p e := h.alive p (h'.alive p e)
  lengths := ⟨h'.lengths.1.trans h.lengths.1, h'.lengths.2.1.trans h.lengths.2.1,
    h'.lengths.2.2.1.trans h.lengths.2.2.1, h'.lengths.2.2.2.trans h.lengths.2.2.2⟩
  run x := by
    rcases h'.run x with e | e | e | e | ⟨k, e⟩
    · exact (h.run x).imp e.trans (Or.imp_left e.trans)
    · exact .inr (.inl e)
    · refine .inr (.inr (.inl ?_))
      unfold State.schedulable at e ⊢
      rw [(SameRoles.reads h.roles).2.1] at e
      obtain ⟨p, hp, e⟩ := (Option.any_eq_true _ _).1 e
      exact (Option.any_eq_true _ _).2 ⟨p, hp, h.alive p e⟩
    · exact .inr (.inr (.inr (.inl ((h.calls x).elim (fun g => g ▸ e) fun g => absurd g e))))
    · exact .inr (.inr (.inr (.inr ⟨k, h.receiver k x e⟩)))
  current x e := h.current x (h'.current x e)
  waits x := ⟨(h'.waits x).1 ∘ (h.waits x).1, (h'.waits x).2 ∘ (h.waits x).2⟩
  ipcWaits x := ⟨(h'.ipcWaits x).1 ∘ (h.ipcWaits x).1, (h'.ipcWaits x).2 ∘ (h.ipcWaits x).2⟩
  calls x := (h'.calls x).elim (fun e => (h.calls x).imp e.trans e.trans) .inr
  through x e := by
    obtain ⟨a, b⟩ := h'.through x e
    obtain ⟨c, d⟩ := h.through x (a ▸ e)
    exact ⟨a.trans c, b.trans d⟩
  serving x e := h'.serving x (h.serving x e)
  source x e := h'.source x (h.source x e)
  lent x e := h'.lent x (h.lent x e)
  receiver k x e := h.receiver k x (h'.receiver k x e)
  first k e := h'.first k (h.first k e)
  queue k x e := h.queue k x (h'.queue k x e)
  bound k e := by
    obtain ⟨a, b, c⟩ := h'.bound k e
    obtain ⟨a', b', c'⟩ := h.bound k a
    exact ⟨a', b.trans b', c.trans c'⟩
  owners q k o e := h.owners q k o (h'.owners q k o e)

/-- The write of a record that keeps its links and does not make the process alive. -/
theorem fades_record (s : State) (i : Nat) {f : Record → Record}
    (hf : ∀ r : Record, (f r).firstChild = r.firstChild ∧ (f r).lastChild = r.lastChild ∧
      (f r).previousSibling = r.previousSibling ∧ (f r).nextSibling = r.nextSibling)
    (ha : ((s.modifyRecord i f).recordAt i).state = .alive → (s.recordAt i).state = .alive) :
    Fades s (s.modifyRecord i f) :=
  fades_of_sheds (acts_modifyRecord s i hf) (Sheds.refl _) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun _ => .inl rfl) ha

/-- A write of records keeps the state `Synced` when the process of no thread that waits has left
Alive by it. -/
theorem synced_processes (h : Synced s) {ps : List Record}
    (ha : ∀ x p, (s.waits.waitAt x).kind ≠ .none → s.homeAt x = some p → s.live p = true →
      (s.recordAt p.slot.toNat).state = .alive →
        (ps.getD p.slot.toNat .cleared).state = .alive) : Synced { s with processes := ps } := by
  refine ⟨h.table, h.sizes, h.calls, h.live, h.waits, h.aligned, h.owned, h.pools, h.ledger,
    fun x hx => ?_⟩
  obtain ⟨p, hp, e⟩ := (Option.any_eq_true _ _).1 (h.alive x hx)
  refine (Option.any_eq_true _ _).2 ⟨p, hp, ?_⟩
  simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at e ⊢
  exact ⟨e.1, ha x p hx hp e.1 e.2⟩

private theorem loan (h : Synced s) {x v : Nat} (hv : s.ledger.lentAt x = some v) :
    (s.ipc.replyAt v).serving = some x := by
  obtain ⟨-, -, -, -, -, -, hS, hL, -⟩ := h.calls.2
  have hx : x < s.ipc.threadCapacity := Nat.lt_of_lt_of_eq
    (BudgetLedger.sameTable_lentAt_lt hv) (h.ledger.1.2.2.trans h.pools.2.1)
  have e := hL x hx
  rw [show s.ipc.ledger.lentAt x = some v from hv] at e
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at e
  rw [← e.2]
  exact (hS x hx).2 e.1

/-- What such a step leaves of the roles and of the objects. -/
private theorem Inner.same (h : Inner s s') : SameRoles s s' ∧ s'.alive = s.alive ∧
    s'.occupied = s.occupied ∧ s'.refAt = s.refAt ∧ s'.ownerAt = s.ownerAt :=
  ⟨sameRoles_of_table (congrArg State.table h.frame :) (congrArg State.homes h.frame :),
    (congrArg State.alive h.frame :), (congrArg State.occupied h.frame :),
    (congrArg State.refAt h.frame :), (congrArg State.ownerAt h.frame :)⟩

/-- **Ends of waits fade**, with what `Inner` says of the ledger and of the dispatch. -/
theorem Ends.fades (hs : Synced s) (hs' : Synced s') (h : Ends s s' l) (n : Inner s s') :
    Fades s s' := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := n.same
  have hc := (SameRoles.reads m1).1
  have hk := fun x => kind_of_aligned hs.aligned x
  have hk' := fun x => kind_of_aligned hs'.aligned x
  have hp : ∀ {u : State}, Synced u → ∀ x, (u.ipc.waitAt x).pause = (u.waits.waitAt x).pause :=
    fun hu x => congrArg Ipc.WaitRecord.pause (aligned_all hu.aligned x)
  have waits : ∀ x, ((s.waits.waitAt x).kind = .none → (s'.waits.waitAt x).kind = .none) ∧
      ((s.waits.waitAt x).pause = none → (s'.waits.waitAt x).pause = none) := fun x => by
    rcases Ends.slot h x with K | ⟨e, -, rfl, E⟩
    · exact ⟨(SlotKept.kind K).1.trans, (SlotKept.kind K).2.trans⟩
    · exact ⟨fun _ => (SlotEnded.kind E).1, fun _ => (SlotEnded.kind E).2⟩
  refine
    { roles := m1
      alive := fun p => by rw [m2]; exact id
      lengths := ⟨n.length, hs'.sizes.2.1.trans ((hc ▸ rfl : _ = _).trans hs.sizes.2.1.symm),
        hs'.sizes.2.2.1.trans ((hc ▸ rfl : _ = _).trans hs.sizes.2.2.1.symm),
        hs'.sizes.2.2.2.trans ((hc ▸ rfl : _ = _).trans hs.sizes.2.2.2.symm)⟩
      run := fun x => ?_
      current := n.current
      waits := waits
      ipcWaits := fun x => ⟨fun e => (hk' x).1.2 ((waits x).1 ((hk x).1.1 e)), fun e =>
        (hp hs' x).trans ((waits x).2 ((hp hs x).symm.trans e))⟩
      calls := fun x => (Ends.slot h x).imp (fun K => (SlotKept.call K).1)
        fun ⟨e, _, hx, E⟩ => hx ▸ E.call.1
      through := fun x hx => ?_
      serving := fun x e => by rw [h.serving x, e]; rfl
      source := n.source
      lent := fun x hx => ?_
      receiver := fun k x e => by
        rw [h.receivers k] at e; exact (Option.filter_eq_some_iff.1 e).1
      first := fun k e => ?_
      queue := fun k x e => by rw [h.calls k] at e; exact (List.mem_filter.1 e).1
      bound := fun k e => ⟨m3 ▸ e, by rw [m4], h.bound k⟩
      owners := fun q k o => by rw [m5]; exact id }
  · rcases Ends.slot h x with K | ⟨e, -, rfl, E⟩
    · exact .inl K.run
    · by_cases hw : e.woken = true
      · exact .inr (.inr (.inl (hs.alive _ E.pending.1)))
      · exact .inl (E.run.trans (ite_eq_right hw))
  · rcases Ends.slot h x with K | ⟨e, -, rfl, E⟩
    · have a := (SlotKept.kind K).1
      refine ⟨?_, ?_⟩
      · cases hv : (s'.ipc.waitAt x).kind with
        | call => exact ((hk x).2.1.2 (a.symm.trans ((hk' x).2.1.1 hv))).symm
        | receive => exact ((hk x).2.2.2 (a.symm.trans ((hk' x).2.2.1 hv))).symm
        | _ => rw [hv] at hx; cases hx
      · rw [aligned_all hs'.aligned, aligned_all hs.aligned]
        exact (congrArg (fun r : Waits.WaitRecord => r.source.getD ⟨0, 0, 0⟩) K.record :)
    · rw [(hk' _).1.2 (SlotEnded.kind E).1] at hx; cases hx
  · cases hv : s'.ledger.lentAt x with
    | none => rfl
    | some v =>
      have h1 := (BudgetLedger.sameTable_loanOk_some hs'.ledger.1 hs'.ledger.2.2.2.2 hv).2
      have h2 : (s.ledger.state.recordAt v).source ≠ none := fun e => by
        rw [n.source v e] at h1; cases h1
      obtain ⟨src, h3⟩ := Option.ne_none_iff_exists'.1 h2
      obtain ⟨y, -, hy, -⟩ := BudgetLedger.reap_lender hs.ledger.2.2.2.2 (Nat.lt_of_lt_of_eq
        (BudgetLedger.sameTable_source_lt h2) hs.ledger.1.1.2) h3
      have e : (s.ipc.replyAt v).serving = some x := by
        have e := loan hs' hv
        rw [h.serving v] at e; exact (Option.filter_eq_some_iff.1 e).1
      obtain rfl := Option.some.inj ((loan hs hy).symm.trans e)
      exact absurd (hx.symm.trans hy) (by simp)
  · have hq : s'.ipc.queue k = [] := by
      rw [h.calls k, Ipc.State.queue, e, Ipc.IpcStateLemmas.queueFrom_none]; rfl
    by_cases hlt : k < s'.ipc.table.capacity .endpoint
    · exact (Ipc.QueueLemmas.queueOk_of_linked (hs'.calls.2.2.2.1.1 k hlt)).first.trans
        (by rw [hq]; rfl)
    · rw [Ipc.IpcStateLemmas.endpointAt_of_le
        (Nat.le_trans (Nat.le_of_eq hs'.calls.1.2.1) (Nat.le_of_not_lt hlt))]; rfl

/-- A step that ends no wait and no call fades, when it only ends pauses, and it blocks a thread or
makes ready one that may be. -/
private theorem Inner.fades (h : Inner s s') (he : s'.endpoints = s.endpoints)
    (hl : s'.waiting.length = s.waiting.length ∧ s'.notifications = s.notifications)
    (hq : ∀ k, s'.ipc.queue k = s.ipc.queue k) (hr : ∀ x, s'.ipc.replyAt x = s.ipc.replyAt x)
    (hn : s'.ledger.lentAt = s.ledger.lentAt)
    (hw : ∀ x, s'.waits.waitAt x = s.waits.waitAt x ∨
      s'.waits.waitAt x = { s.waits.waitAt x with pause := none })
    (hi : ∀ x, s'.ipc.waitAt x = s.ipc.waitAt x ∨
      s'.ipc.waitAt x = { s.ipc.waitAt x with pause := none })
    (run : ∀ x, (s'.ipc.threadAt x).run = (s.ipc.threadAt x).run ∨
      (s'.ipc.threadAt x).run = .blocked ∨ s.schedulable x = true) : Fades s s' := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.same
  have e : s'.ipc.endpointAt = s.ipc.endpointAt :=
    congrArg (fun l : List Ipc.Endpoint => fun k => l.getD k .cleared) he
  exact
    { roles := m1
      alive := fun p => by rw [m2]; exact id
      lengths := ⟨h.length, hl.1, by rw [he], by rw [hl.2]⟩
      run := fun x => (run x).imp_right (Or.imp_right .inl)
      current := h.current
      waits := fun x => by rcases hw x with e | e <;> rw [e] <;> simp
      ipcWaits := fun x => by rcases hi x with e | e <;> rw [e] <;> simp
      calls := fun x => .inl (by rw [hr])
      through := fun x _ => by rcases hi x with e | e <;> rw [e] <;> exact ⟨rfl, rfl⟩
      serving := fun x => by rw [hr]; exact id
      source := h.source
      lent := fun x => by rw [hn]; exact id
      receiver := fun k x => by rw [e]; exact id
      first := fun k => by rw [e]; exact id
      queue := fun k x => by rw [hq]; exact id
      bound := fun k ho => ⟨m3 ▸ ho, by rw [m4], by rw [e]⟩
      owners := fun q k o => by rw [m5]; exact id }

/-- The removal of a thread keeps the queues of the endpoints. -/
theorem queue_removed (h : Removed s s' t now) (k : Nat) : s'.ipc.queue k = s.ipc.queue k := by
  unfold Ipc.State.queue
  rw [show s'.ipc.endpointAt = s.ipc.endpointAt from
    (congrArg (fun u : State => u.ipc.endpointAt) h.frame :),
    show s'.ipc.threadCapacity = s.ipc.threadCapacity from
      (congrArg (fun u : State => u.table.capacity .thread) h.frame :)]
  exact Ipc.IpcStateLemmas.queueFrom_congr (congrFun h.wait) _ _

/-- The removal of a thread fades. -/
theorem fades_removed (h : Removed s s' t now) : Fades s s' := by
  have hw : s'.waits = s.waits := (congrArg State.waits h.frame :)
  have he : s'.endpoints = s.endpoints := (congrArg State.endpoints h.frame :)
  refine Inner.fades (inner_removed h) he ⟨(congrArg (fun u : State => u.waiting.length)
    h.frame :), (congrArg State.notifications h.frame :)⟩ (queue_removed h) (congrFun h.reply)
    h.lent (fun x => .inl (by rw [hw])) (fun x => .inl (congrFun h.wait x)) fun x => ?_
  rw [h.run]
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

/-- The ends of pauses fade, unless they make ready a thread that the scheduler has removed. The
premises are those that `unpaused_effect` and `unpauseHolders` give. -/
theorem fades_unpaused (h : Inner s s')
    (hf : { s' with threads := s.threads, waiting := s.waiting } = s)
    (hl : s'.waiting.length = s.waiting.length) (hq : ∀ k, s'.ipc.queue k = s.ipc.queue k)
    (hx : ∀ x, s'.waits.threadAt x = s.waits.threadAt x ∧ s'.ipc.threadAt x = s.ipc.threadAt x ∨
      ∃ r, (r = (s.ipc.threadAt x).run ∨ s.schedulable x = true) ∧
        s'.waits.threadAt x =
          { s.waits.threadAt x with wait := { s.waits.waitAt x with pause := none } } ∧
        s'.ipc.threadAt x = { s.ipc.threadAt x with
          wait := { s.ipc.waitAt x with pause := none }, run := r }) : Fades s s' := by
  refine Inner.fades h (congrArg State.endpoints hf :) ⟨hl, (congrArg State.notifications hf :)⟩ hq
    (fun x => ?_) (congrArg (fun u : State => u.ledger.lentAt) hf :) (fun x => ?_) (fun x => ?_)
    fun x => ?_ <;> rcases hx x with ⟨e1, e2⟩ | ⟨r, hr, e1, e2⟩
  · rw [Ipc.State.replyAt, e2]; rfl
  · rw [Ipc.State.replyAt, e2]; rfl
  · exact .inl (congrArg Waits.ThreadSlot.wait e1)
  · exact .inr (congrArg Waits.ThreadSlot.wait e1)
  · exact .inl (congrArg Ipc.ThreadSlot.wait e2)
  · exact .inr (congrArg Ipc.ThreadSlot.wait e2)
  · exact .inl (congrArg Ipc.ThreadSlot.run e2)
  · exact hr.imp (congrArg Ipc.ThreadSlot.run e2).trans .inr

/-! ## What the other three invariants ask for -/

/-- A thread without a wait has no call. -/
theorem call_of_idle (h : Synced s) (hk : (s.waits.waitAt t).kind = .none) :
    (s.ipc.replyAt t).call = .none := Decidable.byContradiction fun e => by
  have := (h.calls.2.2.2.2.2.1 t (Ipc.IpcStateLemmas.lt_of_call h.calls.1 e)).1.1 e
  rw [(kind_of_aligned h.aligned t).1.2 hk] at this; cases this

/-- **A thread without a wait and a pause that is blocked and not the current one is removed.** -/
theorem removed_of_idle (h : Synced s) (hk : (s.waits.waitAt t).kind = .none)
    (hp : (s.waits.waitAt t).pause = none) (hr : (s.ipc.threadAt t).run = .blocked)
    (hc : s.isCurrent t = false) : s.removed t = true := by
  have hi := (kind_of_aligned h.aligned t).1.2 hk
  simp only [State.removed, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨hr, hc⟩, hk⟩, hp⟩, hi⟩, ?_⟩, call_of_idle h hk⟩, fun k _ => ⟨fun e => ?_,
    Bool.eq_false_iff.2 fun e => ?_⟩⟩
  · rw [aligned_all h.aligned t]; exact hp
  · have := receive_of_receiver h e
    rw [hi] at this; cases this
  · have := (call_of_queue h (List.contains_iff_mem.1 e)).2
    rw [hi] at this; cases this

/-- **A slot without a notification still reads as cleared** after steps that keep its word and
after which no queue without a thread has one. -/
theorem cleared_kept (hs : Synced s) (hs' : Synced s')
    (hq : ∀ q, s.waits.queue q = [] → s'.waits.queue q = [])
    (hw : (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word)
    (hc : s.waits.notificationAt k = .cleared) : s'.waits.notificationAt k = .cleared := by
  have ends : ∀ q, s.waits.ends q = .none → s'.waits.ends q = .none := fun q e => by
    have e := Waits.WaitStepLemmas.queue_nil hs.waits.1
      (Waits.WaitQueueLemmas.holds_iff.1 hs.waits.2).1 (congrArg Waits.Ends.first e)
    have c := (Waits.WaitQueueLemmas.chained_of_settled hs'.waits.1
      (Waits.WaitQueueLemmas.holds_iff.1 hs'.waits.2).1).chain q
    rw [hq q e] at c
    exact c.ends
  have h1 : (s'.waits.notificationAt k).waiters = .none :=
    ends (.waiters k) (congrArg Waits.Notification.waiters hc)
  have h2 : (s'.waits.notificationAt k).direct = .none :=
    ends (.direct k) (congrArg Waits.Notification.direct hc)
  rw [hc] at hw
  generalize s'.waits.notificationAt k = n at h1 h2 hw ⊢
  obtain ⟨a, b, c⟩ := n
  simp_all [Waits.Notification.cleared]

/-- The record of a process: a slot of the list, a member of it, and shaped. -/
theorem record_shaped (hw : s.WellFormed) (ho : s.occupied .process i = true) :
    i < s.processes.length ∧ s.recordAt i ∈ s.processes ∧ s.recordShaped (s.recordAt i) = true :=
  have hi := Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm
  have hm := mem_records.2 ⟨i, hi, rfl⟩
  ⟨hi, hm, hw.2.1 _ hm⟩

/-- A process that is alive is at stage 0. -/
theorem stage_alive {r : Record} (h : r.state = .alive) : r.stage = 0 := by rw [Record.stage, h]

/-- A destruction has passed nothing before phase 2. -/
theorem swept_early (h : (s.recordAt i).stage ≤ 1) : s.scansSwept i ∧ s.stagesSwept i := by
  refine ⟨scansSwept_iff.2 fun n k _ hp => ?_, fun _ => by omega, fun _ => by omega,
    fun _ => by omega⟩
  match n with
  | 0 | 1 => exact trivial
  | n + 2 =>
    simp only [Record.passed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hp
    omega

/-! ## What an entry keeps -/

/-- The nine of the twelve invariants that read no wait. -/
def Nine (s : State) : Prop :=
  s.ReasonMatches ∧ s.WatchesDistinct ∧ s.ChildrenLinked ∧ s.OwnersAcyclic ∧ s.RootAlive ∧
    s.SpacesMatch ∧ s.PlansSettled ∧ s.ThreadsPaired ∧ s.LayersHold

/-- **What an entry that ends waits keeps**: the nine invariants that read no wait, and all twelve
from a state that satisfies `State.PartsHold`. -/
def Keeps (s s' : State) : Prop := Nine s' ∧ (s.PartsHold → s'.Holds)

/-- The state itself, without a step, is kept. -/
theorem Keeps.same (h : s.Holds) : Keeps s s :=
  have ⟨_, h2, h3, h4, h5, _, _, h8, h9, h10, h11, h12⟩ := h
  ⟨⟨h2, h3, h4, h5, h8, h9, h10, h11, h12⟩, fun _ => h⟩

/-- **A step that runs inner steps to `s1`, writes the record of slot `i` by `f`, and runs inner
steps to `s'` keeps the invariants**, before phase 6 of a destruction: when the record and the
address space of the slot are as the nine invariants ask; and, from a state that satisfies
`State.PartsHold`, when both runs fade, with `rest` for the thread and the scan of the process. -/
theorem keeps_step {f : Record → Record} (hs : s.Holds) (ho : s.occupied .process i = true)
    (h1 : Inner s s1) (h2 : Inner (s1.modifyRecord i f) s')
    (links : ∀ r : Record, (f r).firstChild = r.firstChild ∧ (f r).lastChild = r.lastChild ∧
      (f r).previousSibling = r.previousSibling ∧ (f r).nextSibling = r.nextSibling)
    (matched : (f (s.recordAt i)).matched = true)
    (shaped : s.recordShaped (f (s.recordAt i)) = true)
    (watches : (f (s.recordAt i)).watches ≠ (s.recordAt i).watches →
      ((f (s.recordAt i)).watches.filterMap (·.map (·.notification))).Nodup ∧
        ∀ w ∈ (f (s.recordAt i)).watches.filterMap id, w.notification.generation.toNat ≤
          (s.generationAt .notification w.notification.slot.toNat).toNat)
    (alive : (f (s.recordAt i)).state = .alive → (s.recordAt i).state = .alive)
    (root : s.ownerAt .process i = some .kernel → (f (s.recordAt i)).state = .alive)
    (stage : (s.recordAt i).stage < 8 ∧ (f (s.recordAt i)).stage < 8)
    (plans : (f (s.recordAt i)).state ≠ .alive →
      (s.spaceAt i).untaken = 0 ∧ (s.spaceAt i).head.inFlight = false)
    (rest : s.PartsHold → Fades s s1 ∧ Fades (s1.modifyRecord i f) s' ∧ Synced s' ∧
      (∀ q, s.waits.queue q = [] → s'.waits.queue q = []) ∧
      ((s.recordAt i).state = .alive → (f (s.recordAt i)).state ≠ .alive →
        ∀ t, s.homeAt t = some (s.processRef i) → s'.removed t = true) ∧
      s'.scansSwept i ∧ s'.stagesSwept i) : Keeps s s' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := id hs
  have hi := occupied_lt ho
  have hF : { s' with
      processes := s.processes, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
      dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines } = s :=
    (congrArg (fun x : State => { x with
      processes := s.processes, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
      dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines }) h2.frame :).trans (congrArg (fun x : State => { x with
        processes := s.processes }) h1.frame :)
  have e1 : s1.processes = s.processes := (congrArg State.processes h1.frame :)
  have hr : s'.recordAt i = f (s.recordAt i) := by
    rw [show s'.recordAt = (s1.modifyRecord i f).recordAt from (congrArg State.recordAt h2.frame :),
      recordAt_modifyRecord (by rw [e1]; exact Nat.lt_of_lt_of_eq hi k1.1.1.symm), ite_eq_left rfl]
    simp only [State.recordAt, e1]
  have A : Acts s s' i := Acts.trans (h1.acts i)
    (Acts.trans (acts_modifyRecord s1 i links) (h2.acts i))
  have sp : s'.spaceAt = s.spaceAt := (congrArg State.spaceAt hF :)
  have hg : ∀ q k, s'.generationAt q k = s.generationAt q k := fun q k =>
    (congrArg (fun x : State => x.generationAt q k) hF :)
  have n := Acts.nine A hs (fun _ => hr ▸ matched)
    (by rw [hr]; simp only [hg]; exact watches) (by rw [hr]; exact root)
    (ActsLemmas.Acts.spacesMatch A k9 (congrArg State.asids hF :)
      (congrArg State.addressSpaces hF :) fun _ => by rw [hr]; omega) (fun j _ => by rw [sp])
    (fun _ => by
      rw [sp, hr]
      refine ⟨(k10 i hi ho).1.trans (decide_eq_decide.2 (by omega)), fun e => ?_⟩
      obtain ⟨p1, p2⟩ := plans e
      exact ⟨p1, fun e => absurd (p2.symm.trans e) (by simp)⟩)
    (h2.layers (h1.layers k12 :))
  refine ⟨n, fun hp => ?_⟩
  obtain ⟨n2, n3, n4, n5, n8, n9, n10, n11, n12⟩ := n
  obtain ⟨F1, F2, S, hq, removed, own⟩ := rest hp
  have F : Fades s s' := Fades.trans F1 (Fades.trans (fades_record s1 i links fun e => by
    rw [show s1.recordAt i = s.recordAt i by simp only [State.recordAt, e1]]
    refine alive ?_
    rw [← hr, show s'.recordAt = (s1.modifyRecord i f).recordAt from
      (congrArg State.recordAt h2.frame :)]
    exact e) F2)
  refine ⟨Acts.wellFormed A F k1 ⟨(congrArg (fun x : State => x.spaces.length) hF :),
      (congrArg (fun x : State => x.asids.length) hF :),
      (congrArg (fun x : State => x.addressSpaces.length) hF :)⟩
      (.inr ⟨ho, by rw [hr]; exact shaped⟩) fun k hk e => ?_, n2, n3, n4, n5,
    Acts.threadsRemoved A F k1 k6 (by rw [hr]; exact removed),
    Acts.swept A F k7 n8 n4 n10 n12 (fun p k =>
      (congrArg (fun x : State => (x.caps.state.view p k).filled) hF :).trans)
      (fun j _ => ⟨by rw [sp], (congrArg (fun x : State => x.pool.chainAt j) hF :)⟩)
      fun _ => own, n8, n9, n10, n11, n12⟩
  have e : s.occupied .notification k = false :=
    (congrArg (fun x : State => x.occupied .notification k) hF :).symm.trans e
  exact cleared_kept (synced_of_holds hs hp) S hq ((h2.words k
    ((congrArg (fun x : State => x.occupied .notification k) h1.frame :).trans e)).trans
      (h1.words k e)) (k1.2.2.2.1 k hk e)

end Krepi.Proofs.Lifecycle.FadesLemmas
