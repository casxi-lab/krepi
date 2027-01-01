module

public import Krepi.Proofs.Lifecycle.DestroyLemmas
public import Krepi.Proofs.Lifecycle.FirstCauseLemmas
public import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Waits.WaitEndLemmas
import Krepi.Proofs.Waits.WaitEntryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a death is signalled once

`death_signalled` is the statement `Krepi.SpecProperties.Lifecycle.DeathSignalledOnce`. Nothing here
needs `State.PartsHold`. Every function that an entry runs, but a signal, keeps each word, and keeps
`waitOf` of each thread whose wait it does not end. So a call that is neither the end of a process
nor a `watch` that comes too late signals nothing (`Quietly`). The end of a process is that of the
same process without a registration, and then the signals of its registrations (`leave_run`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.SignalLemmas

open Krepi.Spec Krepi.Spec.Lifecycle Krepi.SpecProperties.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Waits.WaitCoreLemmas (bare)
open Ipc.IpcEntryLemmas Ipc.PropStepLemmas FrameLemmas DescentLemmas EntryLemmas LedgerLemmas
open KernelLemmas LayerLemmas LinkLemmas WaitLemmas AcknowledgeLemmas TeardownLemmas FadesLemmas
open LeaveLemmas DrainLemmas ReapLemmas ReleaseLemmas CommitLemmas FirstCauseLemmas DestroyLemmas

variable {s s' s1 : State} {i t u : Nat} {now : UInt64}

/-! ## What a call leaves of a wait and of a word -/

/-- What a thread shows of its wait: the kind, the record but for its links and its pause, and the
state of its call. -/
private def waitOf (s : State) (t : Nat) : Waits.WaitKind × Waits.WaitRecord × Ipc.CallState :=
  ((s.waits.waitAt t).kind, { bare (s.waits.waitAt t) with kind := .none, pause := none },
    (s.ipc.replyAt t).call)

private theorem wait_of_bare (h : bare (s'.waits.waitAt t) = bare (s.waits.waitAt t))
    (h' : (s'.ipc.replyAt t).call = (s.ipc.replyAt t).call) : waitOf s' t = waitOf s t :=
  Prod.ext (congrArg Waits.WaitRecord.kind h :) (Prod.ext
    (congrArg (fun x : Waits.WaitRecord => { x with kind := .none, pause := none }) h) h')

private theorem wait_of_slots (h : s'.waits.threadAt t = s.waits.threadAt t)
    (h' : s'.ipc.threadAt t = s.ipc.threadAt t) : waitOf s' t = waitOf s t :=
  wait_of_bare (congrArg (fun x : Waits.ThreadSlot => bare x.wait) h)
    (congrArg (fun x : Ipc.ThreadSlot => x.reply.call) h')

/-- From `s` to `s'` no record of a process changes, no word but that of a notification that is
released, and no notification is new. -/
private def Silent (s s' : State) : Prop :=
  s'.processes = s.processes ∧ ∀ k, s'.occupied .notification k = true →
    s.occupied .notification k = true ∧
      (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word

private theorem Silent.trans (h : Silent s s1) (h' : Silent s1 s') : Silent s s' :=
  ⟨h'.1.trans h.1, fun k e => have a := h'.2 k e; have b := h.2 k a.1; ⟨b.1, a.2.trans b.2⟩⟩

private theorem silent_of_inner (n : Inner s s')
    (h : ∀ k, (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word) : Silent s s' :=
  ⟨(congrArg State.processes n.frame :), fun k e =>
    ⟨(congrArg (fun x : State => x.occupied .notification k) n.frame :).symm.trans e, h k⟩⟩

private theorem silent_released (h : Released s s') : Silent s s' :=
  ⟨(congrArg State.processes h.state :), fun k e => ⟨(h.sheds.occupied e).1,
    congrArg Waits.Notification.word (((congrArg (·.waits.notificationAt k) h.state :).trans
      (putCaps_objects s s'.caps k).2).trans
        (ite_eq_right (Bool.eq_false_iff.1 (h.sheds.occupied e).2.2.2)))⟩⟩

private theorem released_wait (h : Released s s') (t : Nat) : waitOf s' t = waitOf s t :=
  wait_of_slots (congrArg (·.waits.threadAt t) h.state :) (congrArg (·.ipc.threadAt t) h.state :)

private theorem nothing_of {leaving : Option Nat} (hw : ∀ k, s'.occupied .notification k = true →
      (s'.waits.notificationAt k).word = (s.waits.notificationAt k).word)
    (hx : ∀ k t, k < s.table.capacity .notification → t < s.table.capacity .thread →
      s'.occupied .notification k = true → some t ≠ leaving → waitsOnlyOn s t k →
        waitOf s' t = waitOf s t) : nothingSignalled s s' leaving := fun k hk h =>
  ⟨hw k h.2.1, fun t ht hl w => have e := hx k t hk ht h.2.1 hl w
    ⟨(congrArg Prod.fst e).trans w.2.1, (congrArg (·.2.1.generation) e :)⟩⟩

/-- A call that ends no process and signals nothing. -/
private def Quietly (s s' : State) : Prop :=
  (∀ i < s.table.capacity .process, (s.recordAt i).state = .alive →
    (s'.recordAt i).state = .alive) ∧ nothingSignalled s s' none

/-- A requeue changes nothing that is read here. -/
private theorem quietly_requeued {r : ObjectRef} (h : Quietly (requeued s r now) s') :
    Quietly s s' := by
  have hq : ∀ k, (requeued s r now).ipc.queue k = s.ipc.queue k := fun k =>
    Ipc.IpcStateLemmas.queueFrom_congr (s := s.ipc) (s' := (requeued s r now).ipc)
      (fun _ => rfl) s.ipc.threadCapacity (s.ipc.endpointAt k).first
  refine ⟨h.1, fun k hk hs => ⟨(h.2 k hk hs).1, fun t ht hl hw => (h.2 k hk hs).2 t ht hl ?_⟩⟩
  unfold waitsOnlyOn at hw ⊢
  simp only [hq]
  exact hw

private theorem quietly_of (h : Silent s s')
    (hx : ∀ k t, k < s.table.capacity .notification → t < s.table.capacity .thread →
      s'.occupied .notification k = true → waitsOnlyOn s t k → waitOf s' t = waitOf s t) :
    Quietly s s' :=
  ⟨fun i _ ha => by rw [State.recordAt, h.1]; exact ha,
    nothing_of (fun k e => (h.2 k e).2) fun k t hk ht ho _ => hx k t hk ht ho⟩

private theorem quietly_same (hp : s'.processes = s.processes)
    (hn : s'.notifications = s.notifications) (hw : s'.waiting = s.waiting)
    (ht : s'.threads = s.threads) : Quietly s s' :=
  ⟨fun i _ ha => by rw [State.recordAt, hp]; exact ha, nothing_of
    (fun k _ => congrArg (fun l : List Waits.Notification => (l.getD k .cleared).word) hn)
    fun _ t _ _ _ _ _ =>
      wait_of_slots (congrArg (·.getD t .fresh) hw) (congrArg (·.getD t .fresh) ht)⟩

/-- The write of the record of a process that is not alive. -/
private theorem Quietly.record (h : Quietly s s') (hi : (s.recordAt i).state ≠ .alive)
    (f : Record → Record) : Quietly s (s'.modifyRecord i f) :=
  ⟨fun j hj ha => by
    rw [recordAt_modifyRecord_ne (fun e => hi (by rw [← e]; exact ha))]; exact h.1 j hj ha, h.2⟩

/-! ## The functions that an entry runs -/

private theorem fold_keeps {α σ ε : Type} {f : σ → α → Except ε σ} {P : σ → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∀ x y, f x a = .ok y → P x → P y) →
      ∀ {x y : σ}, l.foldlM f x = .ok y → P x → P y
  | [], _, _, _, h, p => by cases h; exact p
  | a :: l, H, _, _, h, p => by
    obtain ⟨z, h1, h2⟩ := exc_bind_ok.1 h
    exact fold_keeps l (fun b hb => H b (.tail _ hb)) h2 (H a (.head _) _ _ h1 p)

/-- After an entry of the IPC component every word is as before, and so is what a thread shows of
its wait when the entry keeps the kind of it and its call. -/
private theorem afterIpc_calm {α : Type} {r : Except Ipc.IpcError (Ipc.State × α)}
    {o : Waits.Outcome} {a : α} (hl : s.threads.length = s.table.capacity .thread)
    (h : s.afterIpc r o = .ok (s', a)) (n : Inner s s') :
    Silent s s' ∧ ∀ t, (∀ i, r = .ok (i, a) → Kept s.ipc i t) → waitOf s' t = waitOf s t := by
  unfold State.afterIpc at h
  obtain ⟨⟨i, b⟩, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨w, hw, h⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have E := linkCalls_core s.waits i
  obtain ⟨-, g1, g2⟩ := fold_keeps (P := fun z : Waits.State => z.threadRef = s.threadRef ∧
      (∀ k, (z.notificationAt k).word = (s.waits.notificationAt k).word) ∧
        ∀ t, (∀ x ∈ s.endedBy i, x < s.table.capacity .thread ∧ x ≠ t) →
          bare (z.waitAt t) = bare (s.waits.waitAt t)) _ (fun x hx y z h p => by
    simp only [exc_mapError_ok, ipc_map_ok] at h
    obtain ⟨⟨_, b⟩, h, rfl⟩ := h
    obtain ⟨-, ⟨hp, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := Waits.WaitEntryLemmas.complete_ok h
    · have E := Waits.WaitEndLemmas.endWait_core (Waits.WaitEntryLemmas.pending_iff.1 hp).1
        (y.resultsOf (y.threadRef x).slot.toNat o) o.pause
        (y.removedOf (y.threadRef x).slot.toNat o)
      refine ⟨E.threadRef.trans p.1, fun k => (E.word k).trans (p.2.1 k), fun t ht =>
        (E.record t fun e => ?_).trans (p.2.2 t ht)⟩
      rw [p.1] at e
      exact (ht x hx).2 ((refAt_slot (q := .thread) (ht x hx).1).symm.trans e.symm)
    · exact p) hw ⟨rfl, E.word, fun t _ => E.record t⟩
  refine ⟨silent_of_inner n g1, fun t ht => ?_⟩
  obtain ⟨-, K2, K3⟩ := ht i h1
  refine wait_of_bare (g2 t fun x hx => ?_) K3
  simp only [State.endedBy, List.mem_filter, List.mem_range] at hx
  refine ⟨Nat.lt_of_lt_of_eq hx.1 hl, fun e => ?_⟩
  rw [e, K2, Bool.and_not_self] at hx
  exact absurd hx.2 (by decide)

/-- The end of a receive or of a queued call of another thread keeps the wait and the call of a
thread. -/
private theorem kept_ends (j : Ipc.State) {c : Nat} (hc : t ≠ c) (r : Option Ipc.Results)
    (p : Option EntryRef) (wake : Bool) :
    Kept j (j.endReceive c r p wake) t ∧ Kept j (j.endQueued c r p wake) t := by
  have tail : ∀ (k : Ipc.State) f, Kept j k t →
      Kept j (Ipc.EndQueuedLemmas.wakeTail (k.modifyReply c f) c r p wake) t := fun k f h => by
    refine h.trans ?_
    unfold Ipc.EndQueuedLemmas.wakeTail
    split <;> simp only [Kept, waitAt_enqueue, replyAt_enqueue, waitAt_complete_ne _ _ _ _ hc,
      Ipc.IpcDeliverLemmas.complete_replyAt, Ipc.EndQueuedLemmas.modifyReply_reads,
      replyAt_modifyReply_ne _ _ _ hc, and_self]
  rw [Ipc.EndReceiveLemmas.endReceive_eq, Ipc.EndQueuedLemmas.endQueued_eq]
  exact ⟨tail _ _ ⟨rfl, rfl, rfl⟩, tail _ _ (unlinkQueue_kept ..)⟩

/-- The end of a delivered call keeps the wait and the call of a thread that is in no call. -/
private theorem kept_delivered {j k : Ipc.State} {c : Nat} {r p wake}
    (h : j.endDelivered c r p wake now = .ok k) (hd : (j.replyAt c).call = .delivered)
    (ht : t ≠ c ∨ (j.replyAt t).call = .none) : Kept j k t :=
  (endDelivered_facts h (by rw [hd]; decide)).2.1 t (ht.elim id fun e g => by
    rw [g, hd] at e; cases e)

private theorem booked_holds (hs : s.Holds) :
    Booked s ∧ s.threads.length = s.table.capacity .thread :=
  ⟨booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2, hs.1.1.2.2.2.2.2.2.1⟩

/-- A drain step keeps what a thread that waits on a notification alone shows of its wait. -/
private theorem step_calm (hs : s.Holds) {e : Nat} {r : Ipc.DrainResult}
    (he : e < s.table.capacity .endpoint)
    (h : s.drainStep (s.refAt .endpoint e) now = .ok (s', r)) : Booked s' ∧ Silent s s' ∧
      ∀ k t, t < s.table.capacity .thread → waitsOnlyOn s t k → waitOf s' t = waitOf s t := by
  obtain ⟨hb, hl⟩ := booked_holds hs
  have n := inner_calls (t := 0) hb hl (.inr (.inl ⟨_, _, h⟩))
  obtain ⟨S, W⟩ := afterIpc_calm hl h n
  refine ⟨n.booked, S, fun _ t ht hw => W t fun i g => ?_⟩
  obtain ⟨k, hk, g⟩ := drainStep_ok g
  obtain rfl : k = e := (resolveEndpoint_slot hk).trans (refAt_slot he)
  obtain ⟨c, hc, rfl, -⟩ | ⟨c, -, hc, rfl, -⟩ | ⟨c, -, -, hc, g, -⟩ | ⟨-, -, -, rfl, -⟩ := g
  · exact (kept_ends _ (fun e => (hw.2.2.2.2.2 k he).1 (hc.trans (congrArg some e.symm))) ..).1
  · refine (kept_ends _ (fun e => (hw.2.2.2.2.2 k he).2 ?_) ..).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht)
    rw [Ipc.State.queue, show s.ipc.threadCapacity = m.succ from hm, hc, e]
    exact .head _
  · exact kept_delivered g (servedCall_some hc) (.inr hw.2.2.2.1)
  · exact ⟨rfl, rfl, rfl⟩

private theorem replies_calm {l : List (ObjectRef × UInt64)} (hb : Booked s)
    (hl : s.threads.length = s.table.capacity .thread)
    (h : l.foldlM (fun s e => s.replyDeleted e.1 e.2 now) s = .ok s') :
    Silent s s' ∧ ∀ t, (s.ipc.replyAt t).call = .none → waitOf s' t = waitOf s t :=
  (fold_keeps (P := fun z : State => (Booked z ∧ z.threads.length = z.table.capacity .thread) ∧
      Silent s z ∧ ∀ t, (s.ipc.replyAt t).call = .none → waitOf z t = waitOf s t)
    l (fun e _ y z h p => by
      have n := inner_calls (t := 0) p.1.1 p.1.2 (.inr (.inr ⟨_, _, h⟩))
      obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
      obtain ⟨S, W⟩ := afterIpc_calm p.1.2 h0 n
      refine ⟨⟨n.booked, (n.length.trans p.1.2).trans
        (congrArg (·.table.capacity .thread) n.frame :).symm⟩, p.2.1.trans S, fun t ht =>
          (W t fun i e => ?_).trans (p.2.2 t ht)⟩
      obtain ⟨rfl, -⟩ | ⟨d, -, hd, -, h, -⟩ := replyDeleted_ok e
      · exact ⟨rfl, rfl, rfl⟩
      · exact kept_delivered h hd (.inr ((congrArg (·.2.2) (p.2.2 t ht) :).trans ht))) h
    ⟨⟨hb, hl⟩, ⟨rfl, fun _ e => ⟨e, rfl⟩⟩, fun _ _ => rfl⟩).2

/-- The entries of the waits component but the signals: a thread whose wait keeps its kind keeps the
rest of it. -/
private theorem waits_calm (hb : Booked s) (h : (∃ t, s.cancel t = .ok s') ∨
    (∃ t e, s.unpause t e = .ok s') ∨ (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') :
    Silent s s' ∧ ∀ t, (s'.waits.waitAt t).kind = (s.waits.waitAt t).kind →
      waitOf s' t = waitOf s t := by
  obtain ⟨-, -, e1, -, e2⟩ := entries_keep (.inr (.inr h))
  exact ⟨silent_of_inner (inner_waits hb h) (words_keep h), fun t hk =>
    Prod.ext hk (Prod.ext (e1 t).1 (congrArg Ipc.ReplyRecord.call (e2 t).1))⟩

private theorem kind_cleared (w : Waits.State) (u t : Nat) :
    ((w.modifyWait u ({ · with pause := none })).waitAt t).kind = (w.waitAt t).kind := by
  rw [Waits.WaitStateLemmas.waitAt_modifyWait]
  split
  · next h => rw [h.1]
  · rfl

private theorem holders_kind {l : List EntryRef} (h : l.foldlM (·.unpauseHolder ·) s = .ok s') :
    (s'.waits.waitAt t).kind = (s.waits.waitAt t).kind :=
  fold_keeps (P := fun z : State => (z.waits.waitAt t).kind = _) l (fun e _ y z h p => by
    obtain ⟨u, -, h⟩ := exc_bind_ok.1 h
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    refine Eq.trans ?_ p
    rcases afterCompletion_ok.1 h0 with ⟨w, g, rfl, -⟩ | ⟨w, x, g, -, -, rfl⟩ <;>
      obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := Waits.WaitEntryLemmas.unpause_ok g <;>
      first | rfl | exact kind_cleared y.waits _ t) h rfl

/-! ## The calls that end no process -/

/-- **A step of a destruction signals nothing.** -/
private theorem advance_quiet (hs : s.Holds) (ho : s.occupied .process i = true)
    (hd : (s.recordAt i).state = .dying) {target : Nat} {q : Progress} {x : Step}
    (h : Advanced s target i now q s' x) : Quietly s s' := by
  obtain ⟨hb, hl⟩ := booked_holds hs
  have hn : (s.recordAt i).state ≠ .alive := by rw [hd]; decide
  cases h with
  | devices | endpoints _ | bindings _ _ | notifications _ | asid _ _ | tables | dead | release _ =>
    exact (quietly_same rfl rfl rfl rfl).record hn _
  | endpointMore hc h | bindingMore _ hc h | bindingDrained _ hc h =>
    obtain ⟨-, S, W⟩ := step_calm hs (scan_some.1 hc).2.1 h
    exact (quietly_of S fun k t _ ht _ => W k t ht).record hn _
  | endpointDrained hc h h1 h2 =>
    obtain ⟨hb, S, W⟩ := step_calm hs (scan_some.1 hc).2.1 h
    obtain ⟨S1, W1⟩ := waits_calm hb (.inr (.inr (.inl ⟨_, _, h1⟩)))
    have R := (released_of_step h2).1
    refine (quietly_of ((S.trans S1).trans (silent_released R)) fun k t _ ht _ hw =>
      (released_wait R t).trans ((W1 t ?_).trans (W k t ht hw))).record hn _
    refine (congrArg Waits.WaitRecord.kind
      (drainFrom_endpoint_others (x := t) h1 (.inl ?_)).1 :)
    exact fun e => absurd (hw.2.1.symm.trans ((congrArg Prod.fst (W k t ht hw) :).symm.trans e))
      (by decide)
  | notification hc h1 h2 =>
    have he := (scan_some.1 hc).2.1
    obtain ⟨S1, W1⟩ := waits_calm hb (.inr (.inr (.inl ⟨_, _, h1⟩)))
    obtain ⟨R, -, hr⟩ := released_of_step h2
    refine (quietly_of (S1.trans (silent_released R))
      fun k t hk ht ho hw => (released_wait R t).trans (W1 t ?_)).record hn _
    have hne := (R.sheds.occupied ho).2.2.2
    rw [show releasedAt _ _ _ k = _ from hr .notification k, refAt_slot he, decide_eq_false_iff_not]
      at hne
    refine (congrArg Waits.WaitRecord.kind (drainFrom_notification_others (x := t) h1 ?_).1 :)
    rw [refAt_slot he]
    simp only [Waits.State.queuesOf, hw.2.1, hw.2.2.1, Option.map_some, Option.getD_some,
      refAt_slot hk]
    split <;> simpa using fun e => hne ⟨rfl, e.symm⟩
  | table h =>
    obtain ⟨c, v, s2, hc, H, rfl⟩ := stepTable_ok h
    have k12 := hs.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨-, L, S⟩ := layers_teardown k12 (live_processRef k12.2.1.1.1 ho) hc
    have R := silent_released (s' := s.putCaps (s.caps.after c)) ⟨S, rfl⟩
    rcases H with ⟨-, -, h⟩ | ⟨-, h⟩
    · obtain ⟨S1, W1⟩ := waits_calm (booked_of_layers L) (.inr (.inr (.inr ⟨_, h⟩)))
      exact (quietly_of (R.trans S1) fun _ t _ _ _ _ => W1 t (holders_kind h)).record hn _
    · obtain ⟨S1, W1⟩ := replies_calm (booked_of_layers L)
        (hl.trans (by simp only [Objects.ObjectTable.capacity, S.caps])) h
      exact (quietly_of (R.trans S1) fun _ t _ _ _ hw => W1 t hw.2.2.2.1).record hn _
  | frame _ => exact quietly_same rfl rfl rfl rfl
  | @framesDone v _ =>
    exact Quietly.record (s := s) (s' := s.putVm v) (quietly_same rfl rfl rfl rfl) hn _

/-- **A release signals nothing.** -/
private theorem release_quiet (hs : s.Holds) {q : ObjectRef} (h : Reaped s s' i t u q now) :
    Quietly s s' := by
  have R := h.reads hs
  have F := h.found
  refine ⟨fun j _ ha => ?_, nothing_of (fun k _ => (congrArg (fun x : State =>
    (x.waits.notificationAt k).word) h.state :)) fun _ x _ _ _ _ hw => ?_⟩
  · exact (fields_of_unchained (R.records j fun e => by rw [e, F.dead] at ha; cases ha)).1.trans ha
  · have r := hs.2.2.2.2.2.1 t (occupied_lt F.held) _ F.home (by
      rw [alive_processRef hs.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 F.process, F.dead]; rfl)
    simp only [State.removed, Bool.and_eq_true, beq_iff_eq] at r
    have hx : x ≠ t := fun e => absurd (r.1.1.1.1.1.2.symm.trans (e ▸ hw.2.1)) (by decide)
    exact wait_of_slots (R.waits x hx) (R.threads x hx)

/-- **A creation signals nothing.** -/
private theorem init_quiet (hs : s.Holds) {p h : ObjectRef} {o : Objects.Owner}
    (E : Entered s s' p h o) : Quietly s s' := by
  have R := E.reads hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.1
  obtain ⟨_, _, _, _, -, -, e⟩ := E.start
  refine ⟨fun j _ ha => ?_, nothing_of (fun k _ => (congrArg (fun x : State =>
    (x.waits.notificationAt k).word) e :)) fun _ x _ _ _ _ hw => ?_⟩
  · by_cases hj : j = p.slot.toNat
    · exact hj ▸ (congrArg Record.state R.record :)
    · exact (fields_of_unchained (R.records j hj)).1.trans ha
  · obtain ⟨a, b⟩ := R.rows x fun g => by
      have o := hw.1
      rw [g, State.occupied, R.thread.2.2] at o
      cases o
    exact wait_of_slots b a

/-- **An acknowledgement signals nothing.** -/
private theorem acknowledge_quiet (hs : s.Holds) {p : ObjectRef} {x : Step}
    (h : s.acknowledge p = .ok (s', x)) : Quietly s s' := by
  obtain ⟨ho, h⟩ := acknowledge_ok hs h
  have hn : ∀ {q}, (s.recordAt (s.workerOf p)).progress = some q →
      (s.recordAt (s.workerOf p)).state ≠ .alive := fun e => by
    rw [dying_of_progress hs.2.1 ho e]; decide
  cases h with
  | asid e => exact (quietly_same rfl rfl rfl rfl).record (hn e) _
  | @tables _ v e _ =>
    exact Quietly.record (s := s) (s' := s.putVm v) (quietly_same rfl rfl rfl rfl) (hn e) _
  | frame _ _ _ => exact quietly_same rfl rfl rfl rfl

/-! ## The end of a process, with its registrations and without them -/

/-- What the end of the wait of a thread does; the records of the processes play no part. -/
private theorem endWait_calm (hs : s.Holds) (ht : t < s.table.capacity .thread)
    (h : s.endWait t now = .ok s') : Inner s s' ∧ Silent s s' ∧
      (∀ x, x ≠ t → waitOf s' x = waitOf s x) ∧
        ∀ i f, (s.modifyRecord i f).endWait t now = .ok (s'.modifyRecord i f) := by
  obtain ⟨hb, hl⟩ := booked_holds hs
  have hr : (s.threadRef t).slot.toNat = t := refAt_slot (q := .thread) ht
  have H : (s.settle t now = .ok s' ∧
      ∀ i f, (s.modifyRecord i f).endWait t now = (s.modifyRecord i f).settle t now) ∨
      s.cancel t = .ok s' ∧
        ∀ i f, (s.modifyRecord i f).endWait t now = (s.modifyRecord i f).cancel t := by
    have e : ∀ i f, ((s.modifyRecord i f).waits.waitAt t).kind = (s.waits.waitAt t).kind :=
      fun _ _ => rfl
    simp only [State.endWait, e] at h ⊢
    cases hk : (s.waits.waitAt t).kind <;> simp only [hk] at h ⊢ <;> simp [h]
  rcases H with ⟨h, H⟩ | ⟨h, H⟩
  · have n := inner_calls hb hl (.inl h)
    obtain ⟨⟨z, a⟩, h1, e⟩ := ipc_map_ok.1 h
    obtain rfl : z = s' := e
    clear h
    obtain ⟨S, W⟩ := afterIpc_calm hl h1 n
    refine ⟨n, S, fun x hx => W x fun j e => ?_, fun i f => (H i f).trans (ipc_map_ok.2
      ⟨(z.modifyRecord i f, a), ?_, rfl⟩)⟩
    · obtain ⟨c, hc, g⟩ := settle_ok e
      obtain rfl : c = t := (Ipc.IpcStateLemmas.resolveThread_ok hc).1.trans hr
      obtain ⟨-, rfl, -⟩ | ⟨hd, g, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ := g
      · exact (kept_ends _ hx ..).2
      · exact kept_delivered g hd (.inl hx)
      · exact (kept_ends _ hx ..).1
      · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨y, h2, h3⟩ := exc_bind_ok.1 h1
      obtain ⟨w, h4, h5⟩ := exc_bind_ok.1 h3
      cases h5
      exact exc_bind_ok.2 ⟨y, h2, exc_bind_ok.2 ⟨w, h4, rfl⟩⟩
  · obtain ⟨S, W⟩ := waits_calm hb (.inl ⟨_, h⟩)
    refine ⟨inner_waits hb (.inl ⟨_, h⟩), S, fun x hx => W x ?_, fun i f => (H i f).trans ?_⟩ <;>
      obtain ⟨w, h1, h2⟩ := exc_bind_ok.1 h <;> cases h2
    · obtain ⟨-, ⟨hk, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ :=
        Waits.WaitEntryLemmas.cancel_ok (exc_mapError_ok.1 h1)
      · exact (Waits.WaitEndLemmas.endWait_core (fun e => by
          rcases hk with g | g | g <;> cases e.symm.trans g) none none []).kind (by rwa [hr])
      · exact kind_cleared s.waits _ x
      · rfl
    · exact exc_bind_ok.2 ⟨w, h1, rfl⟩

/-- **The end of a process** is that of the process without a registration, which signals nothing,
and then the signals of the registrations whose notification is there. -/
private theorem leave_run (hs : s.Holds) (ho : s.occupied .process i = true) {c : Cause}
    (h : s.leave i c now false = .ok s') : ∃ u, (unwatched s i).leave i c now false = .ok u ∧
      nothingSignalled s u (s.threadOf (s.processRef i)) ∧
        signalAll u (liveRegistrations s (s.recordAt i)) = .ok s' := by
  obtain ⟨-, t, s1, s2, ht, h1, h2, h3⟩ := leave_ok.1 h
  obtain ⟨n, S, W, e1⟩ := endWait_calm hs (homeAt_lt hs.1 (threadOf_some ht).2) h1
  have R := removed_of_ok n.booked h2
  have e3 : (s2.modifyRecord i (·.leave c)).table = s.table :=
    (congrArg State.table (n.trans (inner_removed R)).frame :)
  have e2 : ∀ f, (s1.modifyRecord i f).remove t now = .ok (s2.modifyRecord i f) := fun f => by
    unfold State.remove at h2 ⊢
    split at h2 <;> cases h2
    next hj => rw [show (s1.modifyRecord i f).ipc = s1.ipc from rfl, hj]; rfl
  refine ⟨s2.modifyRecord i (·.leave c), leave_ok.2 ⟨rfl, t, _, _, ht, e1 i _, e2 _, ?_⟩, ?_,
    (notify_eq_signalAll _ e3).symm.trans h3⟩
  · rw [unwatched, recordAt_modifyRecord (Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm),
      ite_eq_left rfl]
    exact congrArg (fun l => Except.ok { s2 with processes := l }) (List.modify_modify_eq ..)
  · have S2 := S.trans (silent_of_inner (inner_removed R) fun k =>
      (congrArg (fun x : State => (x.waits.notificationAt k).word) R.frame :))
    have W2 : ∀ x, waitOf s2 x = waitOf s1 x := fun x => wait_of_bare
      (congrArg (fun z : State => bare (z.waits.waitAt x)) R.frame :)
      (congrArg (fun g => (g x).call) R.reply)
    rw [ht]
    exact nothing_of (fun k e => (S2.2 k e).2) fun k x _ _ _ hx _ =>
      (W2 x).trans (W x fun e => hx (congrArg some e))

private theorem unwatched_reads (hi : i < s.processes.length) (j : Nat) :
    ((unwatched s i).recordAt j).state = (s.recordAt j).state ∧
      ((unwatched s i).recordAt j).progress = (s.recordAt j).progress ∧
        ((unwatched s i).recordAt j).firstChild = (s.recordAt j).firstChild := by
  rw [unwatched, recordAt_modifyRecord hi]
  split
  · next e => rw [e]; exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The call `g` ends no process and signals nothing, or it is the end of a process, and so it is
when that process has no registration. -/
private def Fate (s s' : State) (g : State → Except Error State) : Prop :=
  Quietly s s' ∨ ∃ i c now, s.occupied .process i = true ∧ (s.recordAt i).state = .alive ∧
    s.leave i c now false = .ok s' ∧
      ∀ u, (unwatched s i).leave i c now false = .ok u → g (unwatched s i) = .ok u

private theorem killed_fate {g : State → Except Error State} {x : Step}
    (ho : s.occupied .process i = true) (ha : (s.recordAt i).state = .alive)
    (h : s.killed i now false = .ok (s', x))
    (hg : g (unwatched s i) = ((unwatched s i).killed i now false).map (·.1)) : Fate s s' g := by
  obtain ⟨t, ht, hl, -⟩ := killed_ok.1 h
  exact .inr ⟨i, _, _, ho, ha, hl, fun u hu =>
    hg.trans (ipc_map_ok.2 ⟨_, killed_ok.2 ⟨t, ht, hu, rfl⟩, rfl⟩)⟩

/-- **A `destroy_step`**, for a call `g` that is one. -/
private theorem destroy_fate (hs : s.Holds) (hq : s.Quiet) {p : ObjectRef} {x : Step}
    {g : State → Except Error State} (h : s.destroyStep p now false = .ok (s', x))
    (hg : ∀ i < s.processes.length,
      g (unwatched s i) = ((unwatched s i).destroyStep p now false).map (·.1)) : Fate s s' g := by
  obtain ⟨ho, -, W⟩ := destroyStep_worked hs hq h
  cases W with
  | advance hst _ h => exact .inl (advance_quiet hs ho hst h)
  | release _ R => exact .inl (release_quiet hs R)
  | leave hst _ _ =>
  unfold State.destroyStep at h
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  obtain ⟨r, hr, h⟩ := exc_bind_ok.1 h
  obtain ⟨hd, hw, -, htop⟩ := (dying_descend hs ht).2 r hr
  have hf := inFlight_false hq r.process
  rw [← hw] at hst
  cases ha : r.above with
  | none => cases hst.symm.trans (htop ha)
  | some o =>
  simp only [hf, hst, ha, Bool.false_eq_true, ↓reduceIte] at h
  have hi := Nat.lt_of_lt_of_eq hd.lt hs.1.1.1.symm
  have E := unwatched_reads hi
  have e1 : ∀ n j a, (unwatched s r.process).descendFrom n j a = s.descendFrom n j a := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => intro j a; simp only [State.descendFrom, State.below, E, ih]
  have e2 : (unwatched s r.process).dying p = .ok t := by
    rw [← ht]; simp only [State.dying, E]; rfl
  have e3 : (unwatched s r.process).descend t = .ok r := (e1 ..).trans hr
  have e4 : (unwatched s r.process).inFlight r.process = false := by
    rw [← hf]; simp only [State.inFlight, E]; rfl
  refine killed_fate hd.occupied hst h ((hg _ hi).trans (congrArg (Except.map _) ?_))
  simp only [State.destroyStep, e2, e3, e4, E, hst, ha, bind, Except.bind, Bool.false_eq_true,
    ↓reduceIte]

/-- **A `kill`**, by the state of its target. -/
private theorem kill_fate (hs : s.Holds) (hq : s.Quiet) {c : Ipc.Party} {n : UInt64} {x : Step}
    (h : s.kill c n now false = .ok (s', x)) : Fate s s' (·.call (.kill c n now)) := by
  obtain ⟨-, rfl⟩ | ⟨⟨hr, hn⟩, -⟩ := kill_worked hs hq h rfl
  · exact .inl (quietly_same rfl rfl rfl rfl)
  unfold State.kill at h
  obtain ⟨p, hp, h⟩ := exc_bind_ok.1 h
  rw [objectOf_lookup hp] at hr hn
  have hv := (processRef_of_live ((live_eq_named p).trans (lookup_ok hp rfl))).2
  have e : ∀ i < s.processes.length, (unwatched s i).kill c n now false =
      match (s.recordAt p.slot.toNat).state with
      | .alive => (unwatched s i).killed p.slot.toNat now false
      | .dying => (unwatched s i).destroyStep p now false
      | .dead => pure (unwatched s i, .done) := fun i hi => by
    rw [← (unwatched_reads hi _).1]
    simp only [State.kill, show (unwatched s i).lookup c.process n .kill = .ok p from hp,
      show (unwatched s i).isRoot p = false from hr, bind, Except.bind, Bool.false_eq_true,
      ↓reduceIte]
    cases ((unwatched s i).recordAt p.slot.toNat).state <;> rfl
  simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
  cases hst : (s.recordAt p.slot.toNat).state <;> simp only [hst] at h e
  · exact killed_fate hv.2 hst h
      (congrArg (Except.map _) (e _ (Nat.lt_of_lt_of_eq hv.1 hs.1.1.1.symm)))
  · exact destroy_fate hs hq h fun i hi => congrArg (Except.map _) (e i hi)
  · exact absurd hst hn

/-- **The end of a process by its own thread**, for a call `g` that is one. -/
private theorem self_fate (hs : s.Holds) {p : ObjectRef} {c : Cause} {x : Step}
    {g : State → Except Error State} (h : s.endSelf p c now false = .ok (s', x))
    (hg : ∀ z : State, g z = (z.endSelf p c now false).map (·.1)) : Fate s s' g := by
  obtain ⟨-, rfl⟩ | ⟨hr, ha, hl⟩ := endSelf_ok h
  · exact .inl (quietly_same rfl rfl rfl rfl)
  have a := ha
  simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at a
  have hv := (processRef_of_live a.1).2
  have e : (unwatched s p.slot.toNat).alive p = true := by
    rw [← ha, State.alive, (unwatched_reads (Nat.lt_of_lt_of_eq hv.1 hs.1.1.1.symm) _).1]
    rfl
  refine .inr ⟨_, _, _, hv.2, a.2, hl, fun u hu => (hg _).trans ?_⟩
  simp only [State.endSelf, show (unwatched s p.slot.toNat).isRoot p = false from hr, e, hu,
    Bool.false_eq_true, ↓reduceIte, Except.map]

/-! ## The statement -/

private theorem fate_done (hs : s.Holds) {x : Call} (F : Fate s s' (·.call x)) :
    (∀ i < s.table.capacity .process, (s.recordAt i).state = .alive →
      (s'.recordAt i).state ≠ .alive → ∃ u, (unwatched s i).call x = .ok u ∧
        nothingSignalled s u (s.threadOf (s.processRef i)) ∧
          signalAll u (liveRegistrations s (s.recordAt i)) = .ok s') ∧
    ((∀ i < s.table.capacity .process, (s.recordAt i).state = .alive →
      (s'.recordAt i).state = .alive) → nothingSignalled s s' none) := by
  rcases F with q | ⟨j, c, now, ho, ha, hl, hu⟩
  · exact ⟨fun i hi h1 h2 => absurd (q.1 i hi h1) h2, fun _ => q.2⟩
  have hr : s'.recordAt = (s.modifyRecord j (·.leave c)).recordAt := by
    funext i
    simp only [State.recordAt, leave_processes hl, State.modifyRecord]
  refine ⟨fun i _ h1 h2 => ?_, fun h1 => absurd (h1 j (occupied_lt ho) ha) ?_⟩
  · by_cases e : i = j
    · subst e
      obtain ⟨u, h3, h4, h5⟩ := leave_run hs ho hl
      exact ⟨u, hu u h3, h4, h5⟩
    · exact absurd (by rw [hr, recordAt_modifyRecord_ne e, h1]) h2
  · rw [hr, recordAt_modifyRecord (Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm)]
    simp [Record.leave]

/-- **`DeathSignalledOnce`.** -/
theorem death_signalled : DeathSignalledOnce := by
  intro s s' x hs hp h
  cases x with
  | init c a n =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    obtain ⟨hz, -, E, -⟩ := commit_ok hs hp.1 h0
    exact fate_done hs (.inl (quietly_requeued (init_quiet hz E)))
  | exit c code n =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    unfold State.exit at h0
    split at h0
    · cases h0
    next hx =>
    exact fate_done hs (self_fate hs h0 fun z => by
      simp only [State.call, State.exit, hx, ↓reduceIte])
  | fault p r n =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    exact fate_done hs (self_fate (p := p) (c := .fault r) hs h0 fun _ => rfl)
  | kill c p n =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    exact fate_done hs (kill_fate hs hp.2 h0)
  | destroyStep p n =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    exact fate_done hs (destroy_fate hs hp h0 fun _ _ => rfl)
  | acknowledge p =>
    obtain ⟨⟨_, _⟩, h0, rfl⟩ := ipc_map_ok.1 h
    exact fate_done hs (.inl (acknowledge_quiet hs h0))
  | reap c p n =>
    obtain ⟨_, _, _, -, -, R⟩ := ran_of_reap hs hp.1 h
    exact fate_done hs (.inl (quietly_requeued (release_quiet R.holds R.release)))
  | watch c p n b =>
    obtain ⟨ho, -, -, ⟨ha, _, -, rfl⟩ | ⟨ha, h⟩⟩ := watch_ok h rfl rfl
    · refine ⟨fun i _ h1 h2 => absurd ?_ h2, ?_⟩
      · rw [recordAt_modifyRecord (Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm)]
        split <;> assumption
      · simp only [ha, ↓reduceIte]
        exact (quietly_same (s := s) rfl rfl rfl rfl).2
    · have e : s'.processes = s.processes :=
        (congrArg State.processes (entries_keep (.inl ⟨_, _, h⟩)).1 :)
      refine ⟨fun i _ h1 h2 => ?_, ?_⟩
      · rw [State.recordAt, e] at h2; exact absurd h1 h2
      · simp only [ha, ↓reduceIte]
        rw [signalAll, List.foldlM_cons]
        exact exc_bind_ok.2 ⟨s', h, rfl⟩

end Krepi.Proofs.Lifecycle.SignalLemmas
