module

public import Krepi.Proofs.Lifecycle.EndsLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Objects.TableLemmas
public import Krepi.Proofs.Waits.WaitStepLemmas
import Krepi.Proofs.Waits.WaitAlignLemmas
import Krepi.Proofs.Waits.WaitResultLemmas
import Krepi.Proofs.Waits.WaitKeysLemmas
import Krepi.Proofs.Waits.WaitOrderLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the entries of the waits component on both wait records

What `cancel`, `signal`, `notify`, `drain`, `unpause` and `unpauseHolder` do with a state in which
the wait records of both components agree.

- `ended`, `unpaused`: the explicit state after the end of one wait and of one pause;
  `afterCompletion_ok`: what an entry and the enqueue after it give, on any state.
- From `Synced s`: each entry succeeds, keeps `Synced`, and is an `Ends s s' l`
  (`cancel_synced`, `signal_synced`, `notify_synced`, `drain_notification`, `drain_endpoint`), with
  the threads of `l` by the queue or the position that they wait at. The ends of pauses end no wait:
  `unpause_eq` and `unpauseHolders` give their states (`unpaused_effect`).
- On any state: what no entry changes (`entries_keep`, `words_keep`); the death notifications as
  signals of the live registrations (`notify_eq_signalAll`); a drain that succeeds leaves nothing to
  drain (`drainFrom_none`) and the waits of the threads outside the queue
  (`drainFrom_notification_others`, `drainFrom_endpoint_others`), for a queue whose first thread is
  not one of it is never drained (`drainFrom_stuck`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WaitLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok)
open Krepi.Proofs.Ipc.HomesLemmas (HoldsFor receiverWaitsFor)
open Krepi.Proofs.Waits.WaitCoreLemmas (bare)
open Krepi.Proofs.Waits.WaitQueueLemmas (holds_iff chained_of_settled SameButWords)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.EndsLemmas

variable {s s' : State} {w : Waits.State} {t u k : Nat} {wake : Bool}

/-! ## The state after the end of one wait -/

/-- The state after an entry of the waits component that leaves `w` and ends the wait or the pause
of thread slot `u` alone, whose thread is made ready when `wake`. -/
def ended (s : State) (w : Waits.State) (u : Nat) (wake : Bool) : State :=
  { s with
    notifications := w.notifications, waiting := w.threads, deadlines := w.deadlines
    threads := s.threads.set u { s.ipc.threadAt u with
      wait := w.ipcWait u, run := if wake then .ready else (s.ipc.threadAt u).run } }

/-- The write of one projected record is that state, with and without the enqueue. -/
theorem afterWaits_eq (s : State) (w : Waits.State) (u : Nat) :
    s.afterWaits w u = ended s w u false ∧
      (s.schedulable u = true → (s.afterWaits w u).wake u = .ok (ended s w u true)) := by
  refine ⟨rfl, fun h => ?_⟩
  have e : (s.afterWaits w u).putIpc ((s.afterWaits w u).ipc.enqueue u) = ended s w u true := by
    refine congrArg (fun l : List Ipc.ThreadSlot => { s with
      notifications := w.notifications, waiting := w.threads, deadlines := w.deadlines
      threads := l }) (?_ : (s.threads.set u _).set u _ = s.threads.set u _)
    rw [List.set_set]
    by_cases hu : u < s.threads.length
    · simp [State.afterWaits, State.ipc, State.putIpc, State.putWaits, Ipc.State.modifyWait,
        Ipc.State.modifyThread, Ipc.State.threadAt, hu]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hu),
        List.set_eq_of_length_le (Nat.le_of_not_lt hu)]
  exact (ite_eq_left (c := (s.afterWaits w u).schedulable u = true) h).trans (congrArg _ e)

/-- What an entry of the waits component and the enqueue after it give: nothing to make ready, or
the thread of a process that is alive, ready. -/
theorem afterCompletion_ok {r : Except Waits.WaitsError (Waits.State × Option ObjectRef)}
    {o : Option Nat} : s.afterCompletion r = .ok (s', o) ↔
      (∃ w, r = .ok (w, none) ∧ s' = s.putWaits w ∧ o = none) ∨
        ∃ w x, r = .ok (w, some x) ∧ o = some x.slot.toNat ∧
          s.schedulable x.slot.toNat = true ∧ s' = ended s w x.slot.toNat true := by
  unfold State.afterCompletion
  rcases r with e | ⟨w, _ | x⟩
  · simp [Except.mapError, bind, Except.bind]
  · refine ⟨fun h => by cases h; exact .inl ⟨w, rfl, rfl, rfl⟩, ?_⟩
    rintro (⟨_, h, rfl, rfl⟩ | ⟨_, _, h, -⟩) <;> cases h; rfl
  · by_cases hs : s.schedulable x.slot.toNat = true
    · simp only [Except.mapError, bind, Except.bind, (afterWaits_eq s w _).2 hs]
      refine ⟨fun h => by cases h; exact .inr ⟨w, x, rfl, rfl, hs, rfl⟩, ?_⟩
      rintro (⟨_, h, -⟩ | ⟨_, _, h, rfl, -, rfl⟩) <;> cases h; rfl
    · have e : (s.afterWaits w x.slot.toNat).wake x.slot.toNat = .error (.broken .scheduler) :=
        ite_eq_right hs
      simp [Except.mapError, bind, Except.bind, e, hs]

private theorem ended_slot (s : State) (w : Waits.State) (u : Nat) (wake : Bool) (x : Nat) :
    (ended s w u wake).ipc.threadAt x = if x = u ∧ u < s.threads.length then
      { s.ipc.threadAt u with
        wait := w.ipcWait u, run := if wake then .ready else (s.ipc.threadAt u).run }
    else s.ipc.threadAt x :=
  Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc u (fun x => { x with
    wait := w.ipcWait u, run := if wake then .ready else x.run }) x

/-! ## One end on both records -/

private theorem calls_kept {own : Ipc.Homes} {i : Ipc.State} {f : Ipc.ThreadSlot → Ipc.ThreadSlot}
    {r : Ipc.WaitRecord} (hw : i.WellFormed) (hh : HoldsFor own i)
    (hk : (i.waitAt u).kind ≠ .call ∧ (i.waitAt u).kind ≠ .receive)
    (hf : ∀ x, (f x).reply = x.reply ∧ (f x).wait = r)
    (hr : r.kind = .none) (hs : r.source = (i.waitAt u).source)
    (hp : r.prev.all (· < i.threadCapacity) = true ∧ r.next.all (· < i.threadCapacity) = true) :
    (i.modifyThread u f).WellFormed ∧ HoldsFor own (i.modifyThread u f) ∧
      (i.ServersLive → (i.modifyThread u f).ServersLive) ∧
      ∀ k, (i.modifyThread u f).queue k = i.queue k := by
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hX : ∀ x, x ≠ u → (i.modifyThread u f).threadAt x = i.threadAt x := fun x hx =>
    Ipc.IpcStateLemmas.threadAt_modifyThread_ne i f hx
  have hV : ∀ x, (i.modifyThread u f).replyAt x = i.replyAt x ∧
      ((i.modifyThread u f).waitAt x).source = (i.waitAt x).source ∧
      ((i.modifyThread u f).waitAt x = i.waitAt x ∨ (i.modifyThread u f).waitAt x = r) := by
    intro x
    simp only [Ipc.State.replyAt, Ipc.State.waitAt, Ipc.IpcStateLemmas.threadAt_modifyThread]
    split
    · rename_i h; rw [h.1, (hf _).1, (hf _).2]; exact ⟨rfl, hs, .inr rfl⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
  have hRp := fun x => (hV x).1
  have hsrc := fun x => (hV x).2.1
  have hku : ((i.modifyThread u f).waitAt u).kind ≠ .call ∧
      ((i.modifyThread u f).waitAt u).kind ≠ .receive := by
    rcases (hV u).2.2 with e | e <;> rw [e]
    · exact hk
    · rw [hr]; exact ⟨by decide, by decide⟩
  have hwf : (i.modifyThread u f).WellFormed := by
    refine Ipc.EndQueuedLemmas.wf_of hw rfl rfl (Ipc.IpcStateLemmas.modifyThread_length i u f)
      ⟨rfl, rfl, rfl⟩ hw.2.2.2.2.2.2.2.2 (Ipc.IpcStateLemmas.shaped_endpointAt hw) fun x => ?_
    have h := Ipc.EndQueuedLemmas.shaped_reads hw x
    rw [hRp]
    exact ⟨h.1, h.2.1, (hV x).2.2.elim (fun e => by rw [e]; exact h.2.2)
      fun e => by rw [e]; exact hp⟩
  have hq : ∀ k < i.table.capacity .endpoint,
      Ipc.QueueLemmas.QueueOk (i.modifyThread u f) k (i.queue k) := fun k hk' => by
    have q := Ipc.QueueLemmas.queueOk_of_linked (hQ k hk')
    refine Ipc.EndQueuedLemmas.queueOk_congr q rfl rfl rfl (fun x hx => ⟨congrArg _
      (hX x fun e => hk.1 (e ▸ (q.queued x hx).2.1)), by rw [hRp]⟩) fun x _ h1 h2 => ?_
    rw [hRp] at h1
    simp only [Ipc.State.waitsOn, hsrc] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hS', hL', hRH'⟩ := Ipc.EndQueuedLemmas.calls_keep (s := i) (s' := i.modifyThread u f) rfl
    (Ipc.EndQueuedLemmas.serverOf_eq (s := i) hsrc fun _ => rfl)
    (fun x => by rw [hRp]; exact ⟨rfl, rfl, .inl rfl⟩) (fun _ => .inr rfl) hS hL hRH
  refine ⟨hwf, ⟨hR, (Ipc.EndQueuedLemmas.caps_keep rfl hO).1,
    ⟨fun k hk => Ipc.QueueLemmas.queueLinked_of_ok hwf (hq k hk), fun x hx h => ?_⟩,
    ⟨fun k hkc => ?_, fun x hx h => ?_⟩, fun x hx => ?_, fun x hx h => ?_, hS', hL',
    Ipc.EndQueuedLemmas.acyclic_of_calls (s := i) rfl hsrc (fun _ => rfl)
      (fun x => .inr (by rw [hRp])) hA, hRH'⟩, fun h x hx hd => ?_, fun k => ?_⟩
  · rw [hRp] at h; rw [hsrc]; exact hQ2 x hx h
  · have h := hRW k hkc
    have he : (i.modifyThread u f).endpointAt k = i.endpointAt k := rfl
    simp only [receiverWaitsFor, he] at h ⊢
    cases hv : (i.endpointAt k).receiver with
    | none => rfl
    | some v =>
      simp only [hv, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      have hvu : v ≠ u := fun e => hk.2 (e ▸ h.1.1.1.1.1.2)
      simpa only [Ipc.State.waitsOn, Ipc.State.waitAt, hX v hvu, hRp] using h
  · have hxu : x ≠ u := fun e => hku.2 (e ▸ h)
    rw [Ipc.State.waitAt, hX x hxu] at h ⊢; exact hRW2 x hx h
  · rw [hRp]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, (hC x hx).2⟩
    · have h := (hC x hx).1.1 h
      rw [Ipc.State.waitAt, hX x fun e => hk.1 (e ▸ h)]; exact h
    · rw [Ipc.State.waitAt, hX x fun e => hku.1 (e ▸ h)] at h; exact (hC x hx).1.2 h
  · have hxu : x ≠ u := fun e => h.elim (fun h => hku.1 (e ▸ h)) fun h => hku.2 (e ▸ h)
    rw [Ipc.State.waitAt, hX x hxu] at h; rw [hX x hxu]; exact hWB x hx h
  · rw [hRp] at hd; rw [hsrc]; exact h x hx hd
  · by_cases hk : k < i.table.capacity .endpoint
    · exact Ipc.QueueLemmas.queue_eq_of_ok hwf (hq k hk)
    · have e : i.endpointAt k = .cleared := Ipc.IpcStateLemmas.endpointAt_of_le
        (Nat.le_trans (Nat.le_of_eq hw.2.1) (Nat.le_of_not_lt hk))
      have e' : (i.modifyThread u f).endpointAt k = .cleared := e
      rw [Ipc.State.queue, Ipc.State.queue, e, e']
      exact (Ipc.IpcStateLemmas.queueFrom_none _ _).trans
        (Ipc.IpcStateLemmas.queueFrom_none _ _).symm

private theorem synced_ended (hs : Synced s) (hw : w.WellFormed ∧ w.Holds)
    (hf : w.caps = s.waits.caps ∧ w.bounds = s.waits.bounds ∧
      w.notifications.length = s.waits.notifications.length ∧
      w.threads.length = s.waits.threads.length)
    (hx : ∀ x, x ≠ u → w.ipcWait x = s.waits.ipcWait x)
    (hu : (w.waitAt u).source = (s.waits.waitAt u).source)
    (hk : (s.waits.waitAt u).kind ≠ .call ∧ (s.waits.waitAt u).kind ≠ .receive)
    (hk' : (w.waitAt u).kind = .none) (wake : Bool) :
    Synced (ended s w u wake) ∧ (ended s w u wake).waits = w ∧
      ∀ k, (ended s w u wake).ipc.queue k = s.ipc.queue k := by
  have hW : (ended s w u wake).waits = w := waits_putWaits (s := s) hf.1 hf.2.1
  have hcap : w.threadCapacity = s.ipc.threadCapacity :=
    congrArg (fun c : Capabilities.State => c.objects.capacity .thread) hf.1
  have hl := (Waits.WaitStateLemmas.thread_shape hw.1 u).2.1
  simp only [Waits.Links.shaped, Bool.and_eq_true, hcap] at hl
  have ha := kind_of_aligned hs.aligned u
  have hn : ∀ (w : Waits.State) x, (w.ipcWait x).kind = .none ↔ (w.waitAt x).kind = .none :=
    fun w x => by
      cases h : (w.waitAt x).kind <;> simp [Waits.State.ipcWait, Waits.State.ipcKind, h]
  obtain ⟨c1, c2, c3, c4⟩ := calls_kept (u := u) (r := w.ipcWait u)
    (f := fun x => { x with wait := w.ipcWait u, run := if wake then .ready else x.run })
    hs.calls.1 hs.calls.2 ⟨mt ha.2.1.1 hk.1, mt ha.2.2.1 hk.2⟩ (fun _ => ⟨rfl, rfl⟩)
    ((hn w u).2 hk') (by rw [aligned_all hs.aligned u]; exact congrArg (·.getD ⟨0, 0, 0⟩) hu)
    (by simpa [Waits.State.ipcWait, hk'] using hl)
  refine ⟨
    { table := hs.table
      sizes := ⟨List.length_set.trans hs.sizes.1, hf.2.2.2.trans hs.sizes.2.1, hs.sizes.2.2.1,
        hf.2.2.1.trans hs.sizes.2.2.2⟩
      calls := ⟨c1, c2⟩
      live := ⟨hs.live.1, c3 hs.live.2⟩
      waits := by rw [State.WaitsHold, hW]; exact hw
      aligned := ⟨(List.length_set.trans hs.aligned.1).trans (by rw [hW]; exact hf.2.2.2.symm),
        fun x hxl => ?_⟩
      owned := hs.owned
      pools := hs.pools
      ledger := hs.ledger
      alive := fun x hxk => ?_ }, hW, c4⟩
  · rw [hW] at hxl ⊢
    rw [Ipc.State.waitAt, ended_slot]
    split
    · rename_i h; rw [h.1]
    · rename_i h
      exact (aligned_all hs.aligned x).trans (hx x fun e => h ⟨e, e ▸
        Nat.lt_of_lt_of_eq hxl (hf.2.2.2.trans hs.aligned.1.symm)⟩).symm
  · rw [hW] at hxk
    exact hs.alive x fun h => hxk ((hn w x).1 (by
      rw [hx x fun e => hxk (e ▸ hk')]; exact (hn _ x).2 h))

private theorem ends_ended {keys : List Waits.Key} {r : Option Waits.Results} {gone : List Nat}
    (hs : Synced s) (hw : w.WellFormed ∧ w.Holds) (hf : Waits.State.SameOutside keys s.waits w)
    (h : Waits.WaitStepLemmas.Ends s.waits w u r none gone)
    (hk : (s.waits.waitAt u).kind ≠ .call ∧ (s.waits.waitAt u).kind ≠ .receive)
    (hg : gone ≠ [] → (s.waits.waitAt u).kind = .waitSet) (wake : Bool) :
    Synced (ended s w u wake) ∧ Ends s (ended s w u wake) [⟨u, r, gone, wake⟩] := by
  obtain ⟨S, hW, hq⟩ := synced_ended hs hw ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩
    (fun x hx => Waits.WaitAlignLemmas.ipcWait_of_keeps (h.keeps x hx) (h.fields x).2.1
      (h.links x hx)) (h.fields u).1 hk h.kind wake
  have hu : u < s.threads.length := by
    rw [hs.sizes.1, ← hs.sizes.2.1]; exact Waits.WaitStateLemmas.lt_of_kind h.waits
  have hX := fun x (hx : x ≠ u) => (ended_slot s w u wake x).trans (ite_eq_right fun h => hx h.1)
  have hU := (ended_slot s w u wake u).trans (ite_eq_left ⟨rfl, hu⟩)
  have hR : ∀ x, (ended s w u wake).ipc.replyAt x = s.ipc.replyAt x := fun x => by
    rw [Ipc.State.replyAt, ended_slot]; split
    · rename_i h; rw [h.1]; rfl
    · rfl
  have hc : (s.ipc.replyAt u).call = .none := Decidable.byContradiction fun h' =>
    hk.1 ((kind_of_aligned hs.aligned u).2.1.1
      ((hs.calls.2.2.2.2.2.1 u (Nat.lt_of_lt_of_eq hu hs.sizes.1)).1.1 h'))
  have hm : ∀ x, (s.ipc.waitAt x).kind = .call ∨ (s.ipc.waitAt x).kind = .receive →
      (!([⟨u, r, gone, wake⟩].map Ending.thread).contains x) = true := fun x h' => by
    have ha := kind_of_aligned hs.aligned x
    have : x ≠ u := fun e => h'.elim (fun h => hk.1 (e ▸ ha.2.1.1 h)) fun h => hk.2 (e ▸ ha.2.2.1 h)
    simpa using this
  refine ⟨S,
    { frame := rfl
      bound := fun _ => rfl
      once := by simp
      kept := fun x hx => ?_
      ended := fun e he => ?_
      serving := fun x => by
        simp only [hR]; exact serving_eq hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1 x
      queues := fun q => ?_
      calls := fun k => (hq k).trans (List.filter_eq_self.2 fun x hx =>
        hm x (.inl (call_of_queue hs hx).2)).symm
      receivers := fun k => ?_ }⟩
  · have hx : x ≠ u := by simpa using hx
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := h.keeps x hx
    exact ⟨by rw [hW]; simp only [bare, k1, k2, (h.fields x).2.1, k3, k4, k5, k6],
      by rw [hW]; exact hf.2.2.1 x, by rw [hW]; exact k8, by rw [hW]; exact k7,
      congrArg Ipc.ThreadSlot.run (hX x hx), by rw [hR]⟩
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨k2, k9, k3, k4, k5⟩ := h.fields u
    exact ⟨⟨h.waits, h.unpaused⟩,
      by rw [hW]; simp only [bare, h.kind, h.pause, h.unpaused, k2, k9, k3, k4, k5],
      by rw [hW]; exact hf.2.2.1 u, by rw [hW]; exact h.results, by rw [hW]; exact h.sources, hg,
      (congrArg Ipc.ThreadSlot.run hU :), by rw [hR, hc]; exact ⟨rfl, rfl⟩⟩
  · rw [hW, h.queue q, ((chained_of_settled hs.waits.1 (holds_iff.1 hs.waits.2).1).chain
      q).nodup.erase_eq_filter]
    exact List.filter_congr fun x _ => by
      simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
        bne]
  · cases hv : (s.ipc.endpointAt k).receiver with
    | none => exact hv
    | some v =>
      exact Eq.trans hv (Option.filter_some_pos (p := fun x =>
        !([⟨u, r, gone, wake⟩].map Ending.thread).contains x)
        (hm v (.inr (receive_of_receiver hs hv)))).symm

/-! ## What the entries share -/

private theorem map_ok {ε α β : Type} {r : Except ε α} {a : α} (f : α → β) (h : r = .ok a) :
    r.map f = .ok (f a) := by rw [h]; rfl

private theorem none_ends (hs : Synced s) : Ends s s [] :=
  Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1

private theorem ipcWait_slot {w w' : Waits.State} {x : Nat} (h : w'.threadAt x = w.threadAt x) :
    w'.ipcWait x = w.ipcWait x :=
  Waits.WaitAlignLemmas.ipcWait_congr (congrArg (fun y : Waits.ThreadSlot => bare y.wait) h)
    (fun j => congrArg (fun y : Waits.ThreadSlot =>
      (y.registrations.getD j none).map (·.source)) h)
    fun _ => congrArg (fun y : Waits.ThreadSlot => y.wait.queue) h

/-- A reference resolves in the waits view as in the object table. -/
private theorem isOk_resolve (s : State) (r : ObjectRef) :
    Waits.isOk (s.waits.resolveThread r) = Waits.isOk (s.table.resolve r .thread) ∧
      Waits.isOk (s.waits.resolveNotification r) = s.liveNotification r := by
  rw [Waits.State.resolveThread, Waits.State.resolveNotification, State.liveNotification,
    show s.waits.table = s.table from rfl]
  constructor <;> split <;> simp [Waits.isOk, *]

private theorem resolve_thread (hs : Synced s) (ht : s.occupied .thread t = true) :
    s.waits.resolveThread (s.threadRef t) = .ok t ∧ (s.threadRef t).slot.toNat = t := by
  have e : (s.threadRef t).slot.toNat = t := refAt_slot (occupied_lt ht)
  have h := Waits.WaitStateLemmas.isOk_resolveThread.1 (((isOk_resolve s _).1.trans
    (named_eq (q := .thread) (k := .thread) rfl _).symm).trans (named_refAt hs.table ht))
  exact ⟨h.trans (congrArg _ e), e⟩

/-- The end of the wait of a thread that the entry makes ready. -/
private theorem completes {keys : List Waits.Key} {o : Option ObjectRef}
    {r : Option Waits.Results} {gone : List Nat} (hs : Synced s) (hw : w.WellFormed ∧ w.Holds)
    (hf : Waits.State.SameOutside keys s.waits w)
    (h : Waits.WaitStepLemmas.Ends s.waits w u r none gone)
    (hk : (s.waits.waitAt u).kind = .notification ∨ (s.waits.waitAt u).kind = .waitSet)
    (hg : gone ≠ [] → (s.waits.waitAt u).kind = .waitSet)
    (ho : SpecProperties.Waits.slotOf o = some u) :
    s.afterCompletion (.ok (w, o)) = .ok (ended s w u true, some u) ∧
      Synced (ended s w u true) ∧ Ends s (ended s w u true) [⟨u, r, gone, true⟩] := by
  obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  refine ⟨afterCompletion_ok.2 (.inr ⟨w, x, rfl, rfl, hs.alive _ h.waits, rfl⟩),
    ends_ended hs hw hf h ?_ hg true⟩
  rcases hk with hk | hk <;> rw [hk] <;> exact ⟨by decide, by decide⟩

private theorem synced_words (hs : Synced s) (h : SameButWords s.waits w)
    (hw : w.WellFormed ∧ w.Holds) : Synced (s.putWaits w) ∧ Ends s (s.putWaits w) [] := by
  have hW : (s.putWaits w).waits = w := waits_putWaits h.caps h.bounds
  have hl : s.waits.threads.length ≤ s.threads.length :=
    Nat.le_of_eq (hs.sizes.2.1.trans hs.sizes.1.symm)
  have hk : (s.waits.waitAt s.threads.length).kind = .none := by
    rw [Waits.State.waitAt, Waits.WaitStateLemmas.threadAt_of_le hl]; rfl
  have S := (synced_ended (u := s.threads.length) hs hw ⟨h.caps, h.bounds, h.notifications,
    congrArg _ h.threads⟩ (fun x _ => ipcWait_slot (congrFun h.threadAt x)) (by rw [h.waitAt])
    (by rw [hk]; exact ⟨by decide, by decide⟩) (by rw [h.waitAt]; exact hk) false).1
  rw [ended, List.set_eq_of_length_le (Nat.le_refl _)] at S
  exact ⟨S, ends_quiet hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1 rfl rfl rfl h.threads
    (by rw [hW]; exact h.queue)⟩

/-! ## The ends of pauses -/

/-- The state after the end of the pause of thread slot `t`, which is made ready when `wake`. -/
def unpaused (s : State) (t : Nat) (wake : Bool) : State :=
  ended s (s.waits.modifyWait t ({ · with pause := none })) t wake

/-- The end of a pause writes the pause of that thread in both of its records and whether it is
ready, and nothing else: no wait ends, and every queue is as it was. -/
theorem unpaused_effect (hs : Synced s) (hp : (s.waits.waitAt t).pause ≠ none) (wake : Bool) :
    Synced (unpaused s t wake) ∧
      { unpaused s t wake with threads := s.threads, waiting := s.waiting } = s ∧
      (unpaused s t wake).waits.queue = s.waits.queue ∧
      (∀ k, (unpaused s t wake).ipc.queue k = s.ipc.queue k) ∧
      (∀ x, x ≠ t → (unpaused s t wake).waits.threadAt x = s.waits.threadAt x ∧
        (unpaused s t wake).ipc.threadAt x = s.ipc.threadAt x) ∧
      (unpaused s t wake).waits.threadAt t =
        { s.waits.threadAt t with wait := { s.waits.waitAt t with pause := none } } ∧
      (unpaused s t wake).ipc.threadAt t = { s.ipc.threadAt t with
        wait := { s.ipc.waitAt t with pause := none }
        run := if wake then .ready else (s.ipc.threadAt t).run } := by
  have ht := Waits.WaitStateLemmas.lt_of_pause hp
  have g := Waits.WaitSmallLemmas.clearPause_step ht
  have hk := hs.waits.2.2.2.2.2.2.2.2 t (hs.waits.1.2.2.1 ▸ ht) hp
  have hw : (s.waits.modifyWait t ({ · with pause := none })).waitAt t =
    { s.waits.waitAt t with pause := none } := congrArg Waits.ThreadSlot.wait g.slot
  have hi : (s.waits.modifyWait t ({ · with pause := none })).ipcWait t =
      { s.ipc.waitAt t with pause := none } := by
    rw [aligned_all hs.aligned t]
    simp only [Waits.State.ipcWait, Waits.State.ipcKind, hw, hk]
  obtain ⟨S, hW, hq⟩ := synced_ended hs
    (Waits.WaitSmallLemmas.clearPause_holds hs.waits.1 hs.waits.2 hp)
    ⟨g.caps, g.bounds, congrArg List.length g.notifications, g.threads⟩
    (fun x hx => ipcWait_slot (g.others x hx)) (congrArg Waits.WaitRecord.source hw :)
    (by rw [hk]; exact ⟨by decide, by decide⟩) ((congrArg Waits.WaitRecord.kind hw :).trans hk) wake
  refine ⟨S, rfl, (congrArg Waits.State.queue hW).trans g.queue, hq, fun x hx =>
    ⟨(congrArg (·.threadAt x) hW).trans (g.others x hx),
      (ended_slot ..).trans (ite_eq_right fun h => hx h.1)⟩,
    (congrArg (·.threadAt t) hW).trans g.slot, (ended_slot ..).trans ?_⟩
  rw [ite_eq_left ⟨rfl, Nat.lt_of_lt_of_eq ht (hs.sizes.2.1.trans hs.sizes.1.symm)⟩, hi]

/-- `waits::unpause` of an occupied thread slot ends its pause when it names the entry. The
scheduler must not have removed a thread whose pause ends. -/
theorem unpause_eq {e : EntryRef} (hs : Synced s) (ht : s.occupied .thread t = true)
    (hp : (s.waits.waitAt t).pause = some e → s.schedulable t = true) :
    s.unpause t e = .ok (if (s.waits.waitAt t).pause = some e then unpaused s t true else s) := by
  obtain ⟨hr, he⟩ := resolve_thread hs ht
  have hc : s.waits.unpause (s.threadRef t) e = .ok (if (s.waits.waitAt t).pause == some e then
      (s.waits.modifyWait t ({ · with pause := none }), some (s.threadRef t))
      else (s.waits, none)) := by
    unfold Waits.State.unpause; rw [hr]; dsimp only [bind, Except.bind]; split <;> rfl
  by_cases h : (s.waits.waitAt t).pause = some e
  · rw [ite_eq_left (beq_iff_eq.2 h)] at hc
    rw [ite_eq_left h]
    exact map_ok Prod.fst (a := (_, some t)) (afterCompletion_ok.2
      (.inr ⟨_, _, hc, by rw [he], by rw [he]; exact hp h, by rw [he]; rfl⟩))
  · rw [ite_eq_right fun h' => h (beq_iff_eq.1 h')] at hc
    rw [ite_eq_right h]
    exact map_ok Prod.fst (a := (s, none)) (afterCompletion_ok.2 (.inl ⟨_, hc, rfl, rfl⟩))

/-- Whether the pause of thread slot `x` names one of the entries `l`, of its own process. -/
def PauseAmong (s : State) (l : List EntryRef) (x : Nat) : Prop :=
  ∃ e ∈ l, (s.waits.waitAt x).pause = some e ∧
    s.threadOf (s.processRef e.process.toNat) = some x

/-- The ends of the pauses that name the entries `l`, one after the other. The premises: a paused
thread in an occupied slot is not removed, and the process of each entry has a thread. The threads
that `PauseAmong` names are unpaused and ready, and every other slot is as it was. -/
theorem unpauseHolders : ∀ (l : List EntryRef) {s : State}, Synced s →
    (∀ x, s.occupied .thread x = true → (s.waits.waitAt x).pause ≠ none →
      s.schedulable x = true) →
    (∀ e ∈ l, ∃ x, s.threadOf (s.processRef e.process.toNat) = some x ∧
      s.occupied .thread x = true) →
    ∃ s', l.foldlM (·.unpauseHolder ·) s = .ok s' ∧ Synced s' ∧
      (∀ x, s'.occupied .thread x = true → (s'.waits.waitAt x).pause ≠ none →
        s'.schedulable x = true) ∧
      { s' with threads := s.threads, waiting := s.waiting } = s ∧
      s'.waits.queue = s.waits.queue ∧ (∀ k, s'.ipc.queue k = s.ipc.queue k) ∧
      ∀ x, PauseAmong s l x ∧ s'.waits.threadAt x =
            { s.waits.threadAt x with wait := { s.waits.waitAt x with pause := none } } ∧
          s'.ipc.threadAt x = { s.ipc.threadAt x with
            wait := { s.ipc.waitAt x with pause := none }, run := .ready } ∨
        ¬ PauseAmong s l x ∧ s'.waits.threadAt x = s.waits.threadAt x ∧
          s'.ipc.threadAt x = s.ipc.threadAt x
  | [], s, hs, hp, _ => ⟨s, rfl, hs, hp, rfl, rfl, fun _ => rfl, fun _ => .inr
      ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, rfl, rfl⟩⟩
  | e :: l, s, hs, hp, hl => by
    obtain ⟨t, ht, ho⟩ := hl e (List.mem_cons_self ..)
    have hl' := fun a ha => hl a (List.mem_cons_of_mem e ha)
    have h1 : s.unpauseHolder e = .ok
        (if (s.waits.waitAt t).pause = some e then unpaused s t true else s) := by
      unfold State.unpauseHolder; rw [thread_ok.2 ht]
      exact unpause_eq hs ho fun h => hp t ho (by rw [h]; exact Option.some_ne_none e)
    have more : ∀ {x}, PauseAmong s l x → PauseAmong s (e :: l) x := fun ⟨a, ha, h⟩ =>
      ⟨a, List.mem_cons_of_mem e ha, h⟩
    have fewer : ∀ {x}, ¬ PauseAmong s l x → ((s.waits.waitAt x).pause = some e → x ≠ t) →
        ¬ PauseAmong s (e :: l) x := fun h hx ⟨a, ha, h2, h3⟩ => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hx h2 (Option.some.inj (h3.symm.trans ht))
      · exact h ⟨a, ha, h2, h3⟩
    by_cases hpe : (s.waits.waitAt t).pause = some e
    · rw [ite_eq_left hpe] at h1
      obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := unpaused_effect hs (t := t)
        (by rw [hpe]; exact Option.some_ne_none e) true
      have v5 : ((unpaused s t true).waits.waitAt t).pause = none :=
        (congrArg (fun y : Waits.ThreadSlot => y.wait.pause) u6 :)
      have v6 : ∀ x, x ≠ t → (unpaused s t true).waits.waitAt x = s.waits.waitAt x := fun x hx =>
        congrArg Waits.ThreadSlot.wait (u5 x hx).1
      obtain ⟨s', r1, r2, r3, r4, r5, r6, r7⟩ := unpauseHolders l u1
        (fun x ho hx => hp x ho (by rwa [v6 x fun h => hx (h ▸ v5)] at hx)) hl'
      refine ⟨s', exc_bind_ok.2 ⟨_, h1, r1⟩, r2, r3, (congrArg (fun y : State =>
        { y with threads := s.threads, waiting := s.waiting }) r4).trans u2, r5.trans u3,
        fun k => (r6 k).trans (u4 k), fun x => ?_⟩
      by_cases hx : x = t
      · subst hx
        rcases r7 x with ⟨⟨a, -, ha, -⟩, -⟩ | ⟨-, g1, g2⟩
        · rw [v5] at ha; cases ha
        · exact .inl ⟨⟨e, List.mem_cons_self .., hpe, ht⟩, g1.trans u6, g2.trans u7⟩
      · have g := r7 x
        simp only [PauseAmong, v6 x hx, show (unpaused s t true).ipc.waitAt x = s.ipc.waitAt x from
          congrArg Ipc.ThreadSlot.wait (u5 x hx).2, u5 x hx] at g
        exact g.imp (fun h => ⟨more h.1, h.2⟩) fun h => ⟨fewer h.1 fun _ => hx, h.2⟩
    · rw [ite_eq_right hpe] at h1
      obtain ⟨s', r1, r2, r3, r4, r5, r6, r7⟩ := unpauseHolders l hs hp hl'
      exact ⟨s', exc_bind_ok.2 ⟨s, h1, r1⟩, r2, r3, r4, r5, r6, fun x => (r7 x).imp
        (fun h => ⟨more h.1, h.2⟩) fun h => ⟨fewer h.1 fun h' hx => hpe (hx ▸ h'), h.2⟩⟩

/-! ## `cancel` -/

/-- `waits::cancel` of an occupied thread slot: its wait on a notification, on its wait set or in
a sleep ends without a result and the thread is not made ready; or its pause ends; or nothing
changes, for a wait of the IPC component and without a wait and a pause. -/
theorem cancel_synced (hs : Synced s) (ht : s.occupied .thread t = true) :
    ∃ s', s.cancel t = .ok s' ∧ Synced s' ∧
      (((s.waits.waitAt t).kind = .notification ∨ (s.waits.waitAt t).kind = .waitSet ∨
            (s.waits.waitAt t).kind = .sleep) ∧ Ends s s' [⟨t, none, [], false⟩] ∨
        (s.waits.waitAt t).pause ≠ none ∧ s' = unpaused s t false ∨
        ((s.waits.waitAt t).kind = .none ∧ (s.waits.waitAt t).pause = none ∨
            (s.waits.waitAt t).kind = .call ∨ (s.waits.waitAt t).kind = .receive) ∧ s' = s) := by
  obtain ⟨hr, he⟩ := resolve_thread hs ht
  have h0 := (holds_iff.1 hs.waits.2).1
  have hok := (Waits.WaitResultLemmas.total_thread (s := s.waits) (t := s.threadRef t)
    (by rw [hr]; rfl)).2.2.2
  cases hc : s.waits.cancel (s.threadRef t) with
  | error x => rw [hc] at hok; cases hok
  | ok w =>
    have hE : s.cancel t = .ok (ended s w t false) := by unfold State.cancel; rw [hc]; rfl
    obtain ⟨-, h⟩ := Waits.WaitEntryLemmas.cancel_ok hc
    rw [he] at h
    rcases h with ⟨hk, e⟩ | ⟨-, hp, rfl⟩ | ⟨hk, rfl⟩
    · have hk' : (s.waits.waitAt t).kind ≠ .none ∧ (s.waits.waitAt t).kind ≠ .call ∧
          (s.waits.waitAt t).kind ≠ .receive := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> decide
      have E := Waits.WaitStepLemmas.ends_of_endStep hs.waits.1 h0
        (Waits.WaitEndLemmas.endWait_step hs.waits.1 h0 hk'.1 none none [])
      obtain ⟨S, E⟩ := ends_ended hs
        (Waits.WaitStepLemmas.cancel_holds hs.waits.1 hs.waits.2 ⟨_, hc⟩)
        (Waits.WaitKeysLemmas.cancel_within hs.waits.1 h0 hc) (e ▸ E) hk'.2
        (fun h => absurd rfl h) false
      exact ⟨_, hE, S, .inl ⟨hk, E⟩⟩
    · exact ⟨_, hE, (unpaused_effect hs hp false).1, .inr (.inl ⟨hp, rfl⟩)⟩
    · have e : ended s s.waits t false = s := by
        have hl : t < s.threads.length := Nat.lt_of_lt_of_eq (occupied_lt ht) hs.sizes.1.symm
        have e : { s.ipc.threadAt t with
            wait := s.waits.ipcWait t, run := (s.ipc.threadAt t).run } = s.threads[t] := by
          rw [← aligned_all hs.aligned t]
          simp [Ipc.State.waitAt, Ipc.State.threadAt, State.ipc, hl]
        exact congrArg (fun l : List Ipc.ThreadSlot => { s with threads := l })
          ((congrArg (s.threads.set t) e).trans (List.set_getElem_self hl))
      exact ⟨s, hE.trans (congrArg _ e), hs, .inr (.inr ⟨hk, rfl⟩)⟩

/-! ## `signal` and the death notifications -/

/-- An end of a wait that a signal of the notification of slot `k` makes: with success, of a thread
that waits on the notification, direct or on its wait set, which is made ready. -/
def Signalled (s : State) (k : Nat) (e : Ending) : Prop :=
  e.woken = true ∧ e.gone = [] ∧ (∃ x, e.results = some ⟨.success, x⟩) ∧
    .waiters k ∈ s.waits.queuesOf e.thread

/-- `waits::signal` of a live notification ends the wait of at most one thread. -/
theorem signal_synced {n : ObjectRef} {bits : UInt64} (hs : Synced s)
    (hn : s.liveNotification n = true) (hb : bits ≠ 0) :
    ∃ s' l, s.signal n bits = .ok s' ∧ Synced s' ∧ Ends s s' l ∧ l.length ≤ 1 ∧
      ∀ e ∈ l, Signalled s n.slot.toNat e := by
  have h0 := (holds_iff.1 hs.waits.2).1
  obtain ⟨⟨w, o⟩, hc⟩ : ∃ a, s.waits.signal (.reference n) bits = .ok a := by
    have hr := (isOk_resolve s n).2.trans hn
    cases hi : s.waits.resolveNotification n with
    | error y => rw [hi] at hr; cases hr
    | ok i =>
      unfold Waits.State.signal
      simp only [beq_eq_false_iff_ne.2 hb, Waits.State.resolveSignal, hi, Bool.false_eq_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
      split <;> exact ⟨_, rfl⟩
  have hf := Waits.WaitKeysLemmas.signal_within hs.waits.1 h0 hc
  obtain ⟨i, hi, hil, -, hw, h⟩ := Waits.WaitStepLemmas.signal_step hs.waits.1 hs.waits.2 hc
  obtain ⟨rfl, -⟩ := Waits.WaitStateLemmas.resolveNotification_ok hi
  have h : (∃ u x, Waits.WaitStepLemmas.Ends s.waits w u (some ⟨.success, x⟩) none [] ∧
      SpecProperties.Waits.slotOf o = some u ∧ .waiters n.slot.toNat ∈ s.waits.queuesOf u) ∨
      o = none := by
    rcases h with ⟨u, T, -, E⟩ | ⟨u, -, T, -, -, -, E⟩ | ⟨-, -, ho, -, -⟩
    · exact .inl ⟨u, _, E, T.slot, Waits.WaitStateLemmas.waiters_mem_queuesOf.2
        (.inl (Waits.WaitStateLemmas.direct_mem_queuesOf.1 T.mem))⟩
    · exact .inl ⟨u, _, E, T.slot, T.mem⟩
    · exact .inr ho
  rcases h with ⟨u, x, E, ho, hq⟩ | rfl
  · obtain ⟨c1, c2, c3⟩ := completes hs hw hf E
      ((Waits.WaitStateLemmas.waiters_mem_queuesOf.1 hq).imp And.left And.left)
      (fun h => absurd rfl h) ho
    refine ⟨_, _, map_ok Prod.fst ((congrArg s.afterCompletion hc).trans c1), c2, c3,
      Nat.le_refl 1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    exact ⟨rfl, rfl, ⟨x, rfl⟩, hq⟩
  · obtain ⟨j, -, hj, -, ⟨u, -, -, h⟩ | ⟨u, -, -, -, h⟩ | ⟨-, -, rfl, -⟩⟩ :=
      Waits.WaitEntryLemmas.signal_ok hc
    · cases h
    · cases h
    · obtain ⟨S, E⟩ := synced_words hs
        (Waits.WaitSmallLemmas.addBits_step bits (hs.waits.1.2.1 ▸ hj)).same hw
      exact ⟨_, [], map_ok Prod.fst (a := (_, none))
        (afterCompletion_ok.2 (.inl ⟨_, hc, rfl, rfl⟩)), S, E, Nat.zero_le 1,
        fun e he => absurd he List.not_mem_nil⟩

/-- The death notifications of the registrations `ws` end the waits of threads that wait on one
of the notifications of them that are live, and make each of these threads ready. -/
theorem notify_synced : ∀ (ws : List (Option Registration)) {s : State}, Synced s →
    (∀ r, some r ∈ ws → r.bits ≠ 0) →
    ∃ s' l, s.notify ws = .ok s' ∧ Synced s' ∧ Ends s s' l ∧
      ∀ e ∈ l, ∃ r, some r ∈ ws ∧ s.liveNotification r.notification = true ∧
        Signalled s r.notification.slot.toNat e
  | [], s, hs, _ => ⟨s, [], rfl, hs, none_ends hs, fun _ he => absurd he List.not_mem_nil⟩
  | none :: ws, _, hs, hb =>
    have ⟨s', l, g1, g2, g3, g4⟩ := notify_synced ws hs fun r hr => hb r (.tail _ hr)
    ⟨s', l, g1, g2, g3, fun e he => have ⟨r, hr, d⟩ := g4 e he; ⟨r, .tail _ hr, d⟩⟩
  | some r :: ws, s, hs, hb => by
    have hb' := fun r hr => hb r (.tail _ hr)
    by_cases hl : s.liveNotification r.notification = true
    · obtain ⟨s1, l, h1, h2, h3, -, h4⟩ := signal_synced hs hl (hb r (.head _))
      obtain ⟨s', m, g1, g2, g3, g4⟩ := notify_synced ws h2 hb'
      refine ⟨s', l ++ m, exc_bind_ok.2 ⟨s1, (ite_eq_left hl).trans h1, g1⟩, g2,
        Ends.trans h3 g3, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact ⟨r, .head _, hl, h4 e he⟩
      · obtain ⟨q, hr, d, a, b, c, hq⟩ := g4 e he
        rw [SlotKept.queuesOf (Ends.later h3 g3 he)] at hq
        exact ⟨q, .tail _ hr,
          (congrFun (congrArg State.liveNotification h3.frame :) _).symm.trans d, a, b, c, hq⟩
    · obtain ⟨s', l, g1, g2, g3, g4⟩ := notify_synced ws hs hb'
      exact ⟨s', l, exc_bind_ok.2 ⟨s, ite_eq_right hl, g1⟩, g2, g3, fun e he =>
        have ⟨r, hr, d⟩ := g4 e he; ⟨r, .tail _ hr, d⟩⟩

/-! ## `drain` -/

/-- An end of a wait that the drain of the notification of slot `k` makes: of a direct wait on it
with `PeerClosed`, or of a wait on a wait set at a position that registers it, which goes. -/
def Drained (s : State) (k : Nat) (e : Ending) : Prop :=
  e.woken = true ∧ .waiters k ∈ s.waits.queuesOf e.thread ∧
    ((s.waits.waitAt e.thread).kind = .notification ∧ e.gone = [] ∧
        e.results = some (.only .peerClosed) ∨
      (s.waits.waitAt e.thread).kind = .waitSet ∧ ∃ j x, e.gone = [j] ∧
        (s.waits.registrationAt e.thread j).any (·.source.names k) = true ∧
        e.results = some ⟨.success, x⟩)

private theorem drainFrom_of {target : Waits.DrainTarget} (m : Nat)
    (h : s.afterCompletion (s.waits.drain target) = .ok (s', some u)) :
    s.drainFrom target (m + 1) = s'.drainFrom target m := by rw [State.drainFrom, h]; rfl

private theorem drainFrom_done {target : Waits.DrainTarget} (m : Nat)
    (h : s.waits.drain target = .ok (s.waits, none)) : s.drainFrom target (m + 1) = .ok s := by
  rw [State.drainFrom, h]; rfl

private theorem drainFrom_synced {n : ObjectRef} : ∀ (m : Nat) {s : State}, Synced s →
    s.liveNotification n = true → (s.waits.queue (.waiters n.slot.toNat)).length < m →
    ∃ s' l, s.drainFrom (.notification n) m = .ok s' ∧ Synced s' ∧ Ends s s' l ∧
      s'.waits.queue (.waiters n.slot.toNat) = [] ∧ ∀ e ∈ l, Drained s n.slot.toNat e
  | 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, s, hs, hn, hm => by
    have h0 := (holds_iff.1 hs.waits.2).1
    have hok := Waits.WaitResultLemmas.total_notification ((isOk_resolve s n).2.trans hn)
    cases hc : s.waits.drain (.notification n) with
    | error x => rw [hc] at hok; cases hok
    | ok a =>
      obtain ⟨w, o⟩ := a
      obtain ⟨u, r, gone, T, E, hg, D⟩ | ⟨he, rfl, rfl⟩ : (∃ u r gone,
          Waits.WaitStepLemmas.Takes s.waits (.waiters n.slot.toNat) u o ∧
          Waits.WaitEndLemmas.EndStep s.waits w u r none gone ∧
          (gone ≠ [] → (s.waits.waitAt u).kind = .waitSet) ∧
          Drained s n.slot.toNat ⟨u, r, gone, true⟩) ∨
          s.waits.queue (.waiters n.slot.toNat) = [] ∧ w = s.waits ∧ o = none := by
        obtain ⟨-, ⟨u, j, T, hk, hj, -, E⟩ | ⟨u, T, hk, E⟩ | h⟩ :=
          Waits.WaitStepLemmas.drainNotification_step hs.waits.1 hs.waits.2 hc
        · exact .inl ⟨u, _, _, T, E, fun _ => hk, rfl, T.mem, .inr ⟨hk, j, _, rfl, hj, rfl⟩⟩
        · exact .inl ⟨u, _, _, T, E, fun h => absurd rfl h, rfl, T.mem, .inl ⟨hk, rfl, rfl⟩⟩
        · exact .inr h
      · obtain ⟨c1, c2, c3⟩ := completes hs
          (Waits.WaitStepLemmas.drain_holds hs.waits.1 hs.waits.2 ⟨_, _, hc⟩)
          (Waits.WaitKeysLemmas.drain_within hs.waits.1 h0 hc)
          (Waits.WaitStepLemmas.ends_of_endStep hs.waits.1 h0 E)
          ((Waits.WaitStateLemmas.waiters_mem_queuesOf.1 T.mem).imp And.left And.left) hg T.slot
        obtain ⟨s', l, g1, g2, g3, g4, g5⟩ := drainFrom_synced m c2 hn (by
          rw [c3.queues]
          exact Nat.lt_of_lt_of_le (List.length_filter_lt_length_iff_exists.2
            ⟨u, List.mem_of_mem_head? T.head, by simp⟩) (Nat.le_of_lt_succ hm))
        refine ⟨s', [⟨u, r, gone, true⟩] ++ l, (drainFrom_of m (hc ▸ c1)).trans g1, g2,
          Ends.trans c3 g3, g4, fun e he => ?_⟩
        rcases List.mem_append.1 he with he | he
        · rw [List.mem_singleton.1 he]; exact D
        · have K := Ends.later c3 g3 he
          have d := g5 e he
          rw [Drained, SlotKept.queuesOf K, (SlotKept.kind K).1] at d
          exact ⟨d.1, d.2.1, d.2.2.imp_right fun ⟨k, j, x, y1, y2, y3⟩ => ⟨k, j, x, y1,
            (SlotKept.registered K (·.names n.slot.toNat) j).symm.trans y2, y3⟩⟩
      · exact ⟨s, [], drainFrom_done m hc, hs, none_ends hs, he,
          fun _ h => absurd h List.not_mem_nil⟩

/-- The drain of a live notification ends every wait on it, and no thread is in its two queues
then. -/
theorem drain_notification {n : ObjectRef} (hs : Synced s) (hn : s.liveNotification n = true) :
    ∃ s' l, s.drain (.notification n) = .ok s' ∧ Synced s' ∧ Ends s s' l ∧
      (∀ e ∈ l, Drained s n.slot.toNat e) ∧
      (∀ x, .waiters n.slot.toNat ∉ s'.waits.queuesOf x) ∧
      s'.waits.queue (.waiters n.slot.toNat) = [] ∧
      s'.waits.queue (.direct n.slot.toNat) = [] := by
  obtain ⟨s', l, h1, h2, h3, h4, h5⟩ := drainFrom_synced (s.table.capacity .thread + 1) hs hn
    (Nat.lt_succ_of_le (Waits.WaitOrderLemmas.queue_length_le s.waits _))
  have h0 := (holds_iff.1 h2.waits.2).1
  have hq : ∀ x, .waiters n.slot.toNat ∉ s'.waits.queuesOf x := fun x hx =>
    absurd (h4 ▸ Waits.WaitQueueLemmas.mem_queue_of_settled h2.waits.1 h0 hx) List.not_mem_nil
  refine ⟨s', l, h1, h2, h3, h5, hq, h4, List.eq_nil_iff_forall_not_mem.2 fun x hx => hq x ?_⟩
  exact Waits.WaitStateLemmas.waiters_mem_queuesOf.2 (.inl
    (Waits.WaitStateLemmas.direct_mem_queuesOf.1
      ((chained_of_settled h2.waits.1 h0).member _ x hx)))

private theorem drain_endpoint_one {ep b : ObjectRef} (hs : Synced s)
    (hb : b.pool = s.table.number .thread) :
    (s.waits.drain (.endpoint ep b) = .ok (s.waits, none) ∧
      (Waits.isOk (s.table.resolve b .thread) = true →
        ∀ j, ¬ SpecProperties.Waits.WaitsAt s.waits b.slot.toNat ep j)) ∨
    ∃ s1 j x, b.slot.toNat < s.table.capacity .thread ∧
      SpecProperties.Waits.WaitsAt s.waits b.slot.toNat ep j ∧
      s.afterCompletion (s.waits.drain (.endpoint ep b)) = .ok (s1, some b.slot.toNat) ∧
      Synced s1 ∧ Ends s s1 [⟨b.slot.toNat, some ⟨.success, x⟩, [j], true⟩] := by
  have h0 := (holds_iff.1 hs.waits.2).1
  have hok : Waits.isOk (s.waits.drain (.endpoint ep b)) = true := by
    refine Waits.WaitResultLemmas.isOk_drain ?_
    have hp : s.table.numberNat .thread = b.pool.toNat := by
      rw [hb]; exact (Krepi.Proofs.Objects.wf_number_toNat hs.table .thread).symm
    simp only [Waits.State.drained, Waits.State.resolveThread,
      show s.waits.table = s.table from rfl, Objects.ObjectTable.resolve, Objects.Kind.pool?, hp,
      ne_eq, not_true_eq_false, ↓reduceIte]
    cases s.table.slot? .thread b.slot.toNat with
    | none => rfl
    | some y => dsimp only; cases y.liveAt b.generation <;> rfl
  cases hc : s.waits.drain (.endpoint ep b) with
  | error x => rw [hc] at hok; cases hok
  | ok a =>
    obtain ⟨w, o⟩ := a
    rcases Waits.WaitStepLemmas.drainEndpoint_step hs.waits.1 hs.waits.2 hc with
      ⟨j, h1, h2, rfl, -, E⟩ | ⟨h1, rfl, rfl⟩
    · obtain ⟨c1, c2, c3⟩ := completes hs
        (Waits.WaitStepLemmas.drain_holds hs.waits.1 hs.waits.2 ⟨_, _, hc⟩)
        (Waits.WaitKeysLemmas.drain_within hs.waits.1 h0 hc)
        (Waits.WaitStepLemmas.ends_of_endStep hs.waits.1 h0 E) (.inr h2.1) (fun _ => h2.1)
        (o := some b) rfl
      exact .inr ⟨_, j, _, (Waits.WaitStateLemmas.resolveThread_ok h1).2.1, h2, c1, c2, c3⟩
    · exact .inl ⟨rfl, fun h j hj => h1 ((isOk_resolve s b).1.trans h) ⟨j, hj⟩⟩

/-- The drain of an endpoint with a bound thread of the thread pool ends the wait of that thread on
its wait set, if the endpoint is registered there: the position goes, and the thread is ready. No
position of a live bound thread that waits names the endpoint then. -/
theorem drain_endpoint {ep b : ObjectRef} (hs : Synced s)
    (hb : b.pool = s.table.number .thread) :
    ∃ s' l, s.drain (.endpoint ep b) = .ok s' ∧ Synced s' ∧ Ends s s' l ∧ l.length ≤ 1 ∧
      (∀ e ∈ l, e.thread = b.slot.toNat ∧ e.woken = true ∧ ∃ j x, e.gone = [j] ∧
        SpecProperties.Waits.WaitsAt s.waits b.slot.toNat ep j ∧
        e.results = some ⟨.success, x⟩) ∧
      (Waits.isOk (s.table.resolve b .thread) = true →
        ∀ j, ¬ SpecProperties.Waits.WaitsAt s'.waits b.slot.toNat ep j) := by
  rcases drain_endpoint_one (ep := ep) hs hb with ⟨h1, h2⟩ | ⟨s1, j, x, hlt, hj, h1, h2, h3⟩
  · exact ⟨s, [], drainFrom_done _ h1, hs, none_ends hs, Nat.zero_le 1,
      fun _ h => absurd h List.not_mem_nil, h2⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
    have hk := (SlotEnded.kind (h3.ended _ (List.mem_singleton_self _))).1
    have ht : s1.table = s.table := (Ends.reads h3).2.1
    rcases drain_endpoint_one (ep := ep) h2 (ht ▸ hb) with ⟨g1, g2⟩ | ⟨-, j', -, -, hj', -⟩
    · refine ⟨s1, _, ?_, h2, h3, Nat.le_refl 1, fun e he => ?_, ht ▸ g2⟩
      · rw [State.drain, hm, drainFrom_of _ h1]; exact drainFrom_done m g1
      · obtain rfl := List.mem_singleton.1 he
        exact ⟨rfl, rfl, j, x, rfl, hj, rfl⟩
    · exact absurd (hk.symm.trans hj'.1) (by decide)

/-! ## On any state: what stays -/

/-- What the entries leave of the waits view, the words of the notifications too when `b`. -/
private structure Less (b : Prop) (w w' : Waits.State) : Prop where
  caps : w'.caps = w.caps
  bounds : w'.bounds = w.bounds
  lengths : w'.threads.length = w.threads.length ∧ w'.notifications.length = w.notifications.length
  record : ∀ x, { bare (w'.waitAt x) with kind := .none, pause := none } =
      { bare (w.waitAt x) with kind := .none, pause := none } ∧
    ((w'.waitAt x).kind = .none ∨ (w'.waitAt x).kind = (w.waitAt x).kind) ∧
    ((w'.waitAt x).pause = none ∨ (w'.waitAt x).pause = (w.waitAt x).pause)
  context : ∀ x, (w'.threadAt x).context = (w.threadAt x).context
  words : b → ∀ i, (w'.notificationAt i).word = (w.notificationAt i).word

private theorem Less.refl (b : Prop) (w : Waits.State) : Less b w w :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ => ⟨rfl, .inr rfl, .inr rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

private theorem Less.trans {b : Prop} {w w1 w2 : Waits.State} (h : Less b w w1)
    (h' : Less b w1 w2) : Less b w w2 :=
  ⟨h'.caps.trans h.caps, h'.bounds.trans h.bounds,
    ⟨h'.lengths.1.trans h.lengths.1, h'.lengths.2.trans h.lengths.2⟩, fun x =>
    ⟨(h'.record x).1.trans (h.record x).1, (h'.record x).2.1.elim .inl (· ▸ (h.record x).2.1),
      (h'.record x).2.2.elim .inl (· ▸ (h.record x).2.2)⟩,
    fun x => (h'.context x).trans (h.context x), fun hb i => (h'.words hb i).trans (h.words hb i)⟩

private theorem less_endWait {b : Prop} (w : Waits.State) (u : Nat) (r : Option Waits.Results)
    (gone : List Nat) :
    Less b w (w.endWait u r none gone) ∧ ((w.endWait u r none gone).waitAt u).kind = .none := by
  have g := Waits.WaitCoreLemmas.sameCore_leaveQueues w u
  obtain ⟨⟨a1, a2, a3, -, a5⟩, h1, h2, h3⟩ := Waits.WaitEndLemmas.endWait_reads (s := w) (t := u)
    (r := r) (p := none) (gone := gone) rfl rfl
  have out : ¬ u < (w.leaveQueues u).threads.length → (w.endWait u r none gone).threadAt u =
      .fresh ∧ (w.leaveQueues u).threadAt u = .fresh := fun h =>
    have h := Nat.le_of_not_lt h
    ⟨Waits.WaitStateLemmas.threadAt_of_le (a5 ▸ h), Waits.WaitStateLemmas.threadAt_of_le h⟩
  refine ⟨⟨a1.trans g.caps, a2.trans g.bounds, ⟨a5.trans g.threads,
    (congrArg List.length a3).trans g.notifications⟩, fun x => ?_, fun x => (h2 x).1.trans
    (g.context x), fun _ => Waits.WaitEndLemmas.endWait_word w u r none gone⟩, ?_⟩
  · by_cases hx : x = u ∧ u < (w.leaveQueues u).threads.length
    · rw [hx.1, (h3 hx.2).1]
      exact ⟨congrArg (fun y : Waits.WaitRecord => { y with kind := .none, pause := none })
        (g.record u), .inl rfl, .inl rfl⟩
    · have e : (w.endWait u r none gone).threadAt x = (w.leaveQueues u).threadAt x := by
        by_cases hxu : x = u
        · have o := out fun h => hx ⟨hxu, h⟩
          rw [hxu, o.1, o.2]
        · exact h1 x hxu
      have e : bare ((w.endWait u r none gone).waitAt x) = bare (w.waitAt x) :=
        (congrArg (fun y : Waits.ThreadSlot => bare y.wait) e).trans (g.record x)
      exact ⟨congrArg (fun y : Waits.WaitRecord => { y with kind := .none, pause := none }) e,
        .inr (congrArg Waits.WaitRecord.kind e :), .inr (congrArg Waits.WaitRecord.pause e :)⟩
  · by_cases hu : u < (w.leaveQueues u).threads.length
    · rw [(h3 hu).1]
    · rw [Waits.State.waitAt, (out hu).1]; rfl

private theorem less_pause {b : Prop} (w : Waits.State) (u : Nat) :
    Less b w (w.modifyWait u ({ · with pause := none })) := by
  refine ⟨rfl, rfl, ⟨List.length_set .., rfl⟩, fun x => ?_,
    fun x => (Waits.WaitStateLemmas.modifyWait_reads w u _ x).2.1, fun _ _ => rfl⟩
  rw [Waits.WaitStateLemmas.waitAt_modifyWait]
  split
  · rename_i h; rw [h.1]; exact ⟨rfl, .inr rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl, .inr rfl⟩

/-- What the entries leave of the whole state. -/
private structure Still (b : Prop) (s s' : State) : Prop where
  frame : { s' with
    threads := s.threads, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines } = s
  less : Less b s.waits s'.waits
  threads : s'.threads.length = s.threads.length
  slot : ∀ x, (s'.ipc.threadAt x).reply = (s.ipc.threadAt x).reply ∧
    (s'.ipc.threadAt x).results = (s.ipc.threadAt x).results ∧
    ((s'.ipc.threadAt x).run = (s.ipc.threadAt x).run ∨
      (s'.ipc.threadAt x).run = .ready ∧ s.schedulable x = true)

private theorem Still.refl (b : Prop) (s : State) : Still b s s :=
  ⟨rfl, .refl b _, rfl, fun _ => ⟨rfl, rfl, .inl rfl⟩⟩

private theorem Still.trans {b : Prop} {s1 : State} (h : Still b s s1) (h' : Still b s1 s') :
    Still b s s' :=
  ⟨(congrArg (fun x : State => { x with
      threads := s.threads, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines }) h'.frame).trans h.frame,
    h.less.trans h'.less, h'.threads.trans h.threads, fun x =>
    ⟨(h'.slot x).1.trans (h.slot x).1, (h'.slot x).2.1.trans (h.slot x).2.1,
      (h'.slot x).2.2.elim (· ▸ (h.slot x).2.2) fun e => .inr ⟨e.1,
        (congrFun (congrArg State.schedulable h.frame :) x).symm.trans e.2⟩⟩⟩

private theorem still_ended {b : Prop} (h : Less b s.waits w)
    (hq : wake = true → s.schedulable u = true) : Still b s (ended s w u wake) := by
  have hW : (ended s w u wake).waits = w := waits_putWaits (s := s) h.caps h.bounds
  refine ⟨rfl, by rw [hW]; exact h, List.length_set .., fun x => ?_⟩
  rw [ended_slot]
  split
  · rename_i hx
    rw [hx.1]
    cases wake with
    | false => exact ⟨rfl, rfl, .inl rfl⟩
    | true => exact ⟨rfl, rfl, .inr ⟨rfl, hq rfl⟩⟩
  · exact ⟨rfl, rfl, .inl rfl⟩

private theorem still_completion {b : Prop} {o : Option Nat}
    {r : Except Waits.WaitsError (Waits.State × Option ObjectRef)}
    (h : s.afterCompletion r = .ok (s', o)) (hr : ∀ w o, r = .ok (w, o) → Less b s.waits w) :
    Still b s s' := by
  rcases afterCompletion_ok.1 h with ⟨w, e, rfl, -⟩ | ⟨w, x, e, -, hx, rfl⟩
  · have hl := hr _ _ e
    exact ⟨rfl, (waits_putWaits hl.caps hl.bounds).symm ▸ hl, rfl, (Still.refl b s).slot⟩
  · exact still_ended (hr _ _ e) fun _ => hx

private theorem still_fold {α : Type} {b : Prop} {f : State → α → Except Error State}
    (hf : ∀ s a s', f s a = .ok s' → Still b s s') :
    ∀ (l : List α) {s s' : State}, l.foldlM f s = .ok s' → Still b s s'
  | [], s, _, h => by cases h; exact .refl b s
  | a :: l, s, _, h => by
    obtain ⟨s1, h1, h2⟩ := exc_bind_ok.1 h
    exact (hf s a s1 h1).trans (still_fold hf l h2)

private theorem still_cancel (h : s.cancel t = .ok s') : Still True s s' := by
  obtain ⟨w, h1, h2⟩ := exc_bind_ok.1 h
  cases h2
  refine still_ended (wake := false) ?_ fun h => by cases h
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ :=
    Waits.WaitEntryLemmas.cancel_ok (exc_mapError_ok.1 h1)
  · exact (less_endWait ..).1
  · exact less_pause ..
  · exact .refl True _

private theorem still_signal {n : ObjectRef} {bits : UInt64} (h : s.signal n bits = .ok s') :
    Still False s s' := by
  obtain ⟨⟨s1, o⟩, h1, rfl⟩ := Ipc.IpcStateLemmas.ipc_map_ok.1 h
  refine still_completion h1 fun w o e => ?_
  have note : ∀ (w : Waits.State) i f, Less False w (w.modifyNotification i f) := fun w i f =>
    ⟨rfl, rfl, ⟨rfl, List.length_set ..⟩, (Less.refl False w).record, fun _ => rfl, False.elim⟩
  obtain ⟨i, -, -, -, ⟨u, -, rfl, -⟩ | ⟨u, -, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ :=
    Waits.WaitEntryLemmas.signal_ok e
  · exact ((note _ i _).trans (less_endWait ..).1).trans (note ..)
  · exact (note _ i _).trans (less_endWait ..).1
  · exact note ..

private theorem still_unpause {e : EntryRef} (h : s.unpause t e = .ok s') : Still True s s' := by
  obtain ⟨⟨s1, o⟩, h1, rfl⟩ := Ipc.IpcStateLemmas.ipc_map_ok.1 h
  refine still_completion h1 fun w o e => ?_
  obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := Waits.WaitEntryLemmas.unpause_ok e
  · exact less_pause ..
  · exact .refl True _

private theorem still_drainFrom {target : Waits.DrainTarget} : ∀ (m : Nat) {s s' : State},
    s.drainFrom target m = .ok s' → Still True s s'
  | 0, _, _, h => by cases h
  | m + 1, s, s', h => by
    obtain ⟨⟨s1, o⟩, h1, h2⟩ := exc_bind_ok.1 h
    have g : Still True s s1 := still_completion h1 fun w o e => by
      obtain ⟨u, j, -, rfl, -⟩ | ⟨u, -, rfl, -⟩ | ⟨-, rfl, -⟩ := Waits.WaitEntryLemmas.drain_ok e
      · exact (less_endWait ..).1
      · exact (less_endWait ..).1
      · exact .refl True _
    cases o with
    | none => cases h2; exact g
    | some x => exact g.trans (still_drainFrom m h2)

private theorem still_others (h : (∃ t, s.cancel t = .ok s') ∨ (∃ t e, s.unpause t e = .ok s') ∨
    (∃ target m, s.drainFrom target m = .ok s') ∨
    ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') : Still True s s' := by
  rcases h with ⟨t, h⟩ | ⟨t, e, h⟩ | ⟨d, m, h⟩ | ⟨l, h⟩
  · exact still_cancel h
  · exact still_unpause h
  · exact still_drainFrom m h
  · exact still_fold (fun _ _ _ h => have ⟨_, _, h⟩ := exc_bind_ok.1 h; still_unpause h) l h

/-- No entry but a signal changes a word, on any state. -/
theorem words_keep (h : (∃ t, s.cancel t = .ok s') ∨ (∃ t e, s.unpause t e = .ok s') ∨
      (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') (i : Nat) :
    (s'.waits.notificationAt i).word = (s.waits.notificationAt i).word :=
  (still_others h).less.words trivial i

/-- What no entry of the waits component changes, on any state: everything but the threads, their
wait records, the notifications and the deadline table; of a wait record every field but its links,
and the kind and the pause only to none; the saved contexts; and of the record of a thread in the
IPC component its reply, its results and, unless the thread is not removed and gets ready, `run`. -/
theorem entries_keep (h : (∃ n bits, s.signal n bits = .ok s') ∨ (∃ ws, s.notify ws = .ok s') ∨
      (∃ t, s.cancel t = .ok s') ∨ (∃ t e, s.unpause t e = .ok s') ∨
      (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') :
    { s' with
      threads := s.threads, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines } = s ∧
    (s'.threads.length = s.threads.length ∧ s'.waiting.length = s.waiting.length ∧
      s'.notifications.length = s.notifications.length) ∧
    (∀ x, { bare (s'.waits.waitAt x) with kind := .none, pause := none } =
        { bare (s.waits.waitAt x) with kind := .none, pause := none } ∧
      ((s'.waits.waitAt x).kind = .none ∨ (s'.waits.waitAt x).kind = (s.waits.waitAt x).kind) ∧
      ((s'.waits.waitAt x).pause = none ∨
        (s'.waits.waitAt x).pause = (s.waits.waitAt x).pause)) ∧
    (∀ x, (s'.waits.threadAt x).context = (s.waits.threadAt x).context) ∧
    ∀ x, (s'.ipc.threadAt x).reply = (s.ipc.threadAt x).reply ∧
      (s'.ipc.threadAt x).results = (s.ipc.threadAt x).results ∧
      ((s'.ipc.threadAt x).run = (s.ipc.threadAt x).run ∨
        (s'.ipc.threadAt x).run = .ready ∧ s.schedulable x = true) := by
  have ⟨b, g⟩ : ∃ b, Still b s s' := by
    rcases h with ⟨n, b, h⟩ | ⟨ws, h⟩ | h
    · exact ⟨_, still_signal h⟩
    · refine ⟨False, still_fold (fun s o s' h => ?_) ws h⟩
      cases o with
      | none => cases h; exact .refl False s
      | some r =>
        simp only [State.notifyOne] at h
        split at h
        · exact still_signal h
        · cases h; exact .refl False s
    · exact ⟨_, still_others h⟩
  exact ⟨g.frame, ⟨g.threads, g.less.lengths⟩, g.less.record, g.less.context, g.slot⟩

/-- The death notifications are the signals of the registrations whose notification is live, in a
state with the object table in which that is read. -/
theorem notify_eq_signalAll : ∀ (ws : List (Option Registration)) {s1 : State},
    s1.table = s.table → s1.notify ws = SpecProperties.Lifecycle.signalAll s1
      ((ws.filterMap id).filter fun r =>
        SpecProperties.Lifecycle.named s .notification r.notification)
  | [], _, _ => rfl
  | none :: ws, _, ht => notify_eq_signalAll ws ht
  | some r :: ws, s1, ht => by
    have hl : SpecProperties.Lifecycle.named s .notification r.notification =
        s1.liveNotification r.notification := by
      rw [liveNotification_eq_named]; simp only [SpecProperties.Lifecycle.named, ht]
    have e : s1.notify (some r :: ws) = s1.notifyOne (some r) >>= (·.notify ws) := rfl
    rw [e, show (some r :: ws).filterMap id = r :: ws.filterMap id from rfl, List.filter_cons, hl,
      State.notifyOne]
    split
    · show _ = s1.signal r.notification r.bits >>= fun s2 => SpecProperties.Lifecycle.signalAll s2 _
      cases hg : s1.signal r.notification r.bits with
      | error x => rfl
      | ok s2 =>
        exact notify_eq_signalAll ws ((congrArg State.table (still_signal hg).frame :).trans ht)
    · exact notify_eq_signalAll ws ht

/-! ## On any state: which waits a drain ends -/

private theorem drainFrom_succ {target : Waits.DrainTarget} {m : Nat}
    (h : s.drainFrom target (m + 1) = .ok s') :
    s' = s ∧ s.waits.drained target = .ok none ∨
      ∃ (s1 : State) (v : Nat) (j : Option Nat) (r : Option Waits.Results) (gone : List Nat),
        s.waits.drained target = .ok (some (v, j)) ∧
        s1.waits = s.waits.endWait v r none gone ∧ s1.drainFrom target m = .ok s' := by
  obtain ⟨⟨s1, o⟩, h1, h2⟩ := exc_bind_ok.1 h
  have hW : ∀ v r gone x, (ended s (s.waits.endWait v r none gone) x true).waits =
      s.waits.endWait v r none gone := fun v r gone x =>
    have g := (less_endWait (b := True) s.waits v r gone).1
    waits_putWaits (s := s) g.caps g.bounds
  rcases afterCompletion_ok.1 h1 with ⟨w, e, rfl, rfl⟩ | ⟨w, x, e, rfl, -, rfl⟩ <;>
    obtain ⟨v, j, hd, rfl, hx⟩ | ⟨v, hd, rfl, hx⟩ | ⟨hd, rfl, hx⟩ :=
      Waits.WaitEntryLemmas.drain_ok e <;> cases hx
  · cases h2; exact .inl ⟨rfl, hd⟩
  · exact .inr ⟨_, v, some j, _, [j], hd, hW .., h2⟩
  · exact .inr ⟨_, v, none, _, [], hd, hW .., h2⟩

/-- After a drain that succeeds the entry gives no thread more. -/
theorem drainFrom_none {target : Waits.DrainTarget} : ∀ (m : Nat) {s s' : State},
    s.drainFrom target m = .ok s' → s'.waits.drain target = .ok (s'.waits, none)
  | 0, _, _, h => by cases h
  | m + 1, _, _, h => by
    rcases drainFrom_succ h with ⟨rfl, h⟩ | ⟨s1, -, -, -, -, -, -, h⟩
    · rw [Waits.State.drain, h]; rfl
    · exact drainFrom_none m h

private theorem drained_first {n : ObjectRef} {x : Option (Nat × Option Nat)}
    (h : w.drained (.notification n) = .ok x) :
    (w.notificationAt n.slot.toNat).waiters.first = x.map Prod.fst := by
  obtain ⟨-, -, ⟨_, _, rfl, hy, -⟩ | ⟨_, rfl, hy, -⟩ | ⟨rfl, hy⟩⟩ :=
    Waits.WaitEntryLemmas.drained_notification h <;> exact hy

/-- A notification whose first waiter has not that queue among its own is never drained: the end of
its wait leaves it the first. -/
theorem drainFrom_stuck {n : ObjectRef} : ∀ (m : Nat) {s : State} {u : Nat},
    (s.waits.notificationAt n.slot.toNat).waiters.first = some u →
    .waiters n.slot.toNat ∉ s.waits.queuesOf u → ∀ s', s.drainFrom (.notification n) m ≠ .ok s'
  | 0, _, _, _, _, _, h => by cases h
  | m + 1, s, u, hf, hq, s', h => by
    have hl : ∀ (l : List Waits.Queue) (w : Waits.State), .waiters n.slot.toNat ∉ l →
        (l.foldl (fun w q => w.unlink q u) w).ends (.waiters n.slot.toNat) =
          w.ends (.waiters n.slot.toNat) := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons q l ih =>
        exact fun w hn => (ih _ fun h => hn (.tail _ h)).trans
          (Waits.WaitCoreLemmas.splice_ends_ne fun e => hn (List.mem_cons.2 (.inl e)))
    rcases drainFrom_succ h with ⟨-, hd⟩ | ⟨s1, v, j, r, gone, hd, hW, h⟩
    · rw [drained_first hd] at hf; cases hf
    · obtain rfl : v = u := Option.some.inj ((drained_first hd).symm.trans hf)
      refine drainFrom_stuck m (u := v) ?_ ?_ s' h
      · have a := (Waits.WaitEndLemmas.endWait_reads (s := s.waits) (t := v) (r := r) (p := none)
          (gone := gone) rfl rfl).1.2.2.1
        rw [hW]
        exact (congrArg (fun l : List Waits.Notification =>
          (l.getD n.slot.toNat .cleared).waiters.first) a).trans
          ((congrArg Waits.Ends.first (hl (s.waits.queuesOf v) s.waits hq)).trans hf)
      · rw [hW, Waits.WaitStateLemmas.queuesOf_of_none (less_endWait (b := True) ..).2]
        exact List.not_mem_nil

private def SameWait (w w' : Waits.State) (x : Nat) : Prop :=
  bare (w'.waitAt x) = bare (w.waitAt x) ∧
    (∀ i, (w'.registrationAt x i).map (·.source) = (w.registrationAt x i).map (·.source)) ∧
    (w'.threadAt x).results = (w.threadAt x).results

private theorem drainFrom_others {target : Waits.DrainTarget} {x : Nat} {Q : Waits.State → Prop}
    (hv : ∀ {m : Nat} {s s' : State} {v : Nat} {j : Option Nat},
      s.drainFrom target (m + 1) = .ok s' → Q s.waits → s.waits.drained target = .ok (some (v, j)) →
        (s.waits.waitAt v).kind ≠ .none ∧ x ≠ v)
    (hQ : ∀ {w w' : Waits.State}, SameWait w w' x → Q w → Q w') : ∀ (m : Nat) {s s' : State},
    s.drainFrom target m = .ok s' → Q s.waits → SameWait s.waits s'.waits x
  | 0, _, _, h, _ => by cases h
  | m + 1, s, s', h, q => by
    rcases drainFrom_succ h with ⟨rfl, -⟩ | ⟨s1, v, j, r, gone, hd, hW, h1⟩
    · exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨hk, hx⟩ := hv h q hd
      have g := Waits.WaitEndLemmas.endWait_core hk r none gone
      have k : SameWait s.waits s1.waits x :=
        hW ▸ ⟨g.record x hx, g.sources x hx, g.results x hx⟩
      have g := drainFrom_others hv hQ m h1 (hQ k q)
      exact ⟨g.1.trans k.1, fun i => (g.2.1 i).trans (k.2.1 i), g.2.2.trans k.2.2⟩

/-- A drain of a notification leaves the wait of every thread that does not wait on it. -/
theorem drainFrom_notification_others {n : ObjectRef} {m x : Nat}
    (h : s.drainFrom (.notification n) m = .ok s')
    (hx : .waiters n.slot.toNat ∉ s.waits.queuesOf x) :
    bare (s'.waits.waitAt x) = bare (s.waits.waitAt x) ∧
      (∀ i, (s'.waits.registrationAt x i).map (·.source) =
        (s.waits.registrationAt x i).map (·.source)) ∧
      (s'.waits.threadAt x).results = (s.waits.threadAt x).results := by
  refine drainFrom_others (Q := fun w => .waiters n.slot.toNat ∉ w.queuesOf x)
    (fun {m s s' v j} h q hd => ?_) (fun k q => ?_) m h hx
  · have hm : .waiters n.slot.toNat ∈ s.waits.queuesOf v := Decidable.byContradiction fun hq =>
      drainFrom_stuck (m + 1) (drained_first hd) hq s' h
    exact ⟨Waits.WaitStateLemmas.kind_of_mem_queuesOf hm, fun e => q (e ▸ hm)⟩
  · rwa [Waits.WaitStateLemmas.queuesOf_congr (congrArg Waits.WaitRecord.kind k.1 :)
      (congrArg Waits.WaitRecord.source k.1 :) (congrArg Waits.WaitRecord.deadline k.1 :) k.2.1]

/-- A drain of an endpoint leaves every wait but one of its bound thread on its wait set. -/
theorem drainFrom_endpoint_others {ep b : ObjectRef} {m x : Nat}
    (h : s.drainFrom (.endpoint ep b) m = .ok s')
    (hx : (s.waits.waitAt x).kind ≠ .waitSet ∨ x ≠ b.slot.toNat) :
    bare (s'.waits.waitAt x) = bare (s.waits.waitAt x) ∧
      (∀ i, (s'.waits.registrationAt x i).map (·.source) =
        (s.waits.registrationAt x i).map (·.source)) ∧
      (s'.waits.threadAt x).results = (s.waits.threadAt x).results := by
  refine drainFrom_others (Q := fun w => (w.waitAt x).kind ≠ .waitSet ∨ x ≠ b.slot.toNat)
    (fun {m s s' v j} _ q hd => ?_)
    (fun k q => q.imp_left ((congrArg Waits.WaitRecord.kind k.1 :) ▸ ·)) m h hx
  obtain ⟨_, hy, -, hj⟩ | ⟨hy, -⟩ := Waits.WaitEntryLemmas.drained_endpoint hd <;> cases hy
  have hk := (Waits.WaitStateLemmas.waitsOnEndpoint_some hj).1
  exact ⟨by rw [hk]; decide, fun e => q.elim (fun h => h (e ▸ hk)) fun h => h e⟩

end Krepi.Proofs.Lifecycle.WaitLemmas
