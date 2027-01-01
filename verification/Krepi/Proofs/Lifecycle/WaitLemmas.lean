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
  · refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, h, -⟩ := exc_bind_ok.1 h; cases h
    · rintro (⟨w, h, -⟩ | ⟨w, x, h, -⟩) <;> cases h
  · refine ⟨fun h => ?_, ?_⟩
    · cases h; exact .inl ⟨w, rfl, rfl, rfl⟩
    · rintro (⟨w, h, rfl, rfl⟩ | ⟨w, x, h, -⟩) <;> cases h; rfl
  · have E := afterWaits_eq s w x.slot.toNat
    refine ⟨fun h => .inr ⟨w, x, rfl, ?_⟩, ?_⟩
    · obtain ⟨a, h1, h2⟩ := exc_bind_ok.1
        (show (s.afterWaits w x.slot.toNat).wake x.slot.toNat >>= _ = _ from h)
      cases h2
      by_cases hs : s.schedulable x.slot.toNat = true
      · rw [E.2 hs] at h1; cases h1; exact ⟨rfl, hs, rfl⟩
      · have h1 := (ite_eq_right (c := (s.afterWaits w x.slot.toNat).schedulable x.slot.toNat
          = true) hs).symm.trans h1
        cases h1
    · rintro (⟨w, h, -⟩ | ⟨w, x, h, rfl, hs, rfl⟩) <;> cases h
      exact exc_bind_ok.2 ⟨(w, some x), rfl, exc_bind_ok.2 ⟨_, E.2 hs, rfl⟩⟩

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
  have hT := Ipc.IpcStateLemmas.threadAt_modifyThread i u f
  have hX : ∀ x, x ≠ u → (i.modifyThread u f).threadAt x = i.threadAt x := fun x hx =>
    Ipc.IpcStateLemmas.threadAt_modifyThread_ne i f hx
  have hRp : ∀ x, (i.modifyThread u f).replyAt x = i.replyAt x := fun x => by
    rw [Ipc.State.replyAt, hT]
    split
    · rename_i h; rw [h.1]; exact (hf _).1
    · rfl
  have hsrc : ∀ x, ((i.modifyThread u f).waitAt x).source = (i.waitAt x).source := fun x => by
    rw [Ipc.State.waitAt, hT]
    split
    · rename_i h; rw [h.1, (hf _).2]; exact hs
    · rfl
  have hku : ((i.modifyThread u f).waitAt u).kind = .none := by
    rw [Ipc.State.waitAt, hT]
    split
    · rw [(hf _).2]; exact hr
    · rename_i h
      rw [Ipc.IpcStateLemmas.threadAt_of_le (Nat.le_of_not_lt fun hu => h ⟨rfl, hu⟩)]; rfl
  have hru : (i.replyAt u).call = .none := Decidable.byContradiction fun h => by
    by_cases hu : u < i.threadCapacity
    · exact hk.1 ((hC u hu).1.1 h)
    · rw [Ipc.State.replyAt, Ipc.IpcStateLemmas.threadAt_of_le
        (hw.2.2.1 ▸ Nat.le_of_not_lt hu)] at h
      exact h rfl
  have hwf : (i.modifyThread u f).WellFormed := by
    refine Ipc.EndQueuedLemmas.wf_of hw rfl rfl (Ipc.IpcStateLemmas.modifyThread_length i u f)
      ⟨rfl, rfl, rfl⟩ hw.2.2.2.2.2.2.2.2 (Ipc.IpcStateLemmas.shaped_endpointAt hw) fun x => ?_
    have h := Ipc.EndQueuedLemmas.shaped_reads hw x
    refine ⟨by rw [hRp]; exact h.1, by rw [hRp]; exact h.2.1, ?_⟩
    rw [Ipc.State.waitAt, hT]
    split
    · rw [(hf _).2]; exact hp
    · exact h.2.2
  have hq : ∀ k < i.table.capacity .endpoint,
      Ipc.QueueLemmas.QueueOk (i.modifyThread u f) k (i.queue k) := fun k hk => by
    have q := Ipc.QueueLemmas.queueOk_of_linked (hQ k hk)
    refine Ipc.EndQueuedLemmas.queueOk_congr q rfl rfl rfl (fun x hx => ?_) fun x _ h1 h2 => ?_
    · have hxu : x ≠ u := fun e => by
        have h := (q.queued x hx).1
        rw [e, hru] at h; cases h
      exact ⟨congrArg Ipc.ThreadSlot.wait (hX x hxu), by rw [hRp]⟩
    · rw [hRp] at h1
      simp only [Ipc.State.waitsOn, hsrc] at h2
      exact ⟨h1, h2⟩
  obtain ⟨hS', hL', hRH'⟩ := Ipc.EndQueuedLemmas.calls_keep (s := i) (s' := i.modifyThread u f) rfl
    (Ipc.EndQueuedLemmas.serverOf_eq (s := i) hsrc fun _ => rfl)
    (fun x => by rw [hRp]; exact ⟨rfl, rfl, .inl rfl⟩) (fun _ => .inr rfl) hS hL hRH
  refine ⟨hwf, ⟨hR, (Ipc.EndQueuedLemmas.caps_keep rfl hO).1,
    ⟨fun k hk => Ipc.QueueLemmas.queueLinked_of_ok hwf (hq k hk), fun x hx h => ?_⟩,
    ⟨fun k hkc => ?_, fun x hx h => ?_⟩, fun x hx => ?_, fun x hx h => ?_, hS', hL',
    Ipc.EndQueuedLemmas.acyclic_of_calls (s := i) rfl hsrc (fun _ => rfl)
      (fun x => .inr (by rw [hRp])) hA,
    hRH'⟩, fun h x hx hd => ?_, fun k => ?_⟩
  · rw [hRp] at h; rw [hsrc]; exact hQ2 x hx h
  · have h := hRW k hkc
    have he : (i.modifyThread u f).endpointAt k = i.endpointAt k := rfl
    simp only [receiverWaitsFor, he] at h ⊢
    cases hv : (i.endpointAt k).receiver with
    | none => rfl
    | some v =>
      have hvu : v ≠ u := fun e => by
        simp only [hv, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h
        exact hk.2 (e ▸ h.1.1.1.1.1.2)
      rw [hv] at h
      simpa only [Option.all_some, Ipc.State.waitsOn, Ipc.State.waitAt, hX v hvu, hRp] using h
  · have hxu : x ≠ u := fun e => by rw [e, hku] at h; cases h
    rw [Ipc.State.waitAt, hX x hxu] at h ⊢
    exact hRW2 x hx h
  · by_cases hxu : x = u
    · rw [hxu, hRp, hru, hku]; simp
    · rw [hRp, Ipc.State.waitAt, hX x hxu]; exact hC x hx
  · have hxu : x ≠ u := fun e => by rw [e, hku] at h; simp at h
    rw [Ipc.State.waitAt, hX x hxu] at h
    rw [hX x hxu]; exact hWB x hx h
  · rw [hRp] at hd; rw [hsrc]; exact h x hx hd
  · by_cases hk : k < i.table.capacity .endpoint
    · exact Ipc.QueueLemmas.queue_eq_of_ok hwf (hq k hk)
    · have e : i.endpointAt k = .cleared := Ipc.IpcStateLemmas.endpointAt_of_le
        (Nat.le_trans (Nat.le_of_eq hw.2.1) (Nat.le_of_not_lt hk))
      have e' : (i.modifyThread u f).endpointAt k = .cleared := e
      rw [Ipc.State.queue, Ipc.State.queue, e, e']
      exact (Ipc.IpcStateLemmas.queueFrom_none _ _).trans
        (Ipc.IpcStateLemmas.queueFrom_none _ _).symm

private theorem ipcWait_none (w : Waits.State) (x : Nat) :
    (w.ipcWait x).kind = .none ↔ (w.waitAt x).kind = .none := by
  cases h : (w.waitAt x).kind <;> simp [Waits.State.ipcWait, Waits.State.ipcKind, h]

/-- What the waits view and the lists are after an end. -/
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
  obtain ⟨c1, c2, c3, c4⟩ := calls_kept (u := u) (r := w.ipcWait u)
    (f := fun x => { x with
      wait := w.ipcWait u, run := if wake then .ready else x.run })
    hs.calls.1 hs.calls.2 ⟨fun h => hk.1 (ha.2.1.1 h), fun h => hk.2 (ha.2.2.1 h)⟩
    (fun _ => ⟨rfl, rfl⟩) ((ipcWait_none w u).2 hk')
    (by rw [aligned_all hs.aligned u]; exact congrArg (·.getD ⟨0, 0, 0⟩) hu)
    (by simpa [Waits.State.ipcWait, hk'] using hl)
  refine ⟨
    { table := hs.table
      sizes := ⟨List.length_set.trans hs.sizes.1, hf.2.2.2.trans hs.sizes.2.1, hs.sizes.2.2.1,
        hf.2.2.1.trans hs.sizes.2.2.2⟩
      calls := ⟨c1, c2⟩
      live := ⟨hs.live.1, c3 hs.live.2⟩
      waits := by rw [State.WaitsHold, hW]; exact hw
      aligned := ⟨?_, fun x hxl => ?_⟩
      owned := hs.owned
      pools := hs.pools
      ledger := hs.ledger
      alive := fun x hxk => ?_ }, hW, c4⟩
  · exact (List.length_set.trans hs.aligned.1).trans (by rw [hW]; exact hf.2.2.2.symm)
  · rw [hW] at hxl ⊢
    have e := Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc u (fun x => { x with
      wait := w.ipcWait u, run := if wake then .ready else x.run }) x
    by_cases hxu : x = u
    · rw [ite_eq_left ⟨hxu, by rw [← hxu, hs.aligned.1, ← hf.2.2.2]; exact hxl⟩] at e
      rw [hxu] at e ⊢
      exact congrArg Ipc.ThreadSlot.wait e
    · rw [ite_eq_right fun h => hxu h.1] at e
      exact (congrArg Ipc.ThreadSlot.wait e).trans
        ((aligned_all hs.aligned x).trans (hx x hxu).symm)
  · rw [hW] at hxk
    have hxu : x ≠ u := fun e => hxk (e ▸ hk')
    exact hs.alive x fun h => hxk ((ipcWait_none w x).1 (by
      rw [hx x hxu]; exact (ipcWait_none _ x).2 h))

private theorem ends_ended {r : Option Waits.Results} {gone : List Nat} (hs : Synced s)
    (hw : w.WellFormed ∧ w.Holds)
    (hf : w.caps = s.waits.caps ∧ w.bounds = s.waits.bounds ∧
      (∀ x, (w.threadAt x).context = (s.waits.threadAt x).context) ∧
      w.notifications.length = s.waits.notifications.length ∧
      w.threads.length = s.waits.threads.length)
    (h : Waits.WaitStepLemmas.Ends s.waits w u r none gone)
    (hk : (s.waits.waitAt u).kind ≠ .call ∧ (s.waits.waitAt u).kind ≠ .receive)
    (hg : gone ≠ [] → (s.waits.waitAt u).kind = .waitSet) (wake : Bool) :
    Synced (ended s w u wake) ∧ Ends s (ended s w u wake) [⟨u, r, gone, wake⟩] := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨S, hW, hq⟩ := synced_ended hs hw ⟨f1, f2, f4, f5⟩
    (fun x hx => Waits.WaitAlignLemmas.ipcWait_of_keeps (h.keeps x hx) (h.fields x).2.1
      (h.links x hx)) (h.fields u).1 hk h.kind wake
  have hu : u < s.threads.length := by
    rw [hs.sizes.1, ← hs.sizes.2.1]; exact Waits.WaitStateLemmas.lt_of_kind h.waits
  have hT := Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc u (fun x => { x with
    wait := w.ipcWait u, run := if wake then .ready else x.run })
  have hX : ∀ x, x ≠ u → (ended s w u wake).ipc.threadAt x = s.ipc.threadAt x := fun x hx =>
    (hT x).trans (ite_eq_right fun h => hx h.1)
  have hU : (ended s w u wake).ipc.threadAt u = { s.ipc.threadAt u with
      wait := w.ipcWait u, run := if wake then .ready else (s.ipc.threadAt u).run } :=
    (hT u).trans (ite_eq_left ⟨rfl, hu⟩)
  have hR : ∀ x, (ended s w u wake).ipc.replyAt x = s.ipc.replyAt x := fun x => by
    by_cases hx : x = u
    · rw [hx]; exact (congrArg Ipc.ThreadSlot.reply hU :)
    · exact congrArg Ipc.ThreadSlot.reply (hX x hx)
  have hc : (s.ipc.replyAt u).call = .none := Decidable.byContradiction fun h' =>
    hk.1 ((kind_of_aligned hs.aligned u).2.1.1
      ((hs.calls.2.2.2.2.2.1 u (Nat.lt_of_lt_of_eq hu hs.sizes.1)).1.1 h'))
  have hm : ∀ x, x ≠ u → (!([⟨u, r, gone, wake⟩].map Ending.thread).contains x) = true :=
    fun x hx => by simpa using hx
  have hcall : ∀ x, (s.ipc.waitAt x).kind = .call ∨ (s.ipc.waitAt x).kind = .receive → x ≠ u := by
    rintro x h' rfl
    have ha := kind_of_aligned hs.aligned x
    exact h'.elim (fun h => hk.1 (ha.2.1.1 h)) fun h => hk.2 (ha.2.2.1 h)
  refine ⟨S,
    { frame := rfl
      bound := fun _ => rfl
      once := by simp
      kept := fun x hx => ?_
      ended := fun e he => ?_
      serving := fun x => by
        simp only [hR]; exact serving_eq hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1 x
      queues := fun q => ?_
      calls := fun k => ?_
      receivers := fun k => ?_ }⟩
  · have hx : x ≠ u := by simpa using hx
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := h.keeps x hx
    exact
      { record := by rw [hW]; simp only [bare, k1, k2, (h.fields x).2.1, k3, k4, k5, k6]
        context := by rw [hW]; exact f3 x
        results := by rw [hW]; exact k8
        sources := by rw [hW]; exact k7
        run := congrArg Ipc.ThreadSlot.run (hX x hx)
        reply := by rw [hR] }
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨k2, k9, k3, k4, k5⟩ := h.fields u
    exact
      { pending := ⟨h.waits, h.unpaused⟩
        record := by
          rw [hW]; simp only [bare, h.kind, h.pause, h.unpaused, k2, k9, k3, k4, k5]
        context := by rw [hW]; exact f3 u
        results := by rw [hW]; exact h.results
        sources := by rw [hW]; exact h.sources
        onSet := hg
        run := (congrArg Ipc.ThreadSlot.run hU :)
        call := by rw [hR, hc]; exact ⟨rfl, rfl⟩ }
  · rw [hW, h.queue q, ((chained_of_settled hs.waits.1 (holds_iff.1 hs.waits.2).1).chain
      q).nodup.erase_eq_filter]
    exact List.filter_congr fun x _ => by
      simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
        bne]
  · rw [hq k]
    exact (List.filter_eq_self.2 fun x hx =>
      hm x (hcall x (.inl (call_of_queue hs hx).2))).symm
  · cases hv : (s.ipc.endpointAt k).receiver with
    | none => exact hv
    | some v =>
      exact Eq.trans hv
        (Option.filter_some_pos (p := fun x =>
          !([⟨u, r, gone, wake⟩].map Ending.thread).contains x)
          (hm v (hcall v (.inr (receive_of_receiver hs hv))))).symm

/-! ## What the entries share -/

private theorem map_ok {ε α β : Type} {r : Except ε α} {a : α} (f : α → β) (h : r = .ok a) :
    r.map f = .ok (f a) := by rw [h]; rfl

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
  have h1 : s.waits.resolveThread r = match s.table.resolve r .thread with
    | .ok _ => .ok r.slot.toNat
    | .error e => .error (.ofObject e) := rfl
  have h2 : s.waits.resolveNotification r = match s.table.resolve r .notification with
    | .ok _ => .ok r.slot.toNat
    | .error e => .error (.ofObject e) := rfl
  rw [h1, h2, State.liveNotification]
  constructor
  · cases s.table.resolve r .thread <;> rfl
  · cases s.table.resolve r .notification <;> rfl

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
  obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 ho
  refine ⟨afterCompletion_ok.2 (.inr ⟨w, x, rfl, by rw [hx], ?_, by rw [hx]⟩),
    ends_ended hs hw ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩ h ?_ hg true⟩
  · rw [hx]; exact hs.alive u h.waits
  · rcases hk with hk | hk <;> rw [hk] <;> exact ⟨by decide, by decide⟩

private theorem synced_words (hs : Synced s) (h : SameButWords s.waits w)
    (hw : w.WellFormed ∧ w.Holds) : Synced (s.putWaits w) ∧ Ends s (s.putWaits w) [] := by
  have hW : (s.putWaits w).waits = w := waits_putWaits h.caps h.bounds
  refine ⟨
    { table := hs.table
      sizes := ⟨hs.sizes.1, (congrArg List.length h.threads).trans hs.sizes.2.1, hs.sizes.2.2.1,
        h.notifications.trans hs.sizes.2.2.2⟩
      calls := hs.calls
      live := hs.live
      waits := by rw [State.WaitsHold, hW]; exact hw
      aligned := ?_
      owned := hs.owned
      pools := hs.pools
      ledger := hs.ledger
      alive := fun x hx => hs.alive x (by rwa [hW, h.waitAt] at hx) },
    ends_quiet hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1 rfl rfl rfl h.threads
      (by rw [hW]; exact h.queue)⟩
  rw [State.RecordsAligned, hW]
  exact ⟨hs.aligned.1.trans (congrArg List.length h.threads).symm, fun x _ =>
    (aligned_all hs.aligned x).trans (ipcWait_slot (congrFun h.threadAt x)).symm⟩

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
  have hk : (s.waits.waitAt t).kind = .none :=
    hs.waits.2.2.2.2.2.2.2.2 t (hs.waits.1.2.2.1 ▸ ht) hp
  have hh := Waits.WaitSmallLemmas.clearPause_holds hs.waits.1 hs.waits.2 hp
  have hw : (s.waits.modifyWait t ({ · with pause := none })).waitAt t =
    { s.waits.waitAt t with pause := none } := congrArg Waits.ThreadSlot.wait g.slot
  have hi : (s.waits.modifyWait t ({ · with pause := none })).ipcWait t =
      { s.ipc.waitAt t with pause := none } := by
    rw [aligned_all hs.aligned t]
    simp only [Waits.State.ipcWait, Waits.State.ipcKind, hw, hk]
  obtain ⟨S, hW, hq⟩ := synced_ended hs hh
    ⟨g.caps, g.bounds, congrArg List.length g.notifications, g.threads⟩
    (fun x hx => ipcWait_slot (g.others x hx)) (congrArg Waits.WaitRecord.source hw :)
    (by rw [hk]; exact ⟨by decide, by decide⟩) ((congrArg Waits.WaitRecord.kind hw :).trans hk) wake
  have hT := Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc t (fun x => { x with
    wait := (s.waits.modifyWait t ({ · with pause := none })).ipcWait t
    run := if wake then .ready else x.run })
  refine ⟨S, rfl, ?_, hq, fun x hx => ⟨?_, (hT x).trans (ite_eq_right fun h => hx h.1)⟩, ?_, ?_⟩
  · exact (congrArg Waits.State.queue hW).trans g.queue
  · exact (congrArg (·.threadAt x) hW).trans (g.others x hx)
  · exact (congrArg (·.threadAt t) hW).trans g.slot
  · refine (hT t).trans ((ite_eq_left ⟨rfl, ?_⟩).trans (by rw [hi]))
    exact Nat.lt_of_lt_of_eq ht (hs.sizes.2.1.trans hs.sizes.1.symm)

/-- `waits::unpause` of an occupied thread slot ends its pause when it names the entry. The
scheduler must not have removed a thread whose pause ends. -/
theorem unpause_eq {e : EntryRef} (hs : Synced s) (ht : s.occupied .thread t = true)
    (hp : (s.waits.waitAt t).pause = some e → s.schedulable t = true) :
    s.unpause t e = .ok (if (s.waits.waitAt t).pause = some e then unpaused s t true else s) := by
  obtain ⟨hr, he⟩ := resolve_thread hs ht
  have hok := ((Waits.WaitResultLemmas.total_thread (s := s.waits) (t := s.threadRef t)
    (by rw [hr]; rfl)).2.2.1 e).2
  cases hc : s.waits.unpause (s.threadRef t) e with
  | error x => rw [hc] at hok; cases hok
  | ok a =>
    obtain ⟨w, o⟩ := a
    obtain ⟨-, h⟩ := Waits.WaitEntryLemmas.unpause_ok hc
    rw [he] at h
    rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · rw [ite_eq_left h1]
      refine map_ok Prod.fst (a := (_, some t)) (afterCompletion_ok.2 (.inr ⟨_, _, hc, ?_, ?_, ?_⟩))
      · rw [he]
      · rw [he]; exact hp h1
      · rw [he]; rfl
    · rw [ite_eq_right h1]
      exact map_ok Prod.fst (a := (s, none)) (afterCompletion_ok.2 (.inl ⟨_, hc, rfl, rfl⟩))

/-- The ends of the pauses that name the entries `l`, one after the other. The premises: a paused
thread is not removed, and the process of each entry has a thread. A thread whose pause names an
entry of `l` of its own process is unpaused and ready, and every other slot is as it was. -/
theorem unpauseHolders : ∀ (l : List EntryRef) {s : State}, Synced s →
    (∀ x, (s.waits.waitAt x).pause ≠ none → s.schedulable x = true) →
    (∀ e ∈ l, ∃ x, s.threadOf (s.processRef e.process.toNat) = some x ∧
      s.occupied .thread x = true) →
    ∃ s', l.foldlM (·.unpauseHolder ·) s = .ok s' ∧ Synced s' ∧
      (∀ x, (s'.waits.waitAt x).pause ≠ none → s'.schedulable x = true) ∧
      { s' with threads := s.threads, waiting := s.waiting } = s ∧
      s'.waits.queue = s.waits.queue ∧ (∀ k, s'.ipc.queue k = s.ipc.queue k) ∧
      ∀ x, (∃ e ∈ l, (s.waits.waitAt x).pause = some e ∧
            s.threadOf (s.processRef e.process.toNat) = some x) ∧
          s'.waits.threadAt x =
            { s.waits.threadAt x with wait := { s.waits.waitAt x with pause := none } } ∧
          s'.ipc.threadAt x = { s.ipc.threadAt x with
            wait := { s.ipc.waitAt x with pause := none }, run := .ready } ∨
        (¬ ∃ e ∈ l, (s.waits.waitAt x).pause = some e ∧
            s.threadOf (s.processRef e.process.toNat) = some x) ∧
          s'.waits.threadAt x = s.waits.threadAt x ∧ s'.ipc.threadAt x = s.ipc.threadAt x
  | [], s, hs, hp, _ => ⟨s, rfl, hs, hp, rfl, rfl, fun _ => rfl, fun _ => .inr
      ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, rfl, rfl⟩⟩
  | e :: l, s, hs, hp, hl => by
    obtain ⟨t, ht, ho⟩ := hl e (List.mem_cons_self ..)
    have hl' := fun a ha => hl a (List.mem_cons_of_mem e ha)
    have h1 : s.unpauseHolder e = .ok
        (if (s.waits.waitAt t).pause = some e then unpaused s t true else s) := by
      unfold State.unpauseHolder
      rw [thread_ok.2 ht]
      exact unpause_eq hs ho fun h => hp t (by rw [h]; exact Option.some_ne_none e)
    by_cases hpe : (s.waits.waitAt t).pause = some e
    · rw [ite_eq_left hpe] at h1
      have hpn : (s.waits.waitAt t).pause ≠ none := by rw [hpe]; exact Option.some_ne_none e
      obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := unpaused_effect hs hpn true
      generalize unpaused s t true = s1 at h1 u1 u2 u3 u4 u5 u6 u7
      have v1 : s1.schedulable = s.schedulable := (congrArg State.schedulable u2 :)
      have v2 : s1.threadOf = s.threadOf := (congrArg State.threadOf u2 :)
      have v3 : s1.processRef = s.processRef := (congrArg State.processRef u2 :)
      have v4 : s1.occupied = s.occupied := (congrArg State.occupied u2 :)
      have v5 : (s1.waits.waitAt t).pause = none :=
        (congrArg (fun y : Waits.ThreadSlot => y.wait.pause) u6 :)
      have v6 : ∀ x, x ≠ t → s1.waits.waitAt x = s.waits.waitAt x := fun x hx =>
        congrArg Waits.ThreadSlot.wait (u5 x hx).1
      obtain ⟨s', r1, r2, r3, r4, r5, r6, r7⟩ := unpauseHolders l u1
        (fun x hx => by
          rw [v1]
          exact hp x (by rwa [v6 x fun h => hx (h ▸ v5)] at hx))
        (by rw [v2, v3, v4]; exact hl')
      rw [v2, v3] at r7
      refine ⟨s', exc_bind_ok.2 ⟨s1, h1, r1⟩, r2, r3, ?_, r5.trans u3,
        fun k => (r6 k).trans (u4 k), fun x => ?_⟩
      · exact (congrArg (fun y : State => { y with threads := s.threads, waiting := s.waiting })
          r4).trans u2
      · by_cases hx : x = t
        · subst hx
          refine .inl ⟨⟨e, List.mem_cons_self .., hpe, ht⟩, ?_⟩
          rcases r7 x with ⟨⟨a, -, ha, -⟩, -⟩ | ⟨-, g1, g2⟩
          · rw [v5] at ha; cases ha
          · exact ⟨g1.trans u6, g2.trans u7⟩
        · have g := r7 x
          simp only [v6 x hx, show s1.ipc.waitAt x = s.ipc.waitAt x from
            congrArg Ipc.ThreadSlot.wait (u5 x hx).2, u5 x hx] at g
          refine g.imp (fun ⟨⟨a, ha, h⟩, h'⟩ => ⟨⟨a, List.mem_cons_of_mem e ha, h⟩, h'⟩)
            fun ⟨h, h'⟩ => ⟨fun ⟨a, ha, h2, h3⟩ => ?_, h'⟩
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hx (Option.some.inj (h3.symm.trans ht))
          · exact h ⟨a, ha, h2, h3⟩
    · rw [ite_eq_right hpe] at h1
      obtain ⟨s', r1, r2, r3, r4, r5, r6, r7⟩ := unpauseHolders l hs hp hl'
      refine ⟨s', exc_bind_ok.2 ⟨s, h1, r1⟩, r2, r3, r4, r5, r6, fun x => (r7 x).imp
        (fun ⟨⟨a, ha, h⟩, h'⟩ => ⟨⟨a, List.mem_cons_of_mem e ha, h⟩, h'⟩)
        fun ⟨h, h'⟩ => ⟨fun ⟨a, ha, h2, h3⟩ => ?_, h'⟩⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hpe (Option.some.inj (h3.symm.trans ht) ▸ h2)
      · exact h ⟨a, ha, h2, h3⟩

/-! ## `cancel` -/

private theorem ended_self (hs : Synced s) : ended s s.waits t false = s := by
  have e : s.threads.set t (s.ipc.threadAt t) = s.threads := by
    by_cases ht : t < s.threads.length
    · simp [Ipc.State.threadAt, State.ipc, ht]
    · exact List.set_eq_of_length_le (Nat.le_of_not_lt ht)
  have e' : s.ipc.threadAt t =
      { s.ipc.threadAt t with wait := s.waits.ipcWait t, run := (s.ipc.threadAt t).run } := by
    rw [← aligned_all hs.aligned t]; rfl
  rw [e'] at e
  exact congrArg (fun l : List Ipc.ThreadSlot => { s with threads := l }) e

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
  have hok := (Waits.WaitResultLemmas.total_thread (s := s.waits) (t := s.threadRef t)
    (by rw [hr]; rfl)).2.2.2
  have h0 := (holds_iff.1 hs.waits.2).1
  cases hc : s.waits.cancel (s.threadRef t) with
  | error x => rw [hc] at hok; cases hok
  | ok w =>
    have hE : s.cancel t = .ok (ended s w t false) := by
      unfold State.cancel; rw [hc]; rfl
    have hf := Waits.WaitKeysLemmas.cancel_within hs.waits.1 h0 hc
    have hw := Waits.WaitStepLemmas.cancel_holds hs.waits.1 hs.waits.2 ⟨_, hc⟩
    obtain ⟨-, h⟩ := Waits.WaitEntryLemmas.cancel_ok hc
    rw [he] at h
    rcases h with ⟨hk, e⟩ | ⟨-, hp, rfl⟩ | ⟨hk, rfl⟩
    · have hk' : (s.waits.waitAt t).kind ≠ .none ∧ (s.waits.waitAt t).kind ≠ .call ∧
          (s.waits.waitAt t).kind ≠ .receive := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> decide
      have E := Waits.WaitStepLemmas.ends_of_endStep hs.waits.1 h0
        (Waits.WaitEndLemmas.endWait_step hs.waits.1 h0 hk'.1 none none [])
      rw [← e] at E
      obtain ⟨S, E⟩ := ends_ended hs hw ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩ E hk'.2
        (fun h => absurd rfl h) false
      exact ⟨_, hE, S, .inl ⟨hk, E⟩⟩
    · exact ⟨_, hE, (unpaused_effect hs hp false).1, .inr (.inl ⟨hp, rfl⟩)⟩
    · rw [ended_self hs] at hE
      exact ⟨s, hE, hs, .inr (.inr ⟨hk, rfl⟩)⟩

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
  cases hc : s.waits.signal (.reference n) bits with
  | error x =>
    have hr := (isOk_resolve s n).2.trans hn
    have hb' : (bits == 0) = false := beq_eq_false_iff_ne.2 hb
    unfold Waits.State.signal at hc
    simp only [hb', Waits.State.resolveSignal] at hc
    cases hi : s.waits.resolveNotification n with
    | error y => rw [hi] at hr; cases hr
    | ok i =>
      rw [hi] at hc
      cases hd : (s.waits.notificationAt i).direct.first <;>
        cases hq : (s.waits.notificationAt i).waiters.first <;>
          simp [hd, hq, bind, Except.bind, pure, Except.pure] at hc
  | ok a =>
    obtain ⟨w, o⟩ := a
    have hf := Waits.WaitKeysLemmas.signal_within hs.waits.1 h0 hc
    obtain ⟨i, hi, -, -, hw, h⟩ := Waits.WaitStepLemmas.signal_step hs.waits.1 hs.waits.2 hc
    obtain ⟨rfl, -⟩ := Waits.WaitStateLemmas.resolveNotification_ok hi
    have key : ∀ {u x}, Waits.WaitStepLemmas.Ends s.waits w u (some ⟨.success, x⟩) none [] →
        SpecProperties.Waits.slotOf o = some u → .waiters n.slot.toNat ∈ s.waits.queuesOf u →
        ∃ s' l, s.signal n bits = .ok s' ∧ Synced s' ∧ Ends s s' l ∧ l.length ≤ 1 ∧
          ∀ e ∈ l, Signalled s n.slot.toNat e := fun {u x} E ho hq => by
      obtain ⟨c1, c2, c3⟩ := completes hs hw hf E
        ((Waits.WaitStateLemmas.waiters_mem_queuesOf.1 hq).imp And.left And.left)
        (fun h => absurd rfl h) ho
      refine ⟨_, _, map_ok Prod.fst ((congrArg s.afterCompletion hc).trans c1), c2, c3,
        Nat.le_refl 1, fun e he => ?_⟩
      obtain rfl := List.mem_singleton.1 he
      exact ⟨rfl, rfl, ⟨x, rfl⟩, hq⟩
    rcases h with ⟨u, T, -, E⟩ | ⟨u, -, T, -, -, -, E⟩ | ⟨-, -, ho, -, -⟩
    · exact key E T.slot (Waits.WaitStateLemmas.waiters_mem_queuesOf.2
        (.inl (Waits.WaitStateLemmas.direct_mem_queuesOf.1 T.mem)))
    · exact key E T.slot T.mem
    · obtain ⟨j, -, hj, -, ⟨u, -, -, h⟩ | ⟨u, -, -, -, h⟩ | ⟨-, -, e, -⟩⟩ :=
        Waits.WaitEntryLemmas.signal_ok hc
      · rw [ho] at h; cases h
      · rw [ho] at h; cases h
      · have g := (Waits.WaitSmallLemmas.addBits_step bits (hs.waits.1.2.1 ▸ hj)).same
        rw [← e] at g
        obtain ⟨S, E⟩ := synced_words hs g hw
        refine ⟨_, [], map_ok Prod.fst (a := (_, none)) (afterCompletion_ok.2
          (.inl ⟨w, by rw [hc, ho], rfl, rfl⟩)), S, E, Nat.zero_le 1, fun e he => ?_⟩
        exact absurd he List.not_mem_nil

/-- The death notifications of the registrations `ws` end the waits of threads that wait on one
of the notifications of them that are live, and make each of these threads ready. -/
theorem notify_synced : ∀ (ws : List (Option Registration)) {s : State}, Synced s →
    (∀ r, some r ∈ ws → r.bits ≠ 0) →
    ∃ s' l, s.notify ws = .ok s' ∧ Synced s' ∧ Ends s s' l ∧
      ∀ e ∈ l, ∃ r, some r ∈ ws ∧ s.liveNotification r.notification = true ∧
        Signalled s r.notification.slot.toNat e
  | [], s, hs, _ => ⟨s, [], rfl, hs, Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1, fun _ he =>
      absurd he List.not_mem_nil⟩
  | o :: ws, s, hs, hb => by
    have step : ∃ s1 l, s.notifyOne o = .ok s1 ∧ Synced s1 ∧ Ends s s1 l ∧
        ∀ e ∈ l, ∃ r, o = some r ∧ s.liveNotification r.notification = true ∧
          Signalled s r.notification.slot.toNat e := by
      have hn := Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1
      cases o with
      | none => exact ⟨s, [], rfl, hs, hn, fun _ he => absurd he List.not_mem_nil⟩
      | some r =>
        by_cases hl : s.liveNotification r.notification = true
        · obtain ⟨s1, l, h1, h2, h3, -, h4⟩ := signal_synced hs hl (hb r (List.mem_cons_self ..))
          exact ⟨s1, l, (ite_eq_left hl).trans h1, h2, h3, fun e he => ⟨r, rfl, hl, h4 e he⟩⟩
        · exact ⟨s, [], ite_eq_right hl, hs, hn, fun _ he => absurd he List.not_mem_nil⟩
    obtain ⟨s1, l, h1, h2, h3, h4⟩ := step
    obtain ⟨s', m, g1, g2, g3, g4⟩ := notify_synced ws h2
      fun r hr => hb r (List.mem_cons_of_mem o hr)
    refine ⟨s', l ++ m, exc_bind_ok.2 ⟨s1, h1, g1⟩, g2, Ends.trans h3 g3, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨r, rfl, d⟩ := h4 e he
      exact ⟨r, List.mem_cons_self .., d⟩
    · obtain ⟨r, hr, d, a, b, c, hq⟩ := g4 e he
      rw [SlotKept.queuesOf (Ends.later h3 g3 he)] at hq
      have ht : s1.liveNotification = s.liveNotification :=
        (congrArg State.liveNotification h3.frame :)
      exact ⟨r, List.mem_cons_of_mem o hr, ht ▸ d, a, b, c, hq⟩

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
      have hf := Waits.WaitKeysLemmas.drain_within hs.waits.1 h0 hc
      have hw := Waits.WaitStepLemmas.drain_holds hs.waits.1 hs.waits.2 ⟨_, _, hc⟩
      have key : ∀ {u r gone}, Waits.WaitStepLemmas.Takes s.waits (.waiters n.slot.toNat) u o →
          Waits.WaitEndLemmas.EndStep s.waits w u r none gone →
          (gone ≠ [] → (s.waits.waitAt u).kind = .waitSet) →
          Drained s n.slot.toNat ⟨u, r, gone, true⟩ → ∃ s' l,
            s.drainFrom (.notification n) (m + 1) = .ok s' ∧ Synced s' ∧ Ends s s' l ∧
              s'.waits.queue (.waiters n.slot.toNat) = [] ∧
              ∀ e ∈ l, Drained s n.slot.toNat e := fun {u r gone} T E hg D => by
        obtain ⟨c1, c2, c3⟩ := completes hs hw hf
          (Waits.WaitStepLemmas.ends_of_endStep hs.waits.1 h0 E)
          ((Waits.WaitStateLemmas.waiters_mem_queuesOf.1 T.mem).imp And.left And.left) hg T.slot
        have hl : ((ended s w u true).waits.queue (.waiters n.slot.toNat)).length < m := by
          rw [c3.queues]
          refine Nat.lt_of_lt_of_le (List.length_filter_lt_length_iff_exists.2
            ⟨u, List.mem_of_mem_head? T.head, by simp⟩) (Nat.le_of_lt_succ hm)
        obtain ⟨s', l, g1, g2, g3, g4, g5⟩ := drainFrom_synced m c2
          ((congrFun (congrArg State.liveNotification c3.frame :) n).trans hn) hl
        refine ⟨s', [⟨u, r, gone, true⟩] ++ l, (drainFrom_of m (hc ▸ c1)).trans g1, g2,
          Ends.trans c3 g3, g4, fun e he => ?_⟩
        rcases List.mem_append.1 he with he | he
        · rw [List.mem_singleton.1 he]; exact D
        · have K := Ends.later c3 g3 he
          have d := g5 e he
          rw [Drained, SlotKept.queuesOf K, (SlotKept.kind K).1] at d
          refine ⟨d.1, d.2.1, d.2.2.imp_right fun ⟨k, j, x, y1, y2, y3⟩ => ⟨k, j, x, y1, ?_, y3⟩⟩
          exact (SlotKept.registered K (·.names n.slot.toNat) j).symm.trans y2
      obtain ⟨-, ⟨u, j, T, hk, hj, -, E⟩ | ⟨u, T, hk, E⟩ | ⟨he, rfl, rfl⟩⟩ :=
        Waits.WaitStepLemmas.drainNotification_step hs.waits.1 hs.waits.2 hc
      · exact key T E (fun _ => hk) ⟨rfl, T.mem, .inr ⟨hk, j, _, rfl, hj, rfl⟩⟩
      · exact key T E (fun h => absurd rfl h) ⟨rfl, T.mem, .inl ⟨hk, rfl, rfl⟩⟩
      · exact ⟨s, [], drainFrom_done m hc, hs, Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1, he,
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
    (Waits.WaitStateLemmas.direct_mem_queuesOf.1 ((chained_of_settled h2.waits.1 h0).member
      _ x hx)))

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
  have one : ∀ {s : State}, Synced s → b.pool = s.table.number .thread →
      (s.waits.drain (.endpoint ep b) = .ok (s.waits, none) ∧
        (Waits.isOk (s.table.resolve b .thread) = true →
          ∀ j, ¬ SpecProperties.Waits.WaitsAt s.waits b.slot.toNat ep j)) ∨
      ∃ s1 j x, b.slot.toNat < s.table.capacity .thread ∧
        SpecProperties.Waits.WaitsAt s.waits b.slot.toNat ep j ∧
        s.afterCompletion (s.waits.drain (.endpoint ep b)) = .ok (s1, some b.slot.toNat) ∧
        Synced s1 ∧ Ends s s1 [⟨b.slot.toNat, some ⟨.success, x⟩, [j], true⟩] := fun {s} hs hb => by
    have h0 := (holds_iff.1 hs.waits.2).1
    have hok : Waits.isOk (s.waits.drain (.endpoint ep b)) = true := by
      refine Waits.WaitResultLemmas.isOk_drain ?_
      have hr : s.waits.resolveThread b = match s.table.resolve b .thread with
        | .ok _ => .ok b.slot.toNat
        | .error e => .error (.ofObject e) := rfl
      have hp : s.table.numberNat .thread = b.pool.toNat := by
        rw [hb]; exact (Krepi.Proofs.Objects.wf_number_toNat hs.table .thread).symm
      rw [Waits.State.drained, hr]
      simp only [Objects.ObjectTable.resolve, Objects.Kind.pool?, hp, ne_eq, not_true_eq_false,
        ↓reduceIte]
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
  rcases one hs hb with ⟨h1, h2⟩ | ⟨s1, j, x, hlt, hj, h1, h2, h3⟩
  · exact ⟨s, [], drainFrom_done _ h1, hs, Ends.refl hs.sizes.1 hs.calls.2.2.2.2.2.2.2.1,
      Nat.zero_le 1, fun _ h => absurd h List.not_mem_nil, h2⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
    have hk := (SlotEnded.kind (h3.ended _ (List.mem_singleton_self _))).1
    have ht : s1.table = s.table := (Ends.reads h3).2.1
    rcases one h2 (by rw [ht]; exact hb) with ⟨g1, g2⟩ | ⟨-, j', -, -, hj', -⟩
    · refine ⟨s1, _, ?_, h2, h3, Nat.le_refl 1, fun e he => ?_, by rw [← ht]; exact g2⟩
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
  record : ∀ x, ∃ k p, bare (w'.waitAt x) = { bare (w.waitAt x) with kind := k, pause := p } ∧
    (k = .none ∨ k = (w.waitAt x).kind) ∧ (p = none ∨ p = (w.waitAt x).pause)
  context : ∀ x, (w'.threadAt x).context = (w.threadAt x).context
  words : b → ∀ i, (w'.notificationAt i).word = (w.notificationAt i).word

private theorem Less.trans {b : Prop} {w w1 w2 : Waits.State} (h : Less b w w1)
    (h' : Less b w1 w2) : Less b w w2 where
  caps := h'.caps.trans h.caps
  bounds := h'.bounds.trans h.bounds
  lengths := ⟨h'.lengths.1.trans h.lengths.1, h'.lengths.2.trans h.lengths.2⟩
  record x := by
    obtain ⟨k, p, e, hk, hp⟩ := h.record x
    obtain ⟨k', p', e', hk', hp'⟩ := h'.record x
    have e1 : (w1.waitAt x).kind = k := (congrArg Waits.WaitRecord.kind e :)
    have e2 : (w1.waitAt x).pause = p := (congrArg Waits.WaitRecord.pause e :)
    rw [e1] at hk'
    rw [e2] at hp'
    exact ⟨k', p', e'.trans (by rw [e]), hk'.elim .inl fun h => h ▸ hk,
      hp'.elim .inl fun h => h ▸ hp⟩
  context x := (h'.context x).trans (h.context x)
  words hb i := (h'.words hb i).trans (h.words hb i)

private theorem less_of_threads {b : Prop} (hc : w.caps = s.waits.caps)
    (hb : w.bounds = s.waits.bounds) (ht : w.threads = s.waits.threads)
    (hn : w.notifications.length = s.waits.notifications.length)
    (hw : b → ∀ i, (w.notificationAt i).word = (s.waits.notificationAt i).word) :
    Less b s.waits w := by
  have e : ∀ x, w.threadAt x = s.waits.threadAt x := fun x =>
    congrArg (fun l : List Waits.ThreadSlot => l.getD x .fresh) ht
  exact ⟨hc, hb, ⟨congrArg _ ht, hn⟩, fun x => ⟨(s.waits.waitAt x).kind, (s.waits.waitAt x).pause,
    congrArg (fun y : Waits.ThreadSlot => bare y.wait) (e x), .inr rfl, .inr rfl⟩,
    fun x => congrArg _ (e x), hw⟩

private theorem endWait_kind (w : Waits.State) (u : Nat) (r : Option Waits.Results)
    (gone : List Nat) : ((w.endWait u r none gone).waitAt u).kind = .none := by
  obtain ⟨⟨-, -, -, -, a⟩, -, -, d⟩ := Waits.WaitEndLemmas.endWait_reads (s := w) (t := u) (r := r)
    (p := none) (gone := gone) rfl rfl
  by_cases hu : u < (w.leaveQueues u).threads.length
  · rw [(d hu).1]
  · rw [Waits.State.waitAt, Waits.WaitStateLemmas.threadAt_of_le (a ▸ Nat.le_of_not_lt hu)]; rfl

private theorem less_endWait {b : Prop} (w : Waits.State) (u : Nat) (r : Option Waits.Results)
    (gone : List Nat) : Less b w (w.endWait u r none gone) := by
  have g := Waits.WaitCoreLemmas.sameCore_leaveQueues w u
  obtain ⟨⟨a1, a2, a3, -, a5⟩, h1, h2, h3⟩ := Waits.WaitEndLemmas.endWait_reads (s := w) (t := u)
    (r := r) (p := none) (gone := gone) rfl rfl
  refine ⟨a1.trans g.caps, a2.trans g.bounds, ⟨a5.trans g.threads,
    (congrArg List.length a3).trans g.notifications⟩, fun x => ?_,
    fun x => (h2 x).1.trans (g.context x),
    fun _ => Waits.WaitEndLemmas.endWait_word w u r none gone⟩
  by_cases hx : x = u ∧ u < (w.leaveQueues u).threads.length
  · refine ⟨.none, none, ?_, .inl rfl, .inl rfl⟩
    rw [hx.1, (h3 hx.2).1]
    exact congrArg (fun y : Waits.WaitRecord => { y with kind := .none, pause := none })
      (g.record u)
  · refine ⟨(w.waitAt x).kind, (w.waitAt x).pause, Eq.trans ?_ (g.record x), .inr rfl, .inr rfl⟩
    refine congrArg (fun y : Waits.ThreadSlot => bare y.wait) ?_
    by_cases hxu : x = u
    · have hu := Nat.le_of_not_lt fun h => hx ⟨hxu, h⟩
      rw [hxu, Waits.WaitStateLemmas.threadAt_of_le hu,
        Waits.WaitStateLemmas.threadAt_of_le (a5 ▸ hu)]
    · exact h1 x hxu

private theorem less_pause {b : Prop} (w : Waits.State) (u : Nat) :
    Less b w (w.modifyWait u ({ · with pause := none })) := by
  refine ⟨rfl, rfl, ⟨List.length_set .., rfl⟩, fun x => ?_,
    fun x => (Waits.WaitStateLemmas.modifyWait_reads w u _ x).2.1, fun _ _ => rfl⟩
  rw [Waits.WaitStateLemmas.waitAt_modifyWait]
  split
  · rename_i h; rw [h.1]; exact ⟨_, none, rfl, .inr rfl, .inl rfl⟩
  · exact ⟨(w.waitAt x).kind, (w.waitAt x).pause, rfl, .inr rfl, .inr rfl⟩

/-- What the entries leave of the whole state. -/
private structure Still (b : Prop) (s s' : State) : Prop where
  frame : { s' with
    threads := s.threads, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines } = s
  less : Less b s.waits s'.waits
  threads : s'.threads.length = s.threads.length
  slot : ∀ x, ∃ v q, s'.ipc.threadAt x = { s.ipc.threadAt x with wait := v, run := q } ∧
    (q = (s.ipc.threadAt x).run ∨ q = .ready ∧ s.schedulable x = true)

private theorem Still.refl (b : Prop) (s : State) : Still b s s :=
  ⟨rfl, less_of_threads rfl rfl rfl rfl fun _ _ => rfl, rfl,
    fun x => ⟨(s.ipc.threadAt x).wait, (s.ipc.threadAt x).run, rfl, .inl rfl⟩⟩

private theorem Still.trans {b : Prop} {s1 : State} (h : Still b s s1) (h' : Still b s1 s') :
    Still b s s' := by
  refine ⟨(congrArg (fun x : State => { x with
    threads := s.threads, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }) h'.frame).trans h.frame, h.less.trans h'.less,
    h'.threads.trans h.threads, fun x => ?_⟩
  obtain ⟨v, q, e, hq⟩ := h.slot x
  obtain ⟨v', q', e', hq'⟩ := h'.slot x
  have hs : s1.schedulable = s.schedulable := (congrArg State.schedulable h.frame :)
  have hr : (s1.ipc.threadAt x).run = q := (congrArg Ipc.ThreadSlot.run e :)
  rw [hr, hs] at hq'
  exact ⟨v', q', e'.trans (by rw [e]), hq'.elim (fun h => h ▸ hq) .inr⟩

private theorem still_ended {b : Prop} (h : Less b s.waits w)
    (hq : wake = true → s.schedulable u = true) : Still b s (ended s w u wake) := by
  have hW : (ended s w u wake).waits = w := waits_putWaits (s := s) h.caps h.bounds
  refine ⟨rfl, by rw [hW]; exact h, List.length_set .., fun x => ?_⟩
  have e := Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc u (fun x => { x with
    wait := w.ipcWait u, run := if wake then .ready else x.run }) x
  by_cases hx : x = u ∧ u < s.ipc.threads.length
  · refine ⟨w.ipcWait u, if wake then .ready else (s.ipc.threadAt x).run, ?_, ?_⟩
    · rw [ite_eq_left hx, hx.1] at e; rw [hx.1]; exact e
    · cases wake with
      | false => exact .inl rfl
      | true => exact .inr ⟨rfl, hx.1 ▸ hq rfl⟩
  · exact ⟨_, _, e.trans (ite_eq_right hx), .inl rfl⟩

private theorem still_completion {b : Prop} {o : Option Nat}
    {r : Except Waits.WaitsError (Waits.State × Option ObjectRef)}
    (h : s.afterCompletion r = .ok (s', o)) (hr : ∀ w o, r = .ok (w, o) → Less b s.waits w) :
    Still b s s' := by
  rcases afterCompletion_ok.1 h with ⟨w, e, rfl, -⟩ | ⟨w, x, e, -, hx, rfl⟩
  · have hl := hr _ _ e
    have hW : (s.putWaits w).waits = w := waits_putWaits hl.caps hl.bounds
    exact ⟨rfl, by rw [hW]; exact hl, rfl, (Still.refl b s).slot⟩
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
  · exact less_endWait ..
  · exact less_pause ..
  · exact (Still.refl True s).less

private theorem still_signal {n : ObjectRef} {bits : UInt64} (h : s.signal n bits = .ok s') :
    Still False s s' := by
  obtain ⟨⟨s1, o⟩, h1, rfl⟩ := Ipc.IpcStateLemmas.ipc_map_ok.1 h
  refine still_completion h1 fun w o e => ?_
  have note : ∀ (w : Waits.State) i f, Less False w (w.modifyNotification i f) := fun w i f =>
    ⟨rfl, rfl, ⟨rfl, List.length_set ..⟩, fun x => ⟨(w.waitAt x).kind, (w.waitAt x).pause, rfl,
      .inr rfl, .inr rfl⟩, fun _ => rfl, False.elim⟩
  obtain ⟨i, -, -, -, ⟨u, -, rfl, -⟩ | ⟨u, -, -, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ :=
    Waits.WaitEntryLemmas.signal_ok e
  · exact ((note _ i _).trans (less_endWait ..)).trans (note ..)
  · exact (note _ i _).trans (less_endWait ..)
  · exact note ..

private theorem still_unpause {e : EntryRef} (h : s.unpause t e = .ok s') : Still True s s' := by
  obtain ⟨⟨s1, o⟩, h1, rfl⟩ := Ipc.IpcStateLemmas.ipc_map_ok.1 h
  refine still_completion h1 fun w o e => ?_
  obtain ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := Waits.WaitEntryLemmas.unpause_ok e
  · exact less_pause ..
  · exact (Still.refl True s).less

private theorem still_unpauseHolder (s : State) (e : EntryRef) (s' : State)
    (h : s.unpauseHolder e = .ok s') : Still True s s' :=
  have ⟨_, _, h⟩ := exc_bind_ok.1 h
  still_unpause h

private theorem still_drainFrom {target : Waits.DrainTarget} : ∀ (m : Nat) {s s' : State},
    s.drainFrom target m = .ok s' → Still True s s'
  | 0, _, _, h => by cases h
  | m + 1, s, s', h => by
    obtain ⟨⟨s1, o⟩, h1, h2⟩ := exc_bind_ok.1 h
    have g : Still True s s1 := still_completion h1 fun w o e => by
      obtain ⟨u, j, -, rfl, -⟩ | ⟨u, -, rfl, -⟩ | ⟨-, rfl, -⟩ := Waits.WaitEntryLemmas.drain_ok e
      · exact less_endWait ..
      · exact less_endWait ..
      · exact (Still.refl True s).less
    cases o with
    | none => cases h2; exact g
    | some x => exact g.trans (still_drainFrom m h2)

/-- What no entry of the waits component changes, on any state: everything but the threads, their
wait records, the notifications and the deadline table; of a wait record every field but its links,
and the kind and the pause only to none; the saved contexts; and of the record of a thread in the
IPC component all but the wait and, for a thread that is not removed, whether it is ready. -/
theorem entries_keep (h : (∃ t, s.cancel t = .ok s') ∨ (∃ n bits, s.signal n bits = .ok s') ∨
      (∃ t e, s.unpause t e = .ok s') ∨ (∃ target m, s.drainFrom target m = .ok s') ∨
      (∃ ws, s.notify ws = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') :
    { s' with
      threads := s.threads, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines } = s ∧
    (s'.threads.length = s.threads.length ∧ s'.waiting.length = s.waiting.length ∧
      s'.notifications.length = s.notifications.length) ∧
    (∀ x, ∃ k p, bare (s'.waits.waitAt x) =
        { bare (s.waits.waitAt x) with kind := k, pause := p } ∧
      (k = .none ∨ k = (s.waits.waitAt x).kind) ∧ (p = none ∨ p = (s.waits.waitAt x).pause)) ∧
    (∀ x, (s'.waits.threadAt x).context = (s.waits.threadAt x).context) ∧
    ∀ x, ∃ v q, s'.ipc.threadAt x = { s.ipc.threadAt x with wait := v, run := q } ∧
      (q = (s.ipc.threadAt x).run ∨ q = .ready ∧ s.schedulable x = true) := by
  have ⟨b, g⟩ : ∃ b, Still b s s' := by
    rcases h with ⟨t, h⟩ | ⟨n, b, h⟩ | ⟨t, e, h⟩ | ⟨d, m, h⟩ | ⟨ws, h⟩ | ⟨l, h⟩
    · exact ⟨_, still_cancel h⟩
    · exact ⟨_, still_signal h⟩
    · exact ⟨_, still_unpause h⟩
    · exact ⟨_, still_drainFrom m h⟩
    · refine ⟨False, still_fold (fun s o s' h => ?_) ws h⟩
      cases o with
      | none => cases h; exact .refl False s
      | some r =>
        simp only [State.notifyOne] at h
        split at h
        · exact still_signal h
        · cases h; exact .refl False s
    · exact ⟨_, still_fold still_unpauseHolder l h⟩
  exact ⟨g.frame, ⟨g.threads, g.less.lengths.1, g.less.lengths.2⟩, g.less.record, g.less.context,
    g.slot⟩

/-- No entry but a signal changes a word, on any state. -/
theorem words_keep (h : (∃ t, s.cancel t = .ok s') ∨ (∃ t e, s.unpause t e = .ok s') ∨
      (∃ target m, s.drainFrom target m = .ok s') ∨
      ∃ l : List EntryRef, l.foldlM (·.unpauseHolder ·) s = .ok s') (i : Nat) :
    (s'.waits.notificationAt i).word = (s.waits.notificationAt i).word := by
  have g : Still True s s' := by
    rcases h with ⟨t, h⟩ | ⟨t, e, h⟩ | ⟨d, m, h⟩ | ⟨l, h⟩
    · exact still_cancel h
    · exact still_unpause h
    · exact still_drainFrom m h
    · exact still_fold still_unpauseHolder l h
  exact g.less.words trivial i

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
    have f : (some r :: ws).filterMap id = r :: ws.filterMap id := rfl
    by_cases h : s1.liveNotification r.notification = true
    · have e : s1.notify (some r :: ws) = s1.signal r.notification r.bits >>= (·.notify ws) :=
        congrArg (· >>= fun s => State.notify s ws) (ite_eq_left h)
      rw [e, f, List.filter_cons, ite_eq_left (hl.trans h)]
      show _ = s1.signal r.notification r.bits >>= fun s2 => SpecProperties.Lifecycle.signalAll s2 _
      cases hg : s1.signal r.notification r.bits with
      | error x => rfl
      | ok s2 =>
        exact notify_eq_signalAll ws
          ((congrArg State.table (still_signal hg).frame :).trans ht)
    · have e : s1.notify (some r :: ws) = s1.notify ws :=
        congrArg (· >>= fun s => State.notify s ws) (ite_eq_right h)
      rw [e, f, List.filter_cons, ite_eq_right (by rw [hl]; exact h)]
      exact notify_eq_signalAll ws ht

/-! ## On any state: which waits a drain ends -/

private theorem drainFrom_succ {target : Waits.DrainTarget} {m : Nat}
    (h : s.drainFrom target (m + 1) = .ok s') :
    s' = s ∧ s.waits.drain target = .ok (s.waits, none) ∨
      ∃ (s1 : State) (v : Nat) (j : Option Nat) (r : Option Waits.Results) (gone : List Nat),
        s.waits.drained target = .ok (some (v, j)) ∧
        s1.waits = s.waits.endWait v r none gone ∧ s1.drainFrom target m = .ok s' := by
  obtain ⟨⟨s1, o⟩, h1, h2⟩ := exc_bind_ok.1 h
  have hW : ∀ v r gone x, (ended s (s.waits.endWait v r none gone) x true).waits =
      s.waits.endWait v r none gone := fun v r gone x =>
    have g := less_endWait (b := True) s.waits v r gone
    waits_putWaits (s := s) g.caps g.bounds
  rcases afterCompletion_ok.1 h1 with ⟨w, e, rfl, rfl⟩ | ⟨w, x, e, rfl, -, rfl⟩ <;>
    obtain ⟨v, j, hd, rfl, hx⟩ | ⟨v, hd, rfl, hx⟩ | ⟨hd, rfl, hx⟩ :=
      Waits.WaitEntryLemmas.drain_ok e <;> cases hx
  · cases h2; exact .inl ⟨rfl, e⟩
  · exact .inr ⟨_, v, some j, _, [j], hd, hW .., h2⟩
  · exact .inr ⟨_, v, none, _, [], hd, hW .., h2⟩

/-- After a drain that succeeds the entry gives no thread more. -/
theorem drainFrom_none {target : Waits.DrainTarget} : ∀ (m : Nat) {s s' : State},
    s.drainFrom target m = .ok s' → s'.waits.drain target = .ok (s'.waits, none)
  | 0, _, _, h => by cases h
  | m + 1, _, _, h => by
    rcases drainFrom_succ h with ⟨rfl, h⟩ | ⟨s1, -, -, -, -, -, -, h⟩
    · exact h
    · exact drainFrom_none m h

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
        intro w hn
        rw [List.mem_cons, not_or] at hn
        exact (ih _ hn.2).trans (Waits.WaitCoreLemmas.splice_ends_ne hn.1)
    rcases drainFrom_succ h with ⟨-, hd⟩ | ⟨s1, v, j, r, gone, hd, hW, h⟩
    · obtain ⟨_, _, -, -, hx⟩ | ⟨_, -, -, hx⟩ | ⟨hd, -⟩ := Waits.WaitEntryLemmas.drain_ok hd
      · cases hx
      · cases hx
      · obtain ⟨-, -, ⟨_, _, hx, -⟩ | ⟨_, hx, -⟩ | ⟨-, hx⟩⟩ :=
          Waits.WaitEntryLemmas.drained_notification hd
        · cases hx
        · cases hx
        · rw [hf] at hx; cases hx
    · have hv : v = u := by
        obtain ⟨-, -, ⟨_, _, hx, hy, -⟩ | ⟨_, hx, hy, -⟩ | ⟨hx, -⟩⟩ :=
          Waits.WaitEntryLemmas.drained_notification hd <;> cases hx <;>
            exact Option.some.inj (hy.symm.trans hf)
      rw [hv] at hW
      refine drainFrom_stuck m (u := u) ?_ ?_ s' h
      · rw [hW]
        have a := (Waits.WaitEndLemmas.endWait_reads (s := s.waits) (t := u) (r := r) (p := none)
          (gone := gone) rfl rfl).1.2.2.1
        have e := hl (s.waits.queuesOf u) s.waits hq
        exact (congrArg (fun l : List Waits.Notification =>
          (l.getD n.slot.toNat .cleared).waiters.first) a).trans
          ((congrArg Waits.Ends.first e).trans hf)
      · rw [hW, Waits.WaitStateLemmas.queuesOf_of_none (endWait_kind ..)]
        exact List.not_mem_nil

private theorem drainFrom_others {target : Waits.DrainTarget} {x : Nat} {Q : Waits.State → Prop}
    (hv : ∀ {m : Nat} {s s' : State} {v : Nat} {j : Option Nat},
      s.drainFrom target (m + 1) = .ok s' → Q s.waits → s.waits.drained target = .ok (some (v, j)) → (s.waits.waitAt v).kind ≠ .none ∧ x ≠ v)
    (hQ : ∀ w w' : Waits.State, bare (w'.waitAt x) = bare (w.waitAt x) →
      (∀ i, (w'.registrationAt x i).map (·.source) = (w.registrationAt x i).map (·.source)) →
      Q w → Q w') : ∀ (m : Nat) {s s' : State}, s.drainFrom target m = .ok s' → Q s.waits →
    bare (s'.waits.waitAt x) = bare (s.waits.waitAt x) ∧
      (∀ i, (s'.waits.registrationAt x i).map (·.source) =
        (s.waits.registrationAt x i).map (·.source)) ∧
      (s'.waits.threadAt x).results = (s.waits.threadAt x).results
  | 0, _, _, h, _ => by cases h
  | m + 1, s, s', h, q => by
    rcases drainFrom_succ h with ⟨rfl, -⟩ | ⟨s1, v, j, r, gone, hd, hW, h1⟩
    · exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨hk, hx⟩ := hv h q hd
      have g := Waits.WaitEndLemmas.endWait_core hk r none gone
      rw [← hW] at g
      obtain ⟨g1, g2, g3⟩ := drainFrom_others hv hQ m h1 (hQ _ _ (g.record x hx) (g.sources x hx) q)
      exact ⟨g1.trans (g.record x hx), fun i => (g2 i).trans (g.sources x hx i),
        g3.trans (g.results x hx)⟩

/-- A drain of a notification leaves the wait of every thread that does not wait on it. -/
theorem drainFrom_notification_others {n : ObjectRef} {m x : Nat}
    (h : s.drainFrom (.notification n) m = .ok s')
    (hx : .waiters n.slot.toNat ∉ s.waits.queuesOf x) :
    bare (s'.waits.waitAt x) = bare (s.waits.waitAt x) ∧
      (∀ i, (s'.waits.registrationAt x i).map (·.source) =
        (s.waits.registrationAt x i).map (·.source)) ∧
      (s'.waits.threadAt x).results = (s.waits.threadAt x).results := by
  refine drainFrom_others (Q := fun w => .waiters n.slot.toNat ∉ w.queuesOf x)
    (fun {m s s' v j} h q hd => ?_) (fun w w' hr hs q => ?_) m h hx
  · have hf : (s.waits.notificationAt n.slot.toNat).waiters.first = some v := by
      obtain ⟨-, -, ⟨_, _, hx, hy, -⟩ | ⟨_, hx, hy, -⟩ | ⟨hx, -⟩⟩ :=
        Waits.WaitEntryLemmas.drained_notification hd <;> cases hx <;> exact hy
    have hm : .waiters n.slot.toNat ∈ s.waits.queuesOf v :=
      Decidable.byContradiction fun hq => drainFrom_stuck (m + 1) hf hq s' h
    exact ⟨Waits.WaitStateLemmas.kind_of_mem_queuesOf hm, fun e => q (e ▸ hm)⟩
  · rwa [Waits.WaitStateLemmas.queuesOf_congr (congrArg Waits.WaitRecord.kind hr :)
      (congrArg Waits.WaitRecord.source hr :) (congrArg Waits.WaitRecord.deadline hr :) hs]

/-- A drain of an endpoint leaves every wait but one of its bound thread on its wait set. -/
theorem drainFrom_endpoint_others {ep b : ObjectRef} {m x : Nat}
    (h : s.drainFrom (.endpoint ep b) m = .ok s')
    (hx : (s.waits.waitAt x).kind ≠ .waitSet ∨ x ≠ b.slot.toNat) :
    bare (s'.waits.waitAt x) = bare (s.waits.waitAt x) ∧
      (∀ i, (s'.waits.registrationAt x i).map (·.source) =
        (s.waits.registrationAt x i).map (·.source)) ∧
      (s'.waits.threadAt x).results = (s.waits.threadAt x).results := by
  refine drainFrom_others (Q := fun w => (w.waitAt x).kind ≠ .waitSet ∨ x ≠ b.slot.toNat)
    (fun {m s s' v j} _ q hd => ?_) (fun w w' hr _ q => ?_) m h hx
  · obtain ⟨_, hy, -, hj⟩ | ⟨hy, -⟩ := Waits.WaitEntryLemmas.drained_endpoint hd <;> cases hy
    have hk := (Waits.WaitStateLemmas.waitsOnEndpoint_some hj).1
    exact ⟨by rw [hk]; decide, fun e => q.elim (fun h => h (e ▸ hk)) fun h => h e⟩
  · rwa [show (w'.waitAt x).kind = (w.waitAt x).kind from (congrArg Waits.WaitRecord.kind hr :)]

end Krepi.Proofs.Lifecycle.WaitLemmas
