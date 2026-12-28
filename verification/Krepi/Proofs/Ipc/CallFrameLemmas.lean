module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcWalkLemmas
import Krepi.Proofs.Ipc.CallWalkLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: what a call keeps

The facts of a call that succeeds before its writes: the caller in the
thread pool without a call or a receive (`party_facts`), and the endpoint of
the call in the endpoint pool (`lookupCall_lt`). The writes of
`source_ready` on the thread slots (`sourceReady_threadAt`) and of the block
of the caller (`block_view`). The frame of a call that blocks its caller
(`CallFrame`): the thread pool, the bound threads and the sources, calls and
generations of the other threads kept, the other threads keeping their wait
and scheduling state or ending a wait without a call, and the caller waiting
in a live call on the endpoint, blocked. From the frame follow the processes
distinct, the calls waiting, the waits blocking and, after the check of the
cycle, the calls without a cycle; and, for a call that delivers nothing, the
served calls, the loans and the reply capabilities.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallFrameLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Entry EntryRef Checks Found)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.HomesLemmas (HoldsFor)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept reads_of_threadsKept setRun_replyAt
  setRun_waitAt setRun_run)

local notation "CState" => Krepi.Spec.Capabilities.State

variable {own : Homes}

/-! ## The caller and the endpoint -/

/-- The caller of an entry by a thread: in the thread pool, the reference of
its slot, without a call, and waiting in neither a call nor a receive. -/
theorem party_facts {s : State} {p : Party} (hh : HoldsFor own s) (hp : s.PartyRunsIn own p) :
    p.thread.slot.toNat < s.threadCapacity ∧ s.threadRef p.thread.slot.toNat = p.thread ∧
      (s.replyAt p.thread.slot.toNat).call = .none ∧
      (s.waitAt p.thread.slot.toNat).kind ≠ .call ∧
      (s.waitAt p.thread.slot.toNat).kind ≠ .receive := by
  obtain ⟨hl, -, hrun, -⟩ := hp
  obtain ⟨-, hc, href, -⟩ := resolveThread_ok (liveThread_iff.1 hl)
  have hk : ∀ k, (s.waitAt p.thread.slot.toNat).kind = k → k = .call ∨ k = .receive → False :=
    fun k hk hk' => by
      have := hh.2.2.2.2.2.1 _ hc (by rw [hk]; exact hk')
      rw [hrun] at this; cases this
  refine ⟨hc, href, ?_, fun h => hk _ h (Or.inl rfl), fun h => hk _ h (Or.inr rfl)⟩
  cases hcall : (s.replyAt p.thread.slot.toNat).call with
  | none => rfl
  | queued => exact (hk _ ((hh.2.2.2.2.1 _ hc).1.1 (by rw [hcall]; simp)) (Or.inl rfl)).elim
  | delivered => exact (hk _ ((hh.2.2.2.2.1 _ hc).1.1 (by rw [hcall]; simp)) (Or.inl rfl)).elim

/-- A handle that resolves with a check of the kind names an entry of that
kind. -/
theorem resolveHandle_kind {s : CState} {caller : ObjectRef} {hd : UInt64} {c : Checks} {i : Nat}
    {e : Entry} (h : s.resolveHandle caller hd c = .ok (i, e)) {k : Krepi.Spec.Objects.Kind}
    (hk : c.kind = some k) : e.kind = k := by
  have h0 := h
  obtain ⟨hi, -, he, -⟩ := Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h0
  unfold Krepi.Spec.Capabilities.State.resolveHandle at h
  extract_lets i' e' j7 j6 j5 j4 j3 j2 j1 j0 at h
  split at h
  · exact absurd h (Krepi.Proofs.Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  simp only [j0] at h
  split at h
  · exact absurd h (Krepi.Proofs.Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  rename_i h2
  simp only [j1] at h
  split at h
  · exact absurd h (Krepi.Proofs.Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  simp only [j2] at h
  split at h
  · exact absurd h (Krepi.Proofs.Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  rename_i h4
  have hs : e'.state = .usable := by simpa using h2
  have hv := (Krepi.Proofs.Capabilities.CloseLemmas.view_usable (s := s) (caller := caller)
    (i := i') hs).1
  rw [hi] at he
  have hee : e = e' := Option.some.inj (he.symm.trans hv)
  subst hee
  rw [hk] at h4
  simp at h4
  exact h4.symm

/-- The endpoint of a call whose lookups succeed is in the endpoint pool. -/
theorem lookupCall_lt {s : State} {p : Party} {hd : UInt64} {x : Option TransferArg} {f : Found}
    {src : Option (Nat × Entry)} (h : s.lookupCall p hd x = .ok (f, src)) :
    f.object.slot.toNat < s.table.capacity .endpoint := by
  have hf : s.caps.lookupFor p.process hd .call = .ok f := by
    unfold State.lookupCall at h
    cases x with
    | none =>
      cases hl : s.caps.lookupFor p.process hd .call with
      | error e => simp [hl] at h
      | ok f' =>
        simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
        rw [h.1]
    | some t =>
      cases hl : s.caps.lookupFor p.process hd .call with
      | error e =>
        cases hr : s.caps.resolveHandle p.process t.source (.source t.rights.toNat) <;>
          simp [hl, hr] at h
      | ok f' =>
        cases hr : s.caps.resolveHandle p.process t.source (.source t.rights.toNat) with
        | error e => simp [hl, hr] at h
        | ok y =>
          simp only [hl, hr, Except.ok.injEq, Prod.mk.injEq] at h
          rw [h.1]
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at hf
  obtain ⟨⟨j, e⟩, h1, h2⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.cap_bind_ok.1 hf
  rw [Krepi.Proofs.Capabilities.CapTableLemmas.cap_pure_ok] at h2
  subst h2
  have hk := resolveHandle_kind h1 (k := .endpoint) rfl
  obtain ⟨sl, hsl⟩ := (Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h1).2.2.2.2.2.2.2.2.1 rfl
  rw [hk] at hsl
  obtain ⟨q, hq, -, hs, -⟩ := Krepi.Proofs.Objects.resolve_ok hsl
  simp only [Krepi.Spec.Capabilities.objectKind, Krepi.Spec.Objects.Kind.pool?,
    Option.some.injEq] at hq
  subst hq
  exact (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1

/-! ## The writes on the thread slots -/

@[simp] theorem complete_length (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) :
    (s.complete i r p).threads.length = s.threads.length := by simp [State.complete]

@[simp] theorem modifyWait_length (s : State) (i : Nat) (f : WaitRecord → WaitRecord) :
    (s.modifyWait i f).threads.length = s.threads.length := by simp [State.modifyWait]

@[simp] theorem modifyReply_length (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) :
    (s.modifyReply i f).threads.length = s.threads.length := by simp [State.modifyReply]

/-- `scheduler::block` that succeeds: the thread blocked, the thread slots
otherwise and the endpoints, the capability state and the loans kept, and
the dispatch kept or stopped. -/
theorem block_view {s s' : State} {c : Nat} {now : UInt64} (h : s.block c now = .ok s') :
    (∀ x, s'.replyAt x = s.replyAt x) ∧ (∀ x, s'.waitAt x = s.waitAt x) ∧
      (∀ x, (s'.threadAt x).run = if x = c ∧ c < s.threads.length then .blocked
        else (s.threadAt x).run) ∧
      s'.threads.length = s.threads.length ∧ s'.endpoints = s.endpoints ∧ s'.caps = s.caps ∧
      (∀ x, s'.ledger.lentAt x = s.ledger.lentAt x) ∧
      (s'.dispatch = s.dispatch ∨ s'.dispatch = none) := by
  obtain ⟨s1, hs1, rfl⟩ := IpcLedgerLemmas.block_ok h
  rcases hs1 with ⟨-, rfl⟩ | ⟨d, l, -, -, hacc, rfl⟩
  · exact ⟨fun x => setRun_replyAt _ _ _ x, fun x => setRun_waitAt _ _ _ x,
      fun x => setRun_run _ _ _ x, by simp, rfl, rfl, fun _ => rfl, Or.inl rfl⟩
  · refine ⟨fun x => setRun_replyAt _ _ _ x, fun x => setRun_waitAt _ _ _ x,
      fun x => setRun_run _ _ _ x, by simp, rfl, rfl, fun x => ?_, Or.inr rfl⟩
    simp [Krepi.Spec.BudgetLedger.Composed.lentAt, (IpcLedgerLemmas.account_frame hacc).2.1]

/-- A thread slot is shaped when its fields are. -/
theorem shaped_iff {n : Nat} {t : ThreadSlot} :
    t.shaped n = true ↔ 1 ≤ t.reply.generation.toNat ∧ t.reply.serving.all (· < n) = true ∧
      t.wait.prev.all (· < n) = true ∧ t.wait.next.all (· < n) = true := by
  simp [ThreadSlot.shaped, and_assoc]

/-- Every endpoint slot of the list is shaped when each slot number is. -/
theorem endpoints_shaped {s : State} {n : Nat}
    (h : ∀ j < s.endpoints.length, (s.endpointAt j).shaped n = true) :
    ∀ e ∈ s.endpoints, e.shaped n = true := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have := h j hj
  simpa [State.endpointAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this

/-- Every thread slot of the list is shaped when each slot number is. -/
theorem threads_shaped {s : State} {n : Nat}
    (h : ∀ j < s.threads.length, (s.threadAt j).shaped n = true) :
    ∀ t ∈ s.threads, t.shaped n = true := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have := h j hj
  simpa [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this

/-- Whether `source_ready` with the endpoint `o` completes the wait of thread
slot `b`: it waits on its wait set with `o` registered. -/
def acts (s : State) (b : Nat) (o : ObjectRef) : Bool :=
  match (s.waitAt b).kind with
  | .waitSet eps => eps.contains o
  | _ => false

theorem acts_kind {s : State} {b : Nat} {o : ObjectRef} (h : acts s b o = true) :
    ∃ eps, (s.waitAt b).kind = .waitSet eps := by
  unfold acts at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem sourceReady_eq (s : State) (o : ObjectRef) (b : Nat) :
    s.sourceReady o b = if acts s b o then
      (s.modifyWait b fun w => { w with kind := .none, prev := none, next := none }).enqueue b
    else s := by
  unfold State.sourceReady acts
  cases (s.waitAt b).kind <;> rfl

/-- `source_ready` writes the thread slot of `b` alone. -/
theorem sourceReady_frame (s : State) (o : ObjectRef) (b : Nat) :
    (s.sourceReady o b).caps = s.caps ∧ (s.sourceReady o b).ledger = s.ledger ∧
      (s.sourceReady o b).endpoints = s.endpoints ∧ (s.sourceReady o b).dispatch = s.dispatch ∧
      (s.sourceReady o b).threads.length = s.threads.length := by
  rw [sourceReady_eq]
  split <;> simp [State.enqueue, State.modifyWait]

theorem sourceReady_threadAt (s : State) (o : ObjectRef) (b x : Nat) :
    (s.sourceReady o b).threadAt x =
      if x = b ∧ acts s b o = true then
        { s.threadAt b with wait := { s.waitAt b with kind := .none, prev := none, next := none },
                            run := .ready }
      else s.threadAt x := by
  rw [sourceReady_eq]
  by_cases ha : acts s b o = true
  · have hb : b < s.threads.length := by
      refine Nat.lt_of_not_le fun hl => ?_
      obtain ⟨eps, he⟩ := acts_kind ha
      simp [State.waitAt, threadAt_of_le hl, ThreadSlot.fresh, WaitRecord.fresh] at he
    simp only [ha, ↓reduceIte, State.enqueue, State.modifyWait, threadAt_modifyThread,
      modifyThread_length, hb, and_true]
    by_cases hx : x = b
    · subst hx; simp [State.waitAt]
    · simp [hx]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, and_false]

/-! ## The frame of a call that blocks its caller -/

/-- The frame of a call of the caller in thread slot `c` on endpoint slot
`i` that blocks it: the thread pool, the bound threads, the sources, calls
and generations of the other threads kept; each other thread keeps its wait
and its scheduling state, or ends a wait without a call; and the caller has
a live call, waits in it on the endpoint, and is blocked. -/
structure CallFrame (s s' : State) (c i : Nat) : Prop where
  table : ThreadsKept s.table s'.table
  bound : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound
  source : ∀ x, x ≠ c → (s'.waitAt x).source = (s.waitAt x).source
  call : ∀ x, x ≠ c → (s'.replyAt x).call = (s.replyAt x).call
  gen : ∀ x, (s'.replyAt x).generation = (s.replyAt x).generation
  kind : ∀ x, x ≠ c →
    ((s'.waitAt x).kind = (s.waitAt x).kind ∧ (s'.threadAt x).run = (s.threadAt x).run) ∨
      ((s'.waitAt x).kind = .none ∧ (s.replyAt x).call = .none)
  callC : (s'.replyAt c).call ≠ .none
  kindC : (s'.waitAt c).kind = .call
  sourceC : (s'.waitAt c).source.slot.toNat = i
  runC : (s'.threadAt c).run = .blocked

namespace CallFrame

variable {s s' : State} {c i : Nat}

theorem cap (hf : CallFrame s s' c i) : s'.threadCapacity = s.threadCapacity :=
  (reads_of_threadsKept hf.table).1

theorem serverOf (hf : CallFrame s s' c i) {x : Nat} (hx : x ≠ c) : s'.serverOf x = s.serverOf x := by
  simp only [State.serverOf, hf.source x hx, hf.bound]

theorem serverOf_c (hf : CallFrame s s' c i) :
    s'.serverOf c = (s.endpointAt i).bound.slot.toNat := by
  simp only [State.serverOf, hf.sourceC, hf.bound]

theorem homesDistinct (hf : CallFrame s s' c i) (hO : s.HomesDistinct own) :
    s'.HomesDistinct own := fun a ha b hb => hO a (hf.cap ▸ ha) b (hf.cap ▸ hb)

theorem callsWait (hf : CallFrame s s' c i) (hC : s.CallsWait)
    (hg : (s.replyAt c).generation.toNat ≠ GENERATION_LIMIT) : s'.CallsWait := by
  intro x hx
  rw [hf.cap] at hx
  by_cases hxc : x = c
  · subst hxc
    refine ⟨⟨fun _ => hf.kindC, fun _ => hf.callC⟩, fun _ => ?_⟩
    rw [hf.gen]
    have := (s.replyAt x).generation.toNat_lt
    unfold GENERATION_LIMIT at hg ⊢
    omega
  · rw [hf.call x hxc, hf.gen x]
    rcases hf.kind x hxc with ⟨hk, -⟩ | ⟨hk, hcn⟩
    · rw [hk]; exact hC x hx
    · rw [hk, hcn]; simp

theorem waitsBlock (hf : CallFrame s s' c i) (hW : s.WaitsBlock) : s'.WaitsBlock := by
  intro x hx hk
  rw [hf.cap] at hx
  by_cases hxc : x = c
  · subst hxc; exact hf.runC
  · rcases hf.kind x hxc with ⟨hk', hr⟩ | ⟨hk', -⟩
    · rw [hr]; rw [hk'] at hk; exact hW x hx hk
    · rw [hk'] at hk; simp at hk

/-- After the check of the cycle, the new edge from the caller keeps the calls
without a cycle. -/
theorem acyclic (hf : CallFrame s s' c i) (hA : s.Acyclic) {P : ObjectRef}
    (hP : s.liveThread P = true) (hPc : P.slot.toNat = c) (hn : (s.replyAt c).call = .none)
    (hcyc : s.checkCycle P (s.endpointAt i).bound = .ok ()) : s'.Acyclic := by
  obtain ⟨hcap, href, -, hlive, -⟩ := reads_of_threadsKept hf.table
  have hB : (s.endpointAt i).bound ≠ P := fun h => by simp [State.checkCycle, h] at hcyc
  have hr : s.reaches P s.walkBound (s.endpointAt i).bound = false := by
    cases hrr : s.reaches P s.walkBound (s.endpointAt i).bound
    · rfl
    · simp [State.checkCycle, hrr, hB] at hcyc
  have hPref : s.threadRef c = P := hPc ▸ (resolveThread_ok (liveThread_iff.1 hP)).2.2.1
  refine CallWalkLemmas.acyclic_edge hA hcap href hP
    (IpcWalkLemmas.walkStep_eq_none.2 fun _ => hPc ▸ hn) ?_ (fun t ht => ?_) hB hr
  · refine IpcWalkLemmas.walkStep_eq_some.2 ⟨by rw [hlive]; exact hP, ?_, ?_⟩
    · rw [hPc]; exact hf.callC
    · rw [hPc, hf.sourceC, hf.bound]
  · unfold State.walkStep
    rw [hlive]
    by_cases hl : s.liveThread t = true
    · have htc : t.slot.toNat ≠ c := fun h => ht (by
        rw [← (resolveThread_ok (liveThread_iff.1 hl)).2.2.1, h, hPref])
      simp only [hl, ↓reduceIte, State.edge?, State.callEndpoint?, hf.call _ htc,
        hf.source _ htc, hf.bound]
    · simp [hl]

/-- The served calls after a call that delivers nothing: every thread keeps
what it serves, and the caller's live call is not delivered. -/
theorem servingMatches (hf : CallFrame s s' c i) (hS : s.ServingMatches)
    (hsv : ∀ x, (s'.replyAt x).serving = (s.replyAt x).serving)
    (hn : (s.replyAt c).call = .none) (hnd : (s'.replyAt c).call ≠ .delivered) :
    s'.ServingMatches := by
  intro x hx
  rw [hf.cap] at hx
  refine ⟨?_, fun hd => ?_⟩
  · have := (hS x hx).1
    rw [hsv]
    cases hv : (s.replyAt x).serving with
    | none => rfl
    | some d =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      have hdc : d ≠ c := fun h => by rw [h, hn] at this; cases this.1
      rw [hf.call d hdc, hf.serverOf hdc]
      exact this
  · have hxc : x ≠ c := fun h => hnd (h ▸ hd)
    rw [hf.call x hxc] at hd
    rw [hf.serverOf hxc, hsv]
    exact (hS x hx).2 hd

/-- The loans after a call that lends nothing. -/
theorem loansFollowCalls (hf : CallFrame s s' c i) (hL : s.LoansFollowCalls)
    (hl : ∀ x, s'.ledger.lentAt x = s.ledger.lentAt x) (hn : (s.replyAt c).call = .none) :
    s'.LoansFollowCalls := by
  intro x hx
  rw [hf.cap] at hx
  have := hL x hx
  rw [hl]
  cases hv : s.ledger.lentAt x with
  | none => rfl
  | some r =>
    rw [hv] at this
    simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
    have hxc : x ≠ c := fun h => by rw [h, hn] at this; cases this.1
    rw [hf.call x hxc, hf.serverOf hxc]
    exact this

/-- The reply capabilities after a call that keeps the tables. -/
theorem repliesHeld (hf : CallFrame s s' c i) (hRH : s.RepliesHeldIn own)
    (hcaps : s'.caps = s.caps) (hn : (s.replyAt c).call = .none) : s'.RepliesHeldIn own := by
  obtain ⟨-, href, -⟩ := reads_of_threadsKept hf.table
  intro p hp e he
  rw [hcaps] at hp he
  refine IpcDeliverLemmas.replyHeld_mono (hRH p hp e he) href (hf.gen _) fun hd => ?_
  have hxc : e.object.slot.toNat ≠ c := fun h => by rw [h, hn] at hd; cases hd
  exact ⟨by rw [hf.call _ hxc]; exact hd, hf.serverOf hxc⟩

end CallFrame

end Krepi.Proofs.Ipc.CallFrameLemmas
