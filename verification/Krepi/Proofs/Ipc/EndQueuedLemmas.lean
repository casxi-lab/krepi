module

public import Krepi.Proofs.Ipc.HomesLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.QueueLemmas
public import Krepi.Proofs.Ipc.IpcWalkLemmas

/-!
# IPC: the end of a queued call

The writes that every end of a wait shares (`wakeTail`: `waits::complete`,
then `scheduler::enqueue`); lemmas that carry the invariants to a state
whose calls are kept or ended (`wf_of`, `calls_keep`, `acyclic_of_calls`,
`queueOk_congr`); the queue by position (`linked_iff`, `prevLinked_iff`);
the unlink of a thread from a queue (`unlink_*`, with `unlink_queueOk`: the
queue without the thread is linked); and the end of a queued call
(`endQueued_keepsFor`), which `settle`, `drain_step` and each refused delivery
of `receive` make.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.EndQueuedLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.QueueLemmas

variable {own : Homes}

/-! ## The writes after the end of a wait -/

/-- `waits::complete` of thread slot `c`, then `scheduler::enqueue` of `c`
when `wake`: the last writes of every end of a wait. -/
def wakeTail (s : State) (c : Nat) (r : Option Results) (p : Option EntryRef) (wake : Bool) :
    State :=
  if wake then (s.complete c r p).enqueue c else s.complete c r p

/-- `wakeTail` writes the thread slot of `c` alone. -/
theorem wakeTail_frame (s : State) c r p wake :
    (wakeTail s c r p wake).caps = s.caps ∧ (wakeTail s c r p wake).ledger = s.ledger ∧
      (wakeTail s c r p wake).dispatch = s.dispatch ∧
      (wakeTail s c r p wake).endpoints = s.endpoints ∧
      (wakeTail s c r p wake).threads.length = s.threads.length := by
  unfold wakeTail State.complete State.enqueue; cases wake <;> simp

/-- The thread slots after `wakeTail`: the wait of `c` ended, `c` ready when
`wake`. -/
theorem wakeTail_threadAt {s : State} {c : Nat} (hc : c < s.threads.length) r p wake (x : Nat) :
    (wakeTail s c r p wake).threadAt x = if x = c then
      { s.threadAt c with
        wait := { s.waitAt c with kind := .none, pause := p, prev := none, next := none },
        run := if wake then .ready else (s.threadAt c).run,
        results := r.orElse fun _ => (s.threadAt c).results } else s.threadAt x := by
  unfold wakeTail State.complete State.enqueue
  by_cases hx : x = c
  · subst hx; cases wake <;> simp [threadAt_modifyThread, hc, State.waitAt]
  · cases wake <;> simp [threadAt_modifyThread, hx]

/-- The reads of `wakeTail`: the reply records kept, the wait of `c` ended,
every other thread kept. -/
theorem wakeTail_reads {s : State} {c : Nat} (hc : c < s.threads.length) r p wake (x : Nat) :
    (wakeTail s c r p wake).replyAt x = s.replyAt x ∧
      (wakeTail s c r p wake).waitAt x = (if x = c then
        { s.waitAt c with kind := .none, pause := p, prev := none, next := none } else s.waitAt x) ∧
      (x ≠ c → ((wakeTail s c r p wake).threadAt x).run = (s.threadAt x).run) := by
  rw [State.replyAt, State.waitAt, wakeTail_threadAt hc]
  by_cases hx : x = c <;> simp [hx, State.waitAt, State.replyAt]

/-- The reply records after `modifyReply`. -/
theorem replyAt_modifyReply (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (x : Nat) :
    (s.modifyReply i f).replyAt x =
      if x = i ∧ i < s.threads.length then f (s.replyAt i) else s.replyAt x := by
  simp only [State.modifyReply, State.replyAt, threadAt_modifyThread]; split <;> rfl

/-- `modifyReply` keeps the waits, the runs and the number of slots. -/
@[simp] theorem modifyReply_reads (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (x : Nat) :
    (s.modifyReply i f).waitAt x = s.waitAt x ∧
      ((s.modifyReply i f).threadAt x).run = (s.threadAt x).run := by
  simp only [State.modifyReply, State.waitAt, threadAt_modifyThread]
  split <;> simp_all

/-- `modifyReply` writes one reply record alone. -/
@[simp] theorem modifyReply_frame (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) :
    (s.modifyReply i f).caps = s.caps ∧ (s.modifyReply i f).ledger = s.ledger ∧
      (s.modifyReply i f).dispatch = s.dispatch ∧ (s.modifyReply i f).endpoints = s.endpoints ∧
      (s.modifyReply i f).threads.length = s.threads.length := by
  simp [State.modifyReply]

/-! ## Invariants carried to a state whose calls are kept or ended -/

/-- The fields of a thread slot that `ThreadSlot.shaped` reads. -/
theorem shaped_reads {s : State} (hw : s.WellFormed) (x : Nat) :
    1 ≤ (s.replyAt x).generation.toNat ∧ (s.replyAt x).serving.all (· < s.threadCapacity) = true ∧
      (s.waitAt x).prev.all (· < s.threadCapacity) = true ∧
      (s.waitAt x).next.all (· < s.threadCapacity) = true := by
  have h := shaped_threadAt hw x
  simp only [ThreadSlot.shaped, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A state with the capabilities, the numbers of slots and the shape of the
ledger of a well-formed state, whose slots are shaped, is well-formed. -/
theorem wf_of {s s' : State} (hw : s.WellFormed) (hcaps : s'.caps = s.caps)
    (he : s'.endpoints.length = s.endpoints.length) (ht : s'.threads.length = s.threads.length)
    (hl : s'.ledger.state.records.length = s.ledger.state.records.length ∧
      s'.ledger.creator.length = s.ledger.creator.length ∧
      s'.ledger.lentTo.length = s.ledger.lentTo.length)
    (hd : s'.dispatch.all (·.thread < s.threadCapacity) = true)
    (hes : ∀ j, (s'.endpointAt j).shaped s.threadCapacity = true)
    (hts : ∀ x, 1 ≤ (s'.replyAt x).generation.toNat ∧
      (s'.replyAt x).serving.all (· < s.threadCapacity) = true ∧
      (s'.waitAt x).prev.all (· < s.threadCapacity) = true ∧
      (s'.waitAt x).next.all (· < s.threadCapacity) = true) : s'.WellFormed := by
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  refine ⟨hcaps ▸ hw.1, by rw [he, htab]; exact hw.2.1, by rw [ht, hcap]; exact hw.2.2.1,
    by rw [hl.1, hcap]; exact hw.2.2.2.1, by rw [hl.2.1, hcap]; exact hw.2.2.2.2.1,
    by rw [hl.2.2, hcap]; exact hw.2.2.2.2.2.1, fun e he' => ?_, fun t ht' => ?_,
    by rw [hcap]; exact hd⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    have := hes j
    rwa [State.endpointAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some, ← hcap] at this
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    have h := hts j
    rw [State.replyAt, State.waitAt, State.threadAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, ← hcap] at h
    simp only [ThreadSlot.shaped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

/-- The servers read the sources of the waits and the bound threads alone. -/
theorem serverOf_eq {s s' : State} (hsrc : ∀ x, (s'.waitAt x).source = (s.waitAt x).source)
    (hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound) : s'.serverOf = s.serverOf := by
  funext x; simp only [State.serverOf, hsrc, hbd]

/-- A state with the capabilities of `s`, the same servers, served calls and
generations, every call kept or a queued call ended, and every loan kept or
forgotten keeps `ServingMatches`, `LoansFollowCalls` and `RepliesHeldIn`. -/
theorem calls_keep {s s' : State} (hcaps : s'.caps = s.caps) (hsrv : s'.serverOf = s.serverOf)
    (hr : ∀ x, (s'.replyAt x).serving = (s.replyAt x).serving ∧
      (s'.replyAt x).generation = (s.replyAt x).generation ∧
      ((s'.replyAt x).call = (s.replyAt x).call ∨
        (s.replyAt x).call = .queued ∧ (s'.replyAt x).call = .none))
    (hl : ∀ x, s'.ledger.lentAt x = none ∨ s'.ledger.lentAt x = s.ledger.lentAt x)
    (hS : s.ServingMatches) (hL : s.LoansFollowCalls) (hRH : s.RepliesHeldIn own) :
    s'.ServingMatches ∧ s'.LoansFollowCalls ∧ s'.RepliesHeldIn own := by
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  have hd : ∀ x, ((s'.replyAt x).call == .delivered) = ((s.replyAt x).call == .delivered) :=
    fun x => by
      rcases (hr x).2.2 with h | ⟨h1, h2⟩
      · rw [h]
      · rw [h1, h2]; rfl
  have hsv := fun x => (hr x).1
  have hg := fun x => (hr x).2.1
  refine ⟨fun c hc => ⟨?_, fun h => ?_⟩, fun c hc => ?_, fun p hp e he => ?_⟩
  · rw [hsv, hsrv]; simp only [hd]; exact (hS c (hcap ▸ hc)).1
  · rw [hsrv, hsv]; exact (hS c (hcap ▸ hc)).2 (by simpa [h] using (hd c).symm)
  · rcases hl c with h | h
    · rw [h]; rfl
    · rw [h, hsrv]; simp only [hd]; exact hL c (hcap ▸ hc)
  · have : s'.replyHeldIn own p e = s.replyHeldIn own p e := by
      unfold State.replyHeldIn
      rw [hsrv, threadRef_of_table htab]
      simp only [hg, hd]
    rw [this]; exact hRH p (by rwa [hcaps] at hp) e (by rwa [hcaps] at he)

/-- A state with the capabilities of `s`, the same sources and bound
threads, whose every call is kept or ended, keeps `State.Acyclic`. -/
theorem acyclic_of_calls {s s' : State} (hcaps : s'.caps = s.caps)
    (hsrc : ∀ x, (s'.waitAt x).source = (s.waitAt x).source)
    (hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound)
    (hc : ∀ x, (s'.replyAt x).call = .none ∨ (s'.replyAt x).call = (s.replyAt x).call)
    (ha : s.Acyclic) : s'.Acyclic := by
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  refine IpcWalkLemmas.acyclic_mono (by simp [State.threadCapacity, htab]) (threadRef_of_table htab)
    (fun t => ?_) ha
  rcases hc t.slot.toNat with h | h
  · exact Or.inl (IpcWalkLemmas.walkStep_eq_none.2 fun _ => h)
  · right
    unfold State.walkStep State.edge? State.callEndpoint?
    rw [liveThread_of_table htab, h]
    simp only [hsrc, hbd]

/-- The thread capacity and the committed transfers read the capabilities alone. -/
theorem caps_keep {s s' : State} (hcaps : s'.caps = s.caps) (hO : s.HomesDistinct own) :
    s'.HomesDistinct own ∧ (s.TransfersCommitted → s'.TransfersCommitted) := by
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  refine ⟨?_, fun ht => by unfold State.TransfersCommitted; rw [hcaps]; exact ht⟩
  unfold State.HomesDistinct
  rw [show s'.threadCapacity = s.threadCapacity by
    simp [State.threadCapacity, htab]]
  exact hO

/-! ## The queue by position -/

/-- `Linked` by position: each thread of the list has the next one as
`next`. -/
theorem linked_iff {s : State} : ∀ {q : List Nat},
    Linked s q ↔ ∀ k x, q[k]? = some x → (s.waitAt x).next = q[k + 1]?
  | [] => by simp [Linked]
  | [c] => by
    simp only [Linked]
    refine ⟨fun h k x hk => ?_, fun h => h 0 c rfl⟩
    cases k <;> simp_all
  | c :: d :: q => by
    simp only [Linked, linked_iff (q := d :: q)]
    refine ⟨fun h k x hk => ?_, fun h => ⟨h 0 c rfl, fun k x hk => h (k + 1) x hk⟩⟩
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact h.1
    | succ k => exact h.2 k x hk

/-- `PrevLinked` by position: each thread of the list has the one before it
as `prev`, `p` for the first. -/
theorem prevLinked_iff {s : State} : ∀ {p : Option Nat} {q : List Nat},
    PrevLinked s p q ↔ ∀ k x, q[k]? = some x → (s.waitAt x).prev = if k = 0 then p else q[k - 1]?
  | p, [] => by simp [PrevLinked]
  | p, c :: q => by
    simp only [PrevLinked, prevLinked_iff (q := q)]
    refine ⟨fun h k x hk => ?_, fun h => ⟨by simpa using h 0 c rfl, fun k x hk => ?_⟩⟩
    · cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; simpa using h.1
      | succ k => rw [h.2 k x hk]; cases k <;> simp
    · rw [h (k + 1) x hk]; cases k <;> simp

/-- A queue whose endpoint keeps its first and last and whose threads keep
their waits and calls, while every queued call on the endpoint was one, is
still the list. -/
theorem queueOk_congr {s s' : State} {j : Nat} {q : List Nat} (h : QueueOk s j q)
    (hcap : s'.threadCapacity = s.threadCapacity)
    (hf : (s'.endpointAt j).first = (s.endpointAt j).first)
    (hl : (s'.endpointAt j).last = (s.endpointAt j).last)
    (hx : ∀ x ∈ q, s'.waitAt x = s.waitAt x ∧ (s'.replyAt x).call = (s.replyAt x).call)
    (hcov : ∀ x < s.threadCapacity, (s'.replyAt x).call = .queued → s'.waitsOn x j = true →
      (s.replyAt x).call = .queued ∧ s.waitsOn x j = true) : QueueOk s' j q := by
  refine ⟨h.nodup, hf.trans h.first, hl.trans h.last, linked_iff.2 fun k x hk => ?_,
    prevLinked_iff.2 fun k x hk => ?_, fun x hm => ?_, fun x hc hq hw => ?_⟩
  · rw [(hx x (List.mem_of_getElem? hk)).1]; exact linked_iff.1 h.linked k x hk
  · rw [(hx x (List.mem_of_getElem? hk)).1]; exact prevLinked_iff.1 h.prev k x hk
  · rw [State.waitsOn, (hx x hm).1, (hx x hm).2]; exact h.queued x hm
  · rw [hcap] at hc; obtain ⟨h1, h2⟩ := hcov x hc hq hw; exact h.covers x hc h1 h2

/-! ## The unlink of a thread from a queue -/

/-- `modifyWait` writes one wait alone. -/
@[simp] theorem modifyWait_frame (s : State) (j : Nat) (f : WaitRecord → WaitRecord) :
    (s.modifyWait j f).caps = s.caps ∧ (s.modifyWait j f).ledger = s.ledger ∧
      (s.modifyWait j f).dispatch = s.dispatch ∧ (s.modifyWait j f).endpoints = s.endpoints ∧
      (s.modifyWait j f).threads.length = s.threads.length := by
  simp [State.modifyWait]

/-- The thread slots after `modifyWait`. -/
@[simp] theorem modifyWait_threadAt (s : State) (j : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    ((s.modifyWait j f).threadAt x).reply = (s.threadAt x).reply ∧
      ((s.modifyWait j f).threadAt x).run = (s.threadAt x).run := by
  simp only [State.modifyWait, threadAt_modifyThread]
  split <;> simp_all

/-- The waits after `modifyWait`. -/
theorem waitAt_modifyWait (s : State) (j : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait j f).waitAt x =
      if x = j ∧ j < s.threads.length then f (s.waitAt j) else s.waitAt x := by
  simp only [State.modifyWait, State.waitAt, threadAt_modifyThread]
  split <;> simp_all

/-- The unlink writes the links of the waits and the first and last of an
endpoint alone. -/
theorem unlink_frame (s : State) (i c : Nat) :
    (s.unlinkQueue i c).caps = s.caps ∧ (s.unlinkQueue i c).ledger = s.ledger ∧
      (s.unlinkQueue i c).dispatch = s.dispatch ∧
      (s.unlinkQueue i c).threads.length = s.threads.length ∧
      (s.unlinkQueue i c).endpoints.length = s.endpoints.length ∧
      ∀ x, ((s.unlinkQueue i c).threadAt x).reply = (s.threadAt x).reply ∧
        ((s.unlinkQueue i c).threadAt x).run = (s.threadAt x).run := by
  unfold State.unlinkQueue
  dsimp only
  cases (s.waitAt c).prev <;> cases (s.waitAt c).next <;> simp [State.modifyEndpoint]

/-- The waits after the unlink of `c`: `c` without links, its neighbours
linked to each other. -/
theorem unlink_waitAt {s : State} (hw : s.WellFormed) (i : Nat) {c : Nat}
    (hc : c < s.threadCapacity) (x : Nat) :
    (s.unlinkQueue i c).waitAt x = if x = c then { s.waitAt c with prev := none, next := none }
      else { s.waitAt x with
        next := if (s.waitAt c).prev = some x then (s.waitAt c).next else (s.waitAt x).next,
        prev := if (s.waitAt c).next = some x then (s.waitAt c).prev else (s.waitAt x).prev } := by
  have hl := hw.2.2.1
  obtain ⟨-, -, hpv, hnv⟩ := shaped_reads hw c
  clear hw
  unfold State.unlinkQueue
  dsimp only
  cases hp : (s.waitAt c).prev <;> cases hn : (s.waitAt c).next <;>
    simp only [hp, hn, Option.all_some, Option.all_none, decide_eq_true_eq] at hpv hnv
  all_goals simp only [State.modifyEndpoint, waitAt_modifyWait, setEndpoint_waitAt,
    setEndpoint_threads, modifyWait_frame, hl, hc, hpv, hnv, and_true]
  all_goals by_cases hx : x = c
  all_goals simp only [hx, ↓reduceIte]
  all_goals (repeat' split) <;> simp_all

/-- The endpoints after the unlink of `c` from the queue of endpoint slot
`i`: the first and the last of `i` moved past `c` where `c` was one. -/
theorem unlink_endpointAt {s : State} {i : Nat} (hi : i < s.endpoints.length) (c j : Nat) :
    (s.unlinkQueue i c).endpointAt j = if j = i then { s.endpointAt i with
      first := if (s.waitAt c).prev = none then (s.waitAt c).next else (s.endpointAt i).first,
      last := if (s.waitAt c).next = none then (s.waitAt c).prev else (s.endpointAt i).last }
      else s.endpointAt j := by
  unfold State.unlinkQueue
  dsimp only
  cases (s.waitAt c).prev <;> cases (s.waitAt c).next <;> by_cases hj : j = i <;>
    simp [hj, State.modifyEndpoint, State.modifyWait, endpointAt_setEndpoint, hi]

/-- The neighbours of a thread of a queue are in the queue. -/
theorem unlink_neighbours {s : State} {i c x : Nat} {q : List Nat} (hq : QueueOk s i q)
    (hc : c ∈ q) (h : (s.waitAt c).prev = some x ∨ (s.waitAt c).next = some x) : x ∈ q := by
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hc
  rcases h with h | h
  · rw [prevLinked_iff.1 hq.prev m c hm] at h
    split at h
    · cases h
    · exact List.mem_of_getElem? h
  · rw [linked_iff.1 hq.linked m c hm] at h
    exact List.mem_of_getElem? h

/-- The queue of endpoint slot `i` without its thread `c`, after a state
that unlinks `c` and keeps or ends the calls (the end of a queued call, the
delivery of a queued call), is linked. -/
theorem unlink_queueOk {s s' : State} {i c : Nat} {q : List Nat} (hq : QueueOk s i q)
    (hc : c ∈ q) (hcap : s'.threadCapacity = s.threadCapacity)
    (hf : (s'.endpointAt i).first =
      if (s.waitAt c).prev = none then (s.waitAt c).next else (s.endpointAt i).first)
    (hl : (s'.endpointAt i).last =
      if (s.waitAt c).next = none then (s.waitAt c).prev else (s.endpointAt i).last)
    (hx : ∀ x, x ≠ c → s'.waitAt x = { s.waitAt x with
      next := if (s.waitAt c).prev = some x then (s.waitAt c).next else (s.waitAt x).next,
      prev := if (s.waitAt c).next = some x then (s.waitAt c).prev else (s.waitAt x).prev })
    (hr : ∀ x, x ≠ c → (s'.replyAt x).call = (s.replyAt x).call)
    (hcq : (s'.replyAt c).call ≠ .queued) : QueueOk s' i (q.erase c) := by
  have hm : q.idxOf c < q.length := List.idxOf_lt_length_of_mem hc
  have he : q.erase c = q.eraseIdx (q.idxOf c) := List.erase_eq_eraseIdx_of_idxOf rfl
  have hcm : q[q.idxOf c]? = some c := by simp [hm]
  generalize q.idxOf c = m at hm he hcm
  have hN : (s.waitAt c).next = q[m + 1]? := linked_iff.1 hq.linked m c hcm
  have hP : (s.waitAt c).prev = if m = 0 then none else q[m - 1]? :=
    prevLinked_iff.1 hq.prev m c hcm
  have hinj : ∀ a b x, q[a]? = some x → q[b]? = some x → a = b := fun a b x ha hb =>
    (hq.nodup.getElem?_inj (List.getElem?_eq_some_iff.1 ha).1).1 (ha.trans hb.symm)
  have hPx : ∀ a x, q[a]? = some x → ((s.waitAt c).prev = some x ↔ a + 1 = m) := fun a x ha => by
    rw [hP]; constructor
    · intro h; split at h
      · cases h
      · have := hinj _ _ _ h ha; omega
    · intro h; subst h; simpa using ha
  have hNx : ∀ a x, q[a]? = some x → ((s.waitAt c).next = some x ↔ a = m + 1) := fun a x ha => by
    rw [hN]; constructor
    · intro h; exact (hinj _ _ _ ha h)
    · intro h; subst h; exact ha
  have hxc : ∀ a x, q[a]? = some x → a ≠ m → x ≠ c := fun a x ha ham hxc =>
    ham (hinj _ _ _ ha (hxc ▸ hcm))
  have hlen : ∀ a, q[a]? = none ↔ q.length ≤ a := fun a => List.getElem?_eq_none_iff
  rw [he]
  refine ⟨hq.nodup.eraseIdx m, ?_, ?_, linked_iff.2 fun k x hk => ?_,
    prevLinked_iff.2 fun k x hk => ?_, fun x hx' => ?_, fun x hx' h1 h2 => ?_⟩
  · rw [hf, hP, hq.first, List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eraseIdx]
    by_cases h0 : m = 0
    · subst h0; simp [hN]
    · have : q[m - 1]? ≠ none := by rw [Ne, hlen]; omega
      simp [h0, this]
  · rw [hl, hN, hP, hq.last, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.length_eraseIdx, List.getElem?_eraseIdx]
    simp only [hm, ↓reduceIte]
    by_cases h1 : m + 1 < q.length
    · have : q[m + 1]? ≠ none := by rw [Ne, hlen]; omega
      simp only [this, ↓reduceIte, show ¬(q.length - 1 - 1 < m) by omega]
      congr 1; omega
    · have : q[m + 1]? = none := by rw [hlen]; omega
      simp only [this, ↓reduceIte]
      by_cases h0 : m = 0
      · simp only [h0, ↓reduceIte, Nat.not_lt_zero]; symm; rw [hlen]; omega
      · simp only [h0, ↓reduceIte, show q.length - 1 - 1 < m by omega]; congr 1; omega
  · rw [List.getElem?_eraseIdx] at hk ⊢
    split at hk
    · rename_i hkm
      rw [hx x (hxc k x hk (by omega))]
      simp only [hPx k x hk, linked_iff.1 hq.linked k x hk]
      by_cases h1 : k + 1 = m
      · simp [h1, hN]
      · simp [h1, show k + 1 < m by omega]
    · rename_i hkm
      rw [hx x (hxc _ x hk (by omega))]
      simp only [hPx _ x hk, linked_iff.1 hq.linked _ x hk, show ¬(k + 1 + 1 = m) by omega,
        show ¬(k + 1 < m) by omega, ↓reduceIte]
  · rw [List.getElem?_eraseIdx] at hk
    split at hk
    · rename_i hkm
      rw [hx x (hxc k x hk (by omega))]
      simp only [hNx k x hk, prevLinked_iff.1 hq.prev k x hk, show ¬(k = m + 1) by omega,
        ↓reduceIte, List.getElem?_eraseIdx, show k - 1 < m by omega]
    · rename_i hkm
      rw [hx x (hxc _ x hk (by omega))]
      simp only [hNx _ x hk, prevLinked_iff.1 hq.prev _ x hk, List.getElem?_eraseIdx]
      by_cases h1 : k = m
      · subst h1
        by_cases hk0 : k = 0
        · simp [hP, hk0]
        · simp [hP, hk0, Nat.sub_one_lt hk0]
      · simp [show ¬(k = m) from h1, show ¬(k - 1 < m) by omega, show k ≠ 0 by omega,
          show k - 1 + 1 = k by omega]
  · obtain ⟨hxm, hxq⟩ := hq.nodup.mem_erase_iff.1 (by rw [he]; exact hx')
    rw [State.waitsOn, hx x hxm, hr x hxm]
    exact hq.queued x hxq
  · have hxm : x ≠ c := fun h => hcq (h ▸ h1)
    rw [hr x hxm] at h1
    rw [State.waitsOn, hx x hxm] at h2
    rw [← he]
    exact List.mem_erase_of_ne hxm |>.2 (hq.covers x (hcap ▸ hx') h1 h2)

/-! ## The end of a queued call -/

/-- The end of a queued call: the unlink, the reply record cleared, then
`wakeTail`. -/
theorem endQueued_eq (s : State) (c : Nat) r p wake :
    s.endQueued c r p wake = wakeTail ((s.unlinkQueue (s.waitAt c).source.slot.toNat c).modifyReply c
      fun x => { x with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }) c r p wake :=
  rfl

/-- The reads of the state after the end of the queued call of `c`: the
unlink, `c`'s call ended and its wait completed. -/
theorem endQueued_views {s : State} {c : Nat} (hw : s.WellFormed) (hc : c < s.threadCapacity)
    r p wake :
    (s.endQueued c r p wake).caps = s.caps ∧ (s.endQueued c r p wake).ledger = s.ledger ∧
      (s.endQueued c r p wake).dispatch = s.dispatch ∧
      (s.endQueued c r p wake).threads.length = s.threads.length ∧
      (s.endQueued c r p wake).endpoints =
        (s.unlinkQueue (s.waitAt c).source.slot.toNat c).endpoints ∧
      (∀ x, (s.endQueued c r p wake).replyAt x = if x = c then
        { s.replyAt c with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }
        else s.replyAt x) ∧
      (∀ x, (s.endQueued c r p wake).waitAt x = if x = c then
        { s.waitAt c with kind := .none, pause := p, prev := none, next := none }
        else (s.unlinkQueue (s.waitAt c).source.slot.toNat c).waitAt x) ∧
      ∀ x, x ≠ c → ((s.endQueued c r p wake).threadAt x).run = (s.threadAt x).run := by
  have hl : c < s.threads.length := hw.2.2.1 ▸ hc
  have hu := unlink_waitAt hw (s.waitAt c).source.slot.toNat hc c
  obtain ⟨u1, u2, u3, u4, -, u6⟩ := unlink_frame s (s.waitAt c).source.slot.toNat c
  rw [endQueued_eq]
  generalize s.unlinkQueue (s.waitAt c).source.slot.toNat c = s1 at hu u1 u2 u3 u4 u6 ⊢
  obtain ⟨w1, w2, w3, w4, w5⟩ := wakeTail_frame (s1.modifyReply c fun x =>
    { x with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }) c r p wake
  have hr := wakeTail_reads (c := c) (s := s1.modifyReply c fun x =>
    { x with call := .none, badge := 0, words := ⟨0, 0⟩, transfer := none }) (by simp [u4, hl]) r p wake
  refine ⟨w1.trans (by simp [State.modifyReply, u1]), w2.trans (by simp [State.modifyReply, u2]),
    w3.trans (by simp [State.modifyReply, u3]), w5.trans (by simp [u4]),
    w4.trans (by simp [State.modifyReply]), fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [(hr x).1, replyAt_modifyReply]
    by_cases hx : x = c <;> simp [hx, u4, hl, State.replyAt, u6]
  · rw [(hr x).2.1]
    by_cases hx : x = c
    · subst hx; simp [hu]
    · simp [hx]
  · rw [(hr x).2.2 hx]; simp [u6]

/-- The end of the queued call of any thread slot `c`, with any results,
pause and wake, keeps the well-formed state, the invariants and the committed
transfers. -/
theorem endQueued_keepsFor {s : State} {c : Nat} (hw : s.WellFormed) (hh : HoldsFor own s)
    (hq : (s.replyAt c).call = .queued) r p wake :
    (s.endQueued c r p wake).WellFormed ∧ HoldsFor own (s.endQueued c r p wake) ∧
      (s.TransfersCommitted → (s.endQueued c r p wake).TransfersCommitted) := by
  obtain ⟨hR, hO, ⟨hQ, hQ2⟩, ⟨hRW, hRW2⟩, hC, hWB, hS, hL, hA, hRH⟩ := hh
  have hc : c < s.threadCapacity := lt_of_call hw (by rw [hq]; simp)
  have hi : (s.waitAt c).source.slot.toNat < s.table.capacity .endpoint := hQ2 c hc hq
  have hil : (s.waitAt c).source.slot.toNat < s.endpoints.length := hw.2.1 ▸ hi
  have hqi := queueOk_of_linked (hQ _ hi)
  have hcq : c ∈ s.queue (s.waitAt c).source.slot.toNat :=
    hqi.covers c hc hq (by simp [State.waitsOn])
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := endQueued_views hw hc r p wake
  have hu := unlink_waitAt hw (s.waitAt c).source.slot.toNat hc
  have hue := unlink_endpointAt hil c
  have hul := (unlink_frame s (s.waitAt c).source.slot.toNat c).2.2.2.2.1
  obtain ⟨-, -, hpc, hnc⟩ := shaped_reads hw c
  have hkc0 : (s.waitAt c).kind = .call := (hC c hc).1.1 (by rw [hq]; simp)
  generalize hi' : (s.waitAt c).source.slot.toNat = i at *
  generalize s.endQueued c r p wake = s' at *
  have htab : s'.table = s.table := by simp [State.table, e1]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  have hE : ∀ j, s'.endpointAt j = (s.unlinkQueue i c).endpointAt j := fun j => by
    simp only [State.endpointAt, e5]
  have hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound ∧
      (s'.endpointAt j).receiver = (s.endpointAt j).receiver := fun j => by
    rw [hE, hue]; by_cases hj : j = i <;> simp [hj]
  have hW : ∀ x, x ≠ c → s'.waitAt x = { s.waitAt x with
      next := if (s.waitAt c).prev = some x then (s.waitAt c).next else (s.waitAt x).next,
      prev := if (s.waitAt c).next = some x then (s.waitAt c).prev else (s.waitAt x).prev } :=
    fun x hx => by rw [e7, hu]; simp [hx]
  have hsrc : ∀ x, (s'.waitAt x).source = (s.waitAt x).source := fun x => by
    by_cases hx : x = c
    · subst hx; rw [e7]; simp
    · rw [hW x hx]
  have hRx : ∀ x, x ≠ c → s'.replyAt x = s.replyAt x := fun x hx => by rw [e6]; simp [hx]
  have hcall : ∀ x, (s'.replyAt x).call = .none ∨ (s'.replyAt x).call = (s.replyAt x).call :=
    fun x => by by_cases hx : x = c <;> simp [e6, hx]
  have hcc : (s'.replyAt c).call = .none := by simp [e6]
  have hkc : (s'.waitAt c).kind = .none := by simp [e7]
  have hwf : s'.WellFormed := by
    refine wf_of hw e1 (by rw [e5, hul]) e4 (by simp [e2]) (by rw [e3]; exact hw.2.2.2.2.2.2.2.2)
      (fun j => ?_) (fun x => ?_)
    · rw [hE, hue]
      split
      · have he := shaped_endpointAt hw i
        simp only [Endpoint.shaped, Bool.and_eq_true] at he ⊢
        refine ⟨⟨?_, ?_⟩, he.2⟩
        · split
          · exact hnc
          · exact he.1.1
        · split
          · exact hpc
          · exact he.1.2
      · exact shaped_endpointAt hw j
    · have hx' := shaped_reads hw x
      by_cases hx : x = c
      · rw [hx] at hx' ⊢; simpa [e6, e7] using ⟨hx'.1, hx'.2.1⟩
      · rw [hRx x hx, hW x hx]
        refine ⟨hx'.1, hx'.2.1, ?_, ?_⟩ <;> dsimp only <;> split
        · exact hpc
        · exact hx'.2.2.1
        · exact hnc
        · exact hx'.2.2.2
  refine ⟨hwf, ?_, (caps_keep e1 hO).2⟩
  have hsrv := serverOf_eq hsrc fun j => (hbd j).1
  obtain ⟨hS', hL', hRH'⟩ := calls_keep e1 hsrv (fun x => by
      by_cases hx : x = c
      · subst hx; simp [e6, hq]
      · simp [hRx x hx]) (fun x => Or.inr (by rw [e2])) hS hL hRH
  refine ⟨by rw [State.RootBooted, e2]; exact hR, (caps_keep e1 hO).1, ⟨fun j hj => ?_, ?_⟩,
    ⟨fun j hj => ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, hS', hL',
    acyclic_of_calls e1 hsrc (fun j => (hbd j).1) hcall hA, hRH'⟩
  · rw [htab] at hj
    by_cases hji : j = i
    · subst hji
      exact queueLinked_of_ok hwf (unlink_queueOk hqi hcq hcap (by rw [hE, hue]; simp)
        (by rw [hE, hue]; simp) hW (fun x hx => by rw [hRx x hx]) (by rw [hcc]; simp))
    · have hqj := queueOk_of_linked (hQ j hj)
      refine queueLinked_of_ok hwf (queueOk_congr hqj hcap (by rw [hE, hue]; simp [hji]) (by rw [hE, hue]; simp [hji])
        (fun x hx => ?_) (fun x hx h1 h2 => ?_))
      · have hxj := (hqj.queued x hx).2.2
        have hxc : x ≠ c := fun h => by
          rw [h] at hxj; simp [State.waitsOn, hi'] at hxj; exact hji hxj.symm
        have hnb : ∀ y, (s.waitAt c).prev = some y ∨ (s.waitAt c).next = some y → y ≠ x := by
          rintro y hy rfl
          have := (hqi.queued y (unlink_neighbours hqi hcq hy)).2.2
          simp [State.waitsOn] at this hxj; exact hji (hxj.symm.trans this)
        refine ⟨?_, by rw [hRx x hxc]⟩
        rw [hW x hxc]
        have h1 : (s.waitAt c).prev ≠ some x := fun h => hnb x (Or.inl h) rfl
        have h2 : (s.waitAt c).next ≠ some x := fun h => hnb x (Or.inr h) rfl
        simp [h1, h2]
      · have hxc : x ≠ c := by rintro rfl; rw [hcc] at h1; cases h1
        rw [hRx x hxc] at h1
        simp only [State.waitsOn, hsrc] at h2
        exact ⟨h1, h2⟩
  · intro x hx h1
    have hxc : x ≠ c := by rintro rfl; rw [hcc] at h1; cases h1
    rw [hRx x hxc] at h1
    rw [htab, hsrc]; exact hQ2 x (hcap ▸ hx) h1
  · rw [htab] at hj
    have hrw := hRW j hj
    simp only [receiverWaitsFor] at hrw ⊢
    rw [(hbd j).2]
    cases hrv : (s.endpointAt j).receiver with
    | none => rfl
    | some rv =>
      rw [hrv] at hrw
      have hji : j ≠ i := fun h => by
        have hf : (s.endpointAt i).first ≠ none := by
          rw [hqi.first]; intro h0; rw [List.head?_eq_none_iff] at h0; rw [h0] at hcq; cases hcq
        rw [h] at hrw; simp [Option.isNone_iff_eq_none, hf] at hrw
      have hrc : rv ≠ c := fun h => by rw [h] at hrw; simp [hkc0] at hrw
      rw [hE, hue]
      simp only [hji, ↓reduceIte, Option.all_some, State.waitsOn, hRx rv hrc, hW rv hrc]
      simpa [State.waitsOn] using hrw
  · intro x hx hk
    have hxc : x ≠ c := by rintro rfl; rw [hkc] at hk; cases hk
    rw [hW x hxc] at hk ⊢
    obtain ⟨h1, h2⟩ := hRW2 x (hcap ▸ hx) hk
    exact ⟨by rw [htab]; exact h1, by rw [(hbd _).2]; exact h2⟩
  · by_cases hxc : x = c
    · subst hxc; simp [hcc, hkc]
    · rw [hRx x hxc, hW x hxc]; exact hC x (hcap ▸ hx)
  · intro hk
    have hxc : x ≠ c := by rintro rfl; rw [hkc] at hk; simp at hk
    rw [hW x hxc] at hk
    rw [e8 x hxc]; exact hWB x (hcap ▸ hx) hk

end Krepi.Proofs.Ipc.EndQueuedLemmas
