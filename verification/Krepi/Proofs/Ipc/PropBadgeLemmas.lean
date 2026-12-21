module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EntryLemmas
public import Krepi.Proofs.Ipc.QueueLemmas
public import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# IPC: the calls that a receive takes

A call that blocks has a deadline that has not passed and a served endpoint
(`call_blocked`), and a receive that gives the results of a delivery takes
calls from the queue (`receive_taken`). While a receive ends the refused
calls at the head of the queue, the queue of the endpoint stays a suffix of
the queue it had (`Taken`, `taken_step`), so the call that it delivers is
one of that queue with the reply record that it had (`takeCall_badge`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.PropBadgeLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_throw_bind_ne exc_mapError_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.QueueLemmas

/-- A call that blocks its caller has a deadline that has not passed and a served endpoint. -/
theorem call_blocked {s s' : State} {p : Party} {hd : UInt64} {w : Words} {d : UInt64}
    {x : Option TransferArg} {sv : Bool} {now : UInt64}
    (h : s.call p hd w d x sv now = .ok (s', .blocked)) : passed d now = false ∧ sv = true := by
  unfold State.call at h
  obtain ⟨u, hu, h⟩ := exc_bind_ok.1 h
  obtain ⟨⟨f, src⟩, hl, h⟩ := exc_bind_ok.1 h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨u2, hc, h⟩ := exc_bind_ok.1 h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  split at h
  · simp only [exc_pure_ok, Prod.mk.injEq, reduceCtorEq, and_false] at h
  rename_i hp
  split at h
  · simp only [exc_pure_ok, Prod.mk.injEq, reduceCtorEq, and_false] at h
  rename_i hs
  exact ⟨by simpa using hp, by simpa using hs⟩

/-- A receive that gives the results of a delivery takes calls from the queue. -/
theorem receive_taken {s s' : State} {p : Party} {hd d rs ts : UInt64} {sv : Bool} {now : UInt64}
    {rh b th : UInt64} {w : Words}
    (h : s.receive p hd d rs ts sv now = .ok (s', .results (.received rh b w th))) :
    ∃ f, s.receiveChecks p hd rs ts = .ok f ∧ passed d now = false ∧ sv = true ∧
      s.takeCall p f d (rs, ts) now s.threadCapacity = .ok (s', .results (.received rh b w th)) := by
  unfold State.receive at h
  obtain ⟨f, hf, h⟩ := exc_bind_ok.1 h
  refine ⟨f, hf, ?_⟩
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  split at h
  · simp [exc_pure_ok, Results.status, Results.received] at h
  rename_i hp
  split at h
  · simp [exc_pure_ok, Results.status, Results.received] at h
  rename_i hs
  exact ⟨by simpa using hp, by simpa using hs, h⟩

theorem results_begin (s : State) (i : Nat) (k : WaitKind) (src : ObjectRef)
    (es : List EntryRef) (dl : UInt64) (d : Nat) :
    ((s.begin i k src es dl).threadAt d).results = (s.threadAt d).results :=
  PropStepLemmas.results_modifyThread_of s i (fun _ => by rfl) d

theorem results_enqueue (s : State) (i d : Nat) :
    ((s.enqueue i).threadAt d).results = (s.threadAt d).results :=
  PropStepLemmas.results_modifyThread_of s i (fun _ => by rfl) d

theorem results_complete_self (s : State) (i : Nat) (r : Results) (p : Option EntryRef)
    (hi : i < s.threads.length) : ((s.complete i (some r) p).threadAt i).results = some r := by
  simp [State.complete, threadAt_modifyThread, hi, Option.orElse]

/-- A delivery at once writes the receiver's results with the badge and the words. -/
theorem deliverAtOnce_results {s s' : State} {p : Party} {f : Found} {r : Nat} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {ret : CallReturn}
    (h : s.deliverAtOnce p f r w t d now = .ok (s', ret)) (hr : r < s.threads.length) :
    ∃ rh th, (s'.threadAt r).results = some (.received rh f.badge w th) := by
  obtain ⟨s1, res, h1, h2, -⟩ := EntryLemmas.deliverAtOnce_ok h
  obtain ⟨caps', rh, th, ks, l, -, -, rfl, rfl⟩ := EntryLemmas.deliver_ok h1
  refine ⟨rh, th, ?_⟩
  obtain ⟨s2, hs2, rfl⟩ := IpcLedgerLemmas.block_ok h2
  rw [PropStepLemmas.results_modifyThread_of _ _ (f := fun t => { t with run := .blocked })
    (fun _ => rfl)]
  rcases hs2 with ⟨-, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
    simp only [PropStepLemmas.mk_threadAt, results_begin, results_enqueue] <;>
    exact results_complete_self _ _ _ _ (by simp [State.modifyEndpoint, hr])

/-- A call that queues keeps the badge and the words in the caller's reply record. -/
theorem queueCall_reply {s s' : State} {p : Party} {f : Found} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {ret : CallReturn}
    (h : s.queueCall p f w t d now = .ok (s', ret)) (hc : p.thread.slot.toNat < s.threads.length) :
    (s'.replyAt p.thread.slot.toNat).call = .queued ∧ (s'.replyAt p.thread.slot.toNat).badge = f.badge ∧
      (s'.replyAt p.thread.slot.toNat).words = w := by
  obtain ⟨h, -⟩ := EntryLemmas.queueCall_ok h
  obtain ⟨s2, hs2, rfl⟩ := IpcLedgerLemmas.block_ok h
  rw [PropStepLemmas.replyAt_modifyThread_of _ _ (f := fun t => { t with run := .blocked })
    (fun _ => rfl)]
  rcases hs2 with ⟨-, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
  · simp only [PropStepLemmas.mk_replyAt, PropStepLemmas.replyAt_sourceReady,
      PropStepLemmas.replyAt_pushQueue, PropStepLemmas.replyAt_begin]
    simp [State.modifyReply, State.replyAt, threadAt_modifyThread, hc]

/-- The checks of a receive that pass find the capability of the endpoint. -/
theorem receiveChecks_lookup {s : State} {p : Party} {hd rs ts : UInt64} {f : Found}
    (h : s.receiveChecks p hd rs ts = .ok f) : s.caps.lookupFor p.process hd .receive = .ok f := by
  unfold State.receiveChecks at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨f', hf', h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at hf'
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
  obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok] at h; subst h; exact hf'

/-! ## The queue while a receive ends refused calls -/

/-- `t` is `s` after the end of the first calls of the queue of endpoint slot `i`: the
queue of `t` is the suffix `l` of that of `s`, linked, its calls with the reply
records and endpoints of `s`, and the other components of `s`. -/
structure Taken (s t : State) (i : Nat) (l : List Nat) : Prop where
  first : (t.endpointAt i).first = l.head?
  linked : Linked t l
  prev : PrevLinked t none l
  nodup : l.Nodup
  mem : ∀ c ∈ l, c ∈ s.queue i ∧ (s.replyAt c).call = .queued ∧ s.waitsOn c i = true ∧
    t.replyAt c = s.replyAt c ∧ (t.waitAt c).source = (s.waitAt c).source
  caps : t.caps = s.caps
  ledger : t.ledger = s.ledger
  dispatch : t.dispatch = s.dispatch
  threads : t.threads.length = s.threads.length

/-- On a state where the invariants hold, a receive starts from its whole queue. -/
theorem taken_init {s : State} {i : Nat} (hw : s.WellFormed) (hh : s.Holds) :
    Taken s s i (s.queue i) := by
  by_cases hi : i < s.table.capacity .endpoint
  · have hq := queueOk_of_linked (hh.2.2.1.1 i hi)
    exact ⟨hq.first, hq.linked, hq.prev, hq.nodup, fun c hc => ⟨hc, (hq.queued c hc).1,
      (hq.queued c hc).2.2, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · have he : s.endpointAt i = .cleared := endpointAt_of_le (by rw [hw.2.1]; omega)
    have hq : s.queue i = [] := by simp [State.queue, he, Endpoint.cleared, queueFrom_none]
    rw [hq]
    exact ⟨by simp [he, Endpoint.cleared], trivial, trivial, List.nodup_nil, by simp, rfl, rfl, rfl,
      rfl⟩

theorem linked_congr {s t : State} : ∀ {l : List Nat}, (∀ d ∈ l, (t.waitAt d).next = (s.waitAt d).next) →
    Linked s l → Linked t l
  | [], _, _ => trivial
  | [c], h, hl => by simp only [Linked] at hl ⊢; rw [h c (by simp), hl]
  | c :: d :: l, h, hl => ⟨by rw [h c (by simp)]; exact hl.1,
      linked_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl.2⟩

theorem prevLinked_congr {s t : State} : ∀ {l : List Nat} {o : Option Nat},
    (∀ d ∈ l, (t.waitAt d).prev = (s.waitAt d).prev) → PrevLinked s o l → PrevLinked t o l
  | [], _, _, _ => trivial
  | c :: l, _, h, hl => ⟨by rw [h c (by simp)]; exact hl.1,
      prevLinked_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl.2⟩

/-- The end of the first refused call keeps `Taken` for the rest of the queue. -/
theorem taken_step {s t : State} {i c : Nat} {l : List Nat} (h : Taken s t i (c :: l))
    (res : Option Results) : Taken s (t.endQueued c res none true) i l := by
  obtain ⟨hf, hl, ⟨hp, hpl⟩, hn, hm, hc, hld, hd, ht⟩ := h
  obtain ⟨-, hq, hwo, hr, hs⟩ := hm c (by simp)
  have hj : (t.waitAt c).source.slot.toNat = i := by rw [hs]; simpa [State.waitsOn] using hwo
  have hcl : (t.replyAt c).call ≠ .none := by rw [hr, hq]; simp
  have hlen : c < t.threads.length := PropStepLemmas.lt_length (Or.inl hcl)
  have hie : i < t.endpoints.length := Nat.lt_of_not_le fun hle => by
    rw [endpointAt_of_le hle] at hf; simp [Endpoint.cleared] at hf
  have hnext : (t.waitAt c).next = l.head? := by
    cases l with
    | nil => exact hl
    | cons d l => exact hl.1
  obtain ⟨hcn, hnd⟩ := List.nodup_cons.1 hn
  have hW : ∀ d, d ≠ c → ((t.endQueued c res none true).waitAt d).next = (t.waitAt d).next ∧
      ((t.endQueued c res none true).waitAt d).prev =
        if l.head? = some d then none else (t.waitAt d).prev := by
    intro d hdc
    unfold State.endQueued State.unlinkQueue
    simp only [hj, hp, hnext]
    cases hh : l.head? with
    | none => simp [State.enqueue, State.complete, State.modifyReply, State.modifyWait, State.waitAt,
        State.modifyEndpoint, threadAt_modifyThread, hdc]
    | some n =>
      by_cases hdn : d = n
      · subst hdn
        obtain ⟨-, hq', -, hr', -⟩ := hm d (List.mem_cons_of_mem _ (List.mem_of_mem_head? hh))
        have : d < t.threads.length := PropStepLemmas.lt_length (Or.inl (by rw [hr', hq']; simp))
        simp [State.enqueue, State.complete, State.modifyReply, State.modifyWait, State.waitAt,
          State.modifyEndpoint, threadAt_modifyThread, hdc, this]
      · simp [State.enqueue, State.complete, State.modifyReply, State.modifyWait, State.waitAt,
          State.modifyEndpoint, threadAt_modifyThread, hdc, hdn, Ne.symm hdn]
  have hE : ((t.endQueued c res none true).endpointAt i).first = l.head? := by
    unfold State.endQueued State.unlinkQueue
    simp only [hj, hp, hnext]
    cases l.head? <;> simp [State.enqueue, State.complete, State.modifyReply, State.modifyWait,
      State.modifyEndpoint, endpointAt_setEndpoint, hie]
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := PropStepLemmas.endQueued_frame t c res none true
  refine ⟨hE, linked_congr (fun d hd => (hW d (fun e => hcn (e ▸ hd))).1) (by
    cases l with
    | nil => trivial
    | cons d l => exact hl.2), ?_, hnd, fun d hd => ?_, f1.trans hc, f2.trans hld, f3.trans hd,
    f4.trans ht⟩
  · cases l with
    | nil => trivial
    | cons n l =>
      obtain ⟨-, hpl'⟩ := hpl
      refine ⟨by rw [(hW n (fun e => hcn (e ▸ List.mem_cons_self ..))).2]; simp,
        prevLinked_congr (fun d hd => ?_) hpl'⟩
      have hdn : d ≠ n := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hd)
      rw [(hW d (fun e => hcn (e ▸ List.mem_cons_of_mem _ hd))).2]
      simp [Ne.symm hdn]
  · have hdc : d ≠ c := fun e => hcn (e ▸ hd)
    obtain ⟨a, b, e, f, g⟩ := hm d (List.mem_cons_of_mem _ hd)
    exact ⟨a, b, e, (f6 d hdc).trans f,
      ((PropStepLemmas.endQueued_facts t c res none true hcl).2.1 d hdc).1.trans g⟩

theorem replyAt_of_threads {s t : State} (h : t.threads = s.threads) (d : Nat) :
    t.replyAt d = s.replyAt d := by
  simp only [State.replyAt, State.threadAt, h]

theorem words_ext {a b : Words} (h0 : a.w0 = b.w0) (h1 : a.w1 = b.w1) : a = b := by
  cases a; cases b; simp only at h0 h1; subst h0; subst h1; rfl

/-- The first of the queue of `t` heads `l`. -/
theorem taken_head {s t : State} {i c : Nat} {l : List Nat} (h : Taken s t i l)
    (hc : (t.endpointAt i).first = some c) : ∃ l', l = c :: l' := by
  cases l with
  | nil => simp [h.first] at hc
  | cons x l' => simp [h.first] at hc; exact ⟨l', by rw [hc]⟩

/-- A receive that delivers takes a call of the queue that it started from, serves it,
and gives the badge and the words of its reply record. -/
theorem takeCall_badge {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {slots : UInt64 × UInt64} {rh b th : UInt64} {w : Words}
    (hr : p.thread.slot.toNat < s.threads.length) (n : Nat) :
    ∀ (t : State) (l : List Nat), Taken s t f.object.slot.toNat l →
      t.takeCall p f d slots now n = .ok (s', .results (.received rh b w th)) →
      ∃ c, c ∈ s.queue f.object.slot.toNat ∧ (s.replyAt c).call = .queued ∧
        (s'.replyAt p.thread.slot.toNat).serving = some c ∧ (s.replyAt c).badge = b ∧
        (s.replyAt c).words = w := by
  induction n with
  | zero =>
    intro t l _ h
    rcases EntryLemmas.takeCall_ok h with ⟨-, h⟩ | ⟨m, c, hm, -⟩
    · cases (EntryLemmas.blockReceive_ok h).2
    · cases hm
  | succ m ih =>
    intro t l ht h
    rcases EntryLemmas.takeCall_ok h with ⟨-, h⟩ | ⟨m', c, hm, hc, ⟨-, h⟩ | ⟨e, -, h⟩⟩
    · cases (EntryLemmas.blockReceive_ok h).2
    · obtain ⟨l', rfl⟩ := taken_head ht hc
      obtain ⟨hq, hcall, -, hrep, -⟩ := ht.mem c (by simp)
      obtain ⟨s1, res, h1, h2, h3⟩ := EntryLemmas.deliverQueued_ok h
      obtain ⟨caps', rh', th', ks, l1, -, -, rfl, rfl⟩ := EntryLemmas.deliver_ok h1
      simp only [ReceiveReturn.results.injEq, Results.received, Results.mk.injEq] at h3
      obtain ⟨-, -, hth, -⟩ := IpcLedgerLemmas.requeue_frame h2
      have hu := (PropStepLemmas.unlinkQueue_frame t f.object.slot.toNat c).2.2.2.1
      refine ⟨c, hq, hcall, ?_, by rw [← hrep]; exact h3.2.2.1.symm, ?_⟩
      · rw [replyAt_of_threads hth]
        simp [State.deliverWait, PropStepLemmas.replyAt_modifyReply, hu, ht.threads, hr]
      · rw [← hrep]; exact (words_ext h3.2.2.2.1 h3.2.2.2.2.1).symm
    · obtain ⟨l', rfl⟩ := taken_head ht hc
      cases hm
      exact ih _ l' (taken_step ht _) h

end Krepi.Proofs.Ipc.PropBadgeLemmas
