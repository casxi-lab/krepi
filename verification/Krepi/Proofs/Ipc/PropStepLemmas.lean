module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.EntryLemmas
public import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas

/-!
# IPC: what the ends of a wait change, for the properties

The fields that the three ends of a wait (`endReceive`, `endQueued`,
`endDelivered`) and the writes after a reply (`replyTail`) change on the
thread slots: the thread that ends has no call and no wait, a delivered call
has its generation raised, and every other thread keeps its endpoint, the
kind of its wait and the state of its call (`Kept`). From these: the count
of the waits on an endpoint falls (`measure_lt`), and the walk is bounded
(`walkPath_length`, `flatMap_length`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.PropStepLemmas

open Krepi.Spec.Ipc
open Krepi.SpecProperties.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas

/-- The thread `d` keeps the endpoint and the kind of its wait and the state of its call. -/
def Kept (s s' : State) (d : Nat) : Prop :=
  (s'.waitAt d).source = (s.waitAt d).source ∧ (s'.waitAt d).kind = (s.waitAt d).kind ∧
    (s'.replyAt d).call = (s.replyAt d).call

theorem Kept.refl (s : State) (d : Nat) : Kept s s d := ⟨rfl, rfl, rfl⟩

theorem Kept.trans {s t u : State} {d : Nat} (h : Kept s t d) (h' : Kept t u d) : Kept s u d :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- A relation between the slots after and before a change of one thread slot. -/
theorem modifyThread_at (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) (d : Nat)
    (P : ThreadSlot → ThreadSlot → Prop) (hf : ∀ t, P (f t) t) (hr : ∀ t, P t t) :
    P ((s.modifyThread i f).threadAt d) (s.threadAt d) := by
  rw [threadAt_modifyThread]; split
  · rename_i h; obtain ⟨rfl, -⟩ := h; exact hf _
  · exact hr _

@[simp] theorem mk_threadAt (s : State) (a : Krepi.Spec.Capabilities.State)
    (b : Krepi.Spec.BudgetLedger.Composed) (c : List Endpoint) (e : Option Dispatch) :
    (State.mk a b c s.threads e).threadAt = s.threadAt := rfl

@[simp] theorem mk_replyAt (s : State) (a : Krepi.Spec.Capabilities.State)
    (b : Krepi.Spec.BudgetLedger.Composed) (c : List Endpoint) (e : Option Dispatch) :
    (State.mk a b c s.threads e).replyAt = s.replyAt := rfl

@[simp] theorem replyAt_modifyWait (s : State) (i : Nat) (g : WaitRecord → WaitRecord) (d : Nat) :
    (s.modifyWait i g).replyAt d = s.replyAt d :=
  modifyThread_at s i _ d (fun a b => a.reply = b.reply) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem waitAt_modifyReply (s : State) (i : Nat) (g : ReplyRecord → ReplyRecord) (d : Nat) :
    (s.modifyReply i g).waitAt d = s.waitAt d :=
  modifyThread_at s i _ d (fun a b => a.wait = b.wait) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem replyAt_complete (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef)
    (d : Nat) : (s.complete i r p).replyAt d = s.replyAt d :=
  modifyThread_at s i _ d (fun a b => a.reply = b.reply) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem replyAt_enqueue (s : State) (i d : Nat) : (s.enqueue i).replyAt d = s.replyAt d :=
  modifyThread_at s i _ d (fun a b => a.reply = b.reply) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem waitAt_enqueue (s : State) (i d : Nat) : (s.enqueue i).waitAt d = s.waitAt d :=
  modifyThread_at s i _ d (fun a b => a.wait = b.wait) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem replyAt_begin (s : State) i k src es dl (d : Nat) :
    (s.begin i k src es dl).replyAt d = s.replyAt d := replyAt_modifyWait ..

@[simp] theorem modifyReply_length (s : State) (i : Nat) (g : ReplyRecord → ReplyRecord) :
    (s.modifyReply i g).threads.length = s.threads.length := List.length_set ..

@[simp] theorem complete_length (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) :
    (s.complete i r p).threads.length = s.threads.length := List.length_set ..

theorem replyAt_modifyReply (s : State) (i : Nat) (g : ReplyRecord → ReplyRecord) (d : Nat) :
    (s.modifyReply i g).replyAt d =
      if d = i ∧ i < s.threads.length then g (s.replyAt i) else s.replyAt d := by
  simp only [State.modifyReply, State.replyAt, threadAt_modifyThread]; split <;> rfl

theorem waitAt_complete (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) (d : Nat) :
    (s.complete i r p).waitAt d = if d = i ∧ i < s.threads.length then
      { s.waitAt i with kind := .none, pause := p, prev := none, next := none } else s.waitAt d := by
  simp only [State.complete, State.waitAt, threadAt_modifyThread]; split <;> rfl

theorem source_modifyWait (s : State) (j : Nat) (g : WaitRecord → WaitRecord) (d : Nat)
    (hg : ∀ w, (g w).source = w.source) : ((s.modifyWait j g).waitAt d).source = (s.waitAt d).source :=
  modifyThread_at s j _ d (fun a b => a.wait.source = b.wait.source) (fun t => hg t.wait) fun _ => rfl

theorem kind_modifyWait (s : State) (j : Nat) (g : WaitRecord → WaitRecord) (d : Nat)
    (hg : ∀ w, (g w).kind = w.kind) : ((s.modifyWait j g).waitAt d).kind = (s.waitAt d).kind :=
  modifyThread_at s j _ d (fun a b => a.wait.kind = b.wait.kind) (fun t => hg t.wait) fun _ => rfl

theorem call_modifyReply (s : State) (j : Nat) (g : ReplyRecord → ReplyRecord) (d : Nat)
    (hg : ∀ x, (g x).call = x.call) : ((s.modifyReply j g).replyAt d).call = (s.replyAt d).call :=
  modifyThread_at s j _ d (fun a b => a.reply.call = b.reply.call) (fun t => hg t.reply) fun _ => rfl

theorem replyAt_modifyReply_ne (s : State) (j : Nat) (g : ReplyRecord → ReplyRecord) {d : Nat}
    (hd : d ≠ j) : (s.modifyReply j g).replyAt d = s.replyAt d := by
  rw [replyAt_modifyReply]; simp [hd]

theorem waitAt_complete_ne (s : State) (j : Nat) (r : Option Results) (p : Option EntryRef) {d : Nat}
    (hd : d ≠ j) : (s.complete j r p).waitAt d = s.waitAt d := by
  rw [waitAt_complete]; simp [hd]

theorem call_serving (x : ReplyRecord) (c : Nat) :
    (if x.serving == some c then { x with serving := none } else x).call = x.call := by
  split <;> rfl

/-- A thread slot with a call or a wait lies within the list. -/
theorem lt_length {s : State} {c : Nat} (h : (s.replyAt c).call ≠ .none ∨ (s.waitAt c).kind ≠ .none) :
    c < s.threads.length := by
  refine Nat.lt_of_not_le fun hl => ?_
  simp [State.replyAt, State.waitAt, threadAt_of_le hl, ThreadSlot.fresh, ReplyRecord.fresh,
    WaitRecord.fresh] at h

/-- The unlink of a queue writes only links: the other components, the lengths and the
reply records stay. -/
theorem unlinkQueue_frame (s : State) (i c : Nat) :
    (s.unlinkQueue i c).caps = s.caps ∧ (s.unlinkQueue i c).ledger = s.ledger ∧
      (s.unlinkQueue i c).dispatch = s.dispatch ∧
      (s.unlinkQueue i c).threads.length = s.threads.length ∧
      (s.unlinkQueue i c).endpoints.length = s.endpoints.length ∧
      ∀ d, (s.unlinkQueue i c).replyAt d = s.replyAt d := by
  unfold State.unlinkQueue
  cases hp : (s.waitAt c).prev <;> cases hn : (s.waitAt c).next <;> simp only [hp, hn] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun d => by
      simp only [replyAt_modifyWait, State.modifyEndpoint, setEndpoint_replyAt]⟩ <;>
    simp [State.modifyWait, State.modifyEndpoint]

/-- The unlink of a queue keeps the three fields of every thread. -/
theorem unlinkQueue_kept (s : State) (i c d : Nat) : Kept s (s.unlinkQueue i c) d := by
  unfold State.unlinkQueue Kept
  cases hp : (s.waitAt c).prev <;> cases hn : (s.waitAt c).next <;>
    simp only [hp, hn, source_modifyWait, kind_modifyWait, implies_true,
      replyAt_modifyWait, State.modifyEndpoint, setEndpoint_waitAt, setEndpoint_replyAt, and_self]

/-- The end of a queued call writes no reply record but its own and keeps the other
components. -/
theorem endQueued_frame (s : State) (c : Nat) (res : Option Results) (p : Option EntryRef)
    (wake : Bool) :
    (s.endQueued c res p wake).caps = s.caps ∧ (s.endQueued c res p wake).ledger = s.ledger ∧
      (s.endQueued c res p wake).dispatch = s.dispatch ∧
      (s.endQueued c res p wake).threads.length = s.threads.length ∧
      (s.endQueued c res p wake).endpoints.length = s.endpoints.length ∧
      ∀ d, d ≠ c → (s.endQueued c res p wake).replyAt d = s.replyAt d := by
  obtain ⟨a, b, e, f, g, k⟩ := unlinkQueue_frame s (s.waitAt c).source.slot.toNat c
  have hr : ∀ d, d ≠ c → (s.endQueued c res p wake).replyAt d = s.replyAt d := fun d hd => by
    unfold State.endQueued
    split <;> simp only [replyAt_enqueue, replyAt_complete, replyAt_modifyReply_ne _ _ _ hd, k]
  refine ⟨?_, ?_, ?_, ?_, ?_, hr⟩ <;> unfold State.endQueued <;> split <;>
    simp only [State.enqueue, State.complete, State.modifyReply, modifyThread_caps,
      modifyThread_ledger, modifyThread_dispatch, modifyThread_length, modifyThread_endpoints,
      a, b, e, f, g]

/-- What the end of a receive changes. -/
theorem endReceive_facts (s : State) (r : Nat) (res : Option Results) (p : Option EntryRef)
    (wake : Bool) (hr : (s.waitAt r).kind ≠ .none) :
    (s.endReceive r res p wake).threadCapacity = s.threadCapacity ∧
      (∀ d, d ≠ r → Kept s (s.endReceive r res p wake) d) ∧
      ((s.endReceive r res p wake).replyAt r).call = (s.replyAt r).call ∧
      ((s.endReceive r res p wake).waitAt r).kind = .none := by
  have hl := lt_length (Or.inr hr)
  refine ⟨by unfold State.endReceive; split <;> rfl, fun d hd => ?_, ?_⟩
  · unfold State.endReceive Kept
    split <;> simp only [waitAt_enqueue, replyAt_enqueue, waitAt_complete_ne _ _ _ _ hd,
      replyAt_complete, waitAt_modifyReply, replyAt_modifyReply_ne _ _ _ hd, State.modifyEndpoint,
      setEndpoint_waitAt, setEndpoint_replyAt, and_self]
  · unfold State.endReceive
    split <;> simp [replyAt_modifyReply, waitAt_complete, State.modifyEndpoint, hl]

/-- What the end of a queued call changes. -/
theorem endQueued_facts (s : State) (c : Nat) (res : Option Results) (p : Option EntryRef)
    (wake : Bool) (hc : (s.replyAt c).call ≠ .none) :
    (s.endQueued c res p wake).threadCapacity = s.threadCapacity ∧
      (∀ d, d ≠ c → Kept s (s.endQueued c res p wake) d) ∧
      ((s.endQueued c res p wake).replyAt c).call = .none ∧
      ((s.endQueued c res p wake).waitAt c).kind = .none := by
  obtain ⟨-, -, -, hu, -, -⟩ := unlinkQueue_frame s (s.waitAt c).source.slot.toNat c
  have hl : c < (s.unlinkQueue (s.waitAt c).source.slot.toNat c).threads.length :=
    hu ▸ lt_length (Or.inl hc)
  refine ⟨by simp [State.threadCapacity, State.table, (endQueued_frame s c res p wake).1],
    fun d hd => Kept.trans (unlinkQueue_kept s (s.waitAt c).source.slot.toNat c d) ?_, ?_⟩
  · unfold State.endQueued Kept
    split <;> simp only [waitAt_enqueue, replyAt_enqueue, waitAt_complete_ne _ _ _ _ hd,
      replyAt_complete, waitAt_modifyReply, replyAt_modifyReply_ne _ _ _ hd, and_self]
  · unfold State.endQueued
    split <;> simp [replyAt_modifyReply, waitAt_complete, hl]

/-- What the writes after the withdrawal of an end of a delivered call change. -/
theorem endTail_facts (s : State) (c v : Nat) (r : Option Results) (p : Option EntryRef)
    (wake : Bool) (hl : c < s.threads.length) :
    (EntryLemmas.endTail s c v r p wake).threadCapacity = s.threadCapacity ∧
      (∀ d, d ≠ c → Kept s (EntryLemmas.endTail s c v r p wake) d) ∧
      ((EntryLemmas.endTail s c v r p wake).replyAt c).call = .none ∧
      ((EntryLemmas.endTail s c v r p wake).waitAt c).kind = .none ∧
      ((EntryLemmas.endTail s c v r p wake).replyAt c).generation = (s.replyAt c).generation + 1 := by
  refine ⟨by unfold EntryLemmas.endTail; split <;> rfl, fun d hd => ?_, ?_⟩
  · unfold EntryLemmas.endTail Kept
    split <;> simp only [waitAt_enqueue, replyAt_enqueue, waitAt_complete_ne _ _ _ _ hd,
      replyAt_complete, waitAt_modifyReply, call_modifyReply _ _ _ _ (fun x => call_serving x c),
      replyAt_modifyReply_ne _ _ _ hd, and_self]
  · unfold EntryLemmas.endTail
    by_cases hv : c = v
    · subst hv
      split <;> simp only [replyAt_enqueue, waitAt_enqueue, replyAt_complete, waitAt_complete,
        replyAt_modifyReply, waitAt_modifyReply, modifyReply_length, hl, and_self, ite_true,
        true_and] <;>
        constructor <;> split <;> rfl
    · split <;> simp [replyAt_modifyReply, waitAt_complete, hl, hv]

/-- What the end of a delivered call changes. -/
theorem endDelivered_facts {s s' : State} {c : Nat} {r : Option Results} {p : Option EntryRef}
    {wake : Bool} {now : UInt64} (h : s.endDelivered c r p wake now = .ok s')
    (hc : (s.replyAt c).call ≠ .none) :
    s'.threadCapacity = s.threadCapacity ∧ (∀ d, d ≠ c → Kept s s' d) ∧ (s'.replyAt c).call = .none ∧
      (s'.waitAt c).kind = .none ∧ (s'.replyAt c).generation = (s.replyAt c).generation + 1 := by
  obtain ⟨s1, h1, rfl⟩ := EntryLemmas.endDelivered_ok h
  obtain ⟨hcaps, -, hth, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  have e1 : s1.threadAt = s.threadAt := by funext j; simp [State.threadAt, hth]
  have hl : c < s1.threads.length := hth ▸ lt_length (Or.inl hc)
  obtain ⟨a, b, c', d', e'⟩ := endTail_facts s1 c (s.serverOf c) r p wake hl
  have hk : ∀ d, Kept s s1 d := fun d => by simp [Kept, State.waitAt, State.replyAt, e1]
  refine ⟨a.trans (by simp [State.threadCapacity, State.table, hcaps]), fun d hd =>
    (hk d).trans (b d hd), c', d', ?_⟩
  rw [e']; simp [State.replyAt, e1]

/-- What the writes of a reply after the withdrawal change on the caller. -/
theorem replyTail_facts (s : State) (c r : Nat) (w : Words) (hl : c < s.threads.length) :
    ((EntryLemmas.replyTail s c r w).replyAt c).call = .none ∧
      ((EntryLemmas.replyTail s c r w).replyAt c).generation = (s.replyAt c).generation + 1 := by
  unfold EntryLemmas.replyTail
  by_cases hv : c = r
  · subst hv; simp [replyAt_modifyReply, hl]
  · simp [replyAt_modifyReply, hl, hv]

/-- A change of a thread slot that keeps its reply record keeps every reply record. -/
theorem replyAt_modifyThread_of (s : State) (i : Nat) {f : ThreadSlot → ThreadSlot}
    (hf : ∀ t, (f t).reply = t.reply) (d : Nat) : (s.modifyThread i f).replyAt d = s.replyAt d :=
  modifyThread_at s i f d (fun a b => a.reply = b.reply) hf fun _ => rfl

/-- A change of a thread slot that keeps its results keeps every result. -/
theorem results_modifyThread_of (s : State) (i : Nat) {f : ThreadSlot → ThreadSlot}
    (hf : ∀ t, (f t).results = t.results) (d : Nat) :
    ((s.modifyThread i f).threadAt d).results = (s.threadAt d).results :=
  modifyThread_at s i f d (fun a b => a.results = b.results) hf fun _ => rfl

@[simp] theorem replyAt_pushQueue (s : State) (i c d : Nat) :
    (s.pushQueue i c).replyAt d = s.replyAt d := by
  unfold State.pushQueue
  cases hl : (s.endpointAt i).last <;> simp only [hl, setEndpoint_replyAt, replyAt_modifyWait]

@[simp] theorem replyAt_sourceReady (s : State) (ep : ObjectRef) (b d : Nat) :
    (s.sourceReady ep b).replyAt d = s.replyAt d := by
  unfold State.sourceReady; split
  · split
    · simp only [replyAt_enqueue, replyAt_modifyWait]
    · rfl
  · rfl

/-- An endpoint reference that resolves names its slot. -/
theorem resolveEndpoint_slot {s : State} {r : ObjectRef} {i : Nat} (h : s.resolveEndpoint r = .ok i) :
    i = r.slot.toNat := by
  unfold State.resolveEndpoint at h; split at h <;> simp_all

/-- The call that a bound thread serves is delivered. -/
theorem servedCall_some {s : State} {ep : ObjectRef} {i c : Nat} (h : s.servedCall? ep i = some c) :
    (s.replyAt c).call = .delivered := by
  simp only [State.servedCall?] at h
  split at h
  · split at h
    · rename_i hb; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.2
    · cases h
  · cases h

/-! ## The count of the waits on an endpoint -/

/-- A filter that loses `x` and gains nothing is shorter. -/
theorem filter_length_lt {l : List Nat} {p q : Nat → Bool} {x : Nat} (hx : x ∈ l)
    (hq : ∀ d ∈ l, q d = true → p d = true) (hp : p x = true) (hn : q x = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    have hq' : ∀ d ∈ l, q d = true → p d = true := fun d hd => hq d (List.mem_cons_of_mem _ hd)
    have hm : (l.filter q).length ≤ (l.filter p).length := by
      simpa [List.countP_eq_length_filter] using List.countP_mono_left hq'
    rw [List.filter_cons, List.filter_cons]
    by_cases hyx : y = x
    · subst hyx; simp only [hn, hp]; simp; omega
    · have := ih ((List.mem_cons.1 hx).resolve_left (Ne.symm hyx)) hq'
      have hy := hq y (List.mem_cons_self ..)
      cases hqy : q y <;> cases hpy : p y
      · simp_all
      · simp_all; omega
      · simp_all
      · simp_all

/-- The end of the wait of `x` on endpoint slot `i` lowers the count of the waits on it. -/
theorem measure_lt {s s' : State} {i x : Nat} (hcap : s'.threadCapacity = s.threadCapacity)
    (hx : x < s.threadCapacity) (hk : ∀ d, d ≠ x → Kept s s' d)
    (hin : (s.waitAt x).source.slot.toNat = i)
    (hw : (s.replyAt x).call ≠ .none ∨ (s.waitAt x).kind = .receive)
    (hout : (s'.replyAt x).call = .none ∧ (s'.waitAt x).kind = .none) :
    drainMeasure s' i < drainMeasure s i := by
  unfold drainMeasure
  rw [hcap]
  refine filter_length_lt (List.mem_range.2 hx) (fun d _ hd => ?_) ?_ ?_
  · by_cases hdx : d = x
    · subst hdx; simp [hout] at hd
    · obtain ⟨h1, h2, h3⟩ := hk d hdx
      rwa [h1, h2, h3] at hd
  · rcases hw with hw | hw <;> simp [hin, hw]
  · simp [hout]

/-- The count of the waits on an endpoint is at most the thread capacity. -/
theorem measure_le (s : State) (i : Nat) : drainMeasure s i ≤ s.threadCapacity :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

/-! ## The walk -/

/-- The walk within `n` steps visits at most `n + 1` threads. -/
theorem walkPath_length (s : State) : ∀ (n : Nat) (t : ObjectRef), (s.walkPath n t).length ≤ n + 1
  | 0, _ => by simp [State.walkPath]
  | n + 1, t => by
    simp only [State.walkPath, List.length_cons]
    split
    · simp
    · rename_i t' _; have := walkPath_length s n t'; omega

/-- A list of lists of at most two items each holds at most twice as many items. -/
theorem flatMap_length {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length ≤ 2) :
    ∀ l : List α, (l.flatMap f).length ≤ 2 * l.length
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := flatMap_length f hf l; have := hf a; omega

end Krepi.Proofs.Ipc.PropStepLemmas
