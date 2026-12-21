module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: lemmas about the slots of the state

Lemmas about the state of the specification of the `ipc` component, for
general states, that the proofs of the boot, of the write entries and of the
properties share:

- results: `ipc_map_ok` takes apart a `map` of `Except` that succeeds; the
  other results are taken apart with `exc_bind_ok`, `exc_pure_ok`,
  `exc_mapError_ok` and `exc_throw_bind_ne` of the budget-ledger proofs;
- lists: `getD_set`, the entry of a list after `set`, and `getD_replicate`;
- the fields that each update of a slot keeps (`simp` lemmas
  `setEndpoint_caps`, ..., `modifyThread_dispatch`), the endpoint slot after
  `setEndpoint` and `modifyEndpoint` (`endpointAt_setEndpoint`), the thread
  slot after `modifyThread`, `modifyReply` and `modifyWait`
  (`threadAt_modifyThread`) and the lengths;
- the reads of the object table: `ownerOf`, `threadRef` and `liveThread`
  read the table alone (`*_of_table`), and a thread reference that
  resolves names a slot below the capacity (`resolveThread_ok`,
  `liveThread_iff`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcStateLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## Results and lists -/

/-- A `map` succeeds exactly when its argument succeeds. -/
theorem ipc_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]

/-- The entry of a list after `set`. -/
theorem getD_set {α : Type} (l : List α) (i j : Nat) (a d : α) :
    (l.set i a).getD j d = if j = i ∧ i < l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h, Ne.symm h]

/-- Every entry of a list of copies. -/
theorem getD_replicate {α : Type} (n j : Nat) (a : α) : (List.replicate n a).getD j a = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-! ## Updates of a slot -/

@[simp] theorem setEndpoint_caps (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).caps = s.caps := rfl
@[simp] theorem setEndpoint_ledger (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).ledger = s.ledger := rfl
@[simp] theorem setEndpoint_threads (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).threads = s.threads := rfl
@[simp] theorem setEndpoint_dispatch (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).dispatch = s.dispatch := rfl
@[simp] theorem setEndpoint_length (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).endpoints.length = s.endpoints.length := List.length_set ..
@[simp] theorem setEndpoint_threadAt (s : State) (i : Nat) (e : Endpoint) (j : Nat) :
    (s.setEndpoint i e).threadAt j = s.threadAt j := rfl
@[simp] theorem setEndpoint_replyAt (s : State) (i : Nat) (e : Endpoint) (j : Nat) :
    (s.setEndpoint i e).replyAt j = s.replyAt j := rfl
@[simp] theorem setEndpoint_waitAt (s : State) (i : Nat) (e : Endpoint) (j : Nat) :
    (s.setEndpoint i e).waitAt j = s.waitAt j := rfl
@[simp] theorem setEndpoint_table (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).table = s.table := rfl
@[simp] theorem setEndpoint_threadCapacity (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).threadCapacity = s.threadCapacity := rfl
@[simp] theorem setEndpoint_threadRef (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).threadRef = s.threadRef := rfl
@[simp] theorem setEndpoint_ownerOf (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).ownerOf = s.ownerOf := rfl
@[simp] theorem setEndpoint_liveThread (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).liveThread = s.liveThread := rfl
@[simp] theorem modifyThread_threadRef (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).threadRef = s.threadRef := rfl
@[simp] theorem modifyThread_ownerOf (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).ownerOf = s.ownerOf := rfl
@[simp] theorem modifyThread_liveThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).liveThread = s.liveThread := rfl
@[simp] theorem modifyThread_table (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).table = s.table := rfl
@[simp] theorem modifyThread_threadCapacity (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).threadCapacity = s.threadCapacity := rfl
@[simp] theorem modifyThread_endpointAt (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot)
    (j : Nat) : (s.modifyThread i f).endpointAt j = s.endpointAt j := rfl
@[simp] theorem modifyThread_caps (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).caps = s.caps := rfl
@[simp] theorem modifyThread_ledger (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).ledger = s.ledger := rfl
@[simp] theorem modifyThread_endpoints (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).endpoints = s.endpoints := rfl
@[simp] theorem modifyThread_dispatch (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).dispatch = s.dispatch := rfl
@[simp] theorem modifyThread_length (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).threads.length = s.threads.length := List.length_set ..

/-- The endpoint slots after `setEndpoint`. -/
theorem endpointAt_setEndpoint (s : State) (i : Nat) (e : Endpoint) (j : Nat) :
    (s.setEndpoint i e).endpointAt j =
      if j = i ∧ i < s.endpoints.length then e else s.endpointAt j :=
  getD_set _ _ _ _ _

/-- The endpoint slot that `setEndpoint` writes, within the slots. -/
theorem endpointAt_setEndpoint_self {s : State} {i : Nat} (e : Endpoint)
    (h : i < s.endpoints.length) : (s.setEndpoint i e).endpointAt i = e := by
  simp [endpointAt_setEndpoint, h]

/-- The endpoint slots that `setEndpoint` does not write. -/
theorem endpointAt_setEndpoint_ne (s : State) {i j : Nat} (e : Endpoint) (h : j ≠ i) :
    (s.setEndpoint i e).endpointAt j = s.endpointAt j := by
  simp [endpointAt_setEndpoint, h]

/-- The thread slots after `modifyThread`. -/
theorem threadAt_modifyThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) (j : Nat) :
    (s.modifyThread i f).threadAt j =
      if j = i ∧ i < s.threads.length then f (s.threadAt i) else s.threadAt j :=
  getD_set _ _ _ _ _

/-- The thread slot that `modifyThread` writes, within the slots. -/
theorem threadAt_modifyThread_self {s : State} {i : Nat} (f : ThreadSlot → ThreadSlot)
    (h : i < s.threads.length) : (s.modifyThread i f).threadAt i = f (s.threadAt i) := by
  simp [threadAt_modifyThread, h]

/-- The thread slots that `modifyThread` does not write. -/
theorem threadAt_modifyThread_ne (s : State) {i j : Nat} (f : ThreadSlot → ThreadSlot)
    (h : j ≠ i) : (s.modifyThread i f).threadAt j = s.threadAt j := by
  simp [threadAt_modifyThread, h]

/-! ## The object table -/

/-- The owner of a thread slot reads the table alone. -/
theorem ownerOf_of_table {s s' : State} (h : s'.table = s.table) : s'.ownerOf = s.ownerOf := by
  funext i; simp only [State.ownerOf, h]

/-- The reference of a thread slot reads the table alone. -/
theorem threadRef_of_table {s s' : State} (h : s'.table = s.table) :
    s'.threadRef = s.threadRef := by
  funext i; simp only [State.threadRef, h]

/-- Whether a thread is live reads the table alone. -/
theorem liveThread_of_table {s s' : State} (h : s'.table = s.table) :
    s'.liveThread = s.liveThread := by
  funext r; simp only [State.liveThread, h]

/-- A live thread reference names a slot below the thread capacity whose
reference it is. -/
theorem liveThread_iff {s : State} {r : ObjectRef} :
    s.liveThread r = true ↔ s.resolveThread r = .ok r.slot.toNat := by
  unfold State.liveThread State.resolveThread
  split <;> simp_all

/-- A thread reference that resolves names its slot, below the thread
capacity, and is the reference of that slot. -/
theorem resolveThread_ok {s : State} {r : ObjectRef} {i : Nat} (h : s.resolveThread r = .ok i) :
    i = r.slot.toNat ∧ i < s.threadCapacity ∧ s.threadRef i = r ∧ s.liveThread r = true := by
  have hl : s.liveThread r = true := by
    unfold State.liveThread; unfold State.resolveThread at h; split at h <;> simp_all
  unfold State.resolveThread at h
  split at h
  · rename_i sl hsl
    simp only [Except.ok.injEq] at h
    subst h
    have hb : ({ ledger := default, records := [], table := s.table } :
        Krepi.Spec.BudgetLedger.State).resolve r = .ok r.slot.toNat := by
      simp [Krepi.Spec.BudgetLedger.State.resolve, hsl]
    exact ⟨rfl, (Krepi.Proofs.BudgetLedger.resolve_ok hb).2.1,
      Krepi.Proofs.BudgetLedger.threadRef_of_resolve hb, hl⟩
  · exact absurd h (by simp)

/-- A live thread reference names a slot below the thread capacity. -/
theorem lt_of_liveThread {s : State} {r : ObjectRef} (h : s.liveThread r = true) :
    r.slot.toNat < s.threadCapacity :=
  (resolveThread_ok (liveThread_iff.1 h)).2.1

/-- The slot number of the reference of a thread slot below the capacity. -/
theorem threadRef_slot {s : State} {i : Nat} (h : i < s.threadCapacity) :
    (s.threadRef i).slot.toNat = i :=
  Krepi.Proofs.BudgetLedger.threadRef_slot h

/-! ## Bounds of a well-formed state -/

/-- A thread slot beyond the list is fresh. -/
theorem threadAt_of_le {s : State} {j : Nat} (h : s.threads.length ≤ j) : s.threadAt j = .fresh := by
  simp [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- An endpoint slot beyond the list is cleared. -/
theorem endpointAt_of_le {s : State} {j : Nat} (h : s.endpoints.length ≤ j) :
    s.endpointAt j = .cleared := by
  simp [State.endpointAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- A thread slot in the list. -/
theorem threadAt_mem {s : State} {j : Nat} (h : j < s.threads.length) : s.threadAt j ∈ s.threads := by
  simp [State.threadAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- An endpoint slot in the list. -/
theorem endpointAt_mem {s : State} {j : Nat} (h : j < s.endpoints.length) :
    s.endpointAt j ∈ s.endpoints := by
  simp [State.endpointAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Every thread slot of a well-formed state is shaped. -/
theorem shaped_threadAt {s : State} (hw : s.WellFormed) (j : Nat) :
    (s.threadAt j).shaped s.threadCapacity = true := by
  by_cases h : j < s.threads.length
  · exact hw.2.2.2.2.2.2.2.1 _ (threadAt_mem h)
  · rw [threadAt_of_le (Nat.le_of_not_lt h)]; rfl

/-- Every endpoint slot of a well-formed state is shaped. -/
theorem shaped_endpointAt {s : State} (hw : s.WellFormed) (j : Nat) :
    (s.endpointAt j).shaped s.threadCapacity = true := by
  by_cases h : j < s.endpoints.length
  · exact hw.2.2.2.2.2.2.1 _ (endpointAt_mem h)
  · rw [endpointAt_of_le (Nat.le_of_not_lt h)]; rfl

/-- A thread with a live call is in the thread pool. -/
theorem lt_of_call {s : State} (hw : s.WellFormed) {c : Nat} (h : (s.replyAt c).call ≠ .none) :
    c < s.threadCapacity := by
  rw [← hw.2.2.1]
  refine Nat.lt_of_not_le fun hl => h ?_
  simp [State.replyAt, threadAt_of_le hl, ThreadSlot.fresh, ReplyRecord.fresh]

/-- A thread with a wait in the thread pool. -/
theorem lt_of_kind {s : State} (hw : s.WellFormed) {c : Nat} (h : (s.waitAt c).kind ≠ .none) :
    c < s.threadCapacity := by
  rw [← hw.2.2.1]
  refine Nat.lt_of_not_le fun hl => h ?_
  simp [State.waitAt, threadAt_of_le hl, ThreadSlot.fresh, WaitRecord.fresh]

/-- The caller that a thread serves is in the thread pool. -/
theorem serving_lt {s : State} (hw : s.WellFormed) {c d : Nat} (h : (s.replyAt c).serving = some d) :
    d < s.threadCapacity := by
  have := shaped_threadAt hw c
  simp only [ThreadSlot.shaped, Bool.and_eq_true] at this
  have h2 := this.1.1.2
  simp only [State.replyAt] at h
  simpa [h] using h2

/-! ## Reads of the thread slots -/

/-- The threads of a queue read the wait records alone. -/
theorem queueFrom_congr {s s' : State} (h : ∀ c, s'.waitAt c = s.waitAt c) (n : Nat)
    (x : Option Nat) : s'.queueFrom n x = s.queueFrom n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => cases x with
    | none => rfl
    | some i => simp only [State.queueFrom, h, ih]

/-- A queue from no thread is empty. -/
theorem queueFrom_none (s : State) (n : Nat) : s.queueFrom n none = [] := by
  cases n <;> rfl

/-- The walk reads its steps alone. -/
theorem walkEnds_congr {s s' : State} (h : ∀ t, s'.walkStep t = s.walkStep t) (n : Nat)
    (t : ObjectRef) : s'.walkEnds n t = s.walkEnds n t := by
  induction n generalizing t with
  | zero => simp only [State.walkEnds, h]
  | succ n ih => simp only [State.walkEnds, h]; split <;> simp [ih]

/-- A walk that cannot step ends at once. -/
theorem walkEnds_of_none {s : State} {t : ObjectRef} (h : s.walkStep t = none) (n : Nat) :
    s.walkEnds n t = true := by
  cases n <;> simp [State.walkEnds, h]

end Krepi.Proofs.Ipc.IpcStateLemmas
