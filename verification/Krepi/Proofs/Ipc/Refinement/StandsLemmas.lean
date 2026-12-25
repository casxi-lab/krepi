module

public import Krepi.Proofs.Ipc.Refinement.SlotLemmas
public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Objects.Refinement.BasicLemmas

/-!
# IPC: the relation from its parts, and the moves of the parts

`stateRepr_iff` and `endpointsRepr_iff` split the relations of the statements
into the parts of `RelationLemmas` and join them again. Between the two an entry
moves `EndpointsStand` and `ThreadsStand` by the writes of the code, one slot
after the other in the order of the specification: `EndpointsStand.set`,
`ThreadsStand.thread`, and `ThreadsStand.linkNext`, `linkPrev` and `unlink` for
the queue of an endpoint, whose neighbours may be any slots. `write` and
`of_slots` do the same from the slots of the state after an operation. The reads
of a live reference are `liveThread_reads`, `endpoint_reads`,
`ThreadsStand.at_ref` and `EndpointsStand.endpointFor`.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U32 U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool WriteSet Kind Slot)
open Krepi.Statements (word32 word64)
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Ipc.IpcStateLemmas (endpointAt_setEndpoint threadAt_modifyThread threadAt_of_le
  threadRef_slot)
open Krepi.Proofs.Objects.Refinement (word32_toNat)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

/-! ## One slot replaced -/

section Put

variable {α : Type} {f : Nat → α} {i j : Nat} {x y : α}

theorem put_self (h : i < 256) : put f i x i = x := by simp only [put, h, and_self, ↓reduceIte]

theorem put_ne (h : j ≠ i) : put f i x j = f j := by simp only [put, h, false_and, ↓reduceIte]

theorem put_put : put (put f i x) i y = put f i y := by
  funext j; by_cases h : j = i ∧ i < 256 <;> simp only [put, h, and_self, ↓reduceIte]

theorem put_eta : put f i (f i) = f := by
  funext j; by_cases h : j = i ∧ i < 256 <;> simp only [put, h, and_self, ↓reduceIte]

theorem put_comm (h : i ≠ j) : put (put f i x) j y = put (put f j y) i x := by
  funext k
  by_cases h1 : k = i
  · subst h1; simp only [put, h, false_and, ↓reduceIte]
  · simp only [put, h1, false_and, ↓reduceIte]

/-- The links in a queue are no part of the wait. -/
theorem linkNext_wait (f : Nat → waits.WaitRecord) (o n : Option U32) (i : Nat) :
    (linkNext f o n i).wait = (f i).wait := by
  cases o with
  | none => rfl
  | some p =>
    by_cases h : i = p.val ∧ p.val < 256 <;> simp only [linkNext, put, h, and_self, ↓reduceIte]

theorem linkPrev_wait (f : Nat → waits.WaitRecord) (o n : Option U32) (i : Nat) :
    (linkPrev f o n i).wait = (f i).wait := by
  cases o with
  | none => rfl
  | some p =>
    by_cases h : i = p.val ∧ p.val < 256 <;> simp only [linkPrev, put, h, and_self, ↓reduceIte]

end Put

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : WriteSet} {s s' s₀ : State} {F : Nat → ipc.Endpoint} {V V' : View} {r : objects.ObjectRef}

/-! ## The relations from their parts -/

theorem endpointsRepr_iff : EndpointsRepr I c t ws B s ↔
    Buffered t ws B ∧ B.result (tableOf t) = s.caps.objects ∧
      PlacesShaped c.endpoint_places.index c.endpoint_places.slots.val c.endpoint_places.len.val ∧
      (∀ i, placeOf c.endpoint_places.index i ≠ 0 → E i ∈ B.keys) ∧
      EndpointsStand (rawEndpoint I c) s :=
  ⟨fun h => ⟨⟨h.buffer_eq, h.buffer_shaped⟩, h.objects_eq, h.shaped, h.staged,
      ⟨h.capacity_le, h.length_eq, h.endpoint_eq⟩⟩,
    fun ⟨hb, ho, h1, h2, h3⟩ =>
      ⟨hb.repr, hb.formed, ho, h3.le, h3.len, h3.slot, h1, h2⟩⟩

theorem stateRepr_iff : StateRepr I c w wc q l t ws B s ↔
    Buffered t ws B ∧ B.result (tableOf t) = s.caps.objects ∧
      (IpcHeld c B.keys ∧ WaitsHeld wc B ∧ RunHeld q B ∧ LedgerHeld l B) ∧
      EndpointsStand (rawEndpoint I c) s ∧ ThreadsStand (viewOf I c w wc q) s ∧
      PartiesStand (rawReply I c) s ∧ DispatchStands q.copies.record.current s ∧
      LedgerStands l t s := by
  constructor
  · intro h
    obtain ⟨hb, ho, h1, h2, h3⟩ := endpointsRepr_iff.1 h.toEndpointsRepr
    obtain ⟨a1, a2, a3⟩ := h.copies_shaped
    obtain ⟨b1, b2, b3, b4⟩ := h.copies_staged
    exact ⟨hb, ho, ⟨⟨h1, a1, h2, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, b4⟩, h3,
      ⟨h.threads_le, h.threads_len, fun i =>
        slotRepr_iff.2 ⟨h.thread_eq i, h.call_cleared i, h.wait_code i, h.wait_record i⟩⟩,
      h.party, ⟨h.dispatch_eq, h.dispatch_ref⟩, ⟨h.ledger_repr, h.pools_agree, h.loans_len⟩⟩
  · rintro ⟨hb, ho, ⟨hi, hw, hr, hl⟩, he, ht, hp, hd, hL⟩
    have hs := fun i => slotRepr_iff.1 (ht.slot i)
    exact { endpointsRepr_iff.2 ⟨hb, ho, hi.endpoints, hi.endpoint_key, he⟩ with
      threads_le := ht.le, threads_len := ht.len, loans_len := hL.loans
      thread_eq := fun i => (hs i).1, call_cleared := fun i => (hs i).2.1
      wait_code := fun i => (hs i).2.2.1, wait_record := fun i => (hs i).2.2.2
      party := hp, dispatch_eq := hd.eq, dispatch_ref := hd.ref
      ledger_repr := hL.repr, pools_agree := hL.pools
      copies_shaped := ⟨hi.replies, hw.shaped, hr.shaped⟩
      copies_staged := ⟨hi.reply_key, hw.staged, hr.staged, hl⟩ }

/-! ## References and pools -/

theorem slot_lt {a : ObjectTable} {p : Pool} {i : Nat} {f : Slot → Bool}
    (h : (a.slot? p i).any f = true) : i < a.capacity p := by
  unfold ObjectTable.slot? at h
  split at h
  · assumption
  · cases h

/-- A reference that resolves is that of its slot at its generation, the slot is
allocated, and the number of its pool has not wrapped. -/
theorem resolve_reads {a : ObjectTable} {r : ObjectRef} {k : Kind} {p : Pool}
    (hk : k.pool? = some p) (h : isOk (a.resolve r k) = true) :
    r = ⟨a.number p, .ofNat r.slot.toNat,
        ((a.slot? p r.slot.toNat).map (·.generation)).getD 0⟩ ∧
      (a.slot? p r.slot.toNat).any (·.liveAt r.generation) = true ∧ a.numberNat p < 2 ^ 64 := by
  unfold ObjectTable.resolve at h
  simp only [hk] at h
  split at h
  · cases h
  · rename_i hn
    replace hn := Decidable.not_not.1 hn
    split at h
    · rename_i sl hs
      split at h
      · rename_i hv
        have hg : sl.generation = r.generation := by
          simp only [Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.2
        refine ⟨?_, by rw [hs]; exact hv, by rw [hn]; exact r.pool.toNat_lt⟩
        simp only [hs, Option.map_some, Option.getD_some, hg, ObjectTable.number, hn,
          UInt64.ofNat_toNat, UInt32.ofNat_toNat]
      · cases h
    · cases h

/-- A live thread: its reference is that of its slot, which is allocated and below
the capacity. The last part is for `liveThread_threadRef`. -/
theorem liveThread_reads (h : s.liveThread (refOf r) = true) :
    refOf r = s.threadRef r.slot.val ∧ threadLive s r.slot.val = true ∧
      r.slot.val < s.threadCapacity ∧ s.table.numberNat .thread < 2 ^ 64 := by
  have h' : isOk (s.table.resolve (refOf r) .thread) = true := by
    rw [← h]; unfold State.liveThread isOk; cases s.table.resolve (refOf r) .thread <;> rfl
  obtain ⟨h1, h2, h3⟩ := resolve_reads (p := .thread) rfl h'
  rw [show (refOf r).slot.toNat = r.slot.val from word32_toNat _] at h1 h2
  have h1 : refOf r = s.threadRef r.slot.val := h1
  exact ⟨h1, by unfold threadLive; rw [← h1]; exact h2, slot_lt h2, h3⟩

/-- A live endpoint, likewise; the thread pool has the number before. -/
theorem endpoint_reads (h : isOk (s.table.resolve (refOf r) .endpoint) = true) :
    refOf r = endpointRef s r.slot.val ∧ endpointLive s r.slot.val = true ∧
      r.slot.val < s.table.capacity .endpoint ∧ s.table.numberNat .thread < 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := resolve_reads (p := .endpoint) rfl h
  rw [show (refOf r).slot.toNat = r.slot.val from word32_toNat _] at h1 h2
  have h1 : refOf r = endpointRef s r.slot.val := h1
  exact ⟨h1, by unfold endpointLive; rw [← h1]; exact h2, slot_lt h2,
    Nat.lt_trans (Nat.add_lt_add_left (by decide) _) h3⟩

/-- The thread of an allocated slot is live. -/
theorem liveThread_threadRef (hN : s.table.numberNat .thread < 2 ^ 64) {i : Nat}
    (h : threadLive s i = true) : s.liveThread (s.threadRef i) = true := by
  have hs := threadRef_slot (s := s) (slot_lt h)
  have hn : s.table.numberNat .thread = (s.threadRef i).pool.toNat :=
    (UInt64.toNat_ofNat_of_lt' hN).symm
  unfold threadLive at h
  obtain ⟨sl, hsl, hv⟩ := Option.any_eq_true .. |>.1 h
  unfold State.liveThread ObjectTable.resolve
  simp only [Kind.pool?, hn, hs, hsl, hv, ne_eq, not_true_eq_false, ↓reduceIte]

theorem poolsKept_refl (a : ObjectTable) : PoolsKept a a := ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

/-- What the relation reads of the object table is in the two pools. -/
theorem PoolsKept.reads (h : PoolsKept s.table s'.table) :
    s'.threadRef = s.threadRef ∧ threadLive s' = threadLive s ∧ endpointRef s' = endpointRef s ∧
      endpointLive s' = endpointLive s ∧ s'.threadCapacity = s.threadCapacity ∧
      s'.table.capacity .endpoint = s.table.capacity .endpoint := by
  obtain ⟨hf, hp⟩ := h
  obtain ⟨ht, hts⟩ := hp .thread (.inl rfl)
  obtain ⟨he, hes⟩ := hp .endpoint (.inr rfl)
  have hn : ∀ p, s'.table.number p = s.table.number p := fun p => by
    simp only [ObjectTable.number, ObjectTable.numberNat, hf]
  have h1 : s'.threadRef = s.threadRef := by
    funext i; simp only [State.threadRef, Krepi.Spec.BudgetLedger.threadRef, hn, hts]
  have h2 : endpointRef s' = endpointRef s := by funext i; simp only [endpointRef, hn, hes]
  exact ⟨h1, by funext i; simp only [threadLive, h1, hts], h2,
    by funext i; simp only [endpointLive, h2, hes], ht.symm, he.symm⟩

/-! ## The endpoints -/

/-- The write of the record of a live endpoint, by the endpoints after it. -/
theorem EndpointsStand.write (h : EndpointsStand F s) (hp : PoolsKept s.table s'.table)
    (hn : s'.endpoints.length = s.endpoints.length) {j : Nat} {e : ipc.Endpoint}
    (ho : refOf e.endpoint = endpointRef s j) (hl : endpointLive s j = true)
    (he : ∀ i, s'.endpointAt i = if i = j then endpointVal e else s.endpointAt i) :
    EndpointsStand (put F j e) s' := by
  obtain ⟨-, -, h3, h4, -, h6⟩ := hp.reads
  refine ⟨by rw [h6]; exact h.le, by rw [hn, h.len, h6], fun i => ?_⟩
  rw [h3, h4, he]
  by_cases hi : i = j
  · subst hi
    rw [put_self (Nat.lt_of_lt_of_le (slot_lt hl) h.le)]
    simp only [readSlot, ho, hl, and_self, ↓reduceIte]
  · simp only [put_ne hi, hi, ↓reduceIte, h.slot i]

theorem EndpointsStand.set (h : EndpointsStand F s) {j : Nat} {e : ipc.Endpoint} {v : Endpoint}
    (ho : refOf e.endpoint = endpointRef s j) (hl : endpointLive s j = true)
    (hv : endpointVal e = v) : EndpointsStand (put F j e) (s.setEndpoint j v) :=
  h.write (s' := s.setEndpoint j v) (poolsKept_refl _) (List.length_set ..) ho hl fun i => by
    have hj : j < s.endpoints.length := by rw [h.len]; exact slot_lt hl
    simp only [endpointAt_setEndpoint, hj, and_true, hv]

theorem EndpointsStand.congr (h : EndpointsStand F s) (hp : PoolsKept s.table s'.table)
    (hn : s'.endpoints.length = s.endpoints.length)
    (he : ∀ i, s'.endpointAt i = s.endpointAt i) : EndpointsStand F s' := by
  obtain ⟨-, -, h3, h4, -, h6⟩ := hp.reads
  exact ⟨by rw [h6]; exact h.le, by rw [hn, h.len, h6], fun i => by
    rw [h3, h4, he]; exact h.slot i⟩

/-- The record that the code reads for the live endpoint `r`. -/
theorem EndpointsStand.endpointFor (h : EndpointsStand F s)
    (hr : isOk (s.table.resolve (refOf r) .endpoint) = true) :
    let e := if refOf (F r.slot.val).endpoint = refOf r then F r.slot.val
      else { CLEARED with endpoint := r }
    e.endpoint = r ∧ endpointVal e = s.endpointAt r.slot.val := by
  obtain ⟨h1, h2, -⟩ := endpoint_reads hr
  have hs := h.slot r.slot.val
  rw [← h1, h2] at hs
  unfold readSlot at hs
  by_cases ho : refOf (F r.slot.val).endpoint = refOf r <;>
    simp only [ho, and_true, ↓reduceIte] at hs ⊢
  · exact ⟨refOf_inj.1 ho, hs⟩
  · exact ⟨trivial, hs⟩

/-! ## The threads -/

/-- The slot of a live thread, with the reference by which the code names it. -/
theorem ThreadsStand.at_ref (h : ThreadsStand V s) (hr : s.liveThread (refOf r) = true) :
    SlotRepr V.sets (refOf r) true (V.reply r.slot.val) (V.wait r.slot.val) (V.run r.slot.val)
      (s.threadAt r.slot.val) := by
  obtain ⟨h1, h2, -⟩ := liveThread_reads hr
  have hs := h.slot r.slot.val
  rwa [← h1, h2] at hs

/-- The relation after any writes, by the thread slots after them: it is asked
below the capacity alone. -/
theorem ThreadsStand.of_slots (h : ThreadsStand V s) (hp : PoolsKept s.table s'.table)
    (hn : s'.threads.length = s.threads.length)
    (hs : ∀ i < s.threadCapacity, SlotRepr V'.sets (s.threadRef i) (threadLive s i) (V'.reply i)
      (V'.wait i) (V'.run i) (s'.threadAt i)) : ThreadsStand V' s' := by
  obtain ⟨h1, h2, -, -, h5, -⟩ := hp.reads
  have hc : s'.table.capacity .thread = s.table.capacity .thread := h5
  refine ⟨by rw [hc]; exact h.le, by rw [hn, h.len, hc], fun i => ?_⟩
  rw [h1, h2]
  by_cases hi : i < s.threadCapacity
  · exact hs i hi
  · have hl : threadLive s i = false := Bool.eq_false_iff.2 fun hl => hi (slot_lt hl)
    rw [threadAt_of_le (by rw [hn, h.len]; exact Nat.le_of_not_lt hi), hl]
    exact SlotRepr.fresh

/-- The three records of one slot written at once. -/
theorem ThreadsStand.thread (h : ThreadsStand V s) (i : Nat) (f : ThreadSlot → ThreadSlot)
    {x : ipc.Reply} {y : waits.WaitRecord} {z : objects.ObjectRef × scheduler.RunState}
    (hs : i < s.threadCapacity →
      SlotRepr V.sets (s.threadRef i) (threadLive s i) x y z (f (s.threadAt i))) :
    ThreadsStand { V with reply := put V.reply i x, wait := put V.wait i y, run := put V.run i z }
      (s.modifyThread i f) :=
  h.of_slots (s' := s.modifyThread i f) (poolsKept_refl _) (List.length_set ..) fun j hj => by
    rw [threadAt_modifyThread]
    by_cases hi : j = i
    · subst hi
      have hl : j < s.threads.length := by rw [h.len]; exact hj
      simp only [put_self (Nat.lt_of_lt_of_le hj h.le), hl, and_self, ↓reduceIte]
      exact hs hj
    · simp only [put_ne hi, hi, false_and, ↓reduceIte]
      exact h.slot j

theorem ThreadsStand.congr (h : ThreadsStand V s) (hp : PoolsKept s.table s'.table)
    (hn : s'.threads.length = s.threads.length) (ht : ∀ i, s'.threadAt i = s.threadAt i) :
    ThreadsStand V s' :=
  h.of_slots hp hn fun i _ => by rw [ht]; exact h.slot i

/-- Two writes of one slot are one. -/
theorem modifyThread_modifyThread (s : State) (i : Nat) (f g : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).modifyThread i g = s.modifyThread i fun u => g (f u) := by
  have h : (s.modifyThread i f).modifyThread i g = { s with
      threads := (s.threads.set i (f (s.threadAt i))).set i <|
        g ((s.modifyThread i f).threadAt i) } := rfl
  rw [h, List.set_set, threadAt_modifyThread]
  by_cases hi : i < s.threads.length
  · simp only [hi, and_self, ↓reduceIte]; rfl
  · simp only [State.modifyThread, List.set_eq_of_length_le (Nat.le_of_not_lt hi)]

/-! ## The queue of an endpoint -/

theorem queuedWait_of_callsWait (h : s.CallsWait) (hn : s.threads.length = s.threadCapacity) :
    QueuedWait s := fun i hc => by
  by_cases hi : i < s.threadCapacity
  · rw [(h i hi).1.1 (by rw [hc]; nofun)]; nofun
  · simp only [State.replyAt, threadAt_of_le (hn ▸ Nat.le_of_not_lt hi)] at hc; cases hc

/-- The links of one slot, live or not. Of the old links `p` and `n` may keep one,
which the code has kept as well. -/
theorem ThreadsStand.links (h : ThreadsStand V s ∧ QueuedWait s) (i : Nat) (a : waits.Links)
    (p n : WaitRecord → Option Nat)
    (ha : ∀ u : WaitRecord, (V.wait i).queue.prev.map (·.val) = u.prev →
      (V.wait i).queue.next.map (·.val) = u.next →
      a.prev.map (·.val) = p u ∧ a.next.map (·.val) = n u) :
    let s' := s.modifyWait i fun u => { u with prev := p u, next := n u }
    ThreadsStand { V with wait := put V.wait i { V.wait i with queue := a } } s' ∧
      QueuedWait s' := by
  refine ⟨?_, fun j => ?_⟩
  · have := h.1.thread i
      (fun u => { u with wait := { u.wait with prev := p u.wait, next := n u.wait } })
      fun _ => (h.1.slot i).links (h.2 i) a fun _ => ha _
    rw [put_eta, put_eta] at this
    exact this
  · simp only [State.replyAt, State.waitAt, State.modifyWait, threadAt_modifyThread]
    split
    · exact h.2 i
    · exact h.2 j

/-- `set_next` against the first step of `unlinkQueue` and of `pushQueue`, which
without a neighbour go on from `s₀`: with an endpoint written, or from `s`. -/
theorem ThreadsStand.linkNext (h : ThreadsStand V s ∧ QueuedWait s)
    (h₀ : ThreadsStand V s₀ ∧ QueuedWait s₀) (o n : Option U32) :
    let s' := match o.map (·.val) with
      | some p => s.modifyWait p fun u => { u with next := n.map (·.val) }
      | none => s₀
    ThreadsStand { V with wait := RelationLemmas.linkNext V.wait o n } s' ∧ QueuedWait s' := by
  cases o with
  | none => exact h₀
  | some p => exact links h p.val _ (·.prev) (fun _ => _) fun _ h1 _ => ⟨h1, rfl⟩

theorem ThreadsStand.linkPrev (h : ThreadsStand V s ∧ QueuedWait s)
    (h₀ : ThreadsStand V s₀ ∧ QueuedWait s₀) (o n : Option U32) :
    let s' := match o.map (·.val) with
      | some p => s.modifyWait p fun u => { u with prev := n.map (·.val) }
      | none => s₀
    ThreadsStand { V with wait := RelationLemmas.linkPrev V.wait o n } s' ∧ QueuedWait s' := by
  cases o with
  | none => exact h₀
  | some p => exact links h p.val _ (fun _ => _) (·.next) fun _ _ h2 => ⟨rfl, h2⟩

/-- The queued call of slot `i` taken out of its queue, wherever it is: nothing is
asked of its neighbours. -/
theorem ThreadsStand.unlink (h : ThreadsStand V s) (hq : QueuedWait s) (j : Nat) {i : Nat}
    (hc : (s.replyAt i).call = .queued) :
    let a := (V.wait i).queue
    let g := RelationLemmas.linkPrev (RelationLemmas.linkNext V.wait a.prev a.next) a.next a.prev
    ThreadsStand { V with wait := put g i { g i with queue := UNLINKED } } (s.unlinkQueue j i) ∧
      QueuedWait (s.unlinkQueue j i) := by
  obtain ⟨-, hw⟩ := (h.slot i).queued hc (hq i hc)
  have h0 : ∀ {W : View} {u : State} (k : Nat) (e : Endpoint), ThreadsStand W u ∧ QueuedWait u →
      ThreadsStand W (u.setEndpoint k e) ∧ QueuedWait (u.setEndpoint k e) :=
    fun _ _ h => ⟨⟨h.1.le, h.1.len, h.1.slot⟩, h.2⟩
  unfold State.unlinkQueue
  dsimp only
  rw [show (s.waitAt i).prev = _ from (congrArg WaitRecord.prev hw).symm,
    show (s.waitAt i).next = _ from (congrArg WaitRecord.next hw).symm]
  have h1 := fun e => linkNext ⟨h, hq⟩ (h0 j e ⟨h, hq⟩) (V.wait i).queue.prev (V.wait i).queue.next
  exact links (linkPrev (h1 _) (h0 j _ (h1 _)) (V.wait i).queue.next (V.wait i).queue.prev) i
    UNLINKED (fun _ => none) (fun _ => none) fun _ _ _ => ⟨rfl, rfl⟩

/-! ## The dispatch and the ledger -/

theorem DispatchStands.congr {cur : Option scheduler.Dispatch} (h : DispatchStands cur s)
    (hd : s'.dispatch = s.dispatch) (hr : s'.threadRef = s.threadRef) : DispatchStands cur s' :=
  ⟨hd.trans h.eq, fun d hc => by rw [hr]; exact h.ref d hc⟩

/-- The dispatch of the code is that of the running thread `r`. -/
theorem DispatchStands.current {cur : Option scheduler.Dispatch} (h : DispatchStands cur s)
    (hd : s.dispatch.map (·.thread) = some r.slot.val) (hr : refOf r = s.threadRef r.slot.val) :
    ∃ d, cur = some d ∧ d.thread = r ∧
      s.dispatch = some ⟨r.slot.val, word64 d.start, refOf d.owner⟩ := by
  have he := h.eq
  cases cur with
  | none => rw [he] at hd; cases hd
  | some d =>
    have hs : d.thread.slot.val = r.slot.val := by
      rw [he] at hd; exact Option.some.inj hd
    have ht := h.ref d rfl
    rw [hs, ← hr] at ht
    obtain rfl := refOf_inj.1 ht
    exact ⟨d, rfl, rfl, he⟩

theorem LedgerStands.congr (h : LedgerStands l t s) (hl : s'.ledger = s.ledger)
    (hp : PoolsKept s.table s'.table) : LedgerStands l t s' := by
  obtain ⟨hf, hs⟩ := hp
  obtain ⟨hc, hs⟩ := hs .thread (.inl rfl)
  obtain ⟨h1, h2, h3⟩ := h.pools
  refine ⟨by rw [hl]; exact h.repr, ?_, by rw [hl, ← hc]; exact h.loans⟩
  rw [hl]
  exact ⟨h1.trans hf, h2.trans hc, fun i => (h3 i).trans (hs i)⟩

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
