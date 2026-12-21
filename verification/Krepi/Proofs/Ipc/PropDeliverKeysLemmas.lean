module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.PropKeysLemmas
public import Krepi.Proofs.Ipc.PropBadgeLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas

/-!
# IPC: the writes of `call` and `receive` stay within their keys

The capability side of a delivery writes within its keys on a state whose slots outside the
process pool hold the record of 0, which every reachable state of the composed layer of the
capabilities component has (`zero_of_reachable`, `deliverCaps_so`); so do the delivery
(`deliver_so`), `call` (`call_so`) and `receive` (`receive_so`), the latter by induction on
the calls that it takes, along `PropBadgeLemmas.Taken`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.PropDeliverKeysLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found Entry EntryRef Capability)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.PropKeysLemmas

variable {K : List Key} {s t : State}

/-! ## The capability side -/

/-- A reachable state of the composed layer of the capabilities component holds the record of
0 in every slot outside the process pool. -/
theorem zero_of_reachable {x : Krepi.Spec.Capabilities.State}
    (h : ∃ c : Krepi.Spec.Capabilities.Composed, Krepi.Spec.Capabilities.Composed.Reachable c ∧
      c.state = x) : Capabilities.CapWritesLemmas.ZeroRecords x := by
  obtain ⟨c, hr, rfl⟩ := h
  have ho := (Capabilities.CapReachableLemmas.reachable_inv hr).2.2.1.1
  exact fun q i sl hq hs => (Krepi.Proofs.Objects.wf_shaped ho hs).2.2.resolve_left fun h => hq h.1

/-- After `place`, a live parent was live before or is the new entry: its key is among the
keys of `place`. -/
theorem place_parent_key {c c' : Krepi.Spec.Capabilities.State} {proc : ObjectRef} {i : Nat}
    {cap cap' : Capability} {parent R : EntryRef} (h : c.place proc i cap parent = .ok (c', R))
    (hx : c'.live parent = true) : parent.key ∈ c.placeKeys proc i cap' parent := by
  have hk : ∀ x ∈ [parent, if c.live parent then ((c.deref? parent).map (·.lastChild)).getD .none
      else .none], c.live x = true → x.key ∈ c.placeKeys proc i cap' parent := fun x hx hl => by
    unfold Krepi.Spec.Capabilities.State.placeKeys
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hl⟩))))
  have hE : Krepi.Spec.Capabilities.Key.entry proc.slot.toNat i ∈ c.placeKeys proc i cap' parent := by
    unfold Krepi.Spec.Capabilities.State.placeKeys; simp
  have hp : c.live (Capabilities.PlaceLinkLemmas.prevOf c parent) = true →
      (Capabilities.PlaceLinkLemmas.prevOf c parent).key ∈ c.placeKeys proc i cap' parent := by
    intro hl
    unfold Capabilities.PlaceLinkLemmas.prevOf at hl ⊢
    cases hd : c.deref? parent with
    | none => simp [hd, Capabilities.CapTableLemmas.not_live_none] at hl
    | some e =>
      by_cases hc : (c.live parent && c.live e.lastChild) = true
      · simp only [hd, hc, ite_true] at hl ⊢
        rw [Bool.and_eq_true] at hc
        exact hk _ (by simp [hd, hc.1]) hl
      · simp [hd, hc, Capabilities.CapTableLemmas.not_live_none] at hl
  have hl : (Capabilities.PlaceLinkLemmas.linked c proc i cap parent).live parent = true := by
    rw [← hx]; simp only [Krepi.Spec.Capabilities.State.live, Krepi.Spec.Capabilities.State.deref?,
      Krepi.Spec.Capabilities.State.entry?, (Capabilities.PlaceLinkLemmas.place_after h).2.1]
  unfold Capabilities.PlaceLinkLemmas.linked at hl
  rcases Capabilities.CapWritesLemmas.live_update ((Capabilities.CapWritesLemmas.live_update hl).elim (·.1) id) with
    ⟨h3, h4⟩ | h3
  · rw [h4]
    exact (Capabilities.CapWritesLemmas.live_setEntry h3).elim (fun e => by rw [e]; exact hE) hp
  · exact (Capabilities.CapWritesLemmas.live_setEntry h3).elim (fun e => by rw [e]; exact hE) (hk _ (by simp))

/-- `reserve` writes within its keys on any state. -/
theorem reserve_so {c c' : Krepi.Spec.Capabilities.State} {a b : ObjectRef} {src rt sl : UInt64}
    {m : Krepi.Spec.Capabilities.TransferMode} {r : EntryRef} (h : c.reserve a src rt m b sl = .ok (c', r)) :
    Krepi.Spec.Capabilities.State.SameOutside (c.reserveKeys a src b sl) c c' := by
  obtain ⟨-, -, si, se, _, _, s1, hr, -, hn, hp, hm⟩ := Capabilities.ReserveLemmas.reserve_ok h
  obtain ⟨rfl, -, -⟩ := Capabilities.DeriveLemmas.newPath_ok hn
  unfold Krepi.Spec.Capabilities.State.reserveKeys; rw [Capabilities.CapWritesLemmas.child_some hr]
  have h1 := Capabilities.CapWritesLemmas.place_so hp
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · exact Capabilities.CapWritesLemmas.so_trans h1 (Capabilities.CapWritesLemmas.so_update fun hl => place_parent_key hp hl)

/-- The capability side of a delivery writes its keys. -/
theorem deliverCaps_so {c c' : Krepi.Spec.Capabilities.State} {procOf : EntryRef → ObjectRef}
    {rp cr : ObjectRef} {slots : UInt64 × UInt64} {g rh th : UInt64} {tr : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key} (hz : Capabilities.CapWritesLemmas.ZeroRecords c)
    (h : deliverCaps c procOf rp cr slots g tr = .ok (c', rh, th, ks)) :
    Krepi.Spec.Capabilities.State.SameOutside ks c c' := by
  obtain ⟨c1, h1, ⟨-, rfl, -, rfl⟩ | ⟨q, c2, res, -, h2, h3, rfl⟩⟩ := IpcEntryLemmas.deliverCaps_ok h
  · exact Capabilities.CapWritesLemmas.install_so h1
  · have s1 := Capabilities.CapWritesLemmas.install_so h1
    have s2 := reserve_so h2
    have s3 := Capabilities.CapWritesLemmas.commit_so (Capabilities.CapWritesLemmas.zero_of_so s2
      (Capabilities.CapWritesLemmas.zero_of_so s1 hz)) h3
    exact Capabilities.CapWritesLemmas.so_trans (Capabilities.CapWritesLemmas.so_mono (fun k hk => by simp [hk]) s1)
      (Capabilities.CapWritesLemmas.so_trans (Capabilities.CapWritesLemmas.so_mono (fun k hk => by simp [hk]) s2)
        (Capabilities.CapWritesLemmas.so_mono (fun k hk => by simp [hk]) s3))

/-! ## The delivery -/

/-- A delivery writes within its keys and keeps the dispatch and the classes of the records. -/
theorem deliver_so {c r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64} {badge : UInt64}
    {words : Words} {tr : Option QueuedTransfer} {res : Results}
    (hz : Capabilities.CapWritesLemmas.ZeroRecords s.caps) (hc : cr.slot.toNat = c) (hr : r < 2 ^ 32)
    (hK : ∀ k ∈ s.deliverKeys c cr r rp slots tr, k ∈ K)
    (h : s.deliver c cr r rp slots badge words tr = .ok (t, res)) :
    State.SameOutside K s t ∧ t.dispatch = s.dispatch ∧
      ∀ x, (t.ledger.state.recordAt x).cls = (s.ledger.state.recordAt x).cls := by
  obtain ⟨caps', rh, th, ks, l, h1, h2, rfl, -⟩ := IpcEntryLemmas.deliver_ok h
  have hks : ∀ k ∈ ks, Key.caps k ∈ K := fun k hk => hK _ (by simp [State.deliverKeys, h1, hk])
  have hc' : Key.thread c ∈ K := hK _ (by simp [State.deliverKeys])
  have hr' : Key.thread r ∈ K := hK _ (by simp [State.deliverKeys])
  obtain ⟨hl1, hl2⟩ := lend_so (s := { s with caps := caps' }) (by rw [hc]; exact hc')
    (by rw [show (s.threadRef r).slot.toNat = r from UInt32.toNat_ofNat_of_lt' hr]; exact hr') h2
  exact ⟨so_trans (so_trans (so_trans (so_caps (Capabilities.CapWritesLemmas.so_mono (fun k hk =>
    List.mem_filterMap.2 ⟨_, hks k hk, rfl⟩) (deliverCaps_so hz h1))) hl1) (so_thread hc'))
    (so_thread hr'), rfl, hl2⟩

/-! ## `call` -/

theorem deliverAtOnce_so {p : Party} {f : Found} {rv : Nat} {w : Words} {tr : Option QueuedTransfer}
    {d now : UInt64} {ret : CallReturn} (hw : s.WellFormed)
    (hz : Capabilities.CapWritesLemmas.ZeroRecords s.caps) (hrv : rv < 2 ^ 32)
    (hK : ∀ k ∈ s.deliverKeys p.thread.slot.toNat p.thread rv
      (((s.waitAt rv).entries.head?.map s.processOf).getD default) ((s.replyAt rv).slots.getD (0, 0)) tr,
      k ∈ K)
    (he : Key.endpoint f.object.slot.toNat ∈ K) (hch : ∀ k ∈ s.chargeKeys, k ∈ K)
    (h : s.deliverAtOnce p f rv w tr d now = .ok (t, ret)) : State.SameOutside K s t := by
  obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverAtOnce_ok h
  obtain ⟨hs1, hd, hcls⟩ := deliver_so hz rfl hrv hK h1
  have hc1 : ChargeOk s1 K := chargeOk_congr (chargeOk_of hw hch) hd hcls
  have hc : Key.thread p.thread.slot.toNat ∈ K := hK _ (by simp [State.deliverKeys])
  have hr : Key.thread rv ∈ K := hK _ (by simp [State.deliverKeys])
  refine so_trans hs1 (so_trans ?_ (block_so (by exact chargeOk_congr hc1 rfl fun _ => rfl) hc h2))
  unfold State.begin State.enqueue State.complete State.modifyWait State.modifyEndpoint
  so_peel

theorem queueCall_so {p : Party} {f : Found} {w : Words} {tr : Option QueuedTransfer}
    {d now : UInt64} {ret : CallReturn} (hw : s.WellFormed)
    (h : s.queueCall p f w tr d now = .ok (t, ret)) :
    State.SameOutside (.thread p.thread.slot.toNat :: .endpoint f.object.slot.toNat ::
      .thread (s.endpointAt f.object.slot.toNat).bound.slot.toNat ::
      (s.endpointAt f.object.slot.toNat).last.toList.map .thread ++ s.chargeKeys) s t := by
  obtain ⟨h, -⟩ := IpcEntryLemmas.queueCall_ok h
  unfold State.sourceReady at h
  simp only [State.pushQueue, State.begin, State.modifyWait, State.modifyReply,
    modifyThread_endpointAt] at h
  cases hl : (s.endpointAt f.object.slot.toNat).last <;> simp only [hl] at h ⊢ <;>
    split at h <;> (try split at h) <;>
    refine so_trans ?_ (block_so (by exact (chargeOk_congr (chargeOk_of hw fun k hk => by simp [hk])
      rfl fun _ => rfl)) (by simp) h) <;>
    (try unfold State.enqueue) <;> so_peel

theorem call_so {p : Party} {hd : UInt64} {w : Words} {d : UInt64} {x : Option TransferArg}
    {sv : Bool} {now : UInt64} {r : CallReturn} (hw : s.WellFormed)
    (hz : Capabilities.CapWritesLemmas.ZeroRecords s.caps) (h : s.call p hd w d x sv now = .ok (t, r)) :
    State.SameOutside (s.callKeys p hd w d x sv now) s t := by
  obtain ⟨f, src, tr, -, hl, -, -, ht, ⟨-, rfl⟩ | ⟨-, -, -, ⟨rv, hrv, -, h'⟩ | ⟨hrv, h'⟩⟩⟩ :=
    IpcEntryLemmas.call_ok h
  · exact so_refl
  · obtain ⟨-, -, -, -, rfl⟩ := IpcEntryLemmas.deliverAtOnce_ok h'
    unfold State.callKeys; rw [h, hl]; simp only [hrv, ht, Except.toOption, Option.join_some]
    have := shaped_endpointAt hw f.object.slot.toNat
    simp only [Endpoint.shaped, hrv, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
    exact deliverAtOnce_so hw hz (Nat.lt_trans this.2 (Krepi.Proofs.BudgetLedger.threadCapacity_lt _))
      (fun k hk => by simp [hk]) (by simp) (fun k hk => by simp [hk]) h'
  · obtain ⟨-, rfl⟩ := IpcEntryLemmas.queueCall_ok h'
    unfold State.callKeys; rw [h, hl]; simp only [hrv]
    exact queueCall_so hw h'

/-! ## `receive` -/

theorem unlinkQueue_so (i c : Nat) :
    State.SameOutside (.endpoint i :: s.endQueuedKeys c) s (s.unlinkQueue i c) := by
  unfold State.unlinkQueue State.modifyWait State.modifyEndpoint State.endQueuedKeys
  cases hp : (s.waitAt c).prev <;> cases hn : (s.waitAt c).next <;> simp only [hp, hn] <;> so_peel

theorem chargeKeys_eq (hd : t.dispatch = s.dispatch) (hl : t.ledger = s.ledger) :
    t.chargeKeys = s.chargeKeys := by simp [State.chargeKeys, hd, hl]

theorem blockReceive_so {p : Party} {f : Found} {d now : UInt64} {slots : UInt64 × UInt64}
    {ret : ReceiveReturn} (hc : ChargeOk s K) (hr : Key.thread p.thread.slot.toNat ∈ K)
    (he : Key.endpoint f.object.slot.toNat ∈ K) (h : s.blockReceive p f d slots now = .ok (t, ret)) :
    State.SameOutside K s t := by
  obtain ⟨h, -⟩ := IpcEntryLemmas.blockReceive_ok h
  exact so_trans (so_trans (so_trans (so_endpoint he) (so_thread hr)) (so_thread hr))
    (block_so (chargeOk_congr hc rfl fun _ => rfl) hr h)

theorem deliverQueued_so {p : Party} {f : Found} {c : Nat} {slots : UInt64 × UInt64}
    {now : UInt64} {ret : ReceiveReturn} (hz : Capabilities.CapWritesLemmas.ZeroRecords s.caps)
    (hc : c < 2 ^ 32) (hch : ChargeOk s (.endpoint f.object.slot.toNat :: s.endQueuedKeys c ++
      s.deliverKeys c (s.threadRef c) p.thread.slot.toNat p.process slots (s.replyAt c).transfer ++
      s.chargeKeys))
    (h : s.deliverQueued p f c slots now = .ok (t, ret)) :
    State.SameOutside (.endpoint f.object.slot.toNat :: s.endQueuedKeys c ++
      s.deliverKeys c (s.threadRef c) p.thread.slot.toNat p.process slots (s.replyAt c).transfer ++
      s.chargeKeys) s t := by
  obtain ⟨s1, res, h1, h2, -⟩ := IpcEntryLemmas.deliverQueued_ok h
  obtain ⟨a, b, e, -, -, g⟩ := PropStepLemmas.unlinkQueue_frame s f.object.slot.toNat c
  have hdk : (s.unlinkQueue f.object.slot.toNat c).deliverKeys c (s.threadRef c) p.thread.slot.toNat
      p.process slots (s.replyAt c).transfer =
      s.deliverKeys c (s.threadRef c) p.thread.slot.toNat p.process slots (s.replyAt c).transfer := by
    have hpo : (s.unlinkQueue f.object.slot.toNat c).processOf = s.processOf := by
      funext e'; simp only [State.processOf, State.table, a]
    simp only [State.deliverKeys, hpo, a, g]
  obtain ⟨hd1, hd2, hd3⟩ := deliver_so (K := .endpoint f.object.slot.toNat :: s.endQueuedKeys c ++
      s.deliverKeys c (s.threadRef c) p.thread.slot.toNat p.process slots (s.replyAt c).transfer ++
      s.chargeKeys) (a ▸ hz) (UInt32.toNat_ofNat_of_lt' hc) (UInt32.toNat_lt _)
    (fun k hk => by rw [hdk] at hk; simp [hk]) h1
  refine so_trans (so_trans (so_mono (fun k hk => ?_) (unlinkQueue_so (s := s) _ c)) hd1)
    (so_trans (so_thread (by simp [State.endQueuedKeys])) (requeue_so (by exact (chargeOk_congr hch
      (hd2.trans e) fun x => (hd3 x).trans (by rw [b]))) h2))
  simp only [List.mem_cons, List.mem_append] at hk ⊢
  exact Or.inl (Or.inl hk)

theorem takeCall_so {s0 : State} {p : Party} {f : Found} {d now : UInt64} {slots : UInt64 × UInt64}
    {ret : ReceiveReturn} (hw : s0.WellFormed) (hz : Capabilities.CapWritesLemmas.ZeroRecords s0.caps) (n : Nat) :
    ∀ (s : State) (l : List Nat), PropBadgeLemmas.Taken s0 s f.object.slot.toNat l →
      s.takeCall p f d slots now n = .ok (t, ret) → State.SameOutside (s.takeCallKeys p f slots n) s t := by
  have hco : ∀ (s : State) (l : List Nat), PropBadgeLemmas.Taken s0 s f.object.slot.toNat l →
      ∀ K, (∀ k ∈ s.chargeKeys, k ∈ K) → ChargeOk s K := fun s l ht K hK =>
    chargeOk_congr (chargeOk_of hw fun k hk => hK k (by rwa [chargeKeys_eq ht.dispatch ht.ledger]))
      ht.dispatch (by rw [ht.ledger]; exact fun _ => rfl)
  induction n with
  | zero =>
    intro s l ht h
    exact blockReceive_so (hco s l ht _ fun k hk => by simp [State.takeCallKeys, hk])
      (by simp [State.takeCallKeys]) (by simp [State.takeCallKeys]) h
  | succ m ih =>
    intro s l ht h
    rcases IpcEntryLemmas.takeCall_ok h with ⟨hn, h⟩ | ⟨m', c, hm, hc, ⟨hck, h⟩ | ⟨e, hck, h⟩⟩
    · have hf : (s.endpointAt f.object.slot.toNat).first = none := hn.resolve_left (by omega)
      unfold State.takeCallKeys; simp only [hf]
      exact blockReceive_so (hco s l ht _ fun k hk => by simp [hk]) (by simp) (by simp) h
    · obtain ⟨l', rfl⟩ := PropBadgeLemmas.taken_head ht hc
      obtain ⟨hq, hcall, -, -, -⟩ := ht.mem c (by simp)
      unfold State.takeCallKeys; simp only [hc, hck]
      exact deliverQueued_so (ht.caps ▸ hz) (Nat.lt_trans (lt_of_call hw (by rw [hcall]; simp))
        (Krepi.Proofs.BudgetLedger.threadCapacity_lt _)) (hco s _ ht _ fun k hk => by simp [hk]) h
    · cases hm
      obtain ⟨l', rfl⟩ := PropBadgeLemmas.taken_head ht hc
      unfold State.takeCallKeys; simp only [hc, hck]
      exact so_trans (so_mono (fun k hk => List.mem_append_left _ hk) (endQueued_so ..))
        (so_mono (fun k hk => List.mem_append_right _ hk) (ih _ l' (PropBadgeLemmas.taken_step ht _) h))

theorem receive_so {p : Party} {hd d rs ts : UInt64} {sv : Bool} {now : UInt64} {r : ReceiveReturn}
    (hw : s.WellFormed) (hh : s.Holds) (hz : Capabilities.CapWritesLemmas.ZeroRecords s.caps)
    (h : s.receive p hd d rs ts sv now = .ok (t, r)) :
    State.SameOutside (s.receiveKeys p hd d rs ts sv now) s t := by
  obtain ⟨f, hf, ⟨-, rfl⟩ | ⟨hp, hs, -, h'⟩⟩ := IpcEntryLemmas.receive_ok h
  · exact so_refl
  · unfold State.receiveKeys; rw [h, hf]; simp only [hp, hs]
    exact takeCall_so hw hz _ s _ (PropBadgeLemmas.taken_init hw hh) h'

end Krepi.Proofs.Ipc.PropDeliverKeysLemmas
