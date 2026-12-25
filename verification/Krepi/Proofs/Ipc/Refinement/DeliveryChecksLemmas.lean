module

public import Krepi.Proofs.Ipc.Refinement.ChecksLemmas
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Statements.Ipc.Premises
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPlacingPlanLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas
import Krepi.Proofs.Ipc.Refinement.WalkLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the checks of a delivery

What a call and a receive check before they write. For a call: the source of its
transfer and the depth of the new path, the receiver that waits (`receiverFor`)
and the depth of the loan. For a receive: the checks of a queued call, which are
`State.deliveryChecks` (`delivery_check_spec`), and whether one call of the queue
passes them, the negation of `State.receiveBlocks` (`any_passes_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (Entry EntryRef Found MAX_DEPTH refAt)
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadRef_slot)
open Krepi.Proofs.Ipc.QueueLemmas (queueOk_of_linked)
open Krepi.Proofs.Objects (wf_numberNat_lt)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace handleIn tables_check_depth_eq
  tables_check_depth_spec tables_check_source_spec)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (queue_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (transfer_error)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {T : capabilities.Tables} {q : scheduler.RunQueues} {l : ledger.Ledger}
  {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-! ## The transfer of a call -/

/-- The rights of a transfer whose form is checked. -/
theorem transferForm_rights {h : UInt64} {x : Option TransferArg}
    (hx : checkTransferForm h x = .ok ()) :
    ∀ v, x = some v → Capabilities.Rights.wellFormed v.rights.toNat = true := by
  rintro v rfl
  refine Decidable.byContradiction fun hr => ?_
  simp [checkTransferForm, hr] at hx

/-- Well-formed rights fit in the 8 bits to which the code cuts them. -/
private theorem rights_val {n : U64}
    (h : Capabilities.Rights.wellFormed (word64 n).toNat = true) :
    (UScalar.cast .U8 n).val = (word64 n).toNat := by
  rw [word64_toNat] at h ⊢
  simp only [Capabilities.Rights.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h.2 (by decide))

/-- What `source` makes of the transfer `x`, when the handle in it gives the slot and the
entry `y` in the table of `p`. -/
def QueuedFrom (p : ObjectRef) (x : Option ipc.Transfer) (o : Option ipc.QueuedTransfer)
    (y : Option (Nat × Entry)) : Prop :=
  match x, y with
  | none, none => o = none
  | some v, some y => ∃ r, o = some ⟨r, v.rights, v.mode⟩ ∧
      entryRefOf r = refAt p y.1 y.2.generation
  | _, _ => False

/-- `source`, in the form of the second lookup of `call_lookups_spec`. -/
theorem transfer_source_spec (hU : Usize64) (hC : Caps.StateRepr T t ws B s.caps)
    (sender : objects.ObjectRef) (x : Option ipc.Transfer)
    (hx : ∀ v, x.map transferArgOf = some v →
      Capabilities.Rights.wellFormed v.rights.toNat = true) :
    ipc.transfers.source T t ws sender x ⦃ r t' back => TableKept t t' back ∧
      match x.map transferArgOf with
      | none => ∃ o, r = .Ok o ∧ QueuedFrom (refOf sender) x o none
      | some v => Agrees (fun o y => QueuedFrom (refOf sender) x o (some y)) Caps.errorOf r
          (s.caps.resolveHandle (refOf sender) v.source (.source v.rights.toNat)) ⦄ := by
  rcases x with _ | v
  · exact spec_of_eq rfl ⟨tableKept_refl t, none, rfl, rfl⟩
  obtain ⟨r, hr, h⟩ := spec_iff.1 (tables_check_source_spec hU hC sender v.source
    (UScalar.cast .U8 v.rights))
  rw [rights_val (hx _ rfl)] at h
  unfold ipc.transfers.source
  simp only [lift, hr, bind_ok]
  simp only [Option.map_some, transferArgOf]
  generalize s.caps.resolveHandle (refOf sender) (word64 v.source)
    (.source (word64 v.rights).toNat) = X at h ⊢
  cases r <;> cases X <;> first
    | exact False.elim h
    | exact spec_of_eq rfl ⟨tableKept_refl t, _, rfl, h⟩
    | exact spec_of_eq rfl ⟨tableKept_refl t, h⟩

/-- `depth`, once both lookups of the call have succeeded. -/
theorem transfer_depth_spec (hU : Usize64) (hC : Caps.StateRepr T t ws B s.caps)
    (hw : s.caps.WellFormed) {p : Party} {h : UInt64} {x : Option ipc.Transfer}
    {b : Found × Option (Nat × Entry)} {o : Option ipc.QueuedTransfer}
    (hl : s.lookupCall p h (x.map transferArgOf) = .ok b) (hs : QueuedFrom p.process x o b.2) :
    ipc.transfers.depth T t ws o ⦃ r t' back => TableKept t t' back ∧
      Meets (fun _ y => y = o.map queuedTransferOf) r
        (s.transferOf p b.2 (x.map transferArgOf)) ⦄ := by
  obtain ⟨f, y⟩ := b
  rcases x with _ | v <;> rcases y with _ | ⟨i, y⟩ <;> try exact False.elim hs
  · obtain rfl : o = none := hs
    exact spec_of_eq rfl ⟨tableKept_refl t, rfl⟩
  obtain ⟨r, rfl, hr⟩ := hs
  have hv : s.caps.resolveHandle p.process (word64 v.source) (.source (word64 v.rights).toNat) =
      .ok (i, y) := by
    simp only [Option.map_some, State.lookupCall, transferArgOf] at hl
    split at hl <;> cases hl
    assumption
  obtain ⟨z, hz, h⟩ := spec_iff.1 (tables_check_depth_spec hU hC hw hv hr)
  unfold ipc.transfers.depth
  simp only [hz, slot_eq, bind_ok]
  refine spec_of_eq rfl ⟨tableKept_refl t, ?_⟩
  simp only [Option.map_some, State.transferOf, transferArgOf]
  generalize s.caps.newPath p.process i y = X at h ⊢
  rcases z with _ | e <;> rcases X with _ | ⟨a, _⟩ <;> try exact False.elim h
  · exact congrArg (fun a => some (⟨a, _, _⟩ : QueuedTransfer)) h
  · cases h; exact errRel_ofCapability e

/-! ## The transfer of a queued call -/

/-- Whether the source of a queued transfer resolves and its new path is short enough: the
first part of `State.deliveryChecks`. -/
def transferOk (s : State) (x : Option QueuedTransfer) : Bool :=
  x.all fun v => isOk ((s.caps.resolveHandle (s.processOf v.source) (handleOf v.source)
    (.source v.rights.toNat)).bind fun y => s.caps.newPath (s.processOf v.source) y.1 y.2)

private theorem transferOk_some {v : QueuedTransfer} {X}
    (h : s.caps.resolveHandle (s.processOf v.source) (handleOf v.source)
      (.source v.rights.toNat) = X) : transferOk s (some v) =
        isOk (X.bind fun y => s.caps.newPath (s.processOf v.source) y.1 y.2) := h ▸ rfl

/-- The checks of the delivery of a queued call, with their two errors. -/
theorem deliveryChecks_eq (hK : TransfersKept s) {j : Nat} (hj : j < s.threadCapacity)
    (hq : (s.replyAt j).call = .queued) : s.deliveryChecks j =
      if transferOk s (s.replyAt j).transfer = true then
        if MAX_LOAN_DEPTH < s.loanDepth j (s.threadRef j) then .error .loanDepth else .ok ()
      else .error .staleReference := by
  cases hx : (s.replyAt j).transfer with
  | none => simp only [State.deliveryChecks, hx]; rfl
  | some v =>
    obtain ⟨h1, h2⟩ := transfer_error hK hj hq hx
    simp only [State.deliveryChecks, hx]
    cases hr : s.caps.resolveHandle (s.processOf v.source) (handleOf v.source)
      (.source v.rights.toNat) with
    | error e => rw [h1 e hr, transferOk_some hr]; rfl
    | ok y =>
      obtain ⟨i, y⟩ := y
      rw [show transferOk s (some v) = isOk (s.caps.newPath (s.processOf v.source) i y) from
        transferOk_some hr]
      dsimp only
      cases hn : s.caps.newPath (s.processOf v.source) i y with
      | error e => rw [h2 i y e hr hn]; rfl
      | ok _ => rfl

/-- The entry of a source that resolves is that of its reference, whatever the generation
there, of which the handle keeps 48 bits. -/
private theorem source_entry {a : Capabilities.State} {p : ObjectRef} {r : EntryRef}
    {k : Capabilities.Checks} {i : Nat} {y : Entry}
    (h : a.resolveHandle p (handleOf r) k = .ok (i, y)) (hp : p.slot = r.process) :
    a.entryOf r = y := by
  obtain ⟨hi, -, he, -⟩ := resolveHandle_ok h
  have hs : i = r.slot.toNat := by
    have := r.slot.toNat_lt
    rw [hi, handleOf, Capabilities.Handle.slot, Capabilities.Handle.make, UInt64.toNat_ofNat',
      Capabilities.HANDLE_SLOTS]
    omega
  unfold Capabilities.State.entryOf Capabilities.State.deref?
  rw [← hp, ← hs, he]; rfl

private theorem newPath_isOk (a : Capabilities.State) (p : ObjectRef) (i : Nat) (y : Entry) :
    isOk (a.newPath p i y) = decide ((y.path.filter a.live).length < MAX_DEPTH) := by
  show isOk (if MAX_DEPTH < (y.path.filter a.live).length + 1 then _ else _) = _
  by_cases hl : (y.path.filter a.live).length < MAX_DEPTH
  · rw [ite_eq_right (Nat.not_lt.2 hl)]; exact (decide_eq_true hl).symm
  · rw [ite_eq_left (Nat.lt_succ_of_le (Nat.not_lt.1 hl))]; exact (decide_eq_false hl).symm

/-- `check_again`: each error of the capabilities is a source that is gone. The process of
the source has the pool number of `receiver`, which no check reads. -/
theorem check_again_spec (hU : Usize64) (hC : Caps.StateRepr T t ws B s.caps)
    (receiver : objects.ObjectRef) (x : Option ipc.QueuedTransfer)
    (hx : ∀ v, x.map queuedTransferOf = some v →
      Capabilities.Rights.wellFormed v.rights.toNat = true) :
    ipc.transfers.check_again T t ws receiver x ⦃ r t' back => TableKept t t' back ∧
      r = if transferOk s (x.map queuedTransferOf) = true then .Ok ()
        else .Err .StaleReference ⦄ := by
  rcases x with _ | v
  · exact spec_of_eq rfl ⟨tableKept_refl t, rfl⟩
  have hp : SamePlace (refOf ⟨receiver.pool, v.source.process, v.source.epoch⟩)
      (s.processOf (entryRefOf v.source)) := ⟨rfl, rfl⟩
  obtain ⟨r, hr, h⟩ := spec_iff.1 (tables_check_source_spec hU hC
    ⟨receiver.pool, v.source.process, v.source.epoch⟩ (handleIn v.source)
    (UScalar.cast .U8 v.rights))
  rw [rights_val (hx _ rfl), word64_handle_of, hp.resolveHandle] at h
  have hd := tables_check_depth_eq hU hC v.source
  unfold ipc.transfers.check_again
  simp only [process_of_eq, handle_of_eq, lift, hr, bind_ok]
  generalize hX : s.caps.resolveHandle (s.processOf (entryRefOf v.source))
    (handleOf (entryRefOf v.source)) (.source (word64 v.rights).toNat) = X at h
  rcases r with z | e <;> rcases X with _ | ⟨i, y⟩ <;> try exact False.elim h
  · rw [source_entry hX rfl] at hd
    rw [show transferOk s ((some v).map queuedTransferOf) = isOk (s.caps.newPath _ i y) from
      transferOk_some (v := queuedTransferOf v) hX, newPath_isOk]
    simp only [hd]
    by_cases hl : (y.path.filter s.caps.live).length < MAX_DEPTH <;>
      simp only [hl, ↓reduceIte, bind_ok, decide_true, decide_false, Bool.false_eq_true] <;>
      exact spec_of_eq rfl ⟨tableKept_refl t, rfl⟩
  · rw [show transferOk s ((some v).map queuedTransferOf) = false from
      transferOk_some (v := queuedTransferOf v) hX]
    exact spec_of_eq rfl ⟨tableKept_refl t, rfl⟩

/-! ## The receiver that waits, and the depth of the loan -/

/-- What the receiver of the endpoint named in its reply record, for a call that does not
end at once. -/
def receiverFor (I : ipc.Ipc) (c : ipc.IpcCopies) (e : ipc.Endpoint) (o : Option waits.Outcome) :
    Option ipc.Receiver :=
  if o.isSome then none else e.receiver.bind fun j => (rawReply I c j.val).receive

theorem receiver_of_eq (h : ShapedPlaces c.reply_places) (e : ipc.Endpoint)
    (o : Option waits.Outcome) : ipc.delivery.receiver_of I c e o = ok (receiverFor I c e o) := by
  unfold ipc.delivery.receiver_of receiverFor
  cases o <;> cases e.receiver <;> simp only [reply_at_eq h, bind_ok] <;> rfl

/-- The receiver of the state is that of the code, whose record holds the two slots. The
rest of the record is `PartyRepr`. -/
theorem receiverFor_receiver (ht : ThreadsStand (viewOf I c w wc q) s) (hR : ReceiverWaits s)
    {i : Nat} (hi : i < s.table.capacity .endpoint) {e : ipc.Endpoint}
    (he : endpointVal e = s.endpointAt i) :
    match (s.endpointAt i).receiver with
    | none => receiverFor I c e none = none
    | some v => ∃ r, receiverFor I c e none = some r ∧ (rawReply I c v).receive = some r ∧
        (s.replyAt v).slots = some (word64 r.reply, word64 r.transfer) := by
  have hv : e.receiver.map (·.val) = (s.endpointAt i).receiver := congrArg Endpoint.receiver he
  unfold receiverFor
  generalize hg : (s.endpointAt i).receiver = o at hv ⊢
  cases hr : e.receiver with
  | none => rw [hr] at hv; subst hv; exact rfl
  | some j =>
    rw [hr] at hv; subst hv
    have hs : (s.replyAt j.val).slots.isSome = true := (hR i hi _ hg).2.2
    have hc : (clear (s.replyAt j.val)).slots = (s.replyAt j.val).slots := by
      unfold clear; split <;> rfl
    have hx := (congrArg ReplyRecord.slots (ht.slot j.val).reply).trans hc
    unfold readReply at hx
    split at hx
    · have hx : (rawReply I c j.val).receive.map (fun v => (word64 v.reply, word64 v.transfer)) =
        (s.replyAt j.val).slots := hx
      cases ho : (rawReply I c j.val).receive with
      | none => rw [ho] at hx; rw [← hx] at hs; exact (Bool.false_ne_true hs).elim
      | some r => rw [ho] at hx; exact ⟨r, ho, ho, hx.symm⟩
    · rw [← hx] at hs; exact (Bool.false_ne_true hs).elim

/-- `loan_depth` on every path: nothing without a receiver, else the check of the ledger with its
error. -/
theorem loan_depth_eq (r : objects.ObjectRef) (x : Option ipc.Receiver) :
    ipc.delivery.loan_depth l t r x = (do
      let y ← match x with
        | none => ok (core.result.Result.Ok ())
        | some _ => ledger.check_loan_depth l t r
      ok (mapResult id lentError y, t, fun z => { z with
        capacities := t.capacities, first := t.first, directory := t.directory,
        counts := t.counts, kernel := t.kernel })) := by
  cases x with
  | none => simp only [ipc.delivery.loan_depth, bind_ok]; rfl
  | some _ => simp only [ipc.delivery.loan_depth, lent_eq, bind_ok]

/-- `loan_depth` for a live caller: without a receiver there is no loan. -/
theorem loan_depth_spec (h : LedgerStands l t s) (hT : SameLive t s .thread)
    {r : objects.ObjectRef} (hr : s.liveThread (refOf r) = true) (x : Option ipc.Receiver) :
    ipc.delivery.loan_depth l t r x ⦃ y t' back => TableKept t t' back ∧
      y = if x.isSome = true ∧ MAX_LOAN_DEPTH < s.loanDepth r.slot.val (refOf r) then
          .Err .LoanDepth
        else .Ok () ⦄ := by
  unfold ipc.delivery.loan_depth
  cases x with
  | none => exact spec_of_eq rfl ⟨tableKept_refl t, by simp⟩
  | some v =>
    simp only [h.loan_depth hT hr, lent_eq, bind_ok]
    refine spec_of_eq rfl ⟨tableKept_refl t, ?_⟩
    by_cases hd : MAX_LOAN_DEPTH < s.loanDepth r.slot.val (refOf r) <;>
      simp [hd, mapResult, lentError]

/-! ## The checks of a queued call -/

section Queued

variable (hU : Usize64) (hP : Parts I c w wc q l t ws B s) (hT : tableOf t = s.table)
  (hC : Caps.StateRepr T t ws B s.caps) (ho : s.table.WellFormed) (hK : TransfersKept s)
include hU hP hT hC ho hK

/-- `check` is `State.deliveryChecks`, with the two errors that `AfterRefusals.next` takes. -/
theorem delivery_check_spec {j : U32} (hq : (s.replyAt j.val).call = .queued)
    (process : objects.ObjectRef) :
    ipc.delivery.check I c T l t ws j process ⦃ r t' back => TableKept t t' back ∧
      match r with
      | .Ok _ => s.deliveryChecks j.val = .ok ()
      | .Err x => ∃ e, s.deliveryChecks j.val = .error e ∧
          (e = .staleReference ∧ x = .StaleReference ∨ e = .loanDepth ∧ x = .LoanDepth) ⦄ := by
  obtain ⟨hl, hr, hv⟩ := (hP.threads.slot j.val).calling
    (by rw [show (s.threadAt j.val).reply.call = .queued from hq]; nofun)
  have hr : refOf (rawReply I c j.val).thread = s.threadRef j.val := hr
  have hj : j.val < s.threadCapacity := slot_lt hl
  have hn : (rawReply I c j.val).thread.slot.val = j.val := by
    rw [← refOf_slot_toNat, hr, threadRef_slot hj]
  have hx : (rawReply I c j.val).transfer.map queuedTransferOf = (s.replyAt j.val).transfer := by
    have hc : clear (s.replyAt j.val) = s.replyAt j.val := ite_eq_left hq
    exact congrArg ReplyRecord.transfer (hv.trans hc)
  obtain ⟨⟨r, t', back⟩, h1, hk⟩ := spec_iff.1 (check_again_spec hU hC process
    (rawReply I c j.val).transfer (by rw [hx]; exact (hK _ hj hq).1))
  obtain ⟨⟨ht, hb⟩, h⟩ : TableKept t t' back ∧ r = _ := hk
  rw [hx] at h
  subst ht h
  have hd := hP.ledger.loan_depth (r := (rawReply I c j.val).thread) (fun r => by rw [hT])
    (by rw [hr]; exact liveThread_threadRef (wf_numberNat_lt ho _) hl)
  rw [hn, hr] at hd
  have he := deliveryChecks_eq hK hj hq
  unfold ipc.delivery.check
  simp only [reply_at_eq hP.ipcHeld.replies, bind_ok, h1, uncurry_apply_pair]
  cases hs : transferOk s (s.replyAt j.val).transfer
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
    simp only [Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err, bind_ok]
    exact spec_of_eq rfl ⟨tableKept_wrap ⟨rfl, hb⟩, _, he, .inl ⟨rfl, rfl⟩⟩
  · simp only [hs, ↓reduceIte] at he
    simp only [↓reduceIte, branch_ok, bind_ok, hd]
    have hb' := tableKept_wrap (tableKept_comp ⟨rfl, hb⟩ (tableKept_refl _))
    by_cases hm : MAX_LOAN_DEPTH < s.loanDepth j.val (s.threadRef j.val) <;>
      simp only [hm, ↓reduceIte] at he ⊢
    · exact spec_of_eq rfl ⟨hb', _, he, .inr ⟨rfl, rfl⟩⟩
    · exact spec_of_eq rfl ⟨hb', he⟩

/-- The loop with `n` calls left, from the thread `o`, for its body `F`. The table stays that of
the call, and the borrow that the loop carries gives back the slices. -/
private theorem any_passes_loop_spec (process : objects.ObjectRef) (threads : U64) {F : _ → _}
    (hF : ∀ b x o k, F (b, x, o, k) =
      ipc.delivery.any_passes_loop.body t I c w wc T l ws process threads b x o k) (n : Nat) :
    ∀ b (o : Option U32) (k : U64),
      (∀ x, b x = (x.processes, x.threads, x.endpoints, x.notifications, x.device_grants,
        x.capability_tables)) →
      threads.val - k.val = n →
      (∀ j ∈ s.queueFrom n (o.map (·.val)),
        (s.replyAt j).call = .queued ∧ (s.waitAt j).kind ≠ .none) →
      loop F (b, t, o, k) ⦃ r t' back => TableKept t t' back ∧
        r = (s.queueFrom n (o.map (·.val))).any fun j => isOk (s.deliveryChecks j) ⦄ := by
  induction n with
  | zero =>
    intro b o k hb hn _
    obtain rfl := funext hb
    have hlt : ¬k < threads := Nat.not_lt.2 (Nat.le_of_sub_eq_zero hn)
    rw [loop, hF]
    simp only [ipc.delivery.any_passes_loop.body, hlt, ↓reduceIte, bind_ok]
    exact spec_of_eq rfl ⟨⟨rfl, fun _ => rfl⟩, by cases o <;> rfl⟩
  | succ n ih =>
    intro b o k hb hn hm
    obtain rfl := funext hb
    have hlt : k < threads := show k.val < threads.val by omega
    rw [loop, hF]
    cases o with
    | none =>
      simp only [ipc.delivery.any_passes_loop.body, hlt, ↓reduceIte, bind_ok]
      exact spec_of_eq rfl ⟨⟨rfl, fun _ => rfl⟩, rfl⟩
    | some j =>
      have hl : s.queueFrom (n + 1) ((some j).map (·.val)) =
        j.val :: s.queueFrom n (s.waitAt j.val).next := rfl
      rw [hl] at hm ⊢
      obtain ⟨hq, hw⟩ := hm _ List.mem_cons_self
      obtain ⟨⟨r, t', back⟩, hr, hk⟩ :=
        spec_iff.1 (delivery_check_spec hU hP hT hC ho hK hq process)
      obtain ⟨⟨ht, hb⟩, h⟩ : TableKept t t' back ∧ _ := hk
      simp only [ipc.delivery.any_passes_loop.body, hlt, ↓reduceIte, hr, bind_ok,
        uncurry_apply_pair, List.any_cons]
      rcases r with _ | e
      · simp only [bind_ok]
        refine spec_of_eq rfl ⟨⟨ht, fun x => by simp only [hb _]⟩, ?_⟩
        simp only [show s.deliveryChecks j.val = .ok () from h, isOk, Bool.true_or]
      · obtain ⟨y, hy, -⟩ := h
        obtain ⟨m, hm', hv⟩ := spec_iff.1 (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
        have hv : m.val = k.val + 1 := hv
        have hx : (rawWait w wc j.val).queue.next.map (·.val) = (s.waitAt j.val).next :=
          congrArg WaitRecord.next ((hP.threads.slot j.val).queued hq hw).2
        simp only [queue_eq hP.waitsHeld.shaped.1, hm', bind_ok, hy, isOk, Bool.false_or]
        subst ht
        rw [← hx] at hm ⊢
        exact ih _ _ m (fun x => by simp only [hb x]) (by omega)
          fun j hj => hm j (List.mem_cons_of_mem _ hj)

/-- `any_passes` on a live endpoint: whether a receive would not block. -/
theorem any_passes_spec (hQ : s.QueuesLinked) {r : objects.ObjectRef}
    (hr : isOk (s.table.resolve (refOf r) .endpoint) = true) (process : objects.ObjectRef) :
    ipc.delivery.any_passes I c w wc T l t ws r process ⦃ b t' back => TableKept t t' back ∧
      b = !s.receiveBlocks r.slot.val ⦄ := by
  obtain ⟨n, hn, hv⟩ := spec_iff.1 (thread_capacity_spec (t := t) (by rw [hT]; exact ho))
  have hv : n.val = s.threadCapacity := by rw [hv, hT]; rfl
  have he : (endpointFor I c r).first.map (·.val) = (s.endpointAt r.slot.val).first :=
    congrArg Endpoint.first (hP.endpoints.endpointFor hr).2
  have hq := queueOk_of_linked (hQ.1 _ (endpoint_reads hr).2.2.1)
  have hl : s.queueFrom n.val ((endpointFor I c r).first.map (·.val)) = s.queue r.slot.val := by
    rw [hv, he]; rfl
  unfold ipc.delivery.any_passes ipc.delivery.any_passes_loop
  simp only [counts_eq, hn, endpoint_of_eq hP.ipcHeld.endpoints, bind_ok]
  refine spec_mono (any_passes_loop_spec hU hP hT hC ho hK process n ?_ n.val _ _ 0#u64 ?_
    (by simp) ?_) ?_
  · exact fun _ _ _ _ => rfl
  · exact fun _ => rfl
  · rw [hl]
    exact fun j hj => ⟨(hq.queued j hj).1, by rw [(hq.queued j hj).2.1]; nofun⟩
  rintro ⟨b, t', back⟩ ⟨hk, hb⟩
  refine ⟨hk, hb.trans ?_⟩
  rw [hl, State.receiveBlocks]
  simp only [List.not_all_eq_any_not, Bool.not_not]

end Queued

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
