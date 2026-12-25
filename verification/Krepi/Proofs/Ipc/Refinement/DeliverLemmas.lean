module

public import Krepi.Proofs.Ipc.Refinement.CapsPartLemmas
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapWritesLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.Refinement.CapsPlacingLemmas
import Krepi.Proofs.Ipc.Refinement.CapsTransferLemmas
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Objects.PropertiesLemmas

/-!
# IPC: the delivery of a call

`ipc.transfers.commit` and `ipc.delivery.deliver`. The equations
`transfers_commit_eq` and `deliver_eq` give each on every path by the functions of
the capabilities and of the ledger that it calls, whose errors it carries.
`DeliverReady` holds what `call` and `receive` know before the first write: under
it `State.deliver` succeeds, and `deliver_spec` gives the same of the code, for a
receiver that runs as for one that waits.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Ipc Krepi.Statements Krepi.Statements.Ipc
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities.State (installKeys)
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Statements.Ipc.Objects (kindOf refOf tableOf)
open Krepi.Statements.Ipc.Caps (entryRefOf modeOf)
open Krepi.Proofs.Capabilities.Refinement (Occupied)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (SamePlace handleIn)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (branch_ok branch_err from_residual_err exc_ok_bind)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (Sized deliver_ready ledger_reads lentLedger)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c c₀ : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {C : capabilities.Tables} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {th : objects.ObjectRef} {v : ipc.Receiver} {s S : State}

/-! ## The functions on every path -/

/-- `transfers::commit`: without a transfer the handle 0 and no write, else `reserve` with its
error and `commit` with its. -/
theorem transfers_commit_eq (x : Option ipc.QueuedTransfer) :
    ipc.transfers.commit C t ws x v = match x with
      | none => ok (.Ok 0#u64, C, t, reborrow t id, ws)
      | some y => (do
        let (r, C₁, ws₁) ← capabilities.Tables.reserve C t ws
          ⟨v.party.process.pool, y.source.process, y.source.epoch⟩ (handleIn y.source) y.rights
          y.mode v.party.process v.transfer
        match r with
        | .Ok z => do
          let (r', C₂, ws₂) ← capabilities.Tables.commit C₁ t ws₁ z
          ok (mapResult id .Capability r', C₂, t, reborrow t id, ws₂)
        | .Err e => ok (.Err (.Capability e), C₁, t, reborrow t id, ws₁)) := by
  cases x with
  | none => rfl
  | some y =>
    simp only [ipc.transfers.commit, process_of_eq, handle_of_eq, bind_ok, filled_eq]
    rfl

/-- The five values of a delivery: the handles `a` and `b`, the badge and the words of `x`. -/
def deliveredValues (a b : U64) (x : ipc.Reply) : Std.Array U64 5#usize :=
  Std.Array.make 5#usize
    [a, x.badge, x.message.val.getD 0 0#u64, x.message.val.getD 1 0#u64, b]

/-- `deliver` of the call in the record `x`: the reply capability, the transfer and the loan,
each with its error, before the two reply records. -/
theorem deliver_eq (h : ShapedPlaces c.reply_places) {x : ipc.Reply} (hx : replyFor I c th = x) :
    ipc.delivery.deliver I c C l t ws th v = (do
      let (r, C₁, ws₁) ← capabilities.Tables.install C t ws v.party.process v.reply .Reply th 1#u64
        x.generation
      match r with
      | .Err e => ok (.Err (.Capability e), c, C₁, l, t, reborrow t id, ws₁)
      | .Ok a => do
        let (r, C₂, t₂, b₂, ws₂) ← ipc.transfers.commit C₁ t ws₁ x.transfer v
        match r with
        | .Err e => ok (.Err e, c, C₂, l, t₂, reborrow t b₂, ws₂)
        | .Ok b => do
          let (r, l', ws₃) ← ledger.lend l t₂ ws₂ th v.party.thread
          match r with
          | .Err e =>
            ok (.Err (lentError e), c, C₂, l', t₂, reborrow t fun y => b₂ (reborrow t₂ id y), ws₃)
          | .Ok _ => do
            let (_, ws₄) ← objects.write_set.WriteSet.stage ws₃ t₂ (.Slot .Thread th.slot)
            let (_, ws₅) ← objects.write_set.WriteSet.stage ws₄ t₂
              (.Slot .Thread v.party.thread.slot)
            let c₁ ← ipc.copies.set_reply c (withoutCall x .Delivered)
            let y ← ipc.copies.reply_of I c₁ v.party.thread
            let c₂ ← ipc.copies.set_reply c₁ { y with receive := none, serving := some th.slot }
            ok (.Ok (deliveredValues a b x), c₂, C₂, l', t₂,
              reborrow t fun y => b₂ (reborrow t₂ id y), ws₅)) := by
  have hc : UScalar.cast .U64 capabilities.Rights.REPLY = 1#u64 := by
    unfold capabilities.Rights.REPLY; rfl
  have h0 : Array.index_usize x.message 0#usize = ok (x.message.val.getD 0 0#u64) :=
    CopiesLemmas.read_getD x.message (by scalar_tac) 0#u64
  have h1 : Array.index_usize x.message 1#usize = ok (x.message.val.getD 1 0#u64) :=
    CopiesLemmas.read_getD x.message (by scalar_tac) 0#u64
  simp only [ipc.delivery.deliver, reply_of_eq h, hx, lift, hc, bind_ok]
  congr 1
  funext ⟨r, C₁, ws₁⟩
  cases r with
  | Err e =>
    simp only [uncurry_apply_pair, filled_eq, mapResult, bind_ok, branch_err, from_residual_err]
    rfl
  | Ok a =>
    simp only [uncurry_apply_pair, filled_eq, mapResult, bind_ok, branch_ok]
    congr 1
    funext ⟨r, C₂, t₂, b₂, ws₂⟩
    cases r with
    | Err e => simp only [uncurry_apply_pair, bind_ok, branch_err, from_residual_err]; rfl
    | Ok b =>
      simp only [uncurry_apply_pair, bind_ok, branch_ok]
      congr 1
      funext ⟨r, l', ws₃⟩
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair, lent_eq, mapResult, bind_ok, branch_err, from_residual_err]
        rfl
      | Ok _ =>
        simp only [uncurry_apply_pair, lent_eq, mapResult, bind_ok, branch_ok, thread_key_eq,
          without_call_eq, h0, h1]
        rfl

/-! ## What the callers know -/

/-- What `call` and `receive` know of a delivery before the first write: of the call of thread
slot `c` with the transfer `x` to thread slot `r` of the process `rp`, into its slots `slots`. -/
structure DeliverReady (s : State) (c r : Nat) (rp : ObjectRef) (slots : UInt64 × UInt64)
    (x : Option QueuedTransfer) : Prop where
  formed : s.caps.WellFormed
  holds : s.caps.Holds
  objects : s.caps.objects.WellFormed
  process : Occupied s.caps rp
  quota : QuotaRoom s.caps rp (if x.isSome then 2 else 1)
  slot : slots.1.toNat < s.caps.slots ∧ s.caps.checkTarget rp slots.1.toNat = .ok ()
  transfer : ∀ y, x = some y → slots.1 ≠ slots.2 ∧ slots.2.toNat < s.caps.slots ∧
    s.caps.checkTarget rp slots.2.toNat = .ok () ∧
    Krepi.Spec.Capabilities.Rights.wellFormed y.rights.toNat = true ∧
    ∃ i e z, s.caps.resolveHandle (s.processOf y.source) (handleOf y.source)
      (.source y.rights.toNat) = .ok (i, e) ∧ s.caps.newPath (s.processOf y.source) i e = .ok z
  loans : s.ledger.LoansMatch
  calls : s.LoansFollowCalls
  serving : s.ServingMatches
  apart : r ≠ c
  caller : (s.replyAt c).call ≠ .delivered
  idle : (s.replyAt r).call ≠ .delivered ∧ (s.replyAt r).serving = none
  depth : s.loanDepth c (s.threadRef c) ≤ MAX_LOAN_DEPTH

/-- The keys of the capability side of a delivery. -/
abbrev deliverItems (s : State) (c : Nat) (cr : ObjectRef) (r : Nat) (rp : ObjectRef)
    (slots : UInt64 × UInt64) (x : Option QueuedTransfer) : List Krepi.Spec.Objects.Key :=
  capsKeys (Key.capsKeys (s.deliverKeys c cr r rp slots x))

theorem deliverItems_eq {k r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64}
    {x : Option QueuedTransfer} {A : Krepi.Spec.Capabilities.State} {a b : UInt64}
    {ks : List Krepi.Spec.Capabilities.Key} (h : deliverCaps s.caps s.processOf rp cr slots
      (s.replyAt k).generation x = .ok (A, a, b, ks)) :
    deliverItems s k cr r rp slots x = capsKeys ks := by
  simp only [deliverItems, State.deliverKeys, h, Key.capsKeys, List.filterMap_cons,
    List.filterMap_map]
  exact congrArg capsKeys List.filterMap_some

/-- The lengths of the lists of a state, from the relation. -/
theorem sized_of_parts (h : Parts I c w wc q l t ws B s) : Sized s :=
  ⟨h.threads.len, h.endpoints.len, h.ledger.loans, h.ledger.repr.length_eq.trans (by
    show (tableOf t).capacity .thread = s.caps.objects.capacity .thread
    rw [← h.objects]
    simp only [Krepi.Spec.Objects.ObjectTable.capacity,
      (Krepi.Proofs.Objects.props_result_caps B (tableOf t)).1]),
    (ledger_reads h.ledger.pools).2.2⟩

private theorem capsKeys_append (a b : List Krepi.Spec.Capabilities.Key) :
    capsKeys (a ++ b) = capsKeys a ++ capsKeys b := List.map_append

/-- `transfers::commit` of a transfer whose reservation and commit succeed. -/
theorem transfers_commit_spec (hU : Usize64) {a a₁ a₂ : Krepi.Spec.Capabilities.State}
    (hC : Caps.StateRepr C t ws B a) (hw : a.WellFormed) (hh : a.Holds) {p o : ObjectRef}
    (ho : Occupied a p) (hp : SamePlace p (refOf v.party.process)) {y : ipc.QueuedTransfer}
    (hq : SamePlace o (refOf ⟨v.party.process.pool, y.source.process, y.source.epoch⟩))
    {res : Krepi.Spec.Capabilities.EntryRef} {hd : UInt64}
    (h1 : a.reserve o (handleOf (entryRefOf y.source)) (word64 y.rights) (modeOf y.mode) p
      (word64 v.transfer) = .ok (a₁, res))
    (hw₁ : a₁.WellFormed) (hh₁ : a₁.Holds) (hn : 1 ≤ a₁.objects.first.toNat)
    (h2 : a₁.commit res = .ok (a₂, hd)) {K K' : List Krepi.Spec.Capabilities.Key}
    (hK : a.reserveKeys o (handleOf (entryRefOf y.source)) p (word64 v.transfer) = K)
    (hK' : a₁.commitKeys res = K') (hR : Room B (capsKeys (K ++ K')) 0) :
    ∃ b C' ws' B', ipc.transfers.commit C t ws (some y) v =
        ok (.Ok b, C', t, reborrow t id, ws') ∧ word64 b = hd ∧ Caps.StateRepr C' t ws' B' a₂ ∧
      Grown t ws ws' B B' (capsKeys (K ++ K')) (capsKeys (K ++ K')) := by
  subst hK'
  have hb := Buffered.of_caps hC
  rw [capsKeys_append] at hR
  obtain ⟨hE, -, -, -, -, -, -, hN, -⟩ := hh
  obtain ⟨-, -, -, hL₁, -, hP₁, hA₁, hN₁, hV₁, -⟩ := hh₁
  have e1 : a.reserve (refOf ⟨v.party.process.pool, y.source.process, y.source.epoch⟩)
      (word64 (handleIn y.source)) (word64 y.rights) (modeOf y.mode) (refOf v.party.process)
      (word64 v.transfer) = .ok (a₁, res) := by
    rw [word64_handle_of, ← hq.reserve hp]; exact h1
  have k1 : a.reserveKeys (refOf ⟨v.party.process.pool, y.source.process, y.source.epoch⟩)
      (word64 (handleIn y.source)) (refOf v.party.process) (word64 v.transfer) = K := by
    rw [word64_handle_of, ← hq.reserveKeys hp, hK]
  have m1 : .record p.slot.toNat ∈ K := by
    rw [← hK]
    obtain ⟨-, -, si, se, _, _, _, hs, -⟩ := Krepi.Proofs.Capabilities.ReserveLemmas.reserve_ok h1
    exact CapsLemmas.record_mem_reserveKeys
      (Krepi.Proofs.Capabilities.CapWritesLemmas.child_some hs)
  obtain ⟨⟨r, C₁, ws₁⟩, he, hW⟩ := spec_iff.1 (CapsLemmas.tables_reserve_spec hU C t ws B a
    ⟨v.party.process.pool, y.source.process, y.source.epoch⟩ (handleIn y.source) y.rights y.mode
    v.party.process v.transfer hC (by
      rw [k1]
      exact hb.roomFor (Room.mono hR (fun _ hk => .inr (List.mem_append_left _ hk))
        (Nat.le_refl 0)) m1 _) hw hN hE (hp.eq (Occupied a) (fun _ _ => rfl) ▸ ho))
  rw [k1, e1] at hW
  obtain ⟨z, B₁, rfl, rfl, hC₁, g₁⟩ := Grown.of_wrote (a := a) hb hW m1
  obtain ⟨e, hc, -⟩ := Krepi.Proofs.Capabilities.CommitLemmas.commit_ok h2
  have m2 := CapsLemmas.key_mem_commitKeys hc
  obtain ⟨⟨r, C₂, ws₂⟩, he₂, hW₂⟩ := spec_iff.1 (CapsLemmas.tables_commit_spec hU hC₁ z
    (g₁.buffered.roomFor (g₁.room (M := []) (m := 0) hR
      (fun _ hk => .inr (.inl (List.mem_append_left _ hk)))
      (fun _ hk => .inr (.inl (List.mem_append_right _ hk))) (Nat.le_refl 0)) m2 _)
    hw₁ hN₁ hL₁ hP₁ hV₁ hA₁ hn)
  rw [h2] at hW₂
  obtain ⟨b, B₂, rfl, hb₂, hC₂, g₂⟩ := Grown.of_wrote (a := a₁) g₁.buffered hW₂ m2
  refine ⟨b, C₂, ws₂, B₂, ?_, hb₂, hC₂, by rw [capsKeys_append]; exact g₁.trans g₂⟩
  rw [transfers_commit_eq]
  simp only [he, he₂, bind_ok, uncurry_apply_pair, mapResult, id_eq]

/-- The capability side of a delivery: the code follows `deliverCaps`, which succeeds. -/
theorem delivery_caps (hU : Usize64) (hC : Caps.StateRepr C t ws B s.caps)
    (hl : s.liveThread (refOf th) = true) {k j : Nat} {rp : ObjectRef} {g : U64}
    {x : Option ipc.QueuedTransfer}
    (hr : DeliverReady s k j rp (word64 v.reply, word64 v.transfer) (x.map queuedTransferOf))
    (hp : SamePlace rp (refOf v.party.process)) (hg : word64 g = (s.replyAt k).generation)
    (hR : Room B (deliverItems s k (refOf th) j rp (word64 v.reply, word64 v.transfer)
      (x.map queuedTransferOf)) 0) :
    ∃ a C₁ ws₁ b C₂ ws₂ B₂ A ks,
      capabilities.Tables.install C t ws v.party.process v.reply .Reply th 1#u64 g =
        ok (.Ok a, C₁, ws₁) ∧
      ipc.transfers.commit C₁ t ws₁ x v = ok (.Ok b, C₂, t, reborrow t id, ws₂) ∧
      deliverCaps s.caps s.processOf rp (refOf th) (word64 v.reply, word64 v.transfer)
        (s.replyAt k).generation (x.map queuedTransferOf) = .ok (A, word64 a, word64 b, ks) ∧
      Caps.StateRepr C₂ t ws₂ B₂ A ∧ Grown t ws ws₂ B B₂ (capsKeys ks) (capsKeys ks) := by
  have hb := Buffered.of_caps hC
  have hcr : ∃ sl, s.caps.objects.resolve (refOf th) .thread = .ok sl := by
    unfold State.liveThread State.table at hl
    split at hl <;> [exact ⟨_, ‹_›⟩; cases hl]
  obtain ⟨c1, rh, hi, w1, h1, S1, ht⟩ := CapsLemmas.deliverCaps_succeeds
    (g := (s.replyAt k).generation) (f := s.processOf) hr.formed hr.holds hr.objects hr.process
    hcr hr.quota hr.slot.1 hr.slot.2 hr.transfer
  have hi' : s.caps.install (refOf v.party.process) (word64 v.reply) (kindOf .Reply) (refOf th)
      (word64 1#u64) (word64 g) = .ok (c1, rh) := by rw [← hp.install, hg]; exact hi
  have hk : installKeys (refOf v.party.process) (word64 v.reply) (kindOf .Reply) (refOf th) =
      installKeys rp (word64 v.reply) .reply (refOf th) := by rw [← hp.installKeys]; rfl
  have hm := CapsLemmas.record_mem_installKeys (o := rp) (r := refOf th) (slot := word64 v.reply)
    (k := .reply)
  have step (hR : Room B (capsKeys (installKeys rp (word64 v.reply) .reply (refOf th))) 0) :
      ∃ a C₁ ws₁ B₁, capabilities.Tables.install C t ws v.party.process v.reply .Reply th 1#u64
        g = ok (.Ok a, C₁, ws₁) ∧ word64 a = rh ∧ Caps.StateRepr C₁ t ws₁ B₁ c1 ∧
      let K := capsKeys (installKeys rp (word64 v.reply) .reply (refOf th))
      Grown t ws ws₁ B B₁ K K := by
    obtain ⟨⟨r, C₁, ws₁⟩, he, hW⟩ := spec_iff.1 (CapsLemmas.tables_install_spec hU C t ws B s.caps
      v.party.process v.reply .Reply th 1#u64 g hC (by rw [hk]; exact hb.roomFor hR hm _) hr.formed
      hr.holds.2.2.2.2.2.2.2.1)
    rw [hk, hi'] at hW
    obtain ⟨a, B₁, rfl, ha, hC₁, g₁⟩ := Grown.of_wrote (a := s.caps) hb hW hm
    exact ⟨a, C₁, ws₁, B₁, he, ha, hC₁, g₁⟩
  cases x with
  | none =>
    have hd : deliverCaps s.caps s.processOf rp (refOf th) (word64 v.reply, word64 v.transfer)
      (s.replyAt k).generation none = .ok (c1, rh, 0, _) := ht
    obtain ⟨a, C₁, ws₁, B₁, he, rfl, hC₁, g₁⟩ := step
      (Eq.mp (congrArg (Room B · 0) (deliverItems_eq (r := j) hd)) hR)
    exact ⟨a, C₁, ws₁, 0#u64, C₁, ws₁, B₁, c1, _, he, transfers_commit_eq none, hd, hC₁, g₁⟩
  | some y =>
    obtain ⟨c2, res, c3, td, h2, w2, h2', S2, h3, hd⟩ := ht
    replace hR := Eq.mp (congrArg (Room B · 0) (deliverItems_eq (r := j) hd)) hR
    rw [List.append_assoc, capsKeys_append] at hR
    obtain ⟨a, C₁, ws₁, B₁, he, rfl, hC₁, g₁⟩ := step (Room.mono hR
      (fun _ hk => .inr (List.mem_append_left _ hk)) (Nat.le_refl 0))
    obtain ⟨b, C₂, ws₂, B₂, he', rfl, hC₂, g₂⟩ := transfers_commit_spec (y := y) hU hC₁ w1 h1
      (CapsLemmas.occupied_sameSlots S1 hr.process) hp ⟨rfl, rfl⟩ h2 w2 h2'
      (S2.2.1 ▸ hr.objects.2.1) h3 rfl rfl (g₁.room (M := []) hR
        (fun _ hk => .inr (.inl (List.mem_append_left _ hk)))
        (fun _ hk => .inr (.inl (List.mem_append_right _ hk))) (Nat.le_refl 0))
    refine ⟨a, C₁, ws₁, b, C₂, ws₂, B₂, c3, _, he, he', hd, hC₂, ?_⟩
    rw [List.append_assoc, capsKeys_append]
    exact g₁.trans g₂

/-! ## The delivery -/

/-- The threads after a delivery from slot `k` to slot `j`, whose reply records are now `x` and
`y`: the relation, its clause on the receivers, and which records the code has replaced. -/
theorem deliver_stands {V : View} {k j : Nat} {R R₁ : Nat → ipc.Reply} {x x₁ y : ipc.Reply}
    (h : ThreadsStand V s) (hP : PoolsKept s.table S.table)
    (hn : S.threads.length = s.threads.length)
    (hS : ∀ i, S.threadAt i = if i = k then { s.threadAt k with reply := { s.replyAt k with
        call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none } }
      else if i = j then
        { s.threadAt j with reply := { s.replyAt j with serving := some k, slots := none } }
      else s.threadAt i)
    (hk : s.liveThread (refOf x.thread) = true) (hj : s.liveThread (refOf y.thread) = true)
    (ek : x.thread.slot.val = k) (ej : y.thread.slot.val = j) (hjk : j ≠ k)
    (hx : replyVal x = clear { s.replyAt k with
      call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none })
    (hy : replyVal y = clear { s.replyAt j with serving := some k, slots := none })
    (h₁ : R₁ = put V.reply k x₁) (hx₁ : x.receive = x₁.receive)
    (hR : R = put (put R₁ k x) j y) :
    ThreadsStand { V with reply := R } S ∧ (PartiesStand R₁ s → PartiesStand R S) ∧
      ∀ i, R i = V.reply i ∨ Own s i (R i).thread := by
  subst ek ej
  obtain ⟨rk, lk, ck, -⟩ := liveThread_reads hk
  obtain ⟨rj, lj, cj, -⟩ := liveThread_reads hj
  have ik := Nat.lt_of_lt_of_le ck h.le
  have ij := Nat.lt_of_lt_of_le cj h.le
  have ek : R x.thread.slot.val = x := by rw [hR, put_ne hjk.symm, put_self ik]
  have ej : R y.thread.slot.val = y := by rw [hR, put_self ij]
  have eo : ∀ i, i ≠ x.thread.slot.val → i ≠ y.thread.slot.val →
      R i = V.reply i ∧ R₁ i = V.reply i := fun i h1 h2 => by
    rw [hR, put_ne h2, put_ne h1, h₁, put_ne h1]; exact ⟨rfl, rfl⟩
  refine ⟨h.of_slots hP hn fun i _ => ?_, fun hp => .of_slots h hP hn fun i _ => ?_, fun i => ?_⟩
  · show SlotRepr V.sets _ _ (R i) _ _ _
    rw [hS]
    by_cases h1 : i = x.thread.slot.val
    · subst h1
      simp only [ek, ↓reduceIte]
      exact (h.slot _).setReply lk rk hx nofun
    · by_cases h2 : i = y.thread.slot.val
      · subst h2
        simp only [ej, h1, ↓reduceIte]
        exact (h.slot _).setReply lj rj hy id
      · rw [(eo i h1 h2).1, ite_eq_right h1, ite_eq_right h2]
        exact h.slot i
  · rw [hS]
    by_cases h1 : i = x.thread.slot.val
    · subst h1
      have hp := hp x.thread.slot.val
      rw [h₁, put_self ik] at hp
      simp only [ek, ↓reduceIte]
      exact hp.setReply hx₁ rfl
    · by_cases h2 : i = y.thread.slot.val
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact .none rfl
      · rw [(eo i h1 h2).1, ite_eq_right h1, ite_eq_right h2, ← (eo i h1 h2).2]
        exact hp i
  · by_cases h1 : i = x.thread.slot.val
    · subst h1; rw [ek]; exact .inr ⟨rk, hk⟩
    · by_cases h2 : i = y.thread.slot.val
      · subst h2; rw [ej]; exact .inr ⟨rj, hj⟩
      · exact .inl (eo i h1 h2).1

/-- `deliver` of the call of the thread `th` to the receiver `v`, against `State.deliver`. The
relation holds of the copies `c₀`; those of the call, `c`, may have the record `x` of the call
beside them, whose key need not be staged. -/
theorem deliver_spec (hU : Usize64) (h : Parts I c₀ w wc q l t ws B s)
    (hC : Caps.StateRepr C t ws B s.caps) (hT : SameLive t s .thread)
    (hk : s.liveThread (refOf th) = true) (hv : s.liveThread (refOf v.party.thread) = true)
    (hc : IpcHeld c (T th.slot.val :: B.keys)) (he : rawEndpoint I c = rawEndpoint I c₀)
    {x : ipc.Reply} (hx : rawReply I c = put (rawReply I c₀) th.slot.val x) (ht : x.thread = th)
    {b : UInt64} {m : Words} {o : Option QueuedTransfer}
    (hy : replyVal x = { s.replyAt th.slot.val with
      call := .queued, badge := b, words := m, transfer := o })
    {rp : ObjectRef} (hp : SamePlace rp (refOf v.party.process))
    (hr : DeliverReady s th.slot.val v.party.thread.slot.val rp (word64 v.reply, word64 v.transfer)
      o)
    (hR : Room B (T th.slot.val :: T v.party.thread.slot.val :: deliverItems s th.slot.val
      (refOf th) v.party.thread.slot.val rp (word64 v.reply, word64 v.transfer) o) 0) :
    ipc.delivery.deliver I c C l t ws th v ⦃ r c' C' l' t' back ws' =>
      TableKept t t' back ∧ ∃ (a : Std.Array U64 5#usize) (s' : State) (res : Results)
        (B' : WriteSet), r = .Ok a ∧ resultsOf (.Success a) = some res ∧
        s.deliver th.slot.val (refOf th) v.party.thread.slot.val rp
          (word64 v.reply, word64 v.transfer) b m o = .ok (s', res) ∧
        Parts I c' w wc q l' t ws' B' s' ∧ Caps.StateRepr C' t ws' B' s'.caps ∧
        (let K := deliverItems s th.slot.val (refOf th) v.party.thread.slot.val rp
          (word64 v.reply, word64 v.transfer) o
        Grown t ws ws' B B' (T th.slot.val :: T v.party.thread.slot.val :: K) K) ∧
        (PartiesStand (rawReply I c) s → PartiesStand (rawReply I c') s') ∧
        (∀ i, Moved (rawEndpoint I c₀) (rawEndpoint I c') (viewOf I c₀ w wc q)
          (viewOf I c' w wc q) s s' i) ∧
        LedgerRest l l' ∧ PoolsKept s.table s'.table ∧
        s'.ledger = lentLedger s th.slot.val v.party.thread.slot.val ⦄ := by
  subst ht
  obtain ⟨rk, lk, ck, -⟩ := liveThread_reads hk
  obtain ⟨rv, lv, cv, -⟩ := liveThread_reads hv
  have ik := Nat.lt_of_lt_of_le ck h.threads.le
  have iv := Nat.lt_of_lt_of_le cv h.threads.le
  obtain rfl : x.transfer.map queuedTransferOf = o := congrArg ReplyRecord.transfer hy
  obtain rfl : word64 x.badge = b := congrArg ReplyRecord.badge hy
  obtain rfl : wordsOf x.message = m := congrArg ReplyRecord.words hy
  -- the capability side, the loan and the two keys
  obtain ⟨a, C₁, ws₁, b, C₂, ws₂, B₂, A, ks, e1, e2, hd, hC₂, g₂⟩ := delivery_caps hU hC hk hr hp
    (congrArg ReplyRecord.generation hy) (Room.mono hR (fun _ hk => .inr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))) (Nat.le_refl 0))
  have hPA := deliverCaps_pools hr.formed hr.holds hr.objects hr.process hd
  rw [deliverItems_eq hd] at hR ⊢
  generalize capsKeys ks = K at hR g₂ ⊢
  obtain ⟨hlend, hdel⟩ := deliver_ready ⟨sized_of_parts h, h.ledger.pools, hr.loans, hr.calls⟩
    hr.serving ⟨ck, rk ▸ hk⟩ ⟨cv, rv ▸ hv⟩ hr.apart hr.caller hr.idle.1 hr.idle.2 hr.depth
  obtain ⟨l', ws₃, B₃, e3, g₃, hL, hH, hLR⟩ := h.ledger.lend hU (h.ledgerHeld.mono g₂.sub)
    g₂.buffered hT hk hv hlend (g₂.room (M := []) hR (by grind) (by grind) (Nat.le_refl 0))
  have g₂₃ := g₂.trans g₃.toGrown
  obtain ⟨ws₄, B₄, e4, g₄⟩ := stage_step hU g₃.buffered (.Slot .Thread x.thread.slot)
    (T x.thread.slot.val) rfl (g₂₃.room (M := []) hR (by grind) (by grind) (Nat.le_refl 0))
  obtain ⟨ws₅, B₅, e5, g₅⟩ := stage_step hU g₄.buffered (.Slot .Thread v.party.thread.slot)
    (T v.party.thread.slot.val) rfl
    ((g₂₃.trans g₄.toGrown).room (M := []) hR (by grind) (by grind) (Nat.le_refl 0))
  have gs := g₃.trans (g₄.trans g₅)
  have g := g₂.trans gs.toGrown
  have mk : T x.thread.slot.val ∈ B₅.keys := (g.keys _).2 (.inr (by simp))
  have mv : T v.party.thread.slot.val ∈ B₅.keys := (g.keys _).2 (.inr (by simp))
  -- the two reply records
  obtain ⟨c₁, e6, r1, n1, h1⟩ := spec_iff.1 (set_reply_put (few_keys g₅.buffered)
    (hc.mono fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ mk) (g.sub z))
    (withoutCall x .Delivered) ik mk)
  replace r1 : ∀ I, rawReply I c₁ = put (rawReply I c) x.thread.slot.val _ := r1
  obtain ⟨Y, hY⟩ : ∃ Y, replyFor I c₀ v.party.thread = Y := ⟨_, rfl⟩
  have hf : replyFor I c₁ v.party.thread = Y := by
    rw [← hY]; unfold replyFor
    rw [r1, hx, put_put, put_ne hr.apart]
  obtain ⟨y1, y2⟩ : Y.thread = v.party.thread ∧
    replyVal Y = clear (s.replyAt v.party.thread.slot.val) := hY ▸ (h.threads.at_ref hv).replyFor
  obtain ⟨y, ey⟩ : ∃ y : ipc.Reply, { Y with
    receive := none, serving := some x.thread.slot } = y := ⟨_, rfl⟩
  have yt : y.thread = v.party.thread := by rw [← ey]; exact y1
  have yv : replyVal y = clear { s.replyAt v.party.thread.slot.val with
      serving := some x.thread.slot.val, slots := none } := by
    rw [← ey]
    show { replyVal Y with serving := some x.thread.slot.val, slots := none } = _
    rw [y2]
    by_cases hq : (s.replyAt v.party.thread.slot.val).call = .queued <;>
      simp only [clear, hq, ↓reduceIte]
  obtain ⟨c₂, e7, r2, n2, h2⟩ := spec_iff.1 (set_reply_put (few_keys g₅.buffered) h1 y
    (yt.symm ▸ iv) (yt.symm ▸ mv))
  -- the specification
  obtain ⟨S, hs, s1, s2, s3, s4, s5⟩ : ∃ S, s.deliver x.thread.slot.val (refOf x.thread)
      v.party.thread.slot.val rp (word64 v.reply, word64 v.transfer) (word64 x.badge)
      (wordsOf x.message) (x.transfer.map queuedTransferOf) =
        .ok (S, .received (word64 a) (word64 x.badge) (wordsOf x.message) (word64 b)) ∧
      S.caps = A ∧ S.ledger = lentLedger s x.thread.slot.val v.party.thread.slot.val ∧
      S.endpoints = s.endpoints ∧ S.dispatch = s.dispatch ∧
      S.threads.length = s.threads.length := by
    rw [← rk] at hdel
    refine ⟨(({ s with
        caps := A
        ledger := lentLedger s x.thread.slot.val v.party.thread.slot.val } : State).modifyReply
      x.thread.slot.val fun x => { x with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none })
        |>.modifyReply v.party.thread.slot.val fun y =>
          { y with serving := some x.thread.slot.val, slots := none },
      ?_, rfl, rfl, rfl, rfl, ?_⟩
    · unfold State.deliver
      simp only [hd, Except.mapError, exc_ok_bind, State.withLedger, hdel]
      rfl
    · exact (List.length_set ..).trans (List.length_set ..)
  have hS := Krepi.Proofs.Ipc.IpcDeliverLemmas.deliver_threadAt hs
    (by rw [h.threads.len]; exact ck) (by rw [h.threads.len]; exact cv) hr.apart
  have hP : PoolsKept s.table S.table := by unfold State.table; rw [s1]; exact hPA
  obtain ⟨a1, a2, a3⟩ := deliver_stands (x := withoutCall x .Delivered) (y := y)
    (R := rawReply I c₂) h.threads hP s5 hS hk (yt.symm ▸ hv) rfl (by rw [yt]) hr.apart
    (by rw [replyVal_withoutCall, hy]; rfl) yv hx rfl (by simp only [r2, r1, yt])
  have hE : rawEndpoint I c₂ = rawEndpoint I c₀ := (n2 I).trans ((n1 I).trans he)
  have hq := deliver_eq (C := C) (l := l) (t := t) (ws := ws) (v := v) hc.replies
    (show replyFor I c x.thread = x by
      unfold replyFor; rw [hx, put_self ik, ite_eq_left rfl])
  simp only [e1, e2, e3, e4, e5, e6, reply_of_eq h1.replies, hf, bind_ok, uncurry_apply_pair,
    ey, e7] at hq
  refine spec_of_eq hq ⟨tableKept_wrap (tableKept_comp (tableKept_refl t) (tableKept_refl t)),
    _, S, .received _ _ _ _, B₅, rfl, rfl, hs,
    ⟨g.buffered, (gs.result.trans hC₂.objects_eq).trans (by rw [s1]), h2,
      h.waitsHeld.mono g.sub, h.runHeld.mono g.sub, hH.mono (g₄.trans g₅).sub, ?_, a1,
      h.dispatch.congr s4 hP.reads.1, hL.congr s2 hP⟩,
    by rw [s1]; exact gs.caps hC₂ (by simp [Plain]), ⟨g.buffered, fun z => ?_, ?_⟩, a2,
    fun i => ⟨.inl (congrFun hE i), a3 i, .inl rfl, fun _ => rfl, fun _ => rfl⟩, hLR, hP, s2⟩
  · rw [hE]
    exact h.endpoints.congr hP (by rw [s3]) fun _ => by unfold State.endpointAt; rw [s3]
  · rw [g.keys]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact iff_of_eq (by ac_rfl)
  · simpa only [List.append_nil] using g.kept

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
