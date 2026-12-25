module

public import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
public import Krepi.Proofs.Ipc.Refinement.LoanSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Statements.Ipc.Assumptions
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerEntryLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Objects.Refinement.BasicLemmas

/-!
# IPC: the ledger beside the relation

What a step on the ledger leaves, once its triple gives the representation of a
budget state and `Frame`: the part of the relation, the keys of the copies, and the
ledger outside its copies (`LedgerStands.step`, `LedgerRest`). `charge`, `lend` and
`withdraw` are the calls of the code themselves, on the premises of the entries,
with the states of `LoanSpecLemmas`; `available` and `loan_depth` are its two reads.
`loanFacts_of_parts` gives the premises of `LoanSpecLemmas` from the relation.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc (State Dispatch)
open Krepi.Spec.BudgetLedger (Composed MAX_LOAN_DEPTH)
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.BudgetLedger (recordAt_setRecord sameTable_length_foldl_set withdrawnRecord)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_toNat word64_toNat word64_inj)
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

local notation "BState" => Krepi.Spec.BudgetLedger.State

variable {l l' l'' : ledger.Ledger} {t : objects.ObjectTable} {ws ws' : objects.WriteSet}
  {B B' : WriteSet} {L changed : List Key} {s s' : State} {now : U64} {r : objects.ObjectRef}
  {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues}

/-! ## The ledger outside its copies -/

/-- The ledger outside its copies is as it was: the part of `Frame'` on the ledger. -/
def LedgerRest (l l' : ledger.Ledger) : Prop := l' = { l with copies := l'.copies }

theorem LedgerRest.refl (l : ledger.Ledger) : LedgerRest l l := rfl

theorem LedgerRest.trans (h : LedgerRest l l') (h' : LedgerRest l' l'') : LedgerRest l l'' :=
  Eq.trans h' (congrArg (fun x : ledger.Ledger => { x with copies := l''.copies }) h)

theorem LedgerRest.frame {q q' : scheduler.RunQueues} (h : LedgerRest l l') (hq : RunRest q q') :
    Frame' q q' l l' := by
  unfold LedgerRest at h
  rw [h]
  exact ⟨hq.1, hq.2.1, hq.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## What the steps read -/

/-- The lengths of the lists of a state, from the relation. -/
theorem sized_of_parts (h : Parts I c w wc q l t ws B s) : Sized s :=
  ⟨h.threads.len, h.endpoints.len, h.ledger.loans, h.ledger.repr.length_eq.trans (by
    show (tableOf t).capacity .thread = s.caps.objects.capacity .thread
    rw [← h.objects]
    simp only [Krepi.Spec.Objects.ObjectTable.capacity,
      (Krepi.Proofs.Objects.props_result_caps B (tableOf t)).1]),
    (ledger_reads h.ledger.pools).2.2⟩

/-- What the steps on the ledger read, from the relation. -/
theorem loanFacts_of_parts (h : Parts I c w wc q l t ws B s) (hM : s.ledger.LoansMatch)
    (hF : s.LoansFollowCalls) : LoanFacts s := ⟨sized_of_parts h, h.ledger.pools, hM, hF⟩

/-- The keys of a charge read the dispatch and the classes of the records, which a loan and a
withdrawal keep. -/
theorem chargeItems_congr (hd : s'.dispatch = s.dispatch) (hc : ∀ i,
    (s'.ledger.state.recordAt i).cls = (s.ledger.state.recordAt i).cls) :
    chargeItems s' = chargeItems s := by
  unfold chargeItems; rw [hd]; simp only [hc]

theorem chargeItems_lent {i j : Nat} (hd : s'.dispatch = s.dispatch)
    (hl : s'.ledger = lentLedger s i j) : chargeItems s' = chargeItems s :=
  chargeItems_congr hd fun n => by
    simp only [hl, lentLedger, recordAt_setRecord]
    split
    · next h => obtain ⟨rfl, -⟩ := h; rfl
    · rfl

/-! ## A step on the ledger -/

theorem amountsOf_inj {a b : ledger.Amounts} (h : Ledger.amountsOf a = Ledger.amountsOf b) :
    a = b := by
  cases a; cases b
  simpa only [Ledger.amountsOf, Krepi.Spec.BudgetLedger.PerClass.mk.injEq, word64_inj,
    ledger.Amounts.mk.injEq] using h

/-- The ledger `l'` that a step leaves for `c`, whose object table and parameters are those of
before, after the staging of the slots that it writes. -/
theorem LedgerStands.step (h : LedgerStands l t s) (hH : LedgerHeld l B)
    (hg : Grown t ws ws' B B' L changed) {c : Composed} {slots : List Nat}
    (hr : Ledger.StateRepr l' t { c.state with table := tableOf t })
    (hf : Ledger.Frame slots l l') (hs : ∀ i ∈ slots, T i ∈ L)
    (hc : c.state.table = s.ledger.state.table ∧ c.lentTo.length = s.ledger.lentTo.length ∧
      ∃ k, c.state.ledger = { s.ledger.state.ledger with classes := k }) :
    LedgerStands l' t { s with ledger := c } ∧ LedgerHeld l' B' ∧ LedgerRest l l' := by
  obtain ⟨hc, hn, k, hk⟩ := hc
  have he : Ledger.ledgerOf l' = { Ledger.ledgerOf l with classes := k } :=
    hr.ledger_eq.trans (hk.trans (by rw [h.repr.ledger_eq]))
  have hm : ∀ i ∈ slots, T i ∈ B'.keys := fun i hi => (hg.keys _).2 (.inr (hs i hi))
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨f4, -, f5⟩ := f4 (LedgerLemmas.frame_room h.repr.shaped (hH.mono hg.sub) hm
    (by rw [WriteSet.keys, List.length_map]; exact hg.buffered.formed.1))
  refine ⟨⟨hr, by rw [hc]; exact h.pools, hn.trans h.loans⟩, fun i hi =>
    ((f5 i).1 hi).elim (fun hi => hg.sub _ (hH i hi)) (hm i), ?_⟩
  unfold LedgerRest
  rw [← word64_inj.1 (congrArg (·.epoch) he), ← word64_inj.1 (congrArg (·.period) he),
    ← amountsOf_inj (congrArg (·.caps) he), ← word64_inj.1 (congrArg (·.margin) he), ← f1, ← f2,
    ← f3, ← f4]

/-- A triple of the ledger as an equation, and the result where the specification succeeds. -/
private theorem ledger_result {α β ε : Type} {repr : ledger.Ledger → BState → Prop}
    {rel : α → β → Prop} {err : ledger.LedgerError → ε → Prop}
    {f : Result (core.result.Result α ledger.LedgerError × ledger.Ledger × objects.WriteSet)}
    {P : core.result.Result α ledger.LedgerError → ledger.Ledger → objects.WriteSet → Prop}
    {x : Except ε (BState × β)} {σ : BState} {b : β}
    (h : f ⦃ r l' ws' => Writes repr rel err l r l' x ∧ P r l' ws' ⦄) (hx : x = .ok (σ, b)) :
    ∃ a l' ws', f = ok (.Ok a, l', ws') ∧ rel a b ∧ repr l' σ ∧ P (.Ok a) l' ws' := by
  obtain ⟨⟨r, l', ws'⟩, he, hw, hp⟩ := spec_iff.1 h
  subst hx
  cases r with
  | Err e => exact hw.elim
  | Ok a => exact ⟨a, l', ws', he, hw.1, hw.2, hp⟩

private theorem liveAt_ref (h : s.liveThread (refOf r) = true) :
    LiveAt s r.slot.val ∧ s.threadRef r.slot.val = refOf r :=
  have h' := liveThread_reads h
  ⟨⟨h'.2.2.1, h'.1 ▸ h⟩, h'.1.symm⟩

/-- `charge_if` of the dispatch `d`, whose value in the state is `e`. The keys are those of
`chargeItems` without the scheduler record. -/
theorem LedgerStands.charge (h : LedgerStands l t s) (hU : Usize64) (hH : LedgerHeld l B)
    (hb : Buffered t ws B) (hT : SameLive t s .thread) (hN : Times s now.val)
    (ho : DispatchOwnerLive s) {d : scheduler.Dispatch} {e : Dispatch}
    (hD : DispatchStands (some d) s) (hd : s.dispatch = some e)
    (hl : s.liveThread (refOf d.thread) = true) (key : objects.WriteKey)
    (hR : Room B [T e.owner.slot.toNat, CLS (s.ledger.state.recordAt e.owner.slot.toNat).cls,
      T e.thread] 0) :
    ∃ l' ws' B', ledger.charge_if l t ws (some ⟨d.thread, d.owner, d.start⟩) key now =
        ok (.Ok (), l', ws') ∧
      Staging t ws ws' B B' [T e.owner.slot.toNat,
        CLS (s.ledger.state.recordAt e.owner.slot.toNat).cls, T e.thread] ∧
      LedgerStands l' t (chargedState s e (word64 now)) ∧ LedgerHeld l' B' ∧ LedgerRest l l' := by
  obtain rfl := Option.some.inj (hd.symm.trans hD.eq)
  have hc := ledgerCharge_fwd (T := tableOf t) (d := ⟨d.thread.slot.val, word64 d.start,
    refOf d.owner⟩) hT (liveAt_ref hl).1 (ho _ hd) (word64 now)
  rw [(liveAt_ref hl).2] at hc
  have hn := hN.2.2.2.2 _ hd
  have h0 : (refOf d.owner).slot.toNat = d.owner.slot.val := word32_toNat _
  simp only [h0, word64_toNat] at hn hR ⊢
  obtain ⟨_, l', ws', he, -, hr, hS, hF⟩ := ledger_result (LedgerLemmas.charge_if_spec hU l t
    { s.ledger.state with table := tableOf t } ws B (some ⟨d.thread, d.owner, d.start⟩) key now
    h.repr hb.repr (by rintro _ ⟨⟩; exact ⟨hN.1, hn⟩)) (congrArg (Except.map (·, ())) hc)
  have hg : Staging t ws ws' B _ [T d.owner.slot.val,
    CLS (s.ledger.state.recordAt d.owner.slot.val).cls, T d.thread.slot.val] := staged_of hb hS hR
  exact ⟨l', ws', _, he, hg, h.step (c := (chargedState s _ _).ledger) hH hg.toGrown hr (hF rfl)
    (by simp) ⟨rfl, rfl, _, rfl⟩⟩

/-- `lend` of a delivery, from the first part of `deliver_ready`. -/
theorem LedgerStands.lend (h : LedgerStands l t s) (hU : Usize64) (hH : LedgerHeld l B)
    (hb : Buffered t ws B) (hT : SameLive t s .thread) {a b : objects.ObjectRef}
    (ha : s.liveThread (refOf a) = true) (hk : s.liveThread (refOf b) = true)
    (hr : ∀ T, SameThreads T s → ({ s.ledger.state with table := T } : BState).lend
      (s.threadRef a.slot.val) (s.threadRef b.slot.val) =
        .ok { (lentLedger s a.slot.val b.slot.val).state with table := T })
    (hR : Room B [T b.slot.val] 0) :
    ∃ l' ws' B', ledger.lend l t ws a b = ok (.Ok (), l', ws') ∧
      Staging t ws ws' B B' [T b.slot.val] ∧
      LedgerStands l' t { s with ledger := lentLedger s a.slot.val b.slot.val } ∧
      LedgerHeld l' B' ∧ LedgerRest l l' := by
  have hr := hr (tableOf t) hT
  rw [(liveAt_ref ha).2, (liveAt_ref hk).2] at hr
  obtain ⟨_, l', ws', he, -, hr, hS, hF⟩ := ledger_result
    (LedgerLemmas.lend_spec hU a b h.repr hb.repr) (congrArg (Except.map (·, ())) hr)
  have hg : Staging t ws ws' B _ [T b.slot.val] := staged_of hb hS hR
  exact ⟨l', ws', _, he, hg, h.step (c := lentLedger s a.slot.val b.slot.val) hH hg.toGrown hr
    (hF rfl) (by simp) ⟨rfl, List.length_set .., _, rfl⟩⟩

/-! ## The withdrawal from a chain -/

/-- The state in the loop of a withdrawal: the slots of `L` withdrawn that have a source. -/
def withdrawing (s : State) (L : List Nat) : State :=
  { s with ledger := { s.ledger with
      state := withdrawnAt s.ledger.state (L.filter (hasSource s)) } }

/-- `withdraw` of the thread `r` after the slots `L`. With `R` what is still to be probed, `hn` is
`WithdrawReady.nodup` with its `chain`. -/
theorem LedgerStands.withdraw {L R : List Nat} (h : LedgerStands l t (withdrawing s L))
    (hU : Usize64) (hH : LedgerHeld l B) (hb : Buffered t ws B) (hT : SameLive t s .thread)
    (hl : s.liveThread (refOf r) = true)
    (hn : ((L ++ r.slot.val :: R).filter (hasSource s)).Nodup) (hR : Room B [T r.slot.val] 0) :
    ∃ l' ws' B', ledger.withdraw l t ws r =
        ok (.Ok (if hasSource s r.slot.val then .Withdrawn else .None), l', ws') ∧
      Staging t ws ws' B B' [T r.slot.val] ∧
      LedgerStands l' t (withdrawing s (L ++ [r.slot.val])) ∧ LedgerHeld l' B' ∧
      LedgerRest l l' := by
  have hw := withdraw_fwd ((resolve_iff (s := s)
    (σ := { (withdrawing s L).ledger.state with table := tableOf t }) hT).2
      ⟨hl, word32_toNat r.slot⟩)
  have h4 := fun L : List Nat => withdrawnAt_reads (L.filter (hasSource s)) s.ledger.state
  have hm : r.slot.val ∉ L.filter (hasSource s) := fun hm => by
    rw [List.filter_append, List.filter_cons_of_pos (List.mem_filter.1 hm).2] at hn
    exact (List.nodup_append.1 hn).2.2 _ hm _ List.mem_cons_self rfl
  have hs : (({ (withdrawing s L).ledger.state with table := tableOf t } : BState).recordAt
      r.slot.val).source.isSome = hasSource s r.slot.val :=
    congrArg (·.source.isSome) (((h4 L).2.2.2 _).trans (ite_eq_right hm))
  rw [hs] at hw
  obtain ⟨a, l', ws', he, hv, hr, hS, hF, hN⟩ := ledger_result
    (LedgerLemmas.withdraw_spec hU r h.repr hb.repr) (congrArg (Except.map Prod.swap) hw)
  have hg : Staging t ws ws' B _ [T r.slot.val] := staged_of hb hS hR
  refine ⟨l', ws', _, he.trans ?_, hg, ?_⟩
  all_goals cases hc : hasSource s r.slot.val <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv hr ⊢ <;> cases a <;> try cases hv
  · rfl
  · rfl
  · obtain rfl := hN rfl
    have e : withdrawing s (L ++ [r.slot.val]) = withdrawing s L := by
      unfold withdrawing
      rw [List.filter_append, List.filter_cons_of_neg (by rw [hc]; nofun), List.filter_nil,
        List.append_nil]
    exact ⟨e ▸ h, hH.mono hg.sub, .refl _⟩
  · refine h.step (c := (withdrawing s (L ++ [r.slot.val])).ledger) hH hg.toGrown ?_ (hF rfl)
      (by simp) ⟨(h4 _).2.1.trans (h4 L).2.1.symm, rfl, _, (h4 _).1.trans (h4 L).1.symm⟩
    have e : (withdrawing s (L ++ [r.slot.val])).ledger.state = (withdrawnAt s.ledger.state
        (L.filter (hasSource s))).setRecord r.slot.val (withdrawnRecord
          ((withdrawnAt s.ledger.state (L.filter (hasSource s))).recordAt r.slot.val)) := by
      unfold withdrawing
      rw [List.filter_append, List.filter_cons_of_pos hc, List.filter_nil, withdrawnAt_concat]
    rw [e]; exact hr

/-- After the last probe. -/
theorem LedgerStands.withdrawn {v : Nat}
    (h : LedgerStands l t (withdrawing s (probed s v MAX_LOAN_DEPTH))) (hw : WithdrawReady s v) :
    LedgerStands l t { s with ledger := withdrawnLedger s v } := by
  unfold withdrawing at h
  rw [← hw.chain] at h
  exact ⟨h.repr, h.pools, (sameTable_length_foldl_set ..).trans
    ((List.length_map ..).trans h.loans)⟩

/-! ## The reads -/

/-- `available` of a live thread succeeds, with the owner of its context. `Times` may be of a state
with the same period and epoch, such as that before a requeue (`requeued_clock`). -/
theorem LedgerStands.available (h : LedgerStands l t s) (hU : Usize64) (hT : SameLive t s .thread)
    {s₀ : State} (hN : Times s₀ now.val)
    (hP : s.ledger.state.ledger.P = s₀.ledger.state.ledger.P ∧
      s.ledger.state.ledger.E = s₀.ledger.state.ledger.E) (hl : s.liveThread (refOf r) = true) :
    ∃ a, ledger.available l t r now = ok (.Ok a) ∧ refOf a.owner = s.contextOwner r.slot.val := by
  obtain ⟨n1, n2, n3, n4, -⟩ := hN
  rw [← hP.1] at n1 n2
  rw [← hP.2] at n3
  obtain ⟨x, he, hx⟩ := spec_iff.1 (LedgerLemmas.available_spec hU l t _ r now h.repr n1 n2 n3 n4)
  obtain ⟨a, ha, ho⟩ := available_fwd (T := tableOf t) hT (liveAt_ref hl).1 (word64 now)
  rw [(liveAt_ref hl).2] at ha
  rw [ha] at hx
  cases x with
  | Err e => exact hx.elim
  | Ok b => exact ⟨b, he, (congrArg (·.owner) hx).trans ho⟩

/-- `check_loan_depth` of a live thread. -/
theorem LedgerStands.loan_depth (h : LedgerStands l t s) (hT : SameLive t s .thread)
    (hl : s.liveThread (refOf r) = true) : ledger.check_loan_depth l t r =
      ok (if MAX_LOAN_DEPTH < s.loanDepth r.slot.val (refOf r) then .Err .LoanDepth
        else .Ok ()) := by
  obtain ⟨x, he, hx⟩ := spec_iff.1 (LedgerLemmas.check_loan_depth_spec r h.repr)
  rw [(resolve_iff (σ := { s.ledger.state with table := tableOf t }) hT).2
    ⟨hl, word32_toNat r.slot⟩] at hx
  replace hx : Agrees (fun _ _ => True) Ledger.errorOf x
    (if MAX_LOAN_DEPTH < s.loanDepth r.slot.val (refOf r) then .error .loanDepth else .ok ()) := hx
  rw [he]
  split at hx <;> rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> cases hx <;>
    simp only [*, ↓reduceIte]

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
