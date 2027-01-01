module

public import Krepi.SpecProperties.Lifecycle.Align
public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.LedgerStepLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the ledger and the dispatch under the end of a call and under a removal

The end of a delivered call withdraws the context that its server borrows, and charges the dispatch
of the current thread when this loses a context by it. The removal of the current thread charges
and ends its dispatch.

- `LedgerRun s s' l now`: from `s` to `s'` the ledger takes the steps `l`, and the dispatch goes on
  as `dispatchAfter` says. It holds of nothing (`LedgerRun.refl`) and of one run after another
  (`LedgerRun.append`).
- `withdrawChain_run`: a withdrawal that succeeds is such a run, with the steps of `endSteps`.
- `removed_of_ok` and `LedgerRun.remove`: a removal, alone and after a run, as in `leaveSteps`.
- `withdrawChain_succeeds` and `remove_succeeds`: from a state that is `Synced` both succeed.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LedgerLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger
open Krepi.Proofs.Creation.LedgerLemmas (Live charged charge_eq)
open Krepi.Proofs.Ipc.IpcLedgerLemmas (ledgerFinish_ok withdrawChain_ok block_ok account_frame)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Ipc.LedgerStepLemmas (moves_keeps moves_table)
open Krepi.Proofs.Lifecycle.RelationLemmas
open Krepi.Proofs.Lifecycle.FrameLemmas

variable {s s' s'' : State} {now : UInt64} {l l' : List BudgetLedger.Action} {v t : Nat}

/-! ## Steps of the ledger -/

/-- Whether one of the steps is a charge, as `dispatchAfter` asks it. -/
def charges (l : List BudgetLedger.Action) : Bool :=
  l.any fun
    | .account _ => true
    | _ => false

/-- The dispatch after steps, over `charges`. -/
theorem dispatchAfter_eq (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) :
    dispatchAfter s s' l now = s.dispatch.map fun d =>
      if charges l then ⟨d.thread, now, s'.ipc.contextOwner d.thread⟩ else d := rfl

/-- The steps of two lists one after the other. -/
theorem ledgerAfter_append {a b : BudgetLedger.Composed} (h : ledgerAfter a l = some b) :
    ledgerAfter a (l ++ l') = ledgerAfter b l' := by
  induction l generalizing a with
  | nil => rw [← Option.some.inj h]; rfl
  | cons x l ih =>
    simp only [List.cons_append, ledgerAfter] at h ⊢
    split at h
    · exact ih h
    · exact absurd h (by simp)

/-- The ledger has its invariants and the root has been admitted: what its steps need. -/
structure Booked (s : State) : Prop where
  wellFormed : s.ledger.WellFormed
  holds : s.ledger.Holds
  root : s.ledger.state.ledger.rootAdmitted = true

/-- The invariants of the layers give those of the ledger. -/
theorem booked_of_layers (h : s.LayersHold) : Booked s :=
  ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.2.1⟩

/-- `Synced` gives the invariants of the ledger. -/
theorem booked_of_synced (h : Synced s) : Booked s :=
  ⟨h.ledger.1, h.ledger.2, h.calls.2.1⟩

private theorem booked_of_moves (h : Booked s) {i : Ipc.State}
    (hm : Ipc.ComposedLemmas.Moves s.ipc i) : Booked (s.putIpc i) :=
  have hk := moves_keeps h.root h.wellFormed h.holds hm
  ⟨hk.1, hk.2, (hm.projects h.root).2⟩

/-- From `s` to `s'` the ledger takes the steps `l` at the time `now`, which only end loans, and the
dispatch goes on, after a charge from `now` on the own context of its thread. -/
structure LedgerRun (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) : Prop where
  steps : ledgerAfter s.ledger l = some s'.ledger
  booked : Booked s'
  table : s'.ledger.state.table = s.ledger.state.table
  creator : s'.ledger.creator = s.ledger.creator
  refs : s'.threadRef = s.threadRef
  source : ∀ j, (s.ledger.state.recordAt j).source = none →
    (s'.ledger.state.recordAt j).source = none
  dispatch : s'.dispatch = s.dispatch.map fun d =>
    if charges l then ⟨d.thread, now, s'.threadRef d.thread⟩ else d
  own : charges l = true → ∀ d, s.dispatch = some d →
    (s'.ledger.state.recordAt d.thread).source = none ∧
      Live s'.ledger (s'.threadRef d.thread)

/-- No step. -/
theorem LedgerRun.refl (h : Booked s) : LedgerRun s s [] now :=
  ⟨rfl, h, rfl, rfl, rfl, fun _ h => h, by simp [charges], fun h => by cases h⟩

/-- A run reads only the ledger, the dispatch and the references of the state after it. -/
theorem LedgerRun.congr (h : LedgerRun s s' l now) (hl : s''.ledger = s'.ledger)
    (hd : s''.dispatch = s'.dispatch) (ht : s''.threadRef = s'.threadRef) :
    LedgerRun s s'' l now := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ := h
  constructor <;> (try constructor) <;> simp only [hl, hd, ht] <;> assumption

/-- One run after another. -/
theorem LedgerRun.append (h : LedgerRun s s' l now) (h' : LedgerRun s' s'' l' now) :
    LedgerRun s s'' (l ++ l') now := by
  have hc : charges (l ++ l') = (charges l || charges l') := List.any_append
  refine ⟨(ledgerAfter_append h.steps).trans h'.steps, h'.booked, h'.table.trans h.table,
    h'.creator.trans h.creator, h'.refs.trans h.refs, fun j e => h'.source j (h.source j e), ?_,
    fun e d hd => ?_⟩
  · rw [h'.dispatch, h.dispatch, hc]
    cases s.dispatch with
    | none => rfl
    | some d => cases charges l <;> cases charges l' <;> simp [h'.refs]
  · rw [hc] at e
    cases h1 : charges l with
    | true =>
      obtain ⟨a, b⟩ := h.own h1 d hd
      refine ⟨h'.source _ a, ?_⟩
      unfold Live BudgetLedger.State.resolve at b ⊢
      rw [h'.refs, h'.table]
      exact b
    | false =>
      have hd' : s'.dispatch = some d := by rw [h.dispatch, hd, h1]; rfl
      rw [h1, Bool.false_or] at e
      exact h'.own e d hd'

/-- After a run the dispatch is that of the statements. -/
theorem LedgerRun.dispatchAfter (h : LedgerRun s s' l now) :
    s'.dispatch = Krepi.SpecProperties.Lifecycle.dispatchAfter s s' l now := by
  rw [h.dispatch, dispatchAfter_eq]
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    cases hc : charges l with
    | false => rfl
    | true =>
      have e : s'.ipc.contextOwner d.thread = s'.threadRef d.thread := by
        have := (h.own hc d hd).1
        unfold Ipc.State.contextOwner
        change (match (s'.ledger.state.recordAt d.thread).source with
          | some src => src.owner
          | none => s'.threadRef d.thread) = _
        rw [this]
      simp only [Option.map_some, ↓reduceIte, e]

/-! ## The withdrawal of the context of a server -/

/-- The steps for the withdrawal from thread slot `v`; those of `endSteps` for a call that `v`
serves. -/
def withdrawSteps (s : State) (v : Nat) (now : UInt64) : List BudgetLedger.Action :=
  if s.ledger.lentTo.any (· == some v) then
    .finish (s.threadRef v) :: (s.dispatch.toList.filter fun d =>
      (lentFrom s 8 v).getLast? == some d.thread && (s.ipc.threadAt d.thread).run == .running).map
        fun d => .account (.charge (s.threadRef d.thread) d.owner d.since now)
  else []

/-- The steps for the end of a call are those of the withdrawal from its server. -/
theorem endSteps_eq (s : State) (c : Nat) (now : UInt64) :
    endSteps s c now = withdrawSteps s (s.ipc.serverOf c) now := rfl

/-- The steps for the end of a call are two exactly when they charge. -/
theorem endSteps_length (s : State) (c : Nat) (now : UInt64) :
    (endSteps s c now).length = 2 ↔ charges (endSteps s c now) = true := by
  rw [endSteps_eq, withdrawSteps]
  split
  · cases s.dispatch with
    | none => simp [charges]
    | some d =>
      simp only [Option.toList_some, List.filter_cons, List.filter_nil]
      split <;> simp [charges]
  · simp [charges]

private theorem lentFrom_eq (s : State) : ∀ n i, lentFrom s n i = s.ledger.chain i n
  | 0, _ => rfl
  | n + 1, i => by
    cases h : s.ledger.lentAt i with
    | none =>
      rw [finish_chain_succ_none h]
      simp only [lentFrom, h, Option.map_none, Option.getD_none]
    | some j =>
      rw [finish_chain_succ_some h]
      simp only [lentFrom, h, Option.map_some, Option.getD_some, lentFrom_eq s n j]

/-- A requeue charges the dispatch when it is that of the thread, which runs. -/
private theorem requeue_eq {i : Ipc.State} {j : Nat} {o : Option Ipc.Dispatch}
    (h : (i.dispatch.filter fun d => d.thread == j && (i.threadAt j).run == .running) = o) :
    i.requeue j now = match (generalizing := false) o with
      | some d => (i.charge d now).map fun u =>
          { u with dispatch := some ⟨j, now, u.contextOwner j⟩ }
      | none => .ok i := by
  subst h
  unfold Ipc.State.requeue
  cases i.dispatch with
  | none => rfl
  | some d =>
    simp only [Option.filter]
    split <;> rfl

/-- A thread that holds a lent context has a source and is in the pool. -/
private theorem borrower (hb : Booked s) (hr : s.ledger.lentTo.any (· == some v) = true) :
    (s.ledger.state.recordAt v).source ≠ none ∧
      ∀ j ∈ s.ledger.chain v 8, (s.ledger.state.recordAt j).source ≠ none ∧ j < s.ledger.slots := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.1 hr
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hy
  have hl : s.ledger.lentAt x = some v := by
    rw [BudgetLedger.Composed.lentAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      beq_iff_eq.1 e]
    rfl
  have hv : (s.ledger.state.recordAt v).source ≠ none := by
    rw [(sameTable_loanOk_some hb.wellFormed hb.holds.2.2.2 hl).2]
    simp
  refine ⟨hv, fun j hj => ?_⟩
  have h := finish_chain_source hb.wellFormed hb.holds.2.2.2 hv hj
  exact ⟨h, Nat.lt_of_lt_of_eq (sameTable_source_lt h) hb.wellFormed.1.2⟩

/-- A withdrawal that succeeds takes the steps of `withdrawSteps`. -/
theorem withdrawChain_run (hb : Booked s) {i : Ipc.State}
    (h : s.ipc.withdrawChain v now = .ok i) :
    LedgerRun s (s.putIpc i) (withdrawSteps s v now) now := by
  rcases withdrawChain_ok h with ⟨hn, rfl⟩ | ⟨last, c, hr, hl, hf, hq⟩
  · have hn' : s.ledger.lentTo.any (· == some v) = false := hn
    have e : withdrawSteps s v now = [] := by
      simp only [withdrawSteps, hn', Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact .refl hb
  have hr : s.ledger.lentTo.any (· == some v) = true := hr
  have hl : (s.ledger.chain v 8).getLast? = some last := hl
  have hf : s.ledger.finish (s.threadRef v) = .ok c := hf
  obtain ⟨hv, hch⟩ := borrower hb hr
  have hvs : (s.threadRef v).slot.toNat = v :=
    show (UInt32.ofNat v).toNat = v from threadRef_slot (t := s.ledger.state.table)
      (hch v (finish_mem_chain_self _ _ (by omega))).2
  have ha : s.ledger.apply (.finish (s.threadRef v)) = some (.ok c) := by
    simp only [BudgetLedger.Composed.apply, hb.root, ↓reduceIte, hf]
  have hm := Ipc.ComposedLemmas.withdrawChain_moves h
  have hk := booked_of_moves hb hm
  have hx := (ledgerFinish_ok hf).2.2.2.2.2.2.2
  rw [hvs] at hx
  obtain ⟨-, -, hx⟩ := hx (fun j hj => (hch j hj).2) hb.wellFormed.1 hb.holds.1
  have hs : ∀ j, (s.ledger.state.recordAt j).source = none →
      (c.state.recordAt j).source = none := fun j e => by
    rw [hx]
    split
    · rfl
    · exact e
  have hlast : (c.state.recordAt last).source = none := by
    rw [hx, ite_eq_left (show last ∈ s.ledger.chain v BudgetLedger.MAX_LOAN_DEPTH from
      List.mem_of_getLast? hl)]
  have hst : withdrawSteps s v now = .finish (s.threadRef v) :: (s.dispatch.filter fun d =>
      d.thread == last && (s.ipc.threadAt last).run == .running).toList.map fun d =>
        .account (.charge (s.threadRef d.thread) d.owner d.since now) := by
    simp only [withdrawSteps, hr, ↓reduceIte, lentFrom_eq, hl]
    cases s.dispatch with
    | none => rfl
    | some d =>
      by_cases e : d.thread = last
      · subst e
        cases h : (s.ipc.threadAt d.thread).run == .running <;> simp [h, Option.filter]
      · simp [e, Ne.symm e, Option.filter]
  rw [hst]
  cases hd : s.dispatch.filter fun d =>
      d.thread == last && (s.ipc.threadAt last).run == .running with
  | none =>
    obtain rfl := Except.ok.inj ((requeue_eq (i := { s.ipc with ledger := c }) hd).symm.trans hq)
    exact ⟨by simp only [Option.toList_none, List.map_nil, ledgerAfter, ha]; rfl, hk,
      moves_table hm, hm.shape.1, rfl, hs, by simp [charges, State.putIpc, State.ipc],
      fun h => by simp [charges] at h⟩
  | some d =>
    obtain ⟨_, h2, rfl⟩ :=
      ipc_map_ok.1 ((requeue_eq (i := { s.ipc with ledger := c }) hd).symm.trans hq)
    obtain ⟨c2, hacc, rfl⟩ := Ipc.IpcLedgerLemmas.charge_ok h2
    obtain ⟨hs', e⟩ := Option.filter_eq_some_iff.1 hd
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨rfl, -⟩ := e
    have hacc : c.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c2 := hacc
    have ha2 : c.apply (.account (.charge (s.threadRef d.thread) d.owner d.since now)) =
        some (.ok c2) := by
      simp only [BudgetLedger.Composed.apply, (ledgerFinish_ok hf).2.2.1, hb.root, ↓reduceIte, hacc]
    obtain ⟨-, -, g3, -, -, g6, -⟩ := account_state ha2
    have hz : (c2.state.recordAt d.thread).source = none := (g6 _).2.trans hlast
    obtain ⟨st, hst2, rfl⟩ := Ipc.IpcLedgerLemmas.ledgerAccount_ok hacc
    obtain ⟨ti, -, hti, -, -⟩ := BudgetLedger.charge_ok hst2
    rw [(resolve_ok hti).1] at hti
    refine ⟨?_, hk, moves_table hm, hm.shape.1, rfl, fun j e => (g6 j).2.trans (hs j e), ?_,
      fun _ d' e => ?_⟩
    · simp only [Option.toList_some, List.map_cons, List.map_nil, ledgerAfter, ha, ha2]
      rfl
    · rw [hs']
      change some (⟨d.thread, now, Ipc.State.contextOwner _ _⟩ : Ipc.Dispatch) =
        some ⟨d.thread, now, s.threadRef d.thread⟩
      simp only [Ipc.State.contextOwner, hz]
      rfl
    · obtain rfl := Option.some.inj (hs'.symm.trans e)
      exact ⟨hz, (congrArg (fun T => ({ st with table := T } : BudgetLedger.State).resolve
        (s.threadRef d.thread)) g3).trans hti⟩

/-! ## The removal of a thread -/

/-- `s'` is `s` without the thread of slot `t` in the scheduler: the thread is blocked, and its
dispatch has been charged at `now` and has ended, when it was the current one. -/
structure Removed (s s' : State) (t : Nat) (now : UInt64) : Prop where
  frame : { s' with ledger := s.ledger, threads := s.threads, dispatch := s.dispatch } = s
  length : s'.threads.length = s.threads.length
  reply : s'.ipc.replyAt = s.ipc.replyAt
  wait : s'.ipc.waitAt = s.ipc.waitAt
  run : ∀ x, (s'.ipc.threadAt x).run =
    if x = t ∧ t < s.threads.length then .blocked else (s.ipc.threadAt x).run
  dispatch : s'.dispatch = if s.dispatch.any (·.thread == t) then none else s.dispatch
  steps : ledgerAfter s.ledger ((s.dispatch.toList.filter (·.thread == t)).map fun d =>
    .account (.charge (s.threadRef t) d.owner d.since now)) = some s'.ledger
  booked : Booked s'
  table : s'.ledger.state.table = s.ledger.state.table
  creator : s'.ledger.creator = s.ledger.creator
  lent : s'.ledger.lentAt = s.ledger.lentAt

/-- A removal that succeeds. -/
theorem removed_of_ok (hb : Booked s) (h : s.remove t now = .ok s') : Removed s s' t now := by
  unfold State.remove at h
  split at h
  · rename_i i hi
    obtain rfl := Except.ok.inj h
    have hm := Ipc.ComposedLemmas.block_moves hi
    obtain ⟨v1, v2, v3, v4, v5, -, v7, -⟩ := Ipc.CallFrameLemmas.block_view hi
    have key : ∀ m, (s.dispatch.toList.filter (·.thread == t)).map (fun d =>
        .account (.charge (s.threadRef t) d.owner d.since now)) = m →
        ledgerAfter s.ledger m = some i.ledger →
        i.dispatch = (if s.dispatch.any (·.thread == t) then none else s.dispatch) →
        Removed s (s.putIpc i) t now := fun m e e1 e2 =>
      ⟨congrArg (fun p => { s with endpoints := p }) v5, v4, funext v1, funext v2, v3, e2,
        by rw [e]; exact e1, booked_of_moves hb hm, moves_table hm, hm.shape.1, funext v7⟩
    obtain ⟨i1, ⟨hn, rfl⟩ | ⟨d, c, hd, rfl, hc, rfl⟩, rfl⟩ := block_ok hi
    · refine key [] ?_ rfl ?_ <;> cases e : s.dispatch with
      | none => simp [State.ipc, Ipc.State.modifyThread, e]
      | some d =>
        have : (d.thread == t) = false := by simpa using hn d e
        simp [this, State.ipc, Ipc.State.modifyThread, e]
    · have hd : s.dispatch = some d := hd
      have hc : s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c := hc
      refine key [.account (.charge (s.threadRef d.thread) d.owner d.since now)] (by simp [hd]) ?_
        (by simp [hd, Ipc.State.modifyThread])
      simp only [ledgerAfter, BudgetLedger.Composed.apply, hb.root, ↓reduceIte, hc]
      rfl
  · exact absurd h (by simp)

/-- A removal after a run that charges when it has two steps, as `leaveSteps` lists the steps and
with the dispatch that the statements ask. -/
theorem LedgerRun.remove (h : LedgerRun s s' l now) (hn : l.length = 2 ↔ charges l = true)
    (hr : Removed s' s'' t now) {m : List BudgetLedger.Action}
    (hm : m = l ++ (s.dispatch.toList.filter (·.thread == t)).map fun d =>
      if l.length = 2 then .account (.charge (s.threadRef t) (s.threadRef t) now now)
      else .account (.charge (s.threadRef t) d.owner d.since now)) :
    ledgerAfter s.ledger m = some s''.ledger ∧
      s''.dispatch = if s.dispatch.any (·.thread == t) then none
        else Krepi.SpecProperties.Lifecycle.dispatchAfter s s'' m now := by
  have ht := congrArg State.threadRef hr.frame
  change s''.threadRef = s'.threadRef at ht
  have hst := hr.steps
  have hdi := hr.dispatch
  have off : s'.dispatch.any (·.thread == t) = false → m = l →
      s''.dispatch = s'.dispatch ∧ LedgerRun s s'' m now := fun e e' => by
    have hf : s'.dispatch.toList.filter (·.thread == t) = [] := by
      cases hd : s'.dispatch with
      | none => rfl
      | some d => simpa [hd] using e
    rw [hf] at hst
    rw [e] at hdi
    rw [e']
    exact ⟨hdi, h.congr (Option.some.inj hst).symm hdi ht⟩
  cases hd : s.dispatch with
  | none =>
    obtain ⟨-, h'⟩ := off (by rw [h.dispatch, hd]; rfl) (by simp [hm, hd])
    exact ⟨h'.steps, h'.dispatchAfter.trans (by simp)⟩
  | some d =>
    by_cases e : d.thread = t
    · subst e
      rw [h.dispatch, hd] at hst hdi
      rw [hm, ledgerAfter_append h.steps, ← hst, hdi, hd, h.refs]
      simp only [hn]
      cases charges l <;> simp
    · obtain ⟨-, h'⟩ := off (by rw [h.dispatch, hd]; cases charges l <;> simp [e])
        (by simp [hm, hd, e])
      exact ⟨h'.steps, h'.dispatchAfter.trans (by simp [e])⟩

/-! ## Success -/

/-- With one thread pool a reference is live in the ledger when it is in the object table. -/
theorem live_iff (h : s.PoolsAgree) {r : ObjectRef} :
    Live s.ledger r ↔ Waits.isOk (s.table.resolve r .thread) = true := by
  have hn : s.ledger.state.table.numberNat .thread = s.table.numberNat .thread := by
    simp only [ObjectTable.numberNat, h.1]
  have e : s.ledger.state.resolve r =
      ({ s.ledger.state with table := s.table } : BudgetLedger.State).resolve r :=
    threadSlot_resolve_congr hn ((threadPoolsAgree h).2.2 _)
  rw [Live, e]
  cases hx : s.table.resolve r .thread <;>
    simp [BudgetLedger.State.resolve, hx, Waits.isOk]

/-- After a run the owner of the dispatch is a live thread, as before it. -/
theorem LedgerRun.owned (h : LedgerRun s s' l now) (ho : s.DispatchOwned) (hp : s'.PoolsAgree)
    (ht : s'.table = s.table) : s'.DispatchOwned := by
  unfold State.DispatchOwned at ho ⊢
  rw [h.dispatch]
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    rw [hd] at ho
    cases hc : charges l with
    | false => rw [ht]; exact ho
    | true => exact (live_iff hp).1 (h.own hc d hd).2

/-- The thread of an occupied slot is live in the ledger. -/
theorem live_thread (h : Synced s) (ho : s.occupied .thread t = true) :
    Live s.ledger (s.threadRef t) :=
  (live_iff h.pools).2 ((named_eq (k := .thread) rfl _).symm.trans (named_refAt h.table ho))

private theorem occupied_of_source (h : Synced s)
    (hj : (s.ledger.state.recordAt t).source ≠ none) : s.occupied .thread t = true := by
  have hl : t < s.ledger.slots := Nat.lt_of_lt_of_eq (sameTable_source_lt hj) h.ledger.1.1.2
  have ha : s.ledger.allocatedAt t = true := (Bool.not_eq_false _).mp fun e =>
    hj (by rw [(h.ledger.2.2.1 t hl e).1]; rfl)
  rw [BudgetLedger.Composed.allocatedAt, show s.ledger.state.table.slot? .thread t =
    s.table.slot? .thread t from (threadPoolsAgree h.pools).2.2 t] at ha
  unfold State.occupied State.ownerAt
  cases hs : s.table.slot? .thread t <;> rw [hs] at ha <;> exact ha

private theorem resolve_of_table {u u' : BudgetLedger.State} (h : u.table = u'.table)
    (r : ObjectRef) : u.resolve r = u'.resolve r := by
  simp only [BudgetLedger.State.resolve, h]

private theorem fold_succeeds {F : BudgetLedger.State → Nat →
      Except BudgetLedger.Error BudgetLedger.State} {T : ObjectTable} {L : List Nat}
    (hF : ∀ u j, u.table = T → j ∈ L → ∃ u', F u j = .ok u' ∧ u'.table = T)
    (u : BudgetLedger.State) (hu : u.table = T) : ∃ u', L.foldlM F u = .ok u' := by
  induction L generalizing u with
  | nil => exact ⟨u, rfl⟩
  | cons j L ih =>
    obtain ⟨u1, h1, h2⟩ := hF u j hu List.mem_cons_self
    rw [List.foldlM_cons, h1]
    exact ih (fun u j e m => hF u j e (List.mem_cons_of_mem _ m)) u1 h2

private theorem exists_bind {ε ε' α β : Type} {x : Except ε α} {g : ε → ε'}
    {f : α → Except ε' β} (hx : ∃ a, x = .ok a) (hf : ∀ a, ∃ b, f a = .ok b) :
    ∃ b, (x.mapError g >>= f) = .ok b := by
  obtain ⟨a, rfl⟩ := hx
  exact hf a

private theorem finish_succeeds (h : Synced s)
    (hr : s.ledger.lentTo.any (· == some v) = true) :
    ∃ c, s.ledger.finish (s.threadRef v) = .ok c := by
  have hch := (borrower (booked_of_synced h) hr).2
  have hslot : ∀ j ∈ s.ledger.chain v 8, (s.threadRef j).slot.toNat = j := fun j hj =>
    show (UInt32.ofNat j).toNat = j from threadRef_slot (t := s.ledger.state.table) (hch j hj).2
  have hv := hslot v (finish_mem_chain_self _ _ (by omega))
  unfold BudgetLedger.Composed.finish
  simp only [hv, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine exists_bind (fold_succeeds (T := s.ledger.state.table) (fun u j hu hj => ?_) _ rfl)
    fun _ => ⟨_, rfl⟩
  have hl := live_thread h (occupied_of_source h (hch j hj).1)
  have hres := (resolve_of_table hu (s.threadRef j)).trans hl
  have e : (if j = v then s.threadRef v else BudgetLedger.threadRef u.table j) = s.threadRef j := by
    have := threadRef_of_resolve hl
    rw [hslot j hj] at this
    split <;> simp_all
  rw [e]
  simp only [BudgetLedger.State.withdraw, hres, bind, Except.bind]
  cases (u.recordAt (s.threadRef j).slot.toNat).source <;> exact ⟨_, rfl, hu⟩

private theorem charge_succeeds (h : Synced s) {c : BudgetLedger.Composed} {d : Ipc.Dispatch}
    (hc : c.state.table = s.ledger.state.table) (hd : s.dispatch = some d)
    (ht : s.occupied .thread d.thread = true) (now : UInt64) :
    ∃ i, ({ s.ipc with ledger := c } : Ipc.State).charge d now = .ok i := by
  have ho := h.owned
  rw [State.DispatchOwned, hd] at ho
  have e : c.account (.charge (({ s.ipc with ledger := c } : Ipc.State).threadRef d.thread) d.owner
      d.since now) = _ := charge_eq ((resolve_of_table hc _).trans (live_thread h ht))
    ((resolve_of_table hc _).trans ((live_iff h.pools).2 ho)) d.since now
  simp only [Ipc.State.charge, Ipc.State.withLedger, e]
  exact ⟨_, rfl⟩

/-- From a state that is `Synced` the withdrawal from any thread slot succeeds. -/
theorem withdrawChain_succeeds (h : Synced s) (v : Nat) (now : UInt64) :
    ∃ i, s.ipc.withdrawChain v now = .ok i := by
  unfold Ipc.State.withdrawChain Ipc.State.chainOf
  by_cases hr : s.ipc.holdsLoan v = true
  · obtain ⟨c, hc⟩ := finish_succeeds h hr
    have hf : s.ipc.ledger.finish (s.ipc.threadRef v) = .ok c := hc
    simp only [hr, ↓reduceIte, Ipc.State.withLedger, hf, bind, Except.bind]
    split
    · rename_i last hl
      rw [requeue_eq rfl]
      split
      · rename_i d hd
        obtain ⟨hd, e⟩ := Option.filter_eq_some_iff.1 hd
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        obtain ⟨i, hi⟩ := charge_succeeds h (ledgerFinish_ok hc).2.2.2.2.1 hd (occupied_of_source h
          ((borrower (booked_of_synced h) hr).2 _ (e.1 ▸ List.mem_of_getLast? hl)).1) now
        rw [hi]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨s.ipc, by rw [ite_eq_right hr]; rfl⟩

/-- From a state that is `Synced` the removal of a thread succeeds. -/
theorem remove_succeeds (h : Synced s) (ht : s.occupied .thread t = true) (now : UInt64) :
    ∃ s', s.remove t now = .ok s' := by
  have hb : ∃ i, s.ipc.block t now = .ok i := by
    unfold Ipc.State.block
    split
    · rename_i d hd
      split
      · rename_i e
        obtain ⟨i, hi⟩ := charge_succeeds h (c := s.ledger) rfl hd (beq_iff_eq.1 e ▸ ht) now
        rw [show s.ipc.charge d now = .ok i from hi]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := hb
  exact ⟨_, by rw [State.remove, hi]⟩

end Krepi.Proofs.Lifecycle.LedgerLemmas
