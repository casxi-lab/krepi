module

public import Krepi.Proofs.BudgetLedger.ChargeLemmas
public import Krepi.Proofs.BudgetLedger.LendLemmas
public import Krepi.Proofs.BudgetLedger.WithdrawLemmas
public import Krepi.Proofs.Ipc.EndQueuedLemmas
public import Krepi.Proofs.Ipc.IpcEntryLemmas
public import Krepi.Proofs.Ipc.Refinement.SizedSpecLemmas
public import Krepi.Statements.Ipc.Premises
public import Krepi.Statements.Ipc.WriteSets
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.Ipc.Refinement.TryLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas

/-!
# IPC: the steps on the ledger succeed

On the premises of the entries, each step on the ledger after the first write
succeeds, with the state that it leaves: the loan of a delivery (`deliver_ready`),
the stop and the requeue of the dispatch (`block_fwd`, `requeue_fwd`), and the
withdrawal from a server (`withdrawChain_fwd`). The code has an object table of its
own, so what it calls on the budget state is stated for every table that resolves
threads as that of the state does (`SameThreads`).

The specification withdraws along the loans and the code along the calls; they
agree (`withdrawReady`). `endTailU` is what both ends of a delivered call write
after the withdrawal.
-/

@[expose] public section

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.BudgetLedger (Composed Source lentContext MAX_LOAN_DEPTH)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.Statements.Ipc (ThreadPoolsAgree DispatchOwnerLive Times SourcesCurrent ServersLive
  probed lastOf)
open Krepi.Proofs.BudgetLedger (lendRecord lentContext_of_none chargeOwner chargeThread
  withdrawnRecord recordAt_setRecord recordAt_setRecord_ne recordAt_of_le length_setRecord
  sameTable_lentAt_lt sameTable_source_lt reap_lender reap_owner_lent charge_recordAt_fields)
open Krepi.Proofs.Ipc.EndQueuedLemmas (wakeTail replyAt_modifyReply)
open Krepi.Proofs.Ipc.IpcEntryLemmas (replyTail)
open Krepi.Proofs.Ipc.IpcStateLemmas (liveThread_iff resolveThread_ok threadRef_slot
  threadAt_modifyThread)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (exc_ok_bind)

namespace Krepi.Proofs.Ipc.Refinement.SpecLemmas

local notation "BState" => Krepi.Spec.BudgetLedger.State

/-! ## Live threads -/

/-- The object table `T` resolves a thread reference exactly when that of the state does. -/
abbrev SameThreads (T : ObjectTable) (s : State) : Prop :=
  ∀ r, isOk (T.resolve r .thread) = isOk (s.table.resolve r .thread)

theorem sameThreads_ledger {s : State} (h : ThreadPoolsAgree s.ledger.state.table s.caps.objects) :
    SameThreads s.ledger.state.table s := fun r => congrArg isOk ((ledger_reads h).2.1 r)

/-- Thread slot `i` holds a live thread. -/
def LiveAt (s : State) (i : Nat) : Prop :=
  i < s.threadCapacity ∧ s.liveThread (s.threadRef i) = true

/-- A live reference is that of its slot. -/
theorem liveAt_of_ref {s : State} {r : ObjectRef} (h : s.liveThread r = true) :
    LiveAt s r.slot.toNat ∧ s.threadRef r.slot.toNat = r := by
  obtain ⟨-, hi, hr, -⟩ := resolveThread_ok (liveThread_iff.1 h)
  exact ⟨⟨hi, by rw [hr]; exact h⟩, hr⟩

/-- The ledger resolves the live references. -/
theorem resolve_iff {σ : BState} {s : State} {r : ObjectRef} {i : Nat}
    (hT : SameThreads σ.table s) :
    σ.resolve r = .ok i ↔ s.liveThread r = true ∧ r.slot.toNat = i := by
  have h := hT r
  unfold BudgetLedger.State.resolve State.liveThread
  revert h
  cases σ.table.resolve r .thread <;> cases s.table.resolve r .thread <;> simp [isOk]

theorem resolve_at {σ : BState} {s : State} {i : Nat} (hT : SameThreads σ.table s)
    (h : LiveAt s i) : σ.resolve (s.threadRef i) = .ok i :=
  (resolve_iff hT).2 ⟨h.2, threadRef_slot h.1⟩

/-! ## The loans and the calls -/

/-- What every write entry knows of the loans. -/
structure LoanFacts (s : State) : Prop where
  sized : Sized s
  pools : ThreadPoolsAgree s.ledger.state.table s.caps.objects
  loans : s.ledger.LoansMatch
  calls : s.LoansFollowCalls

/-- A loan: its lender waits in a delivered call to its borrower, another thread, whose
source is the context lent. -/
theorem loan_facts {s : State} (h : LoanFacts s) {i j : Nat} (hl : s.ledger.lentAt i = some j) :
    i < s.threadCapacity ∧ j ≠ i ∧
      (s.ledger.state.recordAt j).source = some (s.ledger.lentContext i) ∧
      (s.replyAt i).call = .delivered ∧ s.serverOf i = j := by
  have hi : i < s.threadCapacity := h.sized.lent ▸ sameTable_lentAt_lt hl
  have h1 := (h.loans i (h.sized.slots ▸ hi)).1
  have h2 := h.calls i hi
  simp only [Composed.loanOk, hl, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.all_some] at h1 h2
  exact ⟨hi, h1.1, h1.2, h2.1, h2.2⟩

/-- A thread without a delivered call has lent to none. -/
theorem lentAt_idle {s : State} (h : LoanFacts s) {i : Nat}
    (hc : (s.replyAt i).call ≠ .delivered) : s.ledger.lentAt i = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hl => hc (loan_facts h hl).2.2.2.1

/-- A thread with a source is in the thread pool and has a lender. -/
theorem lender_of_source {s : State} (h : LoanFacts s) {j : Nat}
    (hs : (s.ledger.state.recordAt j).source.isSome) :
    j < s.threadCapacity ∧ ∃ i, s.ledger.lentAt i = some j := by
  obtain ⟨src, hs⟩ := Option.isSome_iff_exists.1 hs
  have hj : j < s.threadCapacity := h.sized.records ▸ sameTable_source_lt (by rw [hs]; simp)
  obtain ⟨i, -, hl, -⟩ := reap_lender h.loans (h.sized.slots ▸ hj) hs
  exact ⟨hj, i, hl⟩

/-! ## The loan of a delivery -/

/-- `lend` succeeds on what `lend_ok` takes from its success. -/
theorem lend_fwd {σ : BState} {a b : ObjectRef} {li bi oi : Nat} (ha : σ.resolve a = .ok li)
    (hb : σ.resolve b = .ok bi) (ho : σ.resolve (lentContext a (σ.recordAt li)).1 = .ok oi)
    (hs : (σ.recordAt bi).source = none) (h1 : bi ≠ li) (h2 : bi ≠ oi)
    (hd : (lentContext a (σ.recordAt li)).2 ≤ MAX_LOAN_DEPTH) :
    σ.lend a b = .ok (σ.setRecord bi (lendRecord (σ.recordAt bi) a (σ.recordAt li))) := by
  unfold BudgetLedger.State.lend lendRecord
  rw [ha]
  simp only [exc_ok_bind, hb]
  cases hl : (σ.recordAt li).source with
  | none =>
    rw [lentContext_of_none hl] at hd ⊢
    simp [hs, h1, Nat.not_lt.2 hd, pure, Except.pure, bind, Except.bind]
  | some src =>
    generalize lentContext a (σ.recordAt li) = p at ho hd ⊢
    simp [ho, hs, h1, h2, Nat.not_lt.2 hd, pure, Except.pure, bind, Except.bind]

/-- The ledger after the loan of the context of thread slot `c` to thread slot `k`. -/
def lentLedger (s : State) (c k : Nat) : Composed :=
  { s.ledger with
    state := s.ledger.state.setRecord k
      (lendRecord (s.ledger.state.recordAt k) (s.threadRef c) (s.ledger.state.recordAt c))
    lentTo := s.ledger.lentTo.set c (some k) }

/-- The loan of a delivery succeeds, on the ledger of the state and with the table of the
code: the caller `c` and the receiver `k` are in no delivered call, `k` serves none, and the
depth is within the bound. -/
theorem deliver_ready {s : State} {c k : Nat} (h : LoanFacts s) (hS : s.ServingMatches)
    (hc : LiveAt s c) (hk : LiveAt s k) (hck : k ≠ c) (hcd : (s.replyAt c).call ≠ .delivered)
    (hkd : (s.replyAt k).call ≠ .delivered) (hsv : (s.replyAt k).serving = none)
    (hd : s.loanDepth c (s.threadRef c) ≤ MAX_LOAN_DEPTH) :
    (∀ T, SameThreads T s →
      ({ s.ledger.state with table := T } : BState).lend (s.threadRef c) (s.threadRef k) =
        .ok { (lentLedger s c k).state with table := T }) ∧
    s.ledger.deliver (s.threadRef c) (s.threadRef k) = .ok (lentLedger s c k) := by
  have hnk := lentAt_idle h hkd
  have hks : (s.ledger.state.recordAt k).source = none := by
    refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
    obtain ⟨-, i, hl⟩ := lender_of_source h hs
    obtain ⟨hi, -, -, hdi, hv⟩ := loan_facts h hl
    have := (hS i hi).2 hdi
    rw [hv, hsv] at this
    cases this
  obtain ⟨o, hO, hok, ho⟩ : ∃ o, LiveAt s o ∧ k ≠ o ∧
      (lentContext (s.threadRef c) (s.ledger.state.recordAt c)).1 = s.threadRef o := by
    cases hs : (s.ledger.state.recordAt c).source with
    | none => exact ⟨c, hc, hck, by rw [lentContext_of_none hs]⟩
    | some src =>
      have hcs := h.sized.slots ▸ hc.1
      obtain ⟨i, hi, hl, ho⟩ := reap_owner_lent h.loans src.depth c src.owner hcs hs
      rw [(ledger_reads h.pools).1] at ho
      have hlive := (h.loans c hcs).2.2
      simp only [Composed.sourceLive, hs] at hlive
      split at hlive
      · rename_i j hj
        have hj := ((resolve_iff (sameThreads_ledger h.pools)).1 hj).1
        refine ⟨i, ⟨h.sized.slots ▸ hi, ho ▸ hj⟩, fun e => hl (e ▸ hnk), ?_⟩
        simp only [lentContext, hs, ho]
      · cases hlive
  have key : ∀ T, SameThreads T s →
      ({ s.ledger.state with table := T } : BState).lend (s.threadRef c) (s.threadRef k) =
        .ok { (lentLedger s c k).state with table := T } := fun T hT =>
    lend_fwd (σ := { s.ledger.state with table := T }) (resolve_at hT hc) (resolve_at hT hk)
      ((congrArg _ ho).trans (resolve_at hT hO)) hks hck hok hd
  have h1 : s.ledger.state.lend (s.threadRef c) (s.threadRef k) = .ok (lentLedger s c k).state :=
    key _ (sameThreads_ledger h.pools)
  refine ⟨key, ?_⟩
  unfold Composed.deliver
  rw [h1]
  simp only [threadRef_slot hc.1, threadRef_slot hk.1, lentAt_idle h hcd, hnk]
  rfl

/-! ## The charge of the dispatch -/

/-- The budget state after the charge of the dispatch `d` up to `now`. -/
def charged (σ : BState) (d : Dispatch) (now : UInt64) : BState :=
  let x := chargeOwner σ d.owner.slot.toNat d.since.toNat now.toNat
  x.setRecord d.thread (chargeThread (x.recordAt d.thread) d.since.toNat now.toNat)

/-- The charge of a dispatch succeeds where its thread and its owner are live. -/
theorem ledgerCharge_fwd {s : State} {T : ObjectTable} {d : Dispatch} (hT : SameThreads T s)
    (ht : LiveAt s d.thread) (ho : s.liveThread d.owner = true) (now : UInt64) :
    ({ s.ledger.state with table := T } : BState).charge (s.threadRef d.thread) d.owner d.since
      now = .ok { charged s.ledger.state d now with table := T } := by
  unfold BudgetLedger.State.charge
  rw [resolve_at (σ := { s.ledger.state with table := T }) hT ht,
    (resolve_iff (σ := { s.ledger.state with table := T }) hT).2 ⟨ho, rfl⟩]
  rfl

/-- The state with the dispatch `d` charged up to `now`. -/
def chargedState (s : State) (d : Dispatch) (now : UInt64) : State :=
  { s with ledger := { s.ledger with state := charged s.ledger.state d now } }

theorem charge_fwd {s : State} {d : Dispatch}
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (ht : LiveAt s d.thread)
    (ho : s.liveThread d.owner = true) (now : UInt64) :
    s.charge d now = .ok (chargedState s d now) := by
  have h : s.ledger.state.charge (s.threadRef d.thread) d.owner d.since now =
      .ok (charged s.ledger.state d now) := ledgerCharge_fwd (sameThreads_ledger hp) ht ho now
  unfold State.charge State.withLedger Composed.account
  simp only [h]
  rfl

/-- The stop of the running thread succeeds. -/
theorem block_fwd {s : State} {d : Dispatch}
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (hd : s.dispatch = some d)
    (ht : LiveAt s d.thread) (ho : DispatchOwnerLive s) (now : UInt64) :
    s.block d.thread now = .ok (({ chargedState s d now with dispatch := none } :
      State).modifyThread d.thread fun t => { t with run := .blocked }) := by
  unfold State.block
  simp only [hd, beq_self_eq_true, ↓reduceIte, charge_fwd hp ht (ho d hd)]
  rfl

/-- The state after `requeue` of thread slot `j`: the dispatch charged and continued on the
present context when `j` runs. -/
def requeued (s : State) (j : Nat) (now : UInt64) : State :=
  match s.dispatch with
  | some d =>
    if d.thread = j ∧ (s.threadAt j).run = .running then
      { chargedState s d now with dispatch := some ⟨j, now, s.contextOwner j⟩ }
    else s
  | none => s

/-- The requeue of a live thread succeeds. -/
theorem requeue_fwd {s : State} {j : Nat}
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (hj : LiveAt s j)
    (ho : DispatchOwnerLive s) (now : UInt64) : s.requeue j now = .ok (requeued s j now) := by
  unfold State.requeue requeued
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    by_cases h : d.thread = j ∧ (s.threadAt j).run = .running
    · obtain ⟨rfl, hr⟩ := h
      have hs := (charge_recordAt_fields
        (ledgerCharge_fwd (sameThreads_ledger hp) hj (ho d hd) now) d.thread).2.2.2.1
      have hc : (chargedState s d now).contextOwner d.thread = s.contextOwner d.thread := by
        unfold State.contextOwner
        rw [show ((chargedState s d now).ledger.state.recordAt d.thread).source =
          (s.ledger.state.recordAt d.thread).source from hs]
        rfl
      simp only [hr, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte,
        charge_fwd hp hj (ho d hd), Except.map, hc]
    · dsimp only
      rw [ite_eq_right h, ite_eq_right (by simpa using h)]

/-- A requeue keeps the period and the epoch of the ledger. -/
theorem requeued_clock (s : State) (j : Nat) (now : UInt64) :
    (requeued s j now).ledger.state.ledger.P = s.ledger.state.ledger.P ∧
      (requeued s j now).ledger.state.ledger.E = s.ledger.state.ledger.E := by
  unfold requeued
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `available` succeeds of a live thread and gives the owner of its context. -/
theorem available_fwd {s : State} {T : ObjectTable} {j : Nat} (hT : SameThreads T s)
    (hj : LiveAt s j) (now : UInt64) :
    ∃ a, ({ s.ledger.state with table := T } : BState).available (s.threadRef j) now = .ok a ∧
      a.owner = s.contextOwner j := by
  unfold BudgetLedger.State.available
  rw [resolve_at (σ := { s.ledger.state with table := T }) hT hj]
  refine ⟨_, rfl, ?_⟩
  change BudgetLedger.contextOwner _ (s.ledger.state.recordAt j) = _
  unfold BudgetLedger.contextOwner State.contextOwner
  cases (s.ledger.state.recordAt j).source <;> rfl

/-! ## The times -/

/-- `Times` reads the dispatch, the ledger and three fields of each record. -/
theorem times_congr {s s' : State} {now : Nat} (h : Times s now) (hd : s'.dispatch = s.dispatch)
    (hl : s'.ledger.state.ledger = s.ledger.state.ledger)
    (hr : ∀ i, let x := s'.ledger.state.recordAt i; let y := s.ledger.state.recordAt i
      x.spent = y.spent ∧ x.cls = y.cls ∧ x.cpu = y.cpu) : Times s' now := by
  unfold Times at h ⊢
  rw [hl, hd]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun d hdd => ?_⟩
  simp only [(hr _).1, (hr _).2.1, (hr _).2.2]
  exact h.2.2.2.2 d hdd

theorem times_lent {s : State} {now : Nat} (h : Times s now) (c k : Nat) :
    Times { s with ledger := lentLedger s c k } now := by
  refine times_congr h rfl rfl fun i => ?_
  simp only [lentLedger, recordAt_setRecord]
  split
  · rename_i hi
    rw [hi.1]
    exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The chain of the loans and the walk along the calls -/

/-- Whether thread slot `j` has a source, which a withdrawal clears. -/
abbrev hasSource (s : State) (j : Nat) : Bool := (s.ledger.state.recordAt j).source.isSome

/-- A thread holds a loan exactly when it has a source. -/
theorem holdsLoan_iff {s : State} (h : LoanFacts s) (v : Nat) : s.holdsLoan v = hasSource s v := by
  have hi : ∀ i : Nat, s.ledger.lentTo[i]? = some (some v) ↔ s.ledger.lentAt i = some v :=
    fun i => by simp [Composed.lentAt, List.getD_eq_getElem?_getD, Option.getD_eq_iff]
  rw [Bool.eq_iff_iff]
  simp only [State.holdsLoan, List.any_eq_true, beq_iff_eq, exists_eq_right,
    List.mem_iff_getElem?, hi]
  exact ⟨fun ⟨_, hl⟩ => by simp [hasSource, (loan_facts h hl).2.2.1],
    fun hs => (lender_of_source h hs).2⟩

/-- The next lender: a delivered call has lent to its server exactly when the server has a
source, which is then the loan of this call. -/
theorem lentAt_server {s : State} (h : LoanFacts s) (hS : s.ServingMatches) {p : Nat}
    (hp : p < s.threadCapacity) (hd : (s.replyAt p).call = .delivered) :
    s.ledger.lentAt p = if hasSource s (s.serverOf p) then some (s.serverOf p) else none := by
  cases hl : s.ledger.lentAt p with
  | some j =>
    obtain ⟨-, -, hs, -, rfl⟩ := loan_facts h hl
    simp [hasSource, hs]
  | none =>
    refine (ite_eq_right fun hs => ?_).symm
    obtain ⟨-, i, hi⟩ := lender_of_source h hs
    obtain ⟨hic, -, -, hdi, hv⟩ := loan_facts h hi
    have h1 := (hS i hic).2 hdi
    rw [hv, (hS p hp).2 hd] at h1
    rw [Option.some.inj h1, hi] at hl
    cases hl

/-- The slots of a chain have the owner of the first at depths that grow, so no slot is met
twice. -/
theorem chain_nodup {s : State} (h : LoanFacts s) : ∀ (n v : Nat) (src : Source),
    (s.ledger.state.recordAt v).source = some src → (s.ledger.chain v n).Nodup ∧
      ∀ x ∈ s.ledger.chain v n, ∃ d, src.depth ≤ d ∧
        (s.ledger.state.recordAt x).source = some ⟨src.owner, d⟩ := by
  intro n
  induction n with
  | zero => intro v src _; simp [Composed.chain]
  | succ n ih =>
    intro v src hs
    cases hl : s.ledger.lentAt v with
    | none => simpa [Composed.chain, hl] using ⟨src.depth, Nat.le_refl _, hs⟩
    | some j =>
      have hj := (loan_facts h hl).2.2.1
      simp only [Composed.lentContext, hs] at hj
      obtain ⟨hn, hm⟩ := ih j _ hj
      simp only [Composed.chain, hl, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨fun hv => ?_, hn⟩, ⟨src.depth, Nat.le_refl _, hs⟩, fun x hx => ?_⟩
      · obtain ⟨d, hd, he⟩ := hm v hv
        rw [hs, Option.some.injEq] at he
        rw [he] at hd
        exact Nat.not_succ_le_self _ hd
      · obtain ⟨d, hd, he⟩ := hm x hx
        exact ⟨d, Nat.le_of_succ_le hd, he⟩

/-- The withdrawal from thread slot `v` can be made: each slot that the code probes holds a
live thread, whose call, if it is delivered, waits on a present endpoint; and the chain is that
of the probes, but for one that finds no source, without repetition. -/
structure WithdrawReady (s : State) (v : Nat) : Prop where
  probe : ∀ j ∈ probed s v MAX_LOAN_DEPTH, LiveAt s j ∧ ((s.replyAt j).call = .delivered →
    isOk (s.table.resolve (s.waitAt j).source .endpoint) = true)
  chain : s.chainOf v = (probed s v MAX_LOAN_DEPTH).filter (hasSource s)
  nodup : (s.chainOf v).Nodup

/-- The premises of the entries make a withdrawal ready. Those on the servers are needed only
from a thread that is itself in a delivered call. -/
theorem withdrawReady {s : State} {v : Nat} (h : LoanFacts s) (hv : LiveAt s v)
    (hC : s.CallsWait) (hS : (s.replyAt v).call = .delivered →
      s.ServingMatches ∧ ServersLive s ∧ SourcesCurrent s) : WithdrawReady s v := by
  have key : ∀ (n v : Nat), LiveAt s v → ((s.replyAt v).call = .delivered →
      s.ServingMatches ∧ ServersLive s ∧ SourcesCurrent s) →
      (∀ j ∈ probed s v n, LiveAt s j ∧ ((s.replyAt j).call = .delivered →
        isOk (s.table.resolve (s.waitAt j).source .endpoint) = true)) ∧
      (hasSource s v = true → s.ledger.chain v n = (probed s v n).filter (hasSource s)) := by
    intro n
    induction n with
    | zero => intro v _ _; exact ⟨fun j hj => by simp [probed] at hj, fun _ => rfl⟩
    | succ n ih =>
      intro v hv hS
      have next := fun hd => ih _ (liveAt_of_ref ((hS hd).2.1 v hv.1 hd)).1 fun _ => hS hd
      refine ⟨fun j hj => ?_, fun hs => ?_⟩
      · simp only [probed, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact ⟨hv, fun hd => (hS hd).2.2 j hv.1 (.inl ((hC j hv.1).1.1 (by simp [hd])))⟩
        · split at hj
          · rename_i hd
            exact (next (by simpa using (Bool.and_eq_true_iff.1 hd).2)).1 j hj
          · cases hj
      · by_cases hd : (s.replyAt v).call = .delivered
        · simp only [Composed.chain, probed, List.filter_cons_of_pos hs, hs, hd, Bool.and_self,
            lentAt_server h (hS hd).1 hv.1 hd, beq_self_eq_true, ↓reduceIte]
          cases hq : hasSource s (s.serverOf v)
          · cases n with
            | zero => rfl
            | succ n => simp [probed, hq]
          · exact congrArg _ ((next hd).2 hq)
        · simp [Composed.chain, probed, lentAt_idle h hd, hd, hs]
  obtain ⟨hp, hc⟩ := key MAX_LOAN_DEPTH v hv hS
  refine ⟨hp, ?_, ?_⟩ <;> unfold State.chainOf <;> rw [holdsLoan_iff h] <;>
    cases hs : hasSource s v
  · simp [MAX_LOAN_DEPTH, probed, hs]
  · exact hc hs
  · exact List.nodup_nil
  · obtain ⟨src, hs⟩ := Option.isSome_iff_exists.1 hs
    exact (chain_nodup h _ v src hs).1

/-! ## The withdrawals -/

/-- `withdraw` of a reference that resolves. -/
theorem withdraw_fwd {σ : BState} {b : ObjectRef} {j : Nat} (h : σ.resolve b = .ok j) :
    σ.withdraw b = .ok (if (σ.recordAt j).source.isSome then
      (.withdrawn, σ.setRecord j (withdrawnRecord (σ.recordAt j))) else (.none, σ)) := by
  unfold BudgetLedger.State.withdraw
  rw [h]
  cases hs : (σ.recordAt j).source <;> simp only [exc_ok_bind, hs] <;> rfl

/-- The budget state with the slots of `L` withdrawn, one after the other. -/
def withdrawnAt (σ : BState) (L : List Nat) : BState :=
  L.foldl (fun σ j => σ.setRecord j (withdrawnRecord (σ.recordAt j))) σ

theorem withdrawnAt_concat (σ : BState) (L : List Nat) (j : Nat) :
    withdrawnAt σ (L ++ [j]) =
      (withdrawnAt σ L).setRecord j (withdrawnRecord ((withdrawnAt σ L).recordAt j)) := by
  simp [withdrawnAt]

theorem withdrawnAt_reads (L : List Nat) (σ : BState) :
    (withdrawnAt σ L).ledger = σ.ledger ∧ (withdrawnAt σ L).table = σ.table ∧
      (withdrawnAt σ L).records.length = σ.records.length ∧
      ∀ x, (withdrawnAt σ L).recordAt x =
        if x ∈ L then withdrawnRecord (σ.recordAt x) else σ.recordAt x := by
  induction L generalizing σ with
  | nil => exact ⟨rfl, rfl, rfl, fun x => by simp [withdrawnAt]⟩
  | cons j L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (σ.setRecord j (withdrawnRecord (σ.recordAt j)))
    refine ⟨h1, h2, h3.trans (length_setRecord _ _ _), fun x => (h4 x).trans ?_⟩
    have hx : (σ.setRecord j (withdrawnRecord (σ.recordAt j))).recordAt x =
        if x = j then withdrawnRecord (σ.recordAt x) else σ.recordAt x := by
      rw [recordAt_setRecord]
      by_cases hx : x = j
      · subst hx
        by_cases hl : x < σ.records.length
        · simp [hl]
        · rw [recordAt_of_le (Nat.le_of_not_lt hl)]
          simp [hl, BudgetLedger.Record.cleared]
      · simp [hx]
    rw [hx]
    by_cases hj : x = j <;> by_cases hL : x ∈ L <;> simp [hj, hL]

/-- The ledger after the withdrawal from thread slot `v`. -/
def withdrawnLedger (s : State) (v : Nat) : Composed :=
  { s.ledger with
    state := withdrawnAt s.ledger.state (s.chainOf v)
    lentTo := (s.chainOf v).foldl (fun l j => l.set j none)
      (s.ledger.lentTo.map fun l => if l = some v then none else l) }

theorem withdrawnLedger_nil {s : State} {v : Nat} (h : s.chainOf v = []) :
    withdrawnLedger s v = s.ledger := by
  have hl : ∀ l ∈ s.ledger.lentTo, (if l = some v then none else l) = id l := by
    refine fun l hl => ite_eq_right fun e => ?_
    have : s.holdsLoan v = true := List.any_eq_true.2 ⟨l, hl, by simp [e]⟩
    simp [State.chainOf, this, MAX_LOAN_DEPTH, Composed.chain] at h
  simp only [withdrawnLedger, h, List.foldl_nil, List.map_congr_left hl, List.map_id]
  rfl

private theorem withdraw_fold {F : BState → Nat → Except BudgetLedger.Error BState}
    {T : ObjectTable} {L : List Nat} {σ : BState}
    (hF : ∀ τ : BState, ∀ j ∈ L, τ.table = T → (τ.recordAt j).source.isSome →
      F τ j = .ok (τ.setRecord j (withdrawnRecord (τ.recordAt j))))
    (ht : σ.table = T) (hn : L.Nodup) (hs : ∀ j ∈ L, (σ.recordAt j).source.isSome) :
    L.foldlM F σ = .ok (withdrawnAt σ L) := by
  induction L generalizing σ with
  | nil => rfl
  | cons j L ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    rw [List.foldlM_cons, hF σ j List.mem_cons_self ht (hs j List.mem_cons_self)]
    refine ih (fun τ x hx => hF τ x (List.mem_cons_of_mem _ hx)) ht hn fun x hx => ?_
    rw [recordAt_setRecord_ne _ _ (by rintro rfl; exact hj hx)]
    exact hs x (List.mem_cons_of_mem _ hx)

/-- The end of a call on the ledger succeeds, with every slot of the chain withdrawn. -/
theorem finish_fwd {s : State} {v : Nat} (hr : WithdrawReady s v)
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (hl : s.holdsLoan v = true) :
    s.ledger.finish (s.threadRef v) = .ok (withdrawnLedger s v) := by
  have hc : s.chainOf v = s.ledger.chain v MAX_LOAN_DEPTH := by simp [State.chainOf, hl]
  have hm : ∀ j ∈ s.ledger.chain v MAX_LOAN_DEPTH, LiveAt s j ∧ hasSource s j = true :=
    fun j hj => by
      rw [← hc, hr.chain, List.mem_filter] at hj
      exact ⟨(hr.probe j hj.1).1, hj.2⟩
  have hv : v < s.threadCapacity := (hr.probe v (by simp [MAX_LOAN_DEPTH, probed])).1.1
  unfold Composed.finish
  simp only [threadRef_slot hv, show s.ledger.lentTo.any (· == some v) = true from hl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withdraw_fold (T := s.ledger.state.table) (fun τ j hj ht hs => ?_) rfl (hc ▸ hr.nodup)
    fun j hj => (hm j hj).2]
  · simp only [withdrawnLedger, hc]
    rfl
  · have href : (if j = v then s.threadRef v else BudgetLedger.threadRef τ.table j) =
        s.threadRef j := by
      split
      · rename_i e; rw [e]
      · rw [ht, (ledger_reads hp).1]
    rw [href, withdraw_fwd (resolve_at (ht ▸ sameThreads_ledger hp) (hm j hj).1), ite_eq_left hs]
    rfl

/-- The withdrawal from thread slot `v` succeeds: nothing without a loan, and otherwise the
chain withdrawn and its last thread requeued. -/
theorem withdrawChain_fwd {s : State} {v : Nat} (hr : WithdrawReady s v)
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (ho : DispatchOwnerLive s)
    (now : UInt64) :
    s.withdrawChain v now = .ok (match lastOf s v with
      | none => s
      | some j => requeued { s with ledger := withdrawnLedger s v } j now) := by
  unfold State.withdrawChain lastOf
  cases hl : (s.chainOf v).getLast? with
  | none => rfl
  | some j =>
    have hh : s.holdsLoan v = true := by
      by_contra h
      simp [State.chainOf, h] at hl
    have hj := List.mem_of_getLast? hl
    rw [hr.chain, List.mem_filter] at hj
    simp only [State.withLedger, finish_fwd hr hp hh, exc_ok_bind]
    refine requeue_fwd (s := { s with ledger := withdrawnLedger s v }) ?_ (hr.probe j hj.1).1 ho now
    simpa only [withdrawnLedger, (withdrawnAt_reads _ _).2.1] using hp

theorem times_withdrawn {s : State} {now : Nat} (h : Times s now) (v : Nat) :
    Times { s with ledger := withdrawnLedger s v } now := by
  obtain ⟨h1, -, -, h4⟩ := withdrawnAt_reads (s.chainOf v) s.ledger.state
  refine times_congr h rfl h1 fun i => ?_
  simp only [withdrawnLedger, h4]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The writes after the withdrawal -/

/-- The writes of the end of the delivered call of `c` served by `v` after the withdrawal, in
the order of the code: `endTail` with the `serving` of `v` cleared without a test. -/
def endTailU (s : State) (c v : Nat) (r : Option Results) (p : Option EntryRef) (wake : Bool) :
    State :=
  wakeTail ((s.modifyReply c fun x => { x with generation := x.generation + 1, call := .none })
    |>.modifyReply v fun x => { x with serving := none }) c r p wake

/-- Where the server serves the call, the end of a delivered call is the withdrawal and
`endTailU`. -/
theorem endDelivered_fwd {s s1 : State} {c : Nat} {now : UInt64}
    (h1 : s.withdrawChain (s.serverOf c) now = .ok s1)
    (hs : (s.replyAt (s.serverOf c)).serving = some c) (r : Option Results) (p : Option EntryRef)
    (wake : Bool) :
    s.endDelivered c r p wake now = .ok (endTailU s1 c (s.serverOf c) r p wake) := by
  have h2 : s1.replyAt (s.serverOf c) = s.replyAt (s.serverOf c) := by
    simp only [State.replyAt, State.threadAt, (IpcLedgerLemmas.withdrawChain_frame h1).2.2.1]
  have e : ∀ (u : State) (v : Nat) (f g : ReplyRecord → ReplyRecord),
      f (u.replyAt v) = g (u.replyAt v) → u.modifyReply v f = u.modifyReply v g :=
    fun u v f g h => by
      unfold State.modifyReply State.modifyThread
      dsimp only
      rw [show f (u.threadAt v).reply = g (u.threadAt v).reply from h]
  unfold State.endDelivered
  simp only [h1, exc_ok_bind]
  refine congrArg (fun u => Except.ok (wakeTail u c r p wake)) (e _ _ _ _ (ite_eq_left ?_))
  rw [← h2] at hs
  rw [replyAt_modifyReply, beq_iff_eq]
  split
  · rename_i hc; rw [hc.1] at hs; exact hs
  · exact hs

/-- The writes of `reply` after the withdrawal are `endTailU` with the replied words. -/
theorem replyTail_eq (s : State) (c r : Nat) (w : Words) :
    (replyTail s c r w).enqueue c = endTailU s c r (some (.replied w)) none true := by
  refine ReplyEntryLemmas.replyEntry_ext rfl rfl rfl rfl (by simp [replyTail, endTailU, wakeTail,
    State.enqueue, State.complete, State.modifyReply]) fun x => ?_
  simp only [replyTail, endTailU, wakeTail, State.enqueue, State.complete, State.modifyReply,
    ↓reduceIte, threadAt_modifyThread, IpcStateLemmas.modifyThread_length]
  by_cases hl : c < s.threads.length <;> by_cases hc : x = c <;> by_cases hr : x = r <;> simp_all

end Krepi.Proofs.Ipc.Refinement.SpecLemmas
