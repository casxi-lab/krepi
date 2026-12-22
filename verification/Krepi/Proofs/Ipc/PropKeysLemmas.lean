module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcEntryLemmas
public import Krepi.Proofs.Capabilities.CapWritesLemmas
public import Krepi.Proofs.BudgetLedger.WritesLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.InitEndpointLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RemoveLemmas

/-!
# IPC: the writes of an entry stay within its keys

`State.SameOutside K` is reflexive, transitive and monotone in `K` (`so_refl`, `so_trans`,
`so_mono`); a write of a thread slot, of an endpoint slot, of the capabilities and of the
composed layer of the budget ledger keeps it for the keys that it writes (`so_thread`,
`so_endpoint`, `so_caps`, `account_so`, `block_so`, `requeue_so`, `lend_so`, `finish_so`);
so do the three ends of a wait, the withdrawal of a chain (on a well-formed state whose loans
follow the calls), and `init_endpoint`, `settle`, `reply_deleted`, `drain_step` and `reply`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.PropKeysLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found Entry)
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne writes_refl
  writes_trans)

variable {K K' : List Key} {s t u : State}

/-! ## Keys and `SameOutside` -/

theorem filterMap_mono {α β : Type} {f : α → Option β} {l l' : List α} (h : ∀ x ∈ l, x ∈ l') :
    ∀ y ∈ l.filterMap f, y ∈ l'.filterMap f := fun _ hy => by
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.1 hy; exact List.mem_filterMap.2 ⟨x, h x hx, hfx⟩

theorem ledgerKeys_thread {i : Nat} (h : Key.thread i ∈ K) :
    Krepi.Spec.BudgetLedger.Key.slot i ∈ Key.ledgerKeys K := List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- `SameOutside` of the budget-ledger state is monotone in its keys. -/
theorem bl_mono {L L' : List Krepi.Spec.BudgetLedger.Key} {a b : Krepi.Spec.BudgetLedger.State}
    (hL : ∀ k ∈ L, k ∈ L') (h : Krepi.Spec.BudgetLedger.State.SameOutside L a b) :
    Krepi.Spec.BudgetLedger.State.SameOutside L' a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun i hi => h7 i fun hm => hi (hL _ hm),
    fun k hk => h8 k fun hm => hk (hL _ hm), fun hu => h9 fun hm => hu (hL _ hm)⟩

theorem so_refl : State.SameOutside K s s :=
  ⟨Capabilities.CapWritesLemmas.so_refl, writes_refl _ _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩

theorem so_trans (h : State.SameOutside K s t) (h' : State.SameOutside K t u) :
    State.SameOutside K s u := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h
  obtain ⟨a', b', c', d', e', f', g', i', j', k'⟩ := h'
  exact ⟨Capabilities.CapWritesLemmas.so_trans a a', writes_trans b b', c'.trans c, d'.trans d,
    fun x hx => (e' x hx).trans (e x hx), f'.trans f, g'.trans g,
    fun x hx => (i' x hx).trans (i x hx), fun x hx => (j' x hx).trans (j x hx),
    fun hx => (k' hx).trans (k hx)⟩

theorem so_mono (hK : ∀ k ∈ K, k ∈ K') (h : State.SameOutside K s t) : State.SameOutside K' s t := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h
  exact ⟨Capabilities.CapWritesLemmas.so_mono (filterMap_mono hK) a, bl_mono (filterMap_mono hK) b, c, d,
    fun x hx => e x fun hm => hx (hK _ hm), f, g, fun x hx => i x fun hm => hx (hK _ hm),
    fun x hx => j x fun hm => hx (hK _ hm), fun hx => k fun hm => hx (hK _ hm)⟩

theorem so_thread {i : Nat} {f : ThreadSlot → ThreadSlot} (hk : Key.thread i ∈ K) :
    State.SameOutside K s (s.modifyThread i f) :=
  ⟨Capabilities.CapWritesLemmas.so_refl, writes_refl _ _, rfl, rfl, fun _ _ => rfl, rfl, modifyThread_length ..,
    fun _ _ => rfl, fun _ hj => threadAt_modifyThread_ne s f fun e => hj (e ▸ hk), fun _ => rfl⟩

theorem so_endpoint {i : Nat} {e : Endpoint} (hk : Key.endpoint i ∈ K) :
    State.SameOutside K s (s.setEndpoint i e) :=
  ⟨Capabilities.CapWritesLemmas.so_refl, writes_refl _ _, rfl, rfl, fun _ _ => rfl, setEndpoint_length ..,
    rfl, fun _ hj => endpointAt_setEndpoint_ne s e fun e' => hj (e' ▸ hk), fun _ _ => rfl,
    fun _ => rfl⟩

theorem so_caps {c : Krepi.Spec.Capabilities.State}
    (h : Krepi.Spec.Capabilities.State.SameOutside (Key.capsKeys K) s.caps c) :
    State.SameOutside K s { s with caps := c } :=
  ⟨h, writes_refl _ _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩

theorem so_dispatch {x : Option Dispatch} (hk : Key.dispatch ∈ K) :
    State.SameOutside K s { s with dispatch := x } :=
  ⟨Capabilities.CapWritesLemmas.so_refl, writes_refl _ _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun h => absurd hk h⟩

theorem so_thread_step {i : Nat} {f : ThreadSlot → ThreadSlot} (h : State.SameOutside K s t)
    (hk : Key.thread i ∈ K) : State.SameOutside K s (t.modifyThread i f) :=
  so_trans h (so_thread hk)

theorem so_endpoint_step {i : Nat} {e : Endpoint} (h : State.SameOutside K s t)
    (hk : Key.endpoint i ∈ K) : State.SameOutside K s (t.setEndpoint i e) :=
  so_trans h (so_endpoint hk)

/-- Peels the writes of thread and endpoint slots off the end of a chain of writes, matching
only up to reducible unfolding, and proves the keys of the writes by an assumption or `simp`. -/
macro "so_peel" : tactic => `(tactic| ((repeat' first
  | with_reducible refine so_thread_step ?_ ?_
  | with_reducible refine so_endpoint_step ?_ ?_
  | with_reducible exact so_refl) <;> first | assumption | simp))

/-! ## The charge of the dispatch -/

/-- The charges of the dispatch of `s` write within `K`. -/
def ChargeOk (s : State) (K : List Key) : Prop :=
  ∀ d, s.dispatch = some d → d.thread < 2 ^ 32 ∧ Key.dispatch ∈ K ∧ Key.thread d.thread ∈ K ∧
    Key.thread d.owner.slot.toNat ∈ K ∧
    Key.classLedger (s.ledger.state.recordAt d.owner.slot.toNat).cls ∈ K

theorem chargeOk_of (hw : s.WellFormed) (hK : ∀ k ∈ s.chargeKeys, k ∈ K) : ChargeOk s K :=
  fun d hd => by
    have := hw.2.2.2.2.2.2.2.2; rw [hd] at this
    simp only [State.chargeKeys, hd] at hK
    have hlt : d.thread < s.threadCapacity := by simpa using this
    exact ⟨Nat.lt_trans hlt (Krepi.Proofs.BudgetLedger.threadCapacity_lt s.table),
      hK _ (by simp), hK _ (by simp), hK _ (by simp), hK _ (by simp)⟩

theorem chargeOk_congr (h : ChargeOk s K) (hd : t.dispatch = s.dispatch)
    (hr : ∀ x, (t.ledger.state.recordAt x).cls = (s.ledger.state.recordAt x).cls) : ChargeOk t K :=
  fun d hd' => by rw [hd] at hd'; rw [hr]; exact h d hd'

theorem account_so {d : Dispatch} {now : UInt64} {c : Krepi.Spec.BudgetLedger.Composed}
    (hc : ChargeOk s K) (hd : s.dispatch = some d)
    (h : s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c) :
    State.SameOutside K s { s with ledger := c } := by
  obtain ⟨a, -, b, e, f⟩ := hc d hd
  obtain ⟨st, hst, rfl⟩ := IpcLedgerLemmas.ledgerAccount_ok h
  refine ⟨Capabilities.CapWritesLemmas.so_refl, bl_mono (fun k hk => ?_) (Krepi.Proofs.BudgetLedger.writes_charge hst),
    rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  simp only [Krepi.Spec.BudgetLedger.State.chargeKeys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ledgerKeys_thread e
  · exact List.mem_filterMap.2 ⟨_, f, rfl⟩
  · rw [show (s.threadRef d.thread).slot.toNat = d.thread from UInt32.toNat_ofNat_of_lt' a]
    exact ledgerKeys_thread b

theorem block_so {i : Nat} {now : UInt64} (hc : ChargeOk s K) (hk : Key.thread i ∈ K)
    (h : s.block i now = .ok t) : State.SameOutside K s t := by
  obtain ⟨s1, hs1, rfl⟩ := IpcLedgerLemmas.block_ok h
  refine so_trans ?_ (so_thread hk)
  rcases hs1 with ⟨-, rfl⟩ | ⟨d, c, hd, -, hc', rfl⟩
  · exact so_refl
  · exact so_trans (account_so hc hd hc') (so_dispatch (hc d hd).2.1)

theorem requeue_so {i : Nat} {now : UInt64} (hc : ChargeOk s K) (h : s.requeue i now = .ok t) :
    State.SameOutside K s t := by
  rcases IpcLedgerLemmas.requeue_ok h with rfl | ⟨d, c, hd, -, -, hc', s1, rfl, rfl⟩
  · exact so_refl
  · exact so_trans (account_so hc hd hc') (so_dispatch (hc d hd).2.1)

/-! ## Loans -/

/-- A loan writes the borrower's record and the lender's loan. -/
theorem lend_so {a b : ObjectRef} {c : Krepi.Spec.BudgetLedger.Composed}
    (ha : Key.thread a.slot.toNat ∈ K) (hb : Key.thread b.slot.toNat ∈ K)
    (h : s.ledger.deliver a b = .ok c) : State.SameOutside K s { s with ledger := c } ∧
      ∀ x, (c.state.recordAt x).cls = (s.ledger.state.recordAt x).cls := by
  obtain ⟨st, hl, -, -, rfl⟩ := IpcLedgerLemmas.ledgerDeliver_ok h
  refine ⟨⟨Capabilities.CapWritesLemmas.so_refl, bl_mono (fun k hk => ?_) (Krepi.Proofs.BudgetLedger.writes_lend hl),
    rfl, List.length_set .., fun x hx => ?_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    fun x => ?_⟩
  · simp only [Krepi.Spec.BudgetLedger.lendKeys, List.mem_singleton] at hk
    subst hk; exact ledgerKeys_thread hb
  · have : a.slot.toNat ≠ x := fun e => hx (e ▸ ha)
    simp [Krepi.Spec.BudgetLedger.Composed.lentAt, List.getElem?_set_ne this]
  · obtain ⟨bi, src, eff, -, rfl⟩ := Krepi.Proofs.BudgetLedger.props_lend_ok hl
    rw [Krepi.Proofs.BudgetLedger.recordAt_setRecord]; split <;> simp_all

/-- A slot of a chain of loans is its start or a thread that a slot has lent to. -/
theorem chain_mem {c : Krepi.Spec.BudgetLedger.Composed} : ∀ {n i j : Nat}, j ∈ c.chain i n →
    j = i ∨ ∃ x, c.lentAt x = some j
  | 0, _, _, h => by simp [Krepi.Spec.BudgetLedger.Composed.chain] at h
  | n + 1, i, j, h => by
    simp only [Krepi.Spec.BudgetLedger.Composed.chain, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · split at h
      · rename_i k hk
        rcases chain_mem h with rfl | hx
        · exact Or.inr ⟨i, hk⟩
        · exact Or.inr hx
      · simp at h

/-- On a state whose loans follow the calls, every loan names a slot below $2^{32}$. -/
theorem lent_lt (hw : s.WellFormed) (hL : s.LoansFollowCalls) {x j : Nat}
    (h : s.ledger.lentAt x = some j) : j < 2 ^ 32 := by
  have hx : x < s.threadCapacity := by
    rw [← hw.2.2.2.2.2.1]
    refine Nat.lt_of_not_le fun hl => ?_
    simp [Krepi.Spec.BudgetLedger.Composed.lentAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hl] at h
  have := hL x hx
  simp only [h, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
  rw [← this.2]; exact UInt32.toNat_lt _

theorem fold_so {F : Krepi.Spec.BudgetLedger.State → Nat →
      Except Krepi.Spec.BudgetLedger.Error Krepi.Spec.BudgetLedger.State}
    {L : List Nat} {M : List Krepi.Spec.BudgetLedger.Key}
    (hF : ∀ j ∈ L, ∀ a b, F a j = .ok b → Krepi.Spec.BudgetLedger.State.SameOutside M a b) :
    ∀ {a b}, L.foldlM F a = .ok b → Krepi.Spec.BudgetLedger.State.SameOutside M a b := by
  induction L with
  | nil => intro a b h; rw [List.foldlM_nil, exc_pure_ok] at h; subst h; exact writes_refl _ _
  | cons j L ih =>
    intro a b h
    rw [List.foldlM_cons] at h
    obtain ⟨a1, h1, h⟩ := exc_bind_ok.1 h
    exact writes_trans (hF j (by simp) _ _ h1) (ih (fun j' hj' => hF j' (List.mem_cons_of_mem _ hj')) h)

/-- The end of a call writes the records of the slots of its chain. -/
theorem finish_state_so {c c' : Krepi.Spec.BudgetLedger.Composed} {r : ObjectRef}
    {M : List Krepi.Spec.BudgetLedger.Key}
    (hb : ∀ j ∈ c.chain r.slot.toNat MAX_LOAN_DEPTH, j < 2 ^ 32 ∧ Krepi.Spec.BudgetLedger.Key.slot j ∈ M)
    (h : c.finish r = .ok c') : Krepi.Spec.BudgetLedger.State.SameOutside M c.state c'.state := by
  unfold Krepi.Spec.BudgetLedger.Composed.finish at h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨st, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  rw [exc_pure_ok] at h
  subst h
  refine fold_so (fun j hj a b hF => ?_) h1
  obtain ⟨q, hq, he⟩ := exc_bind_ok.1 hF
  rw [exc_pure_ok] at he; subst he
  refine bl_mono (fun k hk => ?_) (Krepi.Proofs.BudgetLedger.writes_withdraw hq)
  simp only [Krepi.Spec.BudgetLedger.withdrawKeys, List.mem_singleton] at hk; subst hk
  obtain ⟨hlt, hm⟩ := hb j hj
  split
  · rename_i hjr; rw [← hjr]; exact hm
  · rw [show (Krepi.Spec.BudgetLedger.threadRef a.table j).slot.toNat = j from
      UInt32.toNat_ofNat_of_lt' hlt]; exact hm

theorem lentAt_lt {c : Krepi.Spec.BudgetLedger.Composed} {x j : Nat} (h : c.lentAt x = some j) :
    x < c.lentTo.length := Nat.lt_of_not_le fun hl => by
  simp [Krepi.Spec.BudgetLedger.Composed.lentAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hl] at h

/-- The end of the call served by `r` writes the records and loans of its chain and the
loans to `r`. -/
theorem finish_so {r : Nat} {c : Krepi.Spec.BudgetLedger.Composed} (hw : s.WellFormed)
    (hL : s.LoansFollowCalls) (hr : r < 2 ^ 32)
    (hK1 : ∀ j ∈ s.ledger.chain r MAX_LOAN_DEPTH, Key.thread j ∈ K)
    (hK2 : ∀ x, s.ledger.lentAt x = some r → Key.thread x ∈ K)
    (hf : s.ledger.finish (s.threadRef r) = .ok c) : State.SameOutside K s { s with ledger := c } := by
  have hs : (s.threadRef r).slot.toNat = r := UInt32.toNat_ofNat_of_lt' hr
  obtain ⟨-, hcr, -, -, -, hlen, hlent, -⟩ := IpcLedgerLemmas.ledgerFinish_ok hf
  rw [hs] at hlent
  refine ⟨Capabilities.CapWritesLemmas.so_refl, finish_state_so (fun j hj => ⟨?_, ledgerKeys_thread
    (hK1 j (by rwa [hs] at hj))⟩) hf, hcr, hlen, fun x hx => ?_, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  · rw [hs] at hj
    rcases chain_mem hj with rfl | ⟨x, hx⟩
    · exact hr
    · exact lent_lt hw hL hx
  · have h1 : x ∉ s.ledger.chain r MAX_LOAN_DEPTH := fun hm => hx (hK1 x hm)
    have h2 : s.ledger.lentAt x ≠ some r := fun he => hx (hK2 x he)
    rw [hlent x]; simp [h1, h2]

/-- The withdrawal from `r` writes within its keys, on a well-formed state whose loans follow
the calls. -/
theorem withdrawChain_so {r : Nat} {now : UInt64} (hw : s.WellFormed) (hL : s.LoansFollowCalls)
    (hr : r < 2 ^ 32) (h : s.withdrawChain r now = .ok t) : State.SameOutside (s.withdrawKeys r) s t := by
  rcases IpcLedgerLemmas.withdrawChain_ok h with ⟨-, rfl⟩ | ⟨last, c, hl, hlast, hf, hq⟩
  · exact so_refl
  have hK : s.withdrawKeys r = (s.ledger.chain r MAX_LOAN_DEPTH ++ (List.range
      s.ledger.lentTo.length).filter (s.ledger.lentAt · == some r)).map .thread ++ s.chargeKeys := by
    unfold State.withdrawKeys
    rw [show s.chainOf r = s.ledger.chain r MAX_LOAN_DEPTH by simp [State.chainOf, hl]]
    split
    · rename_i he; rw [he] at hlast; cases hlast
    · rfl
  rw [hK]
  refine so_trans (finish_so hw hL hr (fun j hj => by simp [hj]) (fun x hx => by
    simp [hx, lentAt_lt hx]) hf) (requeue_so (chargeOk_congr (chargeOk_of hw
      fun k hk => List.mem_append_right _ hk) rfl fun x => ?_) hq)
  rcases IpcLedgerLemmas.ledgerFinish_records hf x with e | e <;> simp [e]

/-! ## The ends of a wait -/

theorem endReceive_so (r : Nat) (res : Option Results) (p : Option Krepi.Spec.Capabilities.EntryRef)
    (wake : Bool) : State.SameOutside (s.endReceiveKeys r) s (s.endReceive r res p wake) := by
  unfold State.endReceive State.endReceiveKeys State.complete State.enqueue State.modifyReply
    State.modifyEndpoint
  split <;> so_peel

theorem endQueued_so (c : Nat) (res : Option Results) (p : Option Krepi.Spec.Capabilities.EntryRef)
    (wake : Bool) : State.SameOutside (s.endQueuedKeys c) s (s.endQueued c res p wake) := by
  unfold State.endQueued State.endQueuedKeys State.unlinkQueue State.complete State.enqueue
    State.modifyReply State.modifyWait State.modifyEndpoint
  cases hp : (s.waitAt c).prev <;> cases hn : (s.waitAt c).next <;> simp only [hp, hn] <;>
    split <;> so_peel

theorem endDelivered_so {c : Nat} {r : Option Results} {p : Option Krepi.Spec.Capabilities.EntryRef}
    {wake : Bool} {now : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (h : s.endDelivered c r p wake now = .ok t) : State.SameOutside (s.endDeliveredKeys c) s t := by
  obtain ⟨s1, h1, rfl⟩ := IpcEntryLemmas.endDelivered_ok h
  unfold State.endDeliveredKeys
  refine so_trans (so_mono (fun k hk => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
    (withdrawChain_so hw hh.2.2.2.2.2.2.2.1 (UInt32.toNat_lt _) h1)) ?_
  unfold IpcEntryLemmas.endTail State.complete State.enqueue State.modifyReply
  split <;> so_peel

/-! ## The reply capability -/

/-- A lookup finds an entry of the kind that it asks for. -/
theorem lookup_kind {c : Krepi.Spec.Capabilities.State} {caller : ObjectRef} {hd : UInt64}
    {k : Krepi.Spec.Objects.Kind} {rt : UInt8} {f : Found} (h : c.lookup caller hd k rt = .ok f) :
    (c.view caller (Krepi.Spec.Capabilities.Handle.slot hd)).kind = k := by
  unfold Krepi.Spec.Capabilities.State.lookup at h
  obtain ⟨⟨i, e⟩, h1, -⟩ := exc_bind_ok.1 h
  unfold Krepi.Spec.Capabilities.State.resolveHandle at h1
  extract_lets i' e' j7 j6 j5 j4 j3 j2 j1 j0 at h1
  split at h1
  · exact absurd h1 (Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  simp only [j0] at h1
  split at h1
  · exact absurd h1 (Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  simp only [j1] at h1
  split at h1
  · exact absurd h1 (Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  simp only [j2] at h1
  split at h1
  · exact absurd h1 (Capabilities.CapTableLemmas.cap_throw_bind_ne _ _ _)
  rename_i h4
  exact (by simpa [e', i', Krepi.Spec.Capabilities.Checks.lookup] using h4 :
    k = (c.view caller (Krepi.Spec.Capabilities.Handle.slot hd)).kind).symm

/-- The deletion of a reply entry writes within its keys on any state: it releases no
object. -/
theorem remove_reply_so {c c' : Krepi.Spec.Capabilities.State} {p i : Nat}
    (hr : ∀ e, c.entry? p i = some e → e.kind = .reply) (h : c.remove p i = .ok c') :
    Krepi.Spec.Capabilities.State.SameOutside (c.removeKeys p i) c c' := by
  rcases Capabilities.RemoveLemmas.remove_ok h with ⟨e, he, hf, s3, h3, hd⟩ | ⟨rfl, -⟩
  · have hdt : c' = s3 := by
      simp only [Krepi.Spec.Capabilities.State.dropCount, hr e he] at hd
      exact (Except.ok.inj hd).symm
    subst hdt
    unfold Krepi.Spec.Capabilities.State.removeKeys
    split
    rotate_left
    · rename_i he'; rw [he] at he'; cases he'
    rename_i e' he'
    rw [he] at he'; cases he'
    rw [ite_eq_right_of_eq_false _ _ (by simp [hf])]
    exact Capabilities.CapWritesLemmas.so_trans (Capabilities.CapWritesLemmas.rmState_so (p := p) (i := i) fun x hx hl =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hl⟩))))) (Capabilities.CapWritesLemmas.so_trans
        (Capabilities.CapWritesLemmas.so_setEntry (by simp)) (Capabilities.CapWritesLemmas.so_withRecord (by simp) h3))
  · exact Capabilities.CapWritesLemmas.so_refl

/-- The close of a reply capability writes within its keys on any state. -/
theorem close_reply_so {c c' : Krepi.Spec.Capabilities.State} {a : ObjectRef} {hd : UInt64} {f : Found}
    (hl : c.lookupFor a hd .reply = .ok f) (h : c.close a hd = .ok c') :
    Krepi.Spec.Capabilities.State.SameOutside (c.closeKeys a hd) c c' := by
  obtain ⟨i, e, hr, h⟩ := Capabilities.CloseLemmas.close_ok h
  obtain ⟨rfl, -, he, hep, -⟩ := Capabilities.CloseLemmas.resolveHandle_ok hr
  refine remove_reply_so (fun e' he' => ?_) h
  rw [he] at he'; cases he'
  have hv : c.view a (Krepi.Spec.Capabilities.Handle.slot hd) = e := by
    simp [Krepi.Spec.Capabilities.State.view, he, hep]
  rw [← hv]; exact lookup_kind hl

/-! ## The entries but `call` and `receive` -/

theorem initEndpoint_so {ep th : ObjectRef} (h : s.initEndpoint ep th = .ok t) :
    State.SameOutside (initEndpointKeys ep) s t := by
  obtain ⟨-, rfl⟩ := InitEndpointLemmas.initEndpoint_ok h
  exact so_endpoint (by simp [initEndpointKeys])

theorem settle_so {th : ObjectRef} {o : SettleOutcome} {now : UInt64} {r : SettleResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.settle th o now = .ok (t, r)) :
    State.SameOutside (s.settleKeys th o now) s t := by
  obtain ⟨i, hi, hc⟩ := IpcEntryLemmas.settle_ok h
  obtain ⟨rfl, -⟩ := resolveThread_ok hi
  unfold State.settleKeys; rw [h]
  rcases hc with ⟨hq, rfl, rfl⟩ | ⟨hd, he, rfl⟩ | ⟨hn, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · simp only [hq]; exact endQueued_so ..
  · simp only [hd]; exact endDelivered_so hw hh he
  · simp only [hn]; exact endReceive_so ..
  · exact so_refl

theorem replyDeleted_so {c : ObjectRef} {g now : UInt64} {r : SettleResult} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.replyDeleted c g now = .ok (t, r)) :
    State.SameOutside (s.replyDeletedKeys c g now) s t := by
  unfold State.replyDeletedKeys; rw [h]
  rcases IpcEntryLemmas.replyDeleted_ok h with ⟨rfl, rfl⟩ | ⟨i, hi, -, -, he, rfl⟩
  · exact so_refl
  · obtain ⟨rfl, -⟩ := resolveThread_ok hi; exact endDelivered_so hw hh he

theorem drainStep_so {ep : ObjectRef} {now : UInt64} {r : DrainResult} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.drainStep ep now = .ok (t, r)) : State.SameOutside (s.drainStepKeys ep) s t := by
  obtain ⟨i, hi, hc⟩ := IpcEntryLemmas.drainStep_ok h
  obtain rfl := PropStepLemmas.resolveEndpoint_slot hi
  unfold State.drainStepKeys
  rcases hc with ⟨rv, hrv, rfl, -⟩ | ⟨c, hrv, hf, rfl, -⟩ | ⟨c, hrv, hf, hs, he, -⟩ | ⟨-, -, -, rfl, -⟩
  · simp only [hi, hrv]; exact endReceive_so ..
  · simp only [hi, hrv, hf]; exact endQueued_so ..
  · simp only [hi, hrv, hf, hs]; exact endDelivered_so hw hh he
  · exact so_refl

theorem reply_so {p : Party} {hd : UInt64} {w : Words} {now : UInt64} {r : Results}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.reply p hd w now = .ok (t, r)) :
    State.SameOutside (s.replyKeys p hd w now) s t := by
  obtain ⟨f, s1, caps', hf, -, -, h1, h2, rfl, -⟩ := IpcEntryLemmas.reply_ok h
  unfold State.replyKeys; rw [h, hf]
  simp only
  obtain ⟨hcaps, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  refine so_trans (so_trans (so_trans (so_mono (fun k hk => ?_) (withdrawChain_so hw
    hh.2.2.2.2.2.2.2.1 (UInt32.toNat_lt _) h1)) ?_) (so_caps ?_)) (so_thread (by simp))
  · simp [hk]
  · unfold IpcEntryLemmas.replyTail State.complete State.modifyReply; so_peel
  · show Krepi.Spec.Capabilities.State.SameOutside _ s1.caps caps'
    rw [hcaps]
    have h2' : s.caps.close p.process hd = .ok caps' := by rw [← hcaps]; exact h2
    exact Capabilities.CapWritesLemmas.so_mono (fun k hk => List.mem_filterMap.2 ⟨.caps k, by simp [hk], rfl⟩)
      (close_reply_so hf h2')

end Krepi.Proofs.Ipc.PropKeysLemmas
