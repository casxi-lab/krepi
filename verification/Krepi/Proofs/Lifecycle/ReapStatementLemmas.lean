module

public import Krepi.Proofs.Lifecycle.ReleaseLemmas
public import Krepi.SpecProperties.Lifecycle.Align
public import Krepi.SpecProperties.Lifecycle.AlignParts
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what the statements about the reap say

Each lemma here is a clause of a statement about the entry `reap`, or about the release of a dead
child in a destruction, read from the state that the release leaves:

- the quotas, the holdings, the pools, the children and the handles after a reap at Dead
  (`quotas_reaped`, `holdings_reaped`, `reap_atDead`);
- the steps that it takes in the objects layer and in the ledger (`reap_projects`,
  `reap_projectsLedger`);
- the agreement of the homes with the two thread pools (`homes_agree`, `homes_released`);
- the order of the children (`childrenInOrder_reap`);
- what it writes (`slotsReaped_of_reaped`, `reap_writes`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReapStatementLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Item ObjectRef Owner Pool Slot SplitItem)
open Krepi.Proofs.Lifecycle.EntryLemmas (Charged requeued)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas
open Krepi.Proofs.Lifecycle.ReleaseLemmas
open Krepi.SpecProperties.Lifecycle

variable {s s' : State} {i t u : Nat} {p q : ObjectRef} {now h : UInt64} {c : Ipc.Party}

/-! ## The homes and the thread pools -/

/-- A slot of the thread pool agrees in `homes` and in the two object tables. -/
theorem slotAgrees_of_holds (hs : s.Holds) {x : Nat} (hx : x < s.table.capacity .thread) :
    slotAgrees s x := by
  obtain ⟨h1, -, h3, -, h5⟩ := hs.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, BudgetLedger.threadSlot_threadRef_congr (by
    simp only [Objects.ObjectTable.numberNat, h3]) (h5 x hx), ?_⟩
  · simp only [BudgetLedger.Composed.allocatedAt, State.occupied, State.ownerAt, h5 x hx]
    cases s.table.slot? .thread x <;> rfl
  · have hm := h1 x hx
    unfold State.paired at hm
    cases hh : s.homeAt x with
    | none => rw [hh] at hm; simpa using hm
    | some p =>
      rw [hh] at hm
      simp only [Bool.and_eq_true] at hm
      rw [hm.1.1.1.1]
      rfl

/-- The first clause of `HomesMatchPools`, for a state that keeps the invariants. -/
theorem homes_agree (hs : s.Holds) :
    (∀ x < s.table.capacity .thread, slotAgrees s x ∧ ∀ p ∈ s.homeAt x, s.live p = true) ∧
      s.ledger.state.table.capacity .thread = s.table.capacity .thread ∧
      (∀ p : ObjectRef, s.live p = true → ∃ x < s.table.capacity .thread, s.homeAt x = some p ∧
        ∀ y < s.table.capacity .thread, s.homeAt y = some p → y = x) ∧
      s.ipc.HomesDistinct s.homeAt := by
  have hp := hs.2.2.2.2.2.2.2.2.2.2.1
  have hu : ∀ {x p}, s.homeAt x = some p → _ := fun h => home_unique hs.1 hp h
  refine ⟨fun x hx => ⟨slotAgrees_of_holds hs hx, fun p hh => (hu hh).2.2.2.1⟩, hp.2.2.2.1,
    fun p hl => ?_, fun x _ y _ hne he => ?_⟩
  · obtain ⟨hr, -, ho⟩ := processRef_of_live hl
    obtain ⟨x, -, -, hh, hx⟩ := thread_of_process hs.1 hp ho
    rw [hr] at hh
    exact ⟨x, hx, hh, fun y _ hy =>
      Option.some.inj ((hu hy).2.2.1.symm.trans (hu hh).2.2.1)⟩
  · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rw [hp] at he
    cases hy : s.homeAt y with
    | none => rw [hy] at he; cases he
    | some p' =>
      rw [hy] at he
      have he : p.slot = p'.slot := Option.some.inj he
      have e : p = p' := by rw [← (hu hp).2.1, ← (hu hy).2.1, he]
      exact Option.some.inj ((hu hp).2.2.1.symm.trans (by rw [e]; exact (hu hy).2.2.1))

/-- The second clause of `HomesMatchPools`, for a release, so for a `reap` by `ran_of_step`: the
process that is gone is the released one, and the slot of its thread is free in both pools and in
`homes`. -/
theorem homes_released {j x : Nat} (hs : s.Holds) (hr : Reaped s s' i t u q now)
    (ho : s.occupied .process j = true) (ho' : s'.occupied .process j = false)
    (hx : s.threadOf (s.processRef j) = some x) :
    (s'.occupied .thread x = false ∧ s'.ledger.allocatedAt x = false ∧ s'.homeAt x = none) ∧
      ∀ y < s'.table.capacity .thread, slotAgrees s' y := by
  have r := hr.reads hs
  have hs' := release_holds hs hr
  have hj : j = i := by
    refine Decidable.byContradiction fun e => ?_
    rw [State.occupied, r.ownerAt, ite_eq_right (by simp [Gone, e])] at ho'
    exact absurd (ho'.symm.trans ho) (by decide)
  subst hj
  obtain rfl := Option.some.inj (hr.found.thread.symm.trans hx)
  have hlt : t < s'.table.capacity .thread := by
    simpa only [Objects.ObjectTable.capacity, r.caps] using occupied_lt hr.found.held
  have hf : s'.occupied .thread t = false := by
    rw [State.occupied, r.ownerAt, ite_eq_left (.inr ⟨rfl, rfl⟩)]
    rfl
  have ha := fun y hy => slotAgrees_of_holds (x := y) hs' hy
  exact ⟨⟨hf, (ha t hlt).1.trans hf, by rw [r.homeAt, ite_eq_left rfl]⟩, ha⟩

/-! ## The steps in the layers below -/

/-- `ReapProjects`: a reap is one step of the objects layer and of the capabilities layer. -/
theorem reap_projects (hr : Ran s s' c h now p t u) :
    kernelAfter s.caps.kernel (reapStep s p.slot.toNat) = some s'.caps.kernel ∧
      (reapStep s p.slot.toNat).map (fun a => s.caps.apply (.kernel a)) =
        [some (.ok s'.caps)] := by
  have hc : s.caps.apply (.kernel (.reap (s.processRef p.slot.toNat) (s.threadRef t) .ordinary
      false)) = some (.ok s'.caps) := hr.release.caps
  have ht : s.threadOf (s.processRef p.slot.toNat) = some t := hr.release.found.thread
  obtain ⟨-, k, hk, e⟩ :=
    Krepi.Proofs.Capabilities.ComposedKernelLemmas.apply_kernel_ok hc
  rw [reapStep, ht]
  refine ⟨?_, by simp only [Option.toList_some, List.map_cons, List.map_nil, hc]⟩
  simp only [Option.toList_some, List.map_cons, List.map_nil, kernelAfter, hk]
  rw [e]

/-- `ReapProjectsLedger`: a reap is a step of the ledger, after the charge of the dispatch when it
runs on the context of the caller; and the dispatch goes on as the charge says. -/
theorem reap_projectsLedger (hs : s.Holds) (hc : s.Running c) (hr : Ran s s' c h now p t u) :
    let l : List BudgetLedger.Action :=
      (s.dispatch.toList.filter (·.owner == c.thread)).map (fun d =>
        .account (.charge (s.threadRef d.thread) d.owner d.since now)) ++
          [.reap (s.threadRef t) now]
    ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now := by
  have hp := hs.2.2.2.2.2.2.2.2.2.2.1
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨d, hd, hdl, hct, -, hh, hu, -, -, -⟩ := running_thread hs.1 hp hc
  have hreap : (requeued s c.thread now).ledger.apply (.reap (s.threadRef t) now) =
    some (.ok s'.ledger) := hr.release.ledger
  have hdis : s'.dispatch = (requeued s c.thread now).dispatch := by rw [hr.release.state]
  have hut : d.thread = u := Option.some.inj (hu.symm.trans hr.release.found.creator)
  have hne : d.thread ≠ t := hut ▸ hr.release.found.other
  have r := hr.release.reads hr.holds
  have hco : s'.ipc.contextOwner d.thread = s.ipc.contextOwner d.thread := by
    have e1 : (s'.ledger.state.recordAt d.thread).source =
        (s.ledger.state.recordAt d.thread).source :=
      (r.source _ hne).trans (hr.charged.source _)
    have e2 : s'.threadRef d.thread = s.threadRef d.thread :=
      r.refAt .thread _ (by simp [Gone, hne])
    unfold Ipc.State.contextOwner
    rw [show s'.ipc.ledger = s'.ledger from rfl, e1, show s.ipc.ledger = s.ledger from rfl,
      show s'.ipc.threadRef d.thread = s'.threadRef d.thread from rfl, e2]
    rfl
  rw [hdis]
  simp only [requeued, hd] at hreap ⊢
  cases hb : (d.owner == c.thread) with
  | false =>
    simp only [Option.filter, hb, Bool.false_eq_true, ↓reduceIte] at hreap
    simp [ledgerAfter, hreap, dispatchAfter, hd, hb]
    exact fun e => absurd (beq_iff_eq.2 e) (by rw [hb]; decide)
  | true =>
    have hn : Creation.LedgerLemmas.Live s.ledger (s.threadRef d.thread) :=
      ledger_live hp.2.2 ((named_eq (k := .thread) rfl _).symm.trans (named_refAt (q := .thread)
        hl.2.1.1.1 (home_unique hs.1 hp hh).2.2.2.2.1))
    have hno : Creation.LedgerLemmas.Live s.ledger d.owner := by
      rw [beq_iff_eq.1 hb, hct]; exact hn
    have hch := Creation.LedgerLemmas.charge_apply hn hno d.since now hl.2.2.2.2.2.1
    simp only [Option.filter, hb, ↓reduceIte] at hreap
    simp [ledgerAfter, hreap, dispatchAfter, hd, hb, hch, hco]
    exact fun e => absurd (beq_iff_eq.1 hb) e

/-! ## The reap at Dead -/

/-- A handle that the lookup finds names the object of its entry. -/
theorem objectOf_of_lookup {p r : ObjectRef} {h : UInt64} {x : Capabilities.Use}
    (e : s.lookup p h x = .ok r) : objectOf s p h = r := by
  unfold State.lookup at e
  split at e
  · next f hf =>
    obtain rfl := Except.ok.inj e
    obtain ⟨en, h1, h2, -, -, -, -, rfl⟩ := Waits.WaitStateLemmas.lookupFor_ok hf
    have h1' : s.caps.state.entry? p.slot.toNat (h.toNat % 65536) = some en := h1
    simp [objectOf, entryOf, h1', Option.filter, h2]
  · cases e

/-- The quota records of the owner and of the released process: every split limit returns to the
owner, and its usage of child processes falls by one. -/
theorem quotas_reaped (hr : Reaped s s' i t u q now) (x : Item) :
    ((quotaAt s' q.slot.toNat).get x).limit.toNat = ((quotaAt s q.slot.toNat).get x).limit.toNat +
        (if x ∈ SplitItem.all.map (·.item) then ((quotaAt s i).get x).limit.toNat else 0) ∧
      ((quotaAt s' q.slot.toNat).get x).used + (if x = .childProcesses then 1 else 0) =
        ((quotaAt s q.slot.toNat).get x).used := by
  obtain ⟨ps, ts, os, r₁, r₂, rr, hf, ⟨hps, -, hos⟩, -, hsl, -⟩ := hr.facts
  have e1 : quotaAt s' q.slot.toNat = rr := by rw [quotaAt, hsl]; simp [hr.found.ne]
  have e2 : quotaAt s q.slot.toNat = os.record := by rw [quotaAt, hos]; rfl
  have e3 : quotaAt s i = ps.record := by rw [quotaAt, hps]; rfl
  rw [e1, e2, e3]
  obtain ⟨-, hlt, hm, -, hm1, hm2, -⟩ := Objects.merge_ok hf.merge
  obtain ⟨hl, hu, -⟩ := Objects.credit_get hf.credit x
  rw [hl]
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at hu
  have hx : (r₁.get x).limit.toNat = (os.record.get x).limit.toNat +
      (if x ∈ SplitItem.all.map (·.item) then (ps.record.get x).limit.toNat else 0) ∧
        (r₁.get x).used = (os.record.get x).used := by
    by_cases hk : x ∈ SplitItem.all.map (·.item)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hk
      rw [ite_eq_left hk, hm k]
      exact ⟨(UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt (hlt k)), rfl⟩
    · rw [ite_eq_right hk, show r₁.get x = os.record.get x by
        cases x <;> first | exact hm1 | exact hm2 | exact absurd (by decide) hk]
      exact ⟨rfl, rfl⟩
  exact ⟨hx.1, hu.trans hx.2⟩

/-- The holdings of the thread of the released process go to the thread of its owner. -/
theorem holdings_reaped (hs : s.Holds) (hr : Reaped s s' i t u q now)
    (k : BudgetLedger.Class) : (s'.ledger.state.recordAt u).holding k =
      (s.ledger.state.recordAt u).holding k + (s.ledger.state.recordAt t).holding k := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hled⟩ := hr.facts
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : k ∈ BudgetLedger.Class.all := by cases k <;> decide
  have hc := hl.2.1.1 k hk
  have hw := hl.1.1.1
  have hb := BudgetLedger.holding_add_le_holdingsOf s.ledger.state hr.found.other k
  have hcap : s.ledger.state.ledger.cap k ≤ s.ledger.state.ledger.P := by
    have := hw.2.2
    cases k <;> omega
  have hul : u < s.ledger.state.records.length := by
    rw [hl.1.1.2]
    exact Nat.lt_of_lt_of_eq (occupied_lt hr.found.parentHeld)
      hs.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1.symm
  rw [hled]
  refine (congrArg (BudgetLedger.Record.holding · k)
    ((BudgetLedger.recordAt_setRecord_ne _ _ hr.found.other).trans
      (BudgetLedger.recordAt_setRecord_self hul _))).trans ?_
  exact BudgetLedger.releaseOwner_holding _ _ _ _ (by have := hw.2.1; omega)

private theorem requeued_children (s : State) (r : ObjectRef) :
    (requeued s r now).childrenAt = s.childrenAt := childrenAt_congr rfl fun _ => ⟨rfl, rfl⟩

/-- **The children after a release**: those of every process that stays, in their order, without the
released one. This is the first clause of `ChildrenInOrder`. -/
theorem childrenInOrder_released (hs : s.Holds) (hr : Reaped s s' i t u q now) {o : Nat}
    (ho : staysIn s s' .process o) :
    s'.childrenAt o = (s.childrenAt o).filter (s'.occupied .process ·) :=
  have r := hr.reads hs
  OwnerLemmas.childrenInOrder_unlink
    ((r.ownerAt .process i).trans (ite_eq_left (.inl ⟨rfl, rfl⟩))) r.children.2 ho

/-- The first clause of `ChildrenInOrder`, for the entry `reap`. -/
theorem childrenInOrder_reap (hs : s.Holds) (e : State.StepBy .reap s s') {o : Nat}
    (ho : staysIn s s' .process o) :
    s'.childrenAt o = (s.childrenAt o).filter (s'.occupied .process ·) := by
  obtain ⟨_, _, _, _, _, _, hr⟩ := ran_of_step hs e
  have h := childrenInOrder_released hr.holds hr.release ho
  rwa [requeued_children] at h

/-- A reference into one of the two slots names nothing after the release. -/
private theorem named_gone {P : Pool} (r : Reads s s' i t) (hg : Gone i t P p.slot.toNat) :
    named s' P p = false := by
  have h := (r.ownerAt P p.slot.toNat).trans (ite_eq_left hg)
  unfold State.ownerAt at h
  unfold named
  cases hx : s'.table.slot? P p.slot.toNat with
  | none => simp
  | some y => rw [hx, Option.bind_some] at h; simp [h]

/-- A lookup of the same tables fails with `staleReference` once its object is gone. -/
private theorem lookup_gone (hs : s.Holds) {a : ObjectRef} {g : UInt64} {x : Capabilities.Use}
    (e : s.lookup a g x = .ok p) (r : Reads s s' i t) (ht : s'.caps.tables = s.caps.tables)
    (hk : (Capabilities.objectKind x.kind).pool? = some .process)
    (hg : named s' .process p = false) : s'.lookup a g x = .error .staleReference := by
  have ho := objectOf_of_lookup e
  unfold State.lookup at e
  split at e
  · next f hf =>
    obtain rfl := Except.ok.inj e
    obtain ⟨en, h1, h2, h3, h4, h5, -, rfl⟩ := Waits.WaitStateLemmas.lookupFor_ok hf
    have hlt := (Capabilities.CapTableLemmas.entry?_lt
      hs.2.2.2.2.2.2.2.2.2.2.2.1.1.1.1 h1).2
    have hv : s'.caps.state.view a (Capabilities.Handle.slot g) = en := by
      have h1' : s'.caps.state.entry? a.slot.toNat (Capabilities.Handle.slot g) = some en := by
        rw [← h1]; simp only [Capabilities.State.entry?, Capabilities.Composed.state, ht]
      simp [Capabilities.State.view, h1', h2]
    have hsl : s'.caps.state.slots = s.caps.state.slots :=
      congrArg (fun c => c.record.capabilitySlots.toNat) r.caps
    rw [named_eq hk] at hg
    obtain ⟨y, hr⟩ : ∃ y, s'.caps.state.objects.resolve en.object
        (Capabilities.objectKind x.kind) = .error y := by
      cases hy : s'.table.resolve en.object (Capabilities.objectKind x.kind) with
      | error y => exact ⟨y, hy⟩
      | ok y => rw [hy] at hg; cases hg
    simp [State.lookup, Capabilities.State.lookupFor, Capabilities.State.lookup,
      Capabilities.State.resolveHandle, hv, hsl, Nat.not_le.2 hlt, h3, h4, h5, hr,
      Capabilities.Checks.lookup, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Error.ofLookup]
  · cases e

/-- **`ReapAtDead`**, from the order of the checks of the lookup (`hl`). -/
theorem reap_atDead (hl : ∀ (s : State) (c : Ipc.Party) (h : UInt64), s.Holds →
    (firstBroken (processRows s c.process h 2) = none ↔
      ∃ p, s.lookup c.process h .reap = .ok p)) : ReapAtDead := by
  intro s c h now hs hc
  replace hc := hc.1
  replace hl := hl s c h hs
  generalize hp : objectOf s c.process h = p
  dsimp only
  refine ⟨⟨fun ⟨s', e⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, fun s' e => ?_⟩
  · obtain ⟨r, _, _, ho, hd, hr⟩ := ran_of_reap hs hc e
    obtain rfl := hp.symm.trans (objectOf_of_lookup hr.lookup)
    exact ⟨hl.2 ⟨_, hr.lookup⟩, ho, hd⟩
  · obtain ⟨r, e⟩ := hl.1 h1
    obtain rfl := hp.symm.trans (objectOf_of_lookup e)
    obtain ⟨_, _, s', e', -⟩ := reap_run hs hc e h2 h3
    exact ⟨s', e'⟩
  · obtain ⟨r, t, u, -, -, hr⟩ := ran_of_reap hs hc e
    obtain rfl := hp.symm.trans (objectOf_of_lookup hr.lookup)
    have r := hr.release.reads hr.holds
    have hf := hr.release.found
    have hpg : named s' .process p = false := named_gone r (.inl ⟨rfl, rfl⟩)
    refine ⟨fun x _ => quotas_reaped hr.release x, fun t' ht u' hu => ?_, ?_, ?_,
      hr.release.tables, hpg, fun q g st hq hqs => ?_⟩
    · have ht' : s.threadOf (s.processRef p.slot.toNat) = some t := hf.thread
      rw [hr.ref] at ht'
      obtain rfl := Option.some.inj (ht'.symm.trans ht)
      obtain rfl := Option.some.inj (hf.creator.symm.trans hu)
      refine ⟨fun k _ => (holdings_reaped hr.holds hr.release k).trans ?_,
        named_gone r (.inr ⟨rfl, refAt_slot (q := .thread) (occupied_lt hf.held)⟩)⟩
      simp only [BudgetLedger.Record.holding, (hr.charged.ledger.record _).2]
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, hall, -⟩ := hr.release.facts
      exact hall
    · have h := r.children.2 _ hf.ne hf.parent
      rw [requeued_children] at h
      refine h.trans (List.filter_congr fun x hx => ?_)
      have hox : s.occupied .process x = true := occupied_iff.2
        ⟨_, (ChainLemmas.owner_of_child hs.1 hs.2.2.2.1 hx).2⟩
      rw [State.occupied, r.ownerAt]
      by_cases e : x = p.slot.toNat
      · simp [Gone, e]
      · rw [ite_eq_right (by simp [Gone, e])]
        exact hox.trans (by simp [e])
    · have hsel : selector 0 = .ok .state := rfl
      simp only [State.query, hsel, bind, Except.bind] at hqs ⊢
      cases hlk : s.lookup q.process g .query with
      | error y => rw [hlk] at hqs; cases hqs
      | ok y =>
        obtain rfl := (objectOf_of_lookup hlk).symm.trans hq
        rw [lookup_gone hr.holds (s := requeued s c.thread now) hlk r hr.release.tables rfl hpg]

/-! ## The writes -/

/-- What a release writes, slot by slot (`slotsReaped`). -/
theorem slotsReaped_of_reaped (hs : s.Holds) (hr : Reaped s s' i t u q now) :
    slotsReaped s s' i t := by
  have r := hr.reads hs
  have hst : ∀ x, s'.staged.getD x false = if x = i then false else s.staged.getD x false :=
    fun x => by
      rw [hr.state]
      exact getD_set _ (by rw [hs.1.1.2.2.2.2.1]; exact occupied_lt hr.found.process) _ _ x
  have hth : s'.ipc.threadAt t = { Ipc.ThreadSlot.fresh with reply := { Ipc.ReplyRecord.fresh with
      generation := if s'.threadRef t = s.threadRef t then (s.ipc.replyAt t).generation
        else 1 } } :=
    (congrArg (fun z : State => z.threads.getD t .fresh) hr.state).trans ((getD_set _ (by
      rw [hs.1.1.2.2.2.2.2.2.1]; exact occupied_lt hr.found.held) _ _ t).trans (ite_eq_left rfl))
  refine ⟨⟨r.cleared, by rw [r.spaceAt, ite_eq_left rfl], by rw [hst, ite_eq_left rfl]⟩,
    fun x hx => ⟨r.records x hx, by rw [r.spaceAt, ite_eq_right hx], by rw [hr.state],
      by rw [hr.state], by rw [hst, ite_eq_right hx]⟩, by rw [hr.state], by rw [hr.state], hth,
    r.threads, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr.tables⟩ <;> rw [hr.state]

/-- The clause of `WritesWithin` about `reap`. -/
theorem reap_writes (hs : s.Holds) (hc : s.Running c) (e : s.reap c h now false = .ok s') :
    let p := objectOf s c.process h
    (∀ t ∈ s.threadOf p, slotsReaped s s' p.slot.toNat t) ∧ s'.config = s.config ∧
      s'.bounds = s.bounds ∧ s'.addressSpaces = s.addressSpaces ∧
      s'.dispatch.map (·.thread) = s.dispatch.map (·.thread) := by
  obtain ⟨p, t, u, -, -, hr⟩ := ran_of_reap hs hc e
  rw [objectOf_of_lookup hr.lookup]
  refine ⟨fun x hx => ?_, by rw [hr.release.state]; rfl, by rw [hr.release.state]; rfl,
    by rw [hr.release.state]; rfl, ?_⟩
  · have ht : s.threadOf (s.processRef p.slot.toNat) = some t := hr.release.found.thread
    rw [hr.ref] at ht
    obtain rfl := Option.some.inj (ht.symm.trans hx)
    have h := slotsReaped_of_reaped hr.holds hr.release
    exact h
  · rw [show s'.dispatch = (requeued s c.thread now).dispatch by rw [hr.release.state]]
    exact hr.charged.dispatch

end Krepi.Proofs.Lifecycle.ReapStatementLemmas
