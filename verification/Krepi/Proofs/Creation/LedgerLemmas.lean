module

public import Krepi.SpecProperties.Creation.Align
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.BudgetLedger.AdmissionLemmas
public import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas
import Krepi.Proofs.BudgetLedger.WritesLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the budget ledger of a commit and of the boot

The steps of the composed layer of the budget-ledger component that a commit and
the boot of the root make, for general states, as equations: from what the checks
and the invariants give, the step succeeds with an explicit state. `charged` is the
charge of a dispatch, which moves no holding (`Accounted`); `spawned` and `rooted`
are the creation of a thread and the boot of the root, which occupy a free thread
slot (`Occupies`) as the object table does (`SameThreads`); and the lemmas on
`Ready` compose `Core.requeue` with the creation, for any dispatch.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.LedgerLemmas

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (AllocClass Counts Kind ObjectRef ObjectTable Owner PerPool Pool Slot)
open Krepi.Spec.Creation (Core Dispatch)
open Krepi.SpecProperties.Creation (ledgerAfter)
open Krepi.Proofs.BudgetLedger

/-! ## One thread pool in two tables -/

/-- Two object tables with the same capacities, first pool number and thread pool. -/
structure SameThreads (t u : ObjectTable) : Prop where
  caps : t.caps = u.caps
  first : t.first = u.first
  pool : t.pools.thread = u.pools.thread

/-- `SameThreads` is an equivalence. -/
theorem SameThreads.symm {t u : ObjectTable} (h : SameThreads t u) : SameThreads u t :=
  ⟨h.1.symm, h.2.symm, h.3.symm⟩

@[inherit_doc SameThreads.symm]
theorem SameThreads.trans {t u v : ObjectTable} (h : SameThreads t u) (h' : SameThreads u v) :
    SameThreads t v :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3⟩

/-- Tables with one thread pool have the same thread slots, pool numbers and counts of threads. -/
theorem SameThreads.reads {t u : ObjectTable} (h : SameThreads t u) :
    (∀ i, t.slot? .thread i = u.slot? .thread i) ∧ (∀ p, t.numberNat p = u.numberNat p) ∧
      t.counts .thread = u.counts .thread := by
  refine ⟨fun i => ?_, fun p => ?_, ?_⟩
  · by_cases hi : i < u.caps.capacity .thread <;>
      simp only [ObjectTable.slot?, ObjectTable.capacity, PerPool.get, h.caps, h.pool, hi,
        ↓reduceIte]
  · simp only [ObjectTable.numberNat, h.first]
  · simp only [ObjectTable.counts, PerPool.get, h.pool]

/-- The same write of a thread slot, and of the counts of threads, keeps one thread pool. -/
theorem SameThreads.write {t u : ObjectTable} (h : SameThreads t u) (i : Nat) (s : Slot)
    (c : Counts) : SameThreads ((t.setSlot .thread i s).setCounts .thread c)
      ((u.setSlot .thread i s).setCounts .thread c) := by
  obtain ⟨hc, hf, hp⟩ := h
  refine ⟨by simpa using hc, by simpa using hf, ?_⟩
  by_cases hi : i < u.caps.capacity .thread <;>
    simp only [ObjectTable.setSlot, ObjectTable.setCounts, ObjectTable.capacity, hc, hi, ↓reduceIte,
      PerPool.get, PerPool.set, hp]

/-- A write of a slot of another pool leaves the thread pool. -/
theorem sameThreads_setSlot (t : ObjectTable) {p : Pool} (hp : p ≠ .thread) (i : Nat) (s : Slot) :
    SameThreads (t.setSlot p i s) t := by
  refine ⟨by simp, by simp, ?_⟩
  unfold ObjectTable.setSlot
  split
  · cases p <;> first | exact absurd rfl hp | rfl
  · rfl

/-- A write of the counts of another pool leaves the thread pool. -/
theorem sameThreads_setCounts (t : ObjectTable) {p : Pool} (hp : p ≠ .thread) (c : Counts) :
    SameThreads (t.setCounts p c) t := by
  refine ⟨rfl, rfl, ?_⟩
  cases p <;> first | exact absurd rfl hp | rfl

/-- The table with thread slot `i`, which holds the free slot `sl`, occupied for `o`: allocated at
its generation, with one thread moved from free to allocated. -/
abbrev occupied (t : ObjectTable) (i : Nat) (o : Owner) (sl : Slot) : ObjectTable :=
  (t.setSlot .thread i ⟨.allocated o, sl.generation, sl.record⟩).setCounts .thread
    { t.counts .thread with
      free := (t.counts .thread).free - 1, allocated := (t.counts .thread).allocated + 1 }

/-- The slot that `choose` gives in a pool of a well-formed table is a free slot of it. -/
theorem choose_slot {t : ObjectTable} (ht : t.WellFormed) {q : Pool} {cls : AllocClass}
    {i : UInt32} (h : t.choose (t.number q) cls = .ok i) :
    ∃ sl, t.slot? q i.toNat = some sl ∧ sl.isFree = true := by
  obtain ⟨p, j, s, hp, hs, hf, -, -, rfl⟩ := Objects.choose_ok h
  rw [Objects.wf_poolOf?_number ht] at hp
  cases hp
  exact ⟨s, hs, hf⟩

private theorem occupyThread_eq {t : ObjectTable} {i : UInt32} {sl : Slot} (o : Owner)
    (hsl : t.slot? .thread i.toNat = some sl) (hf : sl.isFree = true) :
    occupyThread t i o = .ok (occupied t i.toNat o sl, ⟨t.number .thread, i, sl.generation⟩) := by
  have hi : i.toNat < t.capacity .thread := (Objects.slot?_eq_some_iff.1 hsl).1
  simp [occupyThread, hsl, ObjectTable.occupyCopy, hi, hf, bind, Except.bind, pure, Except.pure]

/-! ## Live threads -/

/-- `r` is a live reference to a thread in the table of the ledger. -/
abbrev Live (l : Composed) (r : ObjectRef) : Prop := l.state.resolve r = .ok r.slot.toNat

/-- A thread of the object table is live for a ledger that has its thread pool. -/
theorem live_of_objectAt {c : Core} (ht : c.table.WellFormed)
    (hs : SameThreads c.ledger.state.table c.table) {r : ObjectRef}
    (h : c.objectAt .thread r.slot.toNat = some r) : Live c.ledger r := by
  simp only [Core.objectAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sl, hsl, o, ho, hr⟩ := h
  have hn : c.ledger.state.table.numberNat .thread = r.pool.toNat := by
    rw [hs.reads.2.1, ← Objects.wf_number_toNat ht, ← hr]
  have hg : sl.generation = r.generation := congrArg ObjectRef.generation hr
  have hl : sl.liveAt r.generation = true := by simp [Slot.liveAt, ho, hg]
  simp only [Live, State.resolve, ObjectTable.resolve, Kind.pool?, hn, hs.reads.1, hsl, hl, ne_eq,
    not_true_eq_false, ↓reduceIte]

private theorem live_occupied {l : Composed} {r : ObjectRef} (hr : Live l r) {i : Nat} {sl : Slot}
    (hsl : l.state.table.slot? .thread i = some sl) (hf : sl.isFree = true) (o : Owner) :
    ({ l.state with table := occupied l.state.table i o sl } : State).resolve r =
      .ok r.slot.toNat := by
  have hne : r.slot.toNat ≠ i := by
    rintro rfl
    obtain ⟨-, -, -, x, hx, hlive⟩ := resolve_ok hr
    rw [hsl] at hx
    cases hx
    simp [Slot.liveAt, Objects.owner?_none_of_isFree hf] at hlive
  exact (threadSlot_resolve_congr (s := l.state) (by simp)
    ((Objects.slot?_setCounts _ _ _ _ _).trans (Objects.slot?_setSlot_ne _ (Or.inr hne)))).trans hr

private theorem live_new {s : State} {i : UInt32} {sl : Slot}
    (hn : s.table.numberNat .thread < 2 ^ 64) (hsl : s.table.slot? .thread i.toNat = some sl)
    (o : Owner) :
    ({ s with table := occupied s.table i.toNat o sl } : State).resolve
      ⟨s.table.number .thread, i, sl.generation⟩ = .ok i.toNat := by
  have hn' : (s.table.number .thread).toNat = s.table.numberNat .thread :=
    UInt64.toNat_ofNat_of_lt' hn
  have hs : (occupied s.table i.toNat o sl).slot? .thread i.toNat =
      some ⟨.allocated o, sl.generation, sl.record⟩ :=
    (Objects.slot?_setCounts _ _ _ _ _).trans (Objects.slot?_setSlot_self _ (by simp [hsl]))
  simp only [State.resolve, ObjectTable.resolve, Kind.pool?, hs, hn', Objects.numberNat_setCounts,
    Objects.numberNat_setSlot]
  simp [Slot.liveAt, Slot.owner?]

/-- A state equal outside some keys is equal outside more keys. -/
theorem sameOutside_mono {keys keys' : List Key} {s s' : State} (hk : ∀ k ∈ keys, k ∈ keys')
    (h : State.SameOutside keys s s') : State.SameOutside keys' s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun i hi => h7 i fun h => hi (hk _ h),
    fun k hk' => h8 k fun h => hk' (hk _ h), fun hu => h9 fun h => hu (hk _ h)⟩

/-! ## The charge of a dispatch -/

/-- `l'` is `l` after steps that move no holding: well-formed, with every invariant, and with
the table, the relations, the root flag, and the class and the holdings of every record of `l`. -/
structure Accounted (l l' : Composed) : Prop where
  wellFormed : l'.WellFormed
  holds : l'.Holds
  table : l'.state.table = l.state.table
  creator : l'.creator = l.creator
  lentTo : l'.lentTo = l.lentTo
  root : l'.state.ledger.rootAdmitted = l.state.ledger.rootAdmitted
  record : ∀ i, (l'.state.recordAt i).cls = (l.state.recordAt i).cls ∧
    (l'.state.recordAt i).holdings = (l.state.recordAt i).holdings

/-- The state after the charge of a dispatch of `t` on the context of `o`. -/
def charged (l : Composed) (t o : ObjectRef) (since now : UInt64) : Composed :=
  let s := chargeOwner l.state o.slot.toNat since.toNat now.toNat
  let r := chargeThread (s.recordAt t.slot.toNat) since.toNat now.toNat
  { l with state := s.setRecord t.slot.toNat r }

section Charge

variable {l : Composed} {t o : ObjectRef} (ht : Live l t) (ho : Live l o) (since now : UInt64)

include ht ho

private theorem state_charge_eq :
    l.state.charge t o since now = .ok (charged l t o since now).state := by
  simp only [State.charge, ht, ho, bind, Except.bind]
  rfl

/-- The charge of a dispatch of a live thread on the context of a live thread succeeds, for
every start and every time. -/
theorem charge_eq : l.account (.charge t o since now) = .ok (charged l t o since now) := by
  simp only [Composed.account, state_charge_eq ht ho, Except.mapError, bind, Except.bind]
  rfl

/-- After the boot that charge is a step of the composed layer. -/
theorem charge_apply (hr : l.state.ledger.rootAdmitted = true) :
    l.apply (.account (.charge t o since now)) = some (.ok (charged l t o since now)) := by
  simp only [Composed.apply, hr, ↓reduceIte, charge_eq ht ho]

/-- The charge of a dispatch moves no holding and keeps every invariant. -/
theorem charged_accounted (hw : l.WellFormed) (hh : l.Holds)
    (hr : l.state.ledger.rootAdmitted = true) : Accounted l (charged l t o since now) := by
  have hk := account_step_keeps hw hh (charge_apply ht ho since now hr)
  have hf := charge_recordAt_fields (state_charge_eq ht ho since now)
  exact ⟨hk.1, hk.2, rfl, rfl, rfl, rfl, fun i => ⟨(hf i).1, (hf i).2.2.1⟩⟩

/-- The charge of a dispatch changes the records of the two threads and the class ledger of
the class of the owner. -/
theorem charged_sameOutside :
    State.SameOutside (l.state.chargeKeys t o) l.state (charged l t o since now).state :=
  writes_charge (state_charge_eq ht ho since now)

end Charge

/-! ## The occupation of a thread slot -/

/-- `l'` is `l` after a step that puts a new thread of the owner `o` into thread slot `i`, which
holds the free slot `sl`: well-formed, with every invariant, booted, with that occupation in its
table, the loans of `l`, and the creators of `l` in the other slots. -/
structure Occupies (l l' : Composed) (i : Nat) (o : Owner) (sl : Slot) : Prop where
  wellFormed : l'.WellFormed
  holds : l'.Holds
  table : l'.state.table = occupied l.state.table i o sl
  root : l'.state.ledger.rootAdmitted = true
  lentAt : ∀ j, l'.lentAt j = l.lentAt j
  creatorAt : ∀ j, j ≠ i → l'.creatorAt j = l.creatorAt j

/-- The same occupation of the object table keeps one thread pool in both layers. -/
theorem Occupies.sameThreads {l l' : Composed} {i : Nat} {o : Owner} {sl : Slot}
    (h : Occupies l l' i o sl) {u : ObjectTable} (hs : SameThreads l.state.table u) :
    SameThreads l'.state.table (occupied u i o sl) := by
  rw [h.table, occupied, occupied, hs.reads.2.2]
  exact hs.write i _ _

/-- The occupation changes no other thread slot. -/
theorem Occupies.slot?_ne {l l' : Composed} {i : Nat} {o : Owner} {sl : Slot}
    (h : Occupies l l' i o sl) {j : Nat} (hj : j ≠ i) :
    l'.state.table.slot? .thread j = l.state.table.slot? .thread j := by
  rw [h.table]
  exact (Objects.slot?_setCounts _ _ _ _ _).trans (Objects.slot?_setSlot_ne _ (Or.inr hj))

/-! ## The creation of a thread -/

/-- The state after the creation by `thread` of a thread of the owner `o` in thread slot `slot`,
which holds the free slot `sl`. -/
def spawned (l : Composed) (thread : ObjectRef) (slot : UInt32) (sl : Slot) (o : Owner)
    (k : Class) (amounts : PerClass UInt64) (ceiling : Class) (now : UInt64) : Composed :=
  let i := thread.slot.toNat
  let g := l.state.ledger
  let s := l.state.setRecord i (admitCreator g (l.state.recordAt i) amounts now.toNat)
  { l with
    state := { s.setRecord slot.toNat (g.admitted k ceiling amounts now.toNat) with
      table := occupied l.state.table slot.toNat o sl }
    creator := l.creator.set slot.toNat (some i) }

/-- What the checks of the creation of a thread by `thread` in thread slot `slot` give: the
thread is live and the slot is free; the amounts have the form for the class and the thread holds
them; and neither the class nor the ceiling is above its class. -/
structure Admits (l : Composed) (thread : ObjectRef) (slot : UInt32) (sl : Slot) (k : Class)
    (amounts : PerClass UInt64) (ceiling : Class) : Prop where
  live : Live l thread
  slot : l.state.table.slot? .thread slot.toNat = some sl
  free : sl.isFree = true
  valid : amountsValid k amounts = true
  held : amountsHeld (l.state.recordAt thread.slot.toNat) amounts = true
  cls : k.above (l.state.recordAt thread.slot.toNat).cls = false
  ceiling : ceiling.above (l.state.recordAt thread.slot.toNat).cls = false

section Spawn

variable {l : Composed} {thread : ObjectRef} {slot : UInt32} {sl : Slot} {k : Class}
  {amounts : PerClass UInt64} {ceiling : Class} (h : Admits l thread slot sl k amounts ceiling)

include h

/-- What the checks give holds as well after steps that move no holding. -/
theorem Admits.accounted {l' : Composed} (ha : Accounted l l') :
    Admits l' thread slot sl k amounts ceiling := by
  obtain ⟨hc, hh⟩ := ha.record thread.slot.toNat
  refine ⟨(resolve_of_table ha.table _).trans h.live, by rw [ha.table]; exact h.slot, h.free,
    h.valid, ?_, by rw [hc]; exact h.cls, by rw [hc]; exact h.ceiling⟩
  have := h.held
  simp only [amountsHeld, Record.holding, hh] at this ⊢
  exact this

private theorem state_admit_eq (o : Owner) (now : UInt64) :
    ({ l.state with table := occupied l.state.table slot.toNat o sl } : State).admit thread
      ⟨l.state.table.number .thread, slot, sl.generation⟩ k amounts ceiling now =
        .ok (spawned l thread slot sl o k amounts ceiling now).state := by
  have hn : l.state.table.numberNat .thread < 2 ^ 64 := by
    rw [(resolve_ok h.live).2.2.1]
    exact UInt64.toNat_lt _
  have hheld : amountsHeld (({ l.state with table := occupied l.state.table slot.toNat o sl } :
      State).recordAt thread.slot.toNat) amounts = true := h.held
  simp only [State.admit, h.valid, live_occupied h.live h.slot h.free, live_new hn h.slot, bind,
    Except.bind, hheld, Bool.not_true, Bool.false_eq_true, ↓reduceIte, upToDate_holding]
  rfl

/-- The creation of a thread succeeds after its checks, for every owner and every time. -/
theorem spawn_eq (o : Owner) (now : UInt64) : l.spawn thread slot o k amounts ceiling now =
    .ok (spawned l thread slot sl o k amounts ceiling now) := by
  simp only [Composed.spawn, occupyThread_eq o h.slot h.free, state_admit_eq h, Except.mapError,
    bind, Except.bind, h.cls, h.ceiling, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- After the boot that creation is a step of the composed layer. -/
theorem spawn_apply (hr : l.state.ledger.rootAdmitted = true) (o : Owner) (now : UInt64) :
    l.apply (.spawn thread slot o k amounts ceiling now) =
      some (.ok (spawned l thread slot sl o k amounts ceiling now)) := by
  simp only [Composed.apply, hr, ↓reduceIte, spawn_eq h]

/-- The creation of a thread occupies its slot and keeps every invariant. -/
theorem spawned_occupies (hw : l.WellFormed) (hh : l.Holds)
    (hr : l.state.ledger.rootAdmitted = true) (o : Owner) (now : UInt64) :
    Occupies l (spawned l thread slot sl o k amounts ceiling now) slot.toNat o sl := by
  have hk := spawn_step_keeps hw hh (spawn_apply h hr o now)
  refine ⟨hk.1, hk.2, rfl, hr, fun _ => rfl, fun j hj => ?_⟩
  simp only [Composed.creatorAt, spawned, sameTable_getD_set, hj, false_and, ↓reduceIte]

/-- The creation of a thread changes the records of the two threads. -/
theorem spawned_sameOutside (o : Owner) (now : UInt64) :
    State.SameOutside [.slot thread.slot.toNat, .slot slot.toNat]
      { l.state with table := occupied l.state.table slot.toNat o sl }
      (spawned l thread slot sl o k amounts ceiling now).state :=
  writes_admit (state_admit_eq h o now)

end Spawn

/-! ## The boot of the root -/

/-- The state after the boot of the root in thread slot `slot`, which holds the free slot `sl`. -/
def rooted (l : Composed) (slot : UInt32) (sl : Slot) (now : UInt64) : Composed :=
  let g := l.state.ledger
  let r := g.admitted .control .control g.unallocated now.toNat
  { l with state := { l.state.setRecord slot.toNat r with
      ledger := { g with unallocated := PerClass.const 0, rootAdmitted := true }
      table := occupied l.state.table slot.toNat .kernel sl } }

/-- What the boot of the root in thread slot `slot` finds: no root yet, a pool number of 64 bits
and a free slot. -/
structure Boots (l : Composed) (slot : UInt32) (sl : Slot) : Prop where
  root : l.state.ledger.rootAdmitted = false
  number : l.state.table.numberNat .thread < 2 ^ 64
  slot : l.state.table.slot? .thread slot.toNat = some sl
  free : sl.isFree = true

section Boot

variable {l : Composed} {slot : UInt32} {sl : Slot} (h : Boots l slot sl) (now : UInt64)

include h

private theorem state_admitRoot_eq :
    ({ l.state with table := occupied l.state.table slot.toNat .kernel sl } : State).admitRoot
      ⟨l.state.table.number .thread, slot, sl.generation⟩ now =
        .ok (rooted l slot sl now).state := by
  simp only [State.admitRoot, live_new h.number h.slot, bind, Except.bind, h.root,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The boot of the root succeeds, for every time. -/
theorem bootRoot_eq : l.bootRoot slot now = .ok (rooted l slot sl now) := by
  simp only [Composed.bootRoot, occupyThread_eq .kernel h.slot h.free, state_admitRoot_eq h,
    Except.mapError, bind, Except.bind]
  rfl

/-- The boot of the root is one step of the composed layer. -/
theorem bootRoot_apply : l.apply (.bootRoot slot now) = some (.ok (rooted l slot sl now)) := by
  simp only [Composed.apply, h.root, Bool.false_eq_true, ↓reduceIte, bootRoot_eq h]

/-- The boot of the root occupies its slot for the kernel domain and keeps every invariant. -/
theorem rooted_occupies (hw : l.WellFormed) (hh : l.Holds) :
    Occupies l (rooted l slot sl now) slot.toNat .kernel sl := by
  have hk := bootRoot_step_keeps hw hh (bootRoot_apply h now)
  exact ⟨hk.1, hk.2, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The boot of the root changes the record of its thread and the unallocated holdings with the
root flag. -/
theorem rooted_sameOutside : State.SameOutside [.slot slot.toNat, .unallocated]
    { l.state with table := occupied l.state.table slot.toNat .kernel sl }
    (rooted l slot sl now).state :=
  writes_admitRoot (state_admitRoot_eq h now)

end Boot

/-! ## The charge and the creation of a commit -/

/-- The dispatch that a commit of `thread` charges: one on the context of `thread`. -/
def owned (c : Core) (thread : ObjectRef) : Option Dispatch :=
  c.dispatch.filter (·.owner == thread)

/-- The ledger after `Core.requeue`. -/
def requeued (c : Core) (thread : ObjectRef) (now : UInt64) : Composed :=
  match owned c thread with
  | some d => charged c.ledger d.thread d.owner d.since now
  | none => c.ledger

/-- The dispatch after `Core.requeue`: the one charged continues from `now`. -/
def redispatched (c : Core) (thread : ObjectRef) (now : UInt64) : Option Dispatch :=
  if (owned c thread).isSome then (owned c thread).map ({ · with since := now }) else c.dispatch

/-- The dispatch after `Core.requeue` has the thread and the owner of the one before. -/
theorem redispatched_threads (c : Core) (thread : ObjectRef) (now : UInt64) :
    (redispatched c thread now).map (fun d => (d.thread, d.owner)) =
      c.dispatch.map fun d => (d.thread, d.owner) := by
  unfold redispatched owned
  cases c.dispatch with
  | none => rfl
  | some d =>
    by_cases ho : d.owner = thread
    · simp only [Option.filter_some, beq_iff_eq, ho, ↓reduceIte, Option.isSome_some,
        Option.map_some]
    · simp [ho]

/-- The items of the ledger that a commit changes: the records of `thread` and of the new thread
in slot `i`, and those of the charge. -/
def commitLedgerKeys (c : Core) (thread : ObjectRef) (i : Nat) : List Key :=
  [.slot thread.slot.toNat, .slot i] ++ match owned c thread with
    | some d => [.classLedger (c.ledger.state.recordAt thread.slot.toNat).cls,
        .slot d.thread.slot.toNat]
    | none => []

/-- What a commit finds of the ledger: the invariants, after the boot; the thread of its dispatch,
if any, live; and what its checks give of the new thread. -/
structure Ready (c : Core) (thread : ObjectRef) (slot : UInt32) (sl : Slot) (k : Class)
    (amounts : PerClass UInt64) (ceiling : Class) : Prop where
  wellFormed : c.ledger.WellFormed
  holds : c.ledger.Holds
  root : c.ledger.state.ledger.rootAdmitted = true
  dispatch : ∀ d ∈ c.dispatch, Live c.ledger d.thread
  admits : Admits c.ledger thread slot sl k amounts ceiling

section Commit

variable {c : Core} {thread : ObjectRef} {slot : UInt32} {sl : Slot} {k : Class}
  {amounts : PerClass UInt64} {ceiling : Class} (h : Ready c thread slot sl k amounts ceiling)
  (now : UInt64)

include h

private theorem live_owned {d : Dispatch} (hd : owned c thread = some d) :
    Live c.ledger d.thread ∧ Live c.ledger d.owner ∧ d.owner = thread := by
  simp only [owned, Option.filter_eq_some_iff, beq_iff_eq] at hd
  exact ⟨h.dispatch d hd.1, by rw [hd.2]; exact h.admits.live, hd.2⟩

/-- The charge of a commit succeeds, for every dispatch and every time. -/
theorem requeue_eq : c.requeue thread now =
    .ok { c with ledger := requeued c thread now, dispatch := redispatched c thread now } := by
  have hd := h.dispatch
  have ht := h.admits.live
  unfold Core.requeue requeued redispatched owned
  cases hc : c.dispatch with
  | none => exact congrArg (fun x => (Except.ok { c with dispatch := x } : Except _ Core)) hc
  | some d =>
    by_cases ho : d.owner = thread
    · subst ho
      simp only [↓reduceIte, Option.filter_some, beq_self_eq_true, Option.isSome_some,
        Option.map_some, charge_eq (hd d hc) ht, Except.mapError, bind, Except.bind]
      rfl
    · simp only [ho, ↓reduceIte, Option.filter_some, beq_iff_eq, Option.isSome_none,
        Bool.false_eq_true]
      exact congrArg (fun x => (Except.ok { c with dispatch := x } : Except _ Core)) hc

/-- The charge of a commit moves no holding and keeps every invariant. -/
theorem requeued_accounted : Accounted c.ledger (requeued c thread now) := by
  unfold requeued
  split
  · rename_i d hd
    obtain ⟨h1, h2, -⟩ := live_owned h hd
    exact charged_accounted h1 h2 _ _ h.wellFormed h.holds h.root
  · exact ⟨h.wellFormed, h.holds, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The creation of the thread of a commit succeeds after its charge. -/
theorem requeued_spawn_eq (o : Owner) :
    (requeued c thread now).spawn thread slot o k amounts ceiling now =
      .ok (spawned (requeued c thread now) thread slot sl o k amounts ceiling now) :=
  spawn_eq (h.admits.accounted (requeued_accounted h now)) o now

/-- The charge and the creation of a commit occupy one thread slot and keep every invariant. -/
theorem commit_occupies (o : Owner) :
    Occupies c.ledger (spawned (requeued c thread now) thread slot sl o k amounts ceiling now)
      slot.toNat o sl := by
  have ha := requeued_accounted h now
  have hs := spawned_occupies (h.admits.accounted ha) ha.wellFormed ha.holds
    (ha.root.trans h.root) o now
  exact ⟨hs.wellFormed, hs.holds, hs.table.trans (by rw [ha.table]), hs.root,
    fun j => (hs.lentAt j).trans (congrArg (·.getD j none) ha.lentTo),
    fun j hj => (hs.creatorAt j hj).trans (congrArg (·.getD j none) ha.creator)⟩

/-- The charge and the creation of a commit change the items of `commitLedgerKeys`. -/
theorem commit_sameOutside (o : Owner) :
    let l := spawned (requeued c thread now) thread slot sl o k amounts ceiling now
    State.SameOutside (commitLedgerKeys c thread slot.toNat)
      { c.ledger.state with table := l.state.table } l.state := by
  intro l
  have h1 : State.SameOutside (commitLedgerKeys c thread slot.toNat) c.ledger.state
      (requeued c thread now).state := by
    unfold requeued
    split
    · rename_i d hd
      obtain ⟨ht, ho, he⟩ := live_owned h hd
      refine sameOutside_mono (fun x hx => ?_) (charged_sameOutside ht ho d.since now)
      simp only [State.chargeKeys, he, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [commitLedgerKeys, hd]
    · exact writes_refl _ _
  exact writes_trans (s1 := { (requeued c thread now).state with table := l.state.table })
    ⟨rfl, h1.2⟩ (sameOutside_mono (fun x hx => List.mem_append_left _ hx)
      (spawned_sameOutside (h.admits.accounted (requeued_accounted h now)) o now))

/-- A commit is at most one charge and one creation of the composed layer. -/
theorem commit_projects (o : Owner) :
    ledgerAfter c.ledger (((owned c thread).map fun d =>
        Action.account (.charge d.thread d.owner d.since now)).toList ++
          [.spawn thread slot o k amounts ceiling now]) =
      some (spawned (requeued c thread now) thread slot sl o k amounts ceiling now) := by
  have ha := requeued_accounted h now
  have hs := spawn_apply (h.admits.accounted ha) (ha.root.trans h.root) o now
  unfold requeued at hs ⊢
  cases hd : owned c thread with
  | none =>
    simp only [hd] at hs
    simp only [Option.map_none, Option.toList_none, List.nil_append, ledgerAfter, hs]
  | some d =>
    obtain ⟨h1, h2, -⟩ := live_owned h hd
    simp only [hd] at hs
    simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
      ledgerAfter, charge_apply h1 h2 _ _ h.root, hs]

end Commit

/-! ## From the invariants of the component -/

section Holds

variable {s : Krepi.Spec.Creation.State}

/-- The ledger sees the thread pool of the object table. -/
theorem sameThreads_of_holds (ha : s.PoolsAgree) :
    SameThreads s.core.ledger.state.table s.core.table :=
  ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩

/-- A state that holds a thread is booted. -/
theorem root_of_holds (ha : s.PoolsAgree) {i : Nat} {r : ObjectRef}
    (h : s.core.objectAt .thread i = some r) : s.core.ledger.state.ledger.rootAdmitted = true := by
  rw [ha.2.2.2.2.1]
  refine ((Bool.or_eq_true _ _).mp ha.2.2.2.2.2.1).resolve_right fun hu => ?_
  simp only [Core.unused, Bool.and_eq_true, List.all_eq_true] at hu
  simp only [Core.objectAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sl, hsl, o, ho, -⟩ := h
  have hf := hu.1.1.2 sl (List.mem_of_getElem? (Objects.slot?_eq_some_iff.1 hsl).2)
  rw [Objects.owner?_none_of_isFree hf] at ho
  cases ho

/-- The invariants, the live thread of the call, a free slot of the object table and the checks of
the class, the ceiling and the amounts give what a commit needs of the ledger. -/
theorem ready_of_holds (hw : s.WellFormed) (hp : s.ThreadsPaired) (ha : s.PoolsAgree)
    {thread : ObjectRef} (ht : s.core.objectAt .thread thread.slot.toNat = some thread)
    {slot : UInt32} {sl : Slot} (hsl : s.core.table.slot? .thread slot.toNat = some sl)
    (hf : sl.isFree = true) {k : Class} {amounts : PerClass UInt64} {ceiling : Class}
    (hv : amountsValid k amounts = true)
    (hh : amountsHeld (s.core.ledger.state.recordAt thread.slot.toNat) amounts = true)
    (hk : k.above (s.core.ledger.state.recordAt thread.slot.toNat).cls = false)
    (hc : ceiling.above (s.core.ledger.state.recordAt thread.slot.toNat).cls = false) :
    Ready s.core thread slot sl k amounts ceiling := by
  have hs := sameThreads_of_holds ha
  refine ⟨hw.2.1, ha.1, root_of_holds ha ht, fun d hd => ?_,
    live_of_objectAt hw.1.1 hs ht, (hs.reads.1 _).trans hsl, hf, hv, hh, hk, hc⟩
  have hd' := hp.2.2
  rw [Option.mem_def.1 hd] at hd'
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hd'
  exact live_of_objectAt hw.1.1 hs hd'.1

/-- The invariants before the boot and a free slot of the object table give what the boot of the
root needs of the ledger. -/
theorem boots_of_holds (hw : s.WellFormed) (ha : s.PoolsAgree)
    (hr : s.core.ledger.state.ledger.rootAdmitted = false) {slot : UInt32} {sl : Slot}
    (hsl : s.core.table.slot? .thread slot.toNat = some sl) (hf : sl.isFree = true) :
    Boots s.core.ledger slot sl := by
  have hs := sameThreads_of_holds ha
  refine ⟨hr, ?_, (hs.reads.1 _).trans hsl, hf⟩
  rw [hs.reads.2.1]
  exact Objects.wf_numberNat_lt hw.1.1 _

end Holds

end Krepi.Proofs.Creation.LedgerLemmas
