module

public import Krepi.Proofs.Lifecycle.EntryLemmas
public import Krepi.Proofs.Lifecycle.LayerLemmas
public import Krepi.Proofs.Lifecycle.OwnerLemmas
public import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Creation.OccupyStepLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.ReapLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the release of a dead process

`State.release` takes a dead process and its thread out of the object table and out of the budget
ledger, unlinks it from its siblings, and clears the rows of the two slots. The entry `reap` runs
it, and so does phase 7 of a destruction for a dead child of the process that it destroys.

`release_total` evaluates it: from the invariants alone it succeeds, and `Reaped` says what it found
and what the state after it is, field by field. `Reaped.reads` is what most proofs about it read
(`Reads`): the two slots are empty, and the rest is as before, but for the links of the siblings and
of the owner. The quota record of the owner and the holdings of its thread change too, which
`Reaped` alone says.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReapLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Copy Counts Domain GENERATION_MAX Item Kernel Key ObjectRef ObjectTable
  Owner Pool QuotaRecord Slot SplitItem WriteSet)
open Krepi.Proofs.Objects
open Krepi.Proofs.Objects.Refinement (buffer_releaseCopy_free buffer_releaseCopy_retire
  buffer_release_copy)
open Krepi.Proofs.BudgetLedger (releaseOwner setRecord_table upToDate_holding)
open Krepi.Proofs.Creation.LedgerLemmas (Live)
open Krepi.Proofs.Creation.OccupyStepLemmas (commitWith_eq ok_bind stage_eq)
open Krepi.Proofs.Lifecycle.KernelLemmas (Freed)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.SpecProperties.Lifecycle (named unchained)

/-! ## The object table -/

/-- The slot `x` after the release of its object: free at the next generation, or retired. -/
def vacated (x : Slot) : Slot :=
  if x.generation.toNat < GENERATION_MAX then ⟨.free, x.generation + 1, .zero⟩
  else ⟨.retired, x.generation, .zero⟩

/-- The counts of a pool after the release of its slot `x`. -/
def vacatedCounts (x : Slot) (c : Counts) : Counts :=
  if x.generation.toNat < GENERATION_MAX then
    { c with allocated := c.allocated - 1, free := c.free + 1 }
  else { c with allocated := c.allocated - 1, retired := c.retired + 1 }

/-- A vacated slot is a released one. -/
theorem freed_vacated (x : Slot) : Freed x (vacated x) := by
  unfold vacated Freed
  split
  · next h => exact .inl ⟨h, rfl, rfl⟩
  · next h => exact .inr ⟨Nat.le_of_not_lt h, rfl, rfl⟩

/-- The release of the copies of a live slot, which holds no usage of a process but page tables. -/
theorem releaseCopy_eq {p : Pool} {r : ObjectRef} {x : Slot} {c : Counts}
    (hl : x.liveAt r.generation = true) (hd : p ≠ .deviceDirectory)
    (ho : p = .process → x.record.onlyTables = true) :
    ObjectTable.releaseCopy p r x c = .ok (vacated x, vacatedCounts x c) := by
  by_cases hg : x.generation.toNat < GENERATION_MAX
  · rw [buffer_releaseCopy_free hl hd ho hg, vacated, vacatedCounts, ite_eq_left hg,
      ite_eq_left hg]
  · rw [buffer_releaseCopy_retire hl hd ho hg, vacated, vacatedCounts, ite_eq_right hg,
      ite_eq_right hg]

/-- What the checks of the reap of the process `p` with its thread `t` by its owner `q` find: the
slots of the three, and the record `r` of the owner after the merge and the credit. -/
structure ReapFacts (k : Kernel) (p t q : ObjectRef) (ps ts os : Slot) (r₁ r₂ r : QuotaRecord) :
    Prop where
  process : k.table.resolve p .process = .ok ps
  thread : k.table.resolve t .thread = .ok ts
  owner : k.table.resolve q .process = .ok os
  processOwner : ps.owner? = some (.process q)
  threadOwner : ts.owner? = some (.process q)
  ne : q.slot.toNat ≠ p.slot.toNat
  swept : ps.record.onlyTables = true
  merge : os.record.merge ps.record = .ok (r₁, r₂)
  credit : r₁.credit .childProcesses 1 .ordinary = .ok r

/-- The table `t` after the reap: the slots `i` of the process and `j` of its thread vacated, and
the record `r` in the slot `o` of the owner. -/
def reapedTable (t : ObjectTable) (i j o : Nat) (ps ts os : Slot) (r : QuotaRecord) :
    ObjectTable :=
  ((((t.setSlot .process i (vacated ps)).setCounts .process
    (vacatedCounts ps (t.counts .process))).setSlot .thread j (vacated ts)).setCounts .thread
      (vacatedCounts ts (t.counts .thread))).setSlot .process o { os with record := r }

section Reap

variable {k : Kernel} {p t q : ObjectRef} {ps ts os : Slot} {r₁ r₂ r : QuotaRecord}

private theorem slot_of_resolve {r : ObjectRef} {d : Objects.Kind} {P : Pool} {x : Slot}
    (hd : d.pool? = some P) (h : k.table.resolve r d = .ok x) :
    k.table.numberNat P = r.pool.toNat ∧ r.slot.toNat < k.table.capacity P ∧
      k.table.slot? P r.slot.toNat = some x ∧ x.liveAt r.generation = true := by
  obtain ⟨P', hP, hn, hs, hl⟩ := resolve_ok h
  obtain rfl : P = P' := Option.some.inj (hd.symm.trans hP)
  exact ⟨hn, (slot?_eq_some_iff.1 hs).1, hs, hl⟩

/-- **The reap succeeds after its checks**, with the table written out. -/
theorem reap_eq (h : ReapFacts k p t q ps ts os r₁ r₂ r) :
    ∃ a, k.reap p t .ordinary false = .ok { k with
      table := reapedTable k.table p.slot.toNat t.slot.toNat q.slot.toNat ps ts os r
      audit := a } := by
  obtain ⟨hp, ht, hq, hpo, hto, hne, hsw, hm, hc⟩ := h
  obtain ⟨np, lp, sp, vp⟩ := slot_of_resolve rfl hp
  obtain ⟨nt, lt, st, vt⟩ := slot_of_resolve rfl ht
  obtain ⟨-, -, so, -⟩ := slot_of_resolve rfl hq
  have hn : [Key.slot .process p.slot.toNat, .counts .process, .slot .thread t.slot.toNat,
      .counts .thread, .slot .process q.slot.toNat].Nodup := by
    simp [Ne.symm hne]
  have hu : ∀ k, (r₂.get k).used = (ps.record.get k).used := fun k =>
    ((merge_keepsLimits hm .endpoints).2.2 k).2
  have hr : ObjectTable.releaseCopy .process p { ps with record := r₂ } (k.table.counts .process) =
      .ok (vacated ps, vacatedCounts ps (k.table.counts .process)) :=
    (reap_releaseCopy_record hu).trans (releaseCopy_eq vp (by decide) fun _ => hsw)
  have hr' : ObjectTable.releaseCopy .thread t ts (k.table.counts .thread) =
      .ok (vacated ts, vacatedCounts ts (k.table.counts .thread)) :=
    releaseCopy_eq vt (by decide) fun e => absurd e (by decide)
  simp only [Kernel.reap, hp, ht, hpo, hto, ok_bind, ObjectTable.recordKey, hq, pure, Except.pure,
    stage_eq k.table hn (by simp [Objects.W])]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.map_cons, List.map_nil, ObjectTable.item,
    sp, st, so]
  simp [WriteSet.withRecords, WriteSet.record?, WriteSet.find?, WriteSet.setRecord,
    WriteSet.update, ok_bind, hne, Ne.symm hne, hm]
  rw [buffer_release_copy (s := { ps with record := r₂ }) rfl np lp
    (by simp [WriteSet.slot?, WriteSet.find?]) (by simp [WriteSet.counts?, WriteSet.find?]; rfl),
    hr]
  simp only [Except.map, ok_bind]
  rw [buffer_release_copy (s := ts) rfl nt lt
    (by simp [WriteSet.slot?, WriteSet.find?, WriteSet.update])
    (by simp [WriteSet.counts?, WriteSet.find?, WriteSet.update]; rfl), hr']
  simp [WriteSet.withRecord, WriteSet.record?, WriteSet.find?, WriteSet.setRecord,
    WriteSet.update, ok_bind, hne, Ne.symm hne, hc, commitWith_eq, ObjectTable.writeBack,
    reapedTable, Except.map]

/-- The slots after the reap. -/
theorem reaped_slot? (h : ReapFacts k p t q ps ts os r₁ r₂ r) (P : Pool) (x : Nat) :
    (reapedTable k.table p.slot.toNat t.slot.toNat q.slot.toNat ps ts os r).slot? P x =
      if P = .process ∧ x = p.slot.toNat then some (vacated ps)
      else if P = .thread ∧ x = t.slot.toNat then some (vacated ts)
      else if P = .process ∧ x = q.slot.toNat then some { os with record := r }
      else k.table.slot? P x := by
  obtain ⟨-, -, sp, -⟩ := slot_of_resolve rfl h.process
  obtain ⟨-, -, st, -⟩ := slot_of_resolve rfl h.thread
  obtain ⟨-, -, so, -⟩ := slot_of_resolve rfl h.owner
  have hne := h.ne
  simp only [reapedTable, slot?_setSlot, slot?_setCounts]
  by_cases h1 : P = .process <;> by_cases h2 : P = .thread <;> by_cases h3 : x = p.slot.toNat <;>
    by_cases h4 : x = q.slot.toNat <;> by_cases h5 : x = t.slot.toNat <;> simp_all

/-- One process slot and one thread slot are allocated less after the reap. -/
theorem reaped_allocatedIn (h : ReapFacts k p t q ps ts os r₁ r₂ r) :
    ∀ P ∈ [Pool.process, .thread],
      (reapedTable k.table p.slot.toNat t.slot.toNat q.slot.toNat ps ts os r).allocatedIn P + 1 =
        k.table.allocatedIn P := by
  obtain ⟨-, -, sp, vp⟩ := slot_of_resolve rfl h.process
  obtain ⟨-, -, st, vt⟩ := slot_of_resolve rfl h.thread
  obtain ⟨-, -, so, vo⟩ := slot_of_resolve rfl h.owner
  have hpo := ((liveAt_iff _ _).1 vp).1
  have hto := ((liveAt_iff _ _).1 vt).1
  have hoo := ((liveAt_iff _ _).1 vo).1
  have l1 := allocatedIn_le_of_slot? sp hpo
  have l2 := allocatedIn_le_of_slot? st hto
  have e1 := reap_release_allocated (c := vacatedCounts ps (k.table.counts .process)) sp hpo
    (freed_vacated ps).reads.1
  have e2 := reap_release_allocated (c := vacatedCounts ts (k.table.counts .thread))
    (u := (k.table.setSlot .process p.slot.toNat (vacated ps)).setCounts .process
      (vacatedCounts ps (k.table.counts .process)))
    (x := ts) (i := t.slot.toNat) (P := .thread)
    (by rw [slot?_setCounts, slot?_setSlot_ne _ (.inl (by decide))]; exact st) hto
    (freed_vacated ts).reads.1
  intro P hP
  rw [allocatedIn_eq_length, reapedTable, ownersIn_setSlot_of_owner (s₀ := os)
    (s := { os with record := r }) (by simp [slot?_setSlot, so, h.ne]) rfl,
    ← allocatedIn_eq_length, e2, e1]
  rcases List.mem_cons.1 hP with rfl | hP
  · simp; omega
  · obtain rfl := List.mem_singleton.1 hP
    simp; omega

end Reap

/-! ## The merge and the credit -/

/-- A merge succeeds when the child has no usage of the split items and no limit leaves 64 bits. -/
theorem merge_total {p c : QuotaRecord} (hu : ∀ k : SplitItem, (c.get k.item).used = 0)
    (hl : ∀ k : SplitItem,
      (p.get k.item).limit.toNat + (c.get k.item).limit.toNat < 2 ^ 64) :
    ∃ r₁ r₂, p.merge c = .ok (r₁, r₂) := by
  have h1 : SplitItem.all.any (fun i => decide ((c.get i.item).used ≠ 0)) = false :=
    List.any_eq_false.2 fun i _ => by simp [hu i]
  have h2 : SplitItem.all.any (fun i => decide
      (2 ^ 64 ≤ (p.get i.item).limit.toNat + (c.get i.item).limit.toNat)) = false :=
    List.any_eq_false.2 fun i _ => by simpa using hl i
  unfold QuotaRecord.merge
  rw [h1, h2]
  exact ⟨_, _, rfl⟩

private theorem le_sum {α : Type} (f : α → Nat) {a : α} :
    ∀ l : List α, a ∈ l → f a ≤ (l.map f).sum
  | c :: l, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (le_sum f l h') (Nat.le_add_left ..)

private theorem add_le_sum {α : Type} (f : α → Nat) {a b : α} (hne : a ≠ b) :
    ∀ l : List α, a ∈ l → b ∈ l → f a + f b ≤ (l.map f).sum
  | c :: l, ha, hb => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · exact Nat.add_le_add_left (le_sum f l hb') _
    · rw [Nat.add_comm]; exact Nat.add_le_add_left (le_sum f l ha') _
    · exact Nat.le_trans (add_le_sum f hne l ha' hb') (Nat.le_add_left ..)

/-- The limits of two domains add up to less than 64 bits, as those of all domains do. -/
theorem limits_lt {k : Kernel} (h : k.LimitsConserved) {d e : Domain} (hd : d ∈ k.table.domains)
    (he : e ∈ k.table.domains) (hne : d ≠ e) (i : SplitItem) :
    (d.record.get i.item).limit.toNat + (e.record.get i.item).limit.toNat < 2 ^ 64 := by
  have h1 := add_le_sum (fun d : Domain => (d.record.get i.item).limit.toNat) hne _ hd he
  have h2 := h i (mem_splitItem_all i)
  have h3 := (k.rootStart.get i).toNat_lt
  omega

/-! ## The ledger -/

/-- The ledger `l` after the reap of the thread of slot `j`, which holds the slot `x`: its holdings
added to those of the thread of slot `u`, its record and its creator cleared, and the slot
vacated. -/
def reapedLedger (l : BudgetLedger.Composed) (j u : Nat) (x : Slot) (now : UInt64) :
    BudgetLedger.Composed :=
  { l with
    state := { (l.state.setRecord u (releaseOwner l.state.ledger (l.state.recordAt u)
          (l.state.recordAt j) now.toNat)).setRecord j BudgetLedger.Record.cleared with
        table := (l.state.table.setSlot .thread j (vacated x)).setCounts .thread
          (vacatedCounts x (l.state.table.counts .thread)) }
    creator := l.creator.set j none }

/-- **The reap of a thread succeeds in the ledger**: it has the live creator `u`, has created no
thread, and has neither lent its context nor borrowed one. -/
theorem ledger_reap_eq {l : BudgetLedger.Composed} {r : ObjectRef} {u : Nat} {x : Slot}
    (now : UInt64) (hr : Live l r) (hc : l.creatorAt r.slot.toNat = some u)
    (hn : some r.slot.toNat ∉ l.creator) (hl : l.lentAt r.slot.toNat = none)
    (hu : l.state.resolve (BudgetLedger.threadRef l.state.table u) = .ok u)
    (hs : (l.state.recordAt r.slot.toNat).source = none)
    (hx : l.state.table.slot? .thread r.slot.toNat = some x)
    (hg : x.liveAt r.generation = true) :
    l.reap r now = .ok (reapedLedger l r.slot.toNat u x now) := by
  have h1 : l.creator.any (· == some r.slot.toNat) = false :=
    List.any_eq_false.2 fun y hy e => hn (by rw [← eq_of_beq e]; exact hy)
  have h2 : l.state.release (BudgetLedger.threadRef l.state.table u) r now =
      .ok ((l.state.setRecord u (releaseOwner l.state.ledger (l.state.recordAt u)
        (l.state.recordAt r.slot.toNat) now.toNat)).setRecord r.slot.toNat
          BudgetLedger.Record.cleared) := by
    simp only [BudgetLedger.State.release, hu, hr, ok_bind, hs, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, upToDate_holding]
    rfl
  have h3 := releaseCopy_eq (c := l.state.table.counts .thread) hg (p := .thread) (by decide)
    fun e => absurd e (by decide)
  simp only [BudgetLedger.Composed.reap, show l.state.resolve r = .ok r.slot.toNat from hr,
    Except.mapError, ok_bind, hc, h1, hl, h2, BudgetLedger.releaseThread, hx, h3, setRecord_table,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## The release succeeds -/

variable {s s' : State} {i t u : Nat} {q : ObjectRef} {now : UInt64}

/-- The dead process of slot `i`, without a child, whose thread is that of slot `t`, and its owner
`q`, another process, whose thread is that of slot `u`. -/
structure Found (s : State) (i t u : Nat) (q : ObjectRef) : Prop where
  dead : (s.recordAt i).state = .dead
  childless : (s.recordAt i).firstChild = none
  owner : s.ownerAt .process i = some (.process q)
  process : s.occupied .process i = true
  ref : s.processRef q.slot.toNat = q
  parent : s.occupied .process q.slot.toNat = true
  ne : q.slot.toNat ≠ i
  thread : s.threadOf (s.processRef i) = some t
  home : s.homeAt t = some (s.processRef i)
  held : s.occupied .thread t = true
  threadOwner : s.ownerAt .thread t = some (.process q)
  creator : s.threadOf q = some u
  parentHome : s.homeAt u = some q
  parentHeld : s.occupied .thread u = true
  created : s.ledger.creatorAt t = some u
  other : u ≠ t

/-- `s'` is the state after the release of the process that `Found` describes: the steps of the two
layers, the table and the ledger after them, and the state as a whole. -/
structure Reaped (s s' : State) (i t u : Nat) (q : ObjectRef) (now : UInt64) : Prop where
  found : Found s i t u q
  caps : s.caps.apply (.kernel (.reap (s.processRef i) (s.threadRef t) .ordinary false)) =
    some (.ok s'.caps)
  tables : s'.caps.tables = s.caps.tables
  ledger : s.ledger.apply (.reap (s.threadRef t) now) = some (.ok s'.ledger)
  facts : ∃ ps ts os r₁ r₂ r,
    ReapFacts s.caps.kernel (s.processRef i) (s.threadRef t) q ps ts os r₁ r₂ r ∧
      (s.table.slot? .process i = some ps ∧ s.table.slot? .thread t = some ts ∧
        s.table.slot? .process q.slot.toNat = some os) ∧
      s'.table = reapedTable s.table i t q.slot.toNat ps ts os r ∧
      (∀ P x, s'.table.slot? P x = if P = .process ∧ x = i then some (vacated ps)
        else if P = .thread ∧ x = t then some (vacated ts)
        else if P = .process ∧ x = q.slot.toNat then some { os with record := r }
        else s.table.slot? P x) ∧
      (∀ P ∈ [Pool.process, .thread], s'.table.allocatedIn P + 1 = s.table.allocatedIn P) ∧
      s'.ledger = reapedLedger s.ledger t u ts now
  state : s' = { s with
    caps := s'.caps, ledger := s'.ledger
    processes := (s.unlink i q.slot.toNat).processes.set i .cleared
    homes := s.homes.set t none
    threads := s.threads.set t { Ipc.ThreadSlot.fresh with reply := { Ipc.ReplyRecord.fresh with
      generation := if s'.threadRef t = s.threadRef t then (s.ipc.replyAt t).generation else 1 } }
    waiting := s.waiting.set t .fresh
    spaces := s.spaces.set i .empty
    staged := s.staged.set i false }

private theorem isOk_elim {ε α : Type} : ∀ {x : Except ε α}, Waits.isOk x = true → ∃ a, x = .ok a
  | .ok a, _ => ⟨a, rfl⟩

private theorem resolve_refAt {P : Pool} {d : Objects.Kind} (hd : d.pool? = some P)
    (hw : s.table.WellFormed) {x : Nat} {y : Slot} (hx : s.table.slot? P x = some y)
    (ho : y.owner?.isSome = true) : s.table.resolve (s.refAt P x) d = .ok y := by
  have hoc : s.occupied P x = true := by
    simpa only [State.occupied, State.ownerAt, hx, Option.bind_some] using ho
  obtain ⟨z, e⟩ := isOk_elim ((named_eq hd _).symm.trans (named_refAt hw hoc))
  obtain ⟨P', hP, -, hz, -⟩ := resolve_ok e
  obtain rfl : P = P' := Option.some.inj (hd.symm.trans hP)
  rw [refAt_slot (occupied_lt hoc), hx] at hz
  rw [e, Option.some.inj hz]

/-- A thread that the object table resolves is live in the ledger, as the two pools agree. -/
theorem ledger_live (h : s.PoolsAgree) {r : ObjectRef}
    (hr : Waits.isOk (s.table.resolve r .thread) = true) : Live s.ledger r := by
  have e : s.ledger.state.resolve r =
      ({ s.ledger.state with table := s.table } : BudgetLedger.State).resolve r :=
    BudgetLedger.threadSlot_resolve_congr (by simp only [ObjectTable.numberNat, h.1])
      ((threadPoolsAgree h).2.2 _)
  obtain ⟨x, hx⟩ := isOk_elim hr
  exact e.trans (by simp only [BudgetLedger.State.resolve, hx])

private theorem putCaps_kept {c : Capabilities.Composed}
    (h : ∀ P, P ≠ .process → P ≠ .thread → ∀ x,
      c.kernel.table.slot? P x = s.table.slot? P x) : s.putCaps c = { s with caps := c } := by
  have e : ∀ P, P ≠ .process → P ≠ .thread → ∀ x, releasedAt s.table c.kernel.table P x = false :=
    fun P h1 h2 x => by
      unfold releasedAt
      rw [h P h1 h2 x]
      cases (s.table.slot? P x).bind (·.owner?) <;> rfl
  have m : ∀ {α : Type} (l : List α), l.mapIdx (fun _ a => a) = l := fun l =>
    List.ext_getElem? fun j => by rw [List.getElem?_mapIdx]; cases l[j]? <;> rfl
  unfold State.putCaps
  simp only [e .endpoint (by decide) (by decide), e .notification (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, m]

private theorem unlink_with (c : Capabilities.Composed) (l : BudgetLedger.Composed) (o : Nat) :
    ({ s with caps := c, ledger := l } : State).unlink i o =
      { s with caps := c, ledger := l, processes := (s.unlink i o).processes } := by
  unfold State.unlink
  dsimp only [State.recordAt]
  cases (s.processes.getD i .cleared).previousSibling <;>
    cases (s.processes.getD i .cleared).nextSibling <;> rfl

private theorem releasedThread_eq {x : State} (h : x.ipc.replyAt t = s.ipc.replyAt t) :
    x.releasedThread t (s.threadRef t) = { Ipc.ThreadSlot.fresh with
      reply := { Ipc.ReplyRecord.fresh with
        generation := if x.threadRef t = s.threadRef t then (s.ipc.replyAt t).generation
          else 1 } } := by
  unfold State.releasedThread
  rw [h]
  by_cases e : x.threadRef t = s.threadRef t
  · simp [e]
  · simp [e, Ipc.ThreadSlot.fresh, Ipc.ReplyRecord.fresh]

/-- What the invariants say of a dead process and of its thread. -/
private theorem dead_facts (hs : s.Holds) (hd : (s.recordAt i).state = .dead)
    (hoc : s.occupied .process i = true) (ht : s.threadOf (s.processRef i) = some t) :
    (s.ledger.state.recordAt t).source = none ∧ s.ledger.lentAt t = none ∧
      some t ∉ s.ledger.creator ∧ ∀ x, x ≠ .pageTables → s.usageAt i x = 0 := by
  obtain ⟨-, -, -, -, -, -, k7, -, -, -, k11, k12⟩ := hs
  have hst : (s.recordAt i).stage = 11 := by simp [Record.stage, hd]
  obtain ⟨-, g6, -, g11⟩ := k7 i (occupied_lt hoc) hoc
  obtain ⟨-, hx, h11⟩ := g11 hst
  refine ⟨(g6 (by omega) t ht).2, (h11 t ht).1, fun hm => ?_, fun x => hx x (mem_item_all x)⟩
  obtain ⟨v, hv, e⟩ := List.mem_iff_getElem.1 hm
  have hlen : s.ledger.creator.length = s.table.capacity .thread :=
    k12.2.2.1.1.2.1.trans k11.2.2.2.1
  refine (h11 t ht).2 v (Nat.lt_of_lt_of_eq hv hlen) ?_
  simp [BudgetLedger.Composed.creatorAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, e]

/-- The object table and the reap of a dead process: what the checks find. -/
private theorem reapFacts (hs : s.Holds) (ho : s.ownerAt .process i = some (.process q))
    (hoc : s.occupied .process i = true) (hto : s.ownerAt .thread t = some (.process q))
    (hx : ∀ x, x ≠ .pageTables → s.usageAt i x = 0) : ∃ ps ts os r₁ r₂ r,
      ReapFacts s.caps.kernel (s.processRef i) (s.threadRef t) q ps ts os r₁ r₂ r ∧
        s.table.slot? .process i = some ps ∧ s.table.slot? .thread t = some ts ∧
          s.table.slot? .process q.slot.toNat = some os := by
  obtain ⟨-, -, -, -, k5, -, -, -, -, -, -, k12⟩ := hs
  have hw : s.table.WellFormed := k12.2.1.1.1
  have hne := OwnerLemmas.not_self_owner k5 ho
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt hoc)
  obtain ⟨ps, hps, hpo, -⟩ := ownerAt_some ho
  obtain ⟨ts, hts, hto', -⟩ := ownerAt_some hto
  have rp := resolve_refAt (d := .process) rfl hw hps (by rw [hpo]; rfl)
  have rt := resolve_refAt (d := .thread) rfl hw hts (by rw [hto']; rfl)
  obtain ⟨os, ro⟩ := isOk_elim (OwnerLemmas.live_owner k5 ho)
  obtain ⟨_, hP, -, hos, hol⟩ := resolve_ok ro
  obtain rfl := Option.some.inj hP
  have hsw : ps.record.onlyTables = true := by
    unfold QuotaRecord.onlyTables
    refine List.all_eq_true.2 fun x _ => ?_
    by_cases e : x = .pageTables
    · simp [e]
    · have := hx x e
      simp only [State.usageAt, hps, Option.elim_some] at this
      simp [this]
  have dp : (⟨.process (s.table.processRef i ps), ps.record, some i⟩ : Domain) ∈
      s.table.domains := (wf_mem_domains hw).2 (.inr ⟨i, ps, hps, by rw [hpo]; rfl, rfl⟩)
  have dq : (⟨.process (s.table.processRef q.slot.toNat os), os.record, some q.slot.toNat⟩ :
      Domain) ∈ s.table.domains :=
    (wf_mem_domains hw).2 (.inr ⟨_, os, hos, ((liveAt_iff _ _).1 hol).1, rfl⟩)
  obtain ⟨r₁, r₂, hm⟩ := merge_total (p := os.record) (c := ps.record)
    (fun k => reap_onlyTables_used hsw (by cases k <;> decide))
    (limits_lt k12.2.1.2.2.2.2.2.2.2.2 dq dp fun e =>
      hne (Option.some.inj (congrArg Domain.slot e)))
  have hu : 1 ≤ (os.record.get .childProcesses).used := by
    have h1 := k12.2.1.2.2.2.2.2.2.1 _ dq .childProcesses (mem_item_all _)
    have h2 := ownedIn_le_of_slot? hps hpo
    rw [processRef_of_resolve ro] at h1
    exact Nat.le_trans h2 (Nat.le_of_eq h1.symm)
  have hc := k12.2.2.2.2.2.2 q.slot.toNat (slot?_eq_some_iff.1 hos).1
  rw [hos, Option.all_some, beq_iff_eq] at hc
  have h3 := (merge_ok hm).2.2.1 .childProcesses
  have h4 : (1 : UInt64).toNat ≤ (r₁.get .childProcesses).ordinary.toNat := by
    rw [show r₁.get .childProcesses = _ from h3]
    have h5 : 1 ≤ (os.record.get .childProcesses).ordinary.toNat := by
      simpa [Objects.ItemQuota.used, hc] using hu
    exact h5
  exact ⟨ps, ts, os, r₁, r₂, _, ⟨rp, rt, ro, hpo, hto', by rw [hi]; exact hne, hsw, hm,
    credit_ordinary_ok.2 ⟨h4, rfl⟩⟩, hps, hts, hos⟩

private theorem found_of_dead (hs : s.Holds) (hd : (s.recordAt i).state = .dead)
    (ho : s.ownerAt .process i = some (.process q)) : ∃ t u, Found s i t u q := by
  obtain ⟨k1, -, -, -, k5, -, k7, -, -, -, k11, -⟩ := hs
  have hoc := occupied_iff.2 ⟨_, ho⟩
  have hc := ((k7 i (occupied_lt hoc) hoc).2.2.2 (by simp [Record.stage, hd])).1
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt hoc)
  have hne := OwnerLemmas.not_self_owner k5 ho
  obtain ⟨hqr, -, hqo⟩ := processRef_of_live (OwnerLemmas.live_owner k5 ho)
  obtain ⟨t, ht, -, hh, hl⟩ := thread_of_process k1 k11 hoc
  obtain ⟨u, hu, -, hhu, -⟩ := thread_of_process k1 k11 hqo
  rw [hqr] at hu hhu
  obtain ⟨-, -, -, -, hto, htw⟩ := home_unique k1 k11 hh
  have h := k11.1 t hl
  simp only [State.paired, hh, hi, ho, Bool.and_eq_true, beq_iff_eq, hu] at h
  exact ⟨t, u, hd, hc, ho, hoc, hqr, hqo, hne, ht, hh, hto, by rw [htw, hi, ho], hu, hhu,
    (home_unique k1 k11 hhu).2.2.2.2.1, h.2, fun e => hne (by
      rw [e, hh] at hhu
      rw [← Option.some.inj hhu, hi])⟩

/-- **The release of a dead process by its owner succeeds**, from the invariants alone. -/
theorem release_total (hs : s.Holds) (hd : (s.recordAt i).state = .dead)
    (ho : s.ownerAt .process i = some (.process q)) (now : UInt64) :
    ∃ t u s', s.release i q.slot.toNat now = .ok s' ∧ Reaped s s' i t u q now := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, k11, k12⟩ := id hs
  have hw : s.table.WellFormed := k12.2.1.1.1
  obtain ⟨t, u, hf₀⟩ := found_of_dead hs hd ho
  obtain ⟨-, -, -, hoc, -, -, -, ht, -, hto, htw, -, -, huo, hcr, -⟩ := id hf₀
  have hl := occupied_lt hto
  have hul := occupied_lt huo
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt hoc)
  have hj : (s.threadRef t).slot.toNat = t := refAt_slot (q := .thread) hl
  obtain ⟨d1, d2, d3, d5⟩ := dead_facts hs hd hoc ht
  obtain ⟨ps, ts, os, r₁, r₂, r, hf, hsl⟩ := reapFacts hs ho hoc htw d5
  have hslot := reaped_slot? hf
  have hall := reaped_allocatedIn hf
  obtain ⟨k, hk, hkt⟩ : ∃ k, s.caps.kernel.reap (s.processRef i) (s.threadRef t) .ordinary false =
      .ok k ∧ k.table = reapedTable s.table i t q.slot.toNat ps ts os r := by
    obtain ⟨_, hk⟩ := reap_eq hf
    rw [hi, hj] at hk
    exact ⟨_, hk, rfl⟩
  rw [hi, hj] at hslot hall
  have hfi : s.caps.state.filledIn i = 0 := by
    have h0 := (reap_owns_nothing k12.2.1.1 k12.2.1.2 hsl.1
      (by rw [hf.processOwner]; rfl) hf.swept).2
    by_cases hlt : i < s.caps.tables.length
    · have := k12.1.1.2.2 i hlt
      rw [h0] at this
      exact Nat.le_zero.1 this
    · simp [Capabilities.State.filledIn, Capabilities.Composed.state,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
  obtain ⟨c, hca, hct, hcs⟩ : ∃ c, s.caps.apply
      (.kernel (.reap (s.processRef i) (s.threadRef t) .ordinary false)) = some (.ok c) ∧
        c.kernel.table = reapedTable s.table i t q.slot.toNat ps ts os r ∧
          c.tables = s.caps.tables := by
    refine ⟨⟨k, s.caps.tables, Capabilities.State.clearReleased
      ⟨k.table, s.caps.tables, s.caps.counts⟩⟩, ?_, hkt, rfl⟩
    simp only [Capabilities.Composed.apply, Capabilities.Composed.admits, hi, hfi, Kernel.apply,
      k12.2.2.2.2.1, hk, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.map_some]
  have hlt : s.ledger.state.table.slot? .thread t = some ts := (k11.2.2.2.2 t hl).trans hsl.2.1
  have hru : BudgetLedger.threadRef s.ledger.state.table u = s.threadRef u :=
    BudgetLedger.threadSlot_threadRef_congr (by simp only [ObjectTable.numberNat, k11.2.2.1])
      (k11.2.2.2.2 u hul)
  have hle := ledger_reap_eq (l := s.ledger) (r := s.threadRef t) (u := u) (x := ts) now
    (ledger_live k11.2.2 ((named_eq rfl _).symm.trans (named_refAt (q := .thread) hw hto)))
    (by rw [hj]; exact hcr) (by rw [hj]; exact d3) (by rw [hj]; exact d2)
    (by
      have h := ledger_live k11.2.2 (r := s.threadRef u)
        ((named_eq rfl _).symm.trans (named_refAt (q := .thread) hw huo))
      rw [hru]
      exact h.trans (congrArg Except.ok (refAt_slot (q := .thread) hul)))
    (by rw [hj]; exact d1) (by rw [hj]; exact hlt) (resolve_ok hf.thread).choose_spec.2.2.2
  rw [hj] at hle
  have hput := putCaps_kept (s := s) (c := c) fun P h1 h2 x => by
    rw [hct]
    exact (hslot P x).trans (by simp [h1, h2, State.table])
  have hrel : s.release i q.slot.toNat now = .ok ((({ s with
      caps := c, ledger := reapedLedger s.ledger t u ts now } : State).unlink i
        q.slot.toNat).clearRows i t (s.threadRef t)) := by
    simp only [State.release, thread_ok.2 ht, ok_bind, State.objectStep, hca, hput, hle,
      Except.mapError]
    rfl
  refine ⟨t, u, _, hrel, ?_⟩
  rw [unlink_with]
  exact
    { found := hf₀
      caps := hca
      tables := hcs
      ledger := by
        simp only [BudgetLedger.Composed.apply, k12.2.2.2.2.2.1, ↓reduceIte, hle]
        rfl
      facts := ⟨ps, ts, os, r₁, r₂, r, hf, hsl, hct, fun P x =>
        (congrArg (·.slot? P x) hct).trans (hslot P x), fun P hP =>
          (congrArg (·.allocatedIn P + 1) hct).trans (hall P hP), rfl⟩
      state := by
        unfold State.clearRows
        rw [releasedThread_eq (s := s) (t := t) ?_] <;> rfl }

/-! ## What the state after the release reads -/

/-- The slot `x` of the pool `P` is that of the process `i` or that of its thread `t`. -/
def Gone (i t : Nat) (P : Pool) (x : Nat) : Prop := P = .process ∧ x = i ∨ P = .thread ∧ x = t

instance (i t : Nat) (P : Pool) (x : Nat) : Decidable (Gone i t P x) := inferInstanceAs
  (Decidable (_ ∨ _))

/-- What the state after the release of the process of slot `i` with the thread of slot `t` reads
as before, and what it reads in the two slots. -/
structure Reads (s s' : State) (i t : Nat) : Prop where
  caps : s'.table.caps = s.table.caps
  first : s'.table.first = s.table.first
  ownerAt : ∀ P x, s'.ownerAt P x = if Gone i t P x then none else s.ownerAt P x
  refAt : ∀ P x, ¬Gone i t P x → s'.refAt P x = s.refAt P x
  live : ∀ p, s'.live p = (s.live p && p.slot.toNat != i)
  alive : s'.alive = s.alive
  homeAt : ∀ x, s'.homeAt x = if x = t then none else s.homeAt x
  threadOf : ∀ p, p ≠ s.processRef i → s'.threadOf p = s.threadOf p
  cleared : s'.recordAt i = .cleared
  records : ∀ x, x ≠ i → unchained (s'.recordAt x) = unchained (s.recordAt x)
  free : ∀ x, x ≠ i → s.occupied .process x = false → s'.recordAt x = s.recordAt x
  childless : ∀ x, x ≠ i → (s.recordAt x).firstChild = none →
    (s'.recordAt x).firstChild = none ∧ s'.usageAt x = s.usageAt x
  shaped : ∀ x, x ≠ i → s.recordShaped (s.recordAt x) = true →
    s'.recordShaped (s'.recordAt x) = true
  children : s'.ChildrenLinked ∧ ∀ x, x ≠ i → s.occupied .process x = true →
    s'.childrenAt x = (s.childrenAt x).filter (s'.occupied .process ·)
  threads : ∀ x, x ≠ t → s'.ipc.threadAt x = s.ipc.threadAt x
  waits : ∀ x, x ≠ t → s'.waits.threadAt x = s.waits.threadAt x
  endedCall : s'.ipc.waitAt t = .fresh
  queue : s'.ipc.queue = s.ipc.queue
  spaceAt : ∀ x, s'.spaceAt x = if x = i then .empty else s.spaceAt x
  lentAt : s'.ledger.lentAt = s.ledger.lentAt
  creatorAt : ∀ x, s'.ledger.creatorAt x = if x = t then none else s.ledger.creatorAt x
  source : ∀ x, x ≠ t →
    (s'.ledger.state.recordAt x).source = (s.ledger.state.recordAt x).source

/-- Two records that differ in their links alone agree in the rest. -/
theorem fields_of_unchained {a b : Record} (h : unchained a = unchained b) :
    a.state = b.state ∧ a.stage = b.stage ∧ a.passed = b.passed ∧ a.matched = b.matched ∧
      a.watches = b.watches ∧ a.progress = b.progress :=
  have e : ∀ {α : Type} (f : Record → α), f (unchained a) = f (unchained b) := fun f => congrArg f h
  ⟨e (·.state), e (·.stage), e (·.passed), e (·.matched), e (·.watches), e (·.progress)⟩

/-- An entry of a list after a write. -/
theorem getD_set {α : Type} (l : List α) {j : Nat} (hj : j < l.length) (a d : α) (x : Nat) :
    (l.set j a).getD x d = if x = j then a else l.getD x d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : x = j
  · subst e; simp [hj]
  · simp [e, Ne.symm e]

private theorem findIdx?_set_none {p : ObjectRef} : ∀ (l : List (Option ObjectRef)) (j : Nat),
    l.getD j none ≠ some p → (l.set j none).findIdx? (· == some p) = l.findIdx? (· == some p)
  | [], _, _ => rfl
  | a :: l, 0, h => by
    have ha : (a == some p) = false := beq_false_of_ne (by simpa using h)
    simp [List.findIdx?_cons, ha]
  | a :: l, j + 1, h => by
    have ih := findIdx?_set_none l j (by simpa using h)
    simp [List.findIdx?_cons, ih]

private theorem queueFrom_kept {a b : Ipc.State} (h : ∀ c, c ≠ t → b.waitAt c = a.waitAt c) :
    ∀ (n : Nat) (x : Option Nat), t ∉ a.queueFrom n x → b.queueFrom n x = a.queueFrom n x
  | 0, _, _ => rfl
  | n + 1, none, _ => rfl
  | n + 1, some c, hn => by
    have e : ∀ z : Ipc.State, z.queueFrom (n + 1) (some c) =
      c :: z.queueFrom n (z.waitAt c).next := fun _ => rfl
    rw [e, List.mem_cons, not_or] at hn
    rw [e, e, h c (Ne.symm hn.1), queueFrom_kept h n _ hn.2]

/-- The unlinking keeps the number of the records. -/
theorem unlink_length (s : State) (i o : Nat) :
    (s.unlink i o).processes.length = s.processes.length := by
  unfold State.unlink
  dsimp only
  generalize (s.recordAt i).previousSibling = a
  generalize (s.recordAt i).nextSibling = b
  cases a <;> cases b <;> simp [State.modifyRecord]

/-- The slots of the table after the release: vacated, as before, or with another record. -/
private theorem slot_cases (h : Reaped s s' i t u q now) (P : Pool) (x : Nat) :
    (Gone i t P x ∧ ∃ y, s'.table.slot? P x = some (vacated y)) ∨
      ¬Gone i t P x ∧ (s'.table.slot? P x = s.table.slot? P x ∨
        (P = .process ∧ x = q.slot.toNat) ∧ ∃ y r, s.table.slot? P x = some y ∧
          s'.table.slot? P x = some { y with record := r }) := by
  obtain ⟨ps, ts, os, r₁, r₂, r, -, ⟨-, -, hos⟩, -, hs, -⟩ := h.facts
  rw [hs]
  by_cases h1 : P = .process ∧ x = i
  · exact .inl ⟨.inl h1, _, ite_eq_left h1⟩
  by_cases h2 : P = .thread ∧ x = t
  · exact .inl ⟨.inr h2, _, (ite_eq_right h1).trans (ite_eq_left h2)⟩
  rw [ite_eq_right h1, ite_eq_right h2]
  refine .inr ⟨not_or.2 ⟨h1, h2⟩, ?_⟩
  by_cases h3 : P = .process ∧ x = q.slot.toNat
  · exact .inr ⟨h3, os, r, by rw [h3.1, h3.2]; exact hos, ite_eq_left h3⟩
  · exact .inl (ite_eq_right h3)

/-- The records of the other slots after the release: in each at most links changed, to slots of the
pool; those of a slot without a process, and the first child of a process without one, not at
all. -/
private theorem reaped_records (hs : s.Holds) (h : Reaped s s' i t u q now) (x : Nat) (hx : x ≠ i) :
    unchained (s'.recordAt x) = unchained (s.recordAt x) ∧
      (s.occupied .process x = false → s'.recordAt x = s.recordAt x) ∧
      ((s.recordAt x).firstChild = none →
        (s'.recordAt x).firstChild = none ∧ x ≠ q.slot.toNat) ∧
      (s.recordShaped (s.recordAt x) = true → s.recordShaped (s'.recordAt x) = true) := by
  obtain ⟨k1, -, -, k4, -⟩ := hs
  have hf := h.found
  have hlo := occupied_lt hf.parent
  have hlk := k4 _ hlo hf.parent
  have him := (ChainLemmas.mem_childrenAt k1 hlk).2 (hf.owner.trans (by rw [hf.ref]))
  obtain ⟨a, b, hab⟩ := List.append_of_mem him
  have hch := ChainLemmas.chained_of_linked hlo hlk
  have hcl : ∀ y ∈ a ++ i :: b, y < s.table.capacity .process := fun y hy =>
    ChainLemmas.childrenAt_lt k1 (hab ▸ hy)
  have hoc : ∀ y ∈ a ++ i :: b, s.occupied .process y = true := fun y hy =>
    occupied_iff.2 ⟨_, (ChainLemmas.owner_of_child k1 k4 (hab ▸ hy)).2⟩
  rw [hab] at hch
  have hr : s'.recordAt x = (s.unlink i q.slot.toNat).recordAt x := by
    rw [h.state]
    simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx)]
  rw [hr, ChainLemmas.unlink_recordAt hch (by rw [k1.1.1]; exact hlo)
    (by rw [k1.1.1]; exact hcl)]
  have ha : ∀ y, a.getLast? = some y → y ∈ a ++ i :: b := fun y e =>
    List.mem_append_left _ (List.mem_of_getLast? e)
  have hb : ∀ y, b.head? = some y → y ∈ a ++ i :: b := fun y e =>
    List.mem_append_right a (List.mem_cons_of_mem i (List.mem_of_head? e))
  have hm : ∀ y, y ∈ a ++ b → y ∈ a ++ i :: b := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy <;> simp [hy]
  refine ⟨rfl, fun hfree => ?_, fun hn => ?_, fun hsh => ?_⟩
  · have n1 : x ≠ q.slot.toNat := fun e => by rw [e, hf.parent] at hfree; cases hfree
    have n2 : b.head? ≠ some x := fun e => by rw [hoc x (hb x e)] at hfree; cases hfree
    have n3 : a.getLast? ≠ some x := fun e => by rw [hoc x (ha x e)] at hfree; cases hfree
    simp only [n1, n2, n3, ↓reduceIte]
  · have n1 : x ≠ q.slot.toNat := fun e => by
      rw [e, hch.first] at hn
      cases a <;> simp at hn
    simp only [n1, ↓reduceIte, hn, ne_eq, not_false_eq_true, and_self]
  · simp only [State.recordShaped, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true] at hsh ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsh
    have lt : ∀ {o : Option Nat}, (∀ y, o = some y → y ∈ a ++ i :: b) →
        o.all (· < s.table.capacity .process) = true := fun {o} ho => by
      cases o with
      | none => rfl
      | some y => simpa using hcl y (ho y rfl)
    refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> split
    · exact lt fun y e => hm y (List.mem_of_head? e)
    · exact h2
    · exact lt fun y e => hm y (List.mem_of_getLast? e)
    · exact h3
    · exact lt ha
    · exact h4
    · exact lt hb
    · exact h5

/-- **What a release leaves is as before**, and what the two slots read after it. -/
theorem Reaped.reads (hs : s.Holds) (h : Reaped s s' i t u q now) : Reads s s' i t := by
  have hrec := reaped_records hs h
  obtain ⟨k1, -, -, k4, k5, k6, -, -, -, -, k11, k12⟩ := hs
  have hf := h.found
  have hw : s.table.WellFormed := k12.2.1.1.1
  have hli := occupied_lt hf.process
  have hlt := occupied_lt hf.held
  have hi : (s.processRef i).slot.toNat = i := refAt_slot hli
  have hcase := slot_cases h
  obtain ⟨ps, ts, os, r₁, r₂, r, -, -, htab, -, -, hled⟩ := h.facts
  have hcaps : s'.table.caps = s.table.caps := by rw [htab]; simp [reapedTable]
  have hfirst : s'.table.first = s.table.first := by rw [htab]; simp [reapedTable]
  have hcap : ∀ P, s'.table.capacity P = s.table.capacity P := fun P => by
    simp only [ObjectTable.capacity, hcaps]
  have hnum : ∀ P, s'.table.numberNat P = s.table.numberNat P := fun P => by
    simp only [ObjectTable.numberNat, hfirst]
  have hown : ∀ P x, s'.ownerAt P x = if Gone i t P x then none else s.ownerAt P x := by
    intro P x
    rcases hcase P x with ⟨hg, y, e⟩ | ⟨hg, e | ⟨-, y, r, e, e'⟩⟩
    · rw [ite_eq_left hg, State.ownerAt, e]
      exact (freed_vacated y).reads.1
    · rw [ite_eq_right hg, State.ownerAt, e, State.ownerAt]
    · rw [ite_eq_right hg, State.ownerAt, e', State.ownerAt, e]
      rfl
  have href : ∀ P x, ¬Gone i t P x → s'.refAt P x = s.refAt P x := by
    intro P x hg
    simp only [State.refAt, ObjectTable.number, hnum]
    rcases hcase P x with ⟨hg', -⟩ | ⟨-, e | ⟨-, y, r, e, e'⟩⟩
    · exact absurd hg' hg
    · rw [e]
    · rw [e, e']
      rfl
  have hlive : ∀ p, s'.live p = (s.live p && p.slot.toNat != i) := by
    intro p
    rw [live_eq_named, live_eq_named]
    unfold named
    rw [hnum]
    rcases hcase .process p.slot.toNat with ⟨hg, y, e⟩ | ⟨hg, hg'⟩
    · have he : p.slot.toNat = i := hg.elim (·.2) fun c => absurd c.1 (by decide)
      rw [e, he]
      simp [(freed_vacated y).reads.1]
    · have he : p.slot.toNat ≠ i := fun e => hg (.inl ⟨rfl, e⟩)
      rw [bne_iff_ne.2 he, Bool.and_true]
      rcases hg' with e | ⟨-, y, r, e, e'⟩
      · rw [e]
      · rw [e, e']
        rfl
  have hhome : ∀ x, s'.homeAt x = if x = t then none else s.homeAt x := fun x => by
    rw [h.state]
    exact getD_set _ (by rw [k1.1.2.2.2.2.2.1]; exact hlt) _ _ x
  have hthr : ∀ x, x ≠ t → s'.ipc.threadAt x = s.ipc.threadAt x := fun x hx => by
    rw [h.state]
    exact (getD_set _ (by rw [k1.1.2.2.2.2.2.2.1]; exact hlt) _ _ x).trans (ite_eq_right hx)
  have hdead : s.alive (s.processRef i) = false := by
    rw [alive_processRef hw hf.process, hf.dead]
    rfl
  have hrem := k6 t hlt _ hf.home hdead
  have hcr : s'.ledger.creator = s.ledger.creator.set t none := by rw [hled]; rfl
  exact
    { caps := hcaps
      first := hfirst
      ownerAt := hown
      refAt := href
      live := hlive
      alive := by
        funext p
        simp only [State.alive, hlive]
        by_cases e : p.slot.toNat = i
        · simp [e, hf.dead]
        · rw [(fields_of_unchained (hrec _ e).1).1, bne_iff_ne.2 e, Bool.and_true]
      homeAt := hhome
      threadOf := fun p hp => by
        rw [h.state]
        exact findIdx?_set_none _ _ fun e => hp (Option.some.inj (e.symm.trans hf.home))
      cleared := by
        rw [h.state]
        exact (getD_set _ (by
          rw [show (s.unlink i q.slot.toNat).processes.length = s.processes.length from
            unlink_length .., k1.1.1]
          exact hli) _ _ i).trans (ite_eq_left rfl)
      records := fun x hx => (hrec x hx).1
      free := fun x hx => (hrec x hx).2.1
      childless := fun x hx hn => by
        obtain ⟨h1, h2⟩ := (hrec x hx).2.2.1 hn
        refine ⟨h1, funext fun y => ?_⟩
        rcases hcase .process x with ⟨hg, -⟩ | ⟨-, e | ⟨hq, -⟩⟩
        · exact absurd hg (by simp [Gone, hx])
        · rw [State.usageAt, e, State.usageAt]
        · exact absurd hq.2 h2
      shaped := fun x hx hsh => by
        have e : s'.recordShaped = s.recordShaped := by
          have e1 : s'.registrationShaped = s.registrationShaped := by
            funext w
            simp only [State.registrationShaped, ObjectTable.number, hnum, hcap]
          have e2 : s'.cursorWithin = s.cursorWithin := by
            funext p
            have e3 : s'.caps.state.slots = s.caps.state.slots :=
              congrArg (fun c => c.record.capabilitySlots.toNat) hcaps
            unfold State.cursorWithin
            simp only [hcap, e3]
          funext r
          simp only [State.recordShaped, e1, e2, hcap]
        rw [e]
        exact (hrec x hx).2.2.2 hsh
      children := ChainLemmas.childrenLinked_unlink k1 k4
        ⟨hcap .process, fun x hx => (hown .process x).trans (ite_eq_right (by simp [Gone, hx])),
          fun x hx => href .process x (by simp [Gone, hx]), fun r hr hl => by
            rw [hlive, hl, bne_iff_ne.2 hr]; rfl⟩
        hf.parent hf.ne (hf.owner.trans (by rw [hf.ref]))
        ((hown .process i).trans (ite_eq_left (.inl ⟨rfl, rfl⟩))) rfl
        (congrArg State.processes h.state)
      threads := hthr
      waits := fun x hx => by
        rw [h.state]
        exact (getD_set _ (by rw [k1.1.2.2.2.2.2.2.2.1]; exact hlt) _ _ x).trans (ite_eq_right hx)
      endedCall := by
        rw [h.state]
        exact congrArg Ipc.ThreadSlot.wait ((getD_set _ (by
          rw [k1.1.2.2.2.2.2.2.1]; exact hlt) _ _ t).trans (ite_eq_left rfl))
      queue := by
        funext k
        have hend : s'.ipc.endpointAt k = s.ipc.endpointAt k := by rw [h.state]; rfl
        unfold Ipc.State.queue
        rw [hend, show s'.ipc.threadCapacity = s.ipc.threadCapacity from hcap .thread]
        refine queueFrom_kept (t := t) (fun c hc => congrArg Ipc.ThreadSlot.wait (hthr c hc)) _ _ ?_
        by_cases hk : k < s.table.capacity .endpoint
        · simp only [State.removed, Bool.and_eq_true] at hrem
          have := List.all_eq_true.1 hrem.2 k (List.mem_range.2 hk)
          simpa [Ipc.State.queue] using (Bool.and_eq_true_iff.1 this).2
        · have e : s.ipc.endpointAt k = .cleared := by
            have : s.endpoints.length ≤ k := by
              rw [k1.1.2.2.2.2.2.2.2.2.1]; exact Nat.le_of_not_lt hk
            exact (List.getD_eq_getElem?_getD ..).trans (by
              rw [show s.ipc.endpoints[k]? = none from List.getElem?_eq_none this]; rfl)
          rw [e]
          cases s.ipc.threadCapacity <;> exact List.not_mem_nil
      spaceAt := fun x => by
        rw [h.state]
        exact getD_set _ (by rw [k1.1.2.1]; exact hli) _ _ x
      lentAt := by rw [hled]; rfl
      creatorAt := fun x => by
        unfold BudgetLedger.Composed.creatorAt
        rw [hcr]
        exact getD_set _ (by
          rw [k12.2.2.1.1.2.1]; exact Nat.lt_of_lt_of_eq hlt k11.2.2.2.1.symm) _ _ x
      source := fun x hx => by
        rw [hled]
        refine (congrArg BudgetLedger.Record.source
          (BudgetLedger.recordAt_setRecord_ne _ _ hx)).trans ?_
        rw [BudgetLedger.recordAt_setRecord]
        split
        · next e => rw [e.1]; rfl
        · rfl }

end Krepi.Proofs.Lifecycle.ReapLemmas
