module

public import Krepi.Spec.Creation.FirstCaps
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas

/-!
# Creation: the steps that the occupations share

What the lemmas about `occupyObject`, `occupyPair` and `occupyRoot` have in common:

- the table, the audit counters and the records after an occupation (`take`, `taken`,
  `occupied`, `addUse`, `startRecord`), with the slots, the well-formedness and the
  live references of such a table;
- the steps of a write set as equations: `stage_eq`, `occupy_eq`, `commitWith_eq`;
- `fill`, the charge of capability slots to a process, which is what the filling of an
  entry of its table adds to the kernel state (`after_fill`); fillings of one table
  add up (`fill_add`), and those of two commute (`fill_comm`);
- an occupation keeps the composed layer of the capabilities component well-formed
  and its invariants (`occupies_keeps`), and the table of a process slot that was
  free holds no filled entry (`filledIn_of_free`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.OccupyStepLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Capabilities (Composed)
open Krepi.Proofs.Objects

/-! ## Tables, audit counters and records after an occupation -/

/-- The counts of a pool with one slot moved from free to allocated. -/
def takenCounts (n : Counts) : Counts := { n with free := n.free - 1, allocated := n.allocated + 1 }

/-- The table with `y` in slot `i` of pool `p` and one free slot of the pool more allocated. -/
def take (t : ObjectTable) (p : Pool) (i : Nat) (y : Slot) : ObjectTable :=
  (t.setSlot p i y).setCounts p (takenCounts (t.counts p))

/-- The slot `x` after its occupation for `o`, with the record `r`. -/
def taken (o : Owner) (x : Slot) (r : QuotaRecord) : Slot := ⟨.allocated o, x.generation, r⟩

/-- The audit counters with one more occupied slot of pool `p`. -/
def occupied (a : Audit) (p : Pool) : Audit :=
  a.set p { a.get p with occupied := (a.get p).occupied + 1 }

/-- The record with `n` more in the ordinary usage of item `i`. -/
def addUse (r : QuotaRecord) (i : Item) (n : UInt64) : QuotaRecord :=
  r.set i { r.get i with ordinary := (r.get i).ordinary + n }

/-- The record of a new process: the five limits `l`, the private pages `pages`, and the limit of
capability slots and the page-table pages that an occupation writes. -/
def startRecord (t : ObjectTable) (l : Limits) (pages : UInt64) : QuotaRecord :=
  ⟨{ childProcesses := ⟨l.childProcesses, 0, 0⟩
     endpoints := ⟨l.endpoints, 0, 0⟩
     notifications := ⟨l.notifications, 0, 0⟩
     capabilitySlots := ⟨UInt64.ofNat t.caps.record.capabilitySlots.toNat, 0, 0⟩
     committedPages := ⟨l.committedPages, 0, 0⟩
     loadedPages := ⟨l.loadedPages, pages, 0⟩
     pageTables := ⟨t.caps.tablePool, t.caps.tablePool, 0⟩ }⟩

/-- The record that `occupy` writes in a process slot of `t`. -/
def startOf (t : ObjectTable) : QuotaRecord :=
  QuotaRecord.start (UInt64.ofNat t.caps.record.capabilitySlots.toNat) t.caps.tablePool

/-! ## Facts about `take` -/

/-- The slots of the table after `take`. -/
theorem take_slot? {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot} (hx : t.slot? p i = some x)
    (y : Slot) (q : Pool) (j : Nat) :
    (take t p i y).slot? q j = if q = p ∧ j = i then some y else t.slot? q j := by
  simp [take, slot?_setSlot, hx]

/-- The slots of the table after `setSlot` on a slot that it has. -/
theorem setSlot_slot? {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hx : t.slot? p i = some x) (y : Slot) (q : Pool) (j : Nat) :
    (t.setSlot p i y).slot? q j = if q = p ∧ j = i then some y else t.slot? q j := by
  simp [slot?_setSlot, hx]

/-- `take` commutes with `setSlot` on another slot. -/
theorem take_setSlot_ne (t : ObjectTable) {p q : Pool} {i j : Nat} (y z : Slot)
    (h : p ≠ q ∨ i ≠ j) : (take t p i y).setSlot q j z = take (t.setSlot q j z) p i y := by
  unfold take
  rw [← setSlot_setCounts_comm, setSlot_comm _ _ _ h, counts_setSlot]

/-- `setSlot` on the slot taken replaces what `take` wrote. -/
theorem take_setSlot_self (t : ObjectTable) (p : Pool) (i : Nat) (y z : Slot) :
    (take t p i y).setSlot p i z = take t p i z := by
  unfold take
  rw [← setSlot_setCounts_comm, setSlot_setSlot]

/-- A free slot taken for an owner keeps the table well-formed. -/
theorem take_wellFormed {t : ObjectTable} (ht : t.WellFormed) {p : Pool} {i : Nat} {x : Slot}
    (hp : p ≠ .deviceDirectory) (hx : t.slot? p i = some x) (hf : x.isFree = true) (o : Owner)
    {r : QuotaRecord} (hr : p ≠ .process → r = x.record) :
    (take t p i (taken o x r)).WellFormed := by
  refine wellFormed_setSlot_setCounts ht hp hx (shaped_occupy (wf_shaped ht hx) o r hr) ?_
  rw [tally_set (slot?_eq_some_iff.1 hx).2, ← wf_counts ht p]
  obtain ⟨st, g, rec⟩ := x
  cases st <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired, taken, takenCounts]

/-- A new record in the slot of a live process keeps the table well-formed. -/
theorem setRecord_wellFormed {t : ObjectTable} (ht : t.WellFormed) {c : Nat} {cs : Slot}
    (hs : t.slot? .process c = some cs) (ho : cs.owner?.isSome = true) (r : QuotaRecord) :
    (t.setSlot .process c { cs with record := r }).WellFormed := by
  obtain ⟨hg, hret, -⟩ := wf_shaped ht hs
  exact wellFormed_setSlot (s' := { cs with record := r }) ht (by simp) hs
    ⟨hg, hret, Or.inl ⟨rfl, ho⟩⟩ rfl rfl rfl

/-- A successful choice names its pool, in every table: a pool number that wraps at 2 ^ 64 is below
that of every pool. -/
theorem choose_poolOf? {t : ObjectTable} {p : Pool} {cls : AllocClass} {i : UInt32}
    (h : t.choose (t.number p) cls = .ok i) : t.poolOf? (t.number p) = some p := by
  obtain ⟨q, -, -, hq, -⟩ := choose_ok h
  have hn := List.find?_some hq
  have ho : ∀ a b : Pool, a.offset = b.offset → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have hl : ∀ a : Pool, a.offset < 6 := by intro a; cases a <;> decide
  have hf := UInt64.toNat_lt t.first
  simp only [ObjectTable.number, ObjectTable.numberNat, UInt64.toNat_ofNat', beq_iff_eq] at hn
  have := hl p
  rw [hq, ho q p (by omega)]

/-- The number of a pool that `poolOf?` finds is exact. -/
theorem number_toNat {t : ObjectTable} {p : Pool} (h : t.poolOf? (t.number p) = some p) :
    t.numberNat p = (t.number p).toNat := by
  simpa using List.find?_some h

/-- The reference to an allocated slot at its generation resolves. -/
theorem resolve_slot {t : ObjectTable} {kd : Kind} {p : Pool} (ht : t.poolOf? (t.number p) = some p)
    {i : UInt32} {y : Slot} (hp : kd.pool? = some p) (hy : t.slot? p i.toNat = some y)
    (ho : y.owner?.isSome = true) : t.resolve ⟨t.number p, i, y.generation⟩ kd = .ok y := by
  have hl : y.liveAt y.generation = true := (liveAt_iff _ _).2 ⟨ho, rfl⟩
  simp [ObjectTable.resolve, hp, number_toNat ht, hy, hl]

/-- A live process stays live in a table that keeps the state and the generation of its slot. -/
theorem resolve_kept {t t' : ObjectTable} {r : ObjectRef} {cs y : Slot}
    (h : t.resolve r .process = .ok cs) (hf : t'.first = t.first)
    (hy : t'.slot? .process r.slot.toNat = some y) (hs : y.state = cs.state)
    (hg : y.generation = cs.generation) : t'.resolve r .process = .ok y := by
  obtain ⟨p, hp, hn, -, hl⟩ := resolve_ok h
  simp only [Kind.pool?, Option.some.injEq] at hp
  subst hp
  have hl' : y.liveAt r.generation = true := by
    simpa [Slot.liveAt, Slot.owner?, hs, hg] using hl
  have hn' : t'.numberNat .process = r.pool.toNat := by
    simpa [ObjectTable.numberNat, hf] using hn
  simp [ObjectTable.resolve, Kind.pool?, hn', hy, hl']

/-- The slot of a live process: its place, its owner and its reference. -/
theorem resolve_slot? {t : ObjectTable} {r : ObjectRef} {cs : Slot}
    (h : t.resolve r .process = .ok cs) :
    t.slot? .process r.slot.toNat = some cs ∧ cs.owner?.isSome = true := by
  obtain ⟨p, hp, -, hs, hl⟩ := resolve_ok h
  simp only [Kind.pool?, Option.some.injEq] at hp
  subst hp
  exact ⟨hs, ((liveAt_iff _ _).1 hl).1⟩

/-- A slot that has an owner is not free. -/
theorem not_free_of_owner {s : Slot} (h : s.owner?.isSome = true) : s.isFree = false := by
  cases hf : s.isFree
  · rfl
  · rw [owner?_none_of_isFree hf] at h; cases h

/-- What `choose` gives: a slot of the pool that is free. -/
theorem choose_slot {t : ObjectTable} {p : Pool} {cls : AllocClass} {i : UInt32}
    (h : t.choose (t.number p) cls = .ok i) :
    ∃ x, t.slot? p i.toNat = some x ∧ x.isFree = true := by
  obtain ⟨q, j, x, hq, hx, hf, -, -, rfl⟩ := choose_ok h
  rw [choose_poolOf? h, Option.some.injEq] at hq
  subst hq
  exact ⟨x, hx, hf⟩

/-! ## A process and its thread -/

/-- The table with the free process slot `x` at `p` and the free thread slot `y` at `q` taken for
one owner, the process with the record `r`. -/
def takeTwo (t : ObjectTable) (o : Owner) (p q : Nat) (x y : Slot) (r : QuotaRecord) :
    ObjectTable :=
  take (take t .process p (taken o x r)) .thread q (taken o y y.record)

section Two

variable {t : ObjectTable} {p q : Nat} {x y : Slot}

/-- `take` on a process slot keeps the thread slots. -/
theorem two_vacant (hx : t.slot? .process p = some x) (hy : t.slot? .thread q = some y)
    (z : Slot) : (take t .process p z).slot? .thread q = some y := by
  rw [take_slot? hx, ite_eq_right (by simp)]; exact hy

/-- The slots of a table with a process slot and a thread slot taken. -/
theorem takeTwo_slot? (hx : t.slot? .process p = some x) (hy : t.slot? .thread q = some y)
    (o : Owner) (r : QuotaRecord) (u : Pool) (j : Nat) :
    (takeTwo t o p q x y r).slot? u j =
      if u = .process ∧ j = p then some (taken o x r)
      else if u = .thread ∧ j = q then some (taken o y y.record) else t.slot? u j := by
  rw [takeTwo, take_slot? (two_vacant hx hy _), take_slot? hx]
  by_cases h : u = .process
  · subst h; simp
  · simp [h]

/-- The record of the kernel domain and the counts of that table. -/
theorem takeTwo_frame (t : ObjectTable) (o : Owner) (p q : Nat) (x y : Slot) (r : QuotaRecord) :
    (takeTwo t o p q x y r).kernel = t.kernel ∧ ∀ u, (takeTwo t o p q x y r).counts u =
      if u = .process ∨ u = .thread then takenCounts (t.counts u) else t.counts u := by
  refine ⟨by simp [takeTwo, take], fun u => ?_⟩
  cases u <;> simp [takeTwo, take, counts_setCounts]

/-- Two free slots taken keep the table well-formed. -/
theorem takeTwo_wellFormed (ht : t.WellFormed) (hx : t.slot? .process p = some x)
    (hxf : x.isFree = true) (hy : t.slot? .thread q = some y) (hyf : y.isFree = true) (o : Owner)
    (r : QuotaRecord) : (takeTwo t o p q x y r).WellFormed :=
  take_wellFormed (take_wellFormed ht (by simp) hx hxf o (fun h => absurd rfl h)) (by simp)
    (two_vacant hx hy _) hyf o fun _ => rfl

end Two

/-! ## The steps of a write set as equations -/

/-- The rest of a call after a step that succeeds. -/
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

private theorem stageAll_append {t : ObjectTable} : ∀ (ks : List Key) (ws : WriteSet),
    (ws.keys ++ ks).Nodup → ws.entries.length + ks.length ≤ W →
      ws.stageAll t ks = .ok ⟨ws.entries ++ ks.map fun k => (k, t.item k)⟩
  | [], ws, _, _ => by simp [WriteSet.stageAll]
  | k :: ks, ws, hn, hl => by
    have hk : k ∉ ws.keys := fun h =>
      (List.nodup_append.1 hn).2.2 _ h _ List.mem_cons_self rfl
    simp only [List.length_cons] at hl
    have h₁ : ws.stage t k = .ok ⟨ws.entries ++ [(k, t.item k)]⟩ := by
      unfold WriteSet.stage
      rw [ite_eq_right (by simpa using hk), ite_eq_right (by omega)]
    rw [WriteSet.stageAll, h₁, ok_bind,
      stageAll_append ks _ (by simpa [WriteSet.keys] using hn) (by simp; omega)]
    simp

/-- Distinct keys that fit the buffer are staged with their items. -/
theorem stage_eq (t : ObjectTable) {ks : List Key} (hn : ks.Nodup) (hl : ks.length ≤ W) :
    WriteSet.empty.stageAll t ks = .ok ⟨ks.map fun k => (k, t.item k)⟩ := by
  rw [stageAll_append ks _ (by simpa [WriteSet.keys, WriteSet.empty] using hn)
    (by simpa [WriteSet.empty] using hl)]
  rfl

/-- `occupy` of a free slot whose copies the buffer holds. -/
theorem occupy_eq {t : ObjectTable} {ws : WriteSet} {p : Pool}
    (ht : t.poolOf? (t.number p) = some p) {i : UInt32} {x : Slot} {n : Counts} (o : Owner)
    (hx : t.slot? p i.toNat = some x) (hf : x.isFree = true)
    (hs : ws.find? (.slot p i.toNat) = some (.slot x))
    (hc : ws.find? (.counts p) = some (.counts n)) :
    t.occupy ws (t.number p) i o =
      .ok ((ws.update (.slot p i.toNat)
          (.slot (taken o x (if p = .process then startOf t else x.record)))).update (.counts p)
            (.counts (takenCounts n)), ⟨t.number p, i, x.generation⟩) := by
  have hi := (slot?_eq_some_iff.1 hx).1
  simp only [ObjectTable.occupy, ht, ws_slot?_eq_some.2 hs,
    ws_counts?_eq_some.2 hc]
  simp [ObjectTable.occupyCopy, hi, hf, taken, takenCounts, startOf, ok_bind, pure, Except.pure]

/-- `commit` of an explicit list of copies. -/
theorem commitWith_eq (k : Kernel) (ws : WriteSet) : k.commitWith ws false =
    .ok { k with
      table := ws.entries.foldl (fun t e => t.writeBack e.1 e.2) k.table
      audit := ws.entries.foldl (fun a e => a.count k.table e.1 e.2) k.audit } := rfl

/-- The commit of a free slot taken counts one occupation. -/
theorem count_taken {a : Audit} {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hx : t.slot? p i = some x) (hf : x.isFree = true) (o : Owner) (r : QuotaRecord) :
    a.count t (.slot p i) (.slot (taken o x r)) = occupied a p := by
  have : (taken o x r).owner?.isSome = true := rfl
  simp [Audit.count, hx, hf, this, occupied]

/-- The commit of a slot that keeps its owner counts nothing. -/
theorem count_kept {a : Audit} {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hx : t.slot? p i = some x) (ho : x.owner?.isSome = true) (r : QuotaRecord) :
    a.count t (.slot p i) (.slot { x with record := r }) = a := by
  have : ({ x with record := r } : Slot).owner?.isNone = false := by
    show x.owner?.isNone = false
    simpa using ho
  simp [Audit.count, hx, not_free_of_owner ho, this]

/-- The record of `taken`. -/
theorem taken_record (o : Owner) (x : Slot) (r : QuotaRecord) : (taken o x r).record = r := rfl

/-- `taken` with another record. -/
theorem taken_setRecord (o : Owner) (x : Slot) (r r' : QuotaRecord) :
    { taken o x r with record := r' } = taken o x r' := rfl

/-! ## Quota records -/

/-- `check` succeeds when the ordinary usage and `n` are within the limit. -/
theorem check_iff {r : QuotaRecord} {i : Item} {n : UInt64} :
    r.check i n = .ok () ↔
      (r.get i).ordinary.toNat + n.toNat ≤ (r.get i).limit.toNat := by
  simp only [QuotaRecord.check]
  split <;> simp_all

/-- An ordinary charge succeeds when `check` does, and adds to the ordinary usage. -/
theorem charge_iff {r r' : QuotaRecord} {i : Item} {n : UInt64} :
    r.charge i n .ordinary = .ok r' ↔ r.check i n = .ok () ∧ r' = addUse r i n := by
  rw [check_iff]; exact charge_ordinary_ok

/-- The record with the limit of a split item set to that of `s`. -/
def raiseTo (s : Limits) (r : QuotaRecord) (i : SplitItem) : QuotaRecord :=
  r.set i.item { r.get i.item with limit := s.get i }

/-- A record at its start has limit 0 for each split item. -/
theorem startOf_limit (t : ObjectTable) (i : SplitItem) : ((startOf t).get i.item).limit = 0 := by
  cases i <;> rfl

/-- The record that `occupy` writes, with the limits `l` and then the private pages. -/
theorem startRecord_eq (t : ObjectTable) (l : Limits) (pages : UInt64) :
    addUse (SplitItem.all.foldl (raiseTo l) (startOf t)) .loadedPages pages =
      startRecord t l pages := by
  show startRecord t l (0 + pages) = _
  rw [UInt64.zero_add]

/-- The private pages fit such a record when they are within its limit. -/
theorem pages_iff {t : ObjectTable} {l : Limits} {pages : UInt64} :
    (SplitItem.all.foldl (raiseTo l) (startOf t)).check .loadedPages pages = .ok () ↔
      pages.toNat ≤ l.loadedPages.toNat := by
  rw [check_iff]
  show (0 : UInt64).toNat + pages.toNat ≤ l.loadedPages.toNat ↔ _
  rw [UInt64.toNat_zero, Nat.zero_add]

/-! ## The charges of capability slots -/

/-- Two additions to the usage of one item add up. -/
theorem addUse_addUse (r : QuotaRecord) (i : Item) (m n : UInt64) :
    addUse r i (m + n) = addUse (addUse r i m) i n := by
  cases i <;> exact congrArg (fun a => r.set _ ⟨_, a, _⟩) (UInt64.add_assoc _ _ _).symm

/-- The state with `n` capability slots more in the ordinary usage of the record of process slot
`p` and in its abstract count: what the filling of `n` entries of its table adds to it. -/
def fill (k : Kernel) (p : Nat) (n : UInt64) : Kernel :=
  match k.table.slot? .process p with
  | some sl =>
    ({ k with
        table := k.table.setSlot .process p
          { sl with record := addUse sl.record .capabilitySlots n } } : Kernel).changeHeld p
      (·.add .capabilitySlots n.toNat)
  | none => k

/-- The record of process slot `p` has room for `n` capability slots more. -/
def HasRoom (k : Kernel) (p : Nat) (n : UInt64) : Prop :=
  ∀ sl, k.table.slot? .process p = some sl → sl.record.check .capabilitySlots n = .ok ()

/-- The abstract counts with those of slot `i` changed by `f`, as `Kernel.changeHeld` writes
them. -/
def heldSet (l : List Held) (i : Nat) (f : Held → Held) : List Held :=
  l.set i (f (l.getD i Held.zero))

/-- The abstract counts after `changeHeld`. -/
theorem held_changeHeld (k : Kernel) (i : Nat) (f : Held → Held) :
    (k.changeHeld i f).held = heldSet k.held i f := rfl

/-- Two changes of the counts of one slot are one change. -/
theorem heldSet_same (l : List Held) (i : Nat) (f g : Held → Held) :
    heldSet (heldSet l i f) i g = heldSet l i fun h => g (f h) := by
  unfold heldSet
  by_cases hi : i < l.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp only [List.set_eq_of_length_le (Nat.le_of_not_lt hi)]

/-- Changes of the counts of two slots commute. -/
theorem heldSet_comm (l : List Held) {i j : Nat} (f g : Held → Held) (h : i ≠ j) :
    heldSet (heldSet l i f) j g = heldSet (heldSet l j g) i f := by
  simp only [heldSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne h,
    List.getElem?_set_ne (Ne.symm h)]
  exact List.set_comm _ _ h

/-- `fill` on a slot that the pool does not have changes nothing. -/
theorem fill_of_none {k : Kernel} {p : Nat} (h : k.table.slot? .process p = none) (n : UInt64) :
    fill k p n = k := by
  simp only [fill, h]

/-- The table after `fill`. -/
theorem fill_table {k : Kernel} {p : Nat} {sl : Slot} (h : k.table.slot? .process p = some sl)
    (n : UInt64) : (fill k p n).table = k.table.setSlot .process p
      { sl with record := addUse sl.record .capabilitySlots n } := by
  simp only [fill, h, changeHeld_table]

/-- The abstract counts after `fill`. -/
theorem fill_held {k : Kernel} {p : Nat} {sl : Slot} (h : k.table.slot? .process p = some sl)
    (n : UInt64) : (fill k p n).held = heldSet k.held p (·.add .capabilitySlots n.toNat) := by
  simp only [fill, h, held_changeHeld]

/-- `fill` keeps the audit counters, whether the root has booted, and its starting limits. -/
theorem fill_rest (k : Kernel) (p : Nat) (n : UInt64) :
    (fill k p n).audit = k.audit ∧ (fill k p n).booted = k.booted ∧
      (fill k p n).rootStart = k.rootStart := by
  unfold fill
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- Two kernel states with equal fields are equal. -/
theorem kernel_ext {k k' : Kernel} (ht : k.table = k'.table) (hh : k.held = k'.held)
    (hr : k.audit = k'.audit ∧ k.booted = k'.booted ∧ k.rootStart = k'.rootStart) : k = k' := by
  cases k; cases k'; simp_all

/-- A change of the private pages keeps the abstract counts of capability slots. -/
theorem changeHeld_slots (k : Kernel) (i n j : Nat) :
    ((k.changeHeld i (·.add .loadedPages n)).heldAt j).capabilitySlots =
      (k.heldAt j).capabilitySlots := by
  rw [heldAt_changeHeld]
  split
  · rename_i h; rw [h.1]; rfl
  · rfl

/-- The slots of the table after `fill`. -/
theorem fill_slot? (k : Kernel) (p : Nat) (n : UInt64) (q : Pool) (j : Nat) :
    (fill k p n).table.slot? q j = if q = .process ∧ j = p then (k.table.slot? q j).map fun sl =>
      { sl with record := addUse sl.record .capabilitySlots n } else k.table.slot? q j := by
  cases h : k.table.slot? .process p with
  | none =>
    rw [fill_of_none h]
    split
    · rename_i hq; rw [hq.1, hq.2, h]; rfl
    · rfl
  | some sl =>
    rw [fill_table h, setSlot_slot? h]
    split
    · rename_i hq; rw [hq.1, hq.2, h]; rfl
    · rfl

/-- Room for `m` slots and then for `n` slots is room for `m + n`, and two fillings of one table
are one. -/
theorem fill_add {k : Kernel} {p : Nat} {m n : UInt64} (hm : HasRoom k p m)
    (hn : HasRoom (fill k p m) p n) :
    fill (fill k p m) p n = fill k p (m + n) ∧ HasRoom k p (m + n) := by
  cases h : k.table.slot? .process p with
  | none =>
    rw [fill_of_none h, fill_of_none h, fill_of_none h]
    exact ⟨rfl, fun sl hs => by rw [h] at hs; cases hs⟩
  | some sl =>
    have h' : (fill k p m).table.slot? .process p =
        some { sl with record := addUse sl.record .capabilitySlots m } := by
      rw [fill_slot?, ite_eq_left ⟨rfl, rfl⟩, h]; rfl
    have hm := check_iff.1 (hm _ h)
    have hn := check_iff.1 (hn _ h')
    have hlt := (sl.record.get .capabilitySlots).limit.toNat_lt
    change ((sl.record.get .capabilitySlots).ordinary + m).toNat + n.toNat ≤
      (sl.record.get .capabilitySlots).limit.toNat at hn
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hn
    have e : (m + n).toNat = m.toNat + n.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    refine ⟨kernel_ext ?_ ?_ (by simp only [fill_rest, and_self]), fun s hs => ?_⟩
    · rw [fill_table h', fill_table h, fill_table h, setSlot_setSlot, addUse_addUse]
    · rw [fill_held h', fill_held h, fill_held h, heldSet_same, e]
      simp only [Held.add, Nat.add_assoc]
    · rw [h] at hs; cases hs
      rw [check_iff, e]; omega

/-- Fillings of two tables commute. -/
theorem fill_comm (k : Kernel) {p q : Nat} (m n : UInt64) (h : p ≠ q) :
    fill (fill k p m) q n = fill (fill k q n) p m := by
  have hq := fill_slot? k p m .process q
  rw [ite_eq_right (fun e => h e.2.symm)] at hq
  have hp := fill_slot? k q n .process p
  rw [ite_eq_right (fun e => h e.2)] at hp
  cases h₁ : k.table.slot? .process p with
  | none => rw [fill_of_none h₁, fill_of_none (hp.trans h₁)]
  | some x =>
    cases h₂ : k.table.slot? .process q with
    | none => rw [fill_of_none (hq.trans h₂), fill_of_none h₂]
    | some y =>
      refine kernel_ext ?_ ?_ (by simp only [fill_rest, and_self])
      · rw [fill_table (hq.trans h₂), fill_table (hp.trans h₁), fill_table h₁, fill_table h₂,
          setSlot_comm _ _ _ (Or.inr h)]
      · rw [fill_held (hq.trans h₂), fill_held (hp.trans h₁), fill_held h₁, fill_held h₂,
          heldSet_comm _ _ _ h]

/-- A filling of another table leaves the room of a process as it is. -/
theorem hasRoom_fill_ne {k : Kernel} {p q : Nat} {m n : UInt64} (h : q ≠ p) :
    HasRoom (fill k p m) q n ↔ HasRoom k q n := by
  have hq := fill_slot? k p m .process q
  rw [ite_eq_right (fun e => h e.2)] at hq
  simp only [HasRoom, hq]

/-- The kernel state after a transaction whose last step filled one entry of the table of process
slot `p`: that before the step with the slot charged. `Composed.after` changes only the records
and the abstract counts here. -/
theorem after_fill {c : Composed} {s s' : Krepi.Spec.Capabilities.State} {p : Nat}
    (hc : c.HeldCovers) (hp : p < c.tables.length)
    (ho : ∃ sl r, s.objects.slot? .process p = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r ∧
        s'.objects = s.objects.setSlot .process p { sl with record := r })
    (hf : ∀ q, s'.filledIn q = s.filledIn q + if q = p then 1 else 0) :
    HasRoom (c.after s).kernel p 1 ∧ (c.after s').kernel = fill (c.after s).kernel p 1 := by
  obtain ⟨sl, r, hs, hr, ho⟩ := ho
  obtain ⟨hroom, rfl⟩ := charge_iff.1 hr
  have hs' : (c.after s).kernel.table.slot? .process p = some sl := hs
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hs'] at hx; cases hx; exact hroom
  have hpat : ∀ q, Krepi.Proofs.Capabilities.CapReachableLemmas.pat s'.objects q =
      Krepi.Proofs.Capabilities.CapReachableLemmas.pat s.objects q := fun q => by
    rw [ho]
    exact Krepi.Proofs.Capabilities.CapReachableLemmas.pat_setSlot
      (y := { sl with record := addUse sl.record .capabilitySlots 1 }) hs rfl q
  rw [← Krepi.Proofs.Capabilities.CapReachableLemmas.after_step (t := s) (P := p)
    (f := (·.add .capabilitySlots 1))
    (Krepi.Proofs.Capabilities.CapReachableLemmas.rel_congr hpat)
    (fun q hq => by rw [hf q, ite_eq_right hq, Nat.add_zero]) (fun hl => ?_)]
  · refine kernel_ext ?_ ?_ (by simp only [fill_rest]; exact ⟨rfl, rfl, rfl⟩)
    · rw [fill_table hs', changeHeld_table]; exact ho
    · rw [fill_held hs', held_changeHeld]; rfl
  · have h₁ := hf p
    rw [ite_eq_left rfl] at h₁
    have h₂ : c.state.filledIn p ≤ c.kernel.held[p].capabilitySlots := by
      have := hc p hp
      rwa [Kernel.heldAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at this
    simp only [Krepi.Proofs.Capabilities.CapReachableLemmas.bump, Held.add]
    congr 1; omega

/-! ## The composed layer of the capabilities component -/

/-- The table `t'` after an occupation of slots of `t`: a slot is kept, or it holds an allocated
slot at its generation, which was free or has a new record of the same capability slots. -/
def Occupies (t t' : ObjectTable) : Prop :=
  t'.caps = t.caps ∧ t'.first = t.first ∧ ∀ q i, t'.slot? q i = t.slot? q i ∨
    ∃ x y, t.slot? q i = some x ∧ t'.slot? q i = some y ∧ y.owner?.isSome = true ∧
      y.generation = x.generation ∧ (x.isFree = true ∨
        y.state = x.state ∧ y.record.get .capabilitySlots = x.record.get .capabilitySlots)

/-- An occupation keeps the capacities. -/
theorem Occupies.capacity {t t' : ObjectTable} (h : Occupies t t') (q : Pool) :
    t'.capacity q = t.capacity q := by
  unfold ObjectTable.capacity; rw [h.1]

/-- An occupation keeps the pool numbers. -/
theorem Occupies.number {t t' : ObjectTable} (h : Occupies t t') (q : Pool) :
    t'.number q = t.number q := by
  unfold ObjectTable.number ObjectTable.numberNat; rw [h.2.1]

/-- An occupation keeps the pool that a number names. -/
theorem Occupies.poolOf? {t t' : ObjectTable} (h : Occupies t t') {p : Pool}
    (hp : t.poolOf? (t.number p) = some p) : t'.poolOf? (t'.number p) = some p := by
  rw [h.number]
  simpa only [ObjectTable.poolOf?, ObjectTable.numberNat, h.2.1] using hp

/-- Two occupations one after the other are one. -/
theorem Occupies.trans {t t' t'' : ObjectTable} (h : Occupies t t') (h' : Occupies t' t'') :
    Occupies t t'' := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun q i => ?_⟩
  rcases h'.2.2 q i with e' | ⟨y, z, hy, hz, hoz, hgz, hsz⟩
  · rw [e']; exact h.2.2 q i
  rcases h.2.2 q i with e | ⟨x, y', hx, hy', hoy, hgy, hsy⟩
  · exact Or.inr ⟨y, z, e ▸ hy, hz, hoz, hgz, hsz⟩
  · rw [hy, Option.some.injEq] at hy'
    subst hy'
    rcases hsz with hf | ⟨hs, hr⟩
    · rw [not_free_of_owner hoy] at hf; cases hf
    · exact Or.inr ⟨x, z, hx, hz, hoz, hgz.trans hgy,
        hsy.imp id fun h => ⟨hs.trans h.1, hr.trans h.2⟩⟩

/-- `take` on a free slot is an occupation. -/
theorem occupies_take {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hx : t.slot? p i = some x) (hf : x.isFree = true) (o : Owner) (r : QuotaRecord) :
    Occupies t (take t p i (taken o x r)) := by
  refine ⟨by simp [take], by simp [take], fun q j => ?_⟩
  rw [take_slot? hx]
  split
  · rename_i h; rw [h.1, h.2]
    exact Or.inr ⟨x, _, hx, rfl, rfl, rfl, Or.inl hf⟩
  · exact Or.inl rfl

/-- A new record of an allocated process slot is an occupation when it keeps the capability slots.
-/
theorem occupies_setRecord {t : ObjectTable} {c : Nat} {cs : Slot} {r : QuotaRecord}
    (hs : t.slot? .process c = some cs) (ho : cs.owner?.isSome = true)
    (hr : r.get .capabilitySlots = cs.record.get .capabilitySlots) :
    Occupies t (t.setSlot .process c { cs with record := r }) := by
  refine ⟨by simp, by simp, fun q j => ?_⟩
  rw [setSlot_slot? hs]
  split
  · rename_i h; rw [h.1, h.2]
    exact Or.inr ⟨cs, _, hs, rfl, ho, rfl, Or.inr ⟨rfl, hr⟩⟩
  · exact Or.inl rfl

/-- `takeTwo` on two free slots is an occupation. -/
theorem occupies_takeTwo {t : ObjectTable} {p q : Nat} {x y : Slot}
    (hx : t.slot? .process p = some x) (hxf : x.isFree = true) (hy : t.slot? .thread q = some y)
    (hyf : y.isFree = true) (o : Owner) (r : QuotaRecord) : Occupies t (takeTwo t o p q x y r) :=
  (occupies_take hx hxf o r).trans (occupies_take (two_vacant hx hy _) hyf o _)

section Composed

open Krepi.Proofs.Capabilities.ComposedKernelLemmas

/-- The table of a process slot that is free holds no filled entry. -/
theorem filledIn_of_free {c : Composed} (hh : c.Holds) {p : Nat} {x : Slot}
    (hx : c.kernel.table.slot? .process p = some x) (hf : x.isFree = true) :
    c.state.filledIn p = 0 := by
  refine filledIn_zero fun cl hcl hp => ?_
  cases hfl : cl.entry.filled
  · rfl
  obtain ⟨y, hy, -, hl⟩ := epochOk_iff.1 (hh.1.1 cl hcl)
  rw [hp] at hy
  change c.kernel.table.slot? .process p = some y at hy
  rw [hx, Option.some.injEq] at hy
  subst hy
  have := ((liveAt_iff _ _).1 (hl hfl)).1
  rw [owner?_none_of_isFree hf] at this; cases this

/-- An occupation keeps the composed layer of the capabilities component well-formed and its
invariants: the counts of the occupied slots are 0 already, since no entry names an object of a
free slot. -/
theorem occupies_keeps {c : Composed} {k' : Kernel} (hw : c.WellFormed) (hh : c.Holds)
    (ho : Occupies c.kernel.table k'.table) (hl : k'.held.length = c.kernel.held.length)
    (hc : ∀ p, (k'.heldAt p).capabilitySlots = (c.kernel.heldAt p).capabilitySlots) :
    ({ c with kernel := k' } : Composed).WellFormed ∧
      ({ c with kernel := k' } : Composed).Holds := by
  have hk : KStep c.kernel k' := by
    refine ⟨⟨ho.1, ho.2.1, fun q i => ?_⟩, hl, fun p => Nat.le_of_eq (hc p).symm⟩
    rcases ho.2.2 q i with e | ⟨x, y, hx, hy, -, hg, hs⟩
    · rw [e]
      cases h : c.kernel.table.slot? q i with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some x => exact Or.inr ⟨x, x, rfl, rfl, slotRel_refl q x⟩
    · refine Or.inr ⟨x, y, hx, hy, ?_⟩
      rcases hs with hf | ⟨hs, hr⟩
      · exact Or.inr (Or.inl ⟨hf, by rw [hg]; exact Nat.le_refl _⟩)
      · exact Or.inl ⟨hs, hg, by unfold capUse; rw [hr]; exact Nat.le_refl _⟩
  have e : Krepi.Spec.Capabilities.State.clearReleased ⟨k'.table, c.tables, c.counts⟩ =
      c.counts := by
    refine perPool_ext fun q => ?_
    rw [clearReleased_get]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_mapIdx]
    change i < (c.state.counts.get q).length at h₂
    split
    · rfl
    · rename_i hn
      have hz : c.state.countAt q i = 0 := by
        rw [hh.1.2.2.2.2.2.2.2.1 q (mem_pool_all q) i
          (by rw [← hw.1.2.2.2.1 q (mem_pool_all q)]; exact h₂)]
        refine holders_zero fun x hx => ?_
        change c.kernel.table.slot? q i = some x at hx
        change ¬ ((k'.table.slot? q i).bind (·.owner?)).isSome = true at hn
        rcases ho.2.2 q i with e | ⟨x', y, -, hy, hoy, -⟩
        · rw [e, hx] at hn
          simpa using hn
        · rw [hy] at hn; exact absurd hoy hn
      rw [Krepi.Spec.Capabilities.State.countAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h₂] at hz
      exact hz.symm
  have h := kstep_keeps hw hh hk
  rwa [e] at h

end Composed

end Krepi.Proofs.Creation.OccupyStepLemmas
