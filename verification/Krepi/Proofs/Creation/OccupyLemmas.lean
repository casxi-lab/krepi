module

public import Krepi.Proofs.Creation.OccupyStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas

/-!
# Creation: lemmas about the occupations of a creation

The occupation of the slot of a new object (`occupyObject`) and of the pair of a
child process and its thread (`occupyPair`), as equations. From the facts that the
checks of an entry fix (`ObjectFacts`, `PairFacts`) each call gives an explicit
state (`occupyObject_eq`, `occupyPair_eq`), and a call that succeeds gives those
facts and that state (`occupyObject_ok`, `occupyPair_ok`). For these states:

- the slots, the counts and the record of the kernel domain (`object_slot?`,
  `object_frame`, `pair_slot?`, `pair_frame`), the capacities and pool numbers
  (`object_occupies`, `pair_occupies`), the well-formedness of the state, and the
  live references (`object_live`, `pair_live`);
- the composed layer of the capabilities component keeps its structure and its
  invariants with them (`occupyObject_keeps`, `occupyPair_keeps`);
- the steps `create` and `spawn` of the objects component give the same state with
  the capability slots charged (`create_of_occupy`, `spawn_of_occupy`).

The write set of a call is evaluated on the explicit list of its keys and copies.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.OccupyLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Creation.FirstCaps (occupyObject occupyPair)
open Krepi.Spec.Capabilities (Composed)
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.OccupyStepLemmas

attribute [local simp] WriteSet.withRecord WriteSet.record? WriteSet.setRecord WriteSet.find?
  WriteSet.update ObjectTable.item commitWith_eq ObjectTable.writeBack Except.map ok_bind
  counts_setCounts take taken_record taken_setRecord

/-! ## The occupation of an object -/

/-- What the checks of a creation of an object give: the slot `cs` of the live caller, the slot
number `i` that `choose` gives and its free slot `x` (`choose_slot`), and room for one object
more. -/
structure ObjectFacts (k : Kernel) (caller : ObjectRef) (kind : SimpleKind) (cs x : Slot)
    (i : UInt32) : Prop where
  live : k.table.resolve caller .process = .ok cs
  choice : k.table.choose (k.table.number kind.pool) .ordinary = .ok i
  vacant : k.table.slot? kind.pool i.toNat = some x
  free : x.isFree = true
  quota : cs.record.check kind.item 1 = .ok ()

/-- The table after the occupation of slot `i` of `pool` for `caller`, whose record is `r`. -/
def objectTable (t : ObjectTable) (caller : ObjectRef) (pool : Pool) (i : Nat) (cs x : Slot)
    (r : QuotaRecord) : ObjectTable :=
  take (t.setSlot .process caller.slot.toNat { cs with record := r }) pool i
    (taken (.process caller) x x.record)

/-- The state after `occupyObject`. -/
def objectState (k : Kernel) (caller : ObjectRef) (kind : SimpleKind) (cs x : Slot) (i : Nat) :
    Kernel :=
  { k with
    table := objectTable k.table caller kind.pool i cs x (addUse cs.record kind.item 1)
    audit := occupied k.audit kind.pool }

/-- A simple object is not in the pool of processes. -/
theorem pool_ne_process (kind : SimpleKind) : kind.pool ≠ .process := by cases kind <;> decide

section Object

variable {k k' : Kernel} {caller r : ObjectRef} {kind : SimpleKind} {cs x : Slot} {i : UInt32}

private theorem object_keys :
    [Key.slot .process caller.slot.toNat, .slot kind.pool i.toNat, .counts kind.pool].Nodup := by
  simp [Ne.symm (pool_ne_process kind)]

private theorem occupyObject_run (ht : k.table.WellFormed)
    (hl : k.table.resolve caller .process = .ok cs)
    (hi : k.table.choose (k.table.number kind.pool) .ordinary = .ok i)
    (hx : k.table.slot? kind.pool i.toNat = some x) (hf : x.isFree = true) :
    occupyObject k caller kind = (cs.record.charge kind.item 1 .ordinary).map fun r =>
      ({ k with
          table := objectTable k.table caller kind.pool i.toNat cs x r
          audit := occupied k.audit kind.pool },
        ⟨k.table.number kind.pool, i, x.generation⟩) := by
  have hP := pool_ne_process kind
  obtain ⟨hs, ho⟩ := resolve_slot? hl
  simp only [occupyObject, hl, hi, ok_bind, stage_eq k.table object_keys (by simp [W])]
  rw [occupy_eq ht (n := k.table.counts kind.pool) _ hx hf (by simp [hx, Ne.symm hP]) (by simp)]
  cases h : cs.record.charge kind.item 1 .ordinary with
  | error e => simp [h, hs, hx, hP, Ne.symm hP]; rfl
  | ok r =>
    simp [h, hs, hx, hP, Ne.symm hP, objectTable, count_kept hs ho, count_taken hx hf]
    rfl

/-- `occupyObject` after the checks gives `objectState` and the reference of the slot. -/
theorem occupyObject_eq (ht : k.table.WellFormed) (h : ObjectFacts k caller kind cs x i) :
    occupyObject k caller kind = .ok (objectState k caller kind cs x i.toNat,
      ⟨k.table.number kind.pool, i, x.generation⟩) := by
  rw [occupyObject_run ht h.live h.choice h.vacant h.free, charge_iff.2 ⟨h.quota, rfl⟩]
  rfl

/-- A successful `occupyObject` had the facts of its checks and gives `objectState`. -/
theorem occupyObject_ok (ht : k.table.WellFormed) (h : occupyObject k caller kind = .ok (k', r)) :
    ∃ cs x i, ObjectFacts k caller kind cs x i ∧ k' = objectState k caller kind cs x i.toNat ∧
      r = ⟨k.table.number kind.pool, i, x.generation⟩ := by
  have h₀ := h
  simp only [occupyObject] at h₀
  rw [except_bind_ok] at h₀; obtain ⟨cs, hl, h₀⟩ := h₀
  rw [except_bind_ok] at h₀; obtain ⟨i, hi, -⟩ := h₀
  obtain ⟨x, hx, hf⟩ := choose_slot ht hi
  rw [occupyObject_run ht hl hi hx hf] at h
  cases hc : cs.record.charge kind.item 1 .ordinary with
  | error e => rw [hc] at h; cases h
  | ok r' =>
    obtain ⟨hq, rfl⟩ := charge_iff.1 hc
    rw [hc] at h
    cases h
    exact ⟨cs, x, i, ⟨hl, hi, hx, hf, hq⟩, rfl, rfl⟩

private theorem object_vacant (h : ObjectFacts k caller kind cs x i) (r : QuotaRecord) :
    (k.table.setSlot .process caller.slot.toNat { cs with record := r }).slot? kind.pool i.toNat =
      some x := by
  rw [slot?_setSlot_ne _ (Or.inl (pool_ne_process kind))]; exact h.vacant

/-- The slots of the table after `occupyObject`: that of the object, that of the caller with its
new record, and the others as they were. -/
theorem object_slot? (h : ObjectFacts k caller kind cs x i) (q : Pool) (j : Nat) :
    (objectState k caller kind cs x i.toNat).table.slot? q j =
      if q = kind.pool ∧ j = i.toNat then some (taken (.process caller) x x.record)
      else if q = .process ∧ j = caller.slot.toNat then
        some { cs with record := addUse cs.record kind.item 1 }
      else k.table.slot? q j := by
  show (objectTable _ _ _ _ _ _ _).slot? q j = _
  rw [objectTable, take_slot? (object_vacant h _), setSlot_slot? (resolve_slot? h.live).1]

/-- The table after `occupyObject` is that of an occupation: its capacities and pool numbers are
kept (`Occupies`). -/
theorem object_occupies (h : ObjectFacts k caller kind cs x i) :
    Occupies k.table (objectState k caller kind cs x i.toNat).table :=
  (occupies_setRecord (resolve_slot? h.live).1 (resolve_slot? h.live).2
    (by cases kind <;> rfl)).trans (occupies_take (object_vacant h _) h.free _ _)

/-- The record of the kernel domain and the counts of the table after `occupyObject`. -/
theorem object_frame (k : Kernel) (caller : ObjectRef) (kind : SimpleKind) (cs x : Slot)
    (i : Nat) : (objectState k caller kind cs x i).table.kernel = k.table.kernel ∧
      ∀ q, (objectState k caller kind cs x i).table.counts q =
        if q = kind.pool then takenCounts (k.table.counts q) else k.table.counts q := by
  refine ⟨by simp [objectState, objectTable], fun q => ?_⟩
  simp only [objectState, objectTable, take, counts_setCounts, counts_setSlot]
  split
  · rename_i h; rw [h]
  · rfl

/-- The state after `occupyObject` is well-formed. -/
theorem object_wellFormed (hk : k.WellFormed) (h : ObjectFacts k caller kind cs x i) :
    (objectState k caller kind cs x i.toNat).WellFormed :=
  ⟨take_wellFormed (setRecord_wellFormed hk.1 (resolve_slot? h.live).1 (resolve_slot? h.live).2 _)
    (by cases kind <;> decide) (object_vacant h _) h.free _ fun _ => rfl,
    hk.2.1.trans ((object_occupies h).capacity .process).symm, hk.2.2⟩

/-- After `occupyObject` the caller and the new object are live. -/
theorem object_live (hk : k.WellFormed) (h : ObjectFacts k caller kind cs x i) :
    (objectState k caller kind cs x i.toNat).table.resolve caller .process =
        .ok { cs with record := addUse cs.record kind.item 1 } ∧
      (objectState k caller kind cs x i.toNat).table.resolve
        ⟨k.table.number kind.pool, i, x.generation⟩ kind.kind =
          .ok (taken (.process caller) x x.record) := by
  constructor
  · refine resolve_kept h.live (object_occupies h).2.1 ?_ rfl rfl
    rw [object_slot? h, ite_eq_right (fun e => pool_ne_process kind e.1.symm),
      ite_eq_left ⟨rfl, rfl⟩]
  · rw [← (object_occupies h).number]
    exact resolve_slot (y := taken (.process caller) x x.record) (object_wellFormed hk h).1
      (by cases kind <;> rfl) (by rw [object_slot? h, ite_eq_left ⟨rfl, rfl⟩]) rfl

/-- `create` in the ordinary class gives the state of `occupyObject` with one capability slot of
the caller charged. -/
theorem create_of_occupy (ht : k.table.WellFormed) (h : occupyObject k caller kind = .ok (k', r))
    (hr : HasRoom k' caller.slot.toNat 1) :
    k.create caller kind .ordinary false = .ok (fill k' caller.slot.toNat 1) := by
  obtain ⟨cs, x, i, hF, rfl, -⟩ := occupyObject_ok ht h
  have hP := pool_ne_process kind
  obtain ⟨hs, ho⟩ := resolve_slot? hF.live
  have hs' := object_slot? hF .process caller.slot.toNat
  rw [ite_eq_right (fun e => hP e.1.symm), ite_eq_left ⟨rfl, rfl⟩] at hs'
  have h₁ := check_iff.1 (hr _ hs')
  have h₂ : cs.record.check .capabilitySlots 1 = .ok () := by
    rw [check_iff]; cases kind <;> exact h₁
  have e : k.create caller kind .ordinary false = .ok (Kernel.changeHeld { k with
      table := objectTable k.table caller kind.pool i.toNat cs x
        (addUse (addUse cs.record kind.item 1) .capabilitySlots 1)
      audit := occupied k.audit kind.pool } caller.slot.toNat (·.add .capabilitySlots 1)) := by
    simp only [Kernel.create, hF.live, hF.choice, ok_bind, ite_true, hF.quota, h₂,
      stage_eq k.table object_keys (by simp [W])]
    rw [occupy_eq ht (n := k.table.counts kind.pool) _ hF.vacant hF.free
      (by simp [hF.vacant, Ne.symm hP]) (by simp)]
    simp [charge_iff.2 ⟨hF.quota, rfl⟩, charge_iff.2 ⟨check_iff.2 h₁, rfl⟩, hs, hF.vacant, hP,
      Ne.symm hP, objectTable, count_kept hs ho, count_taken hF.vacant hF.free]
    rfl
  rw [e]
  refine congrArg Except.ok (kernel_ext ?_ ?_ ?_)
  · rw [fill_table hs']
    show objectTable _ _ _ _ _ _ _ = (objectTable _ _ _ _ _ _ _).setSlot _ _ _
    rw [objectTable, objectTable, take_setSlot_ne _ _ _ (Or.inl hP), setSlot_setSlot]
  · rw [fill_held hs', held_changeHeld]; rfl
  · simp only [fill_rest]; exact ⟨rfl, rfl, rfl⟩

end Object

/-- The composed layer of the capabilities component stays well-formed and keeps its invariants
after `occupyObject`. -/
theorem occupyObject_keeps {c : Composed} {caller r : ObjectRef} {kind : SimpleKind} {k' : Kernel}
    (hk : c.kernel.table.WellFormed) (hw : c.WellFormed) (hh : c.Holds)
    (h : occupyObject c.kernel caller kind = .ok (k', r)) :
    ({ c with kernel := k' } : Composed).WellFormed ∧
      ({ c with kernel := k' } : Composed).Holds := by
  obtain ⟨cs, x, i, hF, rfl, -⟩ := occupyObject_ok hk h
  exact occupies_keeps hw hh (object_occupies hF) rfl fun _ => rfl

/-! ## The records of a commit -/

/-- The record of a creator after a commit: the five limits lowered by the shares and one more
child process. -/
def creatorRecord (r : QuotaRecord) (s : Limits) : QuotaRecord :=
  ⟨{ childProcesses :=
      ⟨r.items.childProcesses.limit - s.childProcesses, r.items.childProcesses.ordinary + 1,
        r.items.childProcesses.control⟩
     endpoints := { r.items.endpoints with limit := r.items.endpoints.limit - s.endpoints }
     notifications :=
      { r.items.notifications with limit := r.items.notifications.limit - s.notifications }
     capabilitySlots := r.items.capabilitySlots
     committedPages :=
      { r.items.committedPages with limit := r.items.committedPages.limit - s.committedPages }
     loadedPages := { r.items.loadedPages with limit := r.items.loadedPages.limit - s.loadedPages }
     pageTables := r.items.pageTables }⟩

/-- The check of a share: the share, one more for child processes, within what is left. -/
theorem checkShare_iff {r : QuotaRecord} {s : Limits} {i : SplitItem} :
    r.checkShare s i = .ok () ↔ (r.get i.item).ordinary.toNat + (s.get i).toNat +
      (if i = .childProcesses then 1 else 0) ≤ (r.get i.item).limit.toNat := by
  have hl := (r.get i.item).limit.toNat_lt
  simp only [QuotaRecord.checkShare]
  generalize (if i = .childProcesses then 1 else 0) = b
  split
  · rename_i h
    rw [check_iff, UInt64.toNat_ofNat_of_lt' h]; omega
  · simp only [reduceCtorEq, false_iff]; omega

private def lowerBy (s : Limits) (r : QuotaRecord) (i : SplitItem) : QuotaRecord :=
  r.set i.item { r.get i.item with limit := (r.get i.item).limit - s.get i }

private theorem split_eq {a b : QuotaRecord} {i : SplitItem} {s : Limits}
    (ha : (a.get i.item).ordinary.toNat + (s.get i).toNat ≤ (a.get i.item).limit.toNat)
    (hb : (b.get i.item).limit = 0) :
    a.split b i (s.get i) = .ok (lowerBy s a i, raiseTo s b i) := by
  have := (s.get i).toNat_lt
  simp only [QuotaRecord.split, hb, UInt64.toNat_zero, Nat.zero_add, UInt64.zero_add]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

private theorem item_inj {i j : SplitItem} (h : i.item = j.item) : i = j := by
  cases i <;> cases j <;> first | rfl | cases h

/-- The splits of the items `L` of `s` from one record to another. -/
private abbrev splits (s : Limits) (L : List SplitItem) (ab : QuotaRecord × QuotaRecord) :
    Except ObjectError (QuotaRecord × QuotaRecord) :=
  L.foldlM (fun x i => x.1.split x.2 i (s.get i)) ab

/-- Splits of distinct items to a record without limits of them. -/
private theorem splits_iff (s : Limits) : ∀ (L : List SplitItem) (a b : QuotaRecord)
    (ab : QuotaRecord × QuotaRecord), L.Nodup → (∀ i ∈ L, (b.get i.item).limit = 0) →
    (splits s L (a, b) = .ok ab ↔
      (∀ i ∈ L, (a.get i.item).ordinary.toNat + (s.get i).toNat ≤ (a.get i.item).limit.toNat) ∧
        ab = (L.foldl (lowerBy s) a, L.foldl (raiseTo s) b))
  | [], a, b, ab, _, _ => by simp [pure, Except.pure, eq_comm]
  | i :: L, a, b, ab, hn, hb => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hn
    have hne : ∀ j ∈ L, j.item ≠ i.item := fun j hj h => hi (item_inj h ▸ hj)
    have hz := hb i List.mem_cons_self
    have ha : ∀ j ∈ L, (lowerBy s a i).get j.item = a.get j.item := fun j hj =>
      quota_get_set_ne _ _ (hne j hj)
    have ih := splits_iff s L (lowerBy s a i) (raiseTo s b i) ab hL fun j hj => by
      rw [raiseTo, quota_get_set_ne _ _ (hne j hj)]; exact hb j (List.mem_cons_of_mem _ hj)
    rw [splits, List.foldlM_cons, except_bind_ok]
    constructor
    · rintro ⟨⟨a₁, b₁⟩, h₁, h₂⟩
      have hle := (split_ok h₁).1
      rw [split_eq hle hz] at h₁
      cases h₁
      obtain ⟨h₃, rfl⟩ := ih.1 h₂
      refine ⟨fun j hj => ?_, rfl⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hle
      · have := h₃ j hj
        rwa [ha j hj] at this
    · rintro ⟨h, rfl⟩
      refine ⟨_, split_eq (h i List.mem_cons_self) hz, ih.2 ⟨fun j hj => ?_, rfl⟩⟩
      rw [ha j hj]; exact h j (List.mem_cons_of_mem _ hj)

/-- The splits of the five items from a creator to a child, whose record `occupy` writes. -/
private theorem splits_all {t : ObjectTable} {a : QuotaRecord} {s : Limits}
    {ab : QuotaRecord × QuotaRecord} :
    splits s SplitItem.all (a, startOf t) = .ok ab ↔
      (∀ i, (a.get i.item).ordinary.toNat + (s.get i).toNat ≤ (a.get i.item).limit.toNat) ∧
        ab = (SplitItem.all.foldl (lowerBy s) a, SplitItem.all.foldl (raiseTo s) (startOf t)) := by
  rw [splits_iff s _ _ _ _ (by decide) fun i _ => startOf_limit t i]
  exact and_congr ⟨fun h i => h i (mem_splitItem_all i), fun h i _ => h i⟩ Iff.rfl

/-- The entries of `occupyPair` on the records of the creator and of the child: the splits, the
charge of one child process and that of the private pages. They succeed when each share and the
private pages pass their checks. -/
private theorem pairRecords_iff {a a' b' : QuotaRecord} {t : ObjectTable} {s : Limits}
    {pages : UInt64} :
    (∃ ab, splits s SplitItem.all (a, startOf t) = .ok ab ∧
        ab.1.charge .childProcesses 1 .ordinary = .ok a' ∧
        ab.2.charge .loadedPages pages .ordinary = .ok b') ↔
      (∀ i, a.checkShare s i = .ok ()) ∧ pages.toNat ≤ s.loadedPages.toNat ∧
        a' = creatorRecord a s ∧ b' = startRecord t s pages := by
  have hchild : (a.get .childProcesses).ordinary.toNat + s.childProcesses.toNat ≤
      (a.get .childProcesses).limit.toNat →
      ((SplitItem.all.foldl (lowerBy s) a).check .childProcesses 1 = .ok () ↔
        (a.get .childProcesses).ordinary.toNat + s.childProcesses.toNat + 1 ≤
          (a.get .childProcesses).limit.toNat) := fun h => by
    rw [check_iff]
    show (a.get .childProcesses).ordinary.toNat + (1 : UInt64).toNat ≤
      ((a.get .childProcesses).limit - s.childProcesses).toNat ↔ _
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), UInt64.toNat_one]
    omega
  constructor
  · rintro ⟨ab, h, ha, hb⟩
    obtain ⟨hs, rfl⟩ := splits_all.1 h
    obtain ⟨hc, rfl⟩ := charge_iff.1 ha
    obtain ⟨hp, rfl⟩ := charge_iff.1 hb
    refine ⟨fun i => checkShare_iff.2 ?_, pages_iff.1 hp, rfl, startRecord_eq _ _ _⟩
    split
    · rename_i hi; subst hi; exact (hchild (hs .childProcesses)).1 hc
    · exact hs i
  · rintro ⟨hs, hp, rfl, rfl⟩
    have hs' := fun i => Nat.le_trans (Nat.le_add_right _ _) (checkShare_iff.1 (hs i))
    exact ⟨_, splits_all.2 ⟨hs', rfl⟩, charge_iff.2 ⟨(hchild (hs' .childProcesses)).2
      (checkShare_iff.1 (hs .childProcesses)), rfl⟩,
      charge_iff.2 ⟨pages_iff.2 hp, (startRecord_eq _ _ _).symm⟩⟩

/-- The entries of `spawn` on the two records, which charge the creator before the splits. -/
private theorem spawnRecords {t : ObjectTable} {r : QuotaRecord} {s : Limits}
    (hs : ∀ i, r.checkShare s i = .ok ()) :
    r.check .childProcesses 1 = .ok () ∧
      splits s SplitItem.all (addUse (addUse r .childProcesses 1) .capabilitySlots 2, startOf t) =
        .ok (addUse (creatorRecord r s) .capabilitySlots 2,
          SplitItem.all.foldl (raiseTo s) (startOf t)) := by
  have h₁ : (r.get .childProcesses).ordinary.toNat + s.childProcesses.toNat + 1 ≤
    (r.get .childProcesses).limit.toNat := checkShare_iff.1 (hs .childProcesses)
  have hl := (r.get .childProcesses).limit.toNat_lt
  refine ⟨check_iff.2 (by rw [UInt64.toNat_one]; omega), splits_all.2 ⟨fun i => ?_, rfl⟩⟩
  cases i with
  | childProcesses =>
    show ((r.get .childProcesses).ordinary + 1).toNat + s.childProcesses.toNat ≤
      (r.get .childProcesses).limit.toNat
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega
  | _ => exact Nat.le_trans (Nat.le_add_right _ _) (checkShare_iff.1 (hs _))

/-! ## The occupation of a child and of its thread -/

/-- What the checks of a commit give: the slot `cs` of the live creator, the slot numbers `p` and
`q` that `choose` gives and their free slots `x` and `y` (`choose_slot`), each share within what
the creator has left, and the private pages within the share of loaded pages. -/
structure PairFacts (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages : UInt64)
    (cs x y : Slot) (p q : UInt32) : Prop where
  live : k.table.resolve creator .process = .ok cs
  process : k.table.choose (k.table.number .process) .ordinary = .ok p
  processVacant : k.table.slot? .process p.toNat = some x
  processFree : x.isFree = true
  thread : k.table.choose (k.table.number .thread) .ordinary = .ok q
  threadVacant : k.table.slot? .thread q.toNat = some y
  threadFree : y.isFree = true
  share : ∀ i, cs.record.checkShare shares i = .ok ()
  image : pages.toNat ≤ shares.loadedPages.toNat

/-- The table after the occupation of process slot `p` and thread slot `q` for `creator`, whose
record is `a`, with the record `b` of the child. -/
def pairTable (t : ObjectTable) (creator : ObjectRef) (p q : Nat) (cs x y : Slot)
    (a b : QuotaRecord) : ObjectTable :=
  takeTwo (t.setSlot .process creator.slot.toNat { cs with record := a }) (.process creator) p q
    x y b

/-- The state after `occupyPair`. -/
def pairState (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages : UInt64)
    (cs x y : Slot) (p q : Nat) : Kernel :=
  ({ k with
      table := pairTable k.table creator p q cs x y (creatorRecord cs.record shares)
        (startRecord k.table shares pages)
      audit := occupied (occupied k.audit .process) .thread } : Kernel).changeHeld p
    (·.add .loadedPages pages.toNat)

section Pair

variable {k k' : Kernel} {creator r th : ObjectRef} {shares : Limits} {pages caps : UInt64}
  {cs x y : Slot} {p q : UInt32}

/-- The write set of a creation of a pair after the two occupations, with the records `a` of the
creator and `b` of the child. -/
private def pairSet (t : ObjectTable) (creator : ObjectRef) (p q : Nat) (cs x y : Slot)
    (a b : QuotaRecord) : WriteSet :=
  ⟨[(.slot .process creator.slot.toNat, .slot { cs with record := a }),
    (.slot .process p, .slot (taken (.process creator) x b)),
    (.counts .process, .counts (takenCounts (t.counts .process))),
    (.slot .thread q, .slot (taken (.process creator) y y.record)),
    (.counts .thread, .counts (takenCounts (t.counts .thread)))]⟩

/-- The keys staged, and the two occupations on their copies. -/
private theorem pair_open (ht : k.table.WellFormed)
    (hs : k.table.slot? .process creator.slot.toNat = some cs) (hcp : creator.slot.toNat ≠ p.toNat)
    (hx : k.table.slot? .process p.toNat = some x) (hxf : x.isFree = true)
    (hy : k.table.slot? .thread q.toNat = some y) (hyf : y.isFree = true) :
    ∃ ws ws', WriteSet.empty.stageAll k.table [.slot .process creator.slot.toNat,
        .slot .process p.toNat, .counts .process, .slot .thread q.toNat, .counts .thread] =
          .ok ws ∧
      k.table.occupy ws (k.table.number .process) p (.process creator) =
        .ok (ws', ⟨k.table.number .process, p, x.generation⟩) ∧
      k.table.occupy ws' (k.table.number .thread) q (.process creator) =
        .ok (pairSet k.table creator p.toNat q.toNat cs x y cs.record (startOf k.table),
          ⟨k.table.number .thread, q, y.generation⟩) := by
  refine ⟨_, _, stage_eq k.table (by simp [hcp]) (by simp [W]),
    occupy_eq ht (n := k.table.counts .process) _ hx hxf (by simp [hx, hcp]) (by simp),
    (occupy_eq ht (n := k.table.counts .thread) _ hy hyf (by simp [hy, hcp])
      (by simp [hcp])).trans ?_⟩
  simp [pairSet, hs, hcp]

/-- The splits on the copies are those on the two records. -/
private theorem pair_splits {t : ObjectTable} {p q : Nat} (hcp : creator.slot.toNat ≠ p)
    (s : Limits) : ∀ (L : List SplitItem) (a b : QuotaRecord),
    L.foldlM (fun ws i => ws.withRecords (.slot .process creator.slot.toNat) (.slot .process p)
        fun a b => a.split b i (s.get i)) (pairSet t creator p q cs x y a b) =
      (splits s L (a, b)).map fun r => pairSet t creator p q cs x y r.1 r.2
  | [], _, _ => rfl
  | i :: L, a, b => by
    have h : (pairSet t creator p q cs x y a b).withRecords (.slot .process creator.slot.toNat)
        (.slot .process p) (fun a b => a.split b i (s.get i)) =
        (a.split b i (s.get i)).map fun r => pairSet t creator p q cs x y r.1 r.2 := by
      cases h : a.split b i (s.get i) <;>
        simp [WriteSet.withRecords, pairSet, hcp, Ne.symm hcp, h] <;> rfl
    rw [List.foldlM_cons, splits, List.foldlM_cons, h]
    cases a.split b i (s.get i) with
    | error e => rfl
    | ok r => exact pair_splits hcp s L r.1 r.2

private theorem creator_ne (hl : k.table.resolve creator .process = .ok cs)
    (hx : k.table.slot? .process p.toNat = some x) (hf : x.isFree = true) :
    creator.slot.toNat ≠ p.toNat := by
  intro e
  rw [← e, (resolve_slot? hl).1, Option.some.injEq] at hx
  rw [← hx, not_free_of_owner (resolve_slot? hl).2] at hf; cases hf

private theorem occupyPair_run (ht : k.table.WellFormed)
    (hl : k.table.resolve creator .process = .ok cs)
    (hp : k.table.choose (k.table.number .process) .ordinary = .ok p)
    (hx : k.table.slot? .process p.toNat = some x) (hxf : x.isFree = true)
    (hq : k.table.choose (k.table.number .thread) .ordinary = .ok q)
    (hy : k.table.slot? .thread q.toNat = some y) (hyf : y.isFree = true) :
    occupyPair k creator shares pages = (do
      let ab ← splits shares SplitItem.all (cs.record, startOf k.table)
      let a ← ab.1.charge .childProcesses 1 .ordinary
      let b ← ab.2.charge .loadedPages pages .ordinary
      .ok (({ k with
          table := pairTable k.table creator p.toNat q.toNat cs x y a b
          audit := occupied (occupied k.audit .process) .thread } : Kernel).changeHeld p.toNat
            (·.add .loadedPages pages.toNat),
        ⟨k.table.number .process, p, x.generation⟩,
        ⟨k.table.number .thread, q, y.generation⟩)) := by
  obtain ⟨hs, ho⟩ := resolve_slot? hl
  have hcp := creator_ne hl hx hxf
  obtain ⟨ws, ws', e₀, e₁, e₂⟩ := pair_open ht hs hcp hx hxf hy hyf
  simp only [occupyPair, hl, hp, hq, ok_bind, e₀, e₁, e₂, pair_splits hcp]
  cases splits shares SplitItem.all (cs.record, startOf k.table) with
  | error e => rfl
  | ok ab =>
    simp only [Except.map, ok_bind]
    cases ha : ab.1.charge .childProcesses 1 .ordinary with
    | error e => simp [pairSet, ha]; rfl
    | ok a =>
      cases hb : ab.2.charge .loadedPages pages .ordinary with
      | error e => simp [pairSet, hcp, Ne.symm hcp, ha, hb]; rfl
      | ok b =>
        simp [pairSet, hcp, Ne.symm hcp, ha, hb, pairTable, takeTwo,
          count_kept hs ho, count_taken hx hxf, count_taken hy hyf]
        rfl

/-- `occupyPair` after the checks gives `pairState` and the references of the two slots. -/
theorem occupyPair_eq (ht : k.table.WellFormed)
    (h : PairFacts k creator shares pages cs x y p q) :
    occupyPair k creator shares pages =
      .ok (pairState k creator shares pages cs x y p.toNat q.toNat,
        ⟨k.table.number .process, p, x.generation⟩, ⟨k.table.number .thread, q, y.generation⟩) := by
  obtain ⟨ab, h₁, h₂, h₃⟩ := (pairRecords_iff (t := k.table)).2 ⟨h.share, h.image, rfl, rfl⟩
  rw [occupyPair_run ht h.live h.process h.processVacant h.processFree h.thread h.threadVacant
    h.threadFree, h₁, ok_bind, h₂, ok_bind, h₃, ok_bind]
  rfl

/-- A successful `occupyPair` had the facts of its checks and gives `pairState`. -/
theorem occupyPair_ok (ht : k.table.WellFormed)
    (h : occupyPair k creator shares pages = .ok (k', r, th)) :
    ∃ cs x y p q, PairFacts k creator shares pages cs x y p q ∧
      k' = pairState k creator shares pages cs x y p.toNat q.toNat ∧
      r = ⟨k.table.number .process, p, x.generation⟩ ∧
      th = ⟨k.table.number .thread, q, y.generation⟩ := by
  have h₀ := h
  simp only [occupyPair] at h₀
  rw [except_bind_ok] at h₀; obtain ⟨cs, hl, h₀⟩ := h₀
  rw [except_bind_ok] at h₀; obtain ⟨p, hp, h₀⟩ := h₀
  rw [except_bind_ok] at h₀; obtain ⟨q, hq, -⟩ := h₀
  obtain ⟨x, hx, hxf⟩ := choose_slot ht hp
  obtain ⟨y, hy, hyf⟩ := choose_slot ht hq
  rw [occupyPair_run ht hl hp hx hxf hq hy hyf, except_bind_ok] at h
  obtain ⟨ab, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨a, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨b, h₃, h⟩ := h
  obtain ⟨hs, hi, rfl, rfl⟩ := pairRecords_iff.1 ⟨ab, h₁, h₂, h₃⟩
  cases h
  exact ⟨cs, x, y, p, q, ⟨hl, hp, hx, hxf, hq, hy, hyf, hs, hi⟩, rfl, rfl, rfl⟩

/-- The creator and the child have different slots. -/
theorem pair_ne (h : PairFacts k creator shares pages cs x y p q) :
    creator.slot.toNat ≠ p.toNat := creator_ne h.live h.processVacant h.processFree

private theorem pair_vacant (h : PairFacts k creator shares pages cs x y p q) (a : QuotaRecord) :
    (k.table.setSlot .process creator.slot.toNat { cs with record := a }).slot? .process p.toNat =
        some x ∧
      (k.table.setSlot .process creator.slot.toNat { cs with record := a }).slot? .thread q.toNat =
        some y :=
  ⟨by rw [slot?_setSlot_ne _ (Or.inr (Ne.symm (pair_ne h)))]; exact h.processVacant,
    by rw [slot?_setSlot_ne _ (Or.inl (by simp))]; exact h.threadVacant⟩

/-- The slots of the table after `occupyPair`: that of the child and that of its thread, that of
the creator with its new record, and the others as they were. -/
theorem pair_slot? (h : PairFacts k creator shares pages cs x y p q) (u : Pool) (j : Nat) :
    (pairState k creator shares pages cs x y p.toNat q.toNat).table.slot? u j =
      if u = .process ∧ j = p.toNat then
        some (taken (.process creator) x (startRecord k.table shares pages))
      else if u = .thread ∧ j = q.toNat then some (taken (.process creator) y y.record)
      else if u = .process ∧ j = creator.slot.toNat then
        some { cs with record := creatorRecord cs.record shares }
      else k.table.slot? u j := by
  show (pairTable _ _ _ _ _ _ _ _ _).slot? u j = _
  rw [pairTable, takeTwo_slot? (pair_vacant h _).1 (pair_vacant h _).2,
    setSlot_slot? (resolve_slot? h.live).1]

/-- The table after `occupyPair` is that of an occupation: its capacities and pool numbers are
kept (`Occupies`). -/
theorem pair_occupies (h : PairFacts k creator shares pages cs x y p q) :
    Occupies k.table (pairState k creator shares pages cs x y p.toNat q.toNat).table := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  obtain ⟨hx, hy⟩ := pair_vacant h (creatorRecord cs.record shares)
  have h₁ : Occupies k.table (k.table.setSlot .process creator.slot.toNat
      { cs with record := creatorRecord cs.record shares }) := occupies_setRecord hs ho rfl
  exact h₁.trans (occupies_takeTwo hx h.processFree hy h.threadFree _ _)

/-- The record of the kernel domain and the counts of the table after `occupyPair`. -/
theorem pair_frame (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages : UInt64)
    (cs x y : Slot) (p q : Nat) :
    (pairState k creator shares pages cs x y p q).table.kernel = k.table.kernel ∧
      ∀ u, (pairState k creator shares pages cs x y p q).table.counts u =
        if u = .process ∨ u = .thread then takenCounts (k.table.counts u)
        else k.table.counts u := by
  obtain ⟨h₁, h₂⟩ := takeTwo_frame (k.table.setSlot .process creator.slot.toNat
    { cs with record := creatorRecord cs.record shares }) (.process creator) p q x y
      (startRecord k.table shares pages)
  exact ⟨h₁.trans (by simp), fun u => (h₂ u).trans (by rw [counts_setSlot])⟩

/-- The state after `occupyPair` is well-formed. -/
theorem pair_wellFormed (hk : k.WellFormed) (h : PairFacts k creator shares pages cs x y p q) :
    (pairState k creator shares pages cs x y p.toNat q.toNat).WellFormed := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  refine ⟨takeTwo_wellFormed (setRecord_wellFormed hk.1 hs ho _) (pair_vacant h _).1 h.processFree
    (pair_vacant h _).2 h.threadFree _ _, ?_, hk.2.2⟩
  rw [pairState, changeHeld_held_length]
  exact hk.2.1.trans ((pair_occupies h).capacity .process).symm

/-- After `occupyPair` the creator, the child and its thread are live. -/
theorem pair_live (hk : k.WellFormed) (h : PairFacts k creator shares pages cs x y p q) :
    (pairState k creator shares pages cs x y p.toNat q.toNat).table.resolve creator .process =
        .ok { cs with record := creatorRecord cs.record shares } ∧
      (pairState k creator shares pages cs x y p.toNat q.toNat).table.resolve
          ⟨k.table.number .process, p, x.generation⟩ .process =
        .ok (taken (.process creator) x (startRecord k.table shares pages)) ∧
      (pairState k creator shares pages cs x y p.toNat q.toNat).table.resolve
          ⟨k.table.number .thread, q, y.generation⟩ .thread =
        .ok (taken (.process creator) y y.record) := by
  have hw := (pair_wellFormed hk h).1
  rw [← (pair_occupies h).number, ← (pair_occupies h).number]
  refine ⟨resolve_kept h.live (pair_occupies h).2.1 ?_ rfl rfl, ?_, ?_⟩
  · rw [pair_slot? h, ite_eq_right (fun e => pair_ne h e.2), ite_eq_right (by simp),
      ite_eq_left ⟨rfl, rfl⟩]
  · exact resolve_slot (y := taken (.process creator) x (startRecord k.table shares pages)) hw rfl
      (by rw [pair_slot? h, ite_eq_left ⟨rfl, rfl⟩]) rfl
  · exact resolve_slot (y := taken (.process creator) y y.record) hw rfl
      (by rw [pair_slot? h, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]) rfl

/-- The state that the write set of `spawn` gives, with its charges on the two records and on the
abstract counts. -/
private def spawnState (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages caps : UInt64)
    (cs x y : Slot) (p q : Nat) : Kernel :=
  ((({ k with
      table := pairTable k.table creator p q cs x y
        (addUse (creatorRecord cs.record shares) .capabilitySlots 2)
        (addUse (startRecord k.table shares pages) .capabilitySlots caps)
      audit := occupied (occupied k.audit .process) .thread } : Kernel).changeHeld
    creator.slot.toNat (·.add .capabilitySlots 2)).changeHeld p
      (·.add .capabilitySlots caps.toNat)).changeHeld p (·.add .loadedPages pages.toNat)

private theorem spawn_run (ht : k.table.WellFormed)
    (h : PairFacts k creator shares pages cs x y p q)
    (hc : cs.record.check .capabilitySlots 2 = .ok ())
    (hg : (startRecord k.table shares pages).check .capabilitySlots caps = .ok ()) :
    k.spawn creator shares pages caps false =
      .ok (spawnState k creator shares pages caps cs x y p.toNat q.toNat) := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  have hcp := pair_ne h
  have hshare : SplitItem.all.forM (cs.record.checkShare shares) = .ok () := by
    simp only [SplitItem.all, List.forM_eq_forM, List.forM_cons, List.forM_nil, h.share, ok_bind]
    rfl
  have hw : ∀ a b f, (pairSet k.table creator p.toNat q.toNat cs x y a b).withRecord
      (.slot .process creator.slot.toNat) f =
        (f a).map fun r => pairSet k.table creator p.toNat q.toNat cs x y r b := fun a b f => by
    cases h : f a <;> simp [pairSet, h, Ne.symm hcp] <;> rfl
  obtain ⟨h₁, h₂⟩ := spawnRecords (t := k.table) h.share
  have h₃ : (addUse cs.record .childProcesses 1).check .capabilitySlots 2 = .ok () := hc
  obtain ⟨ws, ws', e₀, e₁, e₂⟩ :=
    pair_open ht hs hcp h.processVacant h.processFree h.threadVacant h.threadFree
  simp only [Kernel.spawn, h.live, h.process, h.thread, ok_bind, hshare, hc, e₀, e₁, e₂, hw,
    charge_iff.2 ⟨h₁, rfl⟩, charge_iff.2 ⟨h₃, rfl⟩, Except.map, ok_bind,
    pair_splits hcp, h₂]
  simp [pairSet, hcp, charge_iff.2 ⟨pages_iff.2 h.image, rfl⟩, startRecord_eq,
    charge_iff.2 ⟨hg, rfl⟩, pairTable, takeTwo, count_kept hs ho,
    count_taken h.processVacant h.processFree, count_taken h.threadVacant h.threadFree, spawnState]
  rfl

private theorem spawn_table {t : ObjectTable} {p q : Nat} (hcp : creator.slot.toNat ≠ p)
    (a b a' b' : QuotaRecord) :
    pairTable t creator p q cs x y a' b' =
      ((pairTable t creator p q cs x y a b).setSlot .process creator.slot.toNat
        { cs with record := a' }).setSlot .process p (taken (.process creator) x b') := by
  unfold pairTable takeTwo
  rw [take_setSlot_ne _ _ _ (Or.inl (by simp)), take_setSlot_ne _ _ _ (Or.inl (by simp)),
    take_setSlot_ne _ _ _ (Or.inr (Ne.symm hcp)), take_setSlot_self, setSlot_setSlot]

private theorem spawn_held (l : List Held) {c p : Nat} (hcp : c ≠ p) (m n : Nat) :
    heldSet (heldSet (heldSet l c (·.add .capabilitySlots 2)) p (·.add .capabilitySlots m)) p
        (·.add .loadedPages n) =
      heldSet (heldSet (heldSet l p (·.add .loadedPages n)) c (·.add .capabilitySlots 2)) p
        (·.add .capabilitySlots m) := by
  rw [heldSet_comm l _ _ (Ne.symm hcp), heldSet_same, heldSet_same]; rfl

/-- `spawn` gives the state of `occupyPair` with two capability slots of the creator and `caps`
of the child charged. -/
theorem spawn_of_occupy (ht : k.table.WellFormed)
    (h : occupyPair k creator shares pages = .ok (k', r, th))
    (hc : HasRoom k' creator.slot.toNat 2) (hg : HasRoom k' r.slot.toNat caps) :
    k.spawn creator shares pages caps false =
      .ok (fill (fill k' creator.slot.toNat 2) r.slot.toNat caps) := by
  obtain ⟨cs, x, y, p, q, hF, rfl, rfl, -⟩ := occupyPair_ok ht h
  have hcp := pair_ne hF
  have hsc := pair_slot? hF .process creator.slot.toNat
  rw [ite_eq_right (fun e => hcp e.2), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩] at hsc
  have hsp := pair_slot? hF .process p.toNat
  rw [ite_eq_left ⟨rfl, rfl⟩] at hsp
  have hsp' := fill_slot? (pairState k creator shares pages cs x y p.toNat q.toNat)
    creator.slot.toNat 2 .process p.toNat
  rw [ite_eq_right (fun e => hcp e.2.symm), hsp] at hsp'
  have hc₂ := check_iff.1 (hc _ hsc)
  rw [spawn_run ht hF (check_iff.2 hc₂) (hg _ hsp)]
  refine congrArg Except.ok (kernel_ext ?_ ?_ ?_)
  · rw [fill_table hsp', fill_table hsc]
    exact spawn_table hcp _ _ _ _
  · rw [fill_held hsp', fill_held hsc]
    simp only [spawnState, pairState, held_changeHeld]
    exact spawn_held _ hcp _ _
  · simp only [fill_rest]
    exact ⟨rfl, rfl, rfl⟩

end Pair

/-- The composed layer of the capabilities component stays well-formed and keeps its invariants
after `occupyPair`, and the table of the child holds no filled entry. -/
theorem occupyPair_keeps {c : Composed} {creator r th : ObjectRef} {shares : Limits}
    {pages : UInt64} {k' : Kernel} (hk : c.kernel.table.WellFormed) (hw : c.WellFormed)
    (hh : c.Holds) (h : occupyPair c.kernel creator shares pages = .ok (k', r, th)) :
    ({ c with kernel := k' } : Composed).WellFormed ∧
      ({ c with kernel := k' } : Composed).Holds ∧
      ({ c with kernel := k' } : Composed).state.filledIn r.slot.toNat = 0 := by
  obtain ⟨cs, x, y, p, q, hF, rfl, rfl, -⟩ := occupyPair_ok hk h
  have := occupies_keeps hw hh (pair_occupies hF) (changeHeld_held_length _ _ _)
    fun j => changeHeld_slots _ _ _ j
  exact ⟨this.1, this.2, filledIn_of_free hh hF.processVacant hF.processFree⟩

end Krepi.Proofs.Creation.OccupyLemmas
