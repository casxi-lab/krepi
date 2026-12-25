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

- the slots, counts, capacities and pool numbers of the table (`object_slot?`,
  `object_frame`, `pair_slot?`, `pair_frame`), its well-formedness, and the live
  references (`object_live`, `pair_live`);
- the composed layer of the capabilities component keeps its structure and its
  invariants with them (`occupyObject_keeps`, `occupyPair_keeps`);
- the steps `create` and `spawn` of the objects component give the same state with
  the capability slots charged (`create_of_occupy`, `spawn_of_occupy`).

The write set of a call is computed as an explicit list of its keys and copies, so
that one computation serves the occupation and the step of the objects component.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.OccupyLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Creation.FirstCaps (occupyObject occupyPair)
open Krepi.Spec.Capabilities (Composed)
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.OccupyStepLemmas

/-! ## The occupation of an object -/

/-- What the checks of a creation of an object give: the slot `cs` of the live caller, the slot
number `i` that `choose` gives and its free slot `x`, and room for one object more. -/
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

theorem pool_ne_process (kind : SimpleKind) : kind.pool ≠ .process := by cases kind <;> decide

/-- The facts of `occupyObject` from the resolution, the choice and the check. -/
theorem objectFacts_of {k : Kernel} (ht : k.table.WellFormed) {caller : ObjectRef}
    {kind : SimpleKind} {cs : Slot} {i : UInt32} (hl : k.table.resolve caller .process = .ok cs)
    (hi : k.table.choose (k.table.number kind.pool) .ordinary = .ok i)
    (hq : cs.record.check kind.item 1 = .ok ()) : ∃ x, ObjectFacts k caller kind cs x i := by
  obtain ⟨x, hx, hf⟩ := choose_slot ht hi
  exact ⟨x, hl, hi, hx, hf, hq⟩

private def objectBuffer (pool : Pool) (c i : Nat) (cs : Slot) (a : QuotaRecord) (y : Slot)
    (n : Counts) : WriteSet :=
  ⟨[(.slot .process c, .slot { cs with record := a }), (.slot pool i, .slot y),
    (.counts pool, .counts n)]⟩

private theorem object_stage {t : ObjectTable} {pool : Pool} (hP : pool ≠ .process) {c i : Nat}
    {cs x : Slot} (hs : t.slot? .process c = some cs) (hx : t.slot? pool i = some x) :
    WriteSet.empty.stageAll t [.slot .process c, .slot pool i, .counts pool] =
      .ok (objectBuffer pool c i cs cs.record x (t.counts pool)) := by
  rw [stage_eq t (by simp [Ne.symm hP]) (by simp [W])]
  simp [ObjectTable.item, hs, hx, objectBuffer]

private theorem object_occupy {t : ObjectTable} (ht : t.WellFormed) {pool : Pool}
    (hP : pool ≠ .process) {c : Nat} {i : UInt32} {cs x : Slot} {a : QuotaRecord} {n : Counts}
    (o : Owner) (hx : t.slot? pool i.toNat = some x) (hf : x.isFree = true) :
    t.occupy (objectBuffer pool c i.toNat cs a x n) (t.number pool) i o =
      .ok (objectBuffer pool c i.toNat cs a (taken o x x.record) (takenCounts n),
        ⟨t.number pool, i, x.generation⟩) := by
  rw [occupy_eq ht (n := n) o hx hf (by simp [objectBuffer, WriteSet.find?, Ne.symm hP])
    (by simp [objectBuffer, WriteSet.find?])]
  simp [objectBuffer, WriteSet.update, Ne.symm hP, hP]

private theorem object_record {pool : Pool} (hP : pool ≠ .process) {c i : Nat} {cs y : Slot}
    {a : QuotaRecord} {n : Counts} (f : QuotaRecord → Except ObjectError QuotaRecord) :
    (objectBuffer pool c i cs a y n).withRecord (.slot .process c) f =
      (f a).map fun r => objectBuffer pool c i cs r y n := by
  rw [withRecord_slot (x := { cs with record := a }) f (by simp [objectBuffer, WriteSet.find?])]
  simp [objectBuffer, WriteSet.update, hP]

private theorem object_commit {k : Kernel} {caller : ObjectRef} {pool : Pool} {i : Nat}
    {cs x : Slot} {a : QuotaRecord} (hs : k.table.slot? .process caller.slot.toNat = some cs)
    (ho : cs.owner?.isSome = true) (hx : k.table.slot? pool i = some x) (hf : x.isFree = true) :
    k.commitWith (objectBuffer pool caller.slot.toNat i cs a (taken (.process caller) x x.record)
        (takenCounts (k.table.counts pool))) false =
      .ok { k with
        table := objectTable k.table caller pool i cs x a, audit := occupied k.audit pool } := by
  have ha : ((k.audit.count k.table (.slot .process caller.slot.toNat)
      (.slot { cs with record := a })).count k.table (.slot pool i)
        (.slot (taken (.process caller) x x.record))) = occupied k.audit pool := by
    rw [count_kept (y := { cs with record := a }) hs (not_free_of_owner ho) ho,
      count_taken hx hf rfl]
  show Except.ok { k with table := _, audit := _ } = _
  rw [← ha]
  unfold objectTable take
  rw [counts_setSlot]
  rfl

private theorem occupyObject_run {k : Kernel} (ht : k.table.WellFormed) {caller : ObjectRef}
    {kind : SimpleKind} {cs x : Slot} {i : UInt32}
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
  simp only [occupyObject, hl, hi, ok_bind, object_stage hP hs hx, object_occupy ht hP _ hx hf,
    object_record hP]
  cases cs.record.charge kind.item 1 .ordinary with
  | error e => rfl
  | ok r => simp only [Except.map, ok_bind, object_commit hs ho hx hf]; rfl

/-- `occupyObject` after the checks gives `objectState` and the reference of the slot. -/
theorem occupyObject_eq {k : Kernel} (ht : k.table.WellFormed) {caller : ObjectRef}
    {kind : SimpleKind} {cs x : Slot} {i : UInt32} (h : ObjectFacts k caller kind cs x i) :
    occupyObject k caller kind = .ok (objectState k caller kind cs x i.toNat,
      ⟨k.table.number kind.pool, i, x.generation⟩) := by
  rw [occupyObject_run ht h.live h.choice h.vacant h.free, charge_iff.2 ⟨h.quota, rfl⟩]
  rfl

/-- A successful `occupyObject` had the facts of its checks and gives `objectState`. -/
theorem occupyObject_ok {k k' : Kernel} (ht : k.table.WellFormed) {caller r : ObjectRef}
    {kind : SimpleKind} (h : occupyObject k caller kind = .ok (k', r)) :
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

section Object

variable {k : Kernel} {caller : ObjectRef} {kind : SimpleKind} {cs x : Slot} {i : UInt32}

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

/-- The other fields of the table after `occupyObject`. -/
theorem object_frame (k : Kernel) (caller : ObjectRef) (kind : SimpleKind) (cs x : Slot) (i : Nat) :
    let t := (objectState k caller kind cs x i).table
    t.caps = k.table.caps ∧ t.first = k.table.first ∧ t.kernel = k.table.kernel ∧
      (∀ q, t.capacity q = k.table.capacity q) ∧ (∀ q, t.number q = k.table.number q) ∧
      ∀ q, t.counts q = if q = kind.pool then takenCounts (k.table.counts q)
        else k.table.counts q := by
  refine ⟨by simp [objectState, objectTable, take], by simp [objectState, objectTable, take],
    by simp [objectState, objectTable, take], by simp [objectState, objectTable, take],
    by simp [objectState, objectTable, take], fun q => ?_⟩
  simp only [objectState, objectTable, take, counts_setCounts, counts_setSlot]
  split
  · rename_i h; rw [h]
  · rfl

theorem object_wellFormed (hk : k.WellFormed) (h : ObjectFacts k caller kind cs x i) :
    (objectState k caller kind cs x i.toNat).WellFormed := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  refine ⟨take_wellFormed (setRecord_wellFormed hk.1 hs ho _) (by cases kind <;> decide)
    (object_vacant h _) h.free _ fun _ => rfl, hk.2.1.trans ?_, hk.2.2⟩
  exact ((object_frame k caller kind cs x i.toNat).2.2.2.1 .process).symm

/-- After `occupyObject` the caller and the new object are live. -/
theorem object_live (hk : k.WellFormed) (h : ObjectFacts k caller kind cs x i) :
    (objectState k caller kind cs x i.toNat).table.resolve caller .process =
        .ok { cs with record := addUse cs.record kind.item 1 } ∧
      (objectState k caller kind cs x i.toNat).table.resolve
        ⟨k.table.number kind.pool, i, x.generation⟩ kind.kind =
          .ok (taken (.process caller) x x.record) := by
  obtain ⟨-, hf, -, -, hn, -⟩ := object_frame k caller kind cs x i.toNat
  constructor
  · refine resolve_kept h.live hf ?_ rfl rfl
    rw [object_slot? h, ite_eq_right (fun e => pool_ne_process kind e.1.symm),
      ite_eq_left ⟨rfl, rfl⟩]
  · rw [← hn]
    exact resolve_slot (y := taken (.process caller) x x.record) (object_wellFormed hk h).1
      (by cases kind <;> rfl) (by rw [object_slot? h, ite_eq_left ⟨rfl, rfl⟩]) rfl

end Object

/-- The composed layer of the capabilities component stays well-formed and keeps its invariants
after `occupyObject`. -/
theorem occupyObject_keeps {c : Composed} {caller r : ObjectRef} {kind : SimpleKind} {k' : Kernel}
    (hk : c.kernel.table.WellFormed) (hw : c.WellFormed) (hh : c.Holds)
    (h : occupyObject c.kernel caller kind = .ok (k', r)) :
    ({ c with kernel := k' } : Composed).WellFormed ∧
      ({ c with kernel := k' } : Composed).Holds := by
  obtain ⟨cs, x, i, hF, rfl, -⟩ := occupyObject_ok hk h
  obtain ⟨hs, ho⟩ := resolve_slot? hF.live
  refine occupies_keeps hw hh ((occupies_setRecord hs ho ?_).trans
    (occupies_take (object_vacant hF _) hF.free _ _)) rfl fun _ => rfl
  cases kind <;> rfl

/-- `create` in the ordinary class gives the state of `occupyObject` with one capability slot of
the caller charged. -/
theorem create_of_occupy {k k' : Kernel} (ht : k.table.WellFormed) {caller r : ObjectRef}
    {kind : SimpleKind} (h : occupyObject k caller kind = .ok (k', r))
    (hr : HasRoom k' caller.slot.toNat 1) :
    k.create caller kind .ordinary false = .ok (fill k' caller.slot.toNat 1) := by
  obtain ⟨cs, x, i, hF, rfl, -⟩ := occupyObject_ok ht h
  have hP := pool_ne_process kind
  obtain ⟨hs, ho⟩ := resolve_slot? hF.live
  have hs' := object_slot? hF .process caller.slot.toNat
  rw [ite_eq_right (fun e => hP e.1.symm), ite_eq_left ⟨rfl, rfl⟩] at hs'
  have h₁ := charge_iff.2 ⟨hF.quota, rfl⟩
  have h₂ := charge_iff.2 ⟨hr _ hs', rfl⟩
  have h₃ : cs.record.check .capabilitySlots 1 = .ok () := by
    have := check_iff.1 (hr _ hs')
    rw [check_iff]
    cases kind <;> exact this
  simp only [Kernel.create, hF.live, hF.choice, ok_bind, ite_true, hF.quota, h₃,
    object_stage hP hs hF.vacant, object_occupy ht hP _ hF.vacant hF.free, object_record hP, h₁, h₂,
    Except.map, object_commit hs ho hF.vacant hF.free]
  refine congrArg Except.ok (kernel_ext ?_ ?_ ?_)
  · rw [fill_table hs']
    show objectTable _ _ _ _ _ _ _ = (objectTable _ _ _ _ _ _ _).setSlot _ _ _
    rw [objectTable, objectTable, take_setSlot_ne _ _ _ (Or.inl hP), setSlot_setSlot]
  · rw [fill_held hs', held_changeHeld]; rfl
  · simp only [fill_rest]; exact ⟨rfl, rfl, rfl⟩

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

/-- Splits of distinct items to a record without limits of them. -/
private theorem splits_iff (s : Limits) : ∀ (L : List SplitItem) (a b : QuotaRecord)
    (ab : QuotaRecord × QuotaRecord), L.Nodup → (∀ i ∈ L, (b.get i.item).limit = 0) →
    (L.foldlM (fun (x : QuotaRecord × QuotaRecord) i => x.1.split x.2 i (s.get i)) (a, b) =
        .ok ab ↔
      (∀ i ∈ L, (a.get i.item).ordinary.toNat + (s.get i).toNat ≤ (a.get i.item).limit.toNat) ∧
        ab = (L.foldl (lowerBy s) a, L.foldl (raiseTo s) b))
  | [], a, b, ab, _, _ => by simp [pure, Except.pure, eq_comm]
  | i :: L, a, b, ab, hn, hb => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hn
    have hne : ∀ j ∈ L, j.item ≠ i.item := fun j hj h => hi (item_inj h ▸ hj)
    have hz := hb i List.mem_cons_self
    have hb' : ∀ j ∈ L, ((raiseTo s b i).get j.item).limit = 0 := fun j hj => by
      rw [raiseTo, quota_get_set_ne _ _ (hne j hj)]; exact hb j (List.mem_cons_of_mem _ hj)
    have ih := splits_iff s L (lowerBy s a i) (raiseTo s b i) ab hL hb'
    have ha : ∀ j ∈ L, (lowerBy s a i).get j.item = a.get j.item := fun j hj =>
      quota_get_set_ne _ _ (hne j hj)
    rw [List.foldlM_cons, except_bind_ok]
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

/-- The entries of a commit on the records of the creator and of the child: the splits and the
two charges. -/
private def pairRecords (a b : QuotaRecord) (s : Limits) (pages : UInt64) :
    Except ObjectError (QuotaRecord × QuotaRecord) := do
  let x ← SplitItem.all.foldlM
    (fun (x : QuotaRecord × QuotaRecord) i => x.1.split x.2 i (s.get i)) (a, b)
  let a' ← x.1.charge .childProcesses 1 .ordinary
  let b' ← x.2.charge .loadedPages pages .ordinary
  pure (a', b')

private theorem pairRecords_iff {a : QuotaRecord} {t : ObjectTable} {s : Limits} {pages : UInt64}
    {ab : QuotaRecord × QuotaRecord} :
    pairRecords a (startOf t) s pages = .ok ab ↔
      (∀ i, a.checkShare s i = .ok ()) ∧ pages.toNat ≤ s.loadedPages.toNat ∧
        ab = (creatorRecord a s, startRecord t s pages) := by
  have hn : SplitItem.all.Nodup := by decide
  have hz : ∀ i ∈ SplitItem.all, ((startOf t).get i.item).limit = 0 := fun i _ => startOf_limit t i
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
  have hpages : (SplitItem.all.foldl (raiseTo s) (startOf t)).check .loadedPages pages = .ok () ↔
      pages.toNat ≤ s.loadedPages.toNat := by
    rw [check_iff]
    show (0 : UInt64).toNat + pages.toNat ≤ s.loadedPages.toNat ↔ _
    simp
  simp only [pairRecords, except_bind_ok, splits_iff s _ _ _ _ hn hz, except_pure_ok]
  constructor
  · rintro ⟨_, ⟨hs, rfl⟩, a', ha, b', hb, rfl⟩
    obtain ⟨hc, rfl⟩ := charge_iff.1 ha
    obtain ⟨hp, rfl⟩ := charge_iff.1 hb
    refine ⟨fun i => checkShare_iff.2 ?_, hpages.1 hp, by rw [startRecord_eq]; rfl⟩
    have h₁ := (hchild (hs .childProcesses (by decide))).1 hc
    have h₂ := hs i (mem_splitItem_all i)
    split
    · rename_i hi; subst hi; exact h₁
    · exact h₂
  · rintro ⟨hs, hp, rfl⟩
    have hs' : ∀ i ∈ SplitItem.all, (a.get i.item).ordinary.toNat + (s.get i).toNat ≤
        (a.get i.item).limit.toNat := fun i _ => by
      have := checkShare_iff.1 (hs i); omega
    refine ⟨_, ⟨hs', rfl⟩, _,
      charge_iff.2 ⟨(hchild (hs' .childProcesses (by decide))).2 ?_, rfl⟩, _,
      charge_iff.2 ⟨hpages.2 hp, rfl⟩, by rw [startRecord_eq]; rfl⟩
    exact checkShare_iff.1 (hs .childProcesses)

/-! ## The occupation of a child and of its thread -/

/-- What the checks of a commit give: the slot `cs` of the live creator, the slot numbers `p` and
`q` that `choose` gives and their free slots `x` and `y`, each share within what the creator has
left, and the private pages within the share of loaded pages. -/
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

/-- The facts of `occupyPair` from the resolution, the two choices and the checks. -/
theorem pairFacts_of {k : Kernel} (ht : k.table.WellFormed) {creator : ObjectRef} {shares : Limits}
    {pages : UInt64} {cs : Slot} {p q : UInt32} (hl : k.table.resolve creator .process = .ok cs)
    (hp : k.table.choose (k.table.number .process) .ordinary = .ok p)
    (hq : k.table.choose (k.table.number .thread) .ordinary = .ok q)
    (hs : ∀ i, cs.record.checkShare shares i = .ok ())
    (hi : pages.toNat ≤ shares.loadedPages.toNat) :
    ∃ x y, PairFacts k creator shares pages cs x y p q := by
  obtain ⟨x, hx, hxf⟩ := choose_slot ht hp
  obtain ⟨y, hy, hyf⟩ := choose_slot ht hq
  exact ⟨x, y, hl, hp, hx, hxf, hq, hy, hyf, hs, hi⟩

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

private def pairBuffer (c p q : Nat) (cs : Slot) (a : QuotaRecord) (y : Slot) (n : Counts)
    (z : Slot) (m : Counts) : WriteSet :=
  ⟨[(.slot .process c, .slot { cs with record := a }), (.slot .process p, .slot y),
    (.counts .process, .counts n), (.slot .thread q, .slot z), (.counts .thread, .counts m)]⟩

section Buffer

variable {t : ObjectTable} {c p q : Nat} {cs x y z : Slot} {a b : QuotaRecord} {n m : Counts}
  {o : Owner}

private theorem pair_stage (hcp : c ≠ p) (hs : t.slot? .process c = some cs)
    (hx : t.slot? .process p = some x) (hy : t.slot? .thread q = some y) :
    WriteSet.empty.stageAll t
        [.slot .process c, .slot .process p, .counts .process, .slot .thread q, .counts .thread] =
      .ok (pairBuffer c p q cs cs.record x (t.counts .process) y (t.counts .thread)) := by
  rw [stage_eq t (by simp [hcp]) (by simp [W])]
  simp [ObjectTable.item, hs, hx, hy, pairBuffer]

private theorem pair_process (ht : t.WellFormed) {p : UInt32} (hcp : c ≠ p.toNat) (o : Owner)
    (hx : t.slot? .process p.toNat = some x) (hf : x.isFree = true) :
    t.occupy (pairBuffer c p.toNat q cs a x n z m) (t.number .process) p o =
      .ok (pairBuffer c p.toNat q cs a (taken o x (startOf t)) (takenCounts n) z m,
        ⟨t.number .process, p, x.generation⟩) := by
  rw [occupy_eq ht (n := n) o hx hf (by simp [pairBuffer, WriteSet.find?, hcp])
    (by simp [pairBuffer, WriteSet.find?])]
  simp [pairBuffer, WriteSet.update, hcp]

private theorem pair_thread (ht : t.WellFormed) {q : UInt32} (o : Owner)
    (hy : t.slot? .thread q.toNat = some y) (hf : y.isFree = true) :
    t.occupy (pairBuffer c p q.toNat cs a z n y m) (t.number .thread) q o =
      .ok (pairBuffer c p q.toNat cs a z n (taken o y y.record) (takenCounts m),
        ⟨t.number .thread, q, y.generation⟩) := by
  rw [occupy_eq ht (n := m) o hy hf (by simp [pairBuffer, WriteSet.find?])
    (by simp [pairBuffer, WriteSet.find?])]
  simp [pairBuffer, WriteSet.update]

private theorem pair_creator (hcp : c ≠ p) (f : QuotaRecord → Except ObjectError QuotaRecord) :
    (pairBuffer c p q cs a y n z m).withRecord (.slot .process c) f =
      (f a).map fun r => pairBuffer c p q cs r y n z m := by
  rw [withRecord_slot (x := { cs with record := a }) f (by simp [pairBuffer, WriteSet.find?])]
  simp [pairBuffer, WriteSet.update, Ne.symm hcp]

private theorem pair_child (hcp : c ≠ p) (f : QuotaRecord → Except ObjectError QuotaRecord) :
    (pairBuffer c p q cs a (taken o x b) n z m).withRecord (.slot .process p) f =
      (f b).map fun r => pairBuffer c p q cs a (taken o x r) n z m := by
  rw [withRecord_slot (x := taken o x b) f (by simp [pairBuffer, WriteSet.find?, hcp])]
  simp [pairBuffer, WriteSet.update, hcp, taken]

private theorem pair_split (hcp : c ≠ p)
    (f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)) :
    (pairBuffer c p q cs a (taken o x b) n z m).withRecords (.slot .process c) (.slot .process p)
        f = (f a b).map fun r => pairBuffer c p q cs r.1 (taken o x r.2) n z m := by
  have h₁ : (pairBuffer c p q cs a (taken o x b) n z m).record? (.slot .process c) = some a := by
    simp [pairBuffer, WriteSet.record?, WriteSet.find?]
  have h₂ : (pairBuffer c p q cs a (taken o x b) n z m).record? (.slot .process p) = some b := by
    simp [pairBuffer, WriteSet.record?, WriteSet.find?, hcp, taken]
  simp only [WriteSet.withRecords, h₁, h₂]
  rw [ite_eq_right (by simp [hcp])]
  cases f a b with
  | error e => rfl
  | ok r =>
    simp [Except.map, ok_bind, pure, Except.pure, pairBuffer, WriteSet.setRecord, WriteSet.find?,
      WriteSet.update, hcp, Ne.symm hcp, taken]

/-- The splits on the copies are those on the two records. -/
private theorem pair_splits (hcp : c ≠ p) (s : Limits) : ∀ (L : List SplitItem) (a b : QuotaRecord),
    L.foldlM (fun ws i => ws.withRecords (.slot .process c) (.slot .process p) fun a b =>
        a.split b i (s.get i)) (pairBuffer c p q cs a (taken o x b) n z m) =
      (L.foldlM (fun (r : QuotaRecord × QuotaRecord) i => r.1.split r.2 i (s.get i)) (a, b)).map
        fun r => pairBuffer c p q cs r.1 (taken o x r.2) n z m
  | [], _, _ => rfl
  | i :: L, a, b => by
    rw [List.foldlM_cons, List.foldlM_cons, pair_split hcp]
    cases a.split b i (s.get i) with
    | error e => rfl
    | ok r => exact pair_splits hcp s L r.1 r.2

private theorem pair_commit {k : Kernel} {creator : ObjectRef}
    (hs : k.table.slot? .process creator.slot.toNat = some cs) (ho : cs.owner?.isSome = true)
    (hx : k.table.slot? .process p = some x) (hxf : x.isFree = true)
    (hy : k.table.slot? .thread q = some y) (hyf : y.isFree = true) :
    k.commitWith (pairBuffer creator.slot.toNat p q cs a (taken (.process creator) x b)
        (takenCounts (k.table.counts .process)) (taken (.process creator) y y.record)
        (takenCounts (k.table.counts .thread))) false =
      .ok { k with
        table := pairTable k.table creator p q cs x y a b
        audit := occupied (occupied k.audit .process) .thread } := by
  have ha : ((k.audit.count k.table (.slot .process creator.slot.toNat)
      (.slot { cs with record := a })).count k.table (.slot .process p)
        (.slot (taken (.process creator) x b))).count k.table (.slot .thread q)
          (.slot (taken (.process creator) y y.record)) =
      occupied (occupied k.audit .process) .thread := by
    rw [count_kept (y := { cs with record := a }) hs (not_free_of_owner ho) ho,
      count_taken hx hxf rfl, count_taken hy hyf rfl]
  show Except.ok { k with table := _, audit := _ } = _
  rw [← ha]
  have hc : (take (k.table.setSlot .process creator.slot.toNat { cs with record := a }) .process p
      (taken (.process creator) x b)).counts .thread = k.table.counts .thread := by
    simp [take, counts_setCounts]
  unfold pairTable takeTwo
  rw [take, hc, take, counts_setSlot]
  rfl

end Buffer

private theorem creator_ne {t : ObjectTable} {c p : Nat} {cs x : Slot}
    (hs : t.slot? .process c = some cs) (ho : cs.owner?.isSome = true)
    (hx : t.slot? .process p = some x) (hf : x.isFree = true) : c ≠ p := by
  rintro rfl
  rw [hs, Option.some.injEq] at hx
  rw [← hx, not_free_of_owner ho] at hf; cases hf

private theorem occupyPair_run {k : Kernel} (ht : k.table.WellFormed) {creator : ObjectRef}
    {shares : Limits} {pages : UInt64} {cs x y : Slot} {p q : UInt32}
    (hl : k.table.resolve creator .process = .ok cs)
    (hp : k.table.choose (k.table.number .process) .ordinary = .ok p)
    (hx : k.table.slot? .process p.toNat = some x) (hxf : x.isFree = true)
    (hq : k.table.choose (k.table.number .thread) .ordinary = .ok q)
    (hy : k.table.slot? .thread q.toNat = some y) (hyf : y.isFree = true) :
    occupyPair k creator shares pages =
      (pairRecords cs.record (startOf k.table) shares pages).map fun r =>
        (({ k with
            table := pairTable k.table creator p.toNat q.toNat cs x y r.1 r.2
            audit := occupied (occupied k.audit .process) .thread } : Kernel).changeHeld p.toNat
              (·.add .loadedPages pages.toNat),
          ⟨k.table.number .process, p, x.generation⟩,
          ⟨k.table.number .thread, q, y.generation⟩) := by
  obtain ⟨hs, ho⟩ := resolve_slot? hl
  have hcp := creator_ne hs ho hx hxf
  simp only [occupyPair, hl, hp, hq, ok_bind, pair_stage hcp hs hx hy, pair_process ht hcp _ hx hxf,
    pair_thread ht _ hy hyf, pair_splits hcp, pairRecords]
  cases SplitItem.all.foldlM (fun (x : QuotaRecord × QuotaRecord) i =>
      x.1.split x.2 i (shares.get i)) (cs.record, startOf k.table) with
  | error e => rfl
  | ok r =>
    simp only [Except.map, ok_bind, pair_creator hcp]
    cases r.1.charge .childProcesses 1 .ordinary with
    | error e => rfl
    | ok a =>
      simp only [Except.map, ok_bind, pair_child hcp]
      cases r.2.charge .loadedPages pages .ordinary with
      | error e => rfl
      | ok b => simp only [ok_bind, pair_commit hs ho hx hxf hy hyf]; rfl

/-- `occupyPair` after the checks gives `pairState` and the references of the two slots. -/
theorem occupyPair_eq {k : Kernel} (ht : k.table.WellFormed) {creator : ObjectRef}
    {shares : Limits} {pages : UInt64} {cs x y : Slot} {p q : UInt32}
    (h : PairFacts k creator shares pages cs x y p q) :
    occupyPair k creator shares pages =
      .ok (pairState k creator shares pages cs x y p.toNat q.toNat,
        ⟨k.table.number .process, p, x.generation⟩, ⟨k.table.number .thread, q, y.generation⟩) := by
  rw [occupyPair_run ht h.live h.process h.processVacant h.processFree h.thread h.threadVacant
    h.threadFree, pairRecords_iff.2 ⟨h.share, h.image, rfl⟩]
  rfl

/-- A successful `occupyPair` had the facts of its checks and gives `pairState`. -/
theorem occupyPair_ok {k k' : Kernel} (ht : k.table.WellFormed) {creator r th : ObjectRef}
    {shares : Limits} {pages : UInt64}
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
  rw [occupyPair_run ht hl hp hx hxf hq hy hyf] at h
  cases hc : pairRecords cs.record (startOf k.table) shares pages with
  | error e => rw [hc] at h; cases h
  | ok r' =>
    obtain ⟨hs, hi, rfl⟩ := pairRecords_iff.1 hc
    rw [hc] at h
    cases h
    exact ⟨cs, x, y, p, q, ⟨hl, hp, hx, hxf, hq, hy, hyf, hs, hi⟩, rfl, rfl, rfl⟩

section Pair

variable {k : Kernel} {creator : ObjectRef} {shares : Limits} {pages : UInt64} {cs x y : Slot}
  {p q : UInt32}

/-- The creator and the child have different slots. -/
theorem pair_ne (h : PairFacts k creator shares pages cs x y p q) :
    creator.slot.toNat ≠ p.toNat :=
  creator_ne (resolve_slot? h.live).1 (resolve_slot? h.live).2 h.processVacant h.processFree

private theorem pair_vacant (h : PairFacts k creator shares pages cs x y p q) (a : QuotaRecord) :
    (k.table.setSlot .process creator.slot.toNat { cs with record := a }).slot? .process p.toNat =
        some x ∧
      (k.table.setSlot .process creator.slot.toNat { cs with record := a }).slot? .thread q.toNat =
        some y :=
  ⟨by rw [slot?_setSlot_ne _ (Or.inr (Ne.symm (pair_ne h)))]; exact h.processVacant,
    by rw [slot?_setSlot_ne _ (Or.inl (by simp))]; exact h.threadVacant⟩

/-- The slots of a table of `occupyPair`: that of the child and that of its thread, that of the
creator with its new record, and the others as they were. -/
theorem pairTable_slot? (h : PairFacts k creator shares pages cs x y p q) (a b : QuotaRecord)
    (u : Pool) (j : Nat) :
    (pairTable k.table creator p.toNat q.toNat cs x y a b).slot? u j =
      if u = .process ∧ j = p.toNat then some (taken (.process creator) x b)
      else if u = .thread ∧ j = q.toNat then some (taken (.process creator) y y.record)
      else if u = .process ∧ j = creator.slot.toNat then some { cs with record := a }
      else k.table.slot? u j := by
  rw [pairTable, takeTwo_slot? (pair_vacant h a).1 (pair_vacant h a).2,
    setSlot_slot? (resolve_slot? h.live).1]

theorem pair_slot? (h : PairFacts k creator shares pages cs x y p q) (u : Pool) (j : Nat) :
    (pairState k creator shares pages cs x y p.toNat q.toNat).table.slot? u j =
      if u = .process ∧ j = p.toNat then
        some (taken (.process creator) x (startRecord k.table shares pages))
      else if u = .thread ∧ j = q.toNat then some (taken (.process creator) y y.record)
      else if u = .process ∧ j = creator.slot.toNat then
        some { cs with record := creatorRecord cs.record shares }
      else k.table.slot? u j :=
  pairTable_slot? h _ _ u j

/-- The other fields of the table after `occupyPair`. -/
theorem pair_frame (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages : UInt64)
    (cs x y : Slot) (p q : Nat) :
    let t := (pairState k creator shares pages cs x y p q).table
    t.caps = k.table.caps ∧ t.first = k.table.first ∧ t.kernel = k.table.kernel ∧
      ∀ u, t.counts u = if u = .process ∨ u = .thread then takenCounts (k.table.counts u)
        else k.table.counts u := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := takeTwo_frame (k.table.setSlot .process creator.slot.toNat
    { cs with record := creatorRecord cs.record shares }) (.process creator) p q x y
      (startRecord k.table shares pages)
  refine ⟨h₁.trans (by simp), h₂.trans (by simp), h₃.trans (by simp), fun u => (h₄ u).trans ?_⟩
  rw [counts_setSlot]

theorem pair_wellFormed (hk : k.WellFormed) (h : PairFacts k creator shares pages cs x y p q) :
    (pairState k creator shares pages cs x y p.toNat q.toNat).WellFormed := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  refine ⟨takeTwo_wellFormed (setRecord_wellFormed hk.1 hs ho _) (pair_vacant h _).1 h.processFree
    (pair_vacant h _).2 h.threadFree _ _, ?_, hk.2.2⟩
  rw [pairState, changeHeld_held_length]
  refine hk.2.1.trans ?_
  show k.table.caps.capacity .process = _
  rw [← (pair_frame k creator shares pages cs x y p.toNat q.toNat).1]
  rfl

/-- After `occupyPair` the creator, the child and its thread are live. -/
theorem pair_live (hk : k.WellFormed) (h : PairFacts k creator shares pages cs x y p q) :
    let t := (pairState k creator shares pages cs x y p.toNat q.toNat).table
    t.resolve creator .process = .ok { cs with record := creatorRecord cs.record shares } ∧
      t.resolve ⟨k.table.number .process, p, x.generation⟩ .process =
        .ok (taken (.process creator) x (startRecord k.table shares pages)) ∧
      t.resolve ⟨k.table.number .thread, q, y.generation⟩ .thread =
        .ok (taken (.process creator) y y.record) := by
  have hf := (pair_frame k creator shares pages cs x y p.toNat q.toNat).2.1
  have hn : ∀ u, k.table.number u =
      (pairState k creator shares pages cs x y p.toNat q.toNat).table.number u := fun u => by
    simp only [ObjectTable.number, ObjectTable.numberNat]; rw [hf]
  have hw := (pair_wellFormed hk h).1
  refine ⟨resolve_kept h.live hf ?_ rfl rfl, ?_, ?_⟩
  · rw [pair_slot? h, ite_eq_right (fun e => pair_ne h e.2), ite_eq_right (by simp),
      ite_eq_left ⟨rfl, rfl⟩]
  · rw [hn]
    exact resolve_slot (y := taken (.process creator) x (startRecord k.table shares pages)) hw rfl
      (by rw [pair_slot? h, ite_eq_left ⟨rfl, rfl⟩]) rfl
  · rw [hn]
    exact resolve_slot (y := taken (.process creator) y y.record) hw rfl
      (by rw [pair_slot? h, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]) rfl

theorem pair_occupies (h : PairFacts k creator shares pages cs x y p q) :
    Occupies k.table (pairState k creator shares pages cs x y p.toNat q.toNat).table := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.live
  obtain ⟨hx, hy⟩ := pair_vacant h (creatorRecord cs.record shares)
  have h₁ : Occupies k.table (k.table.setSlot .process creator.slot.toNat
      { cs with record := creatorRecord cs.record shares }) := occupies_setRecord hs ho rfl
  exact h₁.trans (occupies_takeTwo hx h.processFree hy h.threadFree _ _)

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

private theorem pairTable_creator (t : ObjectTable) {creator : ObjectRef} {p q : Nat}
    {cs x y : Slot} {a b : QuotaRecord} (hcp : creator.slot.toNat ≠ p) (a' : QuotaRecord) :
    (pairTable t creator p q cs x y a b).setSlot .process creator.slot.toNat
      { cs with record := a' } = pairTable t creator p q cs x y a' b := by
  unfold pairTable takeTwo
  rw [take_setSlot_ne _ _ _ (Or.inl (by simp)), take_setSlot_ne _ _ _ (Or.inr (Ne.symm hcp)),
    setSlot_setSlot]

private theorem pairTable_child (t : ObjectTable) {creator : ObjectRef} {p q : Nat}
    {cs x y : Slot} {a b : QuotaRecord} (b' : QuotaRecord) :
    (pairTable t creator p q cs x y a b).setSlot .process p (taken (.process creator) x b') =
      pairTable t creator p q cs x y a b' := by
  unfold pairTable takeTwo
  rw [take_setSlot_ne _ _ _ (Or.inl (by simp)), take_setSlot_self]

/-- The entries of `spawn` on the records of the creator and of the child, which charge the
creator before the splits. -/
private theorem spawnRecords {t : ObjectTable} {r : QuotaRecord} {s : Limits} {pages : UInt64}
    (hs : ∀ i, r.checkShare s i = .ok ()) (hi : pages.toNat ≤ s.loadedPages.toNat)
    (hc : r.check .capabilitySlots 2 = .ok ()) :
    r.charge .childProcesses 1 .ordinary = .ok (addUse r .childProcesses 1) ∧
      (addUse r .childProcesses 1).charge .capabilitySlots 2 .ordinary =
        .ok (addUse (addUse r .childProcesses 1) .capabilitySlots 2) ∧
      SplitItem.all.foldlM (fun (x : QuotaRecord × QuotaRecord) i => x.1.split x.2 i (s.get i))
          (addUse (addUse r .childProcesses 1) .capabilitySlots 2, startOf t) =
        .ok (addUse (creatorRecord r s) .capabilitySlots 2,
          SplitItem.all.foldl (raiseTo s) (startOf t)) ∧
      (SplitItem.all.foldl (raiseTo s) (startOf t)).charge .loadedPages pages .ordinary =
        .ok (startRecord t s pages) := by
  have h₁ := checkShare_iff.1 (hs .childProcesses)
  rw [ite_eq_left rfl] at h₁
  change (r.get .childProcesses).ordinary.toNat + s.childProcesses.toNat + 1 ≤
    (r.get .childProcesses).limit.toNat at h₁
  have hl := (r.get .childProcesses).limit.toNat_lt
  refine ⟨charge_iff.2 ⟨check_iff.2 ?_, rfl⟩, charge_iff.2 ⟨hc, rfl⟩,
    (splits_iff s _ _ _ _ (by decide) fun i _ => startOf_limit _ i).2 ⟨fun i _ => ?_, rfl⟩,
    charge_iff.2 ⟨check_iff.2 ?_, (startRecord_eq _ _ _).symm⟩⟩
  · rw [UInt64.toNat_one]; omega
  · have h := checkShare_iff.1 (hs i)
    cases i with
    | childProcesses =>
      show ((r.get .childProcesses).ordinary + 1).toNat + s.childProcesses.toNat ≤
        (r.get .childProcesses).limit.toNat
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega
    | _ => exact Nat.le_trans (Nat.le_add_right _ _) h
  · show (0 : UInt64).toNat + pages.toNat ≤ s.loadedPages.toNat
    rw [UInt64.toNat_zero, Nat.zero_add]; exact hi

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

private theorem spawn_run {k : Kernel} (ht : k.table.WellFormed) {creator : ObjectRef}
    {shares : Limits} {pages caps : UInt64} {cs x y : Slot} {p q : UInt32}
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
  obtain ⟨h₁, h₂, h₃, h₄⟩ := spawnRecords (t := k.table) h.share h.image hc
  simp only [Kernel.spawn, h.live, h.process, h.thread, ok_bind, hshare, hc,
    pair_stage hcp hs h.processVacant h.threadVacant,
    pair_process ht hcp _ h.processVacant h.processFree,
    pair_thread ht _ h.threadVacant h.threadFree, pair_creator hcp, h₁, h₂, Except.map,
    pair_splits hcp, h₃, pair_child hcp, h₄, charge_iff.2 ⟨hg, rfl⟩,
    pair_commit hs ho h.processVacant h.processFree h.threadVacant h.threadFree]
  rfl

private theorem spawn_held (l : List Held) {c p : Nat} (hcp : c ≠ p) (m n : Nat) :
    heldSet (heldSet (heldSet l c (·.add .capabilitySlots 2)) p (·.add .capabilitySlots m)) p
        (·.add .loadedPages n) =
      heldSet (heldSet (heldSet l p (·.add .loadedPages n)) c (·.add .capabilitySlots 2)) p
        (·.add .capabilitySlots m) := by
  rw [heldSet_comm l _ _ (Ne.symm hcp), heldSet_same, heldSet_same]; rfl

private theorem spawn_table {t : ObjectTable} {creator : ObjectRef} {cs x y : Slot} {p q : Nat}
    (hcp : creator.slot.toNat ≠ p) (a b a' b' : QuotaRecord) :
    pairTable t creator p q cs x y a' b' =
      ((pairTable t creator p q cs x y a b).setSlot .process creator.slot.toNat
        { cs with record := a' }).setSlot .process p (taken (.process creator) x b') := by
  rw [pairTable_creator _ hcp, pairTable_child]

private theorem spawn_fill {k : Kernel} {creator : ObjectRef} {shares : Limits}
    {pages caps : UInt64} {cs x y : Slot} {p q : UInt32}
    (h : PairFacts k creator shares pages cs x y p q) :
    spawnState k creator shares pages caps cs x y p.toNat q.toNat =
      fill (fill (pairState k creator shares pages cs x y p.toNat q.toNat) creator.slot.toNat 2)
        p.toNat caps := by
  have hcp := pair_ne h
  have hsc := pair_slot? h .process creator.slot.toNat
  rw [ite_eq_right (fun e => hcp e.2), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩] at hsc
  have hsp := fill_slot? (pairState k creator shares pages cs x y p.toNat q.toNat)
    creator.slot.toNat 2 .process p.toNat
  rw [ite_eq_right (fun e => hcp e.2.symm), pair_slot? h, ite_eq_left ⟨rfl, rfl⟩] at hsp
  refine kernel_ext ?_ ?_ ?_
  · rw [fill_table hsp, fill_table hsc]
    exact spawn_table hcp _ _ _ _
  · rw [fill_held hsp, fill_held hsc]
    simp only [spawnState, pairState, held_changeHeld]
    exact spawn_held _ hcp _ _
  · simp only [fill_rest]
    exact ⟨rfl, rfl, rfl⟩

/-- `spawn` gives the state of `occupyPair` with two capability slots of the creator and `caps`
of the child charged. -/
theorem spawn_of_occupy {k k' : Kernel} (ht : k.table.WellFormed) {creator r th : ObjectRef}
    {shares : Limits} {pages caps : UInt64}
    (h : occupyPair k creator shares pages = .ok (k', r, th))
    (hc : HasRoom k' creator.slot.toNat 2) (hg : HasRoom k' r.slot.toNat caps) :
    k.spawn creator shares pages caps false =
      .ok (fill (fill k' creator.slot.toNat 2) r.slot.toNat caps) := by
  obtain ⟨cs, x, y, p, q, hF, rfl, rfl, -⟩ := occupyPair_ok ht h
  have hsc := pair_slot? hF .process creator.slot.toNat
  rw [ite_eq_right (fun e => pair_ne hF e.2), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩] at hsc
  have hsp := pair_slot? hF .process p.toNat
  rw [ite_eq_left ⟨rfl, rfl⟩] at hsp
  have hc₂ := check_iff.1 (hc _ hsc)
  rw [spawn_run ht hF (check_iff.2 hc₂) (hg _ hsp), spawn_fill hF]

end Krepi.Proofs.Creation.OccupyLemmas
