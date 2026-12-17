module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: frames of the invariants

Which parts of the state each invariant reads, and that a change of the
other parts keeps it:

- `State.LinksMatch`, `ChildrenListed`, `PathsMatch`, `Attenuated`,
  `RefsFresh`, `MarksShaped` and `MovesMatch` read the tables alone
  (`*_of_tables`), as do `live`, `entryOf`, `nearest`, `chainFrom`,
  `filledCount` and `filledIn`;
- `State.EpochsMatch` and `ObjectsFresh` read the tables and the states and
  generations of the slots of the object table, and `Counted` those and the
  counts: an object table with the same capacities, pool numbers and slot
  states and generations (`SameSlots`), such as a new quota record of a
  process slot (`sameSlots_setRecord`), keeps them (`epochsMatch_sameSlots`,
  `objectsFresh_sameSlots`, `counted_sameSlots`);
- `State.UsageCovers` reads the tables and the quota records of the process
  slots;
- the quota entries on a state (`withRecord_ok`, `charge_ok`, `credit_ok`)
  and the counts (`countAt_setCount`, `countAt_addCount`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapFrameLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord ObjectError)
open Krepi.Proofs.Capabilities.CapTableLemmas

/-! ## Invariants that read the tables alone -/

theorem entry?_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.entry? = s.entry? := by
  funext p i; simp [State.entry?, h]

theorem deref?_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.deref? = s.deref? := by
  funext q; simp [State.deref?, entry?_of_tables h]

theorem live_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.live = s.live := by
  funext q; simp [State.live, deref?_of_tables h]

theorem entryOf_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.entryOf = s.entryOf := by
  funext q; simp [State.entryOf, deref?_of_tables h]

theorem liveOrNone_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.liveOrNone = s.liveOrNone := by
  funext q; simp [State.liveOrNone, live_of_tables h]

theorem nearest_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.nearest = s.nearest := by
  funext q; simp [State.nearest, live_of_tables h]

theorem filledCount_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.filledCount = s.filledCount := by
  simp [State.filledCount, h]

theorem cells_of_tables {s s' : State} (ht : s'.tables = s.tables) : s'.cells = s.cells := by
  unfold State.cells; rw [ht]

theorem chainFrom_of_tables {s s' : State} (h : s'.tables = s.tables) (q : EntryRef) (n : Nat) :
    s'.chainFrom q n = s.chainFrom q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [State.chainFrom, live_of_tables h, entryOf_of_tables h, ih]

theorem linkOk_of_tables {s s' : State} (h : s'.tables = s.tables) : s'.linkOk = s.linkOk := by
  funext c
  simp only [State.linkOk, liveOrNone_of_tables h, live_of_tables h, entryOf_of_tables h,
    nearest_of_tables h, filledCount_of_tables h, chainFrom_of_tables h]

theorem childrenOk_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.childrenOk = s.childrenOk := by
  funext c
  simp only [State.childrenOk, State.children, State.childrenOf, State.filledCells,
    cells_of_tables h, entryOf_of_tables h, nearest_of_tables h, filledCount_of_tables h,
    chainFrom_of_tables h]

theorem linksMatch_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.LinksMatch ↔ s.LinksMatch := by
  simp only [State.LinksMatch, cells_of_tables h, linkOk_of_tables h]

theorem childrenListed_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.ChildrenListed ↔ s.ChildrenListed := by
  simp only [State.ChildrenListed, cells_of_tables h, childrenOk_of_tables h]

theorem pathsMatch_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.PathsMatch ↔ s.PathsMatch := by
  obtain ⟨o', t', c'⟩ := s'; cases h; exact Iff.rfl

theorem attenuated_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.Attenuated ↔ s.Attenuated := by
  obtain ⟨o', t', c'⟩ := s'; cases h; exact Iff.rfl

theorem refsFresh_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.RefsFresh ↔ s.RefsFresh := by
  obtain ⟨o', t', c'⟩ := s'; cases h; exact Iff.rfl

theorem marksShaped_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.MarksShaped ↔ s.MarksShaped := by
  obtain ⟨o', t', c'⟩ := s'; cases h; exact Iff.rfl

theorem movesMatch_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.MovesMatch ↔ s.MovesMatch := by
  obtain ⟨o', t', c'⟩ := s'; cases h; exact Iff.rfl

theorem filledIn_of_tables {s s' : State} (h : s'.tables = s.tables) :
    s'.filledIn = s.filledIn := by
  funext p; simp [State.filledIn, h]

/-- A state with the tables of a well-formed one, the same capacities and
counts of the same lengths is well-formed. -/
theorem wellFormed_of {s s' : State} (hw : s.WellFormed) (ht : s'.tables = s.tables)
    (hc : s'.objects.caps = s.objects.caps)
    (hl : ∀ q, (s'.counts.get q).length = (s.counts.get q).length) : s'.WellFormed := by
  have hs : s'.slots = s.slots := by simp [State.slots, hc]
  have hcap : ∀ q, s'.objects.capacity q = s.objects.capacity q := by
    simp [ObjectTable.capacity, hc]
  refine ⟨hs ▸ hw.1, by rw [ht, hcap]; exact hw.2.1, fun t htm => by
    rw [hs]; exact hw.2.2.1 t (ht ▸ htm), fun q hq => by rw [hl, hcap]; exact hw.2.2.2.1 q hq,
    fun c hc' => hw.2.2.2.2 c (cells_of_tables ht ▸ hc')⟩

/-! ## Object tables with the same slots -/

/-- Two object tables with the same capacities, pool numbers, and states and
generations of every slot; their quota records may differ. -/
def SameSlots (o o' : ObjectTable) : Prop :=
  o'.caps = o.caps ∧ o'.first = o.first ∧
    ∀ q j, (o'.slot? q j).map (fun x => (x.state, x.generation)) =
      (o.slot? q j).map (fun x => (x.state, x.generation))

theorem sameSlots_refl (o : ObjectTable) : SameSlots o o := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem SameSlots.trans {o o' o'' : ObjectTable} (h : SameSlots o o') (h' : SameSlots o' o'') :
    SameSlots o o'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun q j => (h'.2.2 q j).trans (h.2.2 q j)⟩

/-- A new quota record of a slot keeps the slots. -/
theorem sameSlots_setRecord {o : ObjectTable} {p : Pool} {i : Nat} {sl : Slot}
    (hs : o.slot? p i = some sl) (r : QuotaRecord) :
    SameSlots o (o.setSlot p i { sl with record := r }) := by
  refine ⟨by simp, by simp, fun q j => ?_⟩
  rw [Krepi.Proofs.Objects.slot?_setSlot]
  split
  · rename_i h; obtain ⟨rfl, rfl, -⟩ := h; simp [hs]
  · rfl

theorem SameSlots.capacity {o o' : ObjectTable} (h : SameSlots o o') (q : Pool) :
    o'.capacity q = o.capacity q := by
  simp [ObjectTable.capacity, h.1]

theorem SameSlots.numberNat {o o' : ObjectTable} (h : SameSlots o o') (q : Pool) :
    o'.numberNat q = o.numberNat q := by
  simp [ObjectTable.numberNat, h.2.1]

theorem SameSlots.slot? {o o' : ObjectTable} (h : SameSlots o o') {q : Pool} {j : Nat}
    {x : Slot} (hx : o.slot? q j = some x) :
    ∃ x', o'.slot? q j = some x' ∧ x'.state = x.state ∧ x'.generation = x.generation := by
  have := h.2.2 q j
  rw [hx] at this
  cases h' : o'.slot? q j with
  | none => rw [h'] at this; cases this
  | some x' =>
    rw [h'] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨x', rfl, this.1, this.2⟩

theorem SameSlots.slot?_none {o o' : ObjectTable} (h : SameSlots o o') {q : Pool} {j : Nat}
    (hx : o.slot? q j = none) : o'.slot? q j = none := by
  have := h.2.2 q j
  rw [hx] at this
  cases h' : o'.slot? q j with
  | none => rfl
  | some x' => rw [h'] at this; cases this

/-- The successful outcome of a resolution, as a Boolean. -/
def resolves (o : ObjectTable) (r : ObjectRef) (k : Kind) : Bool :=
  match o.resolve r k with
  | .ok _ => true
  | .error _ => false

theorem resolves_iff {o : ObjectTable} {r : ObjectRef} {k : Kind} :
    resolves o r k = true ↔ ∃ sl, o.resolve r k = .ok sl := by
  unfold resolves
  split <;> simp_all

theorem slot_liveAt_congr {x x' : Slot} (hs : x'.state = x.state) (hg : x'.generation = x.generation)
    (g : UInt64) : x'.liveAt g = x.liveAt g := by
  simp [Slot.liveAt, Slot.owner?, hs, hg]

theorem slot_isFree_congr {x x' : Slot} (hs : x'.state = x.state) : x'.isFree = x.isFree := by
  simp [Slot.isFree, hs]

theorem resolves_sameSlots {o o' : ObjectTable} (h : SameSlots o o') (r : ObjectRef) (k : Kind) :
    resolves o' r k = resolves o r k := by
  unfold resolves ObjectTable.resolve
  cases hk : k.pool? with
  | none => rfl
  | some q =>
    simp only [h.numberNat]
    by_cases hn : o.numberNat q = r.pool.toNat
    · simp only [hn, ne_eq, not_true_eq_false, ite_false]
      cases hx : o.slot? q r.slot.toNat with
      | none => simp only [h.slot?_none hx]
      | some x =>
        obtain ⟨x', hx', hs, hg⟩ := h.slot? hx
        simp only [hx', slot_liveAt_congr hs hg]
        by_cases hl : x.liveAt r.generation = true <;> simp [hl]
    · simp only [hn, ne_eq, not_false_eq_true, ite_true]

theorem match_resolve_eq (o : ObjectTable) (r : ObjectRef) (k : Kind) :
    (match o.resolve r k with
      | .ok _ => true
      | .error _ => false) = resolves o r k := rfl

/-- The epochs read the states and generations of the process slots. -/
theorem epochOk_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects) (c : Cell) :
    s'.epochOk c = s.epochOk c := by
  unfold State.epochOk
  cases hx : s.objects.slot? .process c.process with
  | none => rw [h.slot?_none hx]
  | some x =>
    obtain ⟨x', hx', hs, hg⟩ := h.slot? hx
    rw [hx']
    simp only [hg, slot_isFree_congr hs, slot_liveAt_congr hs hg]

theorem objectFresh_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects) (e : Entry) :
    s'.objectFresh e = s.objectFresh e := by
  unfold State.objectFresh
  cases hk : (objectKind e.kind).pool? with
  | none => rfl
  | some q =>
    simp only [h.numberNat]
    cases hx : s.objects.slot? q e.object.slot.toNat with
    | none => rw [h.slot?_none hx]
    | some x =>
      obtain ⟨x', hx', hs, hg⟩ := h.slot? hx
      rw [hx']
      simp only [hg, slot_isFree_congr hs]

theorem countsFor_eq (s : State) (q : Pool) (i : Nat) (e : Entry) :
    s.countsFor q i e = (e.filled && e.kind != .reply && e.kind.pool? == some q &&
      e.object.slot.toNat == i && resolves s.objects e.object e.kind) := rfl

theorem countsFor_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects) (q : Pool) (i : Nat)
    (e : Entry) : s'.countsFor q i e = s.countsFor q i e := by
  unfold State.countsFor
  congr 1
  exact resolves_sameSlots h e.object e.kind

theorem epochsMatch_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects)
    (ht : s'.tables = s.tables) (he : s.EpochsMatch) : s'.EpochsMatch := by
  intro c hc
  rw [epochOk_sameSlots h]
  exact he c (by unfold State.cells at hc ⊢; rw [← ht]; exact hc)

theorem objectsFresh_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects)
    (ht : s'.tables = s.tables) (he : s.ObjectsFresh) : s'.ObjectsFresh := by
  intro c hc hf
  rw [objectFresh_sameSlots h]
  exact he c (cells_of_tables ht ▸ hc) hf

theorem holders_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects)
    (ht : s'.tables = s.tables) (q : Pool) (i : Nat) : s'.holders q i = s.holders q i := by
  rw [holders_eq, holders_eq, ht]
  congr 1
  apply List.map_congr_left
  intro t _
  apply List.countP_congr
  intro e _
  rw [countsFor_sameSlots h]

/-- `Counted` on an object table with the same slots and counts that change by
the holders. -/
theorem counted_sameSlots {s s' : State} (h : SameSlots s.objects s'.objects)
    (ht : s'.tables = s.tables) (hc : s'.counts = s.counts) (he : s.Counted) : s'.Counted := by
  intro q hq i hi
  rw [holders_sameSlots h ht, h.capacity] at *
  have := he q hq i hi
  simp only [State.countAt, hc] at this ⊢
  exact this

/-! ## Quota entries on the state -/

theorem withRecord_ok {s s' : State} {p : Nat}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (h : s.withRecord p f = .ok s') :
    ∃ sl r', s.objects.slot? .process p = some sl ∧ f sl.record = .ok r' ∧
      s' = { s with objects := s.objects.setSlot .process p { sl with record := r' } } := by
  unfold State.withRecord at h
  split at h
  · rename_i sl hsl
    split at h
    · rename_i r' hr
      simp only [Except.ok.injEq] at h
      exact ⟨sl, r', hsl, hr, h.symm⟩
    · cases h
  · cases h

theorem charge_ok {s s' : State} {p : Nat} (h : s.charge p = .ok s') :
    ∃ sl r', s.objects.slot? .process p = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s' = { s with objects := s.objects.setSlot .process p { sl with record := r' } } :=
  withRecord_ok h

theorem credit_ok {s s' : State} {p : Nat} (h : s.credit p = .ok s') :
    ∃ sl r', s.objects.slot? .process p = some sl ∧
      sl.record.credit .capabilitySlots 1 .ordinary = .ok r' ∧
      s' = { s with objects := s.objects.setSlot .process p { sl with record := r' } } :=
  withRecord_ok h

/-- The record of a process slot after a quota entry on the state. -/
theorem record_withRecord {s s' : State} {p : Nat}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (h : s.withRecord p f = .ok s') (j : Nat) :
    ∃ sl r', s.objects.slot? .process p = some sl ∧ f sl.record = .ok r' ∧
      (s'.objects.slot? .process j).map (·.record) =
        if j = p then some r' else (s.objects.slot? .process j).map (·.record) := by
  obtain ⟨sl, r', hsl, hr, rfl⟩ := withRecord_ok h
  refine ⟨sl, r', hsl, hr, ?_⟩
  simp only
  rw [Krepi.Proofs.Objects.slot?_setSlot]
  by_cases hj : j = p
  · subst hj; simp [hsl]
  · simp [hj]

theorem sameSlots_withRecord {s s' : State} {p : Nat}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (h : s.withRecord p f = .ok s') :
    SameSlots s.objects s'.objects ∧ s'.tables = s.tables ∧ s'.counts = s.counts := by
  obtain ⟨sl, r', hsl, -, rfl⟩ := withRecord_ok h
  exact ⟨sameSlots_setRecord hsl r', rfl, rfl⟩

/-! ## Counts -/

theorem countAt_setCount (s : State) (q : Pool) (i n : Nat) (q' : Pool) (j : Nat) :
    (s.setCount q i n).countAt q' j =
      if q' = q ∧ j = i ∧ i < (s.counts.get q).length then n else s.countAt q' j := by
  simp only [State.countAt, State.setCount, List.getD_eq_getElem?_getD,
    Krepi.Proofs.Objects.perPool_get_set]
  by_cases hq : q' = q
  · subst hq
    simp only [ite_true, true_and, List.getElem?_set]
    by_cases hj : j = i
    · subst hj
      by_cases hl : j < (s.counts.get q').length <;> simp [hl]
    · simp [hj, Ne.symm hj]
  · simp [hq]

@[simp] theorem setCount_tables (s : State) (q : Pool) (i n : Nat) :
    (s.setCount q i n).tables = s.tables := rfl

@[simp] theorem setCount_objects (s : State) (q : Pool) (i n : Nat) :
    (s.setCount q i n).objects = s.objects := rfl

theorem setCount_length (s : State) (q : Pool) (i n : Nat) (q' : Pool) :
    ((s.setCount q i n).counts.get q').length = (s.counts.get q').length := by
  simp only [State.setCount, Krepi.Proofs.Objects.perPool_get_set]
  split <;> simp_all

@[simp] theorem addCount_tables (s : State) (r : ObjectRef) (k : Kind) :
    (s.addCount r k).tables = s.tables := by
  unfold State.addCount; split <;> (try split) <;> rfl

@[simp] theorem addCount_objects (s : State) (r : ObjectRef) (k : Kind) :
    (s.addCount r k).objects = s.objects := by
  unfold State.addCount; split <;> (try split) <;> rfl

theorem addCount_length (s : State) (r : ObjectRef) (k : Kind) (q' : Pool) :
    ((s.addCount r k).counts.get q').length = (s.counts.get q').length := by
  unfold State.addCount; split
  · rfl
  · split
    · exact setCount_length _ _ _ _ _
    · rfl

theorem countAt_addCount (s : State) (r : ObjectRef) (k : Kind) (q : Pool) (j : Nat) :
    (s.addCount r k).countAt q j =
      s.countAt q j + if k ≠ .reply ∧ k.pool? = some q ∧ j = r.slot.toNat ∧
        r.slot.toNat < (s.counts.get q).length then 1 else 0 := by
  unfold State.addCount
  split
  · simp
  · rename_i hk
    split
    · rename_i q' hq'
      rw [countAt_setCount]
      by_cases h : q = q' ∧ j = r.slot.toNat ∧ r.slot.toNat < (s.counts.get q').length
      · obtain ⟨rfl, rfl, hl⟩ := h
        simp [hl, hq']
        exact hk
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
        have : ¬ (k ≠ .reply ∧ k.pool? = some q ∧ j = r.slot.toNat ∧
            r.slot.toNat < (s.counts.get q).length) := by
          rintro ⟨-, h1, h2, h3⟩
          rw [hq'] at h1; cases h1; exact h ⟨rfl, h2, h3⟩
        simp [this]
    · rename_i hn
      have : ¬ (k ≠ .reply ∧ k.pool? = some q ∧ j = r.slot.toNat ∧
          r.slot.toNat < (s.counts.get q).length) := by
        rintro ⟨-, h1, -⟩; rw [hn] at h1; cases h1
      simp [this]

end Krepi.Proofs.Capabilities.CapFrameLemmas
