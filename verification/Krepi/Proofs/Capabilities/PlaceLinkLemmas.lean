module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
public import Krepi.Proofs.Capabilities.CapUpdateLemmas
public import Krepi.Proofs.Capabilities.PlaceLemmas

/-!
# Capabilities: `State.place` with any parent

`State.place` writes the new entry, links it after the former last child of
its parent and as the last child of the parent, adds the count of its object
and charges one capability slot (`place_ok`, `place_after`). The two links
change no field of an entry but its four links (`linkPrev_core`,
`linkParent_core`), so for any parent `place` keeps the state well-formed
(`place_wellFormed`) and the five invariants that read no link
(`place_core`), adds one filled entry to the table of the process
(`place_filledIn`) and changes the object table by the charge alone
(`place_objects`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PlaceLinkLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapUpdateLemmas Krepi.Proofs.Capabilities.PlaceLemmas

/-! ## The steps of `place` -/

/-- The previous sibling of a new child of `parent`: the last child of a live
parent when it is live, else none. -/
def prevOf (s : State) (parent : EntryRef) : EntryRef :=
  match s.deref? parent with
  | some e => if s.live parent && s.live e.lastChild then e.lastChild else .none
  | none => .none

/-- Whether `parent` has a live first child. -/
def firstOf (s : State) (parent : EntryRef) : Bool :=
  (s.deref? parent).any fun e => s.live e.firstChild

/-- The former last child with the new entry `R` as its next sibling. -/
def linkPrev (R : EntryRef) (p : Entry) : Entry := { p with next := R }

/-- The parent with the new entry `R` as its last child, and as its first
child when it had no live first child. -/
def linkParent (R : EntryRef) (first : Bool) (p : Entry) : Entry :=
  { p with lastChild := R, firstChild := if first then p.firstChild else R }

theorem linkPrev_core (R : EntryRef) (x : Entry) : SameCore x (linkPrev R x) := sameCore_next x R

theorem linkParent_core (R : EntryRef) (b : Bool) (x : Entry) : SameCore x (linkParent R b x) :=
  sameCore_children x R _

/-- The state of `place` before the count and the charge: the new entry and
the two links. -/
def linked (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (parent : EntryRef) : State :=
  ((s.setEntry proc.slot.toNat i (placed s proc i c (prevOf s parent))).update (prevOf s parent)
    (linkPrev (refAt proc i (s.view proc i).generation))).update parent
    (linkParent (refAt proc i (s.view proc i).generation) (firstOf s parent))

section Place

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability} {parent R : EntryRef}

theorem place_ok (h : s.place proc i c parent = .ok (s', R)) :
    R = refAt proc i (s.view proc i).generation ∧
      ((linked s proc i c parent).addCount c.object c.kind).charge proc.slot.toNat = .ok s' := by
  unfold State.place at h
  simp only at h
  rw [cap_bind_ok] at h
  obtain ⟨s4, h4, h⟩ := h
  rw [cap_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, h4⟩

@[simp] theorem linked_objects : (linked s proc i c parent).objects = s.objects := by
  simp [linked]

@[simp] theorem linked_counts : (linked s proc i c parent).counts = s.counts := by
  simp [linked]

theorem addCount_counts_congr {t : State} (h : t.counts = s.counts) (r : ObjectRef) (k : Kind) :
    (t.addCount r k).counts = (s.addCount r k).counts := by
  unfold State.addCount
  split
  · exact h
  · split
    · simp [State.setCount, State.countAt, h]
    · exact h

/-- The state after `place`: the tables of `linked`, the counts with the
object counted and one capability slot charged. -/
theorem place_after (h : s.place proc i c parent = .ok (s', R)) :
    R = refAt proc i (s.view proc i).generation ∧
      s'.tables = (linked s proc i c parent).tables ∧
      s'.counts = (s.addCount c.object c.kind).counts ∧
      ∃ sl r', s.objects.slot? .process proc.slot.toNat = some sl ∧
        sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
        s'.objects = s.objects.setSlot .process proc.slot.toNat { sl with record := r' } := by
  obtain ⟨hR, h4⟩ := place_ok h
  obtain ⟨sl, r', hsl, hr, rfl⟩ := charge_ok h4
  refine ⟨hR, by simp, addCount_counts_congr linked_counts _ _, sl, r', by simpa using hsl, hr,
    by simp⟩

/-- The object table after `place`: one capability slot charged on the
record of the process slot of the table. -/
theorem place_objects (h : s.place proc i c parent = .ok (s', R)) :
    ∃ sl r', s.objects.slot? .process proc.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process proc.slot.toNat { sl with record := r' } :=
  (place_after h).2.2.2

theorem place_counts (h : s.place proc i c parent = .ok (s', R)) :
    s'.counts = (s.addCount c.object c.kind).counts :=
  (place_after h).2.2.1

end Place

section Shape

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability} {parent R : EntryRef}

/-- The entry that `place` writes is shaped. -/
theorem placed_shaped (hw : s.WellFormed) {e₀ : Entry} (h0 : s.entry? proc.slot.toNat i = some e₀)
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (hr : c.rights.toNat ≠ 0 ∧ Rights.holds (kindRights c.kind) c.rights.toNat = true)
    (hpath : c.path.length ≤ MAX_DEPTH) (hb : c.badge = 0 ∨ c.kind = .endpoint ∨ c.kind = .reply)
    (prev : EntryRef) : (placed s proc i c prev).shaped = true := by
  obtain ⟨g1, g2⟩ := view_generation hw h0
  have hf := placed_filled (s := s) (proc := proc) (i := i) hcs prev
  have hnr : c.state ≠ .retired := by rcases hcs with h | h | h <;> rw [h] <;> decide
  unfold Entry.shaped
  rw [hf]
  simp only [placed, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, ite_true]
  refine ⟨⟨⟨decide_eq_true g1, decide_eq_true g2⟩, Or.inl hnr⟩,
    ⟨⟨hr.1, hr.2⟩, decide_eq_true hpath⟩, ?_⟩
  rcases hb with hb | hb | hb
  · exact Or.inl (Or.inl hb)
  · exact Or.inl (Or.inr hb)
  · exact Or.inr hb

/-- `place` keeps the state well-formed, for any parent. -/
theorem place_wellFormed (hw : s.WellFormed) (ha : s.alive proc) (hi : i < s.slots)
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (hr : c.rights.toNat ≠ 0 ∧ Rights.holds (kindRights c.kind) c.rights.toNat = true)
    (hpath : c.path.length ≤ MAX_DEPTH) (hb : c.badge = 0 ∨ c.kind = .endpoint ∨ c.kind = .reply)
    (h : s.place proc i c parent = .ok (s', R)) : s'.WellFormed := by
  obtain ⟨-, ht, hc, sl, r', -, -, ho⟩ := place_after h
  obtain ⟨e₀, h0⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw (alive_lt hw ha) hi)
  have hsh := placed_shaped hw h0 hcs hr hpath hb (prevOf s parent)
  have hl : (linked s proc i c parent).WellFormed :=
    update_wellFormed' (linkParent_core _ _)
      (update_wellFormed' (linkPrev_core _) (wellFormed_setEntry hw proc.slot.toNat i hsh))
  refine wellFormed_of hl ht ?_ ?_
  · rw [ho]; simp
  · intro q; rw [hc, addCount_length]; simp

theorem state_ext {a b : State} (h1 : a.objects = b.objects) (h2 : a.tables = b.tables)
    (h3 : a.counts = b.counts) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

theorem update_tables_congr {u v : State} (h : u.tables = v.tables) (q : EntryRef)
    (f : Entry → Entry) : (u.update q f).tables = (v.update q f).tables := by
  unfold State.update
  rw [deref?_of_tables h, live_of_tables h]
  split
  · split
    · simp [State.setEntry, h]
    · exact h
  · exact h

/-- The state after `place`: the two links on the state of the new entry
with the counts and the object table after `place`. -/
theorem place_eq (h : s.place proc i c parent = .ok (s', R)) :
    s' = (({ s' with tables := (s.setEntry proc.slot.toNat i
        (placed s proc i c (prevOf s parent))).tables } : State).update (prevOf s parent)
        (linkPrev R)).update parent (linkParent R (firstOf s parent)) := by
  obtain ⟨hR, hT, -⟩ := place_after h
  subst hR
  refine state_ext (by simp) ?_ (by simp)
  rw [hT, linked]
  apply update_tables_congr
  apply update_tables_congr
  rfl

/-- `place` keeps the five invariants that read no link, for any parent. -/
theorem place_core (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (hres : ∃ sl, s.objects.resolve c.object (objectKind c.kind) = .ok sl)
    (h : s.place proc i c parent = .ok (s', R)) :
    s'.EpochsMatch ∧ s'.ObjectsFresh ∧ s'.Counted ∧ s'.UsageCovers ∧ s'.MarksShaped := by
  obtain ⟨-, -, hcnt, sl, r', hsl, hr', ho⟩ := place_after h
  obtain ⟨hE, hO, hC, hU, hM⟩ :=
    PlaceLemmas.place_core hw hh ha hi ht hcs hres (prevOf s parent)
      (u := { s' with tables := (s.setEntry proc.slot.toNat i
        (placed s proc i c (prevOf s parent))).tables }) rfl hcnt hsl hr' ho
  rw [place_eq h]
  have h1 := linkParent_core R (firstOf s parent)
  have h2 := linkPrev_core R
  exact ⟨update_epochsMatch h1 (update_epochsMatch h2 hE),
    update_objectsFresh h1 (update_objectsFresh h2 hO), update_counted h1 (update_counted h2 hC),
    update_usageCovers h1 (update_usageCovers h2 hU),
    update_marksShaped h1 (update_marksShaped h2 hM)⟩

/-- The filled entries of each table after `place`, for any parent: one more
in the table of the process. -/
theorem place_filledIn (hw : s.WellFormed) (he : s.EpochsMatch) (ha : s.alive proc)
    (hi : i < s.slots) (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (h : s.place proc i c parent = .ok (s', R)) (q : Nat) : s'.filledIn q = s.filledIn q + if q = proc.slot.toNat then 1 else 0 := by
  obtain ⟨-, hT, -⟩ := place_after h
  rw [filledIn_of_tables hT, linked, update_filledIn' (linkParent_core _ _),
    update_filledIn' (linkPrev_core _), placed_filledIn hw he ha hi ht hcs]

end Shape

end Krepi.Proofs.Capabilities.PlaceLinkLemmas
