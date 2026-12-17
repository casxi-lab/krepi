module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
public import Krepi.Proofs.Capabilities.CapFillLemmas

/-!
# Capabilities: `State.place` of a root entry

`State.place` fills a slot of a table, links the new entry as the last child
of its parent, adds one to the count of its object and charges one
capability slot. With the parent none, as `install` calls it, it writes the
new entry alone (`placeRoot_ok`), and on the premises that `install`
establishes before it, it keeps the state well-formed
(`placeRoot_wellFormed`) and every functional invariant (`placeRoot_holds`).
For any parent, the new entry, the count and the charge keep the five
invariants that read no link (`place_core`) and add one filled entry to the
table of the process (`placed_filledIn`).
The composed layer reads how it changes the filled entries of each table
(`placeRoot_filledIn`), the object table (`placeRoot_objects`: one charge of
one capability slot on the record of the process slot of the table) and the
counts (`placeRoot_counts`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PlaceLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapLinkLemmas
open Krepi.Proofs.Capabilities.CapFillLemmas

/-- The entry that `place` writes into slot `i` of the table of `proc` for
the capability `c` with the previous sibling `prev`. -/
def placed (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (prev : EntryRef) : Entry :=
  ⟨c.state, (s.view proc i).generation, proc.generation, c.kind, c.rights, .clear, c.object,
    c.badge, .none, c.path, prev, .none, .none, .none⟩

@[simp] theorem placed_kind (s : State) (proc : ObjectRef) (i : Nat) (c : Capability)
    (prev : EntryRef) : (placed s proc i c prev).kind = c.kind := rfl

@[simp] theorem placed_object (s : State) (proc : ObjectRef) (i : Nat) (c : Capability)
    (prev : EntryRef) : (placed s proc i c prev).object = c.object := rfl

/-- `place` with the parent none writes the new entry alone, adds the count
and charges one capability slot. -/
theorem placeRoot_ok {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability} {R : EntryRef}
    (h : s.place proc i c .none = .ok (s', R)) :
    R = refAt proc i (s.view proc i).generation ∧
      ((s.setEntry proc.slot.toNat i (placed s proc i c .none)).addCount c.object c.kind).charge
        proc.slot.toNat = .ok s' := by
  unfold State.place at h
  cases hd : s.deref? EntryRef.none <;>
    simp only [hd, not_live_none, Bool.false_and, Bool.false_eq_true, ite_false] at h <;>
    rw [update_of_not_live _ (not_live_none _), update_of_not_live _ (not_live_none _),
      cap_bind_ok] at h <;>
  · obtain ⟨s4, h4, h⟩ := h
    rw [cap_pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, h4⟩

/-- The process slot of a live process. -/
theorem alive_slot {s : State} {proc : ObjectRef} (ha : s.alive proc) :
    ∃ sl, s.objects.slot? .process proc.slot.toNat = some sl ∧ sl.liveAt proc.generation = true := by
  obtain ⟨sl, h⟩ := ha
  obtain ⟨q, hq, -, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok h
  cases hq
  exact ⟨sl, hs, hl⟩

theorem alive_lt {s : State} (hw : s.WellFormed) {proc : ObjectRef} (ha : s.alive proc) :
    proc.slot.toNat < s.tables.length := by
  obtain ⟨sl, hs, -⟩ := alive_slot ha
  have := (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1
  rw [hw.2.1]; exact this

/-- The view of a slot by a process: the entry when its epoch is the
generation of the process, else empty at generation 1. -/
theorem view_eq {s : State} {proc : ObjectRef} {i : Nat} {e₀ : Entry}
    (h : s.entry? proc.slot.toNat i = some e₀) :
    s.view proc i = if e₀.epoch = proc.generation then e₀ else .cleared .empty 1 proc.generation := by
  unfold State.view; rw [h]; simp

theorem checkTarget_ok {s : State} {proc : ObjectRef} {i : Nat} (h : s.checkTarget proc i = .ok ()) :
    (s.view proc i).filled = false ∧ (s.view proc i).state ≠ .retired := by
  simp only [State.checkTarget] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩

theorem shaped_generation {e : Entry} (h : e.shaped = true) :
    1 ≤ e.generation.toNat ∧ e.generation.toNat ≤ TABLE_GENERATION_MAX := by
  simp only [Entry.shaped, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- The generation of the view of a slot of a well-formed state is from 1 to
$2^{48} - 1$. -/
theorem view_generation {s : State} (hw : s.WellFormed) {proc : ObjectRef} {i : Nat}
    {e₀ : Entry} (h : s.entry? proc.slot.toNat i = some e₀) :
    1 ≤ (s.view proc i).generation.toNat ∧
      (s.view proc i).generation.toNat ≤ TABLE_GENERATION_MAX := by
  rw [view_eq h]
  split
  · exact shaped_generation (hw.2.2.2.2 _ (mk_mem_cells.2 h))
  · simp [Entry.cleared, TABLE_GENERATION_MAX]

/-- The premises of `place` give a fill of the slot. -/
theorem placeFill {s : State} (hw : s.WellFormed) (he : s.EpochsMatch) {proc : ObjectRef}
    (ha : s.alive proc) {i : Nat} (hi : i < s.slots) (ht : s.checkTarget proc i = .ok ())
    {c : Capability}
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove) (prev : EntryRef) :
    Fill s proc.slot.toNat i (placed s proc i c prev) (refAt proc i (s.view proc i).generation) := by
  have hp := alive_lt hw ha
  obtain ⟨sl, hsl, hlv⟩ := alive_slot ha
  obtain ⟨e₀, h⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw hp hi)
  obtain ⟨hvf, hvr⟩ := checkTarget_ok ht
  have hg := view_generation hw h
  have hep := he _ (mk_mem_cells.2 h)
  simp only [State.epochOk, hsl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at hep
  rw [Krepi.Proofs.Objects.liveAt_iff] at hlv
  have hsg := hlv.2
  refine ⟨hw, ⟨e₀, h, ?_, ?_⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · -- the old entry is not filled
    rw [view_eq h] at hvf
    split at hvf
    · exact hvf
    · rename_i hne
      cases hfl : e₀.filled
      · rfl
      · have : sl.liveAt e₀.epoch = true := by simpa [hfl] using hep.2
        rw [Krepi.Proofs.Objects.liveAt_iff] at this
        exact absurd (this.2.symm.trans hsg) hne
  · -- its epoch
    rw [view_eq h] at hvf hvr ⊢
    by_cases hne : e₀.epoch = proc.generation
    · simp only [hne, ite_true] at hvf hvr ⊢
      right
      refine ⟨by simp [refAt], by simp [refAt], ?_⟩
      unfold Entry.filled at hvf
      cases hst : e₀.state <;> simp_all
    · left
      simp only [refAt]
      rcases hep.1 with h1 | ⟨h1, -⟩
      · rw [← hsg]; exact h1
      · exact absurd (h1.trans hsg) hne
  · rcases hcs with h | h | h <;> simp [placed, Entry.filled, h]
  · simp [refAt]
  · simp only [refAt]
    exact toNat_ofNat16 (Nat.lt_of_lt_of_le hi hw.1)
  · simp only [refAt, EntryRef.isNone, beq_eq_false_iff_ne, ne_eq]
    intro h0; rw [h0] at hg; simp at hg

/-! ## The state after `place` of a root entry -/

section After

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability} {R : EntryRef}

theorem placeRoot_after (h : s.place proc i c .none = .ok (s', R)) :
    R = refAt proc i (s.view proc i).generation ∧
      s'.tables = (s.setEntry proc.slot.toNat i (placed s proc i c .none)).tables ∧
      s'.counts = (s.addCount c.object c.kind).counts ∧
      ∃ sl r', s.objects.slot? .process proc.slot.toNat = some sl ∧
        sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
        s'.objects = s.objects.setSlot .process proc.slot.toNat { sl with record := r' } := by
  obtain ⟨hR, h4⟩ := placeRoot_ok h
  obtain ⟨sl, r', hsl, hr, rfl⟩ := charge_ok h4
  refine ⟨hR, by simp, ?_, sl, r', by simpa using hsl, hr, by simp⟩
  simp only
  unfold State.addCount
  split
  · rfl
  · split <;> rfl

/-- The object table after `place`: one capability slot charged on the
record of the process slot of the table. -/
theorem placeRoot_objects (h : s.place proc i c .none = .ok (s', R)) :
    ∃ sl r', s.objects.slot? .process proc.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process proc.slot.toNat { sl with record := r' } :=
  (placeRoot_after h).2.2.2

theorem placeRoot_counts (h : s.place proc i c .none = .ok (s', R)) :
    s'.counts = (s.addCount c.object c.kind).counts :=
  (placeRoot_after h).2.2.1

theorem placed_filled (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (prev : EntryRef) : (placed s proc i c prev).filled = true := by
  rcases hcs with h | h | h <;> simp [placed, Entry.filled, h]

/-- `place` of a root entry keeps the state well-formed. -/
theorem placeRoot_wellFormed (hw : s.WellFormed) (ha : s.alive proc) (hi : i < s.slots)
    (hcs : c.state = .usable ∨ c.state = .reservedCopy)
    (hr : c.rights.toNat ≠ 0 ∧ Rights.holds (kindRights c.kind) c.rights.toNat = true)
    (hpath : c.path.length ≤ MAX_DEPTH) (hb : c.badge = 0 ∨ c.kind = .endpoint ∨ c.kind = .reply)
    (h : s.place proc i c .none = .ok (s', R)) : s'.WellFormed := by
  obtain ⟨-, ht, hc, sl, r', -, -, ho⟩ := placeRoot_after h
  obtain ⟨e₀, h0⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw (alive_lt hw ha) hi)
  have hsh : (placed s proc i c .none).shaped = true := by
    obtain ⟨g1, g2⟩ := view_generation hw h0
    have hf := placed_filled (s := s) (proc := proc) (i := i) (hcs.imp_right Or.inl) .none
    have hnr : c.state ≠ .retired := by rcases hcs with h | h <;> rw [h] <;> decide
    unfold Entry.shaped
    rw [hf]
    simp only [placed, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, ite_true]
    refine ⟨⟨⟨decide_eq_true g1, decide_eq_true g2⟩, Or.inl hnr⟩,
      ⟨⟨hr.1, hr.2⟩, decide_eq_true hpath⟩, ?_⟩
    rcases hb with hb | hb | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
  refine wellFormed_of (wellFormed_setEntry hw proc.slot.toNat i hsh) ht ?_ ?_
  · rw [ho]; simp
  · intro q; rw [hc, addCount_length]; rfl

theorem objectKind_of_ne {k : Kind} (h : k ≠ .reply) : objectKind k = k := by
  cases k <;> first | rfl | exact absurd rfl h

/-- The five invariants that read no link after `place`, for any previous
sibling: of a state with the tables after the new entry, the counts with
its object counted and one capability slot charged. -/
theorem place_core (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (hres : ∃ sl, s.objects.resolve c.object (objectKind c.kind) = .ok sl) (prev : EntryRef)
    {u : State} {sl : Slot} {r' : QuotaRecord}
    (hT : u.tables = (s.setEntry proc.slot.toNat i (placed s proc i c prev)).tables)
    (hcnt : u.counts = (s.addCount c.object c.kind).counts)
    (hsl : s.objects.slot? .process proc.slot.toNat = some sl)
    (hr' : sl.record.charge .capabilitySlots 1 .ordinary = .ok r')
    (ho : u.objects = s.objects.setSlot .process proc.slot.toNat { sl with record := r' }) :
    u.EpochsMatch ∧ u.ObjectsFresh ∧ u.Counted ∧ u.UsageCovers ∧ u.MarksShaped := by
  obtain ⟨hE, hO, -, -, -, -, -, hCt, hU, hM, -⟩ := hh
  have hf := placeFill hw hE ha hi ht hcs prev (c := c)
  have hS : SameSlots (s.setEntry proc.slot.toNat i (placed s proc i c prev)).objects u.objects := by
    rw [ho]; exact sameSlots_setRecord hsl r'
  obtain ⟨e₀, h0, hf0, -⟩ := hf.old
  obtain ⟨sl0, hsl0, hlv0⟩ := alive_slot ha
  rw [hsl] at hsl0; cases hsl0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- epochs
    refine epochsMatch_sameSlots hS hT ?_
    intro x hx
    rcases hf.mem_cells.1 hx with ⟨h1, -, he⟩ | ⟨-, hx⟩
    · have hfree : sl.isFree = false := by
        cases hfr : sl.isFree
        · rfl
        · have := Krepi.Proofs.Objects.owner?_none_of_isFree hfr
          rw [Krepi.Proofs.Objects.liveAt_iff, this] at hlv0; simp at hlv0
      have hgen : sl.generation = proc.generation :=
        ((Krepi.Proofs.Objects.liveAt_iff _ _).1 hlv0).2
      unfold State.epochOk
      simp only [setEntry_objects, h1, hsl, he]
      simp [placed, hgen, hfree, hlv0]
    · exact hE x hx
  · -- references to objects
    refine objectsFresh_sameSlots hS hT ?_
    intro x hx hxf
    rcases hf.mem_cells.1 hx with ⟨-, -, he⟩ | ⟨-, hx⟩
    · rw [he]
      obtain ⟨sl1, hres⟩ := hres
      obtain ⟨q, hq, hn, hs1, hl1⟩ := Krepi.Proofs.Objects.resolve_ok hres
      have hfree : sl1.isFree = false := by
        cases hfr : sl1.isFree
        · rfl
        · have := Krepi.Proofs.Objects.owner?_none_of_isFree hfr
          rw [Krepi.Proofs.Objects.liveAt_iff, this] at hl1; simp at hl1
      rw [Krepi.Proofs.Objects.liveAt_iff] at hl1
      unfold State.objectFresh
      simp only [placed, setEntry_objects, hq, hn, hs1]
      simp [hl1.2, hfree]
    · exact hO x hx hxf
  · -- counts
    intro q hq j hj
    rw [hS.capacity q] at hj
    rw [holders_sameSlots hS hT, holders_eq]
    have h1 := sum_countP_setEntry s (s.countsFor q j) h0 (placed s proc i c prev)
    have hc0 : s.countsFor q j e₀ = false := by simp [State.countsFor, hf0]
    simp only [hc0, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
    have hold := hCt q hq j hj
    rw [holders_eq] at hold
    have hca : u.countAt q j = (s.addCount c.object c.kind).countAt q j := by
      simp [State.countAt, hcnt]
    rw [countAt_addCount] at hca
    have key : (if c.kind ≠ .reply ∧ c.kind.pool? = some q ∧ j = c.object.slot.toNat ∧
        c.object.slot.toNat < (s.counts.get q).length then 1 else 0) =
        (if s.countsFor q j (placed s proc i c prev) = true then 1 else 0) := by
      by_cases hk : c.kind = .reply
      · simp [hk, State.countsFor, placed]
      · obtain ⟨sl1, hres⟩ := hres
        rw [objectKind_of_ne hk] at hres
        obtain ⟨q1, hq1, -, hs1, -⟩ := Krepi.Proofs.Objects.resolve_ok hres
        have hlt := (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs1).1
        have hlen : c.object.slot.toNat < (s.counts.get q1).length := by
          rw [hw.2.2.2.1 q1 (Krepi.Proofs.Objects.mem_pool_all q1)]; exact hlt
        have hrs : resolves s.objects c.object c.kind = true := resolves_iff.2 ⟨sl1, hres⟩
        rw [countsFor_eq]
        simp only [placed_kind, placed_object, placed_filled hcs, hrs, hk, hq1, ne_eq,
          not_false_eq_true, true_and, Option.some.injEq, Bool.and_true]
        by_cases hqq : q1 = q
        · subst hqq
          by_cases hjj : j = c.object.slot.toNat
          · simp [hjj, hlen, hk]
          · simp [hjj, Ne.symm hjj]
        · simp [hqq]
    change u.countAt q j = ((s.setEntry proc.slot.toNat i (placed s proc i c prev)).tables.map
      (·.countP (s.countsFor q j))).sum
    rw [key] at hca
    omega
  · -- usage of capability slots
    intro p' hp'
    have hlen : u.tables.length = s.tables.length := by rw [hT]; simp
    have hu := hU p' (hlen ▸ hp')
    unfold State.usageOk at hu ⊢
    rw [filledIn_of_tables hT, hf.filledIn, ho, Krepi.Proofs.Objects.slot?_setSlot]
    by_cases hpp : p' = proc.slot.toNat
    · subst hpp
      have hc := (Krepi.Proofs.Objects.charge_get hr' .capabilitySlots).2.2
      simp only [and_self, ite_true] at hc
      simp only [hsl, Option.isSome_some, and_self, ite_true, decide_eq_true_eq] at hu ⊢
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    · simp only [hpp, false_and, ite_false, Nat.add_zero]
      exact hu
  · -- marks
    intro x hx hrv
    rcases hf.mem_cells.1 ((cells_of_tables hT) ▸ hx) with ⟨-, -, he⟩ | ⟨-, hx⟩
    · rw [he] at hrv; simp [placed] at hrv
    · exact hM x hx hrv

/-- `place` of a root entry keeps every functional invariant. -/
theorem placeRoot_holds (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (ht : s.checkTarget proc i = .ok ()) (hcs : c.state = .usable ∨ c.state = .reservedCopy)
    (hpath : c.path = []) (hres : ∃ sl, s.objects.resolve c.object (objectKind c.kind) = .ok sl)
    (h : s.place proc i c .none = .ok (s', R)) : s'.Holds := by
  obtain ⟨-, hT, hcnt, sl, r', hsl, hr', ho⟩ := placeRoot_after h
  obtain ⟨hE', hO', hCt', hU', hM'⟩ :=
    place_core hw hh ha hi ht (hcs.imp_right Or.inl) hres .none hT hcnt hsl hr' ho
  obtain ⟨hE, -, hRf, hL, hC, hP, hA, -, -, -, hMv⟩ := hh
  have hf := placeFill hw hE ha hi ht (hcs.imp_right Or.inl) .none (c := c)
  have hroot : RootEntry (placed s proc i c .none) := ⟨rfl, rfl, rfl, rfl, rfl, hpath, rfl⟩
  have hst : (placed s proc i c .none).state ≠ .reservedMove := by
    rcases hcs with h | h <;> simp [placed, h]
  exact ⟨hE', hO', (refsFresh_of_tables hT).2 (hf.rootRefsFresh hroot hRf),
    (linksMatch_of_tables hT).2 (hf.rootLinksMatch hroot hRf hL),
    (childrenListed_of_tables hT).2 (hf.rootChildrenListed hroot hRf hL hC),
    (pathsMatch_of_tables hT).2 (hf.rootPathsMatch hroot hRf hP),
    (attenuated_of_tables hT).2 (hf.rootAttenuated hroot hRf hA), hCt', hU', hM',
    (movesMatch_of_tables hT).2 (hf.rootMovesMatch hroot hst hRf hMv)⟩

/-- The filled entries of each table after the new entry of `place`: one
more in the table of the process. -/
theorem placed_filledIn (hw : s.WellFormed) (he : s.EpochsMatch) (ha : s.alive proc)
    (hi : i < s.slots) (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove) (prev : EntryRef)
    (q : Nat) :
    (s.setEntry proc.slot.toNat i (placed s proc i c prev)).filledIn q =
      s.filledIn q + if q = proc.slot.toNat then 1 else 0 :=
  (placeFill hw he ha hi ht hcs prev (c := c)).filledIn q

/-- The filled entries of each table after `place` of a root entry: one more
in the table of the process. -/
theorem placeRoot_filledIn (hw : s.WellFormed) (he : s.EpochsMatch) (ha : s.alive proc)
    (hi : i < s.slots) (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy) (h : s.place proc i c .none = .ok (s', R))
    (q : Nat) : s'.filledIn q = s.filledIn q + if q = proc.slot.toNat then 1 else 0 := by
  obtain ⟨-, hT, -⟩ := placeRoot_after h
  rw [filledIn_of_tables hT, placed_filledIn hw he ha hi ht (hcs.imp_right Or.inl)]

end After

end Krepi.Proofs.Capabilities.PlaceLemmas
