module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
public import Krepi.Proofs.Capabilities.PlaceLemmas
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas
public import Krepi.Proofs.Capabilities.PlaceChildLemmas

/-!
# Capabilities: `State.place` of a child keeps the invariants

With a live parent `P`, the state of `place` before the count and the charge
is `childState` (`linked_eq`), and the premises that `derive`, `copy` and
`reserve` establish before they call it give those of a child
(`placeChild_child`): an empty target slot that has not retired, a filled
capability (usable, or reserved for a copy or a move), with an object that
resolves, a path of the parent followed by the live references of its path,
and the kind, the object, rights within those and a badge allowed by the
parent. So
`place` of a usable child or a reservation for a copy keeps every functional
invariant (`placeChild_holds`); for a reservation for a move it keeps all but
the moves, which hold once the source names the reservation; it
keeps the state well-formed and adds one filled entry to the table of the
process for any parent (`PlaceLinkLemmas.place_wellFormed`,
`PlaceLinkLemmas.place_filledIn`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PlaceHoldsLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapFillLemmas Krepi.Proofs.Capabilities.PlaceLemmas
open Krepi.Proofs.Capabilities.PlaceLinkLemmas Krepi.Proofs.Capabilities.PlaceChildLemmas

section Child

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability} {P R : EntryRef}

theorem prevOf_live (hP : s.live P = true) : prevOf s P = lastOf s P := by
  obtain ⟨x, hd, -, -, -, hx⟩ := live_cell hP
  simp [prevOf, lastOf, hd, hP, hx]

theorem firstOf_live (hP : s.live P = true) : firstOf s P = s.live (s.entryOf P).firstChild := by
  obtain ⟨x, hd, -, -, -, hx⟩ := live_cell hP
  simp [firstOf, hd, hx]

/-- The state of `place` with a live parent before the count and the charge. -/
theorem linked_eq (hP : s.live P = true) :
    linked s proc i c P =
      childState s proc.slot.toNat i (placed s proc i c (lastOf s P))
        (refAt proc i (s.view proc i).generation) P := by
  unfold linked childState
  rw [prevOf_live hP, firstOf_live hP]

/-- The premises of `place` of a child. -/
theorem placeChild_child (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (ht : s.checkTarget proc i = .ok ())
    (hcs : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove)
    (hr : c.rights.toNat ≠ 0 ∧ Rights.holds (kindRights c.kind) c.rights.toNat = true)
    (hlen : c.path.length ≤ MAX_DEPTH) (hb : c.badge = 0 ∨ c.kind = .endpoint ∨ c.kind = .reply)
    (hP : s.live P = true) (hpath : c.path = P :: (s.entryOf P).path.filter s.live)
    (hk : (s.entryOf P).kind = c.kind) (ho : (s.entryOf P).object = c.object)
    (hrights : Rights.holds (s.entryOf P).rights.toNat c.rights.toNat = true)
    (hbadge : (s.entryOf P).badge = 0 ∨ (s.entryOf P).badge = c.badge) :
    Child s proc.slot.toNat i (placed s proc i c (lastOf s P))
      (refAt proc i (s.view proc i).generation) P := by
  obtain ⟨hE, -, hRf, hL, hC, hPm, hA, -, -, -, hMv⟩ := hh
  obtain ⟨e₀, h0⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw (alive_lt hw ha) hi)
  exact ⟨placeFill hw hE ha hi ht hcs _, placed_shaped hw h0 hcs hr hlen hb _, hRf, hL, hC, hPm, hA,
    hMv, hP, rfl, rfl, rfl, rfl, rfl, hpath, hk, ho, hrights, hbadge⟩

/-- `place` of a child keeps every functional invariant. -/
theorem placeChild_holds (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc) (hi : i < s.slots)
    (ht : s.checkTarget proc i = .ok ()) (hcs : c.state = .usable ∨ c.state = .reservedCopy)
    (hres : ∃ sl, s.objects.resolve c.object (objectKind c.kind) = .ok sl)
    (hr : c.rights.toNat ≠ 0 ∧ Rights.holds (kindRights c.kind) c.rights.toNat = true)
    (hlen : c.path.length ≤ MAX_DEPTH) (hb : c.badge = 0 ∨ c.kind = .endpoint ∨ c.kind = .reply)
    (hP : s.live P = true) (hpath : c.path = P :: (s.entryOf P).path.filter s.live)
    (hk : (s.entryOf P).kind = c.kind) (ho : (s.entryOf P).object = c.object)
    (hrights : Rights.holds (s.entryOf P).rights.toNat c.rights.toNat = true)
    (hbadge : (s.entryOf P).badge = 0 ∨ (s.entryOf P).badge = c.badge)
    (h : s.place proc i c P = .ok (s', R)) : s'.Holds := by
  have hcs3 : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove :=
    hcs.imp_right Or.inl
  obtain ⟨hE, hO, hCt, hU, hM⟩ := place_core hw hh ha hi ht hcs3 hres h
  have hc := placeChild_child hw hh ha hi ht hcs3 hr hlen hb hP hpath hk ho hrights hbadge
  have hst : (placed s proc i c (lastOf s P)).state ≠ .reservedMove := by
    rcases hcs with h | h <;> simp [placed, h]
  obtain ⟨-, hT, -⟩ := place_after h
  rw [linked_eq hP] at hT
  exact ⟨hE, hO, (refsFresh_of_tables hT).2 hc.refsFresh, (linksMatch_of_tables hT).2 hc.linksMatch,
    (childrenListed_of_tables hT).2 hc.childrenListed, (pathsMatch_of_tables hT).2 hc.pathsMatch,
    (attenuated_of_tables hT).2 hc.attenuated, hCt, hU, hM,
    (movesMatch_of_tables hT).2 (hc.movesMatch hst)⟩

end Child

end Krepi.Proofs.Capabilities.PlaceHoldsLemmas
