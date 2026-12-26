module

public import Krepi.Statements.Waits.CapabilitiesRepresentation
public import Krepi.Proofs.Waits.Refinement.ObjectsLemmas
public import Krepi.Proofs.Waits.Refinement.ScalarsLemmas
public import Krepi.Proofs.Waits.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: values of the capabilities and the small functions on them

The conversions of `Krepi.Statements.Waits.CapabilitiesRepresentation` between the values of the
code and those of `Krepi.Spec.Capabilities`, and the small functions of the target that compute on
values alone, each as one equation `f a = ok v` without a premise.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind)
open Krepi.Statements Krepi.Statements.Waits Krepi.Statements.Waits.Caps
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Waits.Refinement.CapsLemmas

/-! ## Words -/

section Words

theorem byte_toNat (x : U8) : (byte x).toNat = x.val := by
  rw [byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

theorem word64_scalarOf (n : Nat) : word64 (scalarOf .U64 n) = UInt64.ofNat n :=
  word64_ofNat_iff.mpr (scalarOf_mod .U64 n)

theorem word16_scalarOf (n : Nat) : word16 (scalarOf .U16 n) = UInt16.ofNat n := by
  rw [← UInt16.toNat_inj, word16_toNat, UInt16.toNat_ofNat']
  exact scalarOf_mod .U16 n

end Words

/-! ## The states and the marks of entries -/

/-- A state of an entry of the code as the state of the specification of the
same name. -/
def entryStateOf : capabilities.EntryState → EntryState
  | .Empty => .empty
  | .Usable => .usable
  | .ReservedCopy => .reservedCopy
  | .ReservedMove => .reservedMove
  | .Retired => .retired

/-- A mark of the code as the mark of the specification of the same name. -/
def markOf : capabilities.RevocationMark → RevocationMark
  | .Clear => .clear
  | .Removing => .removing

/-- Whether a state is that of a filled entry. -/
def stateFilled : EntryState → Bool
  | .usable | .reservedCopy | .reservedMove => true
  | _ => false

theorem filled_eq_state (e : Entry) : e.filled = stateFilled e.state := by
  cases h : e.state <;> simp only [Entry.filled, stateFilled, h]

section State

variable (s : capabilities.EntryState)

theorem is_filled_eq : capabilities.is_filled s = ok (stateFilled (entryStateOf s)) := by
  cases s <;> rfl

theorem is_usable_eq : capabilities.lookup.is_usable s = ok (entryStateOf s == .usable) := by
  cases s <;> rfl

end State

theorem removing_eq (m : capabilities.RevocationMark) :
    capabilities.reads.removing m = ok (markOf m == .removing) := by cases m <;> rfl

/-! ## Kinds and pools -/

theorem kindNumber_inj {a b : Kind} : kindNumber a = kindNumber b ↔ a = b := by
  have h (k : Kind) : [Kind.process, .thread, .endpoint, .reply, .notification, .vmRegion,
      .deviceDirectory, .deviceGrant][kindNumber k]? = some k := by cases k <;> rfl
  exact ⟨fun e => Option.some.inj (by rw [← h a, e, h b]), fun e => e ▸ rfl⟩

theorem kind_number_eq (k : objects.ObjectKind) :
    capabilities.kind_number k = ok (scalarOf .U8 (kindNumber (kindOf k))) := by
  cases k <;> exact congrArg ok (eq_scalarOf rfl)

theorem same_kind_eq (a b : objects.ObjectKind) :
    capabilities.same_kind a b = ok (kindOf a == kindOf b) := by
  have hv (k : Kind) : (scalarOf .U8 (kindNumber k)).val = kindNumber k := by cases k <;> rfl
  unfold capabilities.same_kind
  rw [kind_number_eq, kind_number_eq, bind_ok, bind_ok, ok.injEq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
    ← kindNumber_inj]
  exact ⟨fun e => by rw [← hv, e, hv], fun e => by rw [e]⟩

/-- `lookup::object_kind`: the kind with which the object of an entry
resolves. -/
def objectKindIn : objects.ObjectKind → objects.ObjectKind
  | .Reply => .Thread
  | k => k

theorem object_kind_eq (k : objects.ObjectKind) :
    capabilities.lookup.object_kind k = ok (objectKindIn k) := by cases k <;> rfl

theorem kindOf_objectKindIn (k : objects.ObjectKind) :
    kindOf (objectKindIn k) = objectKind (kindOf k) := by cases k <;> rfl

/-! ## Rights -/

theorem holds_eq (m n : capabilities.Rights) :
    capabilities.lookup.holds m n = ok (Rights.holds m.val n.val) := by
  unfold capabilities.lookup.holds
  rw [lift, bind_ok, ok.injEq, Bool.eq_iff_iff, decide_eq_true_iff, Rights.holds, beq_iff_eq,
    Nat.and_comm, ← UScalar.val_and]
  exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩

/-! ## References -/

section References

variable (r : capabilities.EntryRef) (o : objects.ObjectRef)

theorem entryRefOf_process : (entryRefOf r).process = word32 r.process := rfl
theorem entryRefOf_epoch : (entryRefOf r).epoch = word64 r.epoch := rfl
theorem entryRefOf_slot : (entryRefOf r).slot = word16 r.slot := rfl
theorem entryRefOf_generation : (entryRefOf r).generation = word64 r.generation := rfl

theorem entryRefOf_isNone : (entryRefOf r).isNone = decide (r.generation = 0#u64) :=
  word64_beq_zero r.generation

theorem is_none_eq : capabilities.is_none r = ok (entryRefOf r).isNone := by
  rw [entryRefOf_isNone]; rfl

theorem same_reference_eq (a b : capabilities.EntryRef) :
    capabilities.same_reference a b = ok (entryRefOf a == entryRefOf b) := by
  unfold capabilities.same_reference
  rw [ite_ok_false, ite_ok_false, ite_ok_false, ok.injEq, Bool.eq_iff_iff, beq_iff_eq,
    entryRefOf_inj]
  obtain ⟨p, e, s, g⟩ := a; obtain ⟨p', e', s', g'⟩ := b
  simp only [Bool.and_eq_true, decide_eq_true_eq, capabilities.EntryRef.mk.injEq]

/-- The reference of a slot of the table of a process at a generation. -/
def refIn (process : objects.ObjectRef) (slot : U32) (generation : U64) : capabilities.EntryRef :=
  ⟨process.slot, process.generation, UScalar.cast .U16 slot, generation⟩

theorem entryRefOf_refIn (slot : U32) (g : U64) :
    entryRefOf (refIn o slot g) = refAt (refOf o) slot.val (word64 g) := by
  rw [refIn, entryRefOf, refAt, cast_eq_scalarOf, word16_scalarOf]; rfl

end References

/-! ## Handles -/

section Handles

variable (h : capabilities.Handle)

theorem slot_number_val :
    (scalarOf .U32 (Handle.slot (word64 h))).val = Handle.slot (word64 h) :=
  scalarOf_val (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : HANDLE_SLOTS < 2 ^ 32))

theorem slot_number_eq :
    capabilities.lookup.slot_number h = ok (scalarOf .U32 (Handle.slot (word64 h))) := by
  unfold capabilities.lookup.slot_number
  rw [lift, bind_ok, cast_eq_scalarOf, UScalar.val_and, Handle.slot, word64_toNat]
  exact congrArg (fun n => ok (scalarOf .U32 n)) (Nat.and_two_pow_sub_one_eq_mod h.val 16)

theorem generation_val :
    (scalarOf .U64 (Handle.generation (word64 h))).val = Handle.generation (word64 h) :=
  scalarOf_val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (word64 h).toNat_lt)

theorem generation_eq :
    capabilities.lookup.generation h = ok (scalarOf .U64 (Handle.generation (word64 h))) := by
  obtain ⟨g, hg, hv, -⟩ := spec_iff.mp
    (UScalar.ShiftRight_IScalar_spec h 16#i32 (by decide) (by decide))
  unfold capabilities.lookup.generation
  rw [hg, Handle.generation, word64_toNat]
  exact congrArg ok (eq_scalarOf (hv.trans (Nat.shiftRight_eq_div_pow _ _)))

/-- `lookup::reference_of`: the reference of the entry of the caller's table
that a handle names. -/
def handleRef (caller : objects.ObjectRef) (h : capabilities.Handle) : capabilities.EntryRef :=
  refIn caller (scalarOf .U32 (Handle.slot (word64 h)))
    (scalarOf .U64 (Handle.generation (word64 h)))

theorem reference_of_eq (caller : objects.ObjectRef) :
    capabilities.lookup.reference_of caller h = ok (handleRef caller h) := by
  unfold capabilities.lookup.reference_of
  rw [slot_number_eq, bind_ok, lift, bind_ok, generation_eq, bind_ok]; rfl

theorem entryRefOf_handleRef (caller : objects.ObjectRef) :
    entryRefOf (handleRef caller h) = refAt (refOf caller) (Handle.slot (word64 h))
      (UInt64.ofNat (Handle.generation (word64 h))) := by
  rw [handleRef, entryRefOf_refIn, slot_number_val, word64_scalarOf]

end Handles

/-! ## Slots and the standing of entries -/

theorem stored_eq (entries : Slice objects.CapabilityEntry) (slots : U32) :
    capabilities.reads.stored entries slots = ok ⟨entries, slots⟩ := rfl

/-- `reads::is_live`, the test of `State.live` on the standing of the entry
that the reference names. -/
theorem is_live_eq (r : capabilities.EntryRef) (x : Option capabilities.entry.Standing) :
    capabilities.reads.is_live r x = ok (!(entryRefOf r).isNone && x.any fun e =>
      stateFilled (entryStateOf e.state) && word64 e.epoch == (entryRefOf r).epoch &&
        word64 e.generation == (entryRefOf r).generation) := by
  unfold capabilities.reads.is_live
  cases x with
  | none => simp only [Option.any_none, Bool.and_false]
  | some e =>
    simp only [is_none_eq, is_filled_eq, bind_ok, ite_ok_false, ite_false_ok,
      Bool.decide_eq_true, Option.any_some, entryRefOf_epoch, entryRefOf_generation, word64_beq,
      Bool.and_assoc]

theorem is_marked_eq (x : Option capabilities.entry.Standing) :
    capabilities.reads.is_marked x = ok (x.any (markOf ·.revocation == .removing)) := by
  cases x <;> first | rfl | exact removing_eq _

end Krepi.Proofs.Waits.Refinement.CapsLemmas
