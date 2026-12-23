module

public import Krepi.Statements.Capabilities.WriteEntries
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
public import Krepi.Proofs.Objects.Refinement.AccessSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: values of the code and the small functions on them

The conversions of `Krepi.Statements.Capabilities.Representation` between the
values of the code and those of `Krepi.Spec.Capabilities`, and the functions
of the target that compute on values alone, each as one equation
`f a = ok v`. The equations have no premise, so `simp only` with them, with
`bind_ok` and with the lemmas of the operator `?` runs through a long body.

- Computations: `eq_ok_of_spec` and `eq_ok_valueOf`, the equation that a
  triple gives; `ite_ok_false` and `ite_false_ok`, tests in a row.
- The operator `?`: `branch_ok`, `branch_err`, `from_residual_err`; and on
  the side of the specification `exc_ok_bind`, `exc_error_bind`, `exc_pure`,
  `exc_throw`.
- Words: `scalarOf`, the word of the code for a number, with `eq_scalarOf`,
  and the lemmas of `word16` and `byte` beside those of `word32`, `word64`.
- States, marks, kinds, pools and errors: `entryStateOf`, `markOf`,
  `stateFilled`, `stateReserved`, `objectKindIn`, `poolIn`, `ofObject`.
- References and handles: the fields of `entryRefOf`, `refIn` (`refAt`),
  `handleIn` (`Handle.make`) and `handleRef`, the reference of the entry that
  a handle names.
- Keys: `entryKey`, `tableKey`, `reservationKey`, each the key of an item.
- Results: `mapOk`, `carriedIn`, `poolRefused`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind Pool)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (kindOf poolOf refOf ownerOf stateOf slotOf keyOf)
open Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## Computations that return -/

section Returns

variable {α : Type}

/-- The value of a computation that returns one, `default` otherwise. -/
def valueOf [Inhabited α] (m : Result α) : α :=
  match m.match with
  | .ok a => a
  | _ => default

theorem valueOf_ok [Inhabited α] (a : α) : valueOf (ok a) = a := by
  simp only [valueOf, Result.match.ok]

/-- The equation of a triple that fixes the value. -/
theorem eq_ok_of_spec {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  obtain ⟨a, ha, rfl⟩ := spec_iff.mp h
  exact ha

/-- The equation of any triple, with the postcondition of the value. -/
theorem eq_ok_valueOf [Inhabited α] {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    m = ok (valueOf m) ∧ P (valueOf m) := by
  obtain ⟨a, rfl, hp⟩ := spec_iff.mp h
  rw [valueOf_ok]
  exact ⟨rfl, hp⟩

/-- A test that must hold before another one is made. -/
theorem ite_ok_false (p : Prop) [Decidable p] (c : Bool) :
    (if p then ok c else ok false) = ok (decide p && c) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false, Bool.true_and,
    Bool.false_and]

/-- A test that must fail before another one is made. -/
theorem ite_false_ok (p : Prop) [Decidable p] (c : Bool) :
    (if p then ok false else ok c) = ok (!decide p && c) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false, Bool.not_true,
    Bool.not_false, Bool.true_and, Bool.false_and]

/-- An access to an array within its length. -/
theorem index_usize_eq {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) :
    Array.index_usize v i = ok v.val[i.val] :=
  eq_ok_of_spec (Array.index_usize_spec v i h)

/-- The first item of an array that has one. -/
theorem index_zero_eq {n : Usize} (v : Array α n) (h : 0 < n.val) (d : α) :
    Array.index_usize v 0#usize = ok (v.val.headD d) := by
  have hl : (0#usize : Usize).val < v.val.length := by rw [v.property]; exact h
  rw [index_usize_eq v 0#usize hl]
  generalize v.val = l at hl
  cases l with
  | nil => exact absurd hl (Nat.not_lt_zero _)
  | cons a l => rfl

end Returns

/-! ## The operator `?` on a result -/

section Try

variable {T E : Type}

theorem branch_ok (v : T) : core.result.Result.Insts.CoreOpsTry.branch
    (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl

theorem branch_err (e : E) : core.result.Result.Insts.CoreOpsTry.branch
    (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl

/-- The error of a check leaves the function as it is. -/
theorem from_residual_err (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

variable {ε α β : Type}

theorem exc_ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem exc_error_bind (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl

theorem exc_pure (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem exc_throw (e : ε) : (throw e : Except ε α) = .error e := rfl

end Try

/-! ## Words -/

section Words

/-- The word of the code for a number, modulo its width. -/
def scalarOf (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨BitVec.ofNat ty.numBits n⟩

theorem scalarOf_mod (ty : UScalarTy) (n : Nat) :
    (scalarOf ty n).val = n % 2 ^ ty.numBits := BitVec.toNat_ofNat _ _

theorem scalarOf_val {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    (scalarOf ty n).val = n := by
  rw [scalarOf_mod, Nat.mod_eq_of_lt h]

/-- A word is that of its value. -/
theorem eq_scalarOf {ty : UScalarTy} {x : UScalar ty} {n : Nat} (h : x.val = n) :
    x = scalarOf ty n := by
  subst h
  exact UScalar.eq_of_val_eq (scalarOf_val x.hmax).symm

/-- The comparison of a word with that of a number. -/
theorem eq_scalarOf_iff {ty : UScalarTy} {x : UScalar ty} {n : Nat} (h : n < 2 ^ ty.numBits) :
    x = scalarOf ty n ↔ x.val = n :=
  ⟨fun e => by rw [e, scalarOf_val h], eq_scalarOf⟩

theorem cast_eq_scalarOf {src : UScalarTy} (ty : UScalarTy) (x : UScalar src) :
    UScalar.cast ty x = scalarOf ty x.val :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, scalarOf_mod])

theorem word16_toNat (x : U16) : (word16 x).toNat = x.val := by
  rw [word16, UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

theorem byte_toNat (x : U8) : (byte x).toNat = x.val := by
  rw [byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

theorem word16_inj {x y : U16} : word16 x = word16 y ↔ x = y := by
  rw [← UInt16.toNat_inj, word16_toNat, word16_toNat]
  exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem byte_inj {x y : U8} : byte x = byte y ↔ x = y := by
  rw [← UInt8.toNat_inj, byte_toNat, byte_toNat]
  exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem word64_scalarOf (n : Nat) : word64 (scalarOf .U64 n) = UInt64.ofNat n :=
  word64_ofNat_iff.mpr (scalarOf_mod .U64 n)

theorem word16_scalarOf (n : Nat) : word16 (scalarOf .U16 n) = UInt16.ofNat n := by
  rw [← UInt16.toNat_inj, word16_toNat, UInt16.toNat_ofNat']
  exact scalarOf_mod .U16 n

theorem byte_scalarOf (n : Nat) : byte (scalarOf .U8 n) = UInt8.ofNat n := by
  rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat']
  exact scalarOf_mod .U8 n

/-- The comparison of two words of the code as that of the specification. -/
theorem word64_beq (x y : U64) : (word64 x == word64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word64_inj]

theorem word64_beq_zero (x : U64) : (word64 x == 0) = decide (x = 0#u64) := word64_beq x 0#u64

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

/-- Whether a state is that of a reserved entry. -/
def stateReserved : EntryState → Bool
  | .reservedCopy | .reservedMove => true
  | _ => false

theorem filled_eq_state (e : Entry) : e.filled = stateFilled e.state := by
  cases h : e.state <;> simp only [Entry.filled, stateFilled, h]

theorem reserved_eq_state (e : Entry) : e.reserved = stateReserved e.state := by
  cases h : e.state <;> simp only [Entry.reserved, stateReserved, h]

section State

variable (s : capabilities.EntryState)

theorem is_filled_eq : capabilities.is_filled s = ok (stateFilled (entryStateOf s)) := by
  cases s <;> rfl

theorem is_reserved_eq :
    capabilities.transfer.is_reserved s = ok (stateReserved (entryStateOf s)) := by
  cases s <;> rfl

theorem is_usable_eq : capabilities.lookup.is_usable s = ok (entryStateOf s == .usable) := by
  cases s <;> rfl

theorem is_move_eq : capabilities.is_move s = ok (entryStateOf s == .reservedMove) := by
  cases s <;> rfl

end State

theorem removing_eq (m : capabilities.RevocationMark) :
    capabilities.reads.removing m = ok (markOf m == .removing) := by cases m <;> rfl

/-- The state of a reservation by the mode of its transfer. -/
def reservedIn : capabilities.TransferMode → capabilities.EntryState
  | .Copy => .ReservedCopy
  | .Move => .ReservedMove

theorem reserved_eq (m : capabilities.TransferMode) :
    capabilities.transfer.reserved m = ok (reservedIn m) := by cases m <;> rfl

theorem entryStateOf_reservedIn (m : capabilities.TransferMode) :
    entryStateOf (reservedIn m) = match modeOf m with
      | .copy => .reservedCopy
      | .move => .reservedMove := by cases m <;> rfl

/-! ## Kinds and pools -/

theorem kindNumber_inj {a b : Kind} : kindNumber a = kindNumber b ↔ a = b := by
  have h (k : Kind) : [Kind.process, .thread, .endpoint, .reply, .notification, .vmRegion,
      .deviceDirectory, .deviceGrant][kindNumber k]? = some k := by cases k <;> rfl
  exact ⟨fun e => Option.some.inj (by rw [← h a, e, h b]), fun e => e ▸ rfl⟩

theorem same_kind_eq (a b : objects.ObjectKind) :
    capabilities.same_kind a b = ok (kindOf a == kindOf b) := by
  have h (k : objects.ObjectKind) :
      capabilities.kind_number k = ok (scalarOf .U8 (kindNumber (kindOf k))) := by
    cases k <;> exact congrArg ok (eq_scalarOf rfl)
  have hv (k : Kind) : (scalarOf .U8 (kindNumber k)).val = kindNumber k := by cases k <;> rfl
  unfold capabilities.same_kind
  rw [h, h, bind_ok, bind_ok, ok.injEq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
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

/-- `lookup::object_pool`: the pool of the object of an entry; for a VM
region, which no entry names, the process pool. -/
def poolIn : objects.ObjectKind → objects.Pool
  | .Process | .VmRegion => .Process
  | .Thread | .Reply => .Thread
  | .Endpoint => .Endpoint
  | .Notification => .Notification
  | .DeviceDirectory => .DeviceDirectory
  | .DeviceGrant => .DeviceGrant

theorem object_pool_eq (k : objects.ObjectKind) :
    capabilities.lookup.object_pool k = ok (poolIn k) := by cases k <;> rfl

theorem pool?_objectKind {k : objects.ObjectKind} (h : kindOf k ≠ .vmRegion) :
    (objectKind (kindOf k)).pool? = some (poolOf (poolIn k)) := by
  cases k <;> first | rfl | exact absurd rfl h

theorem pool?_kindOf {k : objects.ObjectKind} (h : kindOf k ≠ .vmRegion)
    (h' : kindOf k ≠ .reply) : (kindOf k).pool? = some (poolOf (poolIn k)) := by
  cases k <;> first | rfl | exact absurd rfl h | exact absurd rfl h'

theorem pool_number_eq (p : objects.Pool) :
    capabilities.counts.pool_number p = ok (scalarOf .U8 (poolOf p).offset) := by
  cases p <;> exact congrArg ok (eq_scalarOf rfl)

theorem pool_number_inj {p q : objects.Pool} :
    scalarOf .U8 (poolOf p).offset = scalarOf .U8 (poolOf q).offset ↔ poolOf p = poolOf q := by
  have hv (q : Pool) : (scalarOf .U8 q.offset).val = q.offset := by cases q <;> rfl
  exact ⟨fun e => offset_inj (by rw [← hv, e, hv]), fun e => by rw [e]⟩

/-- `removal::item_of`: the item that the release of an object credits. -/
def itemIn : objects.ObjectKind → Option objects.QuotaItem
  | .Endpoint => some .Endpoints
  | .Notification => some .Notifications
  | _ => none

theorem item_of_eq (k : objects.ObjectKind) :
    capabilities.removal.item_of k = ok (itemIn k) := by cases k <;> rfl

/-- The item is that of the specification, by the names of the two that are
released. -/
theorem releasedItem?_kindOf (k : objects.ObjectKind) :
    releasedItem? (kindOf k) = match itemIn k with
      | some .Endpoints => some .endpoints
      | some .Notifications => some .notifications
      | _ => none := by cases k <;> rfl

/-! ## Rights -/

theorem holds_eq (m n : capabilities.Rights) :
    capabilities.lookup.holds m n = ok (Rights.holds m.val n.val) := by
  unfold capabilities.lookup.holds
  rw [lift, bind_ok, ok.injEq, Bool.eq_iff_iff, decide_eq_true_iff, Rights.holds, beq_iff_eq,
    Nat.and_comm, ← UScalar.val_and]
  exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩

theorem kind_rights_val (k : Kind) : (scalarOf .U8 (kindRights k)).val = kindRights k := by
  cases k <;> rfl

theorem kind_rights_eq (k : objects.ObjectKind) :
    capabilities.placing.kind_rights k = ok (scalarOf .U8 (kindRights (kindOf k))) := by
  cases k <;> exact congrArg ok (eq_scalarOf rfl)

theorem well_formed_eq (rights : U64) : capabilities.placing.well_formed rights =
    ok (if Rights.wellFormed rights.val then .Ok (scalarOf .U8 rights.val)
      else .Err .InvalidRights) := by
  have h0 : rights = 0#u64 ↔ rights.val = 0 :=
    ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  have h31 : rights > 31#u64 ↔ 31 < rights.val := Iff.rfl
  unfold capabilities.placing.well_formed
  simp only [lift, bind_ok, cast_eq_scalarOf]
  by_cases hz : rights.val = 0
  · simp only [h0, hz, ↓reduceIte, Rights.wellFormed, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true]
  · by_cases hs : 31 < rights.val
    · have hw : ¬ Rights.wellFormed rights.val = true := by
        simp only [Rights.wellFormed, Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [h0, h31, hz, hs, hw, ↓reduceIte, Bool.false_eq_true]
    · have hw : Rights.wellFormed rights.val = true := by
        simp only [Rights.wellFormed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; omega
      simp only [h0, h31, hz, hs, hw, ↓reduceIte]

/-- The mask of 8 bits of well-formed rights keeps their value. -/
theorem wellFormed_val {n : Nat} (h : Rights.wellFormed n = true) : (scalarOf .U8 n).val = n := by
  simp only [Rights.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact scalarOf_val (Nat.lt_trans h.2 (by decide))

/-! ## References -/

section References

variable (r : capabilities.EntryRef) (o : objects.ObjectRef)

theorem entryRefOf_process : (entryRefOf r).process = word32 r.process := rfl
theorem entryRefOf_epoch : (entryRefOf r).epoch = word64 r.epoch := rfl
theorem entryRefOf_slot : (entryRefOf r).slot = word16 r.slot := rfl
theorem entryRefOf_generation : (entryRefOf r).generation = word64 r.generation := rfl

theorem entryRefOf_none : entryRefOf capabilities.EntryRef.NONE = .none := by
  unfold capabilities.EntryRef.NONE; rfl

theorem entryRefOf_inj {a b : capabilities.EntryRef} : entryRefOf a = entryRefOf b ↔ a = b := by
  obtain ⟨p, e, s, g⟩ := a; obtain ⟨p', e', s', g'⟩ := b
  simp only [entryRefOf, EntryRef.mk.injEq, capabilities.EntryRef.mk.injEq, word32_inj,
    word64_inj, word16_inj]

theorem refOf_inj {a b : objects.ObjectRef} : refOf a = refOf b ↔ a = b := by
  obtain ⟨p, s, g⟩ := a; obtain ⟨p', s', g'⟩ := b
  simp only [refOf, Krepi.Spec.Objects.ObjectRef.mk.injEq, objects.ObjectRef.mk.injEq, word32_inj,
    word64_inj]

theorem entryRefOf_isNone : (entryRefOf r).isNone = decide (r.generation = 0#u64) :=
  word64_beq_zero r.generation

theorem is_none_eq : capabilities.is_none r = ok (entryRefOf r).isNone := by
  rw [entryRefOf_isNone]; rfl

/-- The first reference of a list, none for the empty one. -/
theorem entryRefOf_headD (l : List capabilities.EntryRef) :
    entryRefOf (l.headD capabilities.EntryRef.NONE) = (l.map entryRefOf).headD .none := by
  cases l with
  | nil => exact entryRefOf_none
  | cons a l => rfl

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

theorem reference_in_eq (slot : U32) (g : U64) :
    capabilities.revocation.reference_in o slot g = ok (refIn o slot g) := by
  unfold capabilities.revocation.reference_in
  rw [lift, bind_ok, refIn]

theorem nearest_eq (a : capabilities.reads.Ancestors) :
    capabilities.reads.nearest a = ok (a.live.val.headD capabilities.EntryRef.NONE) :=
  index_zero_eq a.live (by decide) _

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

/-- `lookup::handle_of`: the handle of a reference, which drops the bits of a
generation above the 48 that a handle holds. -/
def handleIn (r : capabilities.EntryRef) : capabilities.Handle :=
  scalarOf .U64 ((entryRefOf r).generation.toNat * HANDLE_SLOTS + (entryRefOf r).slot.toNat)

theorem word64_handleIn (r : capabilities.EntryRef) : word64 (handleIn r) =
    Handle.make (entryRefOf r).slot.toNat (entryRefOf r).generation.toNat := word64_scalarOf _

theorem handle_of_eq (r : capabilities.EntryRef) :
    capabilities.lookup.handle_of r = ok (handleIn r) := by
  have hz : UScalar.size .U64 = 2 ^ 64 := by simpa using u64_size
  obtain ⟨i, hi, hv, -⟩ := spec_iff.mp
    (UScalar.ShiftLeft_IScalar_spec r.generation 16#i32 _ (by decide) (by decide) hz.symm)
  unfold capabilities.lookup.handle_of
  rw [hi, bind_ok, lift, bind_ok, lift, bind_ok]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have hv' : i.val = (r.generation.val % 2 ^ 48) * 2 ^ 16 := by
    rw [hv, show (16#i32 : I32).toNat = 16 from rfl, Nat.shiftLeft_eq]
    omega
  have hs : r.slot.val < 2 ^ 16 := r.slot.hmax
  rw [UScalar.val_or, hv', U16.cast_U64_val_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hs,
    handleIn, scalarOf_mod, entryRefOf_generation, entryRefOf_slot, word64_toNat, word16_toNat,
    HANDLE_SLOTS, show UScalarTy.U64.numBits = 64 from rfl]
  omega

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

/-! ## Keys -/

section Keys

variable (r : capabilities.EntryRef)

/-- The key of the entry that a reference names. -/
def entryKey : objects.WriteKey := .Entry r.process (UScalar.cast .U32 r.slot)

/-- The key of the process slot of the table of a reference. -/
def tableKey : objects.WriteKey := .Slot .Process r.process

theorem entry_key_eq : capabilities.entry_key r = ok (entryKey r) := by
  unfold capabilities.entry_key
  rw [lift, bind_ok, entryKey]

theorem keyOf_entryKey : keyOf (entryKey r) = itemKey (entryRefOf r).key := by
  simp only [entryKey, keyOf, itemKey, EntryRef.key, entryRefOf_process, entryRefOf_slot,
    word32_toNat, word16_toNat, U16.cast_U32_val_eq]

theorem key_or_eq (other : objects.WriteKey) : capabilities.key_or r other =
    ok (if (entryRefOf r).isNone then other else entryKey r) := by
  unfold capabilities.key_or
  rw [is_none_eq, bind_ok, entry_key_eq]
  exact (apply_ite ok _ _ _).symm

theorem table_key_eq : capabilities.transfer.table_key r = ok (tableKey r) := rfl

theorem keyOf_tableKey : keyOf (tableKey r) = itemKey (.record (entryRefOf r).process.toNat) := by
  rw [entryRefOf_process, word32_toNat]; rfl

/-- `transfer::key`: the key that a commit stages first, the reservation, or
the process slot of its table when the call is refused. -/
def reservationKey :
    core.result.Result capabilities.removal.Deletion capabilities.CapabilityError → objects.WriteKey
  | .Ok _ => entryKey r
  | .Err _ => tableKey r

theorem key_eq (source : core.result.Result capabilities.removal.Deletion
    capabilities.CapabilityError) :
    capabilities.transfer.key source r = ok (reservationKey r source) := by
  cases source <;> first | rfl | exact entry_key_eq r

end Keys

/-! ## Errors and results -/

section Results

variable {α β ε : Type}

/-- A result with its value changed by `f`. -/
def mapOk (f : α → β) : core.result.Result α ε → core.result.Result β ε
  | .Ok a => .Ok (f a)
  | .Err e => .Err e

/-- `of_object`: an error of the objects component as the entries return it. -/
def ofObject : objects.ObjectError → capabilities.CapabilityError
  | .InvalidConfiguration => .InvalidConfiguration
  | .WrongPool => .WrongPool
  | .StaleReference => .StaleReference
  | e => .Object e

/-- A result of the objects component as the entries return it. -/
def carriedIn : core.result.Result α objects.ObjectError →
    core.result.Result α capabilities.CapabilityError
  | .Ok a => .Ok a
  | .Err e => .Err (ofObject e)

/-- Whether a result is the error of a pool that is not that of the kind. -/
def poolRefused : core.result.Result α objects.ObjectError → Bool
  | .Ok _ => false
  | .Err e => Objects.errorOf e == .wrongPool

theorem of_object_eq (e : objects.ObjectError) :
    capabilities.of_object e = ok (ofObject e) := by cases e <;> rfl

theorem errorOf_ofObject (e : objects.ObjectError) :
    errorOf (ofObject e) = .ofObject (Objects.errorOf e) := by cases e <;> rfl

theorem carried_eq (x : core.result.Result Unit objects.ObjectError) :
    capabilities.placing.carried x = ok (carriedIn x) := by
  cases x <;> simp only [capabilities.placing.carried, of_object_eq, bind_ok, carriedIn]

theorem answer_eq (x : core.result.Result U64 objects.ObjectError) :
    capabilities.counts.answer x = ok (carriedIn x) := by
  cases x <;> simp only [capabilities.counts.answer, of_object_eq, bind_ok, carriedIn]

/-- What agrees with a result of the objects component agrees with it as the
entries return it. -/
theorem agrees_carriedIn {rel : α → β → Prop} {x : core.result.Result α objects.ObjectError}
    {e : Except Krepi.Spec.Objects.ObjectError β} (h : Agrees rel Objects.errorOf x e) :
    Agrees rel errorOf (carriedIn x) (e.mapError .ofObject) := by
  cases x <;> cases e
  · exact h.elim
  · exact h
  · exact (errorOf_ofObject _).trans (congrArg _ h)
  · exact h.elim

theorem handle_eq (x : core.result.Result capabilities.EntryRef capabilities.CapabilityError) :
    capabilities.placing.handle x = ok (mapOk handleIn x) := by
  cases x <;> simp only [capabilities.placing.handle, handle_of_eq, bind_ok, mapOk]

theorem read_eq (x : core.result.Result objects.Slot objects.ObjectError) (stored : Option U64) :
    capabilities.counts.read x stored = ok (mapOk (fun _ => stored.getD 0#u64) x) := by
  cases x <;> cases stored <;> rfl

theorem is_pool_error_eq (e : objects.ObjectError) :
    capabilities.reads.is_pool_error e = ok (Objects.errorOf e == .wrongPool) := by
  cases e <;> rfl

theorem refuses_pool_eq (x : core.result.Result U64 objects.ObjectError) :
    capabilities.counts.refuses_pool x = ok (poolRefused x) := by
  cases x <;> first | rfl | exact is_pool_error_eq _

theorem is_wrong_pool_eq (x : core.result.Result objects.Slot objects.ObjectError) :
    capabilities.reads.is_wrong_pool x = ok (poolRefused x) := by
  cases x <;> first | rfl | exact is_pool_error_eq _

end Results

/-! ## Slots and the standing of entries -/

/-- `reads::owner_of`: the owner of a slot of the state. -/
def ownerIn : objects.SlotState → Option objects.ObjectOwner
  | .Allocated o => some o
  | _ => none

theorem owner_of_eq (s : objects.SlotState) :
    capabilities.reads.owner_of s = ok (ownerIn s) := by cases s <;> rfl

theorem owner?_slotOf (s : objects.Slot) : (slotOf s).owner? = (ownerIn s.state).map ownerOf := by
  obtain ⟨st, g, r⟩ := s; cases st <;> rfl

theorem is_allocated_eq (s : objects.SlotState) :
    capabilities.reads.is_allocated s = ok (allocatedState (stateOf s)) := by
  unfold capabilities.reads.is_allocated
  rw [owner_of_eq, bind_ok]
  cases s <;> rfl

theorem stored_eq (entries : Slice objects.CapabilityEntry) (slots : U32) :
    capabilities.reads.stored entries slots = ok ⟨entries, slots⟩ := rfl

/-- The standing of an entry that keeps its state and generation alone, for
the process that sees it. -/
theorem clear_eq (s : capabilities.EntryState) (g : U64) (process : objects.ObjectRef) :
    capabilities.reads.clear s g process = ok ⟨s, g, process.generation, .Clear⟩ := rfl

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

end Krepi.Proofs.Capabilities.Refinement
