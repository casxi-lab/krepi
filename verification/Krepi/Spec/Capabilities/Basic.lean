module

public import Krepi.Spec.Objects.Table

/-!
# Capabilities: rights, errors, handles, entry references and bounds

The values that every part of the specification of the `capabilities`
component shares, as its contract
(`docs/domains/objects-capabilities/capabilities/contract.md`) states them:

- the rights of each of the seven kinds of object that capabilities name, a
  mask of five bits whose meaning each kind gives (`Rights`);
- the seventeen errors of the error table, in its order (`Errors`): fourteen
  of this component and `InvalidConfiguration`, `WrongPool` and
  `StaleReference` of the objects component, which the entries return as
  they are; any other error of an entry of the objects component that an
  entry meets in its write phase is carried as it is (`Check and execute`);
- handles (`Handles`) and entry references (`Terms`, Entry reference);
- the bounds `MAX_DEPTH` = 16 and `REVOKE_BATCH` = 4, the largest write set
  of 37 items (`Work bounds`, `Check and execute`) and the largest
  generation of a table slot, $2^{48} - 1$ (`Handles`);
- the modes of a transfer and the results of `revoke`, `abort` and
  `teardown_step`.

The kinds, object references and owners are those of the objects component
(`Krepi.Spec.Objects`): an entry names its object by an `ObjectRef`, and
liveness is `ObjectTable.resolve` of that component, with its errors in its
order.

Machine widths are explicit where a value crosses an entry: a handle, a
rights mask that an entry takes, a badge, the record of a reply and a slot
number that an entry takes are `UInt64`; process slots are `UInt32` and the
slots of an entry reference `UInt16`; the 48-bit generations of table slots
are held in `UInt64`, and the entries never write a value above
$2^{48} - 1$ there, though the state admits one. Inside a definition
arithmetic is on `Nat`, which does not wrap, and every rule that compares
with a power of two compares the exact value.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectError)

/-! ## Rights -/

/-- The bits of a rights mask by their names for each kind (`Rights`): bit 0
is OBSERVE, SEND, REPLY, SIGNAL or MAP; bit 1 CONTROL, RECEIVE, WAIT, ISSUE or
INTERRUPT; bit 2 GRANT; bit 3 REVOKE; bit 4 CREATE, the creation right. -/
def OBSERVE : Nat := 1
@[inherit_doc OBSERVE] def SEND : Nat := 1
@[inherit_doc OBSERVE] def REPLY : Nat := 1
@[inherit_doc OBSERVE] def SIGNAL : Nat := 1
@[inherit_doc OBSERVE] def MAP : Nat := 1
@[inherit_doc OBSERVE] def CONTROL : Nat := 2
@[inherit_doc OBSERVE] def RECEIVE : Nat := 2
@[inherit_doc OBSERVE] def WAIT : Nat := 2
@[inherit_doc OBSERVE] def ISSUE : Nat := 2
@[inherit_doc OBSERVE] def INTERRUPT : Nat := 2
@[inherit_doc OBSERVE] def GRANT : Nat := 4
@[inherit_doc OBSERVE] def REVOKE : Nat := 8
@[inherit_doc OBSERVE] def CREATE : Nat := 16

/-- The bits that a kind defines, `all` of the kind (`Rights`, the table):
five for a process, four for a thread, an endpoint, a notification and a
device grant, two for the device directory and REPLY alone for a reply. A VM
region is named by no capability and defines none. -/
def kindRights : Kind → Nat
  | .process => 31
  | .thread => 15
  | .endpoint => 15
  | .reply => 1
  | .notification => 15
  | .deviceDirectory => 3
  | .deviceGrant => 15
  | .vmRegion => 0

/-- The kind with which the reference of an entry of the kind resolves: a
reply names the calling thread, every other kind its own object (`Lookup`,
check 5; `Derivation links`, `object`). -/
def objectKind : Kind → Kind
  | .reply => .thread
  | k => k

/-- Whether a mask holds every bit of `need`. -/
def Rights.holds (mask need : Nat) : Bool := (need &&& mask) == need

/-- A rights mask that an operation takes is well formed when it is not 0 and
has no bit above bit 4 (`Rights`, Masks). -/
def Rights.wellFormed (m : Nat) : Bool := m != 0 && m < 32

/-! ## Errors -/

/-- `capabilities::CapabilityError`: the seventeen errors of the error table
of `Errors`, in its order, and `object`, an error of an entry of the objects
component other than those three that an entry of this component meets in its
write phase and returns as it is: `QuotaExceeded` of the charge of a
capability slot, and `InvalidState` of a credit or of a release (`Check and
execute`). The contract has the charge never fail, since the limit of
capability slots is the size of the table and the target slot is empty; the
specification does not state that, since its invariants bound the usage of
capability slots from below only and the composed layer charges the first
capabilities without filling an entry. The invariants exclude
`InvalidState` of the credit of a capability slot, and the states of the
kernel that of a release. The other errors of the write phase,
`WriteSetFull` of a stage and `InjectedFault`, are not modelled: the write
sets stay within $W$, and fault injection is a feature of test builds. -/
inductive CapabilityError where
  | invalidConfiguration
  | invalidRights
  | invalidSlot
  | invalidHandle
  | noCapability
  | staleHandle
  | wrongType
  | wrongPool
  | staleReference
  | transferGone
  | permissionDenied
  | revocationPending
  | transferPending
  | invalidBadge
  | slotOccupied
  | generationExhausted
  | depthExceeded
  | object (e : ObjectError)
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def CapabilityError.name : CapabilityError → String
  | .invalidConfiguration => "InvalidConfiguration"
  | .invalidRights => "InvalidRights"
  | .invalidSlot => "InvalidSlot"
  | .invalidHandle => "InvalidHandle"
  | .noCapability => "NoCapability"
  | .staleHandle => "StaleHandle"
  | .wrongType => "WrongType"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .transferGone => "TransferGone"
  | .permissionDenied => "PermissionDenied"
  | .revocationPending => "RevocationPending"
  | .transferPending => "TransferPending"
  | .invalidBadge => "InvalidBadge"
  | .slotOccupied => "SlotOccupied"
  | .generationExhausted => "GenerationExhausted"
  | .depthExceeded => "DepthExceeded"
  | .object e => e.name

/-- An error of the objects component as the entries return it: the three of
the error table as themselves, every other one carried by `object`. -/
def CapabilityError.ofObject : ObjectError → CapabilityError
  | .invalidConfiguration => .invalidConfiguration
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | e => .object e

/-! ## Handles -/

/-- The slots that the 16 low bits of a handle name, $2^{16}$ = 65,536. -/
def HANDLE_SLOTS : Nat := 2 ^ 16

/-- The largest generation of a table slot, $2^{48} - 1$: a deletion at it
retires the slot (`Handles`, Generations). -/
def TABLE_GENERATION_MAX : Nat := 2 ^ 48 - 1

/-- The slot number of a handle, its low 16 bits (`Handles`, Format). -/
def Handle.slot (h : UInt64) : Nat := h.toNat % HANDLE_SLOTS

/-- The generation of a handle, its high 48 bits. -/
def Handle.generation (h : UInt64) : Nat := h.toNat / HANDLE_SLOTS

/-- The handle of slot `s` at generation `g`, $g \cdot 2^{16} + s$. -/
def Handle.make (s g : Nat) : UInt64 := UInt64.ofNat (g * HANDLE_SLOTS + s)

/-! ## Entry references -/

/-- `capabilities::EntryRef`: a process slot, the generation of the process
that occupies it, a table slot and the generation of that table slot, 160
bits (`Terms`, Entry reference). The table generation, 48 bits, is held in
`UInt64`. -/
structure EntryRef where
  process : UInt32
  epoch : UInt64
  slot : UInt16
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The reference none: table generation 0, which no slot has. -/
def EntryRef.none : EntryRef := ⟨0, 0, 0, 0⟩

/-- Whether a reference is none: its table generation is 0. -/
def EntryRef.isNone (r : EntryRef) : Bool := r.generation == 0

/-! ## Bounds -/

/-- `capabilities::MAX_DEPTH` = 16: the references of the path of a new
capability (`Derivation and badges`, Depth). -/
def MAX_DEPTH : Nat := 16

/-- `capabilities::REVOKE_BATCH` = 4: the capabilities that a step of a
revocation removes and the slots that a step of a teardown takes
(`Revocation`, Order and steps; `Teardown of a table`). -/
def REVOKE_BATCH : Nat := 4

/-- The items of the largest write set of an entry, 37, of a step of a
teardown (`Check and execute`); within $W$ = 64 of the objects component. -/
def WRITE_SET_ITEMS : Nat := 37

/-! ## Modes and results -/

/-- The mode of a transfer: a copy keeps the source, a move deletes it at the
commit (`Transfer`, Reservation). -/
inductive TransferMode where
  | copy
  | move
  deriving DecidableEq, Repr, Inhabited

/-- The result of a call of `revoke`: completion, or `Again`, with which every
step of a long operation ends the call that has not completed it, the
progress stored in the tables (`Revocation`, Continuation and progress). -/
inductive RevokeResult where
  | again
  | complete
  deriving DecidableEq, Repr, Inhabited

/-- The result of `abort`: the reservation deleted, or gone, without a change,
when it no longer exists (`Transfer`, Abort). -/
inductive AbortResult where
  | aborted
  | gone
  deriving DecidableEq, Repr, Inhabited

/-- The result of a step of a teardown: the next progress, a slot number that
the lifecycle component stores, or completion after the last slot
(`Teardown of a table`). -/
inductive TeardownResult where
  | next (n : UInt64)
  | complete
  deriving DecidableEq, Repr, Inhabited

end Krepi.Spec.Capabilities
