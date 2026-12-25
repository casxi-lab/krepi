module

public import Krepi.Spec.Capabilities.Basic
public import Krepi.Spec.BudgetLedger.Basic

/-!
# Creation: constants, errors, packed registers and shares

The values that every part of the specification of the `creation` component
shares, as its contract
(`docs/domains/objects-capabilities/creation/contract.md`) states them:

- the constants of the fixed slots and of the grants (`Terms`);
- the errors of the error table (`Errors`), those of this component and
  those of the objects, capabilities, budget-ledger, scheduler,
  address-space, VM and loading components that its entries return as they
  are, with every two rules that share a name apart: `AdmissionRejected` of
  the scheduler and of the budget ledger; `GenerationExhausted` of a slot of
  a table and of the ASIDs; and, of the loading component, `Entry` for an
  entry that is no multiple of 4 and for one outside every RX segment, and
  `Capacity` for a segment beyond the limit and for a plan without a
  segment, which stand at two places of the order;
- the place of each error in the order of errors of the security model
  (`docs/security.md`, `Internal choices`), eight places, and the error that
  decides between two (`Errors`, Order);
- the fields of the packed registers of `spawn_begin` and of
  `class_and_ceiling` (`Child processes`, Staging; The commit);
- the values of a staging: the masks of the fixed slots, the shares and the
  grants.

The errors of the loading component are named here by the error table of its
contract (`docs/domains/runtime-sdk/dispatch/contract.md`), so that this
module imports none of its specification. The numeric values of the classes
belong to the ABI inventory: the decoding of a class is a parameter of the
specification, and `sampleClasses` is one, for the witnesses and the
vectors. The kinds, object references and limits are those of the objects
component, and handles and rights those of the capabilities component.

Machine widths are explicit where a value crosses an entry: a handle, a
register, a slot number, a mask, a share and an amount are `UInt64`. Inside
a definition arithmetic is on `Nat`, which does not wrap, and every rule that
compares with a power of two compares the exact value.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectError Limits)
open Krepi.Spec.Capabilities (CapabilityError)
open Krepi.Spec.BudgetLedger (Class)

/-! ## Constants -/

/-- `creation::SPAWN_GRANTS` = 4: the grants of a staging at most (`Terms`,
Grant). -/
def SPAWN_GRANTS : Nat := 4

/-- `creation::PROCESS_SLOT`, slot 0: the slot of the table of a new process
that holds its capability to itself (`Terms`, Fixed slots). -/
def PROCESS_SLOT : UInt64 := 0

/-- `creation::THREAD_SLOT`, slot 1: the slot of the table of a new process
that holds its capability to its thread. -/
def THREAD_SLOT : UInt64 := 1

/-! ## Errors -/

/-- `creation::CreationError`: the errors of the error table of `Errors`, in
its order, with those of `loader::validate` for a segment and for a commit,
which the entries return as they are; `injectedFault`, of a fault-injection
point of a test build (`Check and execute`); and two carriers. The carriers
hold an error that an entry of the capabilities component, with the entries
of the objects component that it makes, or an entry of the budget-ledger
component gives in the write phase, after every check of the entry of this
component has passed. The contract has that never happen (`Errors`,
Totality), so that no carrier is an error of its table. -/
inductive Error where
  | rootSlots
  | reservedBits
  | invalidSlot
  | sameSlot
  | invalidRights
  | invalidClass
  /-- `InvalidConfiguration` of the budget-ledger component. -/
  | invalidConfiguration
  | invalidHandle
  | noCapability
  | staleHandle
  | wrongType
  | staleReference
  | noImage
  | permissionDenied
  | revocationPending
  | transferPending
  | notOwnProcess
  | processNotAlive
  | staged
  | notStaged
  | slotTaken
  | slotOccupied
  /-- `GenerationExhausted` of the capabilities component: a slot of a table
  that has retired. -/
  | slotGenerationExhausted
  | quotaExceeded
  | imageShare
  /-- `AdmissionRejected` of the scheduler: a class or a ceiling above the
  class of the creator's thread. -/
  | classRejected
  /-- `AdmissionRejected` of the budget-ledger component: an amount beyond the
  holding of the creator's thread, or a second admission of the root. -/
  | amountRejected
  | grantsFull
  | poolExhausted
  /-- `Exhausted` of the address-space component: every ASID is held. -/
  | asidsExhausted
  /-- `GenerationExhausted` of the address-space component: the only free ASIDs
  have reached the last generation. -/
  | asidGenerationExhausted
  | outOfPages
  | depthExceeded
  | invalidState
  | bounds
  | alignment
  | overflow
  | permissions
  /-- `Entry` of the loading component: an entry that is no multiple of 4. -/
  | entryAlignment
  /-- `Entry` of the loading component: an entry in no RX segment. -/
  | entrySegment
  | truncated
  | overlap
  /-- `Capacity` of the loading component: a segment beyond the limit. -/
  | segmentsFull
  /-- `Capacity` of the loading component: a plan without a segment. -/
  | noSegment
  | privatePages
  | injectedFault
  | capability (e : CapabilityError)
  | ledger (e : BudgetLedger.Error)
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def Error.name : Error → String
  | .rootSlots => "RootSlots"
  | .reservedBits => "ReservedBits"
  | .invalidSlot => "InvalidSlot"
  | .sameSlot => "SameSlot"
  | .invalidRights => "InvalidRights"
  | .invalidClass => "InvalidClass"
  | .invalidConfiguration => "InvalidConfiguration"
  | .invalidHandle => "InvalidHandle"
  | .noCapability => "NoCapability"
  | .staleHandle => "StaleHandle"
  | .wrongType => "WrongType"
  | .staleReference => "StaleReference"
  | .noImage => "NoImage"
  | .permissionDenied => "PermissionDenied"
  | .revocationPending => "RevocationPending"
  | .transferPending => "TransferPending"
  | .notOwnProcess => "NotOwnProcess"
  | .processNotAlive => "ProcessNotAlive"
  | .staged => "Staged"
  | .notStaged => "NotStaged"
  | .slotTaken => "SlotTaken"
  | .slotOccupied => "SlotOccupied"
  | .slotGenerationExhausted | .asidGenerationExhausted => "GenerationExhausted"
  | .quotaExceeded => "QuotaExceeded"
  | .imageShare => "ImageShare"
  | .classRejected | .amountRejected => "AdmissionRejected"
  | .grantsFull => "GrantsFull"
  | .poolExhausted => "PoolExhausted"
  | .asidsExhausted => "Exhausted"
  | .outOfPages => "OutOfPages"
  | .depthExceeded => "DepthExceeded"
  | .invalidState => "InvalidState"
  | .bounds => "Bounds"
  | .alignment => "Alignment"
  | .overflow => "Overflow"
  | .permissions => "Permissions"
  | .entryAlignment | .entrySegment => "Entry"
  | .truncated => "Truncated"
  | .overlap => "Overlap"
  | .segmentsFull | .noSegment => "Capacity"
  | .privatePages => "PrivatePages"
  | .injectedFault => "InjectedFault"
  | .capability e => e.name
  | .ledger e => e.name

/-- The place of an error in the order of errors of the security model, as
the last column of the error table gives it: 2 the form of the register
arguments, 3 handle resolution, 4 rights, 6 object state, 7 the caller's
quota, 8 shared capacity. The operation number, 1, is a check of the
dispatch, and no entry of this component reads a user buffer, 5. `RootSlots`
stops the boot before any call and takes 0; a fault and the carriers come
after every place. -/
def Error.place : Error → Nat
  | .rootSlots => 0
  | .reservedBits | .invalidSlot | .sameSlot | .invalidRights | .invalidClass
  | .invalidConfiguration | .bounds | .alignment | .overflow | .permissions
  | .entryAlignment => 2
  | .invalidHandle | .noCapability | .staleHandle | .wrongType | .staleReference | .noImage => 3
  | .permissionDenied => 4
  | .revocationPending | .transferPending | .notOwnProcess | .processNotAlive | .staged
  | .notStaged | .slotTaken | .slotOccupied | .slotGenerationExhausted | .invalidState
  | .truncated | .overlap | .noSegment | .entrySegment => 6
  | .quotaExceeded | .imageShare | .classRejected | .amountRejected | .grantsFull
  | .segmentsFull | .privatePages => 7
  | .poolExhausted | .asidsExhausted | .asidGenerationExhausted | .outOfPages
  | .depthExceeded => 8
  | .injectedFault | .capability _ | .ledger _ => 9

/-- Of two errors, the one of the earlier place, and at the same place the
first (`Errors`, Order). -/
def Error.first (a b : Error) : Error := if b.place < a.place then b else a

/-- An error of a check of the objects component as the entries return it:
those of the error table as themselves, every other one carried. -/
def Error.ofObject : ObjectError → Error
  | .staleReference => .staleReference
  | .quotaExceeded => .quotaExceeded
  | .poolExhausted => .poolExhausted
  | e => .capability (.object e)

/-- An error of a check of the capabilities component as the entries return
it: those of the error table as themselves, every other one carried. -/
def Error.ofCapability : CapabilityError → Error
  | .invalidRights => .invalidRights
  | .invalidSlot => .invalidSlot
  | .invalidHandle => .invalidHandle
  | .noCapability => .noCapability
  | .staleHandle => .staleHandle
  | .wrongType => .wrongType
  | .staleReference => .staleReference
  | .permissionDenied => .permissionDenied
  | .revocationPending => .revocationPending
  | .transferPending => .transferPending
  | .slotOccupied => .slotOccupied
  | .generationExhausted => .slotGenerationExhausted
  | .depthExceeded => .depthExceeded
  | .object e => .ofObject e
  | e => .capability e

/-- The values of two checks that both pass, or the error that decides: that
of the one that fails and, when both fail, that of the earlier place, and at
the same place that of the first (`Endpoints`, Checks, 2; `Errors`,
Order). -/
def both : Except Error α → Except Error β → Except Error (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error e, .error f => .error (e.first f)
  | .error e, .ok _ => .error e
  | .ok _, .error f => .error f

/-! ## The staged values -/

/-- A grant (`Terms`, Grant; `Initial capabilities`): the handle of its source
in the table of the creator, the rights and the slot of the table of the
child. -/
structure Grant where
  source : UInt64
  rights : UInt64
  slot : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- What the packed registers of `spawn_begin` name (`Child processes`,
Staging): the slots of the table of the creator for its capabilities to the
child and to the thread of the child, the masks of the two fixed slots, and
the five shares. -/
structure Request where
  processSlot : UInt64
  threadSlot : UInt64
  processMask : UInt64
  threadMask : UInt64
  shares : Limits
  deriving DecidableEq, Repr, Inhabited

/-! ## The packed registers -/

/-- The field of `width` bits of a register from bit `lo` on. -/
def field (r : UInt64) (lo width : Nat) : UInt64 := UInt64.ofNat (r.toNat / 2 ^ lo % 2 ^ width)

/-- Whether the packed registers of `spawn_begin` set no bit outside their
fields: `slots_and_masks` has the fields of the bits 0 to 41 and
`object_shares` those of the bits 0 to 62; the two fields of `page_shares`
fill its 64 bits. -/
def fieldsOnly (slotsAndMasks objectShares : UInt64) : Bool :=
  slotsAndMasks.toNat < 2 ^ 42 && objectShares.toNat < 2 ^ 63

/-- The fields of `slots_and_masks`, `page_shares` and `object_shares`
(`Child processes`, the table of the registers). -/
def Request.ofRegisters (slotsAndMasks pageShares objectShares : UInt64) : Request where
  processSlot := field slotsAndMasks 0 16
  threadSlot := field slotsAndMasks 16 16
  processMask := field slotsAndMasks 32 5
  threadMask := field slotsAndMasks 37 5
  shares :=
    { childProcesses := field objectShares 0 21
      endpoints := field objectShares 21 21
      notifications := field objectShares 42 21
      committedPages := field pageShares 0 32
      loadedPages := field pageShares 32 32 }

/-- The encoding of the classes in the ABI inventory, a parameter of the
specification: the class that a field of 8 bits names, none for a value that
names no class. -/
abbrev ClassDecoding := UInt64 → Option Class

/-- The class and the ceiling of `class_and_ceiling` (`Child processes`, The
commit): the fields of the bits 0 to 7 and 8 to 15, every other bit 0; none
when a bit outside the fields is set or a field names no class. -/
def classAndCeiling (decode : ClassDecoding) (r : UInt64) : Option (Class × Class) :=
  if r.toNat < 2 ^ 16 then
    match decode (field r 0 8), decode (field r 8 8) with
    | some k, some c => some (k, c)
    | _, _ => none
  else none

/-- A decoding of the classes, for the witnesses and the vectors: 0 is
background, 1 interactive and 2 control. -/
def sampleClasses : ClassDecoding := fun n =>
  if n = 0 then some .background
  else if n = 1 then some .interactive
  else if n = 2 then some .control
  else none

end Krepi.Spec.Creation
