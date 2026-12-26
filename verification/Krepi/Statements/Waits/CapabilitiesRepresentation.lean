module

public import Krepi.Statements.Waits.ObjectsRepresentation
public import Krepi.SpecProperties.Capabilities.Invariants

/-!
# Waits: the representation of the state of the capability tables

`signal`, `wait`, `check_source` and `wait_set_wait` look handles up in the
capability tables, and `revoked` reads the paths of the entries of a wait, so
the target `waits` extracts the types of the module `capabilities` that they
reach a further time, into `KrepiGen.Waits`. This module states how those
values stand for the values of `Krepi.Spec.Capabilities`, and when the tables of
the code, with an object table, stand for a state of that specification.

It is a copy of the part of `Krepi.Statements.Ipc.CapabilitiesRepresentation`
that these reads need, and that module names the one that it copies. Each
definition is that of the same name there, docstring included, in the
namespace of the generated types of this target, and a change of one is a
change of the other. The copy is necessary because a module of statements
imports the generated definitions of one target alone
(`Krepi.Statements.Basic`). Two things differ:

- The argument for the tables of the code is `tables` here and `T` there,
  since `T` is a definition of this target (`Krepi.Statements.Waits.Copies`).
- The copy has `Stored` alone, the state that the last write-back left, and
  not the state that the write set in progress would leave: every read of this
  target reads the tables, whatever the buffer holds, and none of its entries
  writes a capability. With `Stored` for the capabilities state of the state of
  this component, a write set in progress has changed no entry and no count.

The errors of a lookup carry those of the objects component, `Objects.errorOf`.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U16)
open KrepiGen.Waits
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind Pool)
open Krepi.Statements.Waits.Objects (tableOf)

namespace Krepi.Statements.Waits

/-! ## Values -/

/-- A 16-bit word of the code as one of the specifications. -/
def Caps.word16 (x : U16) : UInt16 := UInt16.ofNat x.val

/-- An error of the code as the error of the specification of the same name,
with the error of the objects component that it carries. -/
def Caps.errorOf : capabilities.CapabilityError → CapabilityError
  | .InvalidConfiguration => .invalidConfiguration
  | .InvalidRights => .invalidRights
  | .InvalidSlot => .invalidSlot
  | .InvalidHandle => .invalidHandle
  | .NoCapability => .noCapability
  | .StaleHandle => .staleHandle
  | .WrongType => .wrongType
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .TransferGone => .transferGone
  | .PermissionDenied => .permissionDenied
  | .RevocationPending => .revocationPending
  | .TransferPending => .transferPending
  | .InvalidBadge => .invalidBadge
  | .SlotOccupied => .slotOccupied
  | .GenerationExhausted => .generationExhausted
  | .DepthExceeded => .depthExceeded
  | .Object e => .object (Objects.errorOf e)

/-- An entry reference, by its four fields. -/
def Caps.entryRefOf (r : capabilities.EntryRef) : EntryRef :=
  ⟨word32 r.process, word64 r.epoch, word16 r.slot, word64 r.generation⟩

/-! ## The words of an entry -/

/-- The number of a state in the words of an entry. -/
def Caps.stateNumber : EntryState → Nat
  | .empty => 0
  | .usable => 1
  | .reservedCopy => 2
  | .reservedMove => 3
  | .retired => 4

/-- The number of a kind in the words of an entry. -/
def Caps.kindNumber : Kind → Nat
  | .process => 0
  | .thread => 1
  | .endpoint => 2
  | .reply => 3
  | .notification => 4
  | .vmRegion => 5
  | .deviceDirectory => 6
  | .deviceGrant => 7

/-- The number of a revocation mark in the words of an entry. -/
def Caps.markNumber : RevocationMark → Nat
  | .clear => 0
  | .removing => 1

/-- The four words of an entry reference, all 0 for none. -/
def Caps.referenceWords (r : EntryRef) : List Nat :=
  [r.process.toNat, r.epoch.toNat, r.slot.toNat, r.generation.toNat]

/-- The 92 words of an entry, as numbers. The words 0 to 2 hold the state, the
generation and the epoch; the word 3 the kind in its bits 0 to 7, the rights
in 8 to 15 and the revocation mark in 16 to 23, the others 0; the words 4 to 6
the reference of the object and the word 7 the badge; the words 8 to 11
`moving`; the words 12 to 75 the 16 references of the path, nearest first and
none beyond its length; and the words 76 to 79, 80 to 83, 84 to 87 and 88 to
91 `previous`, `next`, `first_child` and `last_child`. The places and the
numbers are literals here, not the constants of the code, so that a change of
one of them in the code contradicts the statements. -/
def Caps.entryWords (e : Entry) : List Nat :=
  [stateNumber e.state, e.generation.toNat, e.epoch.toNat,
    kindNumber e.kind + 2 ^ 8 * e.rights.toNat + 2 ^ 16 * markNumber e.revocation,
    e.object.pool.toNat, e.object.slot.toNat, e.object.generation.toNat, e.badge.toNat] ++
  referenceWords e.moving ++
  (List.range 16).flatMap (fun k => referenceWords (e.path.getD k .none)) ++
  referenceWords e.previous ++ referenceWords e.next ++
  referenceWords e.firstChild ++ referenceWords e.lastChild

/-- The words `x` of the code stand for the entry `e`: they are its words, and
its path fits the 16 references that they hold. -/
def Caps.EntryRepr (x : objects.CapabilityEntry) (e : Entry) : Prop :=
  x.words.val.map (·.val) = entryWords e ∧ e.path.length ≤ 16

/-! ## The table -/

/-- The words of entry `i` of the table of process slot `p` in the storage that
the object table holds, `capability_slots` entries for each process slot in
their order; none beyond the slots of a table and beyond the storage. -/
def Caps.storedEntry (t : objects.ObjectTable) (p i : Nat) : Option objects.CapabilityEntry :=
  if i < t.capacities.capability_slots.val then
    t.capability_tables.val[p * t.capacities.capability_slots.val + i]?
  else none

/-- The count of capabilities of slot `i` of pool `q` that the object table
holds, a field of the slot, that of the device directory included; 0 where the
pool has no slot. -/
def Caps.storedCount (t : objects.ObjectTable) (q : Pool) (i : Nat) : Nat :=
  match q with
  | .process => (t.processes.val[i]?).elim 0 (·.capabilities.val)
  | .thread => (t.threads.val[i]?).elim 0 (·.capabilities.val)
  | .endpoint => (t.endpoints.val[i]?).elim 0 (·.capabilities.val)
  | .notification => (t.notifications.val[i]?).elim 0 (·.capabilities.val)
  | .deviceDirectory => if i = 0 then t.directory.capabilities.val else 0
  | .deviceGrant => (t.device_grants.val[i]?).elim 0 (·.capabilities.val)

/-! ## The state -/

/-- The tables `tables` and the object table `t` of the code, whose entries and
counts are read by `entry` and `count`, stand for the tables and the counts of
the state `s`. -/
structure Caps.TablesRepr (tables : capabilities.Tables) (t : objects.ObjectTable)
    (entry : Nat → Nat → Option objects.CapabilityEntry) (count : Pool → Nat → Nat)
    (s : State) : Prop where
  /-- `Tables` holds the number of slots of the capacities. -/
  slots_eq : tables.slots = t.capacities.capability_slots
  /-- The storage holds a table for each process slot. -/
  storage_eq : t.capability_tables.val.length =
    t.capacities.processes.val * t.capacities.capability_slots.val
  /-- The state holds a table for each process slot, -/
  tables_eq : s.tables.length = t.capacities.processes.val
  /-- each with an entry for each slot. -/
  table_eq : ∀ table ∈ s.tables, table.length = t.capacities.capability_slots.val
  /-- Every entry that the code reads stands for that of the state, and it reads
  none where the state has none. -/
  entry_eq : ∀ p i, OptionRel EntryRepr (entry p i) (s.entry? p i)
  /-- Every count that the code reads is that of the state. -/
  count_eq : ∀ q i, count q i = s.countAt q i

/-- The tables `tables` and the object table `t` of the code stand for the state
`s` as the last write-back left it, whatever changes a write set in progress
holds: the relation of `lookup` and `count`. -/
structure Caps.Stored (tables : capabilities.Tables) (t : objects.ObjectTable) (s : State) :
    Prop extends TablesRepr tables t (storedEntry t) (storedCount t) s where
  /-- The object table stands for that of the state. -/
  objects_eq : tableOf t = s.objects

end Krepi.Statements.Waits
