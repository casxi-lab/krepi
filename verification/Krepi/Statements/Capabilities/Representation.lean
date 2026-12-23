module

public import Krepi.Statements.Capabilities.ObjectsRepresentation
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants

/-!
# Capabilities: the representation of the state of the code

How the values of the code of the `capabilities` module, as Aeneas
translates them into `KrepiGen.Capabilities`, stand for the values of
`Krepi.Spec.Capabilities`, and when the tables of the code, with an object
table and a write-set buffer, stand for a state of the specification. The
refinement statements of the component relate each function to its
specification through these definitions. The module reaches the generated
definitions of the target `capabilities` alone; the values of the objects
component are those of `Krepi.Statements.Capabilities.ObjectsRepresentation`.

- An error, a mode and a result stand for the value of the same name, and an
  entry reference and what `lookup` gives for those of their fields. A handle
  of the code is its 64 bits and a rights mask its 8.
- An entry of a table is 92 words, in the storage that the object table holds
  and in the copies of a buffer alike. `EntryRepr` states each word as a
  number, at its literal place: the numbers of the enumerations, the bits
  that a field leaves unused, which are 0, and the references of the path in
  their places, the unused ones, which are none, last. A relation of the
  fields that the code reads would say less: it would admit a bit that the
  code does not read and keeps, and, if it left out the references none of a
  path, a path with a gap, whose first reference `commit` and the
  specification would then not read alike.
- The code holds an entry twice while a write set is in progress, in the
  table and as the copy of the buffer, and the count of capabilities of an
  object slot in the table and, once changed, in `Tables`. The write entries
  read the copy of an entry and the changed count where there is one
  (`readEntry`, `readCount`). `lookup` and `count` read the table alone
  (`storedEntry`, `storedCount`), whatever a write set in progress holds.
- `StateRepr` is therefore the state that the write set would leave if it
  were written back now: the object table with every copy of the buffer in
  it, the entries through their copies, and the counts with the changed ones
  over them. `Stored` is the state that the last write-back left. With an
  empty buffer and no changed count the two are the same.
- Both are relations and compute no state from the code. They include the
  shape that the entries rely on: the number of slots that `Tables` holds is
  that of the capacities, the storage and the tables of the specification
  have an entry for each slot of each process slot; and, for a write set in
  progress, a well-formed buffer and the shape of the changed counts
  (`ChangesShaped`).
- The words are a function of the entry, and an entry is not one of its
  words: a path has the same words with and without a reference none at its
  end. No entry of the specification tells the two apart, since each reads
  the live references of a path or its first one.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U16)
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind Pool WriteSet W)
open Krepi.Statements.Capabilities.Objects (refOf poolOf tableOf keyOf WriteSetRepr)

namespace Krepi.Statements.Capabilities

/-! ## Values -/

/-- A 16-bit word of the code as one of the specifications. -/
def word16 (x : U16) : UInt16 := UInt16.ofNat x.val

/-- An error of the code as the error of the specification of the same name,
with the error of the objects component that it carries. -/
def errorOf : capabilities.CapabilityError → CapabilityError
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
def entryRefOf (r : capabilities.EntryRef) : EntryRef :=
  ⟨word32 r.process, word64 r.epoch, word16 r.slot, word64 r.generation⟩

/-- What `lookup` gives, by its three fields. -/
def foundOf (f : capabilities.Found) : Found :=
  ⟨entryRefOf f.entry, refOf f.object, word64 f.badge⟩

/-- A mode of the code as the mode of the specification of the same name. -/
def modeOf : capabilities.TransferMode → TransferMode
  | .Copy => .copy
  | .Move => .move

/-- The result of `revoke`. -/
def revokeResultOf : capabilities.RevokeResult → RevokeResult
  | .Again => .again
  | .Complete => .complete

/-- The result of `abort`. -/
def abortResultOf : capabilities.AbortResult → AbortResult
  | .Aborted => .aborted
  | .Gone => .gone

/-- The result of `teardown_step`, with the next progress. -/
def teardownResultOf : capabilities.TeardownResult → TeardownResult
  | .Next n => .next (word64 n)
  | .Complete => .complete

/-! ## The words of an entry -/

/-- The number of a state in the words of an entry. -/
def stateNumber : EntryState → Nat
  | .empty => 0
  | .usable => 1
  | .reservedCopy => 2
  | .reservedMove => 3
  | .retired => 4

/-- The number of a kind in the words of an entry. -/
def kindNumber : Kind → Nat
  | .process => 0
  | .thread => 1
  | .endpoint => 2
  | .reply => 3
  | .notification => 4
  | .vmRegion => 5
  | .deviceDirectory => 6
  | .deviceGrant => 7

/-- The number of a revocation mark in the words of an entry. -/
def markNumber : RevocationMark → Nat
  | .clear => 0
  | .removing => 1

/-- The four words of an entry reference, all 0 for none. -/
def referenceWords (r : EntryRef) : List Nat :=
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
def entryWords (e : Entry) : List Nat :=
  [stateNumber e.state, e.generation.toNat, e.epoch.toNat,
    kindNumber e.kind + 2 ^ 8 * e.rights.toNat + 2 ^ 16 * markNumber e.revocation,
    e.object.pool.toNat, e.object.slot.toNat, e.object.generation.toNat, e.badge.toNat] ++
  referenceWords e.moving ++
  (List.range 16).flatMap (fun k => referenceWords (e.path.getD k .none)) ++
  referenceWords e.previous ++ referenceWords e.next ++
  referenceWords e.firstChild ++ referenceWords e.lastChild

/-- The words `x` of the code stand for the entry `e`: they are its words, and
its path fits the 16 references that they hold. -/
def EntryRepr (x : objects.CapabilityEntry) (e : Entry) : Prop :=
  x.words.val.map (·.val) = entryWords e ∧ e.path.length ≤ 16

/-! ## The table and the copies -/

/-- The words of entry `i` of the table of process slot `p` in the storage that
the object table holds, `capability_slots` entries for each process slot in
their order; none beyond the slots of a table and beyond the storage. -/
def storedEntry (t : objects.ObjectTable) (p i : Nat) : Option objects.CapabilityEntry :=
  if i < t.capacities.capability_slots.val then
    t.capability_tables.val[p * t.capacities.capability_slots.val + i]?
  else none

/-- The count of capabilities of slot `i` of pool `q` that the object table
holds, a field of the slot, that of the device directory included; 0 where the
pool has no slot. -/
def storedCount (t : objects.ObjectTable) (q : Pool) (i : Nat) : Nat :=
  match q with
  | .process => (t.processes.val[i]?).elim 0 (·.capabilities.val)
  | .thread => (t.threads.val[i]?).elim 0 (·.capabilities.val)
  | .endpoint => (t.endpoints.val[i]?).elim 0 (·.capabilities.val)
  | .notification => (t.notifications.val[i]?).elim 0 (·.capabilities.val)
  | .deviceDirectory => if i = 0 then t.directory.capabilities.val else 0
  | .deviceGrant => (t.device_grants.val[i]?).elim 0 (·.capabilities.val)

/-- The items that a buffer holds, in their order: its first `len` keys, each
with its copy, as values of the code. -/
def itemsOf (ws : objects.WriteSet) : List (objects.WriteKey × objects.WriteCopy) :=
  (ws.keys.val.zip ws.copies.val).take ws.len.val

/-- The counts that the write set in progress changed: the first `len` items. -/
def changesOf (T : capabilities.Tables) : List capabilities.Change :=
  T.changes.items.val.take T.changes.len.val

/-- Whether a key is that of entry `i` of the table of process slot `p`. -/
def isEntry (p i : Nat) : objects.WriteKey → Bool
  | .Entry q j => q.val == p && j.val == i
  | _ => false

/-- The words of entry `i` of the table of process slot `p` that a write entry
reads: the copy that the buffer holds under the key of the entry, and the
words of the table when it holds no such key. A key that is held without the
copy of an entry gives none, so that the relation of the entries gives each
key of an entry within the tables such a copy, and each beyond them none. -/
def readEntry (t : objects.ObjectTable) (ws : objects.WriteSet) (p i : Nat) :
    Option objects.CapabilityEntry :=
  match (itemsOf ws).find? (isEntry p i ·.1) with
  | some (_, .Entry x) => some x
  | some _ => none
  | none => storedEntry t p i

/-- The count of capabilities of slot `i` of pool `q` that a write entry reads:
the changed count of the slot, and the count of the table when the write set
has changed none. -/
def readCount (T : capabilities.Tables) (t : objects.ObjectTable) (q : Pool) (i : Nat) : Nat :=
  match (changesOf T).find? (fun c => poolOf c.pool == q && c.slot.val == i) with
  | some c => c.count.val
  | none => storedCount t q i

/-! ## The state -/

/-- The tables `T` and the object table `t` of the code, whose entries and
counts are read by `entry` and `count`, stand for the tables and the counts of
the state `s`. -/
structure TablesRepr (T : capabilities.Tables) (t : objects.ObjectTable)
    (entry : Nat → Nat → Option objects.CapabilityEntry) (count : Pool → Nat → Nat)
    (s : State) : Prop where
  /-- `Tables` holds the number of slots of the capacities. -/
  slots_eq : T.slots = t.capacities.capability_slots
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

/-- The tables `T` and the object table `t` of the code stand for the state
`s` as the last write-back left it, whatever changes a write set in progress
holds: the relation of `lookup` and `count`. -/
structure Stored (T : capabilities.Tables) (t : objects.ObjectTable) (s : State) : Prop extends
    TablesRepr T t (storedEntry t) (storedCount t) s where
  /-- The object table stands for that of the state. -/
  objects_eq : tableOf t = s.objects

/-- The shape of the changed counts beside the buffer `B`: at most $W$, each
of another object slot, whose key the buffer holds. -/
def ChangesShaped (T : capabilities.Tables) (B : WriteSet) : Prop :=
  let keys := (changesOf T).map fun c => Krepi.Spec.Objects.Key.slot (poolOf c.pool) c.slot.val
  T.changes.len.val ≤ W ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ B.keys

/-- The tables `T`, the object table `t` and the write-set buffer `ws` of the
code, which stands for `B`, stand for the state `s` that the write set would
leave if it were written back: the relation of the write entries. -/
structure StateRepr (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) : Prop extends
    TablesRepr T t (readEntry t ws) (readCount T t) s where
  /-- The buffer of the code stands for `B`, -/
  buffer_eq : WriteSetRepr ws B
  /-- whose keys are distinct, each with a copy of its kind, -/
  buffer_shaped : B.WellFormed (tableOf t)
  /-- and which, written back, gives the object table of the state. -/
  objects_eq : B.result (tableOf t) = s.objects
  /-- The changed counts keep their shape. -/
  changes_shaped : ChangesShaped T B

end Krepi.Statements.Capabilities
