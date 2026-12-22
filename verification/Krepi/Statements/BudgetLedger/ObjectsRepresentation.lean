module

public import KrepiGen.BudgetLedger.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.Objects.WriteSet

/-!
# Budget ledger: the representation of the values of the objects component

The entries of the ledger take the object table by `&` and the write-set
buffer of the executing CPU by `&mut`, so the target `budget-ledger`
extracts the types of the `objects` component that they reach a second
time, into `KrepiGen.BudgetLedger`. This module states how those values
stand for the values of `Krepi.Spec.Objects`.

Each definition is that of the same name of
`Krepi.Statements.Objects.Representation`, docstring included: the two
modules differ in the namespace of the generated types that they read, and
a change of one is a change of the other. That module does not serve here:
it reads the types of `KrepiGen.Objects`, which are not those of this target,
and a module of statements imports the generated definitions of one target
alone (`Krepi.Statements.Basic`). Its module documentation describes the
representation: what a table and a buffer stand for, and that the
representation reads neither the count of capabilities of a slot nor the
copy of a capability entry, which belong to the capabilities component.

The statements of the ledger use the references, the tables and the
buffers. The errors and the kinds serve the theorems about `resolve` and
`stage` themselves, which the target proves again on its own types.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64 Usize)
open KrepiGen.BudgetLedger
open Krepi.Spec.Objects

namespace Krepi.Statements.BudgetLedger.Objects

/-! ## Enumerations -/

/-- An error of the code as the error of the specification of the same name. -/
def errorOf : objects.ObjectError → ObjectError
  | .InvalidConfiguration => .invalidConfiguration
  | .InsufficientMemory => .insufficientMemory
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .QuotaExceeded => .quotaExceeded
  | .PoolExhausted => .poolExhausted
  | .InvalidState => .invalidState
  | .WriteSetFull => .writeSetFull
  | .InjectedFault => .injectedFault

/-- A kind of the code as the kind of the specification of the same name. -/
def kindOf : objects.ObjectKind → Kind
  | .Process => .process
  | .Thread => .thread
  | .Endpoint => .endpoint
  | .Reply => .reply
  | .Notification => .notification
  | .VmRegion => .vmRegion
  | .DeviceDirectory => .deviceDirectory
  | .DeviceGrant => .deviceGrant

/-- A pool of the code as the pool of the specification of the same name. -/
def poolOf : objects.Pool → Pool
  | .Process => .process
  | .Thread => .thread
  | .Endpoint => .endpoint
  | .Notification => .notification
  | .DeviceDirectory => .deviceDirectory
  | .DeviceGrant => .deviceGrant

/-! ## References, owners and the states of slots -/

/-- A reference of the code as the reference of its pool number, slot number
and generation. -/
def refOf (r : objects.ObjectRef) : ObjectRef :=
  ⟨word64 r.pool, word32 r.slot, word64 r.generation⟩

/-- An owner of the code as the owner of the specification: the kernel domain,
or the process of the reference. -/
def ownerOf : objects.ObjectOwner → Owner
  | .Kernel => .kernel
  | .Process r => .process (refOf r)

/-- The state of a slot of the code as the state of the specification. -/
def stateOf : objects.SlotState → SlotState
  | .Free => .free
  | .Allocated o => .allocated (ownerOf o)
  | .Retired => .retired

/-! ## Quota records -/

/-- The limit and the two usages of an item of the code. -/
def itemQuotaOf (q : objects.ItemQuota) : ItemQuota :=
  ⟨word64 q.limit, word64 q.ordinary, word64 q.control⟩

/-- A quota record of the code as the record of the specification whose item
of each place, in the order of `QuotaItem`, is the item of that place of its
array of seven. -/
def recordOf (r : objects.QuotaRecord) : QuotaRecord :=
  let q := fun i => (r.items.val.map itemQuotaOf).getD i .zero
  ⟨⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6⟩⟩

/-! ## Slots and counts -/

/-- A slot as the entries give it and the buffer copies it: the slot of its
state, generation and record. -/
def slotOf (s : objects.Slot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, recordOf s.record⟩

/-- A slot of the process pool: the slot of its state, generation and the
record of its process. -/
def processSlotOf (s : objects.ProcessSlot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, recordOf s.record⟩

/-- A slot of another pool, or the slot of the device directory: the slot of
its state and generation, with the record of 0. -/
def objectSlotOf (s : objects.ObjectSlot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, .zero⟩

/-- The counts of a pool of the code as exact numbers. -/
def countsOf (c : objects.Counts) : Counts := ⟨c.free.val, c.allocated.val, c.retired.val⟩

/-! ## The capacity record -/

/-- The twelve fields of the capacities of the code as the object part of the
record. -/
def capacityRecordOf (c : objects.Capacities) : Record :=
  ⟨word32 c.processes, word32 c.threads, word32 c.endpoints, word32 c.notifications,
    word32 c.device_grants, word32 c.capability_slots, word32 c.vm_regions,
    word32 c.reserved_processes, word32 c.reserved_threads, word32 c.reserved_endpoints,
    word32 c.reserved_notifications, word32 c.reserved_device_grants⟩

/-- The capacities of the code as those of the specification: the object part
of the record, the pages of one table pool and the number of CPUs. -/
def capsOf (c : objects.Capacities) : Capacities :=
  ⟨capacityRecordOf c, word64 c.table_pool, word64 c.cpus⟩

/-! ## The table -/

/-- A table of the code as the table of the specification: its capacities,
its first pool number and the record of the kernel domain; the five carved
pools with the slots of its slices, the device directory with its one slot,
and each pool with the counts of its place in the order of `Pool`. -/
def tableOf (t : objects.ObjectTable) : ObjectTable :=
  let c := fun i => (t.counts.val.map countsOf).getD i ⟨0, 0, 0⟩
  { caps := capsOf t.capacities
    first := word64 t.first
    pools :=
      ⟨⟨t.processes.val.map processSlotOf, c 0⟩, ⟨t.threads.val.map objectSlotOf, c 1⟩,
        ⟨t.endpoints.val.map objectSlotOf, c 2⟩,
        ⟨t.notifications.val.map objectSlotOf, c 3⟩, ⟨[objectSlotOf t.directory], c 4⟩,
        ⟨t.device_grants.val.map objectSlotOf, c 5⟩⟩
    kernel := recordOf t.kernel }

/-! ## Write sets -/

/-- A key of the code as the key of the specification of the same name: a
slot by its pool and slot number, the counts of a pool, the record of the
kernel domain, or an item of another component by its number. The entry of
slot `s` of the capability table of process slot `p` is an item of another
component, of the number $2^{64} + p \cdot 2^{32} + s$: `p` and `s` have 32
bits, so two entries have the same number only when both are equal, and the
number is at least $2^{64}$, above the 64-bit number of every other item of
another component. Keys that the code compares as distinct stay distinct. -/
def keyOf : objects.WriteKey → Key
  | .Slot p i => .slot (poolOf p) i.val
  | .Counts p => .counts (poolOf p)
  | .Kernel => .kernel
  | .Other n => .other n.val
  | .Entry p s => .other (2 ^ 64 + p.val * 2 ^ 32 + s.val)

/-- A copy of the code as the copy of the specification of the same name; the
copy of a capability entry, an item of another component, as no copy. -/
def copyOf : objects.WriteCopy → Copy
  | .Slot s => .slot (slotOf s)
  | .Counts c => .counts (countsOf c)
  | .Record r => .record (recordOf r)
  | .None => .none
  | .Entry _ => .none

/-- A write-set buffer of the code stands for the buffer of the
specification of its first `len` keys, each with the copy of the same
index, in their order, with `len` at most $W$. -/
def WriteSetRepr (ws : objects.WriteSet) (B : WriteSet) : Prop :=
  ws.len.val ≤ W ∧
    B.entries = ((ws.keys.val.zip ws.copies.val).take ws.len.val).map fun (k, c) =>
      (keyOf k, copyOf c)

end Krepi.Statements.BudgetLedger.Objects
