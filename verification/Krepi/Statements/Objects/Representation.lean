module

public import KrepiGen.Objects.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.Objects.WriteSet

/-!
# Objects: the representation of the values of the code

How a value of the code of the `objects` component, as Aeneas translates it
into `KrepiGen.Objects`, stands for a value of its specification,
`Krepi.Spec.Objects`. The refinement statements of the component relate
each function to its specification through these definitions, and take
them, with the premises of the proof path
(`docs/domains/objects-capabilities/objects/proof.md`), as the hypotheses
on their arguments. The module imports the generated definitions of the
target `objects` alone.

- The errors, kinds, pools, allocation classes, items and split items are
  enumerations: each stands for the value of the same name. A reference
  stands for the reference of its three numbers, an owner and the state of a
  slot for those of the same name with the reference that they hold.
- A quota record holds its items in the order of `QuotaItem`, so it stands
  for the record whose item of each place is the item of that place; the
  counts of the pools and the audit counters hold one value for each pool in
  the order of `Pool`. Counts are 64 bits in the code and `Nat` in the
  specification.
- A slot stands for the slot of its state, generation and quota record. A
  slot of a pool other than the process pool, the slot of the device
  directory among them, holds no record: it stands for the slot with the
  record of 0. A slot of a pool and the slot of the device directory also
  hold the count of capabilities of their object, a field of the
  capabilities component that the specification of this component does not
  hold, so the representation does not read it. Two conditions on the code
  constrain it instead: `CapsZero`, every count is 0, which
  `ObjectTable::new` gives, and `CapsFrame`, which `WriteSet::commit` gives:
  a slot that the buffer writes back not allocated gets the count 0, and
  every other count is unchanged.
- A table stands for the table of its capacities, first pool number and
  record of the kernel domain whose five carved pools hold the slots of its
  slices, whose device directory holds its one slot, and whose pools have
  the counts of their places. The storage that the boot wiring passes
  stands for the lengths of its five slices of slots; the capability tables
  are the capabilities component's, and the representation does not read
  them.
- A write-set buffer stands for its first `len` keys with their copies, in
  their order, with `len` at most $W$. A key or a copy stands for the key or
  copy of the same name of the values that it holds; the key of a
  capability entry stands for a key of another component, and its copy for
  no copy.
- The sizes and the owner identities, which the specification takes as
  parameters, are the constants of the module.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64 Usize)
open KrepiGen.Objects
open Krepi.Spec.Objects

namespace Krepi.Statements.Objects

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

/-- An allocation class of the code as the class of the specification of the
same name. -/
def classOf : objects.AllocClass → AllocClass
  | .Ordinary => .ordinary
  | .Control => .control

/-- A quota item of the code as the item of the specification of the same
name. -/
def itemOf : objects.QuotaItem → Item
  | .ChildProcesses => .childProcesses
  | .Endpoints => .endpoints
  | .Notifications => .notifications
  | .CapabilitySlots => .capabilitySlots
  | .CommittedPages => .committedPages
  | .LoadedPages => .loadedPages
  | .PageTables => .pageTables

/-- A split item of the code as the split item of the specification of the
same name. -/
def splitItemOf : objects.SplitItem → SplitItem
  | .ChildProcesses => .childProcesses
  | .Endpoints => .endpoints
  | .Notifications => .notifications
  | .CommittedPages => .committedPages
  | .LoadedPages => .loadedPages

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

/-- The limits of the five split items of the code. -/
def limitsOf (l : objects.Limits) : Limits :=
  ⟨word64 l.child_processes, word64 l.endpoints, word64 l.notifications,
    word64 l.committed_pages, word64 l.loaded_pages⟩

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

/-! ## The capacity record and the storage carved at boot -/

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

/-- The sizes of the items of the eight allocations and of a page, which the
specification takes as a parameter: the constants of the module. -/
def sizes : Sizes :=
  ⟨objects.PROCESS_SLOT_BYTES.val, objects.THREAD_SLOT_BYTES.val, objects.ENDPOINT_SLOT_BYTES.val,
    objects.NOTIFICATION_SLOT_BYTES.val, objects.DEVICE_GRANT_SLOT_BYTES.val,
    objects.CAPABILITY_ENTRY_BYTES.val, objects.REGION_ROW_BYTES.val, objects.WRITE_SET_BYTES.val,
    objects.PAGE_SIZE.val⟩

/-- The owner identities of the eight allocations, which the specification
takes as a parameter: the constants of the module. -/
def ownerIds : OwnerIds :=
  ⟨word64 objects.OWNER_PROCESSES, word64 objects.OWNER_THREADS, word64 objects.OWNER_ENDPOINTS,
    word64 objects.OWNER_NOTIFICATIONS, word64 objects.OWNER_DEVICE_GRANTS,
    word64 objects.OWNER_CAPABILITY_TABLES, word64 objects.OWNER_REGION_TABLES,
    word64 objects.OWNER_WRITE_SETS⟩

/-- An allocation of the code as the allocation of its pages and owner
identity. -/
def allocationOf (a : objects.Allocation) : Allocation := ⟨a.pages.val, word64 a.owner⟩

/-- The capacities are ones that `validate_capacities` gave: for some bytes of
a record, free pages and pages for other holders, `validateCapacities` with
the pages of their table pool and their number of CPUs gives them. The
premise of the proof path on a `Capacities`, which its private fields keep:
only `validate_capacities` builds one. -/
def Validated (c : objects.Capacities) : Prop :=
  ∃ (bytes : List UInt8) (free others : UInt64),
    validateCapacities sizes bytes free (word64 c.table_pool) (word64 c.cpus) others =
      .ok (capsOf c)

/-- The storage of the code as the slots of its five slices. -/
def storageOf (st : objects.Storage) : Storage :=
  ⟨st.processes.val.length, st.threads.val.length, st.endpoints.val.length,
    st.notifications.val.length, st.device_grants.val.length⟩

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

/-- The storage that a table holds: its five slices of slots and its slice of
the capability tables. -/
def storageIn (t : objects.ObjectTable) : objects.Storage :=
  ⟨t.processes, t.threads, t.endpoints, t.notifications, t.device_grants,
    t.capability_tables⟩

/-- The backward function `back` of a table `t` that an entry takes by `&mut`
writes the pools and the capability tables in place: when the borrow of the
storage ends, it gives that storage the six slices of the table as they are
then, and every other field of `t`. -/
def InPlace (t : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable) :
    Prop :=
  ∀ t', back t' =
    { t with
      processes := t'.processes, threads := t'.threads, endpoints := t'.endpoints,
      notifications := t'.notifications, device_grants := t'.device_grants,
      capability_tables := t'.capability_tables }

/-! ## The counts of capabilities -/

/-- The count of capabilities of slot `i` of the carved pool `p` of a table:
the field `capabilities` of that slot of its slice, none beyond the slice.
The device directory is not a carved pool: its one slot is the field
`directory`, so this gives none for it. -/
def capabilitiesAt (t : objects.ObjectTable) : Pool → Nat → Option U64
  | .process, i => (t.processes.val[i]?).map (·.capabilities)
  | .thread, i => (t.threads.val[i]?).map (·.capabilities)
  | .endpoint, i => (t.endpoints.val[i]?).map (·.capabilities)
  | .notification, i => (t.notifications.val[i]?).map (·.capabilities)
  | .deviceDirectory, _ => none
  | .deviceGrant, i => (t.device_grants.val[i]?).map (·.capabilities)

/-- Every count of capabilities of a table is 0: that of each slot of the five
carved slices and that of the device directory. The count is a field of the
capabilities component, outside the representation; `ObjectTable::new` gives
it this value. -/
def CapsZero (t : objects.ObjectTable) : Prop :=
  (∀ p i c, capabilitiesAt t p i = some c → c = 0#u64) ∧ t.directory.capabilities = 0#u64

/-- The counts of capabilities of the table `t'` that the commit of the buffer
`B` gives from the table `t`: the count of the device directory is unchanged
and the five carved slices keep their lengths; in them, a slot whose copy in
the buffer is not allocated gets the count 0, and every other slot keeps its
count. The count is a field of the capabilities component, outside the
representation; `WriteSet::commit` clears it in a slot that it writes back
not allocated, and writes it nowhere else. -/
def CapsFrame (t : objects.ObjectTable) (B : WriteSet) (t' : objects.ObjectTable) : Prop :=
  t'.directory.capabilities = t.directory.capabilities ∧
    storageOf (storageIn t') = storageOf (storageIn t) ∧
    ∀ p i c, capabilitiesAt t p i = some c →
      capabilitiesAt t' p i =
        some (if (B.slot? p i).any (·.owner?.isNone) then 0#u64 else c)

/-! ## Write sets and audit counters -/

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

/-- The audit counts of one pool of the code. -/
def auditCountsOf (a : objects.AuditCounts) : AuditCounts :=
  ⟨word64 a.occupied, word64 a.released⟩

/-- The audit counters of a CPU as those of the specification: the counts of
each pool, in the order of `Pool`. -/
def auditOf (a : objects.Audit) : Audit :=
  let c := fun i => (a.pools.val.map auditCountsOf).getD i ⟨0, 0⟩
  ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩

end Krepi.Statements.Objects
