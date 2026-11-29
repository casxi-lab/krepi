module

public import Krepi.Spec.Objects.Basic

/-!
# Objects: the capacity record and the storage carved at boot

`objects::validate_capacities`, `Capacities::allocations` and
`Capacities::root_limits` of the first row of the contract's entry table
(`docs/domains/objects-capabilities/objects/contract.md`), with the rules of
`Capacity record`, `Storage carved at boot` and, for the root's starting
limits, `Metadata quotas`.

The object part of a capacity record is its first 48 bytes, twelve unsigned
32-bit fields, little-endian (`Record.decode`). `validate_capacities` makes
checks 2 to 5 of the record in their order and returns the capacities or the
error of the first check that fails:

- check 2: the 48 bytes, the seven fields from `processes` to `vm_regions`
  at least 1, `capability_slots` at most 65,536 and `vm_regions` at most
  `MAX_REGIONS` (`InvalidConfiguration`);
- check 3: at least as many threads as processes (`InvalidConfiguration`);
- check 4: each control reserve at most the capacity of its pool
  (`InvalidConfiguration`);
- check 5: the pages of the eight allocations, the pages of the table pools
  of the address spaces for the process capacity, and the pages that the
  boot wiring carves for other holders before the root, together at most
  the free pages of the page ownership table (`InsufficientMemory`).

Checks 2 to 4 share their error, so their order is not observable. The
boot wiring makes check 1, the framing of the record in the boot-bundle
directory, and `vm::check_config` before `validate_capacities`, and check 6,
the process capacity against the ASIDs, after it; those belong to the
address-space and VM components and are not stated here.

The pages for other holders are an input of 64 bits that the boot wiring
computes and passes: the root's private allocation, one page of boot
information, the pages of the memory of the root's RW segments and
`ROOT_STACK_PAGES`, and the page pool with its frame metadata, which the
`Config` of `vm::check_config` gives. The module `objects` imports neither
the VM nor the address-space component, so this specification takes the sum
as a number.

The sizes of the items of the eight allocations are constants of the core
that the types of their components give, and the page size is that of the
page ownership table; the specification takes them as a parameter
(`Sizes`), and every statement holds for every choice. The pages of an
allocation are its number of items times the size of an item, rounded up to
whole pages, computed exactly on `Nat`: with the constants of the core the
products fit 64 bits, and the comparison of check 5 compares the exact sum.
The free pages, the pages of one table pool, the number of CPUs and the
pages for other holders are inputs of 64 bits.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## The object part of the record -/

/-- The object part of a capacity record: twelve unsigned 32-bit fields, in
the order of the field table of `Capacity record`. -/
structure Record where
  processes : UInt32
  threads : UInt32
  endpoints : UInt32
  notifications : UInt32
  deviceGrants : UInt32
  capabilitySlots : UInt32
  vmRegions : UInt32
  reservedProcesses : UInt32
  reservedThreads : UInt32
  reservedEndpoints : UInt32
  reservedNotifications : UInt32
  reservedDeviceGrants : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- The bytes of the object part, 48; the VM and loading part follows it. -/
def RECORD_BYTES : Nat := 48

/-- The unsigned 32-bit little-endian value of the four bytes at `offset`. -/
def le32 (bytes : List UInt8) (offset : Nat) : UInt32 :=
  UInt32.ofNat ((bytes.getD offset 0).toNat + (bytes.getD (offset + 1) 0).toNat * 0x100 +
    (bytes.getD (offset + 2) 0).toNat * 0x1_0000 + (bytes.getD (offset + 3) 0).toNat * 0x100_0000)

/-- The object part of the bytes of a record, or none when they are fewer
than its 48 bytes. The bytes from 48 on are the VM and loading part, which
this component does not read. -/
def Record.decode (bytes : List UInt8) : Option Record :=
  if bytes.length < RECORD_BYTES then none
  else some
    ⟨le32 bytes 0, le32 bytes 4, le32 bytes 8, le32 bytes 12, le32 bytes 16, le32 bytes 20,
      le32 bytes 24, le32 bytes 28, le32 bytes 32, le32 bytes 36, le32 bytes 40, le32 bytes 44⟩

/-- Check 2 on a decoded record: the seven fields from `processes` to
`vm_regions` at least 1, `capability_slots` at most 65,536 and `vm_regions`
at most `MAX_REGIONS`. A capacity fits its 32-bit field and so the slot
number of a reference. -/
def Record.check2 (r : Record) : Bool :=
  1 ≤ r.processes.toNat && 1 ≤ r.threads.toNat && 1 ≤ r.endpoints.toNat &&
    1 ≤ r.notifications.toNat && 1 ≤ r.deviceGrants.toNat && 1 ≤ r.capabilitySlots.toNat &&
    1 ≤ r.vmRegions.toNat && r.capabilitySlots.toNat ≤ MAX_CAPABILITY_SLOTS &&
    r.vmRegions.toNat ≤ MAX_REGIONS

/-- Check 3: at least as many threads as processes. -/
def Record.check3 (r : Record) : Bool := r.processes.toNat ≤ r.threads.toNat

/-- Check 4: each control reserve at most the capacity of its pool; a reserve
may be 0. -/
def Record.check4 (r : Record) : Bool :=
  r.reservedProcesses.toNat ≤ r.processes.toNat && r.reservedThreads.toNat ≤ r.threads.toNat &&
    r.reservedEndpoints.toNat ≤ r.endpoints.toNat &&
    r.reservedNotifications.toNat ≤ r.notifications.toNat &&
    r.reservedDeviceGrants.toNat ≤ r.deviceGrants.toNat

/-! ## Capacities -/

/-- `objects::Capacities`: the object part of a record once it has passed its
checks, with the two values of the boot wiring that its entries read later:
the pages of the table pool of one address space, the tables of one table
pool, which `occupy` of a process slot writes as the limit and usage of its
page-table pages, and the number of CPUs, for which `allocations` counts the
write-set buffers. -/
structure Capacities where
  record : Record
  tablePool : UInt64
  cpus : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Checks 2 to 4 hold for the record of the capacities: the capacities that
`validate_capacities` gives, which `ObjectTable::new` checks again. -/
def Capacities.valid (c : Capacities) : Bool :=
  c.record.check2 && c.record.check3 && c.record.check4

/-- The capacity of a pool: the field of the record for a carved pool, and 1
for the device directory. -/
def Capacities.capacity (c : Capacities) : Pool → Nat
  | .process => c.record.processes.toNat
  | .thread => c.record.threads.toNat
  | .endpoint => c.record.endpoints.toNat
  | .notification => c.record.notifications.toNat
  | .deviceDirectory => 1
  | .deviceGrant => c.record.deviceGrants.toNat

/-- The control reserve of a pool: the field of the record for a carved pool,
and 0 for the device directory. -/
def Capacities.reserve (c : Capacities) : Pool → Nat
  | .process => c.record.reservedProcesses.toNat
  | .thread => c.record.reservedThreads.toNat
  | .endpoint => c.record.reservedEndpoints.toNat
  | .notification => c.record.reservedNotifications.toNat
  | .deviceDirectory => 0
  | .deviceGrant => c.record.reservedDeviceGrants.toNat

/-- The ordinary capacity of a pool: its capacity less its control reserve,
the slots of its ordinary range. -/
def Capacities.ordinary (c : Capacities) (p : Pool) : Nat := c.capacity p - c.reserve p

/-! ## The storage carved at boot -/

/-- The sizes, in bytes, of an item of each of the eight allocations, which
the types of their components give: a slot of each of the five pools, an
entry of a capability table, a row of a VM region table and the buffer of
one CPU, of $W$ items; and the size of a page. Parameters of the
specification. -/
structure Sizes where
  process : Nat
  thread : Nat
  endpoint : Nat
  notification : Nat
  deviceGrant : Nat
  capabilityEntry : Nat
  regionRow : Nat
  writeSetBuffer : Nat
  page : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `n` items of `size` bytes rounded up to whole pages of `page` bytes. -/
def pagesOf (page n size : Nat) : Nat := (n * size + page - 1) / page

/-- An allocation of the storage carved at boot: its pages and its owner
identity. -/
structure Allocation where
  pages : Nat
  owner : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `Capacities::allocations`: the eight allocations of
`Storage carved at boot`, in the order of their table, each with its pages
and its owner identity: the five pools, a capability table of
`capability_slots` entries and a VM region table of `vm_regions` rows for
every slot of the process pool, and a buffer for every CPU. -/
def Capacities.allocations (c : Capacities) (z : Sizes) (ids : OwnerIds) : List Allocation :=
  let r := c.record
  [⟨pagesOf z.page r.processes.toNat z.process, ids.processes⟩,
    ⟨pagesOf z.page r.threads.toNat z.thread, ids.threads⟩,
    ⟨pagesOf z.page r.endpoints.toNat z.endpoint, ids.endpoints⟩,
    ⟨pagesOf z.page r.notifications.toNat z.notification, ids.notifications⟩,
    ⟨pagesOf z.page r.deviceGrants.toNat z.deviceGrant, ids.deviceGrants⟩,
    ⟨pagesOf z.page (r.processes.toNat * r.capabilitySlots.toNat) z.capabilityEntry,
      ids.capabilityTables⟩,
    ⟨pagesOf z.page (r.processes.toNat * r.vmRegions.toNat) z.regionRow, ids.regionTables⟩,
    ⟨pagesOf z.page c.cpus.toNat z.writeSetBuffer, ids.writeSets⟩]

/-- The pages of the eight allocations together. They do not depend on the
owner identities. -/
def Capacities.storagePages (c : Capacities) (z : Sizes) : Nat :=
  ((c.allocations z ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).map (·.pages)).sum

/-- Check 5: the pages of the eight allocations, the pages of the table pools
of the address spaces, one table pool for each slot of the process pool, and
the pages that the boot wiring carves for other holders before the root,
together at most the free pages of the page ownership table. -/
def Capacities.check5 (c : Capacities) (z : Sizes) (free others : UInt64) : Bool :=
  c.storagePages z + c.tablePool.toNat * c.record.processes.toNat + others.toNat ≤ free.toNat

/-- `objects::validate_capacities(bytes, free, table_pool, cpus, others)`:
checks 2 to 5 in their order on the bytes of the record, with the free pages
of the page ownership table, the pages of the table pool of one address
space, the number of CPUs and the pages carved for other holders before the
root, which the boot wiring passes; the capacities, or the error of the
first check that fails. It writes nothing. -/
def validateCapacities (z : Sizes) (bytes : List UInt8) (free tablePool cpus others : UInt64) :
    Except ObjectError Capacities :=
  match Record.decode bytes with
  | none => .error .invalidConfiguration
  | some r =>
    if !(r.check2 && r.check3 && r.check4) then .error .invalidConfiguration
    else
      let c : Capacities := ⟨r, tablePool, cpus⟩
      if c.check5 z free others then .ok c else .error .insufficientMemory

/-! ## The root's starting limits -/

/-- `Capacities::root_limits(committed, loaded)`: the root's starting limits
of the five split items: for child processes, the smaller of the ordinary
capacities of the process and the thread pool; for endpoints and
notifications, the ordinary capacity of their pool; for committed VM pages
and private pages of loaded images, the values of the VM and loading part of
the record, which its caller passes. It writes nothing. -/
def Capacities.rootLimits (c : Capacities) (committed loaded : UInt64) : Limits :=
  ⟨UInt64.ofNat (min (c.ordinary .process) (c.ordinary .thread)),
    UInt64.ofNat (c.ordinary .endpoint), UInt64.ofNat (c.ordinary .notification), committed,
    loaded⟩

end Krepi.Spec.Objects
