module

/-!
# Objects: kinds, pools, errors, references and quota items

The values that every part of the specification of the `objects` component
shares, as its contract (`docs/domains/objects-capabilities/objects/contract.md`)
states them:

- the eight kinds of object and the six pools, in the order of their pool
  numbers (`Object kinds and pools`);
- the nine errors, in the order of the error table (`Errors`);
- references, owners and allocation classes (`Terms`);
- the seven quota items, five of which are split from a creator
  (`Metadata quotas`);
- the capacity of a write-set buffer, $W$ = 64 (`Write-set transactions`),
  and the bounds of check 2 of the capacity record (`Capacity record`);
- the eight owner identities of the allocations of the storage carved at
  boot (`Storage carved at boot`), which are parameters of the
  specification: the module defines them as constants of the core, and the
  statements hold for every choice of eight nonzero identities that differ
  from each other (`OwnerIds.Valid`).

Machine widths are explicit where a value crosses an entry: pool numbers and
generations are `UInt64`, slot numbers and the fields of the capacity record
`UInt32`, and the limits and usages of a quota record `UInt64`. Inside a
definition arithmetic is on `Nat`, which does not wrap, and every rule that
compares with a power of two compares the exact value.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## Kinds and pools -/

/-- The eight kinds of object (`Object kinds and pools`). -/
inductive Kind where
  | process
  | thread
  | endpoint
  | reply
  | notification
  | vmRegion
  | deviceDirectory
  | deviceGrant
  deriving DecidableEq, Repr, Inhabited

/-- The name of a kind as the contract writes it. -/
def Kind.name : Kind → String
  | .process => "process"
  | .thread => "thread"
  | .endpoint => "endpoint"
  | .reply => "reply"
  | .notification => "notification"
  | .vmRegion => "VM region"
  | .deviceDirectory => "device directory"
  | .deviceGrant => "device grant"

/-- The six pools of the object table, in the order of their pool numbers:
the five pools carved at boot and the device directory, a pool of one slot
held in the table itself (`Object kinds and pools`, Pool numbers). -/
inductive Pool where
  | process
  | thread
  | endpoint
  | notification
  | deviceDirectory
  | deviceGrant
  deriving DecidableEq, Repr, Inhabited

/-- The place of a pool in the order of the pool numbers: its pool number is
the first pool number plus this offset. -/
def Pool.offset : Pool → Nat
  | .process => 0
  | .thread => 1
  | .endpoint => 2
  | .notification => 3
  | .deviceDirectory => 4
  | .deviceGrant => 5

/-- The six pools in the order of their numbers. -/
def Pool.all : List Pool :=
  [.process, .thread, .endpoint, .notification, .deviceDirectory, .deviceGrant]

/-- The five pools carved at boot, whose capacities the capacity record sets;
the device directory is not among them. -/
def Pool.carved : Pool → Bool
  | .deviceDirectory => false
  | _ => true

/-- The kind of the objects of a pool. -/
def Pool.kind : Pool → Kind
  | .process => .process
  | .thread => .thread
  | .endpoint => .endpoint
  | .notification => .notification
  | .deviceDirectory => .deviceDirectory
  | .deviceGrant => .deviceGrant

/-- The pool of a kind: a reply lives in its thread and a VM region in its
process, so neither has one. -/
def Kind.pool? : Kind → Option Pool
  | .process => some .process
  | .thread => some .thread
  | .endpoint => some .endpoint
  | .notification => some .notification
  | .deviceDirectory => some .deviceDirectory
  | .deviceGrant => some .deviceGrant
  | .reply => none
  | .vmRegion => none

/-- A value for each of the six pools. -/
structure PerPool (α : Type) where
  process : α
  thread : α
  endpoint : α
  notification : α
  deviceDirectory : α
  deviceGrant : α
  deriving DecidableEq, Repr

/-- The value of a pool. -/
def PerPool.get (v : PerPool α) : Pool → α
  | .process => v.process
  | .thread => v.thread
  | .endpoint => v.endpoint
  | .notification => v.notification
  | .deviceDirectory => v.deviceDirectory
  | .deviceGrant => v.deviceGrant

/-- The values with the value of pool `p` replaced by `a`. -/
def PerPool.set (v : PerPool α) (p : Pool) (a : α) : PerPool α :=
  match p with
  | .process => { v with process := a }
  | .thread => { v with thread := a }
  | .endpoint => { v with endpoint := a }
  | .notification => { v with notification := a }
  | .deviceDirectory => { v with deviceDirectory := a }
  | .deviceGrant => { v with deviceGrant := a }

/-- The same value for every pool. -/
def PerPool.const (a : α) : PerPool α := ⟨a, a, a, a, a, a⟩

instance [Inhabited α] : Inhabited (PerPool α) := ⟨PerPool.const default⟩

/-! ## Errors -/

/-- The nine errors of the component, in the order of the error table of
`Errors`. -/
inductive ObjectError where
  | invalidConfiguration
  | insufficientMemory
  | wrongPool
  | staleReference
  | quotaExceeded
  | poolExhausted
  | invalidState
  | writeSetFull
  | injectedFault
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contract writes it. -/
def ObjectError.name : ObjectError → String
  | .invalidConfiguration => "InvalidConfiguration"
  | .insufficientMemory => "InsufficientMemory"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .quotaExceeded => "QuotaExceeded"
  | .poolExhausted => "PoolExhausted"
  | .invalidState => "InvalidState"
  | .writeSetFull => "WriteSetFull"
  | .injectedFault => "InjectedFault"

/-! ## References, owners and classes -/

/-- `objects::ObjectRef`: a pool number, a 32-bit slot number and a 64-bit
generation (`Terms`, Reference). Any three values form one: the entries are
total on every representable reference. -/
structure ObjectRef where
  pool : UInt64
  slot : UInt32
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `objects::Owner`: the kernel domain, or the reference of a process
(`Terms`, Owner). -/
inductive Owner where
  | kernel
  | process (r : ObjectRef)
  deriving DecidableEq, Repr, Inhabited

/-- The allocation class: ordinary, or control, which takes the reserved
tail of a pool first and which no limit bounds (`Terms`, Allocation class). -/
inductive AllocClass where
  | ordinary
  | control
  deriving DecidableEq, Repr, Inhabited

/-- The largest generation, $2^{64} - 1$: a release at it retires the slot
(`Identities and generations`). -/
def GENERATION_MAX : Nat := 2 ^ 64 - 1

/-! ## Quota items -/

/-- The seven quota items, in the order of the item table of
`Metadata quotas`. -/
inductive Item where
  | childProcesses
  | endpoints
  | notifications
  | capabilitySlots
  | committedPages
  | loadedPages
  | pageTables
  deriving DecidableEq, Repr, Inhabited

/-- The seven items in the order of the table. -/
def Item.all : List Item :=
  [.childProcesses, .endpoints, .notifications, .capabilitySlots, .committedPages,
    .loadedPages, .pageTables]

/-- The five items whose limits a creator splits to its child and that
return to it when the child is reaped (`Metadata quotas`, Splitting limits):
child processes, endpoints, notifications, committed VM pages and private
pages of loaded images. `split` and `merge` take only these, so the other
two items cannot be split. -/
inductive SplitItem where
  | childProcesses
  | endpoints
  | notifications
  | committedPages
  | loadedPages
  deriving DecidableEq, Repr, Inhabited

/-- The quota item of a split item. -/
def SplitItem.item : SplitItem → Item
  | .childProcesses => .childProcesses
  | .endpoints => .endpoints
  | .notifications => .notifications
  | .committedPages => .committedPages
  | .loadedPages => .loadedPages

/-- The five split items in the order of the table. -/
def SplitItem.all : List SplitItem :=
  [.childProcesses, .endpoints, .notifications, .committedPages, .loadedPages]

/-- A limit for each of the five split items: the root's starting limits
that `root_limits` gives and `start_root` writes, and the shares of a
creation (`Metadata quotas`, The root). -/
structure Limits where
  childProcesses : UInt64
  endpoints : UInt64
  notifications : UInt64
  committedPages : UInt64
  loadedPages : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The limit of a split item. -/
def Limits.get (l : Limits) : SplitItem → UInt64
  | .childProcesses => l.childProcesses
  | .endpoints => l.endpoints
  | .notifications => l.notifications
  | .committedPages => l.committedPages
  | .loadedPages => l.loadedPages

/-- The limits of 0 for every split item. -/
def Limits.zero : Limits := ⟨0, 0, 0, 0, 0⟩

/-- A value for each of the seven items. -/
structure PerItem (α : Type) where
  childProcesses : α
  endpoints : α
  notifications : α
  capabilitySlots : α
  committedPages : α
  loadedPages : α
  pageTables : α
  deriving DecidableEq, Repr

/-- The value of an item. -/
def PerItem.get (v : PerItem α) : Item → α
  | .childProcesses => v.childProcesses
  | .endpoints => v.endpoints
  | .notifications => v.notifications
  | .capabilitySlots => v.capabilitySlots
  | .committedPages => v.committedPages
  | .loadedPages => v.loadedPages
  | .pageTables => v.pageTables

/-- The values with the value of item `i` replaced by `a`. -/
def PerItem.set (v : PerItem α) (i : Item) (a : α) : PerItem α :=
  match i with
  | .childProcesses => { v with childProcesses := a }
  | .endpoints => { v with endpoints := a }
  | .notifications => { v with notifications := a }
  | .capabilitySlots => { v with capabilitySlots := a }
  | .committedPages => { v with committedPages := a }
  | .loadedPages => { v with loadedPages := a }
  | .pageTables => { v with pageTables := a }

/-- The same value for every item. -/
def PerItem.const (a : α) : PerItem α := ⟨a, a, a, a, a, a, a⟩

instance [Inhabited α] : Inhabited (PerItem α) := ⟨PerItem.const default⟩

/-! ## Bounds -/

/-- $W$ = 64, `objects::WRITE_SET_CAPACITY`: the items that a write-set
buffer holds (`Write-set transactions`, Capacity of the buffer). -/
def W : Nat := 64

/-- The largest `capability_slots` of check 2, 65,536: the slots that the
16-bit slot number of a handle names (`Capacity record`, Checks). -/
def MAX_CAPABILITY_SLOTS : Nat := 65536

/-- The largest `vm_regions` of check 2: the rows that a region number of the
VM component names, its `MAX_REGIONS`, 256. The value is that of the VM
contract; this specification imports no other component. -/
def MAX_REGIONS : Nat := 256

/-! ## Owner identities -/

/-- The owner identities of the eight allocations of the storage carved at
boot, in the order of their table (`Storage carved at boot`):
`OWNER_PROCESSES`, `OWNER_THREADS`, `OWNER_ENDPOINTS`,
`OWNER_NOTIFICATIONS`, `OWNER_DEVICE_GRANTS`, `OWNER_CAPABILITY_TABLES`,
`OWNER_REGION_TABLES` and `OWNER_WRITE_SETS`. They are constants of the
module; the specification takes them as a parameter. -/
structure OwnerIds where
  processes : UInt64
  threads : UInt64
  endpoints : UInt64
  notifications : UInt64
  deviceGrants : UInt64
  capabilityTables : UInt64
  regionTables : UInt64
  writeSets : UInt64
  deriving DecidableEq, Repr

/-- The eight identities in the order of the table. -/
def OwnerIds.list (o : OwnerIds) : List UInt64 :=
  [o.processes, o.threads, o.endpoints, o.notifications, o.deviceGrants, o.capabilityTables,
    o.regionTables, o.writeSets]

/-- The premise of the constants: each identity is nonzero and the eight
differ from each other. That they also differ from the owner identity of
every other holder of the page ownership table is a rule of the other
holders' contracts, which this specification does not see. -/
def OwnerIds.Valid (o : OwnerIds) : Prop :=
  (∀ x ∈ o.list, x ≠ 0) ∧ o.list.Nodup

instance (o : OwnerIds) : Decidable o.Valid :=
  inferInstanceAs (Decidable ((∀ x ∈ o.list, x ≠ 0) ∧ o.list.Nodup))

end Krepi.Spec.Objects
