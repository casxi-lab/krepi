module

public import Krepi.Spec.Objects.Kernel

/-!
# Objects: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors
of the `objects` component, built as the contract's `Legacy test vectors`
section writes them (`docs/domains/objects-capabilities/objects/contract.md`,
Notation): a table by the fields of its capacity record that a case sets, the
other capacities 1 and the other reserves 0, and by the number of its first
pool, 1 unless the case says otherwise; with a table pool of 32 pages and one
CPU, which no vector reads.

The vectors call `occupy` and `release` without `charge` and `credit`
(Owners and charges): `pair` and `releasePair` are the creation and the
release of a process and its thread that their tests make, one write set
each, through `choose`, `stage`, `occupy` or `release`, and `commit`, for the
owner that the test passes. The writes of a test that are not entries,
generations and capacities that a test sets, are `setGeneration`,
`setGenerations`, `setFree` and `setCapacity`. `validate` runs
`validate_capacities` on the 48 bytes of a record with $2^{64} - 1$ free
pages and no pages for other holders, so that check 5 passes on every record
of the vectors.

The tests of the composed layer build its reachable states from the state
after `ObjectTable::new` by its transitions: `after`, `runAll` and
`statesOf`.
-/

@[expose] public section

namespace Krepi.SpecTests.Objects

open Krepi.Spec.Objects

/-! ## Records and tables -/

/-- The record of the notation: every capacity 1 and every reserve 0. -/
def DEFAULT : Record := ⟨1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

/-- The record with the field of the contract's name `name` set to `v`, or
none for another name. -/
def Record.setField (r : Record) (name : String) (v : UInt32) : Option Record :=
  match name with
  | "processes" => some { r with processes := v }
  | "threads" => some { r with threads := v }
  | "endpoints" => some { r with endpoints := v }
  | "notifications" => some { r with notifications := v }
  | "device_grants" => some { r with deviceGrants := v }
  | "capability_slots" => some { r with capabilitySlots := v }
  | "vm_regions" => some { r with vmRegions := v }
  | "reserved_processes" => some { r with reservedProcesses := v }
  | "reserved_threads" => some { r with reservedThreads := v }
  | "reserved_endpoints" => some { r with reservedEndpoints := v }
  | "reserved_notifications" => some { r with reservedNotifications := v }
  | "reserved_device_grants" => some { r with reservedDeviceGrants := v }
  | _ => none

/-- The pages of the table pool of one address space in the tests. -/
def TABLE_POOL : UInt64 := 32

/-- The capacities of a record in the tests: a table pool of 32 pages and one
CPU. -/
def capsOf (r : Record) : Capacities := ⟨r, TABLE_POOL, 1⟩

/-- The storage that the boot carves for a record. -/
def storageOf (r : Record) : Storage :=
  ⟨r.processes.toNat, r.threads.toNat, r.endpoints.toNat, r.notifications.toNat, r.deviceGrants.toNat⟩

/-- `ObjectTable::new` of the capacities of a record with its storage. -/
def tableOf (r : Record) (first : UInt64 := 1) : Except ObjectError ObjectTable :=
  ObjectTable.new (capsOf r) first (storageOf r)

/-- The 48 bytes of the object part of a record, its fields little-endian in
their order. -/
def recordBytes (r : Record) : List UInt8 :=
  [r.processes, r.threads, r.endpoints, r.notifications, r.deviceGrants, r.capabilitySlots,
    r.vmRegions, r.reservedProcesses, r.reservedThreads, r.reservedEndpoints,
    r.reservedNotifications, r.reservedDeviceGrants].flatMap fun (f : UInt32) =>
    [f.toUInt8, (f >>> 8).toUInt8, (f >>> 16).toUInt8, (f >>> 24).toUInt8]

/-- The sizes of the tests, in bytes: slots of 256, 256, 128, 64 and 64,
capability entries of 32, region rows of 64, buffers of 2,048 and pages of
4,096. -/
def SIZES : Sizes := ⟨256, 256, 128, 64, 64, 32, 64, 2048, 4096⟩

/-- `validate_capacities` of the bytes of a record with $2^{64} - 1$ free
pages, the table pool of the tests, one CPU and no pages for other holders.
-/
def validate (r : Record) : Except ObjectError Capacities :=
  validateCapacities SIZES (recordBytes r) 18446744073709551615 TABLE_POOL 1 0

/-! ## The calls of the tests -/

/-- The creation of a process and its thread that a test makes, for the owner
`owner` in the class `cls`: `choose` of a process slot and of a thread slot,
`stage` of both slots and the counts of their pools, `occupy` of both and
`commit`, at an armed fault-injection point when `armed`; the table, the
audit counters and the two references. -/
def pair (t : ObjectTable) (a : Audit) (cls : AllocClass) (owner : Owner) (armed : Bool) :
    Except ObjectError (ObjectTable × Audit × ObjectRef × ObjectRef) := do
  let pi ← t.choose (t.number .process) cls
  let ti ← t.choose (t.number .thread) cls
  let ws ← WriteSet.empty.stageAll t
    [.slot .process pi.toNat, .counts .process, .slot .thread ti.toNat, .counts .thread]
  let (ws, pr) ← t.occupy ws (t.number .process) pi owner
  let (ws, tr) ← t.occupy ws (t.number .thread) ti owner
  let (t', a') ← ws.commit t a armed
  pure (t', a', pr, tr)

/-- The release of a process and its thread that a test makes: `stage` of
both slots and the counts of their pools, `release` of both references and
`commit`. -/
def releasePair (t : ObjectTable) (a : Audit) (pr tr : ObjectRef) :
    Except ObjectError (ObjectTable × Audit) := do
  let ws ← WriteSet.empty.stageAll t
    [.slot .process pr.slot.toNat, .counts .process, .slot .thread tr.slot.toNat, .counts .thread]
  let ws ← t.release ws pr .process
  let ws ← t.release ws tr .thread
  ws.commit t a false

/-! ## The writes of the tests -/

/-- The table with slot `i` of pool `p` at generation `g`, as a test sets it. -/
def setGeneration (t : ObjectTable) (p : Pool) (i : Nat) (g : UInt64) : ObjectTable :=
  match t.slot? p i with
  | some s => t.setSlot p i { s with generation := g }
  | none => t

/-- The table with every slot of the five carved pools at generation `g`. -/
def setGenerations (t : ObjectTable) (g : UInt64) : ObjectTable :=
  [Pool.process, .thread, .endpoint, .notification, .deviceGrant].foldl (fun t p =>
    let q := t.pools.get p
    { t with pools := t.pools.set p ⟨q.slots.map fun s => { s with generation := g }, q.counts⟩ }) t

/-- The table with slot `i` of pool `p` made free, its generation kept, as a
test damages it; the counts are not changed. -/
def setFree (t : ObjectTable) (p : Pool) (i : Nat) : ObjectTable :=
  match t.slot? p i with
  | some s => t.setSlot p i { s with state := .free }
  | none => t

/-- The table with the capacity of a carved pool set to `n` without
`ObjectTable::new`, its slots cut to `n` and its counts `n` free, as a test
builds a pool of another capacity; the device directory has no field. -/
def setCapacity (t : ObjectTable) (p : Pool) (n : UInt32) : ObjectTable :=
  let r := t.caps.record
  let r' : Record :=
    match p with
    | .process => { r with processes := n }
    | .thread => { r with threads := n }
    | .endpoint => { r with endpoints := n }
    | .notification => { r with notifications := n }
    | .deviceGrant => { r with deviceGrants := n }
    | .deviceDirectory => r
  let q := t.pools.get p
  let c : Capacities := ⟨r', t.caps.tablePool, t.caps.cpus⟩
  { t with caps := c, pools := t.pools.set p ⟨q.slots.take n.toNat, ⟨n.toNat, 0, 0⟩⟩ }

/-! ## The composed layer -/

/-- The state after a transition that succeeds, or the state before it. -/
def after (s : Kernel) (a : Action) : Kernel :=
  match s.apply a with
  | some (.ok s') => s'
  | _ => s

/-- The state after a list of transitions, each from the state that the ones
before it left. -/
def runAll (s : Kernel) (as : List Action) : Kernel := as.foldl after s

/-- The states after each prefix of a list of transitions, the first state
included. -/
def statesOf (s : Kernel) : List Action → List Kernel
  | [] => [s]
  | a :: as => s :: statesOf (after s a) as

/-- The state after `ObjectTable::new` of a record, or the state of the
default table when it refuses. -/
def initOf (r : Record) (first : UInt64 := 1) : Kernel :=
  match tableOf r first with
  | .ok t => Kernel.init t
  | .error _ => default

end Krepi.SpecTests.Objects
