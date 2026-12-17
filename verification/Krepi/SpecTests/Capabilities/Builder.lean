module

public import Krepi.Spec.Capabilities.Composed

/-!
# Capabilities: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors
of the `capabilities` component, built as the contract's `Legacy test vectors`
section writes them (`docs/domains/objects-capabilities/capabilities/contract.md`,
Notation and Fixtures). A fixture is a table of the objects component by the
fields of its capacity record that a case sets, the other capacities 1 and the
other reserves 0, at the first pool number 1, with a table pool of 32 pages
and one CPU; the capability tables that `Tables::new` builds for it; the
root's process and thread, a control allocation of the kernel domain in the
reserved tails; and the processes A, B, C and D with their threads, ordinary
allocations of the kernel domain in process and thread slots 0 to 3, as far
as the pools hold them. Each process of a fixture has the limits of endpoints
and notifications of the capacities of their pools, as the shares of the root
would give it, so that it can own the objects that a case creates.

The steps of a test that are not entries of this component are writes of the
objects component on its table: `create`, an endpoint or a notification
owned by a process and charged to its item, as the creation component makes
one; `releaseObject`, the release of the slot of an object, which clears its
count, as the component of the object makes it; `pair`, a process and its
thread of the kernel domain; and `setGeneration`, the generation of a slot of
a capability table, which a test sets. A chain, a send, a revocation and a
teardown are entries in sequence: `chain`, copies each of the one before,
as deep as a case needs; `send`, a reservation and its commit; `revokeAll`,
the calls of `revoke` until completion; and `teardownAll`, the steps of
`teardown_step` from progress 0 to completion. `runAll` builds states of the
composed layer by its transitions.
-/

@[expose] public section

namespace Krepi.SpecTests.Capabilities

open Krepi.Spec.Objects Krepi.Spec.Capabilities

/-! ## Records and tables -/

/-- The record of the notation: every capacity 1 and every reserve 0. -/
def DEFAULT : Record := ⟨1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

/-- The record with the field of the contract's name `name` set to `v`, or
none for another name. -/
def withField (r : Record) (name : String) (v : UInt32) : Option Record :=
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

/-- The capacities of a record in the tests: a table pool of 32 pages and one
CPU. -/
def capsOf (r : Record) : Capacities := ⟨r, 32, 1⟩

/-- The storage that the boot carves for a record. -/
def storageOf (r : Record) : Storage :=
  ⟨r.processes.toNat, r.threads.toNat, r.endpoints.toNat, r.notifications.toNat,
    r.deviceGrants.toNat⟩

/-- The 48 bytes of the object part of a record, its fields little-endian in
their order. -/
def recordBytes (r : Record) : List UInt8 :=
  [r.processes, r.threads, r.endpoints, r.notifications, r.deviceGrants, r.capabilitySlots,
    r.vmRegions, r.reservedProcesses, r.reservedThreads, r.reservedEndpoints,
    r.reservedNotifications, r.reservedDeviceGrants].flatMap fun (f : UInt32) =>
    [f.toUInt8, (f >>> 8).toUInt8, (f >>> 16).toUInt8, (f >>> 24).toUInt8]

/-- `validate_capacities` of the objects component on the bytes of a record,
with $2^{64} - 1$ free pages, the table pool of the tests, one CPU and no
pages for other holders, and the sizes of slots of 256, 256, 128, 64 and 64
bytes, capability entries of 32, region rows of 64, buffers of 2,048 and
pages of 4,096. -/
def validate (r : Record) : Except ObjectError Capacities :=
  validateCapacities ⟨256, 256, 128, 64, 64, 32, 64, 2048, 4096⟩ (recordBytes r)
    18446744073709551615 32 1 0

/-! ## Writes of the objects component -/

/-- The state with slot `i` of pool `p` occupied for `o`, as `occupy` leaves
it, and the reference of the new object; none when the slot is not free. -/
def occupy (s : State) (p : Pool) (i : Nat) (o : Owner) : Option (State × ObjectRef) := do
  let t := s.objects
  let (sl, c, r) ← (t.occupyCopy p i o (← t.slot? p i) (t.counts p)).toOption
  pure ({ s with objects := (t.setSlot p i sl).setCounts p c }, r)

/-- The state with the object `r` released, as `release` leaves its slot, and
its count cleared with its other fields; none when `release` refuses. -/
def releaseObject (s : State) (r : ObjectRef) : Option State := do
  let t := s.objects
  let p ← t.poolOf? r.pool
  let (sl, c) ← (ObjectTable.releaseCopy p r (← t.slot? p r.slot.toNat) (t.counts p)).toOption
  pure ({ s with objects := (t.setSlot p r.slot.toNat sl).setCounts p c }.setCount p r.slot.toNat 0)

/-- The state with the record of process slot `i` changed by `f`. -/
def changeRecord (s : State) (i : Nat) (f : QuotaRecord → QuotaRecord) : State :=
  match s.objects.slot? .process i with
  | some sl => { s with objects := s.objects.setSlot .process i { sl with record := f sl.record } }
  | none => s

/-- A process and its thread of the kernel domain in the lowest free slots of
the class, the process with the limits of endpoints and notifications of
their capacities; the state and the two references. -/
def pair (s : State) (cls : AllocClass) : Option (State × ObjectRef × ObjectRef) := do
  let t := s.objects
  let pi ← (t.choose (t.number .process) cls).toOption
  let ti ← (t.choose (t.number .thread) cls).toOption
  let (s1, pr) ← occupy s .process pi.toNat .kernel
  let (s2, tr) ← occupy s1 .thread ti.toNat .kernel
  let lim (q : Pool) : ItemQuota := ⟨UInt64.ofNat (t.capacity q), 0, 0⟩
  pure (changeRecord s2 pi.toNat fun r =>
    (r.set .endpoints (lim .endpoint)).set .notifications (lim .notification), pr, tr)

/-- An endpoint or a notification owned by the process `x`, in the lowest free
ordinary slot of its pool, charged to the item of `x`; the state and its
reference. -/
def create (s : State) (x : ObjectRef) (k : SimpleKind) : Option (State × ObjectRef) := do
  let i ← (s.objects.choose (s.objects.number k.pool) .ordinary).toOption
  let (s1, r) ← occupy s k.pool i.toNat (.process x)
  let s2 ← (s1.withRecord x.slot.toNat (·.charge k.item 1 .ordinary)).toOption
  pure (s2, r)

/-- The state with slot `i` of the table of `x` empty at the generation `g`
for `x`, as a test sets it. -/
def setGeneration (s : State) (x : ObjectRef) (i : Nat) (g : UInt64) : State :=
  s.setEntry x.slot.toNat i (.cleared .empty g x.generation)

/-- The fixture of a record: the tables of `Tables::new`, the root's pair and
A, B, C and D; none when `ObjectTable::new` or the root's pair refuses. -/
def fixture (r : Record) : Option State := do
  let c := capsOf r
  let t ← (ObjectTable.new c 1 (storageOf r)).toOption
  let tabs ← (Tables.new c (r.processes.toNat * r.capabilitySlots.toNat)).toOption
  let (s, _) ← pair (State.init t tabs) .control
  pure ((List.range 4).foldl (fun s _ => ((pair s .ordinary).map (·.1)).getD s) s)

/-- The process of a fixture in process slot `i`, at generation 1: A, B, C
and D are 0 to 3. -/
def procRef (i : Nat) : ObjectRef := ⟨1, UInt32.ofNat i, 1⟩

/-! ## Entries in sequence -/

/-- A send of `h` from `x` to slot `slot` of the table of `y` with `rights`:
a reservation in the mode `m` and its commit; the receiver's handle. -/
def send (s : State) (x : ObjectRef) (h rights : UInt64) (m : TransferMode) (y : ObjectRef)
    (slot : UInt64) : Except CapabilityError (State × UInt64) := do
  let (s1, r) ← s.reserve x h rights m y slot
  s1.commit r

/-- A chain of `n` copies in the table of `x`: from the capability of slot
`i`, each a copy of the one before into the next slot, so that the copy in
slot `i + n` has a path of `n` references more than the capability of slot
`i`. -/
def chain (s : State) (x : ObjectRef) (i : Nat) : Nat → Except CapabilityError State
  | 0 => .ok s
  | n + 1 => do
    let (s', _) ← s.copy x (Handle.make i (s.view x i).generation.toNat) (UInt64.ofNat (i + 1))
    chain s' x (i + 1) n

/-- The calls of `revoke` of `h` by `x` until one reports completion, at most
`n`; the last result. -/
def revokeAll (s : State) (x : ObjectRef) (h : UInt64) :
    Nat → Except CapabilityError (State × RevokeResult)
  | 0 => .ok (s, .again)
  | n + 1 => do
    let (s', v) ← s.revoke x h
    if v == .complete then pure (s', v) else revokeAll s' x h n

/-- The steps of the teardown of the table of `x` from the progress `next`
until completion, at most `n`; the last result. -/
def teardownFrom (s : State) (x : ObjectRef) (next : UInt64) :
    Nat → Except CapabilityError (State × TeardownResult)
  | 0 => .ok (s, .next next)
  | n + 1 => do
    match ← s.teardownStep x next with
    | (s', .complete) => pure (s', .complete)
    | (s', .next m) => teardownFrom s' x m n

/-- The bound of the calls of a revocation or a teardown: every entry of every
table and two more for each slot. -/
def fuel (s : State) : Nat := s.tables.length * s.slots + 2 * s.slots + 2

/-- The teardown of the table of `x`, from progress 0. -/
def teardownAll (s : State) (x : ObjectRef) : Except CapabilityError (State × TeardownResult) :=
  teardownFrom s x 0 (fuel s)

/-- The usage of capability slots of the record of `x`, ordinary and control
together. -/
def usage (s : State) (x : ObjectRef) : Option Nat :=
  (s.record? x.slot.toNat).map fun r => (r.get .capabilitySlots).used

/-! ## The composed layer -/

/-- The state of the composed layer after a list of transitions, each from the
state that the ones before it left; a transition that fails or is not enabled
leaves the state. -/
def runAll (c : Composed) (as : List Krepi.Spec.Capabilities.Action) : Composed :=
  as.foldl ComposedWitnesses.after c

end Krepi.SpecTests.Capabilities
