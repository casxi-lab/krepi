module

public import Krepi.Spec.Creation.FirstCaps
public import Krepi.SpecProperties.Capabilities.Invariants

/-!
# Creation: the invariants of the first capabilities

The invariants of the layer in which a creation fills the entries of its first
capabilities (`Krepi.Spec.Creation.FirstCaps`), and the statements that the
state after `ObjectTable::new` and `Tables::new` establishes them and that each
transition preserves them
(`docs/domains/objects-capabilities/creation/contract.md`, `Quotas and
admission`, Conservation, and `Capabilities of new objects`):

- `FirstCapsHold`: the structural and the functional invariants of the composed
  layer of the capabilities component. The four transactions install their
  entries through the entries of that component, so the derivation links, the
  paths, the counts and the attenuation hold of the entries that they fill.
- `SlotsExact`: the ordinary usage of the capability slots of each live process
  is the number of the filled entries of its table. The composed layer of the
  capabilities component states an inequality, since its creations charge
  capability slots without filling an entry.
- `SlotLimits`: the limit of the capability slots of each live process is the
  size of its table.
- `OrdinaryOnly`: nothing is charged to the control usage of endpoints, of
  notifications or of capability slots.

The first is established and preserved by the statements of the capabilities
component for the transitions that this layer takes from it. The other three
have one use each on the layer above: with `SlotLimits`, `SlotsExact` makes the
charge of an entry that is installed into a free slot of a table succeed, so a
creation whose checks passed does not fail in its write set
(`FirstCaps.ReachableChargeCovered`); with `OrdinaryOnly` it makes the usage of
a process whose table is empty 0, which its reap returns
(`FirstCaps.ReachableEmptyCountsNone`).

Every invariant quantifies over the process slots of a state, so it is
decidable in the specification. A statement of preservation takes every
invariant of the layer as its premise, and no reachability. The statements are
propositions that theorems below `Krepi.Proofs.Creation` prove. The definitions
of the invariants extend the namespace of the specification of the layer.
-/

@[expose] public section

namespace Krepi.Spec.Creation.FirstCaps

open Krepi.Spec.Objects (Item QuotaRecord)
open Krepi.Spec.Capabilities (Composed)

/-! ## The invariants -/

/-- **The composed layer of the capabilities component** (`Capabilities of new
objects`, Installation and Counts). The state is well-formed for that layer and
its functional invariants hold: links, paths, attenuation, references, counts
and marks. -/
abbrev FirstCapsHold (c : Composed) : Prop := c.WellFormed ∧ c.Holds

/-- Whether the ordinary usage of capability slots of process slot `p` is exact:
for an allocated slot, the filled entries of its table; for a slot that is free
or retired, 0, and its table holds no filled entry. -/
def slotsExactAt (c : Composed) (p : Nat) : Bool :=
  match c.kernel.table.slot? .process p with
  | some sl =>
    (sl.record.get .capabilitySlots).ordinary.toNat == c.state.filledIn p &&
      (sl.owner?.isSome || c.state.filledIn p == 0)
  | none => c.state.filledIn p == 0

/-- **A capability slot is charged where an entry is filled** (`Quotas and
admission`, Items of each creation). For each process slot, the ordinary usage
of capability slots is the number of the filled entries of its table; both are
0 for a slot that no process occupies. -/
abbrev SlotsExact (c : Composed) : Prop := ∀ p < c.tables.length, slotsExactAt c p = true

/-- Whether the limit of capability slots of process slot `p` is `capability_slots`
of the capacity record, the size of its table, when a process occupies the
slot. -/
def slotLimitAt (c : Composed) (p : Nat) : Bool :=
  match c.kernel.table.slot? .process p with
  | some sl =>
    sl.owner?.isNone || (sl.record.get .capabilitySlots).limit.toNat == c.state.slots
  | none => true

/-- **The limit of capability slots is the size of the table** (`Quotas and
admission`, Order in the write set). For each process, its limit of capability
slots is `capability_slots` of the capacity record: the occupation sets it, and
no split, merge or start of the root changes it. -/
abbrev SlotLimits (c : Composed) : Prop := ∀ p < c.tables.length, slotLimitAt c p = true

/-- Whether a quota record has the control usage 0 in the three items that every
creation of this component charges in the ordinary class. -/
def ordinaryOnly (r : QuotaRecord) : Bool :=
  [Item.endpoints, .notifications, .capabilitySlots].all fun i => (r.get i).control == 0

/-- **No control usage of the simple objects** (`Quotas and admission`, Order in
the write set). The control usage of endpoints, of notifications and of
capability slots is 0 in the record of the kernel domain and in the record of
each process: every charge of a creation is ordinary, except that of the pair of
the root, which is of child processes. -/
abbrev OrdinaryOnly (c : Composed) : Prop :=
  ordinaryOnly c.kernel.table.kernel = true ∧
    ∀ sl ∈ c.kernel.table.pools.process.slots, sl.owner?.isSome = true →
      ordinaryOnly sl.record = true

/-- The four invariants of the layer together. -/
abbrev Holds (c : Composed) : Prop :=
  FirstCapsHold c ∧ SlotsExact c ∧ SlotLimits c ∧ OrdinaryOnly c

end Krepi.Spec.Creation.FirstCaps

namespace Krepi.SpecProperties.Creation.FirstCaps

open Krepi.Spec
open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Capabilities (Composed Entry)
open Krepi.Spec.Objects (AllocClass Capacities Item ObjectRef ObjectTable QuotaRecord Slot Storage)

/-! ## Establishment

The state after `ObjectTable::new` and `Tables::new`: no process, every entry
empty and every record of a process zero. -/

/-- The state after `ObjectTable::new` and `Tables::new` establishes the invariants of the
composed layer of the capabilities component.
Feature: `krepi.kernel.creation`. -/
def InitFirstCapsHold : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Capabilities.Tables.new caps n = .ok tables → FirstCapsHold (Composed.init t tables)

/-- The state after `ObjectTable::new` and `Tables::new` has the usage of capability slots of each
process equal to the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def InitSlotsExact : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Capabilities.Tables.new caps n = .ok tables → SlotsExact (Composed.init t tables)

/-- The state after `ObjectTable::new` and `Tables::new` has the limit of capability slots of each
process equal to the size of its table.
Feature: `krepi.kernel.creation`. -/
def InitSlotLimits : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Capabilities.Tables.new caps n = .ok tables → SlotLimits (Composed.init t tables)

/-- The state after `ObjectTable::new` and `Tables::new` has the control usage of endpoints,
notifications and capability slots 0.
Feature: `krepi.kernel.creation`. -/
def InitOrdinaryOnly : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Capabilities.Tables.new caps n = .ok tables → OrdinaryOnly (Composed.init t tables)

/-! ## Preservation by the four transactions

Each transaction, on a state where every invariant of the layer holds, keeps
each of them. -/

/-- The transaction of the boot of the root keeps the invariants of the composed layer of the
capabilities component.
Feature: `krepi.kernel.creation`. -/
def BootRootFirstCapsHold : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .bootRoot c c' → FirstCapsHold c'

/-- The transaction of the boot of the root keeps the usage of capability slots of each process
equal to the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def BootRootSlotsExact : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .bootRoot c c' → SlotsExact c'

/-- The transaction of the boot of the root keeps the limit of capability slots of each process
equal to the size of its table.
Feature: `krepi.kernel.creation`. -/
def BootRootSlotLimits : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .bootRoot c c' → SlotLimits c'

/-- The transaction of the boot of the root keeps the control usage of endpoints, notifications
and capability slots 0.
Feature: `krepi.kernel.creation`. -/
def BootRootOrdinaryOnly : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .bootRoot c c' → OrdinaryOnly c'

/-- The transaction of `create_endpoint` keeps the invariants of the composed layer of the
capabilities component.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointFirstCapsHold : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createEndpoint c c' → FirstCapsHold c'

/-- The transaction of `create_endpoint` keeps the usage of capability slots of each process equal
to the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointSlotsExact : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createEndpoint c c' → SlotsExact c'

/-- The transaction of `create_endpoint` keeps the limit of capability slots of each process equal
to the size of its table.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointSlotLimits : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createEndpoint c c' → SlotLimits c'

/-- The transaction of `create_endpoint` keeps the control usage of endpoints, notifications and
capability slots 0.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointOrdinaryOnly : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createEndpoint c c' → OrdinaryOnly c'

/-- The transaction of `create_notification` keeps the invariants of the composed layer of the
capabilities component.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationFirstCapsHold : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createNotification c c' → FirstCapsHold c'

/-- The transaction of `create_notification` keeps the usage of capability slots of each process
equal to the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationSlotsExact : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createNotification c c' → SlotsExact c'

/-- The transaction of `create_notification` keeps the limit of capability slots of each process
equal to the size of its table.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationSlotLimits : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createNotification c c' → SlotLimits c'

/-- The transaction of `create_notification` keeps the control usage of endpoints, notifications
and capability slots 0.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationOrdinaryOnly : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .createNotification c c' → OrdinaryOnly c'

/-- The transaction of `spawn_commit` keeps the invariants of the composed layer of the
capabilities component.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitFirstCapsHold : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .spawnCommit c c' → FirstCapsHold c'

/-- The transaction of `spawn_commit` keeps the usage of capability slots of each process equal to
the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitSlotsExact : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .spawnCommit c c' → SlotsExact c'

/-- The transaction of `spawn_commit` keeps the limit of capability slots of each process equal to
the size of its table.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitSlotLimits : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .spawnCommit c c' → SlotLimits c'

/-- The transaction of `spawn_commit` keeps the control usage of endpoints, notifications and
capability slots 0.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitOrdinaryOnly : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .spawnCommit c c' → OrdinaryOnly c'

/-! ## Preservation by the other transitions

The transactions of the nine write entries of the capabilities component, the
release of an object without a holder, the reap of a process whose table holds
no filled entry, and the steps of the counted items other than the capability
slots. -/

/-- Every other transition of the composed layer of the capabilities component keeps the
invariants of the composed layer of the capabilities component.
Feature: `krepi.kernel.creation`. -/
def OtherFirstCapsHold : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .other c c' → FirstCapsHold c'

/-- Every other transition of the composed layer of the capabilities component keeps the usage of
capability slots of each process equal to the filled entries of its table.
Feature: `krepi.kernel.creation`. -/
def OtherSlotsExact : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .other c c' → SlotsExact c'

/-- Every other transition of the composed layer of the capabilities component keeps the limit of
capability slots of each process equal to the size of its table.
Feature: `krepi.kernel.creation`. -/
def OtherSlotLimits : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .other c c' → SlotLimits c'

/-- Every other transition of the composed layer of the capabilities component keeps the control
usage of endpoints, notifications and capability slots 0.
Feature: `krepi.kernel.creation`. -/
def OtherOrdinaryOnly : Prop :=
  ∀ c c' : Composed, Holds c → StepBy .other c c' → OrdinaryOnly c'

/-! ## Reachable states

The invariants on every state that the layer reaches, with no premise but
reachability, and the two facts about the usage of capability slots that the
layer above and the reap of a process use. -/

/-- **The invariants on every reachable state.**
Feature: `krepi.kernel.creation`. -/
def ReachableHolds : Prop := ∀ c : Composed, Reachable c → Holds c

/-- **The charge of an installation succeeds.** On every reachable state, for a
live process and a slot of its table that holds no capability and has not
retired, the ordinary charge of one capability slot to the record of the process
does not fail: a table has as many entries as its process has capability slots
to use.
Feature: `krepi.kernel.creation`. -/
def ReachableChargeCovered : Prop :=
  ∀ (c : Composed) (p : ObjectRef) (sl : Slot) (i : Nat), Reachable c →
    c.kernel.table.resolve p .process = .ok sl → i < c.state.slots →
      c.state.checkTarget p i = .ok () →
        ∃ r : QuotaRecord, sl.record.charge .capabilitySlots 1 AllocClass.ordinary = .ok r

/-- **An empty table counts nothing.** On every reachable state, a process whose
table holds no filled entry uses no capability slot, in either class, so its
reap returns none that is still in use.
Feature: `krepi.kernel.creation`. -/
def ReachableEmptyCountsNone : Prop :=
  ∀ (c : Composed) (p : ObjectRef) (sl : Slot), Reachable c →
    c.kernel.table.resolve p .process = .ok sl → c.state.filledIn p.slot.toNat = 0 →
      (sl.record.get Item.capabilitySlots).ordinary = 0 ∧
        (sl.record.get Item.capabilitySlots).control = 0

end Krepi.SpecProperties.Creation.FirstCaps
