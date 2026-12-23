module

public import Krepi.Statements.Capabilities.Representation

/-!
# Capabilities: refinement of the building of the tables and of the reads

The statements of lines 86, 87 and 96 of the entry table of the contract
(`docs/domains/objects-capabilities/capabilities/contract.md`): `Tables::new`,
which the boot calls once, and the two read entries, `Tables::lookup` and
`Tables::count`. For every input of its machine widths each function returns,
and its result agrees with that of its function of
`Krepi.Spec.Capabilities` through the representation of
`Krepi.Statements.Capabilities.Representation`, the same error with the same
priority included.

`Tables::new` takes no premise: its one check, of the size of its storage, is
in the code. It writes the storage alone, before the object table exists, so
its statement gives the relations for every object table that the boot wiring
may then form on that storage: one of the same capacities, which holds the
storage as it left it and whose counts of capabilities are all 0. On such a
table, with an empty buffer, the tables stand for the starting state of the
specification, `State.init`. That `ObjectTable::new` takes the storage as it
is and writes every count 0 belongs to the objects component.

`lookup` and `count` read the object table alone, as the last write-back left
it, so they take the relation `Stored` and no premise on a buffer or on the
changed counts, and no invariant of the state.

The theorems below `Krepi.Proofs.Capabilities.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice)
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Capabilities.Objects (refOf kindOf capsOf tableOf)

namespace Krepi.Statements.Capabilities

/-- `Tables::new(capacities, entries)`: tables without a changed count and a
storage that stand for the tables of `Tables.new` and the starting state, on
every object table of these capacities that holds the storage and counts of 0;
or its error with the storage unchanged.
Feature: `krepi.kernel.capabilities`. -/
def TablesNew : Prop :=
  Usize64 →
  ∀ (c : objects.Capacities) (entries : Slice objects.CapabilityEntry),
    capabilities.Tables.new c entries ⦃ r entries' =>
      Agrees (fun T tables =>
          ∀ t : objects.ObjectTable, t.capacities = c → t.capability_tables = entries' →
            (∀ q i, storedCount t q i = 0) →
            Stored T t (State.init (tableOf t) tables) ∧
              ∀ ws : objects.WriteSet, ws.len.val = 0 →
                StateRepr T t ws .empty (State.init (tableOf t) tables))
          errorOf r (Tables.new (capsOf c) entries.val.length) ∧
        (∀ x, r = .Err x → entries' = entries) ⦄

/-- `Tables::lookup(table, caller, handle, kind, rights)`: the entry, the object
and the badge of `State.lookup`, or its error.
Feature: `krepi.kernel.capabilities`. -/
def TablesLookup : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (s : State) (caller : objects.ObjectRef)
    (handle : capabilities.Handle) (k : objects.ObjectKind) (rights : capabilities.Rights),
    Stored T t s →
    capabilities.Tables.lookup T t caller handle k rights ⦃ r =>
      Agrees (foundOf · = ·) errorOf r
        (s.lookup (refOf caller) (word64 handle) (kindOf k) (byte rights)) ⦄

/-- `Tables::count(table, reference)`: the count of `State.count`, or its error.
Feature: `krepi.kernel.capabilities`. -/
def TablesCount : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (s : State)
    (reference : objects.ObjectRef),
    Stored T t s →
    capabilities.Tables.count T t reference ⦃ r =>
      Agrees (·.val = ·) errorOf r (s.count (refOf reference)) ⦄

end Krepi.Statements.Capabilities
