module

public import Krepi.Statements.Capabilities.WriteEntries
public import Krepi.Spec.Capabilities.Derive

/-!
# Capabilities: refinement of the installation, the derivation and the copy

The statements of lines 88, 89 and 92 of the entry table of the contract
(`docs/domains/objects-capabilities/capabilities/contract.md`):
`Tables::derive`, `Tables::copy` and `Tables::install`, three write entries on
the copies of a write set. On tables, an object table and a buffer that stand
for a state of the specification (`StateRepr`), each returns, and it leaves
the tables and the buffer as `Wrote` states for its function of
`Krepi.Spec.Capabilities` and its write set.

Each takes room in the buffer for its write set, a well-formed state, whose
slot numbers fit the 16 bits of an entry reference, and `State.Counted`: a
count is then at most the entries of all tables, so that one more fits 64
bits. `derive` and `copy` also take `State.EpochsMatch`. They write the new
entry before the entries that it links to, which they chose before it, so a
target slot whose entry an earlier process filled must not be one that the
source names.

The process arguments need not be live: `State.EpochsMatch` and a source that
the lookup finds give that the caller is, and `install` writes no link.

The theorems below `Krepi.Proofs.Capabilities.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Capabilities.Objects (refOf kindOf)

namespace Krepi.Statements.Capabilities

/-- `Tables::install(table, buffer, process, slot, kind, reference, rights,
record)`: the state and the handle of `State.install`, or its error with
nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesInstall : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (process : objects.ObjectRef) (slot : U64) (k : objects.ObjectKind)
    (reference : objects.ObjectRef) (rights record : U64),
    let keys := State.installKeys (refOf process) (word64 slot) (kindOf k) (refOf reference)
    StateRepr T t ws B s → Room B process.slot.val keys → s.WellFormed → s.Counted →
    capabilities.Tables.install T t ws process slot k reference rights record ⦃ r T' ws' =>
      Wrote (word64 · = ·) T t ws s process.slot.val keys
        (s.install (refOf process) (word64 slot) (kindOf k) (refOf reference) (word64 rights)
          (word64 record)) r T' ws' ⦄

/-- `Tables::derive(table, buffer, caller, source, rights, slot, badge)`: the
state and the handle of `State.derive`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesDerive : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (caller : objects.ObjectRef) (source : capabilities.Handle)
    (rights slot badge : U64),
    let keys := s.deriveKeys (refOf caller) (word64 source) (word64 slot)
    StateRepr T t ws B s → Room B caller.slot.val keys → s.WellFormed → s.Counted →
    s.EpochsMatch →
    capabilities.Tables.derive T t ws caller source rights slot badge ⦃ r T' ws' =>
      Wrote (word64 · = ·) T t ws s caller.slot.val keys
        (s.derive (refOf caller) (word64 source) (word64 rights) (word64 slot) (word64 badge))
        r T' ws' ⦄

/-- `Tables::copy(table, buffer, caller, source, slot)`: the state and the
handle of `State.copy`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesCopy : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (caller : objects.ObjectRef) (source : capabilities.Handle) (slot : U64),
    let keys := s.deriveKeys (refOf caller) (word64 source) (word64 slot)
    StateRepr T t ws B s → Room B caller.slot.val keys → s.WellFormed → s.Counted →
    s.EpochsMatch →
    capabilities.Tables.copy T t ws caller source slot ⦃ r T' ws' =>
      Wrote (word64 · = ·) T t ws s caller.slot.val keys
        (s.copy (refOf caller) (word64 source) (word64 slot)) r T' ws' ⦄

end Krepi.Statements.Capabilities
