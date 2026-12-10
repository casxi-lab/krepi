module

public import Krepi.Statements.Objects.Representation

/-!
# Objects: refinement of the capacity record

One statement for each function of line 93 of the entry table of the
contract (`docs/domains/objects-capabilities/objects/contract.md`),
`validate_capacities`, `Capacities::allocations` and
`Capacities::root_limits`: for every input of its machine widths, under the
premises that its arguments need, the function returns, and its result
agrees with that of its function of `Krepi.Spec.Objects` through the
representation of `Krepi.Statements.Objects.Representation`, the same error
with the same priority included. None of the three writes. The sizes and the
owner identities that the specification takes as parameters are the
constants of the module. `allocations` takes capacities that
`validate_capacities` gave (`Validated`), a premise of the proof path, on
which the pages of each allocation fit 64 bits; `validate_capacities` checks
its record itself, and `root_limits` gives its limits for any capacities.
The statement of `allocations` also says that the eight owner identities
that its allocations carry are nonzero and differ from each other
(`OwnerIds.Valid`), as the contract requires of them (`Storage carved at
boot`).
The theorems below `Krepi.Proofs.Objects.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U64)
open KrepiGen.Objects
open Krepi.Spec.Objects

namespace Krepi.Statements.Objects

/-- `objects::validate_capacities(bytes, free, table_pool, cpus, others)`: the
capacities that `validateCapacities` gives for the bytes of the record, or
its error.
Feature: `krepi.kernel.object-table`. -/
def ValidateCapacities : Prop :=
  Usize64 →
  ∀ (bytes : Slice U8) (free tablePool cpus others : U64),
    objects.validate_capacities bytes free tablePool cpus others ⦃ r =>
      Agrees (fun c C => capsOf c = C) errorOf r
        (validateCapacities sizes (bytes.val.map byte) (word64 free) (word64 tablePool)
          (word64 cpus) (word64 others)) ⦄

/-- `Capacities::allocations()`: the eight allocations of
`Capacities.allocations`, in their order, each with its pages and its owner
identity, of capacities that `validate_capacities` gave; the eight owner
identities, constants of the module, are nonzero and differ from each other.
Feature: `krepi.kernel.object-table`. -/
def CapacitiesAllocations : Prop :=
  Usize64 →
  ownerIds.Valid ∧ ∀ c : objects.Capacities, Validated c →
    objects.capacities.Capacities.allocations c ⦃ a =>
      a.val.map allocationOf = (capsOf c).allocations sizes ownerIds ⦄

/-- `Capacities::root_limits(committed, loaded)`: the root's starting limits
of `Capacities.rootLimits`.
Feature: `krepi.kernel.object-table`. -/
def CapacitiesRootLimits : Prop :=
  Usize64 →
  ∀ (c : objects.Capacities) (committed loaded : U64),
    objects.capacities.Capacities.root_limits c committed loaded ⦃ l =>
      limitsOf l = (capsOf c).rootLimits (word64 committed) (word64 loaded) ⦄

end Krepi.Statements.Objects
