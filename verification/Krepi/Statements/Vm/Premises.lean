module

public import Krepi.Statements.Vm.WriteSets

/-!
# VM: the premises of the entries

The premises that the refinement statements take beside the relation of the state
(`Krepi.Statements.Vm.Representation`) and the invariants of the specification. A
statement lists the premises that it takes one by one; this page says what each is
for, where it comes from and which entries take it.

**The invariants.** `Pool::new`, `Pool::free`, `Regions::new` and `check_config` are
related to functions that take no state, and their statements take no invariant. Every
other statement takes `State.Holds` as it stands, since its eleven invariants are proved
to hold before the boot of the root and to be kept together. No entry reads a byte of a
frame, so none needs `State.FreeFramesZero`, which comes with the others.

**The arguments of the composer.** The VM head, the rows, the table set, its `base` and
its `bits` are those of the process of the reference: each relation is stated for the
process slot of the reference, and it is for the composer to lend the values of that
slot. The rows, the metadata and the table set are storage that the boot carves, of the
length that the relations say.

- `CapGiven`, of `commit`: the cap is that of the `Config` of the state, which the kernel
  root holds and the dispatch passes by value.
- `TablesGiven`, of the four operations that read the tables: their process runs, so its
  tables have not been reset, and the table set stands for its space. It asks nothing when
  the reference does not resolve or a plan is in flight. The operation then refuses before
  it reads a table, and that refusal is a part of the statement: so an operation that comes
  after the execution of a plan and before its acknowledgement is covered.
- `TablesExecuted`, of `acknowledge`: the plan in flight has been executed, once, and no
  other entry has written the tables since it was given. It asks nothing without a plan in
  flight, which the entry refuses before it reads a table, nor for a process whose tables
  have been reset: a step of a revocation reads none.
- `MetadataRoom`, of `Pool::new`: the storage has the words of every frame and of every
  process slot.
- `StagedBefore`, of `revoke_step`: what the composer has staged before.

No theorem gives these yet: they are rules of the dispatch, of the creation and the
destruction of a process, of the boot and of the architecture crate, which executes the
plans. `take`, `reserve` and `revoke_step` take no premise on the process itself, such as
`State.Loading` or `State.Reset`: neither the code nor the specification reads what those
say.

**The buffer.** The five operations and `acknowledge` take an empty buffer, as
`WriteSetRepr` with `WriteSet.empty`: the dispatch stages nothing before either, and the
lifecycle component nothing before an `acknowledge`. An item that were there would be
written back with those of the entry, and the object table would differ from that of the
specification. `revoke_step` takes the buffer of any write set, since the lifecycle
component stages its next step of the destruction before the call that completes the
revocation. -/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef W WriteSet)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements.Vm.Objects (tableOf WriteSetRepr)
open Krepi.Statements.Vm.PageTables (lowerOf)

namespace Krepi.Statements.Vm

/-- The storage `metadata` has room for the four words of each of `pages` frames and the
two of each of `processes` process slots. -/
def MetadataRoom (pages : U32) (metadata : Slice U32) (processes : U32) : Prop :=
  4 * pages.val + 2 * processes.val ≤ metadata.val.length

/-- The cap that a commit takes is that of the `Config` of the state. -/
def CapGiven (cap : U32) (s : State) : Prop := cap.val = s.config.vmPageCap.toNat

/-- When the reference resolves and no plan of its process is in flight, the table set of
the code stands for the space of the process. -/
def TablesGiven (t : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (s : State)
    (process : ObjectRef) : Prop :=
  s.resolve process = .ok process.slot.toNat →
    (s.spaceAt process.slot.toNat).head.cursor = none →
      Represents (lowerOf t) (word64 base) (byte bits) s process.slot.toNat

/-- When the reference resolves, the tables of its process have not been reset and a plan
is in flight, the table set of the code stands for the space of the process after the
execution of that plan. -/
def TablesExecuted (t : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (s : State)
    (process : ObjectRef) : Prop :=
  s.Running process → (s.spaceAt process.slot.toNat).head.cursor ≠ none →
    TablesConfirmed t base bits s process.slot.toNat

/-- The buffer `ws` holds the write set `B` of the composer: the buffer is well-formed and
its copies fit the object table `t`, as its own write-back asks, it does not hold the VM
head of process slot `i`, and it has room for one item more. -/
def StagedBefore (ws : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable) (i : Nat) :
    Prop :=
  WriteSetRepr ws B ∧ B.WellFormed (tableOf t) ∧ B.Fits (tableOf t) ∧ itemKey i 0 ∉ B.keys ∧
    B.entries.length < W

end Krepi.Statements.Vm
