module

public import Krepi.Statements.Vm.Premises

/-!
# VM: refinement of the page pool

The statements that relate `Pool::new`, `Pool::free`, `Pool::take` and `Pool::next` to
their functions of `Krepi.Spec.Vm`. The boot wiring calls the first, and the creation of a
process the others. The relation of a pool is `PoolRepr`, and the premises are those of
`Krepi.Statements.Vm.Premises`.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U32 U64)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Statements.Vm.Objects (refOf tableOf InPlace)

namespace Krepi.Statements.Vm

/-- `Pool::new(base, pages, metadata, processes)`: a pool that stands for that of
`Pool.new`, with every frame free, the lowest on top, and every chain empty, on storage
with room for it. The pool keeps the whole storage and gives it back when its borrow ends.
The statement does not say that the frames are in the physical addresses or that they are
zero: those are rules of the boot wiring, which the entry does not check.
Nor does it say what `PoolRepr` leaves open: the top of an empty stack, the link of its last
frame, the link of a free frame towards the top, and the words that the code never reads, one
of each frame, one of each chain and those past the last head.
Feature: `krepi.kernel.kernel-memory`. -/
def PoolNew : Prop :=
  Usize64 →
  ∀ (base : U64) (pages : U32) (metadata : Slice U32) (processes : U32),
    MetadataRoom pages metadata processes →
    vm.pool.Pool.new base pages metadata processes ⦃ pool back =>
      PoolRepr pool (.new (word64 base) pages.val processes.val) ∧
        pool.metadata.val.length = metadata.val.length ∧ ∀ q, back q = q.metadata ⦄

/-- `Pool::free()`: the number of the free frames. It reads the numbers of the pool alone.
Feature: `krepi.kernel.kernel-memory`. -/
def PoolFree : Prop :=
  Usize64 →
  ∀ (pool : vm.Pool) (p : Pool), PoolSizes pool p →
    vm.pool.Pool.free pool ⦃ n => n.val = p.free ⦄

/-- `Pool::take(process)`: the physical address of the frame that `State.take` gives, with
the pool of its state, or its error with the pool unchanged. It leaves the object table as
it is in both outcomes. The statement does not say that the frame reads 0, nor that the
process had a page charged for it: the entry checks neither.
Feature: `krepi.kernel.kernel-memory`. -/
def PoolTake : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (pool : vm.Pool) (s : State) (process : objects.ObjectRef),
    s.Holds → tableOf t = s.kernel.table → PoolRepr pool s.pool →
    vm.pool.Pool.take pool t process ⦃ r pool' poolBack t' back =>
      (t' = t ∧ InPlace t back ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.take (refOf process) with
        | .Ok address, .ok (s', frame) =>
          word64 address = frame ∧ tableOf t' = s'.kernel.table ∧ PoolRepr pool' s'.pool
        | .Err e, .error y => errorOf e = y ∧ pool' = pool
        | _, _ => False ⦄

/-- `Pool::next(frame)`: the physical address that `Pool.next` gives for any address, none
among them for one that is not that of a frame of the pool. It writes nothing.
Feature: `krepi.kernel.kernel-memory`. -/
def PoolNext : Prop :=
  Usize64 →
  ∀ (pool : vm.Pool) (s : State) (frame : U64), s.Holds → PoolRepr pool s.pool →
    vm.pool.Pool.next pool frame ⦃ o => o.map word64 = s.pool.next (word64 frame) ⦄

end Krepi.Statements.Vm
