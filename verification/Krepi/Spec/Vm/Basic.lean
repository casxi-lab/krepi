module

public import Krepi.Spec.Objects.Kernel
public import Krepi.Spec.PageTables.Descriptor

/-!
# VM: the window, the protections, the errors and the plans

The values that every part of the specification of the `vm` component shares, as its
contract (`docs/domains/memory/vm/contract.md`) states them:

- the constants (`Entry points`; `Work bounds`) and the VM window (`VM window and
  regions`);
- the protection of an `mprotect`, a mask, and the kind of leaf that it asks for
  (`Protection and W^X`);
- the errors of the error table (`Errors`): the 19 of its rows that the entries of this
  component check, among them `QuotaExceeded` of the objects component and `OutOfTables`
  of the page-tables component, and `WrongPool` and `StaleReference`, which the resolution
  of the reference of a process gives; and `InjectedFault` of a fault-injection point of a
  test build (`Check and execute`);
- the place of each error in the order of errors of the security model
  (`docs/security.md`, `Internal choices`), and for each entry that takes the reference of
  a process its errors in the order of its checks;
- the plans and the steps that the entries give (`Terms`, Plan and Step).

A virtual address is a number of bytes and a page of the lower region is named by its
number, the address divided by 4096. A frame of the page pool is named by its number in
the pool, from 0; only an entry that takes or gives a frame has its physical address
(`Krepi.Spec.Vm.Pool`).

Machine widths are explicit where a value crosses an entry: an address, a count of pages,
a protection and a physical address are `UInt64`. Inside a definition arithmetic is on
`Nat`, which does not wrap, so the end of a range that wraps 64 bits lies outside the
window.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (ObjectError)
open Krepi.Spec.PageTables (ENTRIES Kind PAGE_SIZE)

/-! ## Constants -/

/-- `vm::VM_START`: the start of the VM window, that of the second 1 GiB slot of the EL0
window. -/
def VM_START : Nat := 0x40_4000_0000

/-- `vm::VM_END`: the end of the VM window, exclusive. -/
def VM_END : Nat := 0x40_8000_0000

/-- `vm::MAX_REGIONS`: the largest `vm_regions` of a capacity record. The objects
component, whose check of the record it bounds, holds the value as a constant of its own,
`Krepi.Spec.Objects.MAX_REGIONS`. -/
def MAX_REGIONS : Nat := 256

/-- `vm::MAX_CALL_PAGES`: the pages of a commit, a decommit or an `mprotect` at most. -/
def MAX_CALL_PAGES : Nat := 512

/-- `vm::RELEASE_BATCH`: the pages that a step of a release examines, and the frames that
a step of a revocation returns, at most. -/
def RELEASE_BATCH : Nat := 64

/-- `vm::MAX_POOL_PAGES`: the frames of the page pool at most, the pages that the page
ownership table manages at most. -/
def MAX_POOL_PAGES : Nat := 4194304

/-- `address_space::TABLES_PER_SPACE`: the tables of the segment of the table pool that
serves one process (`Tables and extents`, Tables). -/
def TABLES_PER_SPACE : Nat := 32

/-! ## Pages and the window -/

/-- The virtual address of a page. -/
def addressOf (page : Nat) : Nat := PAGE_SIZE * page

/-- The page that holds a virtual address. -/
def pageOf (address : Nat) : Nat := address / PAGE_SIZE

/-- The 2 MiB slot of its 1 GiB slot in which a page lies, 0 to 511: the index of the page
at level 2. The VM window is one 1 GiB slot, so for its pages this is the slot of the
window that the VM head records. -/
def slotOf (page : Nat) : Nat := page / ENTRIES % ENTRIES

/-- A range of virtual addresses in which the regions of a process lie. The rules on a
window take it as an argument, and the entries pass `WINDOW`. -/
structure Window where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The VM window of every process (`Terms`, VM window). -/
def WINDOW : Window := ⟨VM_START, VM_END⟩

/-- Whether an address lies in the window. -/
def Window.contains (w : Window) (address : Nat) : Bool :=
  w.start ≤ address && address < w.stop

/-- Whether the range of `pages` pages from `address` lies in the window, which is
computed exactly, so that a range that wraps 64 bits does not. The pages that fit into the
window are those of a range from its start. -/
def Window.holds (w : Window) (address pages : Nat) : Bool :=
  w.start ≤ address && address + PAGE_SIZE * pages ≤ w.stop

/-! ## Protections -/

/-- Whether a protection has its form: no bit above bit 2, and bit 0, read, set. -/
def protectionValid (protection : UInt64) : Bool :=
  protection.toNat < 8 && protection.toNat % 2 == 1

/-- Whether a protection sets bit 2, execute. -/
def protectionExecutes (protection : UInt64) : Bool := protection.toNat / 4 % 2 == 1

/-- The kind of leaf of a protection without the execute bit: with bit 1, write,
`UserReadWrite`, and without it `UserReadOnly`. -/
def protectionKind (protection : UInt64) : Kind :=
  if protection.toNat / 2 % 2 = 1 then .userReadWrite else .userReadOnly

/-! ## Errors -/

/-- The errors of the entries: the 19 of the error table of `Errors` that a check of this
component gives, in its order; the two that the resolution of the reference of a process
gives; and `injectedFault`, of a fault-injection point of a test build. -/
inductive Error where
  | invalidConfiguration
  | alignment
  | length
  | window
  | protection
  | noRegion
  | regionBounds
  | executeDenied
  | overlap
  | windowFull
  | pending
  | alreadyCommitted
  | notCommitted
  /-- `QuotaExceeded` of the objects component. -/
  | quotaExceeded
  | commitLimit
  /-- `OutOfTables` of the page-tables component. -/
  | outOfTables
  | regionTableFull
  | outOfPages
  | invalidState
  /-- `WrongPool` of the objects component: a reference of another pool than the process
  pool. -/
  | wrongPool
  /-- `StaleReference` of the objects component: a reference whose slot number the pool
  does not have, or whose slot is not allocated or has another generation. -/
  | staleReference
  | injectedFault
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def Error.name : Error → String
  | .invalidConfiguration => "InvalidConfiguration"
  | .alignment => "Alignment"
  | .length => "Length"
  | .window => "Window"
  | .protection => "Protection"
  | .noRegion => "NoRegion"
  | .regionBounds => "RegionBounds"
  | .executeDenied => "ExecuteDenied"
  | .overlap => "Overlap"
  | .windowFull => "WindowFull"
  | .pending => "Pending"
  | .alreadyCommitted => "AlreadyCommitted"
  | .notCommitted => "NotCommitted"
  | .quotaExceeded => "QuotaExceeded"
  | .commitLimit => "CommitLimit"
  | .outOfTables => "OutOfTables"
  | .regionTableFull => "RegionTableFull"
  | .outOfPages => "OutOfPages"
  | .invalidState => "InvalidState"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .injectedFault => "InjectedFault"

/-- The place of an error in the order of errors of the security model, as the last column
of the error table gives it: 2 the form of the register arguments, 3 handle resolution, 4
rights, 6 object state, 7 the caller's quota, 8 shared capacity. The operation number, 1,
is a check of the dispatch, and no entry of this component reads a user buffer, 5.
`InvalidConfiguration` stops the boot before any call and takes 0; a fault comes after
every place. At one place the order is that of `EntryPoint.errors`. -/
def Error.place : Error → Nat
  | .invalidConfiguration => 0
  | .alignment | .length | .window | .protection => 2
  | .wrongPool | .staleReference | .noRegion | .regionBounds => 3
  | .executeDenied => 4
  | .pending | .invalidState | .overlap | .windowFull | .alreadyCommitted | .notCommitted => 6
  | .quotaExceeded | .commitLimit | .outOfTables | .regionTableFull => 7
  | .outOfPages => 8
  | .injectedFault => 9

/-- An error of an entry of the objects component as the entries return it: those of the
error table as themselves. The others do not reach an entry of this component: a
resolution, a charge and a credit of one record give none of them but `WriteSetFull`,
which a write set of at most 5 items never meets (`Check and execute`). They read as
`InvalidState`, the error of the calls that no composer makes. -/
def Error.ofObject : ObjectError → Error
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | .quotaExceeded => .quotaExceeded
  | .injectedFault => .injectedFault
  | .invalidState | .invalidConfiguration | .insufficientMemory | .poolExhausted
  | .writeSetFull => .invalidState

/-! ## The entries that take the reference of a process -/

/-- The entries that write the state after the boot: the five operations, which take the
reference of the process of the calling thread; and `Pool::take`, `acknowledge` and
`revoke_step`, which take that of the process whose committed chain or VM head they
use. -/
inductive EntryPoint where
  | take
  | reserve
  | commit
  | decommit
  | mprotect
  | release
  | acknowledge
  | revokeStep
  deriving DecidableEq, Repr, Inhabited

/-- The eight entries. -/
def EntryPoint.all : List EntryPoint :=
  [.take, .reserve, .commit, .decommit, .mprotect, .release, .acknowledge, .revokeStep]

/-- The errors that an entry gives, in the order of its checks: the first check that fails
decides (`Errors`, Order). An operation resolves its reference after the form of its
arguments, and the three others before any other check. The pool of the reference comes
before its slot, and `Overlap` and `WindowFull` belong to the two cases of the address of
a `reserve`. An armed fault-injection point of an operation follows the last of them, and
the three others have none. -/
def EntryPoint.errors : EntryPoint → List Error
  | .take => [.wrongPool, .staleReference, .outOfPages]
  | .reserve =>
    [.alignment, .length, .window, .wrongPool, .staleReference, .invalidState, .overlap,
      .windowFull, .regionTableFull]
  | .commit =>
    [.alignment, .length, .window, .wrongPool, .staleReference, .noRegion, .regionBounds,
      .pending, .invalidState, .alreadyCommitted, .quotaExceeded, .commitLimit, .outOfTables,
      .outOfPages]
  | .decommit =>
    [.alignment, .length, .window, .wrongPool, .staleReference, .noRegion, .regionBounds,
      .pending, .invalidState, .notCommitted]
  | .mprotect =>
    [.alignment, .length, .window, .protection, .wrongPool, .staleReference, .noRegion,
      .regionBounds, .executeDenied, .pending, .invalidState, .notCommitted]
  | .release =>
    [.alignment, .window, .wrongPool, .staleReference, .noRegion, .invalidState]
  | .acknowledge | .revokeStep => [.wrongPool, .staleReference, .invalidState]

/-! ## Plans and steps -/

/-- A plan that an entry of this component gives (`Terms`, Plan), as what it changes: the
write plan of `Tables::map_page` for the page at the virtual address `address`, a frame
and a kind; the write plan of `Tables::unmap_page` for the page at `address`; and the
frame plan `Zero` of a frame. The descriptors of a write plan, its steps and its barriers
are those of the page-tables component. `Copy`, the other form of a frame plan, is given
by the creation component alone. -/
inductive Plan where
  | map (address frame : Nat) (kind : Kind)
  | unmap (address : Nat)
  | zero (frame : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `vm::Step` (`Terms`, Step): what a commit, a decommit, an `mprotect`, a release,
`acknowledge` and `revoke_step` give: a plan to execute; `Again`, the end of a step of a
long operation, whose progress is stored and which has no result yet; or the result of the
operation, which carries no value. -/
inductive Step where
  | plan (p : Plan)
  | again
  | done
  deriving DecidableEq, Repr, Inhabited

end Krepi.Spec.Vm
