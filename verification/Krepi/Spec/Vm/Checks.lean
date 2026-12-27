module

public import Krepi.Spec.Vm.State

/-!
# VM: the checks of the operations

The checks that `reserve`, `commit`, `decommit`, `mprotect` and `release` make before
their first write (`docs/domains/memory/vm/contract.md`, `VM window and regions`,
`Commit`, `Decommit`, `Protection and W^X`, `Two-phase release` and `Tables and extents`),
one definition for each rule, by the group of the order of errors that it belongs to: the
form of the arguments, the region that the address names, the state of the region, of the
VM head and of the pages, the quota of the caller, and the free frames.

A check reads the state and the arguments, gives the error of the rule that a call breaks
or what the later rules need of it, and changes nothing. The operations of
`Krepi.Spec.Vm.Operations` make them in the order of `Krepi.Spec.Vm.EntryPoint.errors`;
the resolution of the reference of the process, between the form and the region, is
`Krepi.Spec.Vm.State.resolve`.

The checks of a range take the window as an argument, and the operations pass `WINDOW`.
Addresses, counts of pages and usages are compared as sums on `Nat`, so that neither a
range that wraps 64 bits nor a usage above its limit, which the state admits, passes by a
subtraction that stops at 0.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.PageTables (PAGE_SIZE)

/-! ## The form of the arguments -/

/-- `Alignment`: the address is a multiple of 4096. -/
def checkAlignment (address : UInt64) : Except Error Unit :=
  if address.toNat % PAGE_SIZE = 0 then .ok () else .error .alignment

/-- The form of the range of a `reserve`: the address (`Alignment`); at least one page
(`Length`); and the range in the window or, with the address 0, at most the pages of the
window, those of a range from its start (`Window`). -/
def checkPlacement (w : Window) (address pages : UInt64) : Except Error Unit := do
  checkAlignment address
  if pages.toNat < 1 then throw .length
  if !w.holds (if address = 0 then w.start else address.toNat) pages.toNat then throw .window

/-- The form of the range of a commit, a decommit or an `mprotect`: the address
(`Alignment`); at least one and at most `MAX_CALL_PAGES` pages (`Length`); and the range
in the window (`Window`). -/
def checkRange (w : Window) (address pages : UInt64) : Except Error Unit := do
  checkAlignment address
  if pages.toNat < 1 ∨ MAX_CALL_PAGES < pages.toNat then throw .length
  if !w.holds address.toNat pages.toNat then throw .window

/-- The form of a protection (`Protection`). -/
def checkProtection (protection : UInt64) : Except Error Unit :=
  if protectionValid protection then .ok () else .error .protection

/-- The form of the address of a release: `Alignment`, and an address in the window
(`Window`). -/
def checkStart (w : Window) (address : UInt64) : Except Error Unit := do
  checkAlignment address
  if !w.contains address.toNat then throw .window

/-! ## The region -/

/-- The region of a range: that in which its first page lies (`NoRegion`), when the range
ends at or before the end of that region (`RegionBounds`). -/
def Regions.checkRegion (h : Regions) (address pages : UInt64) : Except Error Region :=
  match h.regionAt address.toNat with
  | none => .error .noRegion
  | some r =>
    if address.toNat + PAGE_SIZE * pages.toNat ≤ r.stop then .ok r else .error .regionBounds

/-- The region of a release: that which starts at the address (`NoRegion`). -/
def Regions.checkStarting (h : Regions) (address : UInt64) : Except Error Region :=
  match h.startingAt address.toNat with
  | none => .error .noRegion
  | some r => .ok r

/-! ## Rights -/

/-- `ExecuteDenied`: a protection with the execute bit, since no memory object of this
release carries the execute right. -/
def checkExecute (protection : UInt64) : Except Error Unit :=
  if protectionExecutes protection then .error .executeDenied else .ok ()

/-! ## Object state -/

/-- `Pending`: the release of the region is pending. -/
def Region.checkLive (r : Region) : Except Error Unit :=
  if r.isPending then .error .pending else .ok ()

/-- `InvalidState`: a plan is in flight in the VM head. -/
def Regions.checkIdle (h : Regions) : Except Error Unit :=
  if h.inFlight then .error .invalidState else .ok ()

/-- The numbers of the `pages` pages from a virtual address, in address order. -/
def pagesFrom (address pages : Nat) : List Nat := List.range' (pageOf address) pages

/-- `AlreadyCommitted`: a page of the range is committed. -/
def Space.checkNoneCommitted (x : Space) (address pages : UInt64) : Except Error Unit :=
  if (pagesFrom address.toNat pages.toNat).any x.committed then .error .alreadyCommitted
  else .ok ()

/-- `NotCommitted`: a page of the range is not committed. -/
def Space.checkAllCommitted (x : Space) (address pages : UInt64) : Except Error Unit :=
  if (pagesFrom address.toNat pages.toNat).all x.committed then .ok () else .error .notCommitted

/-- Whether the range of `pages` pages from `address` meets the region. -/
def Region.meets (r : Region) (address pages : Nat) : Bool :=
  address < r.stop && r.start < address + PAGE_SIZE * pages

/-- Whether the range lies outside every region, pending ones included. -/
def Regions.isFree (h : Regions) (address pages : Nat) : Bool :=
  !h.regions.any (·.meets address pages)

/-- The lowest address of the window from which `pages` pages lie in it and outside every
region. It is the start of the window or the end of a region, since from any other the
range could start one page lower; these are tried in address order. -/
def Regions.lowest (h : Regions) (w : Window) (pages : Nat) : Option Nat :=
  (w.start :: h.regions.map (·.stop)).find? fun a => w.holds a pages && h.isFree a pages

/-- The start of a new region (`VM window and regions`, Placement): the address given,
when its range meets no region (`Overlap`); with the address 0, the lowest that fits
(`WindowFull`). -/
def Regions.place (h : Regions) (w : Window) (address pages : UInt64) : Except Error Nat :=
  if address = 0 then
    match h.lowest w pages.toNat with
    | none => .error .windowFull
    | some start => .ok start
  else if h.isFree address.toNat pages.toNat then .ok address.toNat
  else .error .overlap

/-! ## The caller's quota -/

/-- `RegionTableFull`: every row of the region table of the caller is in use. -/
def State.checkRows (s : State) (h : Regions) : Except Error Unit :=
  if h.regions.length < s.rows then .ok () else .error .regionTableFull

/-- `QuotaExceeded`: `QuotaRecord::check` of the committed VM pages of process slot `i`
with `pages`. -/
def State.checkQuota (s : State) (i : Nat) (pages : UInt64) : Except Error Unit :=
  ((s.recordAt i).check .committedPages pages).mapError .ofObject

/-- `CommitLimit`: the ordinary usage of that item with `pages` exceeds `vm_page_cap`. -/
def State.checkCap (s : State) (i : Nat) (pages : UInt64) : Except Error Unit :=
  if ((s.recordAt i).get .committedPages).ordinary.toNat + pages.toNat ≤ s.config.vmPageCap.toNat
  then .ok () else .error .commitLimit

/-- The 2 MiB slots of a range that hold no level 3 table yet, each once, in address
order. -/
def Regions.newSlots (h : Regions) (address pages : Nat) : List Nat :=
  ((pagesFrom address pages).map slotOf).eraseDups.filter (!h.slots.contains ·)

/-- The tables that a commit of a range needs (`Tables and extents`, The count), counted
from the VM head alone: a level 3 table for each of its new slots and, when no slot has
one, the level 2 table of the VM window. -/
def Regions.newTables (h : Regions) (address pages : Nat) : Nat :=
  (h.newSlots address pages).length + if h.slots.isEmpty then 1 else 0

/-- `OutOfTables`: the tables in use with those that the range needs exceed the segment of
the process. -/
def Space.checkTables (x : Space) (address pages : UInt64) : Except Error Unit :=
  if x.tables + x.head.newTables address.toNat pages.toNat ≤ TABLES_PER_SPACE then .ok ()
  else .error .outOfTables

/-! ## Shared capacity -/

/-- `OutOfPages`: the pool has fewer free frames than `pages`, at least one. It gives the
top frame of the free stack, the first that the commit takes. -/
def Pool.checkFree (p : Pool) (pages : UInt64) : Except Error Nat :=
  match p.stack with
  | [] => .error .outOfPages
  | top :: _ => if pages.toNat ≤ p.free then .ok top else .error .outOfPages

end Krepi.Spec.Vm
