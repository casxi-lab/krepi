module

public import Krepi.SpecProperties.Vm.Invariants

/-!
# VM: the order of errors

For each of the eight entries that take the reference of a process, one table of its checks in their
order, each row a condition under which the check fails, stated on the state and the arguments, and
the error that it gives; what `check_config` refuses and what it gives; and the property
`ErrorsAsListed`, that an entry gives an error exactly when it is that of the first row whose
condition holds (`docs/domains/memory/vm/contract.md`, `Errors`, with the lists of checks of
`VM window and regions`, `Commit`, `Decommit`, `Protection and W^X`, `Two-phase release`,
`Revocation at process destruction` and `Configuration and the page pool`). So an entry succeeds
exactly when no row holds.

The rows are written from the contract, with its numbers, and use none of the checks of the
specification of this component. An address is a number of bytes: the window is
`[0x4040000000, 0x4080000000)`, 262,144 pages of 4096 bytes in 512 slots of 2 MiB.

A row holds whatever the rows before it are, so a condition that reads a region or a page is stated
for arguments that an earlier row refuses as well; no such value matters. An armed fault-injection
point of a test build is the last row of an operation, since it refuses exactly the calls that would
succeed with a write set (`Check and execute`); an `mprotect` of pages that all have the kind asked
for has none and succeeds, armed or not. The other entries have no such point.
-/

@[expose] public section

namespace Krepi.SpecProperties.Vm

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.PageTables (Kind)

/-! ## The rows -/

/-- The error of the first row of a table whose condition holds, none when none does. -/
def firstBroken (table : List (Bool × Error)) : Option Error := (table.find? (·.1)).map (·.2)

/-- The error that a call gives, none for one that succeeds. -/
def errorOf {α : Type} : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e

/-- The rows of the reference of a process: one of another pool than the process pool; and one whose
slot number the pool does not have, or whose slot is not allocated or has another generation. -/
def referenceRows (s : State) (process : ObjectRef) : List (Bool × Error) :=
  let t := s.kernel.table
  [(process.pool.toNat != t.numberNat .process, .wrongPool),
    (!(t.slot? .process process.slot.toNat).any fun slot =>
      slot.owner?.isSome && slot.generation == process.generation, .staleReference)]

/-- Whether an address lies in a region: from its start on, below the end of its pages. -/
def covers (r : Region) (address : Nat) : Bool :=
  r.start ≤ address && address < r.start + 4096 * r.pages

/-- Whether a page starts within the range of `pages` pages from `address`. -/
def inRange (address pages page : Nat) : Bool :=
  address ≤ 4096 * page && 4096 * page < address + 4096 * pages

/-- The rows of the form of a range of a commit, a decommit or an `mprotect`. -/
def rangeRows (address pages : UInt64) : List (Bool × Error) :=
  [(address.toNat % 4096 != 0, .alignment), (pages.toNat = 0 ∨ 512 < pages.toNat, .length),
    (address.toNat < 0x4040000000 ∨ 0x4080000000 < address.toNat + 4096 * pages.toNat, .window)]

/-- The rows of the region of a range: none holds the address; and it ends before the range does. -/
def regionRows (x : Space) (address pages : UInt64) : List (Bool × Error) :=
  [(!x.head.regions.any (covers · address.toNat), .noRegion),
    (x.head.regions.any fun r => covers r address.toNat &&
      r.start + 4096 * r.pages < address.toNat + 4096 * pages.toNat, .regionBounds)]

/-- The rows of the state of the region of an address: its release is pending; and a plan is in
flight in the VM head. -/
def stateRows (x : Space) (address : UInt64) : List (Bool × Error) :=
  [(x.head.regions.any fun r => covers r address.toNat && r.phase != .live, .pending),
    (x.head.cursor != none, .invalidState)]

/-- The row of a page of a range that is not mapped, for the at most 512 pages of a range whose form
is right. -/
def notCommittedRow (x : Space) (address pages : UInt64) : Bool × Error :=
  ((List.range 512).any fun k => k < pages.toNat &&
    !x.leaves.any fun l => 4096 * l.page == address.toNat + 4096 * k, .notCommitted)

/-- The 2 MiB slots of the window that a range meets, the slot `k` being that from
`0x4040000000` + 2 MiB $\cdot$ `k` on. -/
def rangeSlots (address pages : Nat) : List Nat :=
  (List.range 512).filter fun k => address < 0x4040000000 + 0x200000 * (k + 1) &&
    0x4040000000 + 0x200000 * k < address + 4096 * pages

/-- The kind of leaf of the protection 1, read, or 3, read and write. -/
def kindAsked (protection : UInt64) : Kind :=
  if protection = 3 then .userReadWrite else .userReadOnly

/-! ## The tables -/

/-- `Pool::take` (`Configuration and the page pool`). -/
def takeTable (s : State) (process : ObjectRef) : List (Bool × Error) :=
  referenceRows s process ++ [(s.pool.stack == [], .outOfPages)]

/-- `reserve` (`VM window and regions`, Checks of a reserve). -/
def reserveTable (s : State) (process : ObjectRef) (address pages : UInt64) :
    List (Bool × Error) :=
  let x := s.spaceAt process.slot.toNat
  let a := address.toNat
  let n := pages.toNat
  let overlaps (start : Nat) := x.head.regions.any fun r =>
    start < r.start + 4096 * r.pages && r.start < start + 4096 * n
  [(a % 4096 != 0, .alignment), (n == 0, .length),
    (if a = 0 then 262144 < n else a < 0x4040000000 ∨ 0x4080000000 < a + 4096 * n, .window)] ++
    referenceRows s process ++
    [(x.head.cursor != none, .invalidState), (a != 0 && overlaps a, .overlap),
      (a == 0 && (List.range 262144).all fun k =>
        262144 < k + n || overlaps (0x4040000000 + 4096 * k), .windowFull),
      (s.kernel.table.caps.record.vmRegions.toNat ≤ x.head.regions.length, .regionTableFull)]

/-- `commit` (`Commit`, Checks; `Tables and extents`, The count). -/
def commitTable (s : State) (process : ObjectRef) (address pages : UInt64) :
    List (Bool × Error) :=
  let x := s.spaceAt process.slot.toNat
  let quota := (s.recordAt process.slot.toNat).get .committedPages
  let tables := ((rangeSlots address.toNat pages.toNat).filter (!x.head.slots.contains ·)).length +
    if x.head.slots = [] then 1 else 0
  rangeRows address pages ++ referenceRows s process ++ regionRows x address pages ++
    stateRows x address ++
    [(x.leaves.any (inRange address.toNat pages.toNat ·.page), .alreadyCommitted),
      (quota.limit.toNat < quota.ordinary.toNat + pages.toNat, .quotaExceeded),
      (s.config.vmPageCap.toNat < quota.ordinary.toNat + pages.toNat, .commitLimit),
      (32 < x.tables + tables, .outOfTables), (s.pool.stack.length < pages.toNat, .outOfPages)]

/-- `decommit` (`Decommit`, Checks). -/
def decommitTable (s : State) (process : ObjectRef) (address pages : UInt64) :
    List (Bool × Error) :=
  let x := s.spaceAt process.slot.toNat
  rangeRows address pages ++ referenceRows s process ++ regionRows x address pages ++
    stateRows x address ++ [notCommittedRow x address pages]

/-- `mprotect` (`Protection and W^X`, Checks). -/
def mprotectTable (s : State) (process : ObjectRef) (address pages protection : UInt64) :
    List (Bool × Error) :=
  let x := s.spaceAt process.slot.toNat
  rangeRows address pages ++
    [(decide (8 ≤ protection.toNat ∨ protection.toNat % 2 = 0), .protection)] ++
    referenceRows s process ++
    regionRows x address pages ++ [(protection.toNat / 4 % 2 == 1, .executeDenied)] ++
    stateRows x address ++ [notCommittedRow x address pages]

/-- Whether a page of the range has another kind than that asked for, so that an `mprotect` has a
write set. -/
def changesKind (s : State) (process : ObjectRef) (address pages protection : UInt64) : Bool :=
  (s.spaceAt process.slot.toNat).leaves.any fun l =>
    inRange address.toNat pages.toNat l.page && l.kind != kindAsked protection

/-- `release` (`Two-phase release`, Checks). -/
def releaseTable (s : State) (process : ObjectRef) (address : UInt64) : List (Bool × Error) :=
  let x := s.spaceAt process.slot.toNat
  [(address.toNat % 4096 != 0, .alignment),
    (address.toNat < 0x4040000000 ∨ 0x4080000000 ≤ address.toNat, .window)] ++
    referenceRows s process ++
    [(!x.head.regions.any (·.start == address.toNat), .noRegion),
      (x.head.cursor != none, .invalidState)]

/-! ## The VM part of a capacity record -/

/-- The unsigned 32-bit field, little-endian, at an offset of a record. -/
def fieldAt (record : List UInt8) (offset : Nat) : Nat :=
  let byte (i : Nat) := (record.getD (offset + i) 0).toNat
  byte 0 + 0x100 * byte 1 + 0x10000 * byte 2 + 0x1000000 * byte 3

/-- What `check_config` refuses (`Configuration and the page pool`, Checks): a record shorter than
64 bytes; a `root_vm_pages`, `vm_page_cap` or `pool_pages` of 0, or a `pool_pages` above 4,194,304;
and a `vm_reserved` other than 0. -/
def configRefused (record : List UInt8) : Bool :=
  record.length < 64 || fieldAt record 48 == 0 || fieldAt record 52 == 0 ||
    fieldAt record 56 == 0 || 4194304 < fieldAt record 56 || fieldAt record 60 != 0

/-- Whether a `Config` is that of a record for `processes` process slots: its three values; the
pages of the pool; and as those of its metadata the least number of pages that holds 16 bytes for
each frame and 8 for each process slot. -/
def configOf (record : List UInt8) (processes : UInt32) (c : Config) : Bool :=
  let bytes := 16 * fieldAt record 56 + 8 * processes.toNat
  c.rootVmPages.toNat == fieldAt record 48 && c.vmPageCap.toNat == fieldAt record 52 &&
    c.poolPages.toNat == fieldAt record 56 && c.poolAllocation == fieldAt record 56 &&
    bytes ≤ 4096 * c.metadataAllocation && 4096 * c.metadataAllocation < bytes + 4096

/-! ## The property -/

/-- **The first check that fails decides** (`Errors`, Order; `Check and execute`). On every state
that keeps the invariants, for any reference of a process and any arguments:

- `Pool::take` and each operation give the error of the first row of their table whose condition
  holds, and none when no row holds; an armed fault-injection point of an operation is a row after
  the others, for an `mprotect` only when a page of its range has another kind than the one asked
  for;
- an `mprotect` that no row refuses and that changes the kind of no page gives its result at once
  and leaves the state as it was, armed or not;
- `acknowledge` refuses, beside a reference that does not resolve, exactly a VM head without a plan
  in flight, and `revoke_step` exactly one with a plan in flight.

And for every record and count of process slots, `check_config` refuses what `configRefused` states,
with its one error, and gives the `Config` of every other record.
Feature: `krepi.kernel.private-memory`. -/
def ErrorsAsListed : Prop :=
  (∀ s : State, s.Holds → ∀ process : ObjectRef,
    errorOf (s.take process) = firstBroken (takeTable s process) ∧
    (∀ (address pages : UInt64) (armed : Bool),
      errorOf (s.reserve process address pages armed) =
        firstBroken (reserveTable s process address pages ++ [(armed, .injectedFault)])) ∧
    (∀ (address pages : UInt64) (armed : Bool),
      errorOf (s.commit process address pages armed) =
        firstBroken (commitTable s process address pages ++ [(armed, .injectedFault)])) ∧
    (∀ (address pages : UInt64) (armed : Bool),
      errorOf (s.decommit process address pages armed) =
        firstBroken (decommitTable s process address pages ++ [(armed, .injectedFault)])) ∧
    (∀ (address pages protection : UInt64) (armed : Bool),
      errorOf (s.mprotect process address pages protection armed) =
        firstBroken (mprotectTable s process address pages protection ++
          [(armed && changesKind s process address pages protection, .injectedFault)])) ∧
    (∀ (address pages protection : UInt64) (armed : Bool),
      firstBroken (mprotectTable s process address pages protection) = none →
        changesKind s process address pages protection = false →
          s.mprotect process address pages protection armed = .ok (s, .done)) ∧
    (∀ (address : UInt64) (armed : Bool),
      errorOf (s.release process address armed) =
        firstBroken (releaseTable s process address ++ [(armed, .injectedFault)])) ∧
    errorOf (s.acknowledge process) = firstBroken (referenceRows s process ++
      [((s.spaceAt process.slot.toNat).head.cursor == none, .invalidState)]) ∧
    errorOf (s.revokeStep process) = firstBroken (referenceRows s process ++
      [((s.spaceAt process.slot.toNat).head.cursor != none, .invalidState)])) ∧
    ∀ (record : List UInt8) (processes : UInt32),
      if configRefused record then checkConfig record processes = .error .invalidConfiguration
      else ∃ c, checkConfig record processes = .ok c ∧ configOf record processes c = true

end Krepi.SpecProperties.Vm
