module

public import Krepi.Spec.Objects.Tokens

/-!
# Objects: witnesses

Theorems that witness that the specification of the `objects` component is
not vacuous: for each of the 19 functions of the entry table of its contract
(`docs/domains/objects-capabilities/objects/contract.md`, `Entry points`), one
input on which it succeeds, with the value that it gives, and for each of the
20 errors that the contract gives a function, one input on which it fails with
that error. Every expected value is a literal worked out from the contract,
never computed by the specification. The transitions of the composed layer
have their own witnesses in `Krepi.Spec.Objects.KernelWitnesses`.

Each witness is proved here by `decide +kernel`, with a local instance that
decides the equality of `Except` values. Where an error has several rules,
its witness is a conjunction with one input for each rule; the inputs at the
limits of the rules are among them: a record of 47 and of 48 bytes,
capacities of 0 and 1, `capability_slots` of 65,536 and 65,537, as many
threads as processes and one fewer, a control reserve equal to its pool and
one more, check 5 met exactly and missed by one page with and without pages
for other holders, a first pool number whose five successors just fit 64
bits and one more, the largest slot number, a release at generation
$2^{64} - 1$, the 64th and the 65th key of a buffer, an ordinary allocation
from a pool whose every slot is reserved and a control allocation once its
reserved tail is full.

For each step of the error orders of `validate_capacities`, `resolve`,
`choose`, `occupy` and `release`, one more witness gives an input that breaks
a rule of that step and a later rule, and states the error of the step
(`priority...`). Every error that the contract gives a function is reached by
an input, so no branch needs a statement that it is never taken. The two
variants of the specification that reject every input or accept every input
are refuted by `notAlwaysRejecting` and `notAlwaysSucceeding`.

Three more witnesses, at the end, show that the transactions of the shared
fields under their tokens are not vacuous; they are not functions of the
entry table.

The sizes of the items of the storage are those of `SIZES`, written so that
the pages of the allocations of the witnesses are worked out by hand: a slot
of a process or a thread of 256 bytes, of an endpoint of 128, of a
notification or a device grant of 64, a capability entry of 32, a region row
of 64, the buffer of a CPU of 2,048 and pages of 4,096 bytes. Every statement
of the specification holds for every choice of sizes.
-/

@[expose] public section

namespace Krepi.Spec.Objects.Witnesses

open Krepi.Spec.Objects

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- The four little-endian bytes of a 32-bit field. -/
def le32Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat n, UInt8.ofNat (n / 0x100), UInt8.ofNat (n / 0x1_0000), UInt8.ofNat (n / 0x100_0000)]

/-- The 48 bytes of the object part of a record with the twelve fields in
their order. -/
def bytesOf (r : Record) : List UInt8 :=
  [r.processes, r.threads, r.endpoints, r.notifications, r.deviceGrants, r.capabilitySlots,
    r.vmRegions, r.reservedProcesses, r.reservedThreads, r.reservedEndpoints,
    r.reservedNotifications, r.reservedDeviceGrants].flatMap (le32Bytes ·.toNat)

/-- The sizes of the witnesses, in bytes: slots of 256, 256, 128, 64 and 64,
capability entries of 32, region rows of 64, buffers of 2,048 and pages of
4,096. -/
def SIZES : Sizes := ⟨256, 256, 128, 64, 64, 32, 64, 2048, 4096⟩

/-- The owner identities 1 to 8, nonzero and distinct. -/
def IDS : OwnerIds := ⟨1, 2, 3, 4, 5, 6, 7, 8⟩

/-- The record of the witnesses: `processes=2 threads=2 endpoints=1
notifications=1 device_grants=1 capability_slots=8 vm_regions=1
reserved_processes=1 reserved_threads=1`. -/
def RECORD : Record := ⟨2, 2, 1, 1, 1, 8, 1, 1, 1, 0, 0, 0⟩

/-- The capacities of `RECORD`, with a table pool of 32 pages and one CPU. -/
def CAPS : Capacities := ⟨RECORD, 32, 1⟩

/-- The storage of `CAPS`. -/
def STORAGE : Storage := ⟨2, 2, 1, 1, 1⟩

/-- A free slot at generation 1. -/
def FREE : Slot := ⟨.free, 1, .zero⟩

/-- The table that `ObjectTable::new` builds for `CAPS` with the first pool
number 1, written out: every carved slot free at generation 1, the slot of
the device directory allocated for the kernel domain, the counts and the
record of the kernel domain of 0. -/
def TABLE : ObjectTable :=
  ⟨CAPS, 1, ⟨⟨[FREE, FREE], ⟨2, 0, 0⟩⟩, ⟨[FREE, FREE], ⟨2, 0, 0⟩⟩, ⟨[FREE], ⟨1, 0, 0⟩⟩,
    ⟨[FREE], ⟨1, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩, ⟨[FREE], ⟨1, 0, 0⟩⟩⟩,
    .zero⟩

/-- The starting state of the record of a process of `CAPS`: the capability
slots with the limit 8, the page-table pages with the limit and the ordinary
usage 32, every other limit and usage 0. -/
def START : QuotaRecord :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨8, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨32, 32, 0⟩⟩⟩

/-- Process slot 0 allocated for the kernel domain at generation 1. -/
def HELD : Slot := ⟨.allocated .kernel, 1, START⟩

/-- `TABLE` with process slot 0 held for the kernel domain. -/
def TABLE1 : ObjectTable :=
  (TABLE.setSlot .process 0 HELD).setCounts .process ⟨1, 1, 0⟩

/-- `TABLE1` with process slot 1 held as well. -/
def TABLE2 : ObjectTable :=
  (TABLE1.setSlot .process 1 HELD).setCounts .process ⟨0, 2, 0⟩

/-- The buffer with the copies of process slot `i` and of the counts of the
process pool of `t`. -/
def staged (t : ObjectTable) (i : Nat) : WriteSet :=
  match WriteSet.empty.stageAll t [.slot .process i, .counts .process] with
  | .ok ws => ws
  | .error _ => .empty

/-- A record whose every item has the limit `limit` and the usages
`ordinary` and `control`. -/
def uniform (limit ordinary control : UInt64) : QuotaRecord :=
  ⟨PerItem.const ⟨limit, ordinary, control⟩⟩

/-- The keys of another component numbered 0 to `n - 1`. -/
def others (n : Nat) : List Key := (List.range n).map Key.other

/-! ## The capacity record -/

/-- `validate_capacities` accepts the 48 bytes of `RECORD` with free pages
for check 5 exactly: the eight allocations of one page each, two table pools
of 32 pages, 72 pages, with no pages for other holders; and with 5 pages for
other holders, 77 pages. Bytes beyond the 48 are not read. -/
theorem validateCapacitiesOk :
    validateCapacities SIZES (bytesOf RECORD) 72 32 1 0 = .ok CAPS ∧
      validateCapacities SIZES (bytesOf RECORD) 77 32 1 5 = .ok CAPS ∧
      validateCapacities SIZES (bytesOf RECORD ++ [0xff]) 72 32 1 0 = .ok CAPS := by
  decide +kernel

/-- `validate_capacities` refuses with `InvalidConfiguration`: 47 bytes; a
capacity of 0; `capability_slots` of 65,537 where 65,536 passes; one thread
fewer than processes; a control reserve one more than its pool where one
equal to it passes. -/
theorem validateCapacitiesInvalidConfiguration :
    validateCapacities SIZES ((bytesOf RECORD).take 47) 1000 32 1 0 = .error .invalidConfiguration ∧
      validateCapacities SIZES (bytesOf { RECORD with endpoints := 0 }) 1000 32 1 0 =
        .error .invalidConfiguration ∧
      validateCapacities SIZES (bytesOf { RECORD with capabilitySlots := 65537 }) 100000 32 1 0 =
        .error .invalidConfiguration ∧
      (validateCapacities SIZES (bytesOf { RECORD with capabilitySlots := 65536 }) 100000 32 1 0
        |>.toBool) = true ∧
      validateCapacities SIZES (bytesOf { RECORD with threads := 1 }) 1000 32 1 0 =
        .error .invalidConfiguration ∧
      validateCapacities SIZES (bytesOf { RECORD with reservedProcesses := 3 }) 1000 32 1 0 =
        .error .invalidConfiguration ∧
      (validateCapacities SIZES (bytesOf { RECORD with reservedProcesses := 2 }) 1000 32 1 0
        |>.toBool) = true := by
  decide +kernel

/-- `validate_capacities` refuses with `InsufficientMemory` one page short of
check 5, without and with pages for other holders. -/
theorem validateCapacitiesInsufficientMemory :
    validateCapacities SIZES (bytesOf RECORD) 71 32 1 0 = .error .insufficientMemory ∧
      validateCapacities SIZES (bytesOf RECORD) 76 32 1 5 = .error .insufficientMemory := by
  decide +kernel

/-- Check 2 comes first: 47 bytes with no free page are `InvalidConfiguration`.
-/
theorem priorityValidateStep1 :
    validateCapacities SIZES ((bytesOf RECORD).take 47) 0 32 1 0 = .error .invalidConfiguration := by
  decide +kernel

/-- Checks 2 to 4 come before check 5: a record of one thread fewer than
processes, or of a reserve beyond its pool, with no free page is
`InvalidConfiguration`. -/
theorem priorityValidateStep2 :
    validateCapacities SIZES (bytesOf { RECORD with threads := 1 }) 0 32 1 0 =
        .error .invalidConfiguration ∧
      validateCapacities SIZES (bytesOf { RECORD with reservedThreads := 3 }) 0 32 1 0 =
        .error .invalidConfiguration := by
  decide +kernel

/-- `allocations` of `CAPS`: eight allocations of one page each, with the
identities 1 to 8 in the order of the table. -/
theorem allocationsOk :
    CAPS.allocations SIZES IDS =
      [⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨1, 7⟩, ⟨1, 8⟩] := by
  decide +kernel

/-- `root_limits` of `CAPS` with 8 committed and 4 loaded pages: one child
process, the smaller of the ordinary capacities 1 and 1, one endpoint and one
notification, and the pages that the caller passes. -/
theorem rootLimitsOk : CAPS.rootLimits 8 4 = ⟨1, 1, 1, 8, 4⟩ := by decide +kernel

/-! ## The object table -/

/-- `ObjectTable::new` of `CAPS` with the first pool number 1 builds `TABLE`;
a first pool number whose five successors end at $2^{64} - 1$ passes. -/
theorem newOk :
    ObjectTable.new CAPS 1 STORAGE = .ok TABLE ∧
      (ObjectTable.new CAPS (UInt64.ofNat (2 ^ 64 - 6)) STORAGE |>.toBool) = true := by
  decide +kernel

/-- `ObjectTable::new` refuses with `InvalidConfiguration`: capacities that
fail check 3, storage of another size, the first pool number 0, and one whose
fifth successor is $2^{64}$. -/
theorem newInvalidConfiguration :
    ObjectTable.new { CAPS with record := { RECORD with threads := 1 } } 1 ⟨2, 1, 1, 1, 1⟩ =
        .error .invalidConfiguration ∧
      ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 2⟩ = .error .invalidConfiguration ∧
      ObjectTable.new CAPS 0 STORAGE = .error .invalidConfiguration ∧
      ObjectTable.new CAPS (UInt64.ofNat (2 ^ 64 - 5)) STORAGE = .error .invalidConfiguration := by
  decide +kernel

/-- `resolve` of the live reference `1:0:1` to a process of `TABLE1` gives
its slot. -/
theorem resolveOk : TABLE1.resolve ⟨1, 0, 1⟩ .process = .ok HELD := by decide +kernel

/-- `resolve` refuses with `WrongPool`: a reference of the thread pool for a
process, and a reply, which has no pool. -/
theorem resolveWrongPool :
    TABLE1.resolve ⟨2, 0, 1⟩ .process = .error .wrongPool ∧
      TABLE1.resolve ⟨1, 0, 1⟩ .reply = .error .wrongPool := by
  decide +kernel

/-- `resolve` refuses with `StaleReference`: another generation, a free slot,
a slot number at the capacity, and the largest slot number. -/
theorem resolveStaleReference :
    TABLE1.resolve ⟨1, 0, 2⟩ .process = .error .staleReference ∧
      TABLE1.resolve ⟨1, 1, 1⟩ .process = .error .staleReference ∧
      TABLE1.resolve ⟨1, 2, 1⟩ .process = .error .staleReference ∧
      TABLE1.resolve ⟨1, 4294967295, 1⟩ .process = .error .staleReference := by
  decide +kernel

/-- The pool comes before the liveness: a reference of the thread pool at the
largest slot number and generation 0, for a process, is `WrongPool`. -/
theorem priorityResolveStep1 :
    TABLE1.resolve ⟨2, 4294967295, 0⟩ .process = .error .wrongPool := by decide +kernel

/-- `choose` gives the lowest free slot of the range of the class: slot 0 of
the ordinary range and slot 1, the reserved tail, for the control class; and
slot 0 for a control allocation once the reserved tail is full. -/
theorem chooseOk :
    TABLE.choose 1 .ordinary = .ok 0 ∧ TABLE.choose 1 .control = .ok 1 ∧
      ((TABLE.setSlot .process 1 HELD).choose 1 .control) = .ok 0 := by
  decide +kernel

/-- `choose` refuses with `WrongPool` the pool numbers 0 and 7, which no pool
of the table has. -/
theorem chooseWrongPool :
    TABLE.choose 0 .ordinary = .error .wrongPool ∧ TABLE.choose 7 .control = .error .wrongPool := by
  decide +kernel

/-- `choose` refuses with `PoolExhausted`: an ordinary allocation once the
ordinary range is full; an ordinary allocation from a pool whose every slot is
reserved, where a control allocation takes its slot; and the device
directory, whose slot is held. -/
theorem choosePoolExhausted :
    TABLE1.choose 1 .ordinary = .error .poolExhausted ∧
      ({ TABLE with caps := { CAPS with record := { RECORD with reservedEndpoints := 1 } } }).choose 3
        .ordinary = .error .poolExhausted ∧
      ({ TABLE with caps := { CAPS with record := { RECORD with reservedEndpoints := 1 } } }).choose 3
        .control = .ok 0 ∧
      TABLE.choose 5 .control = .error .poolExhausted := by
  decide +kernel

/-- The pool comes before the free slot: the pool number 7 on `TABLE2`, whose
process pool is full, is `WrongPool`. -/
theorem priorityChooseStep1 : TABLE2.choose 7 .ordinary = .error .wrongPool := by decide +kernel

/-! ## Occupation and release -/

/-- `occupy` of process slot 0 of `TABLE` in the copies of a buffer: the copy
of the slot allocated for the kernel domain at generation 1, with the
starting state of its record, the copy of the counts one slot moved to
allocated, and the reference `1:0:1`. -/
theorem occupyOk :
    TABLE.occupy (staged TABLE 0) 1 0 .kernel =
      .ok (⟨[(.slot .process 0, .slot HELD), (.counts .process, .counts ⟨1, 1, 0⟩)]⟩, ⟨1, 0, 1⟩) := by
  decide +kernel

/-- `occupy` refuses with `WrongPool` the pool number 7. -/
theorem occupyWrongPool : TABLE.occupy (staged TABLE 0) 7 0 .kernel = .error .wrongPool := by
  decide +kernel

/-- `occupy` refuses with `InvalidState`: a slot whose copy is allocated, a
slot number at the capacity, and copies that the buffer does not hold. -/
theorem occupyInvalidState :
    TABLE1.occupy (staged TABLE1 0) 1 0 .kernel = .error .invalidState ∧
      TABLE.occupy (staged TABLE 2) 1 2 .kernel = .error .invalidState ∧
      TABLE.occupy .empty 1 0 .kernel = .error .invalidState := by
  decide +kernel

/-- The pool comes before the state of the slot: the pool number 7 with an
empty buffer is `WrongPool`. -/
theorem priorityOccupyStep1 : TABLE.occupy .empty 7 0 .kernel = .error .wrongPool := by
  decide +kernel

/-- `release` of `1:0:1` in the copies of a buffer of `TABLE1`: the copy of
the slot free at generation 2 with its record cleared, the counts one slot
moved back to free; and of a slot at generation $2^{64} - 1$, the slot
retired and the counts one slot moved to retired. -/
theorem releaseOk :
    TABLE1.release (staged TABLE1 0) ⟨1, 0, 1⟩ .process =
        .ok ⟨[(.slot .process 0, .slot ⟨.free, 2, .zero⟩), (.counts .process, .counts ⟨2, 0, 0⟩)]⟩ ∧
      TABLE1.release ⟨[(.slot .process 0, .slot { HELD with generation := 18446744073709551615 }),
          (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ ⟨1, 0, 18446744073709551615⟩ .process =
        .ok ⟨[(.slot .process 0, .slot ⟨.retired, 18446744073709551615, .zero⟩),
          (.counts .process, .counts ⟨1, 0, 1⟩)]⟩ := by
  decide +kernel

/-- `release` refuses with `WrongPool`: a VM region, which has no pool, and a
reference of the thread pool for a process. -/
theorem releaseWrongPool :
    TABLE1.release (staged TABLE1 0) ⟨1, 0, 1⟩ .vmRegion = .error .wrongPool ∧
      TABLE1.release (staged TABLE1 0) ⟨2, 0, 1⟩ .process = .error .wrongPool := by
  decide +kernel

/-- `release` refuses with `StaleReference`: the largest slot number, and a
copy of another generation. -/
theorem releaseStaleReference :
    TABLE1.release (staged TABLE1 0) ⟨1, 4294967295, 1⟩ .process = .error .staleReference ∧
      TABLE1.release (staged TABLE1 0) ⟨1, 0, 2⟩ .process = .error .staleReference := by
  decide +kernel

/-- `release` refuses with `InvalidState`: the slot of the device directory; a
process slot whose record counts an endpoint; and copies that the buffer does
not hold. -/
theorem releaseInvalidState :
    TABLE.release ⟨[(.slot .deviceDirectory 0, .slot ⟨.allocated .kernel, 1, .zero⟩),
        (.counts .deviceDirectory, .counts ⟨0, 1, 0⟩)]⟩ ⟨5, 0, 1⟩ .deviceDirectory =
        .error .invalidState ∧
      TABLE1.release ⟨[(.slot .process 0, .slot { HELD with record := START.set .endpoints ⟨1, 1, 0⟩ }),
          (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ ⟨1, 0, 1⟩ .process = .error .invalidState ∧
      TABLE1.release .empty ⟨1, 0, 1⟩ .process = .error .invalidState := by
  decide +kernel

/-- The order of `release`: the pool before the slot number (a reference of
the thread pool at the largest slot number, `WrongPool`); the slot number
before the copies (the largest slot number with an empty buffer,
`StaleReference`); the copies before the generation (an empty buffer and
another generation, `InvalidState`); the generation before the state of the
slot (a copy of another generation of a slot whose record counts an endpoint,
`StaleReference`). -/
theorem priorityReleaseSteps :
    TABLE1.release .empty ⟨2, 4294967295, 1⟩ .process = .error .wrongPool ∧
      TABLE1.release .empty ⟨1, 4294967295, 1⟩ .process = .error .staleReference ∧
      TABLE1.release .empty ⟨1, 0, 2⟩ .process = .error .invalidState ∧
      TABLE1.release ⟨[(.slot .process 0, .slot { HELD with record := START.set .endpoints ⟨1, 1, 0⟩ }),
          (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ ⟨1, 0, 2⟩ .process = .error .staleReference := by
  decide +kernel

/-- `counts` of the process pool of `TABLE1`: one free and one allocated
slot. -/
theorem countsOk : TABLE1.counts .process = ⟨1, 1, 0⟩ := by decide +kernel

/-! ## Quota records -/

/-- `check` of 3 within a limit of 4 and an ordinary usage of 1, the sum
exactly the limit, and of 0 on a record of 0. -/
theorem checkOk :
    (uniform 4 1 0).check .endpoints 3 = .ok () ∧ QuotaRecord.zero.check .childProcesses 0 = .ok () := by
  decide +kernel

/-- `check` refuses with `QuotaExceeded` one beyond the limit. -/
theorem checkQuotaExceeded : (uniform 4 1 0).check .endpoints 4 = .error .quotaExceeded := by
  decide +kernel

/-- `charge` of 3 ordinary to the limit, and of 9 control beyond it, which no
limit bounds. -/
theorem chargeOk :
    (uniform 4 1 0).charge .endpoints 3 .ordinary = .ok ((uniform 4 1 0).set .endpoints ⟨4, 4, 0⟩) ∧
      (uniform 4 1 0).charge .endpoints 9 .control = .ok ((uniform 4 1 0).set .endpoints ⟨4, 1, 9⟩) := by
  decide +kernel

/-- `charge` refuses with `QuotaExceeded` an ordinary charge one beyond the
limit and a control usage that would leave 64 bits. -/
theorem chargeQuotaExceeded :
    (uniform 4 1 0).charge .endpoints 4 .ordinary = .error .quotaExceeded ∧
      (uniform 4 1 18446744073709551615).charge .endpoints 1 .control = .error .quotaExceeded := by
  decide +kernel

/-- `credit` of the whole ordinary usage and of the whole control usage. -/
theorem creditOk :
    (uniform 4 1 2).credit .endpoints 1 .ordinary = .ok ((uniform 4 1 2).set .endpoints ⟨4, 0, 2⟩) ∧
      (uniform 4 1 2).credit .endpoints 2 .control = .ok ((uniform 4 1 2).set .endpoints ⟨4, 1, 0⟩) := by
  decide +kernel

/-- `credit` refuses with `InvalidState` one beyond the usage of the class. -/
theorem creditInvalidState :
    (uniform 4 1 2).credit .endpoints 2 .ordinary = .error .invalidState ∧
      (uniform 4 1 2).credit .endpoints 3 .control = .error .invalidState := by
  decide +kernel

/-- `split` of a share of 3, the parent's limit 4 less its ordinary usage 1:
the parent's limit 1 and the child's 3. -/
theorem splitOk :
    (uniform 4 1 0).split .zero .endpoints 3 =
      .ok ((uniform 4 1 0).set .endpoints ⟨1, 1, 0⟩, QuotaRecord.zero.set .endpoints ⟨3, 0, 0⟩) := by
  decide +kernel

/-- `split` refuses with `QuotaExceeded` a share one beyond what the parent
has left, and a child's limit that would leave 64 bits. -/
theorem splitQuotaExceeded :
    (uniform 4 1 0).split .zero .endpoints 4 = .error .quotaExceeded ∧
      (uniform 4 1 0).split (uniform 18446744073709551615 0 0) .endpoints 1 =
        .error .quotaExceeded := by
  decide +kernel

/-- `merge` of a child with the limit 3 in each split item and no usage of
them: the parent's limits raised by 3 and the child's 0, its capability slots
and page-table pages left. -/
theorem mergeOk :
    (uniform 4 1 0).merge ((uniform 3 0 0).set .pageTables ⟨32, 32, 0⟩) =
      .ok (⟨⟨⟨7, 1, 0⟩, ⟨7, 1, 0⟩, ⟨7, 1, 0⟩, ⟨4, 1, 0⟩, ⟨7, 1, 0⟩, ⟨7, 1, 0⟩, ⟨4, 1, 0⟩⟩⟩,
        ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨3, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨32, 32, 0⟩⟩⟩) := by
  decide +kernel

/-- `merge` refuses with `InvalidState`: a child with a control usage of an
endpoint, and a parent's limit that would leave 64 bits. -/
theorem mergeInvalidState :
    (uniform 4 1 0).merge (QuotaRecord.zero.set .endpoints ⟨1, 0, 1⟩) = .error .invalidState ∧
      (uniform 18446744073709551615 0 0).merge (QuotaRecord.zero.set .notifications ⟨1, 0, 0⟩) =
        .error .invalidState := by
  decide +kernel

/-- `start_root` on the starting state of a process: the limits of the five
split items written. -/
theorem startRootOk :
    START.startRoot ⟨1, 2, 3, 4, 5⟩ =
      .ok ⟨⟨⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩, ⟨8, 0, 0⟩, ⟨4, 0, 0⟩, ⟨5, 0, 0⟩, ⟨32, 32, 0⟩⟩⟩ := by
  decide +kernel

/-- `start_root` refuses with `InvalidState` a record with a limit of a split
item. -/
theorem startRootInvalidState :
    (START.set .loadedPages ⟨1, 0, 0⟩).startRoot ⟨1, 2, 3, 4, 5⟩ = .error .invalidState := by
  decide +kernel

/-- `usage` gives the limit and the two usages of the item. -/
theorem usageOk : ((uniform 4 1 0).set .endpoints ⟨4, 1, 9⟩).usage .endpoints = ⟨4, 1, 9⟩ := by
  decide +kernel

/-! ## Write sets -/

/-- `stage` copies the item of a new key; of a key that the buffer holds it
keeps the first copy; a 64th key enters a buffer of 63. -/
theorem stageOk :
    WriteSet.empty.stage TABLE (.counts .process) = .ok ⟨[(.counts .process, .counts ⟨2, 0, 0⟩)]⟩ ∧
      (⟨[(.counts .process, .counts ⟨7, 7, 7⟩)]⟩ : WriteSet).stage TABLE (.counts .process) =
        .ok ⟨[(.counts .process, .counts ⟨7, 7, 7⟩)]⟩ ∧
      ((WriteSet.empty.stageAll TABLE (others 64)).map (·.entries.length)) = .ok 64 := by
  decide +kernel

/-- A buffer of 64 keys of another component. -/
def FULL : WriteSet := ⟨(others 64).map fun k => (k, Copy.none)⟩

/-- `stage` refuses with `WriteSetFull` a 65th key, also when the 65 keys are
staged one after the other. -/
theorem stageWriteSetFull :
    FULL.stage TABLE (.other 64) = .error .writeSetFull ∧
      WriteSet.empty.stageAll TABLE (others 65) = .error .writeSetFull := by
  decide +kernel

/-- `commit` of the copies of an occupation of process slot 0 of `TABLE`: the
table `TABLE1` and one occupied process slot counted. -/
theorem commitOk :
    (⟨[(.slot .process 0, .slot HELD), (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ : WriteSet).commit
        TABLE Audit.zero false =
      .ok (TABLE1, Audit.zero.set .process ⟨1, 0⟩) := by
  decide +kernel

/-- `commit` refuses with `InjectedFault` at an armed fault-injection point. -/
theorem commitInjectedFault :
    (⟨[(.slot .process 0, .slot HELD), (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ : WriteSet).commit
        TABLE Audit.zero true = .error .injectedFault := by
  decide +kernel

/-- `discard` empties the buffer. -/
theorem discardOk : (staged TABLE 0).discard = ⟨[]⟩ := by decide +kernel

/-! ## The two variants -/

/-- **The variant that rejects every input is refuted.** Each function with an
error succeeds on an input, by the success witnesses above. -/
theorem notAlwaysRejecting :
    (∃ z b f p n o c, validateCapacities z b f p n o = .ok c) ∧
    (∃ c f st t, ObjectTable.new c f st = .ok t) ∧
    (∃ t : ObjectTable, ∃ r k s, t.resolve r k = .ok s) ∧
    (∃ t : ObjectTable, ∃ n c i, t.choose n c = .ok i) ∧
    (∃ t : ObjectTable, ∃ ws n i o y, t.occupy ws n i o = .ok y) ∧
    (∃ t : ObjectTable, ∃ ws r k y, t.release ws r k = .ok y) ∧
    (∃ q : QuotaRecord, ∃ i n, q.check i n = .ok ()) ∧
    (∃ q : QuotaRecord, ∃ i n c y, q.charge i n c = .ok y) ∧
    (∃ q : QuotaRecord, ∃ i n c y, q.credit i n c = .ok y) ∧
    (∃ p c : QuotaRecord, ∃ i n y, p.split c i n = .ok y) ∧
    (∃ p c : QuotaRecord, ∃ y, p.merge c = .ok y) ∧
    (∃ q : QuotaRecord, ∃ l y, q.startRoot l = .ok y) ∧
    (∃ ws : WriteSet, ∃ t k y, ws.stage t k = .ok y) ∧
    (∃ ws : WriteSet, ∃ t a f y, ws.commit t a f = .ok y) :=
  ⟨⟨_, _, _, _, _, _, _, validateCapacitiesOk.1⟩, ⟨_, _, _, _, newOk.1⟩, ⟨_, _, _, _, resolveOk⟩,
    ⟨_, _, _, _, chooseOk.1⟩, ⟨_, _, _, _, _, _, occupyOk⟩, ⟨_, _, _, _, _, releaseOk.1⟩,
    ⟨_, _, _, checkOk.1⟩, ⟨_, _, _, _, _, chargeOk.1⟩, ⟨_, _, _, _, _, creditOk.1⟩,
    ⟨_, _, _, _, _, splitOk⟩, ⟨_, _, _, mergeOk⟩, ⟨_, _, _, startRootOk⟩,
    ⟨_, _, _, _, stageOk.1⟩, ⟨_, _, _, _, _, commitOk⟩⟩

/-- **The variant that accepts every input is refuted.** Each function with an
error fails on an input, by the rejection witnesses above. -/
theorem notAlwaysSucceeding :
    (∃ z b f p n o e, validateCapacities z b f p n o = .error e) ∧
    (∃ c f st e, ObjectTable.new c f st = .error e) ∧
    (∃ t : ObjectTable, ∃ r k e, t.resolve r k = .error e) ∧
    (∃ t : ObjectTable, ∃ n c e, t.choose n c = .error e) ∧
    (∃ t : ObjectTable, ∃ ws n i o e, t.occupy ws n i o = .error e) ∧
    (∃ t : ObjectTable, ∃ ws r k e, t.release ws r k = .error e) ∧
    (∃ q : QuotaRecord, ∃ i n e, q.check i n = .error e) ∧
    (∃ q : QuotaRecord, ∃ i n c e, q.charge i n c = .error e) ∧
    (∃ q : QuotaRecord, ∃ i n c e, q.credit i n c = .error e) ∧
    (∃ p c : QuotaRecord, ∃ i n e, p.split c i n = .error e) ∧
    (∃ p c : QuotaRecord, ∃ e, p.merge c = .error e) ∧
    (∃ q : QuotaRecord, ∃ l e, q.startRoot l = .error e) ∧
    (∃ ws : WriteSet, ∃ t k e, ws.stage t k = .error e) ∧
    (∃ ws : WriteSet, ∃ t a f e, ws.commit t a f = .error e) :=
  ⟨⟨_, _, _, _, _, _, _, validateCapacitiesInsufficientMemory.1⟩,
    ⟨_, _, _, _, newInvalidConfiguration.2.2.1⟩, ⟨_, _, _, _, resolveWrongPool.1⟩,
    ⟨_, _, _, _, chooseWrongPool.1⟩, ⟨_, _, _, _, _, _, occupyWrongPool⟩,
    ⟨_, _, _, _, _, releaseWrongPool.1⟩, ⟨_, _, _, _, checkQuotaExceeded⟩,
    ⟨_, _, _, _, _, chargeQuotaExceeded.1⟩, ⟨_, _, _, _, _, creditInvalidState.1⟩,
    ⟨_, _, _, _, _, splitQuotaExceeded.1⟩, ⟨_, _, _, mergeInvalidState.1⟩,
    ⟨_, _, _, startRootInvalidState⟩, ⟨_, _, _, _, stageWriteSetFull.1⟩,
    ⟨_, _, _, _, _, commitInjectedFault⟩⟩

/-! ## The shared fields under tokens

The transactions of `Krepi.Spec.Objects.Tokens` are not functions of the
entry table and count among none of its witnesses. These show that they are
not vacuous: the boot CPU builds the table once; with one CPU the tokens of
the executing CPU, `Tokens.executing`, let each entry run and give what it
gives alone, the same literals as the witnesses of `stage` and `commit`
above; and a transaction is not enabled before the table is built, without
the token of a pool or of a record that a key needs, or on a CPU that has no
audit counters. -/

/-- The shared fields of one CPU before the boot. -/
def SHARED0 : Shared := Shared.boot BootCpu.boot 1

/-- The shared fields of one CPU after the boot built `TABLE`. -/
def SHARED1 : Shared := ⟨some TABLE, [Audit.zero]⟩

/-- The tokens of the executing CPU without the token of the process pool. -/
def NO_PROCESS_POOL : Tokens := { Tokens.executing with pool := fun p => p != .process }

/-- The tokens of the executing CPU without the token of the record of the
process in slot 0. -/
def NO_PROCESS_RECORD : Tokens := { Tokens.executing with record := fun r => r != .process 0 }

/-- The boot CPU builds `TABLE` once: the build of `CAPS` with the first pool
number 1 gives `SHARED1`, a second build is not enabled, and a build that
`ObjectTable::new` refuses gives its error. -/
theorem sharedBuildOnce :
    Shared.build BootCpu.boot SHARED0 CAPS 1 STORAGE = some (.ok SHARED1) ∧
      Shared.build BootCpu.boot SHARED1 CAPS 1 STORAGE = none ∧
      Shared.build BootCpu.boot SHARED0 CAPS 0 STORAGE = some (.error .invalidConfiguration) := by
  decide +kernel

/-- With one CPU, the tokens of the executing CPU let each entry run as it
does alone: `counts` of the process pool reads its counts; `stage` copies the
counts of a new key and refuses a 65th key with `WriteSetFull`; `commit` of
the copies of an occupation writes `TABLE1` and counts one occupied process
slot on CPU 0, and at an armed point is `InjectedFault`. -/
theorem sharedEntriesExecuting :
    Shared.read Tokens.executing SHARED1 [.counts .process] (·.counts .process) =
        some ⟨2, 0, 0⟩ ∧
      Shared.stage Tokens.executing SHARED1 .empty (.counts .process) =
        some (.ok ⟨[(.counts .process, .counts ⟨2, 0, 0⟩)]⟩) ∧
      Shared.stage Tokens.executing SHARED1 FULL (.other 64) = some (.error .writeSetFull) ∧
      Shared.commit Tokens.executing SHARED1
          ⟨[(.slot .process 0, .slot HELD), (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ false =
        some (.ok ⟨some TABLE1, [Audit.zero.set .process ⟨1, 0⟩]⟩) ∧
      Shared.commit Tokens.executing SHARED1
          ⟨[(.slot .process 0, .slot HELD), (.counts .process, .counts ⟨1, 1, 0⟩)]⟩ true =
        some (.error .injectedFault) := by
  decide +kernel

/-- A transaction is not enabled before the table is built; without the token
of the process pool, for a process slot or the counts of the pool; without
the token of the record of a process slot, for that slot; and on CPU 1, which
has no audit counters with one CPU. -/
theorem sharedNotEnabled :
    Shared.read Tokens.executing SHARED0 [.counts .process] (·.counts .process) = none ∧
      Shared.stage Tokens.executing SHARED0 .empty (.counts .process) = none ∧
      Shared.commit Tokens.executing SHARED0 .empty false = none ∧
      Shared.read NO_PROCESS_POOL SHARED1 [.counts .process] (·.counts .process) = none ∧
      Shared.stage NO_PROCESS_POOL SHARED1 .empty (.slot .process 0) = none ∧
      Shared.commit NO_PROCESS_POOL SHARED1 (staged TABLE 0) false = none ∧
      Shared.stage NO_PROCESS_RECORD SHARED1 .empty (.slot .process 0) = none ∧
      Shared.stage NO_PROCESS_RECORD SHARED1 .empty (.slot .process 1) =
        some (.ok ⟨[(.slot .process 1, .slot FREE)]⟩) ∧
      Shared.commit { Tokens.executing with cpu := 1 } SHARED1 (staged TABLE 0) false = none := by
  decide +kernel

end Krepi.Spec.Objects.Witnesses
