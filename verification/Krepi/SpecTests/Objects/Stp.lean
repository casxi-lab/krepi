module

public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.SpecTests.Objects.Builder

/-!
# Objects: specification tests

The specification tests of the `objects` component: for each requirement of
`docs/domains/objects-capabilities/objects/requirements.md`, OBJ-R01 to
OBJ-R10, one input that the specification must accept, with the result that
it must give, and one that it must reject, with the error or the broken rule
that it must give. Each test is a proposition on concrete tables, records and
states, and a theorem below `Krepi.Proofs.Objects.Stp` proves it. Each
instantiates the criterion of its requirement, the sentence of the
requirement that begins "The criterion:", and its docstring quotes the words
of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: the counts and references of the rows of the frozen vectors, the
pages of the allocations of `Storage carved at boot` for the sizes of the
builder, and the limits and usages of `Metadata quotas`. None is computed by
the specification; the 128 references of `objects-10` are written as the
rule of its row, generation $n$ in round $n$. Where the criterion is that the
frozen vectors hold, the test takes the inputs of a vector of the
requirement's evidence, named in its docstring, and states the outputs of its
row. A refused call gives an error and no value, so the state before it is
the state after it.

OBJ-R08's tests take the composed layer: the accepting test a sequence of
its transitions from the state after `ObjectTable::new`, the boot of the
root, creations, charges, splits, releases, returns and the destruction of a
parent with a child, each of which succeeds, with the three statements of
Conservation after every one; the rejecting test a table on which a pair is
occupied without a charge, as the vectors do, on which the first two
statements fail.
-/

@[expose] public section

namespace Krepi.SpecTests.Objects

open Krepi.Spec.Objects

/-! ## Helpers -/

/-- The record `processes=2 threads=3`, of the owner vectors. -/
def OWNER_RECORD : Record := { DEFAULT with processes := 2, threads := 3 }

/-- The fixture of the owner vectors (`Owner and capacity vectors`, Fixture):
the generations 2, 3 and 4 set on thread slot 0, process slot 1 and thread
slot 1, and two pairs. -/
def fixture : Except ObjectError ObjectTable := do
  let t ← tableOf OWNER_RECORD
  let t := setGeneration (setGeneration (setGeneration t .thread 0 2) .process 1 3) .thread 1 4
  let (t, a, _, _) ← pair t Audit.zero .ordinary .kernel false
  let (t, _, _, _) ← pair t a .ordinary .kernel false
  pure t

/-- `n` rounds of `objects-10` from table `t`: an ordinary pair and its
release; the references of each round, the table and the audit counters
after the last. -/
def cycle (t : ObjectTable) (a : Audit) : Nat → Except ObjectError (List (ObjectRef × ObjectRef) × ObjectTable × Audit)
  | 0 => pure ([], t, a)
  | n + 1 => do
    let (t₁, a₁, pr, tr) ← pair t a .ordinary .kernel false
    let (t₂, a₂) ← releasePair t₁ a₁ pr tr
    let (refs, t₃, a₃) ← cycle t₂ a₂ n
    pure ((pr, tr) :: refs, t₃, a₃)

/-- Whether every transition of the list succeeds, each from the state that
the ones before it left. -/
def allSucceed (s : Kernel) : List Action → Bool
  | [] => true
  | a :: as =>
    match s.apply a with
    | some (.ok s') => allSucceed s' as
    | _ => false

/-- The record of the composed-layer tests: `processes=4 threads=4
endpoints=1 notifications=2 capability_slots=8 reserved_processes=1
reserved_threads=1`. -/
def KERNEL_RECORD : Record := ⟨4, 4, 1, 2, 1, 8, 1, 1, 1, 0, 0, 0⟩

/-- The root of the composed-layer tests, in the reserved tail of the process
pool, slot 3; its first child `A` in slot 0 and A's child `B` in slot 1. -/
def ROOT : ObjectRef := ⟨1, 3, 1⟩

/-- The first child. -/
def A : ObjectRef := ⟨1, 0, 1⟩

/-- The child of the first child. -/
def B : ObjectRef := ⟨1, 1, 1⟩

/-- The sequence of the accepting test of OBJ-R08: the boot of the root with
the limits 8 and 4 of pages, 2 private pages and 2 capabilities; the
creation of `A` with the shares 1, 1, 0, 2 and 1, one private page and one
capability; an endpoint of `A`; the creation of `B` by `A` with no share; 2
committed VM pages of `A`; then the destruction of `A`: its endpoint released
in a step of the destruction, its 4 capability slots, its private page and
its 2 committed pages returned, `B` reaped and `A` reaped. -/
def LIFE : List Action :=
  [.bootRoot 8 4 2 2 false, .spawn ROOT ⟨1, 1, 0, 2, 1⟩ 1 1 false, .create A .endpoint .ordinary false,
    .spawn A ⟨0, 0, 0, 0, 0⟩ 0 0 false, .count A .committedPages 2 .charge false,
    .releaseObject ⟨3, 0, 1⟩ .endpoint .ordinary none false, .count A .capabilitySlots 4 .credit false,
    .count A .loadedPages 1 .credit false, .count A .committedPages 2 .credit false,
    .reap B ⟨2, 1, 1⟩ .ordinary false, .reap A ⟨2, 0, 1⟩ .ordinary false]

/-- The starting state of the record of a process of the default record: one
capability slot and 32 page-table pages. -/
def START1 : QuotaRecord :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨32, 32, 0⟩⟩⟩

/-- The error of a result, none for a success. -/
def errorOf (x : Except ObjectError α) : Option ObjectError :=
  match x with
  | .ok _ => none
  | .error e => some e

/-- The two references of a pair. -/
def refsOf (x : ObjectTable × Audit × ObjectRef × ObjectRef) : ObjectRef × ObjectRef := x.2.2

/-! ## OBJ-R01: kinds and pools -/

/-- **OBJ-R01, accepted.** Criterion: "a table built from a record has exactly
the pools and capacities of the record". The table of the record
`processes=2 threads=3 endpoints=4 notifications=5 device_grants=6` has the
capacities 2, 3, 4, 5, 1 and 6 in the order of the pools, every carved slot
free, the device directory's slot allocated, and the pool numbers 1 to 6.
Feature: `krepi.kernel.object-table`. -/
def NewBuildsPoolsOfRecord : Prop :=
  (tableOf { DEFAULT with processes := 2, threads := 3, endpoints := 4, notifications := 5,
                          deviceGrants := 6 }).map
      (fun t => (Pool.all.map t.capacity, Pool.all.map t.counts, Pool.all.map t.number)) =
    .ok ([2, 3, 4, 5, 1, 6], [⟨2, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩, ⟨5, 0, 0⟩, ⟨0, 1, 0⟩, ⟨6, 0, 0⟩],
      [1, 2, 3, 4, 5, 6])

/-- **OBJ-R01, rejected.** Criterion: "the frozen vectors that fill a pool
hold". `objects-4`: on `processes=2 threads=2 reserved_threads=1` with one
ordinary pair, a second ordinary pair is `PoolExhausted` for the thread pool,
while process slot 1 is free and the thread pool's reserved slot 1 is left to
the control class: a full range takes no slot of another range or pool.
Feature: `krepi.kernel.object-table`. -/
def FullPoolRefuses : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 2, threads := 2, reservedThreads := 1 }
    let (t, a, _, _) ← pair t Audit.zero .ordinary .kernel false
    pure ((pair t a .ordinary .kernel false).map refsOf, t.choose 1 .ordinary, t.choose 2 .control,
      t.counts .thread)) : Except ObjectError _) =
    .ok (.error .poolExhausted, .ok 1, .ok 1, ⟨1, 1, 0⟩)

/-! ## OBJ-R02: generations and retirement -/

/-- **OBJ-R02, accepted.** Criterion: "the frozen vectors hold, among them 128
rounds in which a slot takes 128 increasing generations". `objects-10`: on
`processes=8 threads=16 reserved_processes=1 reserved_threads=2` with the
root's control pair, round $n$ gets `1:0:<n>` and `2:0:<n>`; afterwards the
root's slots 7 and 14 are allocated at generation 1, and the audit counts of
the process pool are 129 occupied and 128 released.
Feature: `krepi.kernel.object-table`. -/
def RoundsTakeIncreasingGenerations : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 8, threads := 16, reservedProcesses := 1,
                                   reservedThreads := 2 }
    let (t, a, _, _) ← pair t Audit.zero .control .kernel false
    let (refs, t, a) ← cycle t a 128
    pure (refs, (t.slot? .process 7).map (·.liveAt 1), (t.slot? .thread 14).map (·.liveAt 1), a.process)) : Except ObjectError _) =
    .ok ((List.range 128).map (fun n => (⟨1, 0, UInt64.ofNat (n + 1)⟩, ⟨2, 0, UInt64.ofNat (n + 1)⟩)),
      some true, some true, ⟨129, 128⟩)

/-- **OBJ-R02, rejected.** Criterion: "the release of slots at $2^{64} - 1$
retires them". `objects-11`: on `processes=2 threads=3` with every slot at
$2^{64} - 1$, the first pair's references are `StaleReference` after its
release, which retires both slots; the second pair takes slots 1; after its
release the third pair is `PoolExhausted`, and the thread pool counts 1 free
and 2 retired slots.
Feature: `krepi.kernel.object-table`. -/
def RetiredSlotsRefused : Prop :=
  ((do
    let t ← tableOf OWNER_RECORD
    let (t, a, p₁, t₁) ← pair (setGenerations t 18446744073709551615) Audit.zero .ordinary .kernel false
    let (t, a) ← releasePair t a p₁ t₁
    let (u, b, p₂, t₂) ← pair t a .ordinary .kernel false
    let (u, b) ← releasePair u b p₂ t₂
    pure (errorOf (t.resolve p₁ .process), t.counts .process, p₂.slot, t₂.slot,
      errorOf (pair u b .ordinary .kernel false), u.counts .thread)) : Except ObjectError _) =
    .ok (some .staleReference, ⟨1, 0, 1⟩, 1, 1, some .poolExhausted, ⟨1, 0, 2⟩)

/-! ## OBJ-R03: total resolution -/

/-- **OBJ-R03, accepted.** Criterion: "the frozen owner and capacity vectors
hold". The fixture of the owner vectors: `1:0:1` resolves to process slot 0,
allocated at generation 1 with the starting state of its record, and `1:1:3`
to process slot 1.
Feature: `krepi.kernel.object-table`. -/
def OwnerResolves : Prop :=
  fixture.map (fun t => (t.resolve ⟨1, 0, 1⟩ .process, (t.resolve ⟨1, 1, 3⟩ .process).map (·.generation))) =
    .ok (.ok ⟨.allocated .kernel, 1, START1⟩, .ok 3)

/-- **OBJ-R03, rejected.** Criterion: "the frozen owner and capacity vectors
hold, each with every field of the table compared before and after".
`activation-legacy-1` to `-6` and `-8` to `-10`: on the fixture, process slot
0 made free; the references `1:2:1`, `1:4294967295:1`, `2:0:1`, `1:0:2` and
`1:1:1`; and a pool of no process slot, whose record `processes=0 threads=3`
`validate_capacities` refuses: `StaleReference`, `WrongPool` or
`InvalidConfiguration` as their rows give. `resolve` returns no table, so the
table is the one from before.
Feature: `krepi.kernel.object-table`. -/
def OwnerVectorsRefused : Prop :=
  fixture.map (fun t =>
      ((setFree t .process 0).resolve ⟨1, 0, 1⟩ .process |>.map (·.generation),
        [⟨1, 2, 1⟩, ⟨1, 4294967295, 1⟩, ⟨2, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 1⟩].map fun (r : ObjectRef) =>
          (t.resolve r .process).map (·.generation),
        (setCapacity t .process 0).resolve ⟨1, 0, 1⟩ .process |>.map (·.generation))) =
    .ok (.error .staleReference,
      [.error .staleReference, .error .staleReference, .error .wrongPool, .error .staleReference,
        .error .staleReference],
      .error .staleReference) ∧
  validate { OWNER_RECORD with processes := 0 } = .error .invalidConfiguration

/-! ## OBJ-R04: choice of slots -/

/-- **OBJ-R04, accepted.** Criterion: "a pool whose every slot is reserved
... gives the root's pair its slots". `objects-6`: on `processes=1 threads=1
reserved_processes=1 reserved_threads=1` from the first pool number 13 the
root's control pair gets `13:0:1` and `14:0:1`; `objects-1`: on
`processes=3 threads=4 reserved_processes=1 reserved_threads=1`, two
ordinary pairs take slots 0 and 1, and a control pair process slot 2 and
thread slot 3, the reserved tails.
Feature: `krepi.kernel.object-table`. -/
def ReservedTailTakesControl : Prop :=
  ((do
    let t ← tableOf { DEFAULT with reservedProcesses := 1, reservedThreads := 1 } 13
    let (_, _, pr, tr) ← pair t Audit.zero .control .kernel false
    pure (pr, tr)) : Except ObjectError _) = .ok (⟨13, 0, 1⟩, ⟨14, 0, 1⟩) ∧
  ((do
    let t ← tableOf { DEFAULT with processes := 3, threads := 4, reservedProcesses := 1,
                                   reservedThreads := 1 }
    let (t, a, p₀, _) ← pair t Audit.zero .ordinary .kernel false
    let (t, a, p₁, _) ← pair t a .ordinary .kernel false
    let (_, _, p₂, t₂) ← pair t a .control .kernel false
    pure (p₀.slot, p₁.slot, p₂.slot, t₂.slot)) : Except ObjectError _) = .ok (0, 1, 2, 3)

/-- **OBJ-R04, rejected.** Criterion: "a pool whose every slot is reserved,
which refuses an ordinary allocation". `objects-6`: an ordinary pair is
`PoolExhausted` before and after the root's pair.
Feature: `krepi.kernel.object-table`. -/
def AllReservedRefusesOrdinary : Prop :=
  ((do
    let t ← tableOf { DEFAULT with reservedProcesses := 1, reservedThreads := 1 } 13
    let before := (pair t Audit.zero .ordinary .kernel false).map refsOf
    let (t, a, _, _) ← pair t Audit.zero .control .kernel false
    pure (before, (pair t a .ordinary .kernel false).map refsOf)) : Except ObjectError _) =
    .ok (.error .poolExhausted, .error .poolExhausted)

/-! ## OBJ-R05: capacity record -/

/-- The record at the limits of the tests of OBJ-R05 and OBJ-R06:
`processes=2 threads=2 capability_slots=65536 vm_regions=256` with every
reserve equal to its pool. Its storage takes 1,038 pages with the sizes of
the builder: one page for each pool, 1,024 for the capability tables, 8 for
the region tables and one for the buffer; with the two table pools of 32
pages, 1,102. -/
def LIMIT_RECORD : Record := ⟨2, 2, 1, 1, 1, 65536, 256, 2, 2, 1, 1, 1⟩

/-- **OBJ-R05, accepted.** Criterion: "each check accepts its limit". The
record at the limits passes with exactly 1,102 free pages, and with 10 pages
for other holders with exactly 1,112.
Feature: `krepi.kernel.object-table`. -/
def ChecksAcceptLimits : Prop :=
  validateCapacities SIZES (recordBytes LIMIT_RECORD) 1102 TABLE_POOL 1 0 = .ok (capsOf LIMIT_RECORD) ∧
  validateCapacities SIZES (recordBytes LIMIT_RECORD) 1112 TABLE_POOL 1 10 = .ok (capsOf LIMIT_RECORD)

/-- **OBJ-R05, rejected.** Criterion: "refuses one beyond it, a record that
breaks two consecutive checks with different errors gives the error of the
earlier, and the frozen vectors hold". One beyond each limit: 65,537
capability slots, 257 VM regions, one thread fewer than processes, a reserve
one beyond its pool, `InvalidConfiguration`, and one free page short,
`InsufficientMemory`; a reserve beyond its pool with one free page short,
`InvalidConfiguration`; and the records of `objects-2`.
Feature: `krepi.kernel.object-table`. -/
def ChecksRefuseBeyond : Prop :=
  let v (r : Record) (free others : UInt64) := validateCapacities SIZES (recordBytes r) free TABLE_POOL 1 others
  [v { LIMIT_RECORD with capabilitySlots := 65537 } 100000 0, v { LIMIT_RECORD with vmRegions := 257 } 100000 0,
      v { LIMIT_RECORD with threads := 1, reservedThreads := 1 } 100000 0,
      v { LIMIT_RECORD with reservedEndpoints := 2 } 100000 0, v LIMIT_RECORD 1101 0,
      v LIMIT_RECORD 1111 10, v { LIMIT_RECORD with reservedEndpoints := 2 } 1101 0].map
      (·.map fun _ => ()) =
    [.error .invalidConfiguration, .error .invalidConfiguration, .error .invalidConfiguration,
      .error .invalidConfiguration, .error .insufficientMemory, .error .insufficientMemory,
      .error .invalidConfiguration] ∧
  [validate { DEFAULT with processes := 0 }, validate { DEFAULT with threads := 0 },
      validate { DEFAULT with reservedProcesses := 2 }, validate { DEFAULT with reservedThreads := 2 }].map
      (·.map fun _ => ()) =
    [.error .invalidConfiguration, .error .invalidConfiguration, .error .invalidConfiguration,
      .error .invalidConfiguration]

/-! ## OBJ-R06: storage carved at boot -/

/-- **OBJ-R06, accepted.** Criterion: "for ... a record at the limits, the
boot takes exactly eight allocations with distinct owner identities and the
pages that the contract computes". The record at the limits with 4 CPUs and
the identities 11 to 18: one page for each pool, 1,024 pages of capability
tables, 8 of region tables and 2 of buffers, the identities in the order of
the table.
Feature: `krepi.kernel.object-table`. -/
def EightAllocations : Prop :=
  (Capacities.allocations ⟨LIMIT_RECORD, TABLE_POOL, 4⟩ SIZES ⟨11, 12, 13, 14, 15, 16, 17, 18⟩) =
    [⟨1, 11⟩, ⟨1, 12⟩, ⟨1, 13⟩, ⟨1, 14⟩, ⟨1, 15⟩, ⟨1024, 16⟩, ⟨8, 17⟩, ⟨2, 18⟩]

/-- **OBJ-R06, rejected.** Criterion: "the boot takes exactly eight
allocations ... and the pages that the contract computes". `ObjectTable::new`
refuses with `InvalidConfiguration` storage one slot short in each of the
five carved pools, so a table holds exactly the storage carved for its
capacities.
Feature: `krepi.kernel.object-table`. -/
def StorageOfAnotherSize : Prop :=
  [⟨1, 2, 1, 1, 1⟩, ⟨2, 1, 1, 1, 1⟩, ⟨2, 2, 0, 1, 1⟩, ⟨2, 2, 1, 0, 1⟩, ⟨2, 2, 1, 1, 0⟩].map
      (fun st => (ObjectTable.new (capsOf LIMIT_RECORD) 1 st).map fun _ => ()) =
    List.replicate 5 (.error .invalidConfiguration)

/-! ## OBJ-R07: metadata quotas -/

/-- **OBJ-R07, accepted.** Criterion: "the host tests of splits, returns and
the root's limits hold". `root_limits` of `processes=8 threads=16
endpoints=5 notifications=3 reserved_processes=1 reserved_threads=2
reserved_endpoints=1` with 100 and 50 pages: 7 child processes, the smaller
of the ordinary capacities 7 and 14, 4 endpoints and 3 notifications; and in
the composed layer the shares split to a child return to the root when it is
reaped: after the sequence of OBJ-R08 the root's limits are its starting
limits 3, 1, 2, 8 and 4.
Feature: `krepi.kernel.object-table`. -/
def RootLimitsAndReturns : Prop :=
  (capsOf ⟨8, 16, 5, 3, 1, 1, 1, 1, 2, 1, 0, 0⟩).rootLimits 100 50 = ⟨7, 4, 3, 100, 50⟩ ∧
  (((runAll (initOf KERNEL_RECORD) LIFE).table.slot? .process 3).map fun s =>
      SplitItem.all.map fun i => (s.record.get i.item).limit) = some [3, 1, 2, 8, 4]

/-- **OBJ-R07, rejected.** Criterion: "the quota steps of the frozen vectors
hold". `objects-1`: `check` of one child process of the record of the
kernel domain, at its limit, is `QuotaExceeded`; in the composed layer a
second endpoint of a root whose limit of endpoints is 1, and a child whose
share of committed pages exceeds the root's limit, are `QuotaExceeded`.
Feature: `krepi.kernel.object-table`. -/
def QuotaChecksRefuse : Prop :=
  QuotaRecord.zero.check .childProcesses 1 = .error .quotaExceeded ∧
  let s := runAll (initOf { DEFAULT with processes := 2, threads := 2, endpoints := 2, capabilitySlots := 8,
                                         reservedProcesses := 1, reservedThreads := 1,
                                         reservedEndpoints := 1 })
    [.bootRoot 8 4 0 0 false, .create ⟨1, 1, 1⟩ .endpoint .ordinary false]
  ((s.apply (.create ⟨1, 1, 1⟩ .endpoint .ordinary false)).map (·.map fun _ => ()) =
      some (.error .quotaExceeded)) ∧
  ((s.apply (.spawn ⟨1, 1, 1⟩ ⟨0, 0, 0, 9, 0⟩ 0 0 false)).map (·.map fun _ => ()) =
      some (.error .quotaExceeded))

/-! ## OBJ-R08: conservation -/

/-- **OBJ-R08, accepted.** Criterion: "a property test that starts from the
building of the object table and the boot of the root, over sequences of
creations, charges, splits, releases, returns and the destruction of a parent
with children, holds the two statements and the sum after every
write-back". The sequence `LIFE` from the state after `ObjectTable::new` of
`KERNEL_RECORD`: every transition succeeds, and the three statements of
Conservation hold in every state; at the end the root is the one process and
thread left, and the audit counters of the process pool count 3 occupied
and 2 released.
Feature: `krepi.kernel.object-table`. -/
def ConservationOnReachableStates : Prop :=
  allSucceed (initOf KERNEL_RECORD) LIFE = true ∧
  (∀ s ∈ statesOf (initOf KERNEL_RECORD) LIFE, s.UsagesOwned ∧ s.UsagesAllocated ∧ s.LimitsConserved) ∧
  let s := runAll (initOf KERNEL_RECORD) LIFE
  (s.table.counts .process, s.table.counts .thread, s.audit.process) = (⟨3, 1, 0⟩, ⟨3, 1, 0⟩, ⟨3, 2⟩)

/-- **OBJ-R08, rejected.** Criterion: "holds the two statements". A table of
`processes=2 threads=2` on which a pair is occupied without a charge, as
the vectors do (`Owners and charges`): the kernel domain owns the process
slot, its usage of child processes is 0, so neither statement holds.
Feature: `krepi.kernel.object-table`. -/
def OccupyAloneBreaksConservation : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 2, threads := 2 }
    let (t', a', _, _) ← pair t Audit.zero .ordinary .kernel false
    let s : Kernel := { Kernel.init t with table := t', audit := a' }
    pure (decide s.UsagesOwned, decide s.UsagesAllocated, s.table.ownedIn .process .kernel,
      (s.table.kernel.get .childProcesses).used)) : Except ObjectError _) = .ok (false, false, 1, 0)

/-! ## OBJ-R09: write-set transactions -/

/-- **OBJ-R09, accepted.** Criterion: "a write set of 64 items commits, and
the frozen vectors hold". A buffer of process slot 0, the counts of the
process pool and 62 keys of another component, 64 items, takes the
occupation of the slot and commits it; `objects-3`: after eight creations at
a fault-injection point, a pair commits with `1:0:1` and `2:0:1`, and the
audit count of occupied process slots is 1.
Feature: `krepi.kernel.object-table`. -/
def FullWriteSetCommits : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 2, threads := 2 }
    let ws ← WriteSet.empty.stageAll t
      ([Key.slot .process 0, Key.counts .process] ++ (List.range 62).map Key.other)
    let (ws, r) ← t.occupy ws 1 0 .kernel
    let (t', _) ← ws.commit t Audit.zero false
    pure (ws.entries.length, r, t'.counts .process)) : Except ObjectError _) = .ok (64, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩) ∧
  ((do
    let t ← tableOf { DEFAULT with processes := 2, threads := 2 }
    let (_, a, pr, tr) ← pair t Audit.zero .ordinary .kernel false
    pure (pr, tr, a.process.occupied)) : Except ObjectError _) = .ok (⟨1, 0, 1⟩, ⟨2, 0, 1⟩, 1)

/-- **OBJ-R09, rejected.** Criterion: "for each fault-injection point, an
operation that fails there leaves the table and the records as before".
`objects-3`: a creation of a pair at the fault-injection point is
`InjectedFault` and gives no table, so the counts stay `free=2 allocated=0
retired=0`; in the composed layer, the creation of a child and the reap of a
process at an armed point are `InjectedFault`; and a 65th key is
`WriteSetFull`.
Feature: `krepi.kernel.object-table`. -/
def FaultLeavesState : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 2, threads := 2 }
    pure ((pair t Audit.zero .ordinary .kernel true).map refsOf, t.counts .process, t.counts .thread)) : Except ObjectError _) =
    .ok (.error .injectedFault, ⟨2, 0, 0⟩, ⟨2, 0, 0⟩) ∧
  let s := runAll (initOf KERNEL_RECORD) (LIFE.take 4)
  ((s.apply (.spawn ROOT ⟨0, 0, 0, 0, 0⟩ 0 0 true)).map (·.map fun _ => ()) = some (.error .injectedFault)) ∧
  ((s.apply (.reap B ⟨2, 1, 1⟩ .ordinary true)).map (·.map fun _ => ()) = some (.error .injectedFault)) ∧
  ((tableOf DEFAULT).bind fun t => (WriteSet.empty.stageAll t ((List.range 65).map Key.other)).map
      fun _ => ()) = .error .writeSetFull

/-! ## OBJ-R10: no change on failure -/

/-- **OBJ-R10, accepted.** Criterion: "the frozen vectors hold without the
prototype's counts of failures". `objects-1` on `processes=3 threads=4
reserved_processes=1 reserved_threads=1`: a creation at a fault-injection
point, two ordinary pairs, a refused third, a control pair, the release of
the two ordinary pairs, and a new ordinary pair with its release: the audit
counters count 4 occupied and 3 released slots of each pool, the committed
operations only.
Feature: `krepi.kernel.object-table`. -/
def OnlyCommitsCounted : Prop :=
  ((do
    let t ← tableOf { DEFAULT with processes := 3, threads := 4, reservedProcesses := 1,
                                   reservedThreads := 1 }
    let a := Audit.zero
    let refused₁ := (pair t a .ordinary .kernel true).map fun _ => ()
    let (t, a, p₀, t₀) ← pair t a .ordinary .kernel false
    let (t, a, p₁, t₁) ← pair t a .ordinary .kernel false
    let refused₂ := (pair t a .ordinary .kernel false).map fun _ => ()
    let (t, a, _, _) ← pair t a .control .kernel false
    let (t, a) ← releasePair t a p₀ t₀
    let (t, a) ← releasePair t a p₁ t₁
    let (t, a, p₂, t₂) ← pair t a .ordinary .kernel false
    let (_, a) ← releasePair t a p₂ t₂
    pure (refused₁, refused₂, a.process, a.thread)) : Except ObjectError _) =
    .ok (.error .injectedFault, .error .poolExhausted, ⟨4, 3⟩, ⟨4, 3⟩)

/-- **OBJ-R10, rejected.** Criterion: "for each error of the contract, a call
that gives it leaves every field compared before and after unchanged". On
the state after the first three transitions of `LIFE`, six transitions that
fail, each with another error of the composed layer: `WrongPool`,
`StaleReference`, `QuotaExceeded`, `PoolExhausted`, `InvalidState` and
`InjectedFault`; the state after a sequence of charges and credits of a committed
page of `A` with them interleaved is the state after the sequence without
them, every field and counter included.
Feature: `krepi.kernel.object-table`. -/
def FailuresLeaveNoTrace : Prop :=
  let s := runAll (initOf KERNEL_RECORD) (LIFE.take 3)
  let bad : List Action :=
    [.create ⟨2, 3, 1⟩ .endpoint .ordinary false, .create ⟨1, 3, 2⟩ .endpoint .ordinary false,
      .create A .endpoint .ordinary false, .create ROOT .endpoint .control false,
      .reap A ⟨2, 3, 1⟩ .ordinary false, .spawn A ⟨0, 0, 0, 0, 0⟩ 0 0 true]
  bad.map (fun a => (s.apply a).map (·.map fun _ => ())) =
    [some (.error .wrongPool), some (.error .staleReference), some (.error .quotaExceeded),
      some (.error .poolExhausted), some (.error .invalidState), some (.error .injectedFault)] ∧
  let good : List Action :=
    [.charge, .credit, .charge, .credit, .charge, .credit].map (.count A .committedPages 1 · false)
  runAll s ((bad.zip good).flatMap fun (b, g) => [b, g]) = runAll s good

end Krepi.SpecTests.Objects
