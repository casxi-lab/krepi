---
targets:
  - objects
planned: []
---

# Objects proof path

The proof path of the `objects` component: the target that is to refine the
[specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The target is registered in `verification/targets.json` as a
formal target, with its roots, the functions that it proves and reaches,
its obligations, its proof modules and its mutants in one part
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its
properties and its specification tests, are registered in
[`verification/statements.json`](../../../../verification/statements.json)
and proved below
[`verification/Krepi/Proofs/Objects/`](../../../../verification/Krepi/Proofs/Objects/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the structural invariants that they need as hypotheses
([premises](#premises)). The composed layer of the specification, on whose
reachable states Conservation is stated ([Kernel](specification.md#kernel)),
is not a target: no function of this component implements its transitions,
which the composing components implement, so it has no root, no mutant and
no refinement here.

## Targets

### objects

| Field | Value |
| --- | --- |
| Name | `objects`, formal |
| Module | `Objects`, the namespace of the generated definitions |
| Feature | `krepi.kernel.object-table`, the [object table](../../../features/kernel/object-table.md), whose `theorems` are the refinement theorems of the roots |
| Entries | The 8 rows of the [entry table](contract.md#entry-points), lines 93 to 100 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO; the row of line 101, the accessors that only the capabilities component calls, is outside the target ([open obligations](contract.md#open-obligations)) |
| Roots | The 19 functions that the rows name, below |
| Budget | One part, with a budget of 1,020 s ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name, in the crate `krepi_kernel` of the root package and its module
`objects` ([extractability](contract.md#extractability)). A short name in a
row is a function of the nearest type named before it in the same row, so
`charge` to `start_root` of line 98 are functions of `QuotaRecord`, and
`commit` and `discard` of line 99 of `WriteSet`. The value types, such as
`ObjectRef`, `ObjectOwner`, `Capacities` and the error type, and the
constants, such as `WRITE_SET_CAPACITY` and the owner identities, are not
roots: the extraction reaches them through the functions that use them.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 93 | 3 | `krepi_kernel::objects::validate_capacities`, `krepi_kernel::objects::Capacities::allocations`, `krepi_kernel::objects::Capacities::root_limits` |
| 94 | 1 | `krepi_kernel::objects::ObjectTable::new` |
| 95 | 1 | `krepi_kernel::objects::ObjectTable::resolve` |
| 96 | 1 | `krepi_kernel::objects::ObjectTable::choose` |
| 97 | 2 | `krepi_kernel::objects::ObjectTable::occupy`, `krepi_kernel::objects::ObjectTable::release` |
| 98 | 6 | `krepi_kernel::objects::QuotaRecord::check`, `krepi_kernel::objects::QuotaRecord::charge`, `krepi_kernel::objects::QuotaRecord::credit`, `krepi_kernel::objects::QuotaRecord::split`, `krepi_kernel::objects::QuotaRecord::merge`, `krepi_kernel::objects::QuotaRecord::start_root` |
| 99 | 3 | `krepi_kernel::objects::WriteSet::stage`, `krepi_kernel::objects::WriteSet::commit`, `krepi_kernel::objects::WriteSet::discard` |
| 100 | 2 | `krepi_kernel::objects::ObjectTable::counts`, `krepi_kernel::objects::QuotaRecord::usage` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the premises below that its inputs need, the function returns the
value that its specification gives, for a write entry the buffer, the
records or the table after it, related to it by the representation of the
value types, or fails with the error that its specification gives in the
same order, and that a failure returns nothing else and writes nothing;
`commit` empties its buffer in both outcomes, as the contract states.
This is the part of the property that a failure changes nothing that the
code must show; the specification states the rest by the type of its
results and `FaultInjection` ([properties](specification.md#properties)).
Three theorems state more than their specification gives. That of
`Capacities::allocations` also states that the eight owner identities, the
constants of the module that its allocations carry, are nonzero and differ
from each other (`ownerIds.Valid`), as
[storage carved at boot](contract.md#storage-carved-at-boot) requires.
Those of `ObjectTable::new` and `WriteSet::commit` also state the count of
capabilities of each slot, a field of the capabilities component that the
representation leaves out: `ObjectTable::new` gives every count 0
(`CapsZero`), and `commit` gives the count 0 to a slot of a carved pool
that it writes back not allocated and keeps every other count, that of the
device directory among them (`CapsFrame`).
`ObjectTable::new`, `choose`, `stage` and `commit` hold loops and are proved
to return as well, since Aeneas translates a loop as a function that may
diverge. The refinement theorems lie below
`Krepi.Proofs.Objects.Refinement`, in four modules, `Capacities`, `Table`,
`Quota` and `WriteSet`, that restate theorems about the generated
functions that eight other modules prove, so that the build of a mutant
fails in those eight modules, and the modules that import a module that
fails are not built. Each obligation holds the refinement theorem of its
root and the theorems that its proof uses and that name a generated
definition, directly or through a definition of the statements such as
`sizes` and `ownerIds`: the triples and the lemmas about generated
constants, each in the first obligation in the order of the roots whose
proof uses it; the 12 modules that hold them are the proof modules of the
target. The other 7 modules of `Krepi.Proofs.Objects.Refinement` state
lemmas about the specification alone and do not import the generated
definitions.

### Premises

The refinement theorems take these hypotheses where a function needs them.
Each is an invariant of the specification
([invariants](specification.md#invariants)), a rule that the boot wiring or
a caller keeps, a representation of a value of the code, or the platform of
the extraction. The translation does not show which module may build a
value, so the
[compile-time guards](#compile-time-guards) make each premise of a value
true of every value that another module holds. Conservation is not a
premise: it is a statement of the composed layer, which no entry reads.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The table keeps `ObjectTable.WellFormed`: capacities that passed checks 2 to 4, pool numbers that fit, each pool of exactly its capacity with counts that tally its slots, and the device directory | `ObjectTable::new` (`NewWellFormed`) | `commit` of a buffer whose copies fit (`CommitWellFormed`) | `CountsAddUp` and the properties of the table that take it; `WriteSet.Fits` states it of the table that a write-back gives. No refinement theorem takes it: `resolve` and `choose` compare a slot number with the capacity of its pool and with the length of its slice before they read the slot, `counts` reads only the counts of its pool, and `stage` copies an item as `resolve` reads a slot |
| The buffer of the executing CPU keeps `WriteSet.WellFormed` and `WriteSet.Fits` over the table: at most $W$ distinct keys, each with a copy of its kind, whose write-back gives a well-formed table | The empty buffer, `len` 0, that the zeroed storage of the write-set buffers holds by its C layout, which the boot wiring zeroes and the adapter lends ([open obligations](contract.md#open-obligations)), and that `discard` and `commit` leave (`DiscardWellFormed`) | `stage`, `occupy` and `release` (`StageWellFormed`, `StageFits`, `OccupyWellFormed`, `OccupyFits`, `ReleaseWellFormed`, `ReleaseFits`) | `occupy` and `release`, whose changed copy is the one copy of its key and whose changed counts tally the slots of their pool, so they fit 64 bits; `commit`, which compares each slot with its slot in the table before the commit and whose write-back gives a well-formed table |
| A buffer of the code holds at most $W$ keys: its `len` is at most $W$, and its first `len` keys and copies stand for the buffer of the specification (`WriteSetRepr`) | The empty buffer, `len` 0, that the zeroed storage of the write-set buffers holds by its C layout, which the boot wiring zeroes and the adapter lends ([open obligations](contract.md#open-obligations)) | `stage`, which adds a key only when `len` is less than $W$; `occupy` and `release`, which change only copies below `len`; `commit` and `discard`, which set `len` to 0; the private fields of `WriteSet`, which no other module writes ([guard 1](#compile-time-guards)) | `stage`, `occupy`, `release` and `commit`, which read the keys and copies below `len`, `stage` counting its room by `len` |
| The buffer is empty when an entry of the core starts, and the copies that it holds were staged from the table of the same transaction | `discard` and `commit`, which empty it in both outcomes; the composing entry, which stages its keys after its checks | The token of the state in the write set, held from the checks to the write-back ([write-set transactions](contract.md#write-set-transactions)) | `commit`, through `WriteSet.WellFormed` and `WriteSet.Fits` over the table that it takes, the table of the same transaction |
| A quota record keeps `QuotaRecord.WithinLimits` | The record of 0 of `ObjectTable::new` and the starting state that `occupy` writes (`StartWithinLimits`) | `charge`, `credit`, `split`, `merge` and `start_root` (`ChargeWithinLimits` to `StartRootWithinLimits`) | `Kernel.RecordsWithinLimits` of the composed layer and the preservation statements, which take it of their records. No refinement theorem takes it: the entries compare a sum with a limit as the room that the limit leaves and check every result that could leave 64 bits |
| A `Capacities` is one that `validate_capacities` gave | `validate_capacities` | The capacities are read-only after the checks | `allocations` (`Validated`), on whose capacities the pages of each allocation fit 64 bits. `root_limits` gives its limits for any capacities, and `ObjectTable::new` the table or the error of its specification |
| The pages for other holders that the boot wiring passes are the root's private allocation and the page pool with its frame metadata | The boot wiring, from the entries that `Directory::parse` checked and the `Config` of `vm::check_config`, which run before `validate_capacities` ([capacity record](contract.md#capacity-record)) | - | Check 5; no registered theorem states the sum ([not proved](#not-proved)) |
| The fault-injection point is armed only in a test build | The type of the argument of `commit` ([guard 3](#compile-time-guards)) | - | No refinement theorem: that of `commit` holds at every point, and a production build passes the unarmed point, `FaultPoint::NONE` |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement theorem | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | Every refinement theorem: it does not restrict the inputs, it names the platform of the contract and of the extraction |
| Each shared field is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU holds it | The caller ([state fields](contract.md#state-fields)) | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Objects.Tokens` |

The premises of the table, of the buffer and of the records are connected
only through `commit`, which writes the copies of the buffer into the
table; no premise names a value of another component.

### Compile-time guards

Premises that the translation does not show are fixed when the code
compiles ([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case that the `subset` step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)):

1. **Private fields.** `Capacities`, `ObjectTable`, `WriteSet` and
   `QuotaRecord` keep their fields private to the module, so that only the
   functions of the premises build them: a `Capacities` only
   `validate_capacities`, a table only `ObjectTable::new`, a buffer no
   function of the module (the boot wiring zeroes its storage, which by its
   C layout is then an empty buffer, and the adapter lends it), and a
   record only the table and `occupy`; another module reads a record with
   `usage` and changes it only through the entries on the copies. The case
   for each type writes a struct literal of it in another module and
   expects `E0451`. `ObjectRef` and `ObjectOwner` carry no invariant, since
   `resolve` and `release` check every reference ([identities and
   generations](contract.md#identities-and-generations)), and the slots and
   counts are values that only the entries change.
2. **No duplication.** `ObjectTable` and `WriteSet` implement neither
   `Clone` nor `Copy`, by the assertion of rule 6: "no operation copies the
   whole kernel state"
   ([write-set transactions](contract.md#write-set-transactions)), and the
   buffer of a CPU has a single owner that lends it by `&mut`
   ([state fields](contract.md#state-fields)), so a second buffer for a CPU
   or a copy of the table would let two write-backs diverge. With guard 1,
   the buffer that an entry gets is the one that the adapter lends. The case
   for each type derives `Clone` and expects `E0283`. A slot, the counts
   and a record are copied into the buffer by `stage` and may be `Copy`.
3. **Fault injection in test builds alone.** The argument of `commit` that
   selects a fault-injection point is a type of the module with a private
   field and the public constant of no point; the function that gives an
   armed point is defined in the module's `#[cfg(test)]` module, the one
   `cfg` that rule 7 allows, so a production build has no injection point
   ([failures of the write phase](contract.md#write-set-transactions)). The
   case calls that function from the code of the module outside the test
   module and expects `E0599`.

The `subset` step also checks the module mechanically for `static mut`,
interior mutability and `cfg` outside its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
so the per-CPU buffer comes in by `&mut` alone, and the contract places the
lending of the buffer and the forming of the slices in adapters of the
architecture and board crates, so the module has no `unsafe` code and no
assembly ([extractability](contract.md#extractability)).

### Cluster and budget

The target reaches no function of another component and cuts none, and
none of its premises names a value of another target, so it forms a
cluster alone. The composing components call its entries and are to take
its theorems as premises of their own targets; the gate does not check
premises yet ([proof targets](../../../formal-verification.md#proof-targets)).

Budget and parts: the gate runs the 22 registered mutants of the target in
one part, a job with its own budget
([shards and merge](../../../formal-verification.md#shards-and-merge)),
which extracts the target, builds its proofs, runs its mutants and
concludes the target. The budget of a part is 1.5 times the most seconds
that the part took in three runs on the standard runner, rounded up to a
minute, at most 1,800 s and at least 1.25 times those seconds, and the
parts of a target have at most 7,200 s in all. The number of parts is the
least for which no part takes more than 1,440 s. Here the three runs were
the three attempts of one run of the gate on the standard runner, in which
the part took 633 s, 631 s and 649 s, so it has a budget of 1,020 s.
The lane `objects` holds the modules of the statement side and the proof
modules of the component, with the budget of 2,400 s; in the same attempts
it took 555 s, 546 s and 527 s. The replay of the 224 cases of the
vector file takes 2 to 5 s on a Darwin host, a separate run of
`cargo xtask formal vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The zeroing of the storage, the lending of
the buffer and the forming of the slices are adapters, open obligations,
not trusted items ([unclosed dependencies](#unclosed-dependencies)).

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses of the specification,
  the proofs of its tests and `ownerIds_valid` use `decide +kernel`, which
  the kernel checks, and the proofs use no native decision and no axiom of
  the Aeneas library that `tcb.json` would have to admit.
- **Derived methods.** The extraction translates the `clone` that
  `#[derive(Clone)]` defines for `ItemQuota`, which the repeat
  `[NO_ITEM_USAGE; ITEMS]` of the empty quota record reaches through its
  `Clone` bound and which no function of the module calls; the generated
  repeat copies the value without it. The target lists it in `derived`, and
  it stays unverified. The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of keys or references: it compares keys
  and references field by field with `match`.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes). Each library item below would otherwise be
  reached as an external declaration without a model, on which no result
  could be proved
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| `u32::from_le_bytes`, `slice::get` with a range, `TryInto` of a slice | The decoding of the 48 bytes of the record | Code shape 3 |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The search of `choose`, the keys of `stage` and the write-back of `commit` | Code shape 4 |
| `Option` and `Result` combinators that take closures | The copies of the buffer and the checks of a reference | Code shape 5 |
| `Vec` and the other collections of `alloc` | The buffer and the pools | Code shape 5 |
| `core::cmp::min`, `div_ceil` | The root's limits and the pages of an allocation | Code shape 3 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations): the adapter of the
architecture crate that lends the write-set buffer of the executing CPU and
the board's zeroing of the storage carved at boot and its forming of the
slices of that storage. The boot wiring of the board crate, which runs
check 1, `vm::check_config`, `validate_capacities` and check 6 in their
order, computes the pages for other holders and carves the eight
allocations from the page ownership table, is code of the board crate,
with the forming of the slices; the proof of the boot and board assembly,
the kernel boot and initialization code and the unsafe sites carries it by
release 0.2. Its `unclosed` is empty: it proves every function that it
reaches, it cuts no function, and it reaches no function of another
component.

The composed layer of the specification is refined by no target of this
component. The sequential composition of its transitions by the composing
components, creation, lifecycle and capabilities with the VM component, is
the proof of object lifetimes, waits and sequential composition, by
release 0.2, and the specifications of those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target registers 22 mutants, 1 to 3 for each row of the entry table,
among them one of each class of the defects that the owner and capacity
vectors froze: an owner missing or beyond its pool
(`resolve-unchecked-index`), an owner key of another generation that is
accepted (`resolve-ignores-generation`), and a pool of no slot
(`zero-capacity-accepted`, `resolve-bound-inclusive`). The fourth
class, a CPU number outside its array that panics, does not apply: no entry
of the component takes a CPU number, since the per-CPU buffer comes in by
`&mut`, and `smp-1` to `smp-3` are not applicable
([vector disposition](specification.md#vector-disposition)). Each mutant is
registered with its file, the text that it finds and replaces, the part
that runs it ([cluster and budget](#cluster-and-budget)) and the theorems
of which one must fail: the refinement theorem of the function that it
names and the theorems of that proof whose statement or proof names a
definition that Aeneas generated for the function that the edit changes,
or that state the part of its body that the edit changes, as
`release_live_spec` and `release_write_spec` state the checks and the
write of `release_copies` ([obligations](#objects)); a theorem that only
uses an auxiliary proof that Aeneas generated beside a function does not
count. An edit that removes the only call of a function also fails the
theorems about that function and about the functions that only it calls,
which the extraction then no longer reaches, such as the triples of
`only_tables` and `unused` for `release-process-with-usage` and of
`holds_split_usage` and `used` for `merge-with-usage`; they are not named.
The table describes the edit. In a table that
`ObjectTable::new` built, the slice of each carved pool has the length of
its capacity, and `slot_in` compares the slot number with that length
before it reads a slot, so a slot number at or beyond the capacity finds no
slot there even without the comparison with the capacity.
`resolve-unchecked-index` and `resolve-bound-inclusive` therefore change
the result through the device directory alone, the one pool whose single
slot the table holds as a field: a reference of the directory with a slot
number of 1 or more (`resolve-unchecked-index`), or of 1
(`resolve-bound-inclusive`), and the generation of its slot resolves
instead of failing with `StaleReference`.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `zero-capacity-accepted` | 93 | Check 2 admits a process capacity of 0 | Refinement of `objects::validate_capacities` |
| `check-five-without-others` | 93 | Check 5 leaves out the pages for other holders | Refinement of `objects::validate_capacities` |
| `root-limits-full-capacity` | 93 | `root_limits` gives the capacity of a pool instead of its ordinary capacity | Refinement of `Capacities::root_limits` |
| `new-pool-numbers-wrap` | 94 | `ObjectTable::new` admits a first pool number whose five successors do not fit 64 bits | Refinement of `ObjectTable::new` |
| `new-directory-free` | 94 | `ObjectTable::new` leaves the slot of the device directory free | Refinement of `ObjectTable::new` |
| `resolve-unchecked-index` | 95 | `resolve` reads the slot without comparing the slot number with the capacity, so a slot number of 1 or more of the device directory resolves instead of `StaleReference` | Refinement of `ObjectTable::resolve` |
| `resolve-ignores-generation` | 95 | `resolve` accepts an allocated slot of another generation | Refinement of `ObjectTable::resolve` |
| `resolve-bound-inclusive` | 95 | `resolve` compares the slot number with the capacity by `>` instead of `>=`, so slot 1 of the device directory resolves instead of `StaleReference` | Refinement of `ObjectTable::resolve` |
| `choose-control-ordinary-first` | 96 | A control allocation searches the ordinary range before the reserved tail | Refinement of `ObjectTable::choose` |
| `choose-retired-as-free` | 96 | `choose` takes a retired slot of the process pool as free | Refinement of `ObjectTable::choose` |
| `choose-ordinary-into-tail` | 96 | An ordinary allocation takes a slot of the reserved tail when its range is full | Refinement of `ObjectTable::choose` |
| `occupy-allocated-slot` | 97 | `occupy` does not check that the slot is free | Refinement of `ObjectTable::occupy` |
| `release-generation-wraps` | 97 | A release at $2^{64} - 1$ frees the slot at generation 0 instead of retiring it | Refinement of `ObjectTable::release` |
| `release-process-with-usage` | 97 | `release` of a process slot does not check its quota record | Refinement of `ObjectTable::release` |
| `charge-control-bounded` | 98 | A control charge is checked against the limit | Refinement of `QuotaRecord::charge` |
| `split-share-beyond-left` | 98 | `split` compares the share with the limit instead of the limit less the ordinary usage | Refinement of `QuotaRecord::split` |
| `merge-with-usage` | 98 | `merge` does not refuse while a usage of the child is not 0 | Refinement of `QuotaRecord::merge` |
| `stage-replaces-copy` | 99 | `stage` of a key that the buffer holds replaces its copy | Refinement of `WriteSet::stage` |
| `stage-capacity-off-by-one` | 99 | The room check passes a buffer of $W$ keys, which then fails at the write beyond it | Refinement of `WriteSet::stage` |
| `commit-retire-uncounted` | 99 | `commit` counts no release for a copy of a retired slot over an allocated one | Refinement of `WriteSet::commit` |
| `counts-retired-as-free` | 100 | `counts` gives the retired slots of a pool among its free ones | Refinement of `ObjectTable::counts` |
| `usage-without-control` | 100 | `usage` gives the control usage as 0 | Refinement of `QuotaRecord::usage` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each makes the specification
stronger than the contract, so that the implementation no longer refines
it, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| `Capacities.check5` requires the sum of its pages to be below the free pages instead of at most | The refinement theorem of `objects::validate_capacities` fails on a record whose pages fit exactly; so do the witness `validateCapacitiesOk` and the specification test `ChecksAcceptLimits` |
| The frame of `WriteSet.stage`: a key that the buffer holds already takes the copy of the table again | The refinement theorem of `WriteSet::stage` fails on a key staged, changed by `occupy` and staged again, whose copy the implementation keeps |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules: `validate_capacities(bytes,
   free, table_pool, cpus, others)`, the pages for other holders a `u64`
   that the boot wiring computes; `choose` and `occupy` take a pool number,
   `counts` a pool; `occupy` and `release` take the table by `&` and the
   buffer by `&mut`, and the quota entries the records of the copies.
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write and returns `Result` with one
   error enumeration named after the contract's variants, propagated with
   `?` without a conversion (`error-conversion`); no enumeration that the
   extraction of this target reaches has the name of an enumeration of
   another target, as `ObjectOwner` differs from the `Owner` of the page
   tables
   ([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets),
   `r6-same-enum-name`), and keeping the imports of the two targets apart
   is not enough, since the merge of the gate checks the public constants
   of the base rounds of all lanes together
   ([shards and merge](../../../formal-verification.md#shards-and-merge)).
3. **Checked and exact arithmetic.** The record is decoded by shifts and
   `|` on its bytes, read by index after a check of its length
   (`arithmetic`, `trim-by-index`). The successors of the first pool
   number, the generation after a release, the control usage, the child's
   limit of `split` and the parent's limits of `merge` use `checked_add`
   taken apart with `match`, the overflow giving the error of the
   specification (`checked`); the pages of check 5 are summed with
   `checked_add` and `checked_mul`, an overflow being `InsufficientMemory`,
   since the exact sum then exceeds the free pages. A rounding up to pages
   and the smaller of two values are written with `/`, `%` and `if`, not
   with a function of the library. The audit counters use `wrapping_add`.
4. **Index loops, one loop per function.** The slots of a range, the keys
   of the buffer and its items are walked by index loops, not by iterator
   adapters or `for` loops (R2, `index-loop`, `slices`). `choose` searches
   the reserved tail and then the ordinary range with one helper of one
   loop called twice, after its checks (`split-loop`,
   `checks-before-loop`, `returns-then-helper`); `unwrap` is not used in a
   loop (`unwrap-in-loop`).
5. **No closures, no allocation.** `match` takes the place of combinators
   with closures, and no function takes a callback
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`). The buffer is an array of $W$ keys and copies with
   a count (`const-generic`, `const-array-repeat`), a key and a copy are
   enumerations, and the state of a slot, an enumeration field of an
   element of a pool, is passed by value to the function that matches on
   it (`element-enum-by-value`; `element-enum-match` is rejected). The pools
   are the slices of the carved storage that `ObjectTable::new` takes
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)).
   The table holds a mutable slice for each pool, and the entries that
   take it by `&` hold no branch: `resolve`, `choose` and
   `WriteSet::stage`, which read its slots after checks, pass a view of it,
   its fields copied and its slices reborrowed shared, to private functions
   that hold their checks; `occupy` and `release` pass copies of its
   fields; and `ObjectTable::new` takes the storage by value and compares
   the lengths of its slices as values (`table-of-mut-slices`;
   `shared-table-read`, `shared-table-join` and `shared-storage-lengths`
   are rejected,
   [constructs the tools do not support](../../../conventions/provable-subset.md#constructs-the-tools-do-not-support)).
6. **One shape for every board.** The capacities, the sizes and the number
   of CPUs are values, not a `cfg`
   ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`); the only `cfg` is the test module of guard 3, and the
   module has no interior mutability
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
7. **Bounded loops.** Every loop is bounded by the
   [work bounds](contract.md#work-bounds) of its entry: `choose` by the
   slots of one pool, `stage` by $W$ keys, `commit` by $W$ items, and
   `ObjectTable::new` by the slots of its pools at boot
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)).

The qualification cases cover these shapes, the slices held by the table
with `table-of-mut-slices` and the buffer of enumerations with data in
the C layout with `repr-c-enum-buffer`, and three cases record shapes of
the module that the list above does not name: `generation-handle`, the
handle of a pool, a slot and a generation in the C layout that `resolve`
checks against a pool of mutable slices through a view;
`nested-enum-payload`, the state of a slot whose allocated variant carries
an owner that is itself an enumeration with data, which `occupy` writes
and `resolve` reads through two levels of `match`; and
`loop-through-mut-table`, the write-back of `commit`, a loop over the keys
of the buffer that writes each copy through the table held by `&mut` and
counts it. A shape of the implementation that no case records gets a case
of its own before the code that has it merges.

## Not proved

- **Conservation in the code.** The refinement theorems relate each entry
  to its specification; Conservation is a statement of the composed layer
  of the specification, and that the composing components compose the
  entries as its transitions do is the proof of sequential composition
  ([unclosed dependencies](#unclosed-dependencies)). Until the
  specifications of the capabilities, creation, VM and lifecycle
  components align with it, the abstract counts of the three counted items
  stand for what the capabilities and VM components count.
- **The boot.** The order of the checks of the capacity record, the
  report of each of their errors with the component whose check gives it,
  the pages for other holders that check 5 takes, the carving of the eight
  allocations, the extents that they add and the forming of the slices are
  the boot wiring's; no theorem of this target states them, and the QEMU
  boot and the host tests of the contract show them.
- **The capability entries.** The representation does not read the slice
  of the capability tables, and `CapsZero` and `CapsFrame` constrain only
  the counts of capabilities. No theorem of this target states that
  `commit` writes each copy of an entry in the buffer back to its slot and
  to no other entry, or that `ObjectTable::new` leaves the entries as the
  boot wiring passes them ([write sets](contract.md#write-set-transactions));
  the proof of object lifetimes, waits and sequential composition carries
  them by release 0.2.
- **The fault-injection points.** The specification has one point at
  `commit` and at each transition; which points the implementation names
  in its test builds, at most ten, and that each stops the write phase
  before any write-back, is shown by the host tests of the write sets.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  each entry; the refinement theorems show that each function returns, and
  no theorem states the number of its steps or its time.
- **Concurrency.** The tokens of the shared fields are held by one CPU at a
  time, and with one CPU by the executing CPU; the transactions of
  `Krepi.Spec.Objects.Tokens` are sequential, and no theorem states the
  order in which several CPUs take a token or the publication of the audit
  counters with Release and Acquire.
