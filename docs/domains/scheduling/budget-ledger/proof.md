---
targets:
  - budget-ledger
planned: []
---

# Budget-ledger proof path

The proof path of the `budget-ledger` component: the target that is to
refine the [specification](specification.md) of the [contract](contract.md),
the premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The target is registered in `verification/targets.json` as a
formal target, with its roots, the functions that it proves and reaches,
its obligations, its proof modules and its mutants in one part
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them those of its composed layer, are
registered in
[`verification/statements.json`](../../../../verification/statements.json)
and proved below
[`verification/Krepi/Proofs/BudgetLedger/`](../../../../verification/Krepi/Proofs/BudgetLedger/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)). The composed layer of the specification, on whose
reachable states Conservation and the holdings by class are stated
([Composed](specification.md#composed)), is not a target: no function of
this component implements its transitions, which the composing components
implement, so it has no root, no mutant and no refinement here.

## Targets

### budget-ledger

| Field | Value |
| --- | --- |
| Name | `budget-ledger`, formal |
| Module | `BudgetLedger`, the namespace of the generated definitions |
| Feature | `krepi.kernel.scheduling`, [scheduling and budgets](../../../features/kernel/scheduling.md), whose `theorems` are the refinement theorems of the roots |
| Entries | The 9 rows of the [entry table](contract.md#entry-points), lines 94 to 102 of the contract: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO and no entry has an effect on another component ([open obligations](contract.md#open-obligations)) |
| Roots | The 9 functions that the rows name, below |
| Budget | One part, with a budget of 720 s ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry
table name, in the crate `krepi_kernel` of the root package and its module
`ledger` ([extractability](contract.md#extractability)): its `start_from`.
The value types `Parameters`, `Ledger`, `LedgerError`, `Class` and
`Record` are not roots: the extraction reaches them through the functions
that use them.
`ledger::admit` is one function with the two forms of the specification,
the admission of the root and of a thread, and `ledger::replenish` one
function whose target is a thread or a class ([code shape 1](#code-shapes)).

| Line | Functions | Roots |
| ---: | ---: | --- |
| 94 | 1 | `krepi_kernel::ledger::Ledger::new` |
| 95 | 1 | `krepi_kernel::ledger::admit` |
| 96 | 1 | `krepi_kernel::ledger::release` |
| 97 | 1 | `krepi_kernel::ledger::charge` |
| 98 | 1 | `krepi_kernel::ledger::replenish` |
| 99 | 1 | `krepi_kernel::ledger::lend` |
| 100 | 1 | `krepi_kernel::ledger::withdraw` |
| 101 | 1 | `krepi_kernel::ledger::available` |
| 102 | 1 | `krepi_kernel::ledger::cpu_time` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the premises below that its inputs need, the function returns the
value that its specification gives, for a write entry the records, class
ledgers and unallocated holdings of the copies after it, related to them by
the representation of the value types, or fails with the error that its
specification gives in the same order, and that a failure returns nothing
else and writes nothing of the ledger or its copies. A write entry stages
its keys before its checks, so the buffer that it returns, on a failure as
well, is the buffer that it received with those keys staged by `stage`,
the items that it held kept, each key and each copy (`Staged`); the
composer discards it with a failed operation. The theorem of a write entry
also states what a success does to the parts of the ledger that the
representation does not read (`Frame`), on which the next entry of the
write set and `Ledger::discard` rely. `admit` refines `State.admitRoot` for
its first form and `State.admit` for its second. No function of the module
that a root reaches loops: the two loops of the module, the write-back and
the drop of the copies, belong to `Ledger::commit` and `Ledger::discard`,
which no root reaches. The write entries reach one loop, that of
`WriteSet::position` of the objects component through `stage`, over at
most `WRITE_SET_CAPACITY` keys of the buffer, whose termination the target
proves with `stage` ([cluster and budget](#cluster-and-budget)).

The refinement theorems lie below `Krepi.Proofs.BudgetLedger.Refinement`,
in five modules, `Ledger`, `Admission`, `Charge`, `Replenish` and
`Lending`, that restate theorems about the generated functions that eight
other modules prove, so that the build of a mutant fails in those eight
modules, and the modules that import a module that fails are not built.
Each obligation holds the refinement theorem of its root and the public
theorems that its proof uses and that name a definition that Aeneas
generated for a function or a constant, directly or through a definition of
the statements or of the proof modules, each in the first obligation in the
order of the roots whose proof uses it, 130 theorems in all. Each of the 90
functions that the extraction reaches, 71 of the module and 19 of the
objects component, has a theorem of its own among them, which states its
result on every path, also on those that no root reaches under its
premises: `slot_of_spec` for the errors of a resolution that `resolve` does
not give for the kind thread, `set_record_spec` and `record_at_spec` for
every slot number, and the theorems of the functions of the objects
component for every pool, every kind of object and every kind of key. The
13 modules that hold these theorems are the proof modules of the target.
The other modules below `Krepi.Proofs.BudgetLedger` prove the statements of
the specification and do not import the generated definitions.

### Premises

The refinement theorems take these hypotheses where a function needs them.
Each is an invariant of the specification
([invariants](specification.md#invariants)), a rule that a caller keeps,
a representation of a value of the code, or the platform of the
extraction. The translation does not show which module may build a value,
so the [compile-time guards](#compile-time-guards) make each premise of a
value true of every value that another module holds. Each theorem takes
only what its proof uses, and the last column says where no refinement
theorem takes a rule that the state keeps. Conservation and the holdings by
class are not premises: they are statements of the composed layer, which no
entry reads.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The period is at least 1 tick and, for `available`, below $2^{62}$ ticks, of `Ledger.WellFormed`, which also bounds the caps and the margin by the period | `Ledger::new` (`NewWellFormed`); the ledger of a CPU has a single owner that never changes ([state fields](contract.md#state-fields)) and passed the checks of [Classes](contract.md#classes), so with guards 1 and 2 every ledger is one that `Ledger::new` returned | No entry writes the period, the caps or the margin | `admit`, `release`, `charge`, `replenish` and `available`, whose period index divides by the period, and the bound $2^{62}$ `available`, whose end of the period then fits 64 bits. No refinement theorem takes the bound of the caps and the margin: where the closed form of a charge subtracts a cap from the period, the code and the specification both give 0 for a larger cap |
| The premises of time: the time does not decrease within a boot and stays below $2^{63}$, `since` is not later than `now`, and the dispatches of one CPU do not overlap | The architecture crate, which reads the counter once on entry to a transition ([Terms](contract.md#terms)); the scheduler, which keeps the start of the current dispatch | - | `charge`, which takes `since` at most `now`, and `available`, which takes `now` from the epoch to below $2^{63}$. `admit`, `release` and `replenish` take no premise of time: a time before the epoch has the period index 0 in the code and in the specification. That the dispatches do not overlap gives the next row |
| When `charge` runs, the `spent` of the record of the owner of the context, that of the class ledger of its class and the `cpu` of the thread that ran are at most `since` less the epoch, a part of the bounds of the state at `since`, `State.Bounded` | The state after `Ledger::new` (`InitBounded`); at `since`, the scheduler, whose dispatches of one CPU do not overlap, so no charge has reached these items after `since` | Each write entry under the premises of time (`AdmitRootBounded` to `WithdrawBounded`) | `charge`, whose sums and products are then at most `now` ([No overflow](contract.md#replenishment)). No other refinement theorem takes a bound of the state: bringing up to date only lowers a `spent`, and a product of boundaries and a budget beyond 64 bits gives 0 |
| The stamps of the record of the owner of the context and of the class ledger of its class are at most $\pi(since)$ when `charge` runs: no entry brought them up to date while the dispatch ran | The composers of an admission and a release, which call `requeue` of the scheduler first when the record is the owner of the context of the current dispatch ([Admission and release](contract.md#admission-and-release), The current dispatch) | `requeue`, which charges the dispatch up to the change and continues it from its time | `ChargeBounded` of the specification. No refinement theorem takes it: with a later stamp the code and the specification both apply no boundary |
| The state holds one record for each slot of the thread pool, of `State.WellFormed`, and every depth of a source is from 1 to `MAX_LOAN_DEPTH`, `State.LoansShaped` | The state after `Ledger::new` (`InitWellFormed`, `InitLoansShaped`) | Each write entry (`<Entry>WellFormed`, `<Entry>LoansShaped`) | Every entry on a state, the number of the records, through `StateRepr`. No refinement theorem takes `State.LoansShaped`: `lend` compares the depth of the lender with `MAX_LOAN_DEPTH` before it adds 1, so the new depth fits its type for any depth |
| The thread pool of the object table has at most `RECORDS` = 256 slots, the bound of the capacity in `StateRepr` | The boot wiring of each board, which refuses a capacity record with more than `ledger::MAX_THREADS` threads before it carves the object table ([budget records](contract.md#budget-records)) | No entry changes a capacity | Every entry on a state, through `StateRepr`: without the bound a write of `admit`, `release`, `charge`, `replenish` or `lend` at a slot at or beyond `RECORDS` would be lost; and `Ledger::new`, whose ledger stands for the starting state over every table within it |
| The copies of the ledger keep their shape, `Shaped`: `len` is at most `STAGE`; the first `len` entries of `slots` are distinct slot numbers below `RECORDS`, each found by `at` at its index plus one, and every other entry of `at` is 0 | `Ledger::new`, with empty copies equal to the ledger; guard 1, so no other module builds or changes them | Each write entry, `Ledger::commit` and `Ledger::discard` | Every entry but `Ledger::new`, through `StateRepr`, which reads the state through the copies: each record from its copy, or from the record table without one. That the copies are empty and equal to the ledger between two write sets is no premise: each theorem holds for the copies of a write set in progress |
| The buffer that a write entry receives holds at most `WRITE_SET_CAPACITY` keys, and its first `len` keys and copies stand for a buffer of the objects specification (`WriteSetRepr`) | The empty buffer of the [objects](../../objects-capabilities/objects/proof.md#premises) component | `stage`, `occupy`, `release`, `commit` and `discard` of that component | The write entries, for the buffer that they return alone: no result of an entry depends on it |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement theorem | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | Every refinement theorem: it does not restrict the inputs, it names the platform of the contract and of the extraction; the proof of `item` of the objects component, which computes the index of a capability entry in `usize`, uses it |
| Each shared field is written under its token, held by one CPU at a time from the first check of a transaction to its write-back; with one CPU, the executing CPU holds it, and `pending` stays 0 | The caller ([state fields](contract.md#state-fields)) | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.BudgetLedger.Tokens` |

The premises of the composition, that the child of an admission is new and
holds nothing, that the owner of a release is the creator of the child, and
the two rules of the IPC component on which `lend` and `release` rely
([Lending](contract.md#lending), Premises of the composition), are not
premises of the refinement theorems: the entries do not need them to give
the values of their specifications. They are the conditions of the
transitions of the composed layer, and that the composing components keep
them is what their specifications are to align with
([not proved](#not-proved)). The three statements of the specification that
take them, `AdmitConservedIf`, `ReleaseConservedIf` and
`ReleaseHoldingsByClassIf`, serve the proofs of the composed layer. That
the write set of a composing operation stays within `WRITE_SET_CAPACITY`
items, so that the buffer holds every key that an entry stages and the
copies hold every record that a write set changes, is a premise of the
composition as well: a discard restores no record that went to the table. The
refinement theorems do not rely on it, and neither do those of
`Ledger::commit` and `Ledger::discard` in the target
[`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget): a record
written when the copies are full goes to the record table, so each entry
gives the value of its specification however full the copies are, and the
commit writes back those that there are.

### Compile-time guards

Premises that the translation does not show are fixed when the code
compiles ([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case below `kernel/compile-fail/` that the
`subset` step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)):

1. **Private fields of `Ledger`.** `Ledger` keeps its fields private to the
   module, so that only `Ledger::new` builds a ledger and every ledger that
   another module holds passed the checks of
   [Classes](contract.md#classes), and only the entries of the module change
   its class ledgers, its unallocated holdings and its root flag. The case
   writes a struct literal of `Ledger` in another module and expects
   `E0451`.
2. **No duplication of `Ledger`.** `Ledger` implements neither `Clone` nor
   `Copy`, by the assertion of rule 6: the ledger of a CPU has a single owner
   that lends it by `&mut` for one entry
   ([state fields](contract.md#state-fields)), so a copy would let two
   ledgers of one CPU diverge and Conservation of a class count its cap
   twice. The case derives `Clone` for `Ledger` and expects `E0283`.
3. **Private fields of `Record`.** `Record` keeps its fields private to the
   module, so that only the entries of the module write a record, its
   holdings, its source and its effective class among them, and a thread
   slot gets a record only from the cleared record of the module and from
   `admit`; another module reads a record through the entries. The case
   writes a struct literal of `Record` in another module and expects
   `E0451`.

`Parameters` carries no invariant, since `Ledger::new` checks every value of
it; `Class` and `LedgerError` are enumerations whose every value the
specification describes; and a record is copied into the copies of the
ledger and read from them by value, so it may be `Copy`; the buffer holds
the object slot of a thread, not its record. The `subset` step also
checks the module for `static mut`, interior mutability and `cfg` outside
its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
so the ledger and the buffer of the executing CPU come in by `&mut` alone,
and the contract places the lending of the ledger in an adapter of the
architecture crate, so the module has no `unsafe` code and no assembly
([extractability](contract.md#extractability)).

### Cluster and budget

The target cuts no function. It reaches two functions of the
[objects](../../objects-capabilities/objects/proof.md) component with the
functions that they call: `ObjectTable::resolve`, with which every entry
but `Ledger::new` resolves its thread references, and `WriteSet::stage`,
with which every write entry stages its keys, which calls `stage_in`,
`position`, whose loop searches the keys of the buffer, `same_key`, and
`table::item` with the functions that read a slot of the table. It proves
these 19 functions again, on its own generated types and for every input,
and lists them in its `proves`, so it depends on no theorem of the
`objects` target. Of the premises of the objects proof path these theorems
take two, a `usize` of 64 bits and, for `stage`, a buffer that stands for
one of the specification; `resolve` takes none, not even
`ObjectTable.WellFormed`, since it compares a slot number with the capacity
of its pool and with the length of its slice before it reads the slot. The
buffer is an input and an output of `stage` and of the write entries; the
specification of the component does not model it.

Two premises of the refinement theorems are about values of the objects
component: that representation of the buffer, which the entries of that
component keep, and the bound of the thread pool, which the boot wiring
checks. Neither restates a theorem of the `objects` target, so no premise
of the registry connects the two targets
([premises](../../../formal-verification.md#premises)). The target of the IPC
component, whose calls lend, withdraw and settle loans, proves again the
entries that it reaches. A Lean module can import
the generated definitions of both targets, but not two declarations of one
external item
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Its proofs and its budget:

- The statements of the specification: 103 statements of invariants, 8
  properties and 18 specification tests, 129 in all. Those of the entries
  are arithmetic: the closed form against the tick model by induction on
  the length of the interval and the number of boundaries, with division
  and remainder, and Conservation by sums over the records under one
  update; those of the composed layer, 44, follow the transitions and
  their chains of loans. The specification tests are closed terms that
  `decide +kernel` evaluates, and the witnesses are proved in the
  specification.
- The refinement: the 130 theorems of the [obligations](#budget-ledger)
  in the 13 proof modules of the target. Each triple steps through the calls
  of its function with the triples of its callees; that of the closed form
  of a charge shows that no partial sum or product exceeds `now`, and those
  of the copies that `at` and `slots` stay the inverse of each other.
- The gate: the gate runs the 21 registered mutants of the target in one
  part, a job with its own budget
  ([shards and merge](../../../formal-verification.md#shards-and-merge)),
  which extracts the target, builds its proofs, runs its mutants and
  concludes the target. The budget of a part is 1.5 times the most seconds
  that the part took in three runs on the standard runner, rounded up to a
  minute, at most 1,800 s and at least 1.25 times those seconds. Here the
  three runs were the three attempts of one run of the gate on the
  standard runner, in which the part took 449 s, 458 s and 460 s, so it
  has a budget of 720 s. The lane `budget-ledger` holds the modules of the
  statement side of the component and of its proofs, those of the
  refinement among them, with the default budget of 2,400 s; in the same
  attempts it took 465 s, 473 s and 482 s. The replay of the 38,918 cases
  of the vector file takes a few seconds on a Darwin host, a separate run
  of `cargo xtask formal vectors`.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The lending of the ledger of the executing
CPU is an adapter, an open obligation, not a trusted item
([unclosed dependencies](#unclosed-dependencies)).

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state; the time is an argument.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses of the specification
  and the proofs of its tests use `decide +kernel` or `rfl`, which the
  kernel checks, and the proofs use no native decision and no axiom of the
  Aeneas library that `tcb.json` would have to admit.
- **Derived methods.** The extraction translates two methods that
  `#[derive(Clone)]` defines, the `clone` of `Record`, which the repeats of
  the cleared record in `Ledger::new` reach through their `Clone` bound, and
  that of `ItemQuota` of the objects component, which the repeat of its
  empty quota record reaches in the same way. No function calls them: the
  generated repeats copy the value without them. The target lists both in
  `derived`, and they stay unverified. The module calls no method that a
  `#[derive(..)]` defines, such as a derived `eq` of classes or references:
  it compares classes by their level and threads by their slot numbers, and
  takes references apart with `match`.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes), and the target lists none. Each library item
  below would otherwise be reached as an external declaration without a
  model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| `core::cmp::min` and `max`, `saturating_sub`, `div_ceil` | The dispatch credit, the truncated subtractions of the rules and the margin rounded up | Code shape 3 |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The three classes of an admission and a release | Code shape 4 |
| `Option` and `Result` combinators that take closures | The source of a record and the resolution of a reference | Code shape 5 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations): the adapter of the
architecture crate that lends the ledger of the executing CPU, with the
row of the objects contract for finding the per-CPU record and masking its
interrupts. The reading of the counter on entry is the boot component's
`virtual_counter`, an
[open obligation](../../boot-platform/boot/contract.md#open-obligations) of
that component. No root reaches `Ledger::commit` and `Ledger::discard` with
the functions of `copies.rs` that they call, `ledger::charge_if`, with which
the scheduler makes a charge or none, or `ledger::check_loan_depth` either,
with the functions of `charging.rs` and `lending.rs` that only they reach;
the target [`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget), whose
roots reach them, proves them, so no row covers them. No root of any
formal target reaches `ledger::check_root_flag`, the check of the root flag that
the boot of the root makes before its first write, or `ledger::check_amounts`
and `ledger::check_holdings`, those of the amounts, which the commit of a child
makes; each is a row of the contract. For a charge, `charge_if`
runs the function of `charging.rs` that holds the body of the root
`ledger::charge`, which this target proves; that `charge_if` itself refines
the charge of the specification is the statement `LedgerChargeIf` of that
target. The
`unclosed` of the target is empty: it proves every function that it
reaches, those of the objects component among them
([cluster and budget](#cluster-and-budget)), and it cuts no function.

The composed layer of the specification is refined by no target of this
component. The sequential composition of its transitions by the composing
components, creation, lifecycle, IPC and the dispatch with the scheduler, is
the proof of object lifetimes, waits and sequential composition, by release
0.2, and the specifications of those components align with it
([dependencies](specification.md#dependencies)).

## Mutants

The target registers 21 source mutants, 1 to 3 for each row of the entry
table, among them the defects that the rules exclude: an overrun that
enters the debt only in part (`charge-partial-debt`), a replenishment
without its truncation at 0 (`replenish-banks-credit`), a charge to the
borrower instead of the owner of the context (`charge-to-borrower`) and a
bound of depth of 9 instead of 8 (`lend-depth-nine`). The composed layer has
no mutant. Each mutant is registered with its file, the text that it finds
and replaces, the part that runs it
([cluster and budget](#cluster-and-budget)) and the theorems of which one
must fail: the refinement theorem of the function that it names and the
theorems of that proof whose statement or proof names the definition that
Aeneas generated for the function that the edit changes, directly or
through a definition of the statements or of the proof modules
([obligations](#budget-ledger)), such as `replenished_spec` and the triples
of its callers `up_to_date` and `class_up_to_date` for an edit of
`replenished`; a theorem that only uses an auxiliary proof generated beside
a function or a constant, or a matcher that Lean shares between functions,
does not count. The text that each finds occurs once in its file; where an
edit would leave a value of the function unused, its text keeps the use
with `let _`.

Each edit changes the result of the function that it names on an input that
the premises admit, so none is equivalent to the source. `Ledger::new` also
writes the places of the copies that it does not count, `slots` and
`records` of the copies while `len` is 0. No entry reads them and no theorem
states them, so a change of these two starting values alone is equivalent
to the source; no registered mutant makes one. The table describes the
edits.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `new-margin-rounds-down` | 94 | `Ledger::new` converts the margin rounding down, like the caps | Refinement of `Ledger::new` |
| `new-period-bound-inclusive` | 94 | Check 3 accepts a period of $2^{62}$ ticks | Refinement of `Ledger::new` |
| `new-sum-without-margin` | 94 | Check 4 leaves the margin out of the sum | Refinement of `Ledger::new` |
| `admit-zero-budget` | 95 | Check 1 accepts an amount of 0 of its class for a thread of the class control; the classes interactive and background keep the check | Refinement of `ledger::admit` |
| `admit-holding-off-by-one` | 95 | Check 3 accepts an amount of the class background one tick above the creator's holding, which the subtraction of the carving then cannot take, so the function does not return | Refinement of `ledger::admit` |
| `admit-root-twice` | 95 | The admission of the root does not read the root flag | Refinement of `ledger::admit` |
| `release-with-source` | 96 | `release` does not refuse a child that has a source | Refinement of `ledger::release` |
| `release-own-class-only` | 96 | `release` returns only the holding of the child's own class and loses those of the classes below it | Refinement of `ledger::release` |
| `charge-partial-debt` | 97 | Within one period, the part of a charge beyond the remaining credit enters the debt only up to one budget or cap | Refinement of `ledger::charge` |
| `charge-to-borrower` | 97 | The charge writes the `spent` of the record of the thread that ran instead of the owner of the context | Refinement of `ledger::charge` |
| `charge-cpu-to-owner` | 97 | The charge adds the interval to the `cpu` of the owner of the context instead of the thread that ran | Refinement of `ledger::charge` |
| `replenish-banks-credit` | 98 | Bringing up to date subtracts the replenished amount $k b$ from the `spent` $s$ without truncating at 0, the credit plus the budget without the bound of one budget; the `spent` is unsigned, so for $k b > s$ the subtraction fails and the function does not return | Refinement of `ledger::replenish` |
| `replenish-one-boundary` | 98 | Bringing up to date applies one boundary however many have passed since the stamp, and none when none has | Refinement of `ledger::replenish` |
| `lend-depth-nine` | 99 | The bound of the depth is 9 instead of `MAX_LOAN_DEPTH` = 8 | Refinement of `ledger::lend` |
| `lend-effective-unclipped` | 99 | The effective class of the borrower is the higher of its own and the lender's effective class, not bounded by the borrower's ceiling | Refinement of `ledger::lend` |
| `lend-back-to-owner` | 99 | `lend` does not refuse a borrower that is the owner of the lender's context | Refinement of `ledger::lend` |
| `withdraw-keeps-effective` | 100 | `withdraw` clears the source and keeps the effective class, which the loan may have raised above the thread's own | Refinement of `ledger::withdraw` |
| `withdraw-without-source` | 100 | `withdraw` of a record without a source gives `withdrawn` | Refinement of `ledger::withdraw` |
| `available-own-credit` | 101 | The dispatch credit of a borrower is that of its own record and of the class ledger of its own class | Refinement of `ledger::available` |
| `available-ignores-class` | 101 | The dispatch credit is the remaining credit of the record, not bounded by that of its class | Refinement of `ledger::available` |
| `cpu-time-spent` | 102 | `cpu_time` gives the `spent` of the record | Refinement of `ledger::cpu_time` |

Of the source mutants that `cargo xtask formal mutants` generates from the
functions of the target with all nine operators
([source mutants and survivors](../../../formal-verification.md#source-mutants-and-survivors)),
198 in all, 196 are killed, none is untranslated and two survive, both of
the class `equivalent` in
[`verification/mutants/budget-ledger.json`](../../../../verification/mutants/budget-ledger.json).
One writes 1 instead of 0 as the starting value of `slots`, the case above
the table. The other turns the `<` of `smaller` into `<=`; the two differ
only for equal values, of which the function gives the same value either
way.

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each makes the specification
stronger than the contract, so that the implementation no longer refines
it, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| The frame of `State.charge`: the charge also brings the record of the thread that ran up to date at `now` when it is not the owner of the context | The refinement theorem of `ledger::charge` fails on a borrower whose record has crossed a boundary since its stamp, which the implementation leaves as it was but its `cpu`; so does the property `ChargeToOwner` |
| The postcondition of an admission: check 3 of `State.admit` refuses an amount above 0 that equals the creator's holding | The refinement theorem of `ledger::admit` fails, first at the triple of `amounts_held`, on the admission of a whole holding, which the implementation accepts as Conservation allows; so do the specification test `AdmissionAccepted` and the witness `admitOk` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules: `Ledger::new(parameters,
   frequency, now)`; `admit` takes, as its first argument, an enumeration
   whose two variants are the kernel domain and the reference of a
   creator, and then the child, the class, the amounts, the ceiling and the
   time, of which the admission of the root reads the child, its thread,
   and the time alone; `replenish` takes an enumeration of a thread
   reference and a class. Every entry but `Ledger::new` takes the ledger
   of the executing CPU, by `&mut` for a write entry and by `&` for a read
   entry, and the object table by `&`, not the kernel root, which by
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)
   only a composer receives; the write entries also take the
   write-set buffer by `&mut`
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability));
   and the times are `u64` arguments. An entry that takes the object table
   holds no branch: it resolves its references with `resolve`, stages its
   keys and passes the results, as values, to a function of the module that
   makes the checks and writes the copies of the ledger, which does not
   take the table (`shared-table-join`, `table-of-mut-slices`); the copy of
   a record is found by its slot number, so no entry loops over the
   copies.
2. **Checks first, one error type.** Each entry makes its checks in the
   order of its rule before its first write and returns `Result` with one
   error enumeration, `LedgerError`, of the seven names of the contract; an
   error of `resolve` is matched to `WrongPool` or `StaleReference` without
   a conversion (`error-conversion`).
3. **Exact arithmetic.** A subtraction that the rules truncate at 0, such as
   $\max(b - s, 0)$, is a comparison and a subtraction, and the smaller of
   two values an `if`, not a function of the library (`arithmetic`); the
   product $k b$ of bringing up to date uses `checked_mul` taken apart with
   `match`, an overflow giving the `spent` 0, which the exact value gives as
   well, since then $k b$ exceeds $s$ (`checked`). The conversions of
   `Ledger::new` multiply in `u128`, where $u f$ fits, and compare the
   quotient with $2^{64}$ (`Overflow`); the margin rounds up by adding
   $10^6 - 1$ before the division; the sum of check 4 uses `checked_add`,
   an overflow giving `InvalidConfiguration`, since the exact sum then
   exceeds the period. The sums and products of a charge stay below
   $2^{64}$ under the premises. A release adds two holdings of one class
   with `wrapping_add`, which is what the specification writes back for any
   two holdings, and Conservation keeps the sum within the cap on every
   reachable state.
4. **No loops.** Every entry is straight-line code: the three classes of
   check 1, check 3 and a release are written out one by one, not walked by
   an iterator or a `for` loop (R2, `iterator-adapters`), and no entry
   iterates over periods, records or loans
   ([rule 4](../../../conventions/provable-subset.md#4-bounded-work-per-entry));
   the only loop that an entry reaches is the search of the buffer in
   `stage` of the objects component, over at most `WRITE_SET_CAPACITY`
   keys.
5. **No closures, no allocation.** `match` and `?` take the place of
   combinators with closures
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`); the source is an `Option` of a reference and a
   depth taken apart with `match`; a value per class is a structure of three
   fields; nothing allocates
   ([rule 2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)).
6. **One shape for every board.** The platform parameters and the frequency
   are values, not a `cfg`
   ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`); the module has no `cfg` and no interior mutability
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
7. **Visibility.** The items are `pub(crate)` except `Ledger::new` with
   `Parameters`, `Ledger` and `LedgerError`, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes, the `u128` arithmetic of code
shape 3 with `u128-scaled-conversion`. Three cases translate shapes of the
module that no other case records: `sparse-copy-table`, the copies of code
shape 1, found by an array of bytes whose element gives the index into
another array, with the writes of arrays in a nested structure;
`nested-class-field`, the write of a class ledger in the copies, a field
three structures deep that a `match` on the class chooses; and
`source-in-record-update`, the record of a loan and of its withdrawal, a
structure update that writes `Some` of a reference and a depth, or `None`,
beside other fields of the same record.

## Not proved

- **Conservation and the holdings by class in the code.** The refinement
  theorems relate each entry to its specification; Conservation and the
  holdings by class are statements of the composed layer, and that the
  composing components compose the entries as its transitions do is the
  proof of sequential composition
  ([unclosed dependencies](#unclosed-dependencies)). The specifications of
  the creation, lifecycle, IPC and dispatch components align with it, that
  of the lifecycle component by planned statements; until that proof, that
  the kernel admits only a new thread with no record, releases a thread
  only to its creator after its children, delivers only from a lender that
  has lent nothing and withdraws every loan downstream of a thread before
  its reap rests on the composition of the code.
- **The scheduler.** Its selection, readiness, deadlines and time slices,
  the check of its admission and its `requeue` are its own; the
  specification takes the times and the owner of a charge as arguments, and
  no theorem states that the dispatches of one CPU do not overlap or that
  `requeue` runs before an admission or a release of the owner of the
  current dispatch.
- **The time.** That the time does not decrease and stays below $2^{63}$ is
  a premise; the reading of the counter is the architecture crate's.
- **The boot.** That the thread pool has at most `RECORDS` slots is a check
  of the boot wiring of each board
  ([budget records](contract.md#budget-records)); no theorem of this target
  states it, and host tests of both boards cover it.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  each entry; the refinement theorems show that each function returns, and
  no theorem states the number of its steps or its time.
- **Concurrency.** The tokens of the shared fields are held by one CPU at a
  time, and with one CPU by the executing CPU; the transactions of
  `Krepi.Spec.BudgetLedger.Tokens` are sequential, and no theorem states the
  order in which several CPUs take a token, a charge from another CPU into
  `pending` or the move of a record between ledgers.
