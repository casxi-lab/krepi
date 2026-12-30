---
targets:
  - dispatch
  - loader
planned: []
---

# Dispatch proof path

The proof path of the dispatch component: the two targets that are to refine
the [specification](specification.md) of the [contract](contract.md), the
premises of their theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, their trusted boundary, their mutants and what no theorem
states. The modules `dispatch` and `loader` exist; the targets are registered
in `verification/targets.json` in the state `planned`, with their names,
modules, descriptions and roots alone
([proof targets](../../../formal-verification.md#proof-targets)). Their
obligations, their mutants and the lists of the functions that they prove and
reach are registered with their proofs, as this page plans them; until then
a target is extracted and type-checked only when a run names it.

The statements of the specification itself, its rules, its invariants, its
properties, the alignment of its stops with the budget ledger and its
specification tests, 68 in all, are registered in
[`verification/statements.json`](../../../../verification/statements.json) as
proved, with their theorems below
[`verification/Krepi/Proofs/Dispatch/`](../../../../verification/Krepi/Proofs/Dispatch/)
and
[`verification/Krepi/Proofs/Loader/`](../../../../verification/Krepi/Proofs/Loader/)
([statements and
proofs](../../../formal-verification.md#statements-and-proofs)). They are not
obligations of the targets. No proof module imports one of the eight that hold
these theorems, `Rules`, `Properties` and `Stp` of each component, `Align` of
`Dispatch` and `Invariants` of `Loader`; the lemmas that several proof modules
share are in the `*Lemmas` modules beside them. The model of the results and
that of the stops, `Results` and `Stops` of the specification, describe parts
of `dispatch::entry` and `dispatch::compose_return`, which are [open
obligations](contract.md#open-obligations): they have no root, no mutant and no
refinement here.

## Targets

One contract row with a function belongs to each target, and the two share no
function and no state, so each is a module of its own, as the
[contract](contract.md#open-obligations) states.

### dispatch

| Field | Value |
| --- | --- |
| Name | `dispatch`, in the state `planned` |
| Module | `Dispatch`, the namespace of the generated definitions |
| Feature | [`krepi.kernel.dispatch`](../../../features/kernel/dispatch.md) |
| Entries | The row of `dispatch::syscall` of the [entry table](contract.md#entry-points), line 142 of the contract, with the constant `VERSION` of line 140. The rows of `entry`, `resume`, `compose_return`, `start`, `running` and `counts`, lines 141, 143, 144 and 146 to 148, are excluded ([unclosed dependencies](#unclosed-dependencies)) |
| Roots | `krepi_kernel::dispatch::syscall` |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

**Obligation.** The refinement theorem of `syscall` states that, for every
immediate and every value of the registers, the function returns the value that
`Krepi.Spec.Dispatch.syscall` gives with the dispatch table of the running
image, or the status that it gives, in the same order. The specification takes
any table; the theorem takes a concrete one, a definition of the rows of the
ABI inventory, each with its version, its number, the registers of its
arguments and its operation, which the change that registers the obligation
writes below `verification/Krepi/Statements/`, on the statement side. That
change also states and proves that the table is well-formed and has no
diagnostic row. It is the table of every image, since a test image takes its
diagnostic operations out of the calls before they reach the core.
The five rules of the function
([rules](specification.md#rules)) then hold of the code, and the sixth, that it
writes nothing, is its type.

### loader

| Field | Value |
| --- | --- |
| Name | `loader`, in the state `planned` |
| Module | `Loader`, the namespace of the generated definitions |
| Feature | [`krepi.kernel.dispatch`](../../../features/kernel/dispatch.md), which describes the validation of a loading request |
| Entries | The row of `loader::validate` of the [entry table](contract.md#entry-points), line 145 of the contract, with `Plan::new`, and the constants of the module of line 140 |
| Roots | `krepi_kernel::loader::validate`, `krepi_kernel::loader::Plan::new` |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

**Obligations.** One for each root. The refinement theorem of `validate`
states that, for every plan under the premise below, or none, every step and
any limits, the function returns the value that `Krepi.Spec.Loader.validate`
gives, or the error that it gives, in the same order: of a segment step the
plan with the segment, of a commit step the private pages, and of the step
`Limits` the limits. That of `Plan::new` states that it returns the plan of
the specification for any three values; it cannot fail. Each loop is bounded
by `MAX_SEGMENTS`, so each theorem shows that its function returns. A plan
of the code, a fixed array of segments with their number, represents the plan
of the specification whose list holds that many of them, in their order; the
values of the array beyond the number represent nothing.

The value types of the two rows, `dispatch::Call`, `loader::Plan`, `Segment`,
`Step`, `Boot`, `Limits`, `Accepted` and `loader::Error`, and the constants are
not roots: the extraction reaches them through the functions that use them.

### Premises

The translation does not show which module may build a value, so the
[compile-time guards](#compile-time-guards) make the premise of a value true
of every value that another module holds.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| A plan keeps `Plan.WellFormed`: at most `MAX_SEGMENTS` segments, each with ends below $2^{64}$ | `Plan::new` (`NewWellFormed`) | A segment step that accepts (`SegmentWellFormed`); guard 2, by which no other module builds or changes a plan | `validate`, whose index stays within the array of segments and whose sums of the start and the size of a segment of the plan do not overflow |
| The dispatch table is well-formed, `Table.WellFormed` | The ABI inventory, which gives each number once within a version, in the range of its kind, and lists the argument registers of an operation each once. It is a theorem about the concrete table and not a hypothesis of the refinement | The step `abi` of `cargo xtask check`, which compares the `match` of the core with the inventory ([extractability](contract.md#extractability)) | The rules `UnusedRefused` and `CallAccepted` and `EveryRowReached`, when they are read of the code |
| The limits are those that the step `Limits` accepted, one value for every step | The boot wiring, which makes the step once and publishes the limits (`LimitsCompatible`, `bootPublishes`) | No transaction writes them ([state fields](contract.md#state-fields)) | The properties of a loaded image, whose plans are formed with one value of the limits. The refinement takes any limits, and so does each rule |
| The entries of the directory of the boot bundle share no page | `Directory::parse` of the [address-space](../../memory/address-space/contract.md) component | The bundle is read-only | Check 8 of a segment, by which the bytes of an image reach the end of the last page of its own entry and no other. No theorem of the target takes it |

A plan of none is no premise: it is an input with an error of its own. The
facts of the boot, the length of the record, the tables, the pages of the root
and the bundle, are arguments, and the theorems hold for every value of them;
that the boot wiring counts them as the contract states is of the wiring
([not proved](#not-proved)).

### Compile-time guards

Premises that the translation does not show are fixed when the code compiles
([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)), each
with a compile-fail case that the `subset` step runs ([mechanical
checks](../../../conventions/provable-subset.md#mechanical-checks)) and that
lies below `kernel/compile-fail/`; guard 1 has three:

1. **The constructor of a pending value, and no second copy.**
   `dispatch::Pending`, which `entry` and `resume` give with a plan and
   `resume` takes back, is built by the module `dispatch` alone, so that the
   board crate passes back only a value that the core gave it
   ([extractability](contract.md#extractability)). No theorem of the two
   targets reads it; it keeps the premise of the
   [round trip of plans](contract.md#the-round-trip-of-plans). The case
   `dispatch-pending-private-fields` builds one in another module and expects
   `E0451`, which one private field is enough to give; so
   `dispatch-pending-private-time` reads its time there and expects `E0616`,
   while `resume` checks its process against the current thread.
   `dispatch-pending-no-clone` derives `Clone` for it and expects the
   assertion of rule 6 to fail the build with `E0283`, since a second copy
   would acknowledge a plan that has not been executed.
2. **Private fields of `Plan`.** `loader::Plan` keeps all its fields, the
   index of the image, the offset and the bytes of its entry, the array of the
   segments and their number, private to the module `loader`, so that every
   plan comes from `Plan::new` and from segment steps, and keeps
   `Plan.WellFormed` and the functional invariants
   ([invariants](specification.md#invariants)). The case
   `loader-plan-private-fields` writes a struct literal of `Plan` in another
   module and expects `E0451`, which one private field is enough to give; so
   `loader-plan-private-count` reads the number of the segments, the bound of
   every index into them, there and expects `E0616`. The creation component
   passes a plan to `validate` and keeps the one that it gets back, and a
   commit reads its segments and the offset of its image through functions of
   the module.

A copy of a plan is harmless: `validate` takes one and gives a new one, and the
staging record holds the one that counts. `Segment`, `Step`, `Boot` and
`Limits` are values that a caller passes, each checked by the step that reads
it, so a forged one is refused or accepted as any other; `Accepted`,
`loader::Error` and `dispatch::Call` are results whose every variant the
specification describes. The `subset` step also checks the modules for `static
mut`, interior mutability and `cfg` outside its allowlist ([rules 7 and
8](../../../conventions/provable-subset.md#8-no-interior-mutability)).

### Cluster and budget

The function `syscall` decodes registers and reaches no function of another
module, and the module `loader` refers to no other module of the core
([extractability](contract.md#extractability)). Neither target cuts a
function, takes a premise of another target or gives one: the creation
component, whose entries call `Plan::new` and `validate`, is to rely on their
refinement when its own targets are registered.

**External items.** With the code shapes below the targets reach no external
item without a model, so the `unconstrained` of each is to be empty. Of the
registered targets only `fdt` lists one, `core::str::as_bytes`, and these
modules handle no string, so no item is declared by two targets, which a Lean
module could not import together
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Estimates for the budget:

- The statements of the specification: 8 rules, 25 statements of invariants,
  8 properties, 3 statements of the alignment and 24 specification tests, 68 in
  all. The witnesses are proved in the specification.
- The gate: each target keeps the default budget of 1,800 s for its
  extraction, the type check of its generated definitions, the build of its
  proofs and its mutants, one part, measured against that budget when its
  obligations are registered, and split into parts if it exceeds it. One lane,
  `dispatch`, holds both components, the 20 modules of their statement side,
  4,089 lines, and their 14 proof modules, with the budget of 2,400 s; it
  imports the capabilities, objects, context and budget-ledger specifications
  and lemma modules of the objects and budget-ledger proofs. The replay of the
  8,380 cases of the vector file is a separate run of
  `cargo xtask formal vectors`.

## Trusted boundary

The targets rely on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the Lean
kernel and the three standard axioms; Mathlib and the Aeneas Lean library;
Charon, the Rust nightly and Aeneas; and the compiler, which no proof covers.
They rely on no assembly, `unsafe` code, atomics, IRQ path or hardware: the
modules have none ([extractability](contract.md#extractability)).

The targets are to add no item to the boundary:

- **Cut points.** None, and no `opaque` entry: `syscall` and `validate` read
  their arguments alone, no hardware, no time and no global state.
- **Models and trusted axioms.** None: no item of `models.json` or `tcb.json`,
  and no `trusted_axioms`.
- **Derived methods.** The modules call no method that a `#[derive(..)]`
  defines, such as a derived `eq` of operations or steps, which would stay
  unverified: they compare words and `match` enumerations.
- **Unconstrained items.** None when the modules keep the
  [code shapes](#code-shapes). Each library item below would otherwise be
  reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the modules would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator`, such as `any` and `sum`, and the `IntoIterator::into_iter` of a `for` loop | The unused registers; the overlap, the private pages and the RX segment of an entry | Code shapes 3 and 4 |
| `Option::clone`, through a repeat expression of an `Option` | The array of the segments of a plan | Code shape 5 |
| `Range::contains`, the `contains` of a slice and `u64::is_multiple_of` | The ranges, the flags and the alignment of a segment | Code shape 6 |
| `Option` and `Result` combinators that take closures | The plan of none and the results of the steps | Code shape 7 |

## Unclosed dependencies

The targets leave open what the contract lists in
[open obligations](contract.md#open-obligations): `dispatch::entry`,
`dispatch::resume`, `dispatch::compose_return` and `dispatch::start`,
which compose the entries of other components and whose effects on their states
the specification of this component does not describe. They are carried by the
proof of object lifetimes, waits and sequential composition, by release 0.2.
`entry` calls `syscall`, and its proof is to rely on the refinement of this
page. The `unclosed` of each target is to be empty: it proves every function
that it reaches and cuts none.

## Mutants

The targets are to register 6 source mutants, 1 to 3 for each row of the entry
table that they cover, among them the defects that the rules exclude: a call
that is accepted with bits above the number (`syscall-number-truncated`) or
with an argument in an unused register (`syscall-unused-unchecked`), and an
image with a segment on the guard (`segment-on-guard`) or with two segments
that share a page (`overlap-last-skipped`). Each mutant is to be registered
with its file, the text that it finds and replaces and the theorems that must
fail once the proofs exist; the table describes the edit, and the final list
follows the classes that the implementation finds applicable.

| Name | Target | Line | Source change | Must fail |
| --- | --- | ---: | --- | --- |
| `version-zero` | `dispatch` | 140 | `VERSION` is 0, the version of the prototype | Refinement of `syscall` |
| `syscall-number-truncated` | `dispatch` | 142 | `syscall` takes bits 0 to 15 of `x8` as the number and ignores bits 16 to 63 | Refinement of `syscall` |
| `syscall-unused-unchecked` | `dispatch` | 142 | `syscall` checks `x6` and no unused argument register | Refinement of `syscall` |
| `segment-on-guard` | `loader` | 145 | Check 6 of a segment ends the segment range at the stack and not at the guard | Refinement of `validate` |
| `overlap-last-skipped` | `loader` | 145 | Check 9 of a segment stops before the last segment of the plan | Refinement of `validate` |
| `entry-any-segment` | `loader` | 145 | Check 3 of a commit accepts an entry in a segment of any access | Refinement of `validate` |

### Specification mutations

One change of the specification for each target checks that the refinement
theorem binds it, by hand, until a tool makes such changes. Each makes the
specification refuse or order what the contract does not, so that the
implementation no longer refines it, and is expected to make the refinement
theorem of its function fail; when that theorem still holds, the specification
is weaker than the implementation where the change lies, and that is recorded
as a finding.

| Change | Expected outcome |
| --- | --- |
| `Krepi.Spec.Dispatch.syscall` checks `x6` before the number | The refinement theorem of `syscall` fails on a call with a number without a row and an `x6` other than 0, which the implementation refuses with `UNSUPPORTED_OPERATION` ([rejection](contract.md#rejection)); so do the rule `NumberRefused` and the specification tests `RejectionsRejected` and `ErrorOrderRejected` |
| `segmentStep` compares the end of the bytes of a segment with the bytes of the entry, not rounded up to a page | The refinement theorem of `validate` fails on a segment that ends within the last page of an entry, which the implementation accepts ([segments](contract.md#segments)); so do the rule `SegmentRules`, the specification test `SegmentsAccepted` and the cases of `loader-1` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools translate
every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Functions at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules: `syscall` takes the immediate, a
   `u16`, and the registers of the call, a `&[u64; 9]`; `validate` a plan or
   none, a step and the limits; `Plan::new` three `u64`. They return values and
   take no `&mut` argument.
2. **The table as a `match`.** The dispatch table is a `match` on the version
   and the number, whose arms give the operation and the registers that it uses
   ([R1](../../../conventions/provable-subset.md#r1-function-items-as-values),
   `r1-function-item-value`): no function is bound to a value or kept in a
   table. The operation of an arm is a variant of an enumeration, which `entry`
   matches in turn. No arm returns early and no statement follows the `match`,
   since the pinned tools translate what follows a `match` that has a `return`
   in an arm once for each arm.
3. **The unused registers.** The six argument registers are read by index, in
   ascending order, in a loop with a counter or one comparison after another,
   not through an iterator (R2, `index-loop`, `iterator-adapters`).
4. **The segments of a plan.** The overlap, the sum of the private pages and
   the search for the RX segment of an entry are index loops, each in a helper
   function with one loop, not `any` with a closure
   ([R2](../../../conventions/provable-subset.md#r2-iteratorany),
   [R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `single-loop`), bounded by the number of segments, at most `MAX_SEGMENTS`
   ([rule
   4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)).
5. **A plan of fixed size.** A plan holds an array of `MAX_SEGMENTS` segments
   and their number, with no collection ([rule
   2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)) and
   no array of `Option`; `Plan::new` fills the array with a segment of zeros by
   a repeat expression (`const-array-repeat`).
6. **Exact arithmetic.** An end is a `checked_add` taken apart with `match`
   (`checked`), whose failure is `Overflow` at check 3. The bytes of an entry
   are rounded up without an addition that can overflow, since they are any
   64-bit value: a quotient by 4096 and one more for a remainder. Check 8
   compares numbers of pages, the end of the bytes of the segment rounded up in
   the same way: the rounded number of bytes itself can be $2^{64}$. The guard
   is compared so that nothing wraps for any limits: the limits are widened
   from 32 bits, and the pages of the stack and the guard are compared with
   those of the window before one is taken from the other. An alignment is a
   remainder compared with 0 (`arithmetic`), and a range two comparisons, as
   the [forms to rewrite](contract.md#extractability) of the contract state.
7. **Checks in order, one error type.** Each step makes its checks in the order
   of its rule and returns `Result` with the error enumeration of its module;
   no combinator takes a closure (`option-combinators`, `r4-closure-callback`),
   and no error is converted.
8. **One shape for every image.** The modules have no `cfg` that changes the
   shape of a function ([rule
   7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   `cfg-shape`): the dispatch table is the same in every image and has no
   diagnostic row, and a test image serves its diagnostic operations before it
   enters the core, so one proof covers every image. The limits are values and
   not constants of a board.
9. **Visibility.** The items are `pub(crate)`, except `validate` with its value
   types, which the boot wiring calls,
   and `entry`, `resume`, `start`, `running` and `counts`, as
   [extractability](contract.md#extractability) states.

The qualification cases cover these shapes one by one, among them a `match` on
two integers with one arm for each row, the shape of the dispatch table
(`match-on-two-integers`), which the qualification of the gate is the first to
extract; a shape of the implementation that no case records gets a case of its
own before the targets are registered as formal.

## Not proved

- **The composition of a transition.** That `dispatch::entry` reads the time
  once, settles the expired waits first, refuses a call before the operation
  runs, writes the results of its end as the model of the specification does
  and changes nothing for a refused call; that a fault, a refused context or an
  immediate other than 0 ends or does not end its process as the contract
  states; that a pending interrupt is handled before a return, that an idle CPU
  waits, and that the end of the root halts
  ([DISP-R02](requirements.md#disp-r02), [DISP-R03](requirements.md#disp-r03),
  [DISP-R04](requirements.md#disp-r04), [DISP-R06](requirements.md#disp-r06),
  [DISP-R07](requirements.md#disp-r07)).
  The composing entries, `entry`, `resume`, `compose_return` and `start`, are
  open obligations, carried by the proof of object lifetimes, waits and
  sequential composition by release 0.2; the models
  of the specification state one part of each, and no theorem relates them to
  code.
- **The round trip of plans.** That each plan is executed after the write-back
  that fixed it, one at a time, that a frame is zeroed before it returns to the
  pool, and that a call that ends with `Again` is executed again at once,
  unless an interrupt is pending, the deadline of the scheduler dispatch has
  passed or the reschedule flag is set ([DISP-R08](requirements.md#disp-r08)):
  `entry` and `resume`, carried by the same proof by release 0.2.
- **The rights in the code.** `rightsOfOperations` states the rights that the
  contract lists, and `OperationFromNumber` that the number alone selects an
  operation. That the entry of each operation makes these lookups on the table
  of the process of its caller ([DISP-R05](requirements.md#disp-r05)) is of the
  specification of its component and of the composition.
- **The ABI inventory.** That the `match` of the core holds the rows of the
  inventory, that a number is never reused, the registers of the arguments and
  the results and the codes of the statuses
  ([DISP-R01](requirements.md#disp-r01)): the concrete table is a definition
  that a person writes from the inventory. The step `abi` of `cargo xtask check`
  compares the code with the inventory, and the inventory with the list of the
  published numbers; it is a check and no theorem.
- **The mapping of an image.** That the creation component maps the pages of R
  and RX segments from the bundle read-only and no private page executable,
  gives the top of the window as the initial stack pointer, and makes from it
  and the entry an initial context that passes `validate`
  ([DISP-R10](requirements.md#disp-r10), [DISP-R11](requirements.md#disp-r11)):
  its open obligations, carried by the same proof by release 0.2.
  `NoWritableExecutablePage` states what the plan allows, not what the tables
  of the child hold.
- **The boot.** That the boot wiring reads the fields of the record, counts the
  facts of the boot, makes the step `Limits` once before it carves storage and
  stops at its error ([DISP-R12](requirements.md#disp-r12)): code of the board
  crate of QEMU virt and, planned, of that of the Raspberry Pi 5, carried by
  the proof of the boot and board assembly, the kernel boot
  and initialization code and the unsafe sites. That the default record of each
  board passes, and that the constants of the image window keep their relations
  with those of the address-space and VM components, are host tests.
- **Names and numbers of the errors.** The replay compares the names of the
  statuses and the errors with the contract; their numeric values are in the
  ABI inventory, with which the step `abi` compares the code.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of
  `syscall` and of `validate`; the refinement theorems show that each function
  returns, and no theorem states the number of its steps or its time.
- **Concurrency.** The limits are published once, before any other CPU starts;
  the transaction of `Krepi.Spec.Loader.Tokens` is sequential, and no theorem
  states when another CPU reads them. The two functions have no shared state.
