---
targets:
  - context
planned: []
---

# Context proof path

The proof path of the `context` component: the target that is to refine the
[specification](specification.md) of the [contract](contract.md), the
premises of its theorems with the guards that keep them, the code shapes
that the implementation adopts so that the tools translate it into code a
proof can rely on, its trusted boundary, its mutants and what no theorem
states. The target is registered in `verification/targets.json` as a
formal target, with its roots, the functions that it proves and reaches,
its obligations, its proof modules and its mutants in one part
([proof targets](../../../formal-verification.md#proof-targets)), and the
gate verifies it.

The statements of the specification itself, its invariants, its properties
and its specification tests, among them those of its model of the save and
the restore, are registered in
[`verification/statements.json`](../../../../verification/statements.json)
and proved below
[`verification/Krepi/Proofs/Context/`](../../../../verification/Krepi/Proofs/Context/)
([statements and proofs](../../../formal-verification.md#statements-and-proofs)).
They are not obligations of the target: the refinement theorems of the
target take the invariants that they need as hypotheses
([premises](#premises)), and the model of the adapter is refined by no
target ([unclosed dependencies](#unclosed-dependencies)).

## Targets

### context

| Field | Value |
| --- | --- |
| Name | `context`, formal |
| Module | `Context`, the namespace of the generated definitions |
| Feature | `krepi.kernel.context`, the [saved user context](../../../features/kernel/context.md), whose `theorems` are the refinement theorems of the roots |
| Entries | The 6 core rows of the [entry table](contract.md#entry-points), lines 68 to 73 of the contract: one target, not split; the row of the adapter, line 74, is excluded ([unclosed dependencies](#unclosed-dependencies)) |
| Roots | The 5 functions that the rows name, below |
| Budget | One part, with a budget of <budget> s ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions of the rows, in the crate
`krepi_kernel` of the root package and its module `context`
([extractability](contract.md#extractability)). The value types `Context`,
`Bounds` and `ContextError` and the constants of rows 68 and 69 are not
roots: the extraction reaches the value types and the constants that the
functions read through them, and the offset constants are used by the
assembly alone.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 68 | 0 | None: the value type and its offset constants |
| 69 | 0 | None: the constants, which `Context::new` and `validate` read |
| 70 | 1 | `krepi_kernel::context::Context::new` |
| 71 | 1 | `krepi_kernel::context::Bounds::new` |
| 72 | 1 | `krepi_kernel::context::Context::validate` |
| 73 | 2 | `krepi_kernel::context::Context::set_return_values`, `krepi_kernel::context::Context::set_return_registers` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths
([widths and quantifiers](specification.md#widths-and-quantifiers)) and
under the premises below, the function returns the value that its
specification gives, related to it by the representation of the value
types, `[u64; 31]` as `Vector UInt64 31` and `[u128; 32]` as
`Vector (BitVec 128) 32`, or fails with the error that its specification
gives in the same order; a write entry leaves in its `&mut` argument the
context that its specification gives, and one that fails leaves it
unchanged. No function loops, so none needs a proof that it returns. The
refinement theorems lie below `Krepi.Proofs.Context.Refinement`, in two
modules, `Validate` and `Results`, that restate theorems about the
generated functions that two other modules, `ValidateLemmas` and
`ResultsLemmas`, prove, so that the build of a mutant fails in those two
modules, and the modules that import a module that fails are not built.
Each obligation holds the refinement theorem of its root and the public
theorems that its proof uses and that name a definition that Aeneas
generated for a function or a constant, directly or through a definition
of the statements such as `ContextValidate`: the theorem of
`ValidateLemmas` or `ResultsLemmas` that the refinement theorem restates
and the triples of the rule functions and of `validate`, each in the first
obligation in the order of the roots whose proof uses it, so that the
obligation of `Bounds::new` holds the triples of rules 1 and 2 and that of
`validate` those of rules 3 to 5 and `validate_spec`, 16 theorems in all.
The private steps of those two modules are not listed. The 4 modules that
hold the 16 theorems are the proof modules of the target. The other
modules below `Krepi.Proofs.Context` prove the statements of the
specification and do not import the generated definitions.

### Premises

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| A `Bounds` keeps `Bounds.WellFormed`: both ranges meet rules 1 and 2 | `Bounds::new` (`BoundsNewWellFormed`) | No entry changes bounds; the private fields of guard 1 | `validate`, `set_return_values` and `set_return_registers`, whose rules read ends below $2^{64}$, so their arithmetic on `u64` gives the comparisons of the specification on `Nat` |
| A completer writes a saved context only while it owns it, never while the thread executes at EL0 | The caller ([results of a call](contract.md#results-of-a-call), [state fields](contract.md#state-fields)) | - | The two write entries, whose refinement is sequential on their argument |
| The return restores a context only after `validate` with the bounds of its thread passed | The composer of the return of the [address-space](../../memory/address-space/contract.md#entry-and-return) component | - | The model of the adapter, whose return is `validate` and the restore together (`RestoreOnlyValidated`); no theorem of the target |
| A `usize` has 64 bits (`Usize64`, `System.Platform.numBits = 64`), the first premise of every refinement theorem | The extraction triple, `aarch64-unknown-none`, and the 64-bit platforms that the contract describes | - | Every refinement theorem: it does not restrict the inputs, it names the platform of the contract and of the extraction; the functions compute on `u64` alone, so no proof uses it |

### Compile-time guards

Premises that the translation does not show are fixed when the code
compiles ([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)),
each with a compile-fail case that the `subset` step runs
([mechanical checks](../../../conventions/provable-subset.md#mechanical-checks)),
which the change that adds the module writes below `kernel/`:

1. **Private fields of `Bounds`.** `Bounds` keeps its four fields private to
   the module, so that only `Bounds::new` builds a value and every value
   that another module holds keeps `Bounds.WellFormed`. The case writes a
   struct literal of `Bounds` in another module and expects `E0451`.
2. **Layout assertions.** Constant assertions of the module fix the size
   816, the alignment 16 and each constant `OFFSET_<NAME>` against the
   offset of its field, and the assembly takes the offsets from the
   constants ([layout](contract.md#layout), [testing
   obligations](contract.md#testing-obligations)). The case changes one
   offset constant, such as `OFFSET_ELR` from 256 to 264, so that its
   assertion fails, and expects `E0080`. This guard holds the layout row,
   line 68, which has no mutant ([mutants](#mutants)).

`Context` is a value of `Copy`, as the layout requires, and `ContextError`
an enumeration whose every value the specification describes, so neither
has a guard. The `subset` step also checks the module for `static mut`,
interior mutability and `cfg` outside its allowlist
([rules 7 and 8](../../../conventions/provable-subset.md#8-no-interior-mutability)),
and the contract places the register accesses in the adapter, so the module
has no `unsafe` code and no assembly
([extractability](contract.md#extractability)).

### Cluster and budget

The target reaches no function of another component, cuts none and takes
no premise of another target: the ranges of its bounds come from the
address-space component as values, and their invariant is that of its own
`Bounds::new`. It forms a cluster alone. Its proofs:

- The statements of the specification: 18 statements of invariants, 8
  properties and 14 specification tests, 40 in all. Most unfold the entries
  and compare words; `PstateRule` and `ValidateExact` need lemmas that read
  the bits of a `UInt64` and the masks of rule 5, `StepFpWindow` and
  `StepTlsRo` a case for each step, and `InitialContextClear`,
  `ReturnRestoresUserState` and `InvariantsOnEveryRun`, which hold on every
  run of the model, an induction on its list of steps. The witnesses are
  proved in the specification by `decide +kernel`.
- The refinement: the 16 theorems of the [obligations](#context) in the 4
  proof modules of the target. Each triple steps through the calls of its
  function with the triples of its callees; the triples of rules 3 and 4
  read the ends of the ranges of well-formed bounds, which fit 64 bits.
- The gate: the gate runs the 13 registered mutants of the target in one
  part, a job with its own budget
  ([shards and merge](../../../formal-verification.md#shards-and-merge)),
  which extracts the target, builds its proofs, runs its mutants and
  concludes the target. The budget of a part is 1.5 times the most seconds
  that the part took in three runs on the standard runner, rounded up to a
  minute, at most 1,800 s and at least 1.25 times those seconds. Here the
  three runs were the three attempts of one run of the gate on the
  standard runner, in which the part took <a1> s, <a2> s and <a3> s, so it
  has a budget of <budget> s. The lane `context` holds the twelve modules
  of the statement side of the component and the eight modules of its
  proofs, those of the refinement among them, with the default budget of
  2,400 s; in the same attempts it took <l1> s, <l2> s and <l3> s.

## Trusted boundary

The target relies on these rows of the
[trusted boundary](../../../formal-verification.md#trusted-boundary): the
Lean kernel and the three standard axioms; Mathlib and the Aeneas Lean
library; Charon, the Rust nightly and Aeneas; and the compiler, which no
proof covers. It relies on no assembly, `unsafe` code, atomics, IRQ path or
hardware: the module has none. The save and the restore of the FP/SIMD and
TLS registers and the writes of `CPACR_EL1` are those of the adapter, open
obligations, not trusted items ([unclosed dependencies](#unclosed-dependencies)).

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module
  reads hardware or global state.
- **Models and trusted axioms.** None: no item of `models.json` or
  `tcb.json`, and no `trusted_axioms`. The witnesses of the specification
  and the proofs of its tests use `decide +kernel`, which the kernel
  checks, and the proofs use no native decision and no axiom of the Aeneas
  library that `tcb.json` would have to admit.
- **Derived methods.** The module calls none: it copies a context by
  assignment, not by a derived `clone`, and compares words, not contexts or
  errors. The extraction translates none, and the target lists none in
  `derived`.
- **Unconstrained items.** None while the module keeps the
  [code shapes](#code-shapes), and the target lists none. Each library item
  below would otherwise be reached as an external declaration without a
  model ([R2](../../../conventions/provable-subset.md#r2-iteratorany)):

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| `u64::is_multiple_of` and the other alignment helpers | The alignment of rules 1 to 4 | Code shape 3 |
| `<[T]>::copy_from_slice`, the provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The write of the result registers | Code shape 4 |
| `Option` and `Result` combinators that take closures | The checks of `Bounds::new` and of the write entries | Code shape 5 |
| `core::array::from_fn` and `Default::default` | The zero registers of `Context::new` | Code shape 6 |

## Unclosed dependencies

The target leaves open what the contract lists in
[open obligations](contract.md#open-obligations): the adapter `fpsimd`, its
routine `__fpsimd_save` and its macro `__fpsimd_restore`, the restore
sequence that the return executes in place, each of the seven rules of the
saved and restored state, its assembly `kernel/arch/src/fpsimd.S` and its
code `kernel/arch/src/fpsimd.rs`. The row of the adapter in the entry
table, line 74, is excluded from the target: the save and the restore are
assembly. The model of the save and the restore in the specification,
`Entry`, is the context logic that those rows refer to; its statements are
proved below `Krepi.Proofs.Context`, and the refinement of the assembly
against it is carried by those rows, by release 0.2. The entry from EL0 and
the return to it, with the general registers and the `ERET` that `validate`
withholds, are open obligations of the
[address-space](../../memory/address-space/contract.md#open-obligations)
component. Its `unclosed` is empty: it proves every function that it
reaches, it cuts no function, and it reaches no function of another
component.

## Mutants

The target registers 13 source mutants. A row of the entry table that holds
a function, or a constant that a function reads, has 1 to 3; the layout
row, line 68, which holds only the value type and the offset constants that
the assembly alone uses, has none: a change of the layout or of an offset
fails the constant assertions of guard 2, so the
code does not compile and the gate would judge the mutant untranslated, of
the kind `extraction`, which fails a run
([judging the build of a mutant](../../../formal-verification.md#judging-the-build-of-a-mutant));
the assertions and the compile-fail case of guard 2 hold that row. Each
mutant is registered with its file, the text that it finds and replaces,
the part that runs it ([cluster and budget](#cluster-and-budget)) and the
theorems of which one must fail: the refinement theorem of the function
that it names and the theorems of that proof whose statement or proof
names a definition that Aeneas generated for the function or the constant
that the edit changes, directly or through a definition of the
statements, such as `validate_pstate_ok_spec` for `NZCV_MASK`, which
`pstate_ok` reads, and `validate_refines`, through `ContextValidate`, for
`validate` ([obligations](#context)); a theorem that only uses an
auxiliary proof generated beside a function or a constant, or a matcher
that Lean shares between functions, does not count. The table describes
the edit. The text that each finds occurs once in the module: that of
`bounds-code-wraps` begins at the checks of `start` and `len` by 4, which
only `code_range_ok` makes, before the `match` that `stack_range_ok`
repeats; that of `set-return-values-before-validate` begins at the last
argument, `x1`, of `set_return_values`, before the call of `validate` that
`set_return_registers` repeats; and `set-return-registers-unchecked`
replaces that call in `set_return_registers` by `let _ = bounds;`, so that
the argument stays used.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `nzcv-mask-mode-bits` | 69 | `NZCV_MASK` also holds M[3:0], `0xf000_000f`, so `validate` accepts the PSTATE of EL1 with `SP_EL1` | Refinement of `Context::validate` |
| `default-fpcr-flush-to-zero` | 69 | `DEFAULT_FPCR` sets FZ, bit 24 | Refinement of `Context::new` |
| `new-arguments-swapped` | 70 | `Context::new` puts `sp` into `elr` and `entry` into `sp` | Refinement of `Context::new` |
| `new-spsr-with-flags` | 70 | `Context::new` sets NZCV in `spsr` | Refinement of `Context::new` |
| `bounds-code-wraps` | 71 | Rule 1 accepts a code range whose end does not fit 64 bits: the `None` of its `checked_add` gives `true` | Refinement of `Bounds::new` |
| `bounds-stack-aligned-8` | 71 | Rule 2 checks multiples of 8 instead of 16 | Refinement of `Bounds::new` |
| `bounds-stack-before-code` | 71 | `Bounds::new` checks rule 2 before rule 1 | Refinement of `Bounds::new` |
| `validate-sp-aligned-8` | 72 | Rule 4 checks a multiple of 8 instead of 16, so an unaligned stack pointer is accepted | Refinement of `Context::validate` |
| `validate-sp-top-excluded` | 72 | Rule 4 refuses `sp` at `stack_start + stack_len` | Refinement of `Context::validate` |
| `validate-pstate-before-sp` | 72 | `validate` checks rule 5 before rule 4 | Refinement of `Context::validate` |
| `set-return-values-before-validate` | 73 | `set_return_values` writes `x0` and `x1` before `validate`, so a refused call changes them | Refinement of `Context::set_return_values` |
| `set-return-registers-unchecked` | 73 | `set_return_registers` does not run `validate` | Refinement of `Context::set_return_registers` |
| `set-return-registers-five` | 73 | `set_return_registers` writes `x0` to `x4` and leaves `x5` | Refinement of `Context::set_return_registers` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind
it, by hand, until a tool makes such changes. Each makes the specification
stronger than the contract, so that the implementation no longer refines
it, and is expected to make the refinement theorem of its function fail;
when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| `Context.validate` also refuses a return address at the last instruction of the code range, by requiring `elr + 8 <= code_start + code_len` in rule 3 | The refinement theorem of `Context::validate` fails at `elr` 4 below the end of the code range, which the implementation accepts as rule 3 requires (`cx-07`); so does the specification test `RangesAcceptedAtTheirEnds` |
| The frame of `Context.setReturnRegisters` keeps `x5`: it writes `x0` to `x4` | The refinement theorem of `Context::set_return_registers` fails on a sixth value that differs from `x5`, which the implementation writes as [results of a call](contract.md#results-of-a-call) requires; so does the specification test `ResultsOfVectors` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools
translate every root into code that a proof can rely on. Each cites the
[provable Rust subset](../../../conventions/provable-subset.md) or the
qualification cases that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **A value of fixed arrays.** `Context` is `#[repr(C)]`, aligned to 16
   bytes and `Copy`, with `x: [u64; 31]`, `q: [u128; 32]` and the other
   fields `u64` in the order of the layout (`repr-c-array-field`,
   `const-array-repeat`); its functions read and write fields, and elements
   by constant index.
2. **Checked ends.** The end of a range uses `checked_add` taken apart with
   `match` (`checked`), so a range that wraps fails rule 1 or 2; rule 3
   checks `elr + 4` in the same way, so a return address within 4 bytes of
   $2^{64}$ fails it.
3. **Alignment by remainder.** Rules 1 to 4 test alignment with `%` or a
   mask on `u64` (`arithmetic`), not with a helper of the library.
4. **Results by index.** The write entries assign each result register by
   its index after `validate`, `x0` and `x1` or `x0` to `x5`, with no slice
   copy and no loop
   ([R2](../../../conventions/provable-subset.md#r2-iteratorany),
   `iterator-adapters`).
5. **No closures.** `match` and `?` take the place of combinators with
   closures
   ([R4](../../../conventions/provable-subset.md#r4-closures-as-callbacks),
   `option-combinators`, `r4-closure-callback`), and the checks complete
   before the first write
   ([rule 1](../../../conventions/provable-subset.md#1-check-then-execute)).
6. **Repeat expressions.** `Context::new` builds the zero registers with
   `[0; 31]` and `[0; 32]` (`const-array-repeat`), not with `from_fn` or
   `Default`.
7. **The error type.** `ContextError` is an enumeration with the five
   names of the contract; the functions return `Result` with it. Its name
   is unique among the enumerations of all the targets, so it differs from
   the `Error` of the fdt target
   ([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets),
   `r6-same-enum-name`).
8. **One shape for every board.** The module has no `cfg` and no interior
   mutability ([rule 7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
   [rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).

The qualification cases cover these shapes; the `u128` elements and the
alignment attribute of code shape 1 have cases of their own
(`u128-array-element`, `align-attribute`). Two cases translate the shapes
of the module together: `saved-context-frame`, a value of code shape 1
with its constants, a constructor by repeat expressions, a read of its
elements and a write of two results, and `try-then-indexed-writes`, a
check by `?` and then writes by constant index, code shapes 4 and 5.

## Not proved

- **The adapter.** The save and the restore are stated on the model of the
  specification alone; no theorem states that the assembly refines the
  model, or that a CPU holds the registers that the model gives. The rows
  of the [open obligations](contract.md#open-obligations) carry it.
- **The layout against the assembly.** `LayoutContiguous` states the table
  of the layout; that the assembly uses the offsets is shown by the
  constant assertions of guard 2 and by the QEMU tests, not by a theorem.
- **The return to EL0.** That a refused context is never restored by the
  return of the address-space component, and that the thread then ends by a
  user fault, are that component's and its open obligations.
- **Other writers of `CPACR_EL1`.** The model admits writes of FPEN by the
  save and the restore alone; that no other code of the kernel writes it is
  held by review.
- **`HCR_EL2`.** The traps that the model reads from FPEN need
  `HCR_EL2.{E2H, TGE}` other than `{1, 1}` where EL2 exists
  ([FP/SIMD and TLS state](contract.md#fpsimd-and-tls-state)); the platform
  gives it, and no theorem states it.
- **Steps.** No theorem states the number of steps of an entry or its time.
- **Concurrency.** The model has one CPU, and a saved context is written by
  its owner alone; the handover of a saved context between CPUs is not
  modelled.
