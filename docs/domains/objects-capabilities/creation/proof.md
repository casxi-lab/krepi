---
targets:
  - creation
planned: []
---

# Creation proof path

The proof path of the `creation` component: the target that is to refine the
[specification](specification.md) of the [contract](contract.md), the premises
of its theorems with the guards that keep them, the plan of the proofs of the
statements, the code shapes that the implementation adopts so that the tools
translate it into code a proof can rely on, its trusted boundary, its mutants
and what no theorem states. The module `creation` holds the nine roots. The
target is registered in `verification/targets.json` in the state `planned`,
with its name, module, description and roots alone
([proof targets](../../../formal-verification.md#proof-targets)). Its
obligations, its mutants and the lists of the functions that it proves and
reaches are registered with its proofs, as this page plans them; until then the
target is extracted and type-checked only when a run names it.

The statements of the specification itself, its invariants, its properties, its
alignment with the components that it composes and its specification tests, 145
in all, are registered in
[`verification/statements.json`](../../../../verification/statements.json) as
proved, with their theorems in seven modules below
[`verification/Krepi/Proofs/Creation/`](../../../../verification/Krepi/Proofs/Creation/)
([statements and
proofs](../../../formal-verification.md#statements-and-proofs)), and
[Statements of the specification](#statements-of-the-specification) describes
them module by module. They are not obligations of the target: its refinement
theorems take the invariants that they need as hypotheses
([premises](#premises)).

## Targets

### creation

| Field | Value |
| --- | --- |
| Name | `creation`, in the state `planned` |
| Module | `Creation`, the namespace of the generated definitions |
| Feature | `krepi.kernel.root`, [kernel root and the boot of the root](../../../features/kernel/root.md), which describes `boot_root` and `acknowledge`; [`krepi.kernel.dispatch`](../../../features/kernel/dispatch.md) describes `spawn_segment` with the load validation; [`krepi.kernel.creation`](../../../features/kernel/creation.md) describes the other operations |
| Entries | The 9 rows of functions of the [entry table](contract.md#entry-points), lines 132 to 140 of the contract, with the constants of line 131: one target, not split, since the rows are at most 12; none is excluded, since the module has no `unsafe` code, assembly or MMIO |
| Roots | The 9 functions that the rows name, below |
| Budget | The default of 1,800 s, one part ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry table
name, in the crate `krepi_kernel` of the root package and its module `creation`
([extractability](contract.md#extractability)): its `start_from`. The constants
`SPAWN_GRANTS`, `PROCESS_SLOT` and `THREAD_SLOT` and the value types `Staging`
and `Step` are not roots: the extraction reaches them through the functions
that use them.

| Line | Functions | Roots |
| ---: | ---: | --- |
| 132 | 1 | `krepi_kernel::creation::create_endpoint` |
| 133 | 1 | `krepi_kernel::creation::create_notification` |
| 134 | 1 | `krepi_kernel::creation::spawn_begin` |
| 135 | 1 | `krepi_kernel::creation::spawn_segment` |
| 136 | 1 | `krepi_kernel::creation::spawn_grant` |
| 137 | 1 | `krepi_kernel::creation::spawn_commit` |
| 138 | 1 | `krepi_kernel::creation::spawn_abort` |
| 139 | 1 | `krepi_kernel::creation::acknowledge` |
| 140 | 1 | `krepi_kernel::creation::boot_root` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths ([widths and
quantifiers](specification.md#widths-and-quantifiers)) and under the premises
below that its inputs need, the function returns the value that its
specification gives, with the state after it related to that of the
specification by the representation of the value types, or fails with the error
that its specification gives in the same order, and that a failure writes
nothing and gives no plan. Every loop of a function is bounded by the [work
bounds](contract.md#work-bounds) of its entry, so each refinement theorem shows
that the function returns. The mutants below name the theorem that each must
fail as the refinement theorem of a function; the registration gives each
theorem its Lean name. The parts of the relation that this component settles:

- **The staging record.** A `Staging` represents the `Record` of its process
  slot, whose two parts stand side by side: what `spawn_begin` and the calls
  after it have staged, with the plan of the image as the representation of the
  loading component gives it and the grants as a fixed array with their number;
  and the cursor. The cursor of the code holds the frame of the first private
  page that has no mapping plan yet, and that of the specification a step
  alone; the relation says that this frame is the one at that place of the
  committed chain of the child, which the takes of the commit have made. The
  cursor of the code also holds the two handles of the result, which the
  specification reads from the creator's table at the last `acknowledge`
  (`Core.handleAt`); the relation says that they are those of the entries of
  that table at the two staged slots, which no write changes from the commit to
  its result.
- **The plans.** A plan of the code is a write plan of the page-tables
  component or a frame plan, and a `Plan` of the specification what it changes:
  the copy of the lower kernel set, the mapping of one page with its address,
  source and access, or the copy of bytes into a private page. The relation is
  that the write plan is the one that `Tables::clone_kernel_from` or
  `Tables::map_page` gives for that address, source and kind, and that the
  private page `n` of the specification is the frame at the place `n` of the
  chain. That the commit gives one plan and `acknowledge` each that follows, in
  the order of `State.acknowledge`, is part of the refinement of both.
- **What follows the write-back.** The specification makes a creation one step.
  The code admits the new thread in a second write set, takes the ASID, writes
  the record of the address space, takes the frames and writes the first of
  them into the cursor, all after the write-back of its first write set
  ([check and execute](contract.md#check-and-execute)), so the refinement
  theorems of `spawn_commit` and of `boot_root` relate the state
  after the last of these writes, and before the first plan is executed, to the
  state after the step.
- **The injected fault.** The theorems are of the image without fault-injection
  points, so of the entries of the specification with none armed. That a fault
  leaves the state from before the entry is stated of the specification
  (`RefusalChangesNothing`) and tested of the code at each point.

### Premises

The refinement theorems take these hypotheses where a function needs them. Each
is an invariant of the specification
([invariants](specification.md#invariants)), a premise of the proof path of a
component that the target reaches, a rule that a caller keeps, or a
representation of a value of the code. The translation does not show which
module may build a value, so the [compile-time guards](#compile-time-guards)
make each premise of a value true of every value that another module holds. In
the first column an invariant stands for the statements of its establishment
and of its preservation, which the [specification](specification.md#invariants)
names by it.

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| The lower layer keeps `FirstCaps.Holds`: the invariants of the composed layer of the capabilities component, `FirstCapsHold`; that the usage of the capability slots of a process is the number of its filled entries, `SlotsExact`; that its limit is the size of its table, `SlotLimits`; and `OrdinaryOnly` | `ObjectTable::new` and `Tables::new` at boot (`Init<Invariant>` of the lower layer) | The four entries that create, each a step of that layer by its projection, and every transition of the objects and capabilities components (`<Transition><Invariant>`) | Every entry that resolves a reference or looks up a handle; the four entries that create, whose installations and copies then never fail: the charge of a filled entry stays within its limit, and the slot of an entry is empty |
| The state keeps `State.WellFormed`: the object table and the state of the budget-ledger layer are well-formed for their components, each field of the slots has one element for each slot of its pool, there are one staging record and one ASID for each process slot, the limits of loading are compatible, and what is staged has the shape that the staging operations write | `ObjectTable::new`, `Ledger::new` and the step `Limits` of `loader::validate` at boot (`InitWellFormed`) | Every entry (`<Entry>WellFormed`); guard 1, by which every staging record is one that the module wrote | Every entry: an index that a reference, a link or a cursor holds lies within its array, a staged slot within its table, and the number of the segments and of the grants within the arrays of the record |
| `State.StagingOfLive`: a slot without a process has the empty record | The boot | The entries (`<Entry>StagingOfLive`), and the release of a process slot, which clears the record with the other fields of the process ([child processes](contract.md#child-processes)) | `spawn_begin` of a new process, which finds nothing staged; `spawn_commit` and `boot_root`, whose new process has no record of its own |
| `State.GrantSlotsDistinct`: the slots that a staged creation names differ | `spawn_begin`, which refuses two equal slots | `spawn_grant`, which refuses a fixed slot and a taken one; the other entries (`<Entry>GrantSlotsDistinct`) | `spawn_commit`, whose installations and copies each find their slot empty |
| `State.PlanWithin`: a staged plan is that of an image of the directory, and its segments are apart, below the guard and within the image | `spawn_begin`, whose plan has no segment | `spawn_segment`, by the step of `loader::validate`; the other entries (`<Entry>PlanWithin`) | `spawn_commit` and `acknowledge`, whose sums of an offset and an address do not overflow and whose mappings never meet a page that is mapped |
| `State.CursorSettled`: the step of a cursor is that of a plan of its creation, whose child or root is live, whose thread has no context yet and whose two new capabilities are in the slots that were staged | `spawn_commit` and `boot_root`, which write a cursor at step 0 | `acknowledge`; the dispatch and the boot wiring, which run no other entry on this state between two plans of a creation | `acknowledge`, which finds the plan that follows, or the thread and the handles of its result |
| `State.ChildrenLinked`: the children of a process are linked in both directions, each once | The boot (`InitChildrenLinked`) | `spawn_commit` (`SpawnCommitChildrenLinked`); the reap of the lifecycle component, which unlinks a child | `spawn_commit`, whose creator, child and former last child are three slots, so that the three writes of links are of three items |
| `State.ThreadsPaired`: every live thread names its live process, of the same owner | The boot | The entries that occupy a pair (`<Entry>ThreadsPaired`); the reap, which releases both slots in one write set | `create_endpoint`, which reads the process of a thread; `spawn_commit`, for the charge of the current dispatch; the last `acknowledge` |
| `State.PoolsAgree`: the ledger sees the thread pool of the object table, and each live process has an address space with an ASID of its own | The boot, which builds both from one object table | The entries that occupy a thread slot and take an ASID (`<Entry>PoolsAgree`); the end of a process, which releases its ASID in phase 6d of its destruction and its thread in both components at its reap; from 6d to the reap its slot is occupied and holds no ASID, so the invariant does not hold and the statements that take it do not apply | `spawn_commit` and `boot_root`: the thread slot that `ObjectTable::choose` gives is free in the ledger, and the ASID that `Asids::choose` gives is that of no process |
| The caller of a commit runs, `Core.CreatorRuns`: its thread is live, its process owns the staging record, and it is the current thread when there is a dispatch | The dispatch, which passes the running thread of the system call with the one process of that thread | - | `spawn_commit`, whose admission reads the class and the holdings of that thread and whose charge is that of its dispatch |
| The private pages of the plan of the root are within `root_private_pages` of the loading part | The check of `boot_root` before its first write, which refuses a plan with more pages with `QuotaExceeded` ([the boot of the root](contract.md#the-boot-of-the-root)); the step `Limits` of `loader::validate` keeps the same bound for the capacity record on QEMU virt, and is to keep it on the Raspberry Pi 5 (planned) | - | `boot_root`, whose charge of these pages then lies within the limit that it has written |
| The limits of loading are those that the step `Limits` accepted, one value for every entry, and a staged plan keeps the premise `Plan.WellFormed` of the [loader target](../../runtime-sdk/dispatch/proof.md#premises) | The boot wiring; `Plan::new` | No entry writes the limits; a segment step that accepts, and the private fields of a plan in the module `loader` | `spawn_segment` and `spawn_commit`, which call `validate`; the plans, whose number the limits bound |
| The time `now` does not decrease and stays below $2^{63}$, and the ledger keeps the premises of the [budget-ledger proof path](../../scheduling/budget-ledger/proof.md#premises) | The architecture crate, which reads the counter once on entry; the premises of that proof path | The entries of that component | `spawn_commit`, whose `scheduler::requeue` charges the dispatch up to `now`; `ledger::admit` in `spawn_commit` and `boot_root` |
| Each field that an entry reads or writes is under its token, held by one CPU at a time from the first check of a transaction to its last write: those of the process slots of the creator, the child and the former last child, and that of the thread pool; for a commit that of the child to its result and that of the page pool to its last take; with one CPU, the executing CPU | The caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Creation.Tokens` |
| The write-set buffer has room for the items of the entry, at most 27 for the first write set of a commit, and 8 for that of the boot, within $W$ = 64 | The caller, which lends an empty buffer ([check and execute](contract.md#check-and-execute)) | - | Every `stage`, whose `WriteSetFull` the entries then never meet |
| A `usize` has 64 bits | The extraction triple `aarch64-unknown-none` | - | Every refinement theorem, for the platform that it is about; it restricts no input |
| The copies of the ledger and of the scheduler hold nothing at the start of an entry, and the thread pool has at most `RECORDS` = 256 slots | `Ledger::commit` and `RunQueues::commit` of the write set before; for the pool `KernelRoot::new`, which refuses a larger one | Each write set, which ends with its commit or its discard | `spawn_commit` and `boot_root`, whose `ledger::admit` and `scheduler::admit` read and write through the copies |

No premise takes the functional invariants of the composed layer of the objects
component, such as that a usage is within its limit
(`Kernel.RecordsWithinLimits`): `State.WellFormed` holds that the object table
is well-formed, and no statement of this component takes more. Those invariants
hold of every state that the entries reach, since each entry is one step of
that layer, or none, by `CreateEndpointProjects`, `CreateNotificationProjects`,
`SpawnCommitProjects`, `BootRootProjects` and `OthersProject`, and the steps of
that layer preserve them.

Two values are no premises. A handle, a slot, a mask, a share, an amount, the
entry and the class of a call are arguments, for every value of which the
theorems hold. And the encoding of the classes is a parameter of the
specification: the theorem of `spawn_commit` takes the one of the ABI
inventory, a definition on the statement side that the change that registers
the obligations writes.

The functions of components without a specification give no premise that
another target proves. The refinement theorems of the roots that reach them
take as a hypothesis that each acts on the projection of its state as the local
abstraction of the specification does ([core](specification.md#core)): that
`scheduler::admit` makes the new thread ready, that `Asids::take` gives the
chosen ASID at its next generation, and so on for each function that [unclosed
dependencies](#unclosed-dependencies) lists. Such a hypothesis is one of the
statement, for a person to review, and no premise of the registry.

### Compile-time guards

Premises that the translation does not show are fixed when the code compiles
([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)), each
with a compile-fail case below `kernel/compile-fail/` that the `subset` step
runs ([mechanical
checks](../../../conventions/provable-subset.md#mechanical-checks)):

1. **Private fields of `Staging`.** Every field of a staging record, what is
   staged and the cursor with its frame, is private to the module, so that a
   record is one that the entries wrote: the slots are below `capability_slots`
   and differ, the masks are those of their kinds, and a cursor is that of a
   creation whose write set is written back. The case writes a struct literal
   of the type in another module and expects `E0451`. The core keeps the
   records in the kernel root, in a table by process slot; the guard is the
   same.
2. **No duplication of `Staging`.** The type is not `Copy` or `Clone`. A copy
   would let two cursors of one creation diverge, so that a plan could be given
   twice or an initial context written into a thread that already runs, or a
   discarded staging be put back. The case derives `Clone` for the type and
   expects the assertion of rule 6 to fail the build with `E0283`.
3. **No duplication of the kernel root.** `KernelRoot`, `SlotTables` and
   `CallTables` are not `Copy` or `Clone`: the theorems speak of one state of
   each slot, and a copy would be a second. A case for each type derives
   `Clone` for it and expects `E0283` in the same way.

A `Step` needs no guard: no entry takes one back, so no theorem rests on where
one came from.

Rules that the guards do not keep stay with their callers. The links of the
children, the state of a process and the process of a thread are fields that
the lifecycle component writes; that no other component writes them is the rule
of the [state fields](contract.md#state-fields). That a plan is executed once
and before the next `acknowledge` is a rule of the [round trip of
plans](../../runtime-sdk/dispatch/contract.md#the-round-trip-of-plans). And the
guards of the components below hold here as they do there: the plan of an image
comes from the module `loader`, the lower tables from `page_tables`, an entry
of a capability table and a quota record from their modules, and the choice of
an ASID, which `Asids::take` uses up, from `address_space`. The enumeration of
the errors is a value whose every variant the specification describes, and
carries no premise. The `subset` step also checks the module for `static mut`,
interior mutability and `cfg` outside its allowlist ([rules 7 and
8](../../../conventions/provable-subset.md#8-no-interior-mutability)).

### Cluster and budget

The target reaches the functions of eleven other modules, since a creation
composes the components below it. Those with a specification it proves again,
on its own generated types and for every input under the premises of their
proof paths, and lists them in its `proves` with the functions that they reach
in turn, as the capabilities target does for those of the objects component, so
it depends on no theorem of another target. Which lemmas of their proof sides
its proof modules may import, the `*Lemmas` modules that hold no registered
theorem, is settled when its proofs are written.

| Component | Functions | Proved by |
| --- | --- | --- |
| [Objects](../objects/proof.md) | `ObjectTable::resolve`, `choose` and `occupy`; `Capacities::root_limits`; `QuotaRecord::check`, `charge`, `split` and `start_root`; `WriteSet::stage` and `commit` | The formal target `objects` |
| [Capabilities](../capabilities/proof.md) | `Tables::lookup`, `install`, `reserve` and `commit` | The formal target `capabilities` |
| Capabilities | `Tables::check_source`, `check_depth`, `check_slot` and `write_counts` | The formal target `ipc` ([unclosed dependencies](../capabilities/proof.md#unclosed-dependencies)) |
| [Budget ledger](../../scheduling/budget-ledger/proof.md) | `ledger::admit` and `available`; the charge that `scheduler::requeue` makes | The formal target `budget-ledger` for the two entries and for `charge` |
| Budget ledger | `ledger::charge_if` and `Ledger::commit` | The formal target `ipc` |
| Budget ledger | `ledger::check_root_flag` | None: an [open obligation](../../scheduling/budget-ledger/contract.md#open-obligations) of that component |
| Budget ledger | `ledger::check_amounts` and `ledger::check_holdings` | None: open obligations of that component |
| [Scheduler](../../scheduling/scheduler/contract.md#open-obligations) | `scheduler::check_class` | None: an open obligation of that component |
| [Page tables](../../memory/page-tables/proof.md) | `Tables::clone_kernel_from` and `Tables::map_page` | The formal target `page-tables` |
| [Context](../../boot-platform/context/proof.md) | `Context::new` | The formal target `context` |
| [Loading](../../runtime-sdk/dispatch/proof.md#loader) | `Plan::new` and `validate`; `Plan::offset` and `Plan::segment`, which only read a plan | None: the planned target `loader` is to prove the first two, and this target the reads |
| [VM](../../memory/vm/proof.md#vm) | `Pool::free`, `Pool::take` and `Pool::next`, and `Regions::new` | The formal target `vm` |
| [Lifecycle](../lifecycle/proof.md#lifecycle) | `lifecycle::is_alive` and `lifecycle::init`; `lifecycle::chain_end`, which only reads a link | None: the planned target `lifecycle` is to prove the first two, and this target the read |
| [IPC](../../ipc-waits/ipc/proof.md) | `ipc::init_endpoint` | The formal target `ipc` |

The target is registered without any premise of another one
([premises](../../../formal-verification.md#premises)). The functions of
the table that a formal target proves could be cut instead of proved again,
each with a premise that
restates the registered theorem of its target over the generated types of this
one. In the other direction this target gives no premise to a registered one:
the entries of the dispatch component, which have no target, and the boot
wiring are to rely on its refinement.

The functions of the address-space and scheduler components have no
specification yet, and the target leaves them open
([unclosed dependencies](#unclosed-dependencies)).

**External items.** With the code shapes below the target is to reach no
external item without a model, so its `unconstrained` is to be empty and no
function is `opaque`. No formal target has an `opaque` entry today, and of
their `unconstrained` lists only that of `fdt` has one, `core::str::as_bytes`;
this module handles no string, so no item is declared by two targets, which a
Lean module could not import together
([R6](../../../conventions/provable-subset.md#r6-enumeration-names-across-targets)).

Estimates for the budget:

- The gate: the target keeps the default budget of 1,800 s for its extraction,
  the type check of its generated definitions, the build of its proofs and its
  mutants, one part, measured against that budget when its obligations are
  registered, and split into parts if it exceeds it. It reaches the functions
  of more components than any registered target, so a split may be needed, with
  `spawn_commit` and `boot_root` in a part of their own.
- The lane `creation` holds the modules of the statement side of the component,
  24 modules of 7,890 lines, and its 36 proof modules, with the budget of
  2,400 s. Its proof modules import lemma modules of the objects, capabilities,
  budget-ledger and loading proofs. Its modules import the specifications
  of the objects, capabilities, budget-ledger, loading and context
  components, for the alignment with the IPC component and the replay also
  those of the IPC and waits components, for the replay the builder of the
  tests of the lifecycle component too, and the builders of the tests of
  the first two. The replay of the 170 cases of the vector file is a
  separate run of
  `cargo xtask formal vectors`, once the contract names it beside the file.

### Statements of the specification

The 145 statements are proved in the lane, apart from the target. No proof
module is to import one that holds a registered theorem; what several of them
share goes into `*Lemmas` modules beside them.

| Module | Statements | Plan |
| --- | ---: | --- |
| `FirstCaps` | 27 | Each of the four transactions is the occupation with its splits and charges and then one installation or copy after another. The preservation of `FirstCapsHold` follows from that of the composed layer of the capabilities component by each of these steps, and that of `SlotsExact` from one lemma, that an installation raises the charge and the number of the filled entries by one each. The other transitions are a case split over those of that layer. The three statements of the reachable states follow by induction |
| `Invariants` | 81 | One lemma for each entry says which fields it writes. The five entries that write no slot of an object but the record or a context, and the two that create one object, then keep most of the eight at once, since they leave the fields that the invariant reads. What remains is the boot and the commit, invariant by invariant, on the state that their transaction gives, and `CursorSettled` of `acknowledge`. `ReachableHolds` follows by induction, with that of the lower layer |
| `Errors` | 1 | Entry by entry: the checks in their order against the rows of the table, one check at a time, and then that the write phase gives no error on a state that keeps the invariants, which the charge of a filled entry and the empty slots of `GrantSlotsDistinct` carry |
| `Properties` | 7 | From the same lemmas on what an entry writes: the properties of a success read the state after the transaction field by field; `ChildStartsWithGiven` takes two lemmas more, that a copy comes last among the children of its source and leaves every other entry but for its links, and that the walk of the children of the creator after the commit is the walk before it and then the child, while no other walk changes; `CommitRechecks` follows from the table of the commit; `RefusalChangesNothing` from the place of the fault, after every check; and `PlansInOrder` from the list of the plans of a record, whose length the cursor bounds |
| `Align` | 8 | From the transactions of the lower layer, each of which is one step of that layer by the definition of the entry and one of the objects component, and from the admission, which is one of the budget ledger; the other entries leave the layers as they were by definition |
| `AlignIpc` | 1 | By unfolding `init_endpoint` of the IPC component on the state after the creation, whose thread the lookup has resolved |
| `Stp` | 20 | Closed terms: one decision of the kernel (`decide +kernel`) evaluates each test, without a raised heartbeat limit |

The 115 witnesses of the specification are proved already, in the specification
([witnesses](specification.md#witnesses)).

## Trusted boundary

The target relies on these rows of the [trusted
boundary](../../../formal-verification.md#trusted-boundary): the Lean kernel
and the three standard axioms; Mathlib and the Aeneas Lean library; Charon, the
Rust nightly and Aeneas; and the compiler, which no proof covers. It relies on
no assembly, `unsafe` code, atomics, IRQ path or hardware: the module has none
([extractability](contract.md#extractability)). The execution of the plans that
it gives is outside it, in `krepi_arch::mmu::apply` and
`krepi_arch::frames::apply`, rows of the open obligations of the
[page-tables](../../memory/page-tables/contract.md#open-obligations) and
[VM](../../memory/vm/contract.md#open-obligations) contracts. A plan of the
tables of a child is executed while no CPU holds a translation of them but
those of the global leaves that the copy writes again with the same bits, a
premise of the adapter that no theorem states. A slot that is used again keeps
it by the order of the
[address-space contract](../../memory/address-space/contract.md#address-spaces-and-asids),
in which the invalidation of the ASID comes before the plan of `Tables::reset`.
The open obligation of `lifecycle::destroy_step` carries that order.

The target is to add no item to the boundary:

- **Cut points.** None, and no `opaque` entry: no function of the module reads
  hardware or global state, and the time is an argument.
- **Models and trusted axioms.** None: no item of `models.json` or `tcb.json`,
  and no `trusted_axioms`. The witnesses use `decide +kernel` or the cases of a
  token, which the kernel checks, and no native decision.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of references, kinds or errors, which would
  stay unverified: it compares references field by field, and kinds, classes
  and steps with `match`.
- **Unconstrained items.** None when the module keeps the [code
  shapes](#code-shapes). Each library item below would otherwise be reached as
  an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The grants of a staging, the segments of a plan, the takes of the frames | Code shape 6 |
| `Option::clone`, through a repeat expression of an `Option` | The array of the grants of a record | Code shape 7 |
| `Option` and `Result` combinators that take closures, and `From` through `?` | The lookups and the errors of six components | Code shape 3 |
| `u64::is_multiple_of`, `div_ceil` | The entry of a commit; the pages of a segment | Code shape 5 |
| `From` and `TryFrom` between integers | The fields of the packed registers | Code shape 5 |

## Unclosed dependencies

The rows of the contract's [open obligations](contract.md#open-obligations) for
`create_endpoint`, `spawn_commit`, `acknowledge` and `boot_root` stay open
beside the target: it proves each of them against this specification, in which
the state of the components below is a local abstraction, and what the entries
do to that state itself is the proof of object lifetimes, waits and sequential
composition, by release 0.2.

The `unclosed` of the target is to list the functions that it reaches and does
not prove, those of components without a specification:

| Functions | Component | Local abstraction |
| --- | --- | --- |
| `scheduler::check_class`, `scheduler::running`, `scheduler::requeue`, `scheduler::admit` and `RunQueues::commit` | [Scheduler](../../scheduling/scheduler/contract.md#open-obligations); no specification in release 0.1 | `Core.ready` and `Core.dispatch`; the charge and the admission are steps of the budget-ledger layer |
| `Directory::entry`, `TablePool::segment`, `Asids::choose`, `Asids::take` and `Space::new` | [Address space](../../memory/address-space/contract.md#open-obligations); its target is planned, without a specification | `State.directory`, `Core.asids` and `Core.spaces` |

They are functions of the crate, not external items, so they are never
`unconstrained`: the extraction translates them, and the refinement theorems of
the roots take as a hypothesis that each acts on the projection of its state as
the local abstraction does ([premises](#premises)). When one of these
components has a specification before this target is registered, the target
proves its functions again instead and the row goes. Where the translation of
one of them reaches what the extraction cannot translate, the registration of
the obligations cuts it, with its source and its reason, still in `unclosed`;
such a cut is a cut point of the boundary, which the guard reviews
(`registry-opaque-added`), and this page then lists it.

The adapter that finds the per-CPU record of the executing CPU and masks its
interrupts is a row of the open obligations of the
[objects](../objects/contract.md#open-obligations) contract, and those that
lend its scheduler record and its ledger rows of the
[scheduler](../../scheduling/scheduler/contract.md#open-obligations) and
[budget-ledger](../../scheduling/budget-ledger/contract.md#open-obligations)
contracts; the write-set buffer comes to the entries as an argument.

## Mutants

The target is to register 24 source mutants, 1 to 3 for each row of the entry
table, among them the defects that the rules exclude: a creation that another
process pays for (`endpoint-any-process`), a commit that trusts what a check of
the staging found (`commit-source-unchecked`), a child that starts with a
capability that nobody gave it (`commit-mask-zero-filled`), and a page that is
mapped before its bytes are copied (`acknowledge-map-before-copy`). Each mutant
is to be registered with its file, the text that it finds and replaces and the
theorems that must fail once the code exists; the table describes the edit, and
the final list follows the classes that the implementation finds applicable.

| Name | Line | Source change | Must fail |
| --- | ---: | --- | --- |
| `spawn-grants-five` | 131 | `SPAWN_GRANTS` is 5 | Refinement of `spawn_grant` |
| `endpoint-any-process` | 132 | `create_endpoint` does not compare the process of `create` with the caller | Refinement of `create_endpoint` |
| `endpoint-thread-first` | 132 | Of two lookups that fail at the same place, `create_endpoint` returns the error of `thread` | Refinement of `create_endpoint` |
| `endpoint-process-unchecked` | 132 | `create_endpoint` binds a thread whose process is no longer alive | Refinement of `create_endpoint` |
| `notification-control-charge` | 133 | `create_notification` charges the control usage of the caller | Refinement of `create_notification` |
| `notification-pool-first` | 133 | `create_notification` chooses the slot of the pool before it checks the quota | Refinement of `create_notification` |
| `begin-child-uncounted` | 134 | `spawn_begin` checks the share of child processes without 1 more for the child | Refinement of `spawn_begin` |
| `begin-over-cursor` | 134 | `spawn_begin` accepts a record that holds a cursor and replaces it | Refinement of `spawn_begin` |
| `begin-image-after-rights` | 134 | `spawn_begin` reads the directory after it has checked the rights of `create` | Refinement of `spawn_begin` |
| `segment-staging-first` | 135 | `spawn_segment` refuses an empty record before it checks the form of the segment | Refinement of `spawn_segment` |
| `segment-refusal-clears` | 135 | A refused segment empties the staging record | Refinement of `spawn_segment` |
| `grant-fixed-slot` | 136 | `spawn_grant` accepts the slots 0 and 1 of the child | Refinement of `spawn_grant` |
| `grant-rights-unchecked` | 136 | `spawn_grant` looks the source up with GRANT alone and not with the requested rights | Refinement of `spawn_grant` |
| `commit-source-unchecked` | 137 | `spawn_commit` does not look up the source of a grant again | Refinement of `spawn_commit` |
| `commit-slots-charged-twice` | 137 | `spawn_commit` charges the creator two capability slots beside the charge of `install` | Refinement of `spawn_commit` |
| `commit-mask-zero-filled` | 137 | `spawn_commit` fills a fixed slot whose mask is 0 with every right of its kind | Refinement of `spawn_commit` |
| `abort-over-cursor` | 138 | `spawn_abort` empties a record that holds a cursor | Refinement of `spawn_abort` |
| `abort-keeps-grants` | 138 | `spawn_abort` removes the plan and keeps the grants staged | Refinement of `spawn_abort` |
| `acknowledge-map-before-copy` | 139 | `acknowledge` gives the mapping of a page of an RW segment before the copy of its bytes | Refinement of `acknowledge` |
| `acknowledge-keeps-staging` | 139 | The last step empties the cursor and keeps what was staged | Refinement of `acknowledge` |
| `acknowledge-stack-base` | 139 | The initial context has the base of the stack in place of its end | Refinement of `acknowledge` |
| `boot-twice` | 140 | `boot_root` does not check the root flag of the ledger | Refinement of `boot_root` |
| `boot-one-slot` | 140 | `boot_root` accepts a table of 1 slot | Refinement of `boot_root` |
| `boot-ordinary-pair` | 140 | `boot_root` occupies the pair of the root in the ordinary class | Refinement of `boot_root` |

### Specification mutations

Two changes of the specification check that the refinement theorems bind it, by
hand, until a tool makes such changes. Each leaves an item as it was that the
contract writes, and is expected to make the refinement theorem of its function
fail; when that theorem still holds, the specification is weaker than the
implementation where the change lies, and that is recorded as a finding.

| Change | Expected outcome |
| --- | --- |
| `Core.linkChild` leaves the former last child of the creator without its next sibling | The refinement theorem of `spawn_commit` fails for a creator that has a child, whose former last child the implementation links to the new one ([check and execute](contract.md#check-and-execute)); so do the statements `SpawnCommitChildrenLinked` and `ChildStartsWithGiven` and the specification test `NoChangeAccepted` |
| The last step of `State.acknowledge` empties the cursor and keeps what was staged | The refinement theorem of `acknowledge` fails on the last plan of a commit, after which the implementation empties the record ([child processes](contract.md#child-processes)); so do the property `PlansInOrder` and the specification tests of a second creation by one creator, such as `StagingsAccepted` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools translate
every root into code that a proof can rely on. Each cites the [provable Rust
subset](../../../conventions/provable-subset.md) or the qualification cases
that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules. They compose several components,
   so they receive the kernel root of
   [rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)
   by `&mut`, and beside it the ledger, the run queues and the write-set buffer
   of the executing CPU by `&mut` ([rule
   8](../../../conventions/provable-subset.md#8-no-interior-mutability)), and
   the storage of the lower tables, which the boot wiring or the dispatch lends
   for one call. The kernel root holds the page pool and the limits of
   loading; the directory comes in by `&`, with the entries that need
   it. An entry does no more with the kernel root than lend its parts apart,
   once and in one call, to the function that holds its body, since the tools
   run out of memory on a function that lends the whole root again and again
   ([constructs the tools do not
   support](../../../conventions/provable-subset.md#constructs-the-tools-do-not-support),
   `root-lent-in-parts`). That function and those below it take the parts that
   they use: the object table, the capability tables, the ASIDs and the tables
   of the slots by reference, and the capacities, the number of the first pool
   and the table pool by value. A function that branches takes the object table
   by `&mut`, also where it only lends it by `&` in its calls
   (`mut-table-lent-shared`, `components-in-one-write-set`), since the tools do
   not translate a branch or a loop that joins over a table taken by `&`
   (`shared-table-read`, `shared-table-loop`). A function without a branch
   takes it by `&`: it makes its calls, the later ones also after one that
   failed, and gives their results to a function that takes no table and gives
   the first error.
2. **The checks of an entry in a function of their own.** Every check of an
   entry is in one function that takes the parts of the kernel root that the
   checks read, the object table by `&mut`, since it branches, and the others
   by `&` or by value, and gives a value that holds what the checks have fixed,
   the slots, the choices of the pools and of the ASID, the objects that the
   lookups found and the private pages, as `Checked` of the specification does,
   or the error; the write phase takes that value. It does not take
   `&KernelRoot`: the kernel root holds fields of the type `&mut`, and the tools
   refuse a function that branches or loops while it holds a shared reference to
   such a structure (`shared-table-read`, `shared-table-join`,
   `shared-table-loop`). The three checks of `acknowledge`, which fix no more
   than the cursor and the base of the segment, stand at the head of the
   function that holds its body. A row of a table is read by value before a
   `match` on it (`element-enum-match`, `element-enum-by-value`). Where the
   checks of several components meet, their results are taken apart in the
   order of the places (`staged-plan-results`, `result-array-by-value`,
   `checks-before-loop`).
3. **One error type.** An entry returns `Result` with one error enumeration of
   the names of the [contract](contract.md#errors), `CreationError`, and the
   error of an entry below is matched to it without a conversion through `From`
   (`error-conversion`, `option-combinators`). An error of the write phase,
   which the premises exclude, is not dropped: the entry discards the write set
   in progress and returns it, in a variant that holds the error of the
   component, as the contract states ([errors](contract.md#errors), Totality),
   a commit as the step `Failed`, apart from a refusal, and the theorem shows
   that none comes.
4. **The checks of an admission before the choice of a slot.** The contract
   places the class and the ceiling, and then the amounts, in the caller's
   quota, before `ObjectTable::choose` ([quotas and
   admission](contract.md#quotas-and-admission)).
   `scheduler::admit` and `ledger::admit` take the
   reference of the new thread and refuse one that does not resolve, so they
   run after the occupation of its slot, when a refusal would no longer be one
   before the first write. The same holds of the form of the amounts, which the
   contract places with the form of the arguments. So functions
   of their own make these checks alone, for a creator that exists,
   and write nothing: `scheduler::check_class`, the class and the
   ceiling against the class of the creator; `ledger::check_amounts`,
   the form of the amounts; and `ledger::check_holdings`, each amount against
   its holding. The specification states each apart (`Core.checkClasses`,
   `BudgetLedger.amountsValid`, `Core.checkAmounts`), and `admit`
   makes them with the same functions below, so that each check is proved once.
   The boot of the root has one check of this kind, that of the root flag, which
   `ledger::check_root_flag` makes. `ledger::admit` keeps its own comparison of
   the flag and does not call that function: the target `budget-ledger` proves
   its code as it stands, and each of the two reads one field.
5. **Exact arithmetic.** The fields of a packed register are taken out with a
   shift and a mask, and compared before a cast with `as` narrows them; the
   share of child processes with 1 more, the end of a segment and the private
   pages of an image are sums whose operands are bounded by the width of a
   field or by a check before them, or a `checked_add` taken apart with `match`
   (`arithmetic`, `checked`, `integer-conversions`). A number of pages is a
   quotient by 4096 with one more for a remainder.
6. **Index loops, bounded.** The grants, the segments of a plan, the initial
   capabilities and the takes of the frames are loops with a counter, each in a
   helper function with one loop, not iterator adapters or `for` loops (R2,
   `index-loop`, `single-loop`), bounded by `SPAWN_GRANTS`, `MAX_SEGMENTS` and
   the private pages of an image ([rule
   4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)). No
   loop walks the plans of a creation: each `acknowledge` works out the one
   that follows from the staged plan and the cursor.
7. **A record of fixed size.** A `Staging` holds the cursor and, beside it, the
   plan of the image and the rest of what is staged,
   as in the specification: the fields of the registers
   and an array of four grants with their number, which starts from a grant of
   zeros by a repeat expression (`const-array-repeat`). The record has no
   collection ([rule
   2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)), no
   reference and no array of `Option`. Whether a cursor is held and whether a
   plan is staged are two fields of their own, from which the state of the
   record is read, and an empty record is zero in every byte, so that the table
   of the records lies in zeroed storage of the image. The empty record is a
   constant whose initializer calls the `const fn` `Plan::new`, and it is
   written whole into the slot (`constant-from-const-fn`, which the
   qualification of the gate is the first to extract).
8. **The order of the writes of a creation.** The writes of the first write set
   of a creation are made on the copies, so their order is free where an entry
   reads what another has written, and the specification fixes the state after
   them alone. The code of the components below fixes this much.
   `Tables::install`, `reserve` and `commit` read an object slot through the
   copies of the write set, so they find the new objects after `occupy` in the
   same one. `start_root` refuses a record with a usage of a split item, so the
   charge of the root's private pages follows it. `ledger::admit` and
   `scheduler::admit` resolve the new thread in the object table as it is after
   the last write-back, so they refuse a thread that the same write set
   occupies. The boot of the root and a commit therefore write the occupation
   back first, and admit the thread in a second write set, with no refusal and
   no fault-injection point between the two
   ([the boot of the root](contract.md#the-boot-of-the-root),
   [a commit](contract.md#child-processes)); the
   [specification](specification.md#commit) leaves the number of write sets
   open. The form of the amounts, the class, the ceiling and each amount of a
   commit are checked alone, at the same `now` as the admission, before the
   first write (shape 4). In the second write set of a commit
   `scheduler::requeue` comes before `ledger::admit`, which brings the record
   of the creator up to date, and that before `scheduler::admit`, which reads
   the credit of both threads through the copies of the ledger.
9. **The context of a new thread.** The write set holds a copy of at most 744
   bytes for each item, and a saved context has 816 bytes
   ([context](../../boot-platform/context/contract.md#initial-context)), so the
   last `acknowledge` cannot stage a context as the copy of a thread slot. The
   key of the thread slot is staged, and the entry and the top of the stack, two
   words, are kept beside the buffer; after the write-back `Context::new` of
   them is written straight into the row of the thread in the table of saved
   contexts, so that no second copy of a context lies on the stack
   (`saved-context-frame`).
10. **Plans.** The plan of `map_page` is a value; that of `clone_kernel_from`,
    the first of a creation, is an iterator that borrows the two sets of tables
    until its last step (`plan-iterator-from-mut`). So a `Step` has a lifetime,
    that of the segments and of the lower kernel set, which a call receives
    together; the borrow ends before `acknowledge` is called, and the entry
    forms the plan that follows from the state alone. `acknowledge` stages the
    process slot for the next cursor before it calls `map_page`, which records
    the tables that it takes in the set itself, and writes back after it.
11. **One shape for every board.** The capacities and the limits of loading are
    values, not a `cfg` ([rule
    7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
    `cfg-shape`), and a fault-injection point is the armed point of the
    write-set buffer, whose test configuration the objects component keeps
    apart from the image that is proved.
12. **Visibility.** The items are `pub(crate)`, except `boot_root`,
    `acknowledge`, the constants and the value types that the two take and
    return, as [extractability](contract.md#extractability) states.

The qualification cases cover these shapes one by one. A shape of the
implementation that no case records gets a case of its own before the target
is registered as formal. The shapes of the kernel root have theirs: a structure
with a field that borrows another by `&mut` (`borrowed-structure-in-field`), a
structure with three fields that borrow for one lifetime, which an entry lends
apart once (`root-lent-in-parts`), and a plan that borrows from one element of a
slice taken by `&mut` (`plan-from-slice-element`).

## Not proved

- **The steps of the other components.** The reachable states of the upper
  layer are those of the nine entries. That the reap, a kill, a dispatch and
  the commits of VM pages preserve the eight invariants of that layer, on the
  fields that it adds, the links, the states of the processes, the processes of
  the threads, the bound threads, the run queues, the dispatch, the ASIDs, the
  address spaces, the frames, the contexts and the staging records, is carried
  by the proof of object lifetimes, waits and sequential composition, by
  release 0.2, with the specifications of the lifecycle and VM components. The
  statements of preservation take no reachability, so they compose with it;
  that of `State.CursorSettled` with the steps that run while no cursor is
  held. `State.PoolsAgree` is the exception: from phase 6d of the
  destruction of a process to its reap it does not hold.
- **No entry between two plans.** That a commit runs to its result in one
  transition, that each plan is executed once and before the next
  `acknowledge`, and that no other entry touches the tables or the chain of the
  child in between ([CREA-R05](requirements.md#crea-r05),
  [CREA-R08](requirements.md#crea-r08)): the dispatch and the boot wiring,
  carried by the same proof by release 0.2. The specification states what every
  entry does while a cursor is held.
- **The memory of a child.** The execution of the plans, the bytes of the
  frames, that the tables of a child map what the plans say and that no page is
  writable and executable in them ([CREA-R05](requirements.md#crea-r05)):
  `PlansInOrder` states the plans, the
  [page-tables](../../memory/page-tables/proof.md) target the descriptors of
  each, and the assembly of `krepi_arch` is outside both. That a frame comes
  zeroed from the pool is of the VM component. The tests on QEMU virt read the
  data and the stack of a child.
- **The frames of a child.** That `Pool::next` gives the frame of the next
  private page and that no two owners hold one frame: the specification counts
  the free frames and numbers the private pages, and the chain is of the VM
  component, carried by its specification.
- **ASIDs over a sequence of creations.** That a commit takes the lowest free
  ASID at its next generation, and that no two live processes hold one, are
  stated. That a released ASID leaves no entry in a TLB before the next process
  takes it is of the address-space component and of the end of a process,
  carried by the same proof by release 0.2.
- **The run queue.** That the new thread joins the tail of the queue of its
  class with a whole time slice, and when it first runs: the scheduler, which
  has no specification in release 0.1. The specification records that the
  thread is ready.
- **The state and the end of a process.** The
  [lifecycle specification](../lifecycle/specification.md) states the other
  fields of the state that `lifecycle::init` writes, the reap that returns
  the shares and the slots of a child to its creator
  ([CREA-R09](requirements.md#crea-r09)), and the walk of its children by
  the destruction of a process. That the code composes the entries of this
  component with it so is carried by the same proof, by release 0.2.
- **The boot.** That the boot wiring calls `boot_root` once, writes the private
  pages of the root and the boot information between the plans, publishes the
  code of the root and composes its first return
  ([CREA-R10](requirements.md#crea-r10)): code of the board crate, carried by
  the proof of the boot and board assembly, the kernel boot and initialization
  code and the unsafe sites. The capability of the root to the device directory
  is added by the device-authority rules (planned).
- **Results at EL0.** The numbers of the operations and of the errors, the
  registers of the results and the encoding of the classes belong to the ABI
  inventory, and their write to the dispatch.
- **Write sets and faults.** The number of items of each write set, at most 27
  within $W$ = 64, and the outcome of each fault-injection
  point of a test
  build are the host tests of the [contract](contract.md#testing-obligations);
  the specification states the items that an entry may change and one armed
  point for each entry.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of each
  entry; the refinement theorems show that each function returns, and no
  theorem states the number of its steps or the time of a commit, the longest
  work of this page without a preemption point.
- **Concurrency.** The tokens of a commit are held by one CPU at a time, and
  with one CPU by the executing CPU; the transactions of
  `Krepi.Spec.Creation.Tokens` are sequential, and no theorem states the order
  in which several CPUs take the tokens of the process slots, of the thread
  pool and of the page pool.
