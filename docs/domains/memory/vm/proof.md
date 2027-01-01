---
targets:
  - vm
planned: []
---

# VM proof path

The proof path of the `vm` component: the target that refines the
[specification](specification.md) of the [contract](contract.md), the premises
of its theorems with the guards that keep them, the code shapes that the
implementation adopts so that the tools translate it into code a proof can rely
on, its trusted boundary, its mutants and what no theorem states. The module
`vm` holds the thirteen roots. The target is registered in
`verification/targets.json` as a formal target, with its roots, the functions
that it proves, its obligations, its proof modules and its mutants in two parts
([proof targets](../../../formal-verification.md#proof-targets)), and the gate
verifies it.

The refinement is stated in 13 statements below
[`verification/Krepi/Statements/Vm/`](../../../../verification/Krepi/Statements/Vm/),
one for each root. `verification/statements.json` registers each with the
theorem that proves it, in the modules `Config`, `Pool`, `Operations` and
`Steps` below
[`verification/Krepi/Proofs/Vm/Refinement/`](../../../../verification/Krepi/Proofs/Vm/Refinement/).
The theorem of a root is the first of its obligation. Each holds under the
[premises](#premises) that its statement takes, and none takes an assumption on
a function of the code, since the target proves every function that it reaches
but three derived `clone`s, which no function calls.

The statements of the specification itself, its invariants, its properties, its
alignment with the components that it meets and its specification tests, 150 in
all, are registered in
[`verification/statements.json`](../../../../verification/statements.json) as
proved, with their theorems in seven modules below
[`verification/Krepi/Proofs/Vm/`](../../../../verification/Krepi/Proofs/Vm/)
([statements and
proofs](../../../formal-verification.md#statements-and-proofs)), and
[Statements of the specification](#statements-of-the-specification) describes
them module by module. They are not obligations of the target: its refinement
theorems take the invariants that they need as hypotheses
([premises](#premises)).

## Targets

### vm

| Field | Value |
| --- | --- |
| Name | `vm`, formal |
| Module | `Vm`, the namespace of the generated definitions |
| Feature | `krepi.kernel.private-memory`, [private memory](../../../features/kernel/private-memory.md), whose `theorems` hold the eight refinement theorems of `Regions::new`, the five operations, `acknowledge` and `revoke_step`; [`krepi.kernel.kernel-memory`](../../../features/kernel/kernel-memory.md), which describes the capacity record and the page pool, lists the other five |
| Entries | The 12 rows of functions of the [entry table](contract.md#entry-points), lines 138 to 149 of the contract, with the constants of line 137: one target, not split, since the rows are at most 12; the row of the adapter, line 150, is excluded, since it is `unsafe` code of the architecture crate ([unclosed dependencies](#unclosed-dependencies)) |
| Roots | The 13 functions that the rows name, below |
| Budget | Two parts, each with a budget of its own ([cluster and budget](#cluster-and-budget)) |

The roots are the full paths of the functions that the rows of the entry table
name, in the crate `krepi_kernel` of the root package and its module `vm`
([extractability](contract.md#extractability)): its `start_from`. The constants
of line 137 and the value types `Config`, `Pool`, `Regions`, `Row`, `Step` and
`FramePlan` are not roots: the extraction reaches them through the functions
that use them.

| Line | Functions | Roots | Statements in `Krepi.Statements.Vm` |
| ---: | ---: | --- | --- |
| 138 | 1 | `krepi_kernel::vm::check_config` | `CheckConfig` |
| 139 | 1 | `krepi_kernel::vm::Pool::new` | `PoolNew` |
| 140 | 2 | `krepi_kernel::vm::Pool::free`, `krepi_kernel::vm::Pool::take` | `PoolFree`, `PoolTake` |
| 141 | 1 | `krepi_kernel::vm::Pool::next` | `PoolNext` |
| 142 | 1 | `krepi_kernel::vm::Regions::new` | `RegionsNew` |
| 143 | 1 | `krepi_kernel::vm::reserve` | `Reserve` |
| 144 | 1 | `krepi_kernel::vm::commit` | `Commit` |
| 145 | 1 | `krepi_kernel::vm::decommit` | `Decommit` |
| 146 | 1 | `krepi_kernel::vm::mprotect` | `Mprotect` |
| 147 | 1 | `krepi_kernel::vm::release` | `Release` |
| 148 | 1 | `krepi_kernel::vm::acknowledge` | `Acknowledge` |
| 149 | 1 | `krepi_kernel::vm::revoke_step` | `RevokeStep` |

**Obligations.** One for each root: its refinement theorem states that, for
every input of its machine widths ([widths and
quantifiers](specification.md#widths-and-quantifiers)) and under the premises
below that its inputs need, the function returns the value that its
specification gives, with the state after it related to that of the
specification by the representation of the value types, or fails with the error
that its specification gives in the same order, and that a failure writes
nothing and gives no plan. In both outcomes the write-set buffer is empty and
the storage that the entry borrows is given back in place. On a success the
counts of capabilities and the audit counters are those after the write-back of
the write set that the buffer came with, unchanged when it came empty; on a
failure they are unchanged. The capability tables stay as they were when that
write set has no entry of one. On a success the statement also names the items
that the entry has staged, by their keys (`Staged`); it says that no other row
and no other VM head is written and that each region stays in its row
(`RowsKept`), and that the pool is as it was after an `acknowledge` that returns
no frame and after a `revoke_step`. A step of the code stands for that of the
specification (`TableStep`, `FrameStep`), of which `Failed` is none. Every loop
of a function is bounded by the [work bounds](contract.md#work-bounds) of its
entry, so each refinement theorem shows that the function returns. The mutants
below name the refinement theorems of which one must fail, each as that of its
statement in the table. The parts of the relation that
this component settles:

- **The rows.** In the code a region table is the rows with their neighbours,
  and the VM head beside it holds the set of the rows in use and the number of
  the first; in the specification both are one list. The relation is that the
  walk from the first row along the links gives the list, each row once, that
  the links in the other direction agree, and that the rows in use are those of
  the walk (`RowsRepr`, `HeadRepr`). It leaves open the fields of a row that is
  not in use and the words of a row that the code never reads. A row has a
  number in the code alone, and the relation does not tell in which row a region
  is. That a new region takes the lowest free row ([VM window and
  regions](contract.md#vm-window-and-regions), Rows) is therefore stated by the
  refinement theorem of `reserve` itself, beside the relation, and by no
  statement of the specification ([limits](specification.md#limits)); that the
  other regions stay in their rows, and that an entry writes no row that is not
  in its write set, by the theorem of each entry (`RowsKept`). The items of a
  write set are the refinement's as well: a `reserve` and the end of a release
  stage the neighbours of their row, at most the numbers of [check and
  execute](contract.md#check-and-execute).
- **The chains and the free stack.** The metadata of the frames links the free
  stack in one direction and each committed chain in both, with the kind of each
  frame that a process holds; the relation is that the walks from the top and
  from the heads give the lists of the `Pool` of the specification (`PoolRepr`).
  The link below the last free frame, the other link of a free frame and the top
  of an empty stack are open, as are the word of each frame and that of each
  chain that the code never reads. A return changes a neighbour on each side and
  never walks.
- **The tables.** The code holds the lower tables of a process as the set
  `Tables` of the page-tables component in its segment, and reads the mapped
  pages with `lookup_page`. The relation is `Represents` of the
  [alignment](specification.md#alignment-statements): the leaves are its
  mappings of the window and of the pool, and the number of tables of the
  specification its tables in use with those that the commit in progress has
  still to build. The set of the code is the one that stands for the space but
  while a map is in flight: `map_page` has then recorded the tables that the map
  takes, and the set is what it gave (`TablesBetween`). Once the plan has been
  executed, and until its `acknowledge`, the set is that after its write plan
  (`TablesConfirmed`), since the specification changes its leaves with the
  `acknowledge`.
- **The plans.** A map of the specification is the write plan that
  `Tables::map_page` gives for that address, frame and kind, an unmap that of
  `Tables::unmap_page`, and a zero plan the frame plan `Zero` of the frame.
  That these calls succeed is `PlansApply`.
- **The cursor.** The cursor of the code names the row of its operation by its
  number and holds the next page, from which the search for the next plan goes
  on ([Terms](contract.md#terms), Cursor); that of the specification names the
  region by its start and holds the page in flight. The relation is that the
  row is the row of that region, that the page in flight is the one before the
  next page, and that the end of the pages, the frame, the plan of the page in
  flight and the kind that an `mprotect` asks for are the same; and for a
  revocation, that the frame and the number of frames that the step may still
  take are the same. That number is no bound on the length of the chain.
- **What follows the write-back.** The specification makes a commit, a take and
  the return of a frame each one step. The code takes the frames of a commit,
  and moves a returned frame from the chain to the free stack, after the
  write-back of its write set ([check and
  execute](contract.md#check-and-execute)), so the refinement theorems of
  `commit` and `acknowledge` relate the state after the last of these writes,
  and before the next plan is executed, to the state after the step.
- **What the code does not hold.** The bytes of the frames, whether the tables
  of a process have been reset, and the numbers of its private pages that it
  has still to take and that lie outside the pool are values of the
  specification alone. The relation leaves them open, and a premise that reads
  one of them is a rule that the composer keeps.
- **The injected fault.** The theorems are of the image without fault-injection
  points, so of the entries of the specification with none armed. A fault is an
  error of the specification like the others (`ErrorsAsListed`), which leaves
  no state, and is tested of the code at each point. For the five operations a
  theorem of the obligations also states the outcome at an armed point:
  `InjectedFault`, with nothing changed.

The obligations hold the public theorems of the proof modules, those declared
as theorems and not the projections of a structure, whose statements name a
definition that Aeneas generated for a function or a constant, directly or
through a definition of the statements or of the proof modules,
382 in all, each in the first obligation, in the order of the roots, whose root
reaches every generated definition that its statement names; what a proof alone
names does not count. The target lists 176 functions in `proves`, 109 of the
module, 39 of the objects and 28 of the page-tables component. Each has a
theorem of its own among them; for `reserve`, `commit`, `decommit`, `mprotect`,
`release`, `acknowledge` and `revoke_step`, which call a function of a file
below `vm.rs` with their arguments, it is the refinement theorem. Together the
theorems of a function state its result on every path of its body on which it
returns, as far as the representation or the function that calls it reads it,
under the premises that each takes, but for one path of five functions ([not
proved](#not-proved)).

Some cover paths that no entry takes under its premises, a refusal after the
checks with any buffer, as by a full one: `operations_start_refused`,
`operations_reserve_refused`, `operations_commit_refused`,
`operations_decommit_refused`, `operations_mprotect_refused`,
`operations_release_refused`, `write_settled_unstaged`,
`write_settled_uncredited`, `write_settled_unplanned` and
`acknowledge_acknowledge_refused`. Three say nothing of any call, since no call
meets their premises: `operations_release_done` and `checks_decommit_none` take
a result that the checks never give, and `write_settled_uncommitted` an error
of a commit at a point that is not armed. Of the ten loops of these functions
six have a theorem of their own, `position` and `write_back` of a write set,
`free_row`, `holding`, `place` and `take_committed`; the theorems of `find`,
`all_committed`, `empty_chains` and `free_frames` prove the loop of each within
them.

### Premises

The refinement theorems take these hypotheses where a function needs them. Each
is an invariant of the specification
([invariants](specification.md#invariants)), a premise of the proof path of a
component that the target reaches, a rule that a caller keeps, or a
representation of a value of the code; the rules are named as in
`Krepi.Statements.Vm`. "No theorem" says that no registered theorem gives the
premise, and what follows it names who is to keep it. What an entry preserves
of the representation is in its own refinement theorem. The module
`Krepi.Statements.Vm.Witnesses` proves states and values of the code on which
the premises of the entries hold together, and for each write entry a state of
the specification on which it succeeds. It has no witness of a table set that
stands for a space with a mapped page, since a statement module does not import
the proof of `PlansApply`, from which one follows; the proof module
`WitnessLemmas` has one, and one on which the unmap of that page has been
executed. With the one of `mapped_operations` every premise of `decommit`,
`mprotect` and `release` holds on a state whose process has a mapped page; with
that of `unmapped_steps`, on which the unmap of this page has been executed,
every premise of `acknowledge` holds after the first step of each of the three,
and the entry of the specification succeeds. The translation does not show
which module may build a value, so the [compile-time
guards](#compile-time-guards) make each premise of a value true of every value
that another module holds. In the first column an invariant stands for the
statements of its establishment and of its preservation, which the
[specification](specification.md#invariants) names by it; each is also
preserved by the steps of the other components that the specification admits
(`Other<Invariant>`).

| Premise | Established by | Preserved by | Consumed by |
| --- | --- | --- | --- |
| `State.WellFormed`: the object table is well-formed, each array of the state has one element for each process slot or each frame, the pool has the frames of the `Config`, from a multiple of 4096 on and within the physical addresses | `ObjectTable::new`, `check_config` and `Pool::new` (`InitWellFormed`); no theorem for the carving of the boot wiring, between the last two | Every entry (`<Entry>WellFormed`); guards 1 and 2 | The nine entries that take a state: a slot, a row and a frame lie within their arrays, and the physical address of a frame does not overflow |
| The object table, the page pool and the VM head with its rows that an entry takes stand for the state (`tableOf`, `PoolRepr`, `HeadRepr`) | `Pool::new` for the pool of the boot and `Regions::new` for the head of a new process, by their refinement theorems; the object table, `ObjectTable::new`, by the target `objects` on its own generated types; no theorem that the kernel root holds them for one state | The refinement theorem of each entry; that of `revoke_step` gives for the object table the one after the write-back of the write set of its caller, which no theorem relates to the state after the whole step; no theorem that the code of the other components keeps the pool, the head and the rows, and their number, or that its object table stands for the state after its step | Every entry that takes them |
| `State.RegionsDisjoint`: the regions lie in the window in address order, apart, each count and each progress within its pages | `Regions::new` (`InitRegionsDisjoint`, `OtherRegionsDisjoint`) | `<Entry>RegionsDisjoint` | The walk of the rows, which finds at most one region for an address; the sums of a start and an offset, which stay within the window; the difference of the pages and the progress in a step of a release |
| `State.OneHolder`: each frame is on the free stack or on one chain, once | `Pool::new` (`InitOneHolder`) | `<Entry>OneHolder` | `Pool::take`, `commit` and `acknowledge`, whose writes of links are of different frames; `Pool::next`, whose frame has one chain |
| `State.LeavesHeld`, `State.CommittedMapped` and `State.CountsExact`: what the mapped pages, the chains and the counts say of each other | The creation of a process and `reserve` (`InitLeavesHeld`, `OtherLeavesHeld`, `ReserveCountsExact`) | `<Entry>LeavesHeld`, `<Entry>CommittedMapped`, `<Entry>CountsExact` | `acknowledge`, whose frame is on the chain of its process and whose count is above 0 when it falls; `release`, whose completion leaves no page mapped |
| `State.UsageCounted`: the usages are the pages held | The boot of the root and the creation of a process (`OtherUsageCounted`) | `<Entry>UsageCounted` | `acknowledge`, whose credit of one page then never fails |
| `State.TablesCounted`: the slots and the tables of a process are counted, at most 32 | The creation of a process (`OtherTablesCounted`) | `<Entry>TablesCounted` | `commit`, whose count of tables is exact; the map plans, for which `map_page` finds its tables |
| `State.PendingSwept`: a release has left no page behind it | `release` (`ReleasePendingSwept`) | `<Entry>PendingSwept` | `release` and `acknowledge`, which look only at the pages after the progress |
| `State.CursorSettled`: a cursor names a plan that the state admits | Each operation and `revoke_step` (`<Entry>CursorSettled`) | `acknowledge` (`AcknowledgeCursorSettled`); the steps of other components (`OtherCursorSettled`) | `acknowledge`, which finds the row, the frame and the page of the cursor and refuses only a VM head without a plan |
| `Represents`: the table set of the process stands for its space, and is well-formed at the `base` and `bits` of its segment | The creation of the process, whose empty tables `OthersKeepTables` starts from; no theorem that its own plans, the copy of the lower kernel set and the maps of the image, lead to such a set, a rule of that component | `PlansApply` and `OthersKeepTables`, of the specification, with the premises of the [page-tables proof path](../page-tables/proof.md#premises); no theorem that the code that executes a plan writes what it says, or that other code leaves these tables | `commit`, `decommit`, `mprotect`, `release` and `acknowledge`, which read the pages with `lookup_page` and form their plans with `map_page` and `unmap_page` |
| The table set that the composer lends, with its `base` and `bits`, is that of the process and stands for its space, when the reference resolves and no plan is in flight (`TablesGiven`); it does so only of a process whose tables have not been reset. The VM head and the rows that it lends are those of the process as well, as many as the image gives | No theorem: the [composers](specification.md#composed), which are the dispatch for the operations, the creation component and the lifecycle component | - | `commit`, `decommit`, `mprotect` and `release`, which refuse a plan in flight before they read a table; the head and the rows, every entry that takes them. No statement takes `State.Running` of `reserve`, `State.Loading` of `Pool::take` or `State.Reset` of `revoke_step`: neither the code nor the specification reads what they say, and the [composed steps](specification.md#composed) keep them |
| The cap that `commit` takes is that of the `Config` of the state (`CapGiven`) | `check_config` gives it; no theorem that the boot wiring reads it with `Config::vm_page_cap`, which no root reaches, or that the dispatch passes it from the kernel root | - | `commit` |
| The plan in flight has been executed when `acknowledge` is called, and no other entry has written the tables or the VM head of the process since it was given, when its tables have not been reset; nothing is asked when the reference does not resolve or no plan is in flight (`TablesExecuted`) | No theorem: `krepi_arch::mmu::apply` and `krepi_arch::frames::apply`, [open obligations](contract.md#open-obligations); the [round trip of plans](../../runtime-sdk/dispatch/contract.md#the-round-trip-of-plans) of the dispatch | - | `acknowledge`, whose next plan reads the tables as the last one has left them |
| The storage of the metadata has room for the frames and for the heads of the process slots (`MetadataRoom`), and no other holder | No theorem: the boot wiring, which carves the pages that `Config` gives and forms the slice, an [open obligation](contract.md#open-obligations) | Guard 2 | `Pool::new`, which writes each entry once |
| Each field that an entry reads or writes is under its token, held by one CPU at a time from the first check of a transaction to its last write: that of the process, and that of the page pool for a take, a commit and the return of a frame; with one CPU, the executing CPU | No theorem: the caller | - | Every write entry, whose refinement is sequential; the transactions of `Krepi.Spec.Vm.Tokens` |
| The write-set buffer is empty | No theorem: the dispatch stages nothing before an operation or an `acknowledge` ([check and execute](contract.md#check-and-execute)), and the lifecycle component nothing before an `acknowledge`, whose write set is that of this entry ([lifecycle](../../objects-capabilities/lifecycle/contract.md#destruction), 6c) | The write-back and the discard, which empty it | The five operations and `acknowledge`, which write back whatever the buffer holds: with an item of the composer, the object table after the call would not be that of the specification. Their items, at most 5, then have room within $W$ = 64 |
| The write-set buffer holds a well-formed write set of the composer that fits the object table, without the VM head of the process and with room for one item (`StagedBefore`) | No theorem: the lifecycle component, which stages the next sub-step before the call that completes a revocation | - | `revoke_step`, whose statement says that the object table after the call is that of the write-back of this write set |
| A `usize` has 64 bits | The extraction triple `aarch64-unknown-none` | - | Every refinement theorem, for the platform that it is about; it restricts no input |

Every statement but those of `check_config`, `Pool::new`, `Pool::free` and
`Regions::new` takes the whole of `State.Holds`. No refinement needs
`State.FreeFramesZero` of it: no function of the module reads a byte of a frame.
An evaluation has found no state on which `State.LeavesHeld`,
`State.CommittedMapped`, `State.UsageCounted` or `State.PendingSwept` alone is
false and a refinement is as well; their rows name the step of the code that
rests on them. The statement that a committed page reads 0 is of the
specification alone, with the execution of the plans ([not
proved](#not-proved)). No premise takes a functional invariant of the objects
component, such as that a usage is within its limit: `QuotaRecord::check`
compares a sum, and the statements of this component admit a usage above its
limit. These invariants hold of every state that the entries reach, since each
entry is one step `count` of the composed layer of that component, or none, by
`CommitProjects`, `AcknowledgeProjects` and `OthersProject`.

The arguments of a call are no premises. The theorems hold for every address,
count of pages, protection and reference, for every record of `check_config`,
and for every address of `Pool::next`. Of the rows above, the refinement
theorems of `check_config` and `Regions::new` take only the width of a `usize`,
that of `Pool::new` the room of the metadata as well, and that of `Pool::free`
the numbers of the pool.

A premise that is false of a state of the kernel leaves the theorems that take
it without a word on that state, and the gate does not show it: a proof can use
the premise without meeting its falsehood, and the mutants are then killed all
the same. The witnesses show that the premises do not contradict each other,
not that the kernel keeps them. What finds a false one is the review of each
premise against the code that is to keep it; for those without a theorem, a
proof of that code is still to come, as the table says.

### Compile-time guards

Premises that the translation does not show are fixed when the code compiles
([rule 6](../../../conventions/provable-subset.md#6-compile-time-guards)), each
with a compile-fail case below `kernel/compile-fail/` that the `subset` step
runs ([mechanical
checks](../../../conventions/provable-subset.md#mechanical-checks)):

1. **Private fields of `Regions` and of its rows.** The set of rows in use, the
   first row, the slots and the cursor of a VM head, and the links, the count
   and the phase of a row, are private to the module, so that a region table is
   one that the entries wrote: the creation component receives the empty VM
   head from `Regions::new` and stages it, and builds no other. A case for each
   of the two types writes a struct literal of it in another module and expects
   `E0451`.
2. **Private fields of `Pool`.** The base, the number of the frames, the top
   and the count of the free stack, the number of the process slots and the
   metadata are private, so that a pool is one that `Pool::new` gave and the
   entries changed, and no other module links a frame. The case writes a struct
   literal of the type in another module and expects `E0451`.
3. **Private fields of `Config`.** A `Config` is one that `check_config` gave,
   so its three values are within their bounds and its allocations are those of
   the formula when the boot wiring carves them and when the boot of the root
   reads its limit; other modules read it and do not build it. The case writes
   a struct literal of the type in another module and expects `E0451`.
4. **No duplication of `Pool` and `Regions`.** Neither type is `Copy` or
   `Clone`: a copy of a pool would give a frame twice, and a copy of a VM head
   would let two cursors of one process diverge. A case for each type derives
   `Clone` for it and expects the assertion of rule 6 to fail the build with
   `E0283`. The kernel root, which holds the pool, the VM heads
   and the region tables, has its own guard, that of the [creation proof
   path](../../objects-capabilities/creation/proof.md#compile-time-guards).

A `Step` needs no guard: no entry takes one back, so no theorem rests on where
one came from. That the adapter zeroes only a frame that an entry of the core
named is a premise of its `unsafe` function and not of this target.

Rules that the guards do not keep stay with their callers. That the lower
tables of a process are written in the VM window by the plans of this module
alone, and that no other component counts the two items of its frames after the
creation of the process, are rules of the [state
fields](contract.md#state-fields) and of [quotas](contract.md#quotas). That a
plan is executed once and before the next `acknowledge` is a rule of the round
trip of plans. And the guards of the components below hold here as they do
there: a quota record comes from the module `objects` and a table set from
`page_tables`. The enumeration of the errors is a value whose every variant the
specification describes, and carries no premise. The `subset` step also checks
the module for `static mut`, interior mutability and `cfg` outside its
allowlist ([rules 7 and
8](../../../conventions/provable-subset.md#8-no-interior-mutability)).

### Cluster and budget

The target reaches functions of two other modules. It proves them again, on its
own generated types and for every input under the premises of their proof paths,
and lists them in its `proves` with the functions that they reach in turn, so it
depends on no theorem of another target. Its proof modules import directly, of
the proof sides of the two components, 14 `*Lemmas` modules alone, eight of the
objects and six of the page-tables component; neither these nor the modules
that they import hold generated definitions or a registered theorem.

| Component | Functions | Proved by |
| --- | --- | --- |
| [Objects](../../objects-capabilities/objects/proof.md) | `ObjectTable::resolve`; `QuotaRecord::check`, `usage`, `charge` and `credit`; `WriteSet::stage`, `commit` and `discard` | The formal target `objects` |
| The same | `WriteSet::record` and `set_record` | The formal target `capabilities` |
| [Page tables](../page-tables/proof.md) | `descriptor`; `Tables::lookup_page`, `map_page`, `unmap_page` and `used` | The formal target `page-tables` |

The target is registered without any premise of another one
([premises](../../../formal-verification.md#premises)). In the other
direction the planned target
[`creation`](../../objects-capabilities/creation/proof.md#cluster-and-budget)
reaches `Regions::new`, `Pool::free`, `Pool::take` and `Pool::next` and proves
them again; the entries of the dispatch and lifecycle components are to rely on
the refinement of the others.

**External items.** With the code shapes below the target reaches no external
item without a model, so its `unconstrained` is empty and no function is
`opaque`: the module reads no hardware and no global state, handles no string
and takes no time.

Its proofs and its budget:

- The refinement: the 382 theorems of the [obligations](#vm) in the 39 proof
  modules of the target. The four with the names of the modules of the
  statements only restate theorems that the `*Lemmas` modules beside them
  prove. The functions of the objects and page-tables components have modules
  of their own. What the entries share is proved once: the write sets that they
  stage (`StageLemmas`), the walks over the pages of a range (`FindLemmas`),
  the plan of a cursor (`PlanLemmas`), and that the table set stands for the
  space after each step (`StandsAfterLemmas`).
- The gate runs the 30 registered mutants of the target in two parts, each a
  job with its own budget ([shards and
  merge](../../../formal-verification.md#shards-and-merge)). The parts take the
  [mutants](#mutants) in turn, in the order of the registry, so that each takes
  fifteen. Each part extracts the target, builds its proofs and then runs its
  mutants. The budget of a part is 1.5 times the most seconds that the part
  took in three runs on the standard runner, rounded up to a minute, at most
  1,800 s and at least 1.25 times those seconds. The number of parts is the
  least for which no part takes more than 1,440 s: at the pace of these runs
  one part of all 30 would take about 1,650 s to 2,000 s. In the three runs
  part 1 took 1,097 s, 703 s and 1,018 s and part 2 1,113 s, 1,084 s and
  1,105 s, so the budgets are 1,680 s each.
- The lane `vm` holds the modules of the component, 32 modules of the statement
  side, of about 8,300 lines, and its 67 proof modules, those of the refinement
  among them, with the budget of 2,400 s; it took 907 s to 1,000 s in the three
  runs. Its refinement statements and proofs import the generated definitions
  of the target. Its proof modules import lemma modules of the objects,
  page-tables and loading proofs. Its modules import the specifications of the
  objects and page-tables components and, for the alignment, those of the
  loading and creation components, with the statement modules of the objects,
  page-tables and loading components, and the builder of the tests of the
  first. The replay of the 107 cases of the vector file, which the contract
  names beside the file, is a separate run of `cargo xtask formal vectors`.

### Statements of the specification

The 150 statements are proved in the lane, apart from the target. No proof
module imports one that holds a registered theorem; what several of them share
is in `*Lemmas` modules beside them.

| Module | Statements | Plan |
| --- | ---: | --- |
| `Invariants` | 111 | One lemma for each entry says which fields it writes. `reserve`, `decommit`, `mprotect`, `release` and `revoke_step` write the VM head of one process alone, so the invariants of the frames, the usages and the other processes hold at once; what remains of them is about the rows and the cursor. `Pool::take` and the commit move frames from the stack to a chain, and `acknowledge` moves one back, for which `OneHolder` is a permutation of lists. The invariants that read the frames in transit take one lemma more, that the frames that a commit has linked before the frame in flight are those of its later pages. The steps of other components are a case split over `Other`, those of the objects component by its composed layer. `ReachableHolds` follows by induction |
| `Errors` | 1 | Entry by entry: the checks in their order against the rows of the table, one check at a time; that the walk of the rows finds the region that holds the address, from their order; that the slots of a range are those that it meets; and that the charge, the credit and the four branches of `acknowledge` that no state reaches give no error. The clause of `check_config` is arithmetic on the bytes of the record |
| `Properties` | 7 | From the same lemmas on what an entry writes. Those about a run follow by induction on the pages that are left, from the state at any of its plans, with a statement that relates that state to the one at the end of the run: for a commit by its frames in transit, for a decommit, an `mprotect` and a release by the pages from the one in flight on. `LongOperationsComplete` is then an induction on the calls, by the progress of the row or the length of the chain; its second part is the induction of a step of a revocation from any cursor. `ReservePlaces` takes one lemma more, that a range that fits at some address fits at the start of the window or at the end of a region at or below it |
| `Align` | 6 | The three projections by unfolding the entries, each of which has one step `count` at most; `OthersWriteWithin` by cases over `Other`, where the premises of the step and the invariants give that a process that is reaped has an empty region table, no leaf and no private page left; the two about the loading component from its check of the limits, by arithmetic on the constants |
| `AlignPages` | 3 | From the properties of `map_page`, `unmap_page` and `lookup_page` of the page-tables component on a well-formed table set, and the count of the tables that a page takes: its slot has its table, or the commit has counted it |
| `AlignCreation` | 2 | By induction on the takes, whose frames are the top of the stack in order, and on the plans of a commit of that component, whose private pages come in the order of their numbers |
| `Stp` | 20 | Closed terms: one decision of the kernel (`decide +kernel`) evaluates each test, without a raised heartbeat limit |

The 83 witnesses of the specification are proved already, in the specification
([witnesses](specification.md#witnesses)).

## Trusted boundary

The target relies on these rows of the [trusted
boundary](../../../formal-verification.md#trusted-boundary): the Lean kernel
and the three standard axioms; Mathlib and the Aeneas Lean library; Charon, the
Rust nightly and Aeneas; and the compiler, which no proof covers. It relies on
no assembly, `unsafe` code, atomics, IRQ path or hardware: the module has none
([open obligations](contract.md#open-obligations)). The execution of the plans
that it gives is outside it, in `krepi_arch::mmu::apply` and
`krepi_arch::frames::apply`.

The target adds no trusted item to the boundary:

- **Cut points.** None, and no `opaque` entry.
- **Models and trusted axioms.** None: no item of `models.json` or `tcb.json`,
  and no `trusted_axioms`. The witnesses use `decide +kernel` and, for the
  tokens, simplification, which the kernel checks, and no native decision.
  The proofs use none either, and no axiom of the Aeneas library that
  `tcb.json` would have to admit.
- **Derived methods.** The module calls no method that a `#[derive(..)]`
  defines, such as a derived `eq` of kinds, phases or steps, which would stay
  unverified: it compares references field by field, and kinds, phases and
  cursors with `match`. The extraction translates three `clone` that
  `#[derive(Clone)]` defines and that no function calls: that of `ItemQuota`,
  which the repeat of the empty quota record reaches through its `Clone` bound,
  and those of `Returned` and `Settled` of `acknowledge.rs`, whose module has
  the path of the root `acknowledge`. The target lists them in `derived`, and
  they stay unverified.
- **Unconstrained items.** None while the module keeps the [code
  shapes](#code-shapes), and the target lists none. Each library item below
  would otherwise be reached as an external declaration without a model
  ([R2](../../../conventions/provable-subset.md#r2-iteratorany)).

| Library item | Where the module would reach it | Shape that avoids it |
| --- | --- | --- |
| The provided methods of `Iterator` and the `IntoIterator::into_iter` of a `for` loop | The walk of the rows, the pages of a range, the takes of a commit, the entries of the metadata | Code shape 5 |
| `u64::is_multiple_of`, `div_ceil`, `trailing_ones` and `count_ones` | The alignment of an address, the pages of the metadata, the lowest free row in the set of rows in use | Code shapes 4 and 6 |
| `From` and `TryFrom` between integers, `from_le_bytes` of a slice | The fields of the capacity record, the numbers of rows and frames | Code shape 4 |
| `Option` and `Result` combinators that take closures, and `From` through `?` | The lookups and the errors of two components | Code shape 3 |

## Unclosed dependencies

The target leaves open what the contract lists in [open
obligations](contract.md#open-obligations). Eight functions of the module no
root reaches, so no theorem covers them: the reads of a `Config`,
`root_vm_pages`, `vm_page_cap`, `pool_pages` and `allocations`, and
`Pool::range`, which the boot wiring calls; `Pool::processes`, which the
kernel root compares with the slots of its tables; `head_key`, the key with
which the creation component stages a VM head; and `borrows_nothing`, which
runs nowhere and only has the compiler check that a `Step` borrows nothing.
The other rows are the adapter `krepi_arch::frames::apply`, with its file,
carried by the proof of contexts, user copies and the private VM, and what
each board makes, the carving of the page pool and the slices of the frame
metadata and of the region rows, carried by the proof of the boot and board
assembly, the kernel boot and initialization code and the unsafe sites. The
composition of the entries into a transition of the dispatch, into the
creation of a process and into its destruction is an open obligation of those
contracts, carried by the proof of object lifetimes, waits and sequential
composition. Each is to be closed by release 0.2.

The `unclosed` of the target is empty, since it proves again every function of
another module that it reaches ([cluster and budget](#cluster-and-budget)). No
entry takes the segment of a process from the table pool: its composer lends
the table set with its `base` and `bits`, those of the process, which is a rule
of the composer ([premises](#premises)).

The adapter that finds the per-CPU record of the executing CPU and masks its
interrupts, and lends the write-set buffer, is a row of the open obligations of
the [objects](../../objects-capabilities/objects/contract.md#open-obligations)
contract; the buffer comes to the entries as an argument.

## Mutants

The target registers 30 source mutants, 1 to 3 for each row of the entry table,
among them the defects that the rules exclude: a frame that returns to the pool
with its bytes (`acknowledge-return-unzeroed`), a page that a process may
execute (`mprotect-executable`), a region that stays open while its release
runs (`release-live-between`), and a range of which only the ends are checked
(`commit-ends-checked`). Each mutant is registered with its file, the text that
it finds and replaces, the part that runs it ([cluster and
budget](#cluster-and-budget)) and the theorems of which one must fail: the
refinement theorems of the functions that the table names and the theorem of
the constant or the function, or of its loop, whose definition the edit
changes ([obligations](#vm)). The text that each finds occurs once in its file.
One, `new-slot-recorded`, breaks its theorem `regions_new_spec`, which is false
of it, only by using up the heartbeats of the proof.

Each edit changes what a function that it names does on an input that the
premises admit, so none is equivalent to the source. Some show on few states
alone: `reserve-other-row` only on a table with two free rows or more, and only
by the clause on the lowest free row; `release-restarts` only in a further step
of the release of a region, so of one with more than 64 pages; and
`acknowledge-one-item` only in the revocation of a process with a frame of its
loaded image.

The last column names statements of the
[specification](specification.md#invariants) that exclude the same defect
there: with the specification so changed, they are false. So the code cannot
make the change against the specification, and the specification cannot follow
it against the statements, which are written from the contract.

| Name | Line | Source change | Must fail | Excluded by |
| --- | ---: | --- | --- | --- |
| `batch-65` | 137 | `RELEASE_BATCH` is 65 | Refinement of `release` or `revoke_step` | `LongOperationsComplete` |
| `call-pages-513` | 137 | `MAX_CALL_PAGES` is 513 | Refinement of `commit`, `decommit` or `mprotect` | `ErrorsAsListed` |
| `config-short-record` | 138 | `check_config` accepts a record of 63 bytes and reads the missing one as 0 | Refinement of `check_config` | `ErrorsAsListed` |
| `config-metadata-down` | 138 | The pages of the metadata are rounded down | Refinement of `check_config` | `ErrorsAsListed` |
| `new-highest-first` | 139 | `Pool::new` makes the last frame the top of the free stack and leaves the links, which lead to the next higher frame, as they are | Refinement of `Pool::new` | `FramesReturnZeroed` |
| `new-frame-missing` | 139 | `Pool::new` counts one free frame fewer than it links | Refinement of `Pool::new` | `InitOneHolder` |
| `free-counts-every` | 140 | `Pool::free` gives the number of the frames of the pool | Refinement of `Pool::free` or `commit` | `TakesMatchCreation`, `CommitMapsZeroPages` |
| `take-not-linked` | 140 | `Pool::take` and `commit` take a frame off the stack and do not make it the head of the chain | Refinement of `Pool::take` or `commit` | `FramesReturnZeroed`, `TakeOneHolder` |
| `take-committed-kind` | 140 | `Pool::take` records the frame as a committed one | Refinement of `Pool::take` | `FramesReturnZeroed`, `TakeUsageCounted` |
| `next-towards-head` | 141 | `Pool::next` follows the link towards the head | Refinement of `Pool::next` or `acknowledge` | `PrivatePagesInOrder` |
| `next-address-rounded` | 141 | `Pool::next` takes an address within a frame for that of the frame | Refinement of `Pool::next` | `PrivatePagesInOrder` |
| `new-slot-recorded` | 142 | `Regions::new` records the first 2 MiB slot | Refinement of `Regions::new` or `revoke_step` | `OtherTablesCounted`, `LongOperationsComplete` |
| `reserve-pending-free` | 143 | `reserve` passes over the pending regions when it looks for an overlap and for a place | Refinement of `reserve` | `ReservePlaces`, `ErrorsAsListed` |
| `reserve-after-last` | 143 | With the address 0, `reserve` places the region after the last one | Refinement of `reserve` | `ReservePlaces` |
| `reserve-other-row` | 143 | `reserve` takes the highest free row | Refinement of `reserve` | None: the row number is not in the state |
| `commit-slot-lost` | 144 | Of two new 2 MiB slots, `commit` records only the second | Refinement of `commit` | `CommitCursorSettled`, `CommitMapsZeroPages` |
| `commit-level-2-free` | 144 | `commit` does not count the level 2 table of the window | Refinement of `commit` | `CommitMapsZeroPages`, `ErrorsAsListed`, `CommitTablesCounted` |
| `commit-ends-checked` | 144 | `commit` looks for a committed page only at the first and at the last page of its range | Refinement of `commit` | `ErrorsAsListed` |
| `decommit-count-early` | 145 | The count of the row falls by the pages at the call, and by one with each frame as well | Refinement of `decommit` | `DecommitCountsExact` |
| `decommit-skips-read-only` | 145 | `decommit` starts at the first page that is not mapped read-only | Refinement of `decommit` | `RangesChangeAsAsked` |
| `mprotect-map-first` | 146 | `mprotect` gives the map of a page before its unmap | Refinement of `mprotect` | `RangesChangeAsAsked`, `MprotectCursorSettled` |
| `mprotect-executable` | 146 | `mprotect` asks for an executable kind | Refinement of `mprotect` | `RangesChangeAsAsked`, `MprotectCursorSettled` |
| `mprotect-rights-late` | 146 | `mprotect` checks the execute bit after the phase of the region | Refinement of `mprotect` | `ErrorsAsListed` |
| `release-live-between` | 147 | A step of a release leaves the phase of the region as it was, so that a live region stays live | Refinement of `release` | `LongOperationsComplete`, `ReleaseCursorSettled` |
| `release-restarts` | 147 | A further step of a release stores the progress of a first one | Refinement of `release` | `LongOperationsComplete` |
| `acknowledge-return-unzeroed` | 148 | The acknowledgement of the unmap of a decommit is taken for that of its zero plan, so the frame returns without one | Refinement of `acknowledge` | `FramesReturnZeroed`, `RangesChangeAsAsked` |
| `acknowledge-one-item` | 148 | The page of a loaded frame is credited to the item of committed VM pages | Refinement of `acknowledge` | `AcknowledgeProjects`, `LongOperationsComplete` |
| `acknowledge-chain-kept` | 148 | The link to a returned frame, that of the frame before it on the chain or the head of the chain, stays | Refinement of `acknowledge` | `FramesReturnZeroed`, `AcknowledgeOneHolder` |
| `revoke-from-end` | 149 | A step of a revocation first walks the chain to its end and starts with the last frame | Refinement of `revoke_step` | `LongOperationsComplete`, `RevokeStepCursorSettled` |
| `revoke-rows-kept` | 149 | The completion of a revocation writes the cursor alone and leaves the rows and the slots | Refinement of `revoke_step` | `LongOperationsComplete` |

The choice of the row is a rule that no statement of the specification covers,
since a region has no row number there: no statement of the specification
excludes `reserve-other-row`, and the refinement theorem of `reserve`, which
states the rule itself, rejects it ([vm](#vm)).

Of the source mutants that `cargo xtask formal mutants` generates from the
functions of the target with all nine operators ([source mutants and
survivors](../../../formal-verification.md#source-mutants-and-survivors)),
729 in all, 726 are killed, none is untranslated, two do not build and one
survives
([`verification/mutants/vm.json`](../../../../verification/mutants/vm.json)).
The two that do not build are constants that index an array beyond its end,
which the compiler refuses. The one that survives makes `<` a `<=` in
`Tables::in_use`, which differ only where both branches give the same number.
Of the killed, 697 fail with an error of a proof itself; seven only because a
proof uses up its heartbeats or its recursion depth, which does not show that
its theorem is false; and 22, the two for each of eleven conditions, only
because a function or a constant that the condition names is then used nowhere
and no longer generated: these 22 are no evidence that the proofs hold the
function with the condition.

### Specification mutations

Two changes of the specification check that the refinement theorems bind it, by
hand, until a tool makes such changes. Each breaks a rule that the contract
writes, and must make the refinement theorem of its function fail; if that
theorem still held, the specification would be weaker than the implementation
where the change lies.

Each was made in a copy of the definitions from the changed one up to the
registered statement. Lean modules outside the repository prove that the
statement over this copy is false, on the assumption that the registered
statement takes as its first premise, that `usize` has 64 bits, and that the
same copy without the change gives the registered statement. So under that
assumption the code, which refines the specification, does not refine the
changed one. With the change alone in the sources, the build fails before it
reaches the refinement theorem, in the lemma and the witnesses of the
specification that the row names last; that shows only that the proofs as they
are no longer pass.

| Change | Outcome |
| --- | --- |
| `State.returnFrame` credits the item of committed VM pages for a loaded frame too | The statement of `acknowledge` is false. At the zero plan of a loaded frame, which a step of a revocation gives, the code credits a loaded page; the changed specification credits a committed page, or refuses when the process has none. Under the premises the postcondition of the statement fails at every such plan. In the sources `returnFrame_eq` fails first, with the witnesses `acknowledgeOk` and `revokeStepOk` |
| `State.release` moves the progress only past the last committed page of its step | The statement of `release` is false. Where the last page that a step examines is not committed, the code stores the progress past that page, and the changed specification stores less. Under the premises the postcondition of the statement fails at every such step of a region with committed pages. In the sources `release_iff` fails first, with the witness `releaseOk` |

## Qualification

The implementation adopts these code shapes, so that the pinned tools translate
every root into code that a proof can rely on. Each cites the [provable Rust
subset](../../../conventions/provable-subset.md) or the qualification cases
that record the outcome of the shape in
`verification/qualification/cases.json`.

### Code shapes

1. **Entries at the roots.** The functions are defined at the paths of the
   roots, with the arguments of their rules. An operation takes the parts of
   the kernel root that it changes by `&mut` ([rule
   3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root)),
   the object table, the VM head and the rows of the process, its lower tables
   and the page pool, and the write-set buffer of the executing CPU by `&mut`
   ([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
   The physical base of the lower tables, the width of the physical addresses
   and `vm_page_cap` are arguments by value. Its composer lends these parts
   apart, once and in one call (`root-lent-in-parts`). A function that branches
   takes the object table and the pool by `&mut`, also where it only reads them
   (`mut-table-lent-shared`), since the tools do not translate a branch or a
   loop that joins over a table taken by `&` (`shared-table-read`,
   `shared-table-join`, `shared-table-loop`).
2. **The checks of an entry in a function of their own.** Every check of an
   operation is in one function that gives a value that holds what the checks
   have fixed, the row with its neighbours, the slots that have a table and the
   first page with work, or the error; the write phase takes
   that value and reads nothing again ([rule
   1](../../../conventions/provable-subset.md#1-check-then-execute)). A check
   that is a loop comes before the branches on its result
   (`checks-before-loop`, `placement-before-loop`), and no loop stands in one
   arm of a branch (`loop-in-branch`).
3. **One error type.** An entry returns `Result` with one error enumeration of
   the names of the [contract](contract.md#errors), and the error of an entry
   below is matched to it without a conversion through `From`
   (`error-conversion`, `option-combinators`). An error of the write phase,
   which the premises exclude, is not dropped: the entry discards the write set
   in progress and returns it ([errors](contract.md#errors), Totality). After
   the write-back no write set is in progress, and an operation gives such an
   error as the step `Failed`, apart from a refusal. The theorem shows that no
   `Failed` comes: the step of the specification is a plan, `again` or `done`,
   and none of them stands for it. One generic function passes the result of a
   part of an entry on and empties the write set for an error alone
   (`kept-on-error`).
4. **Exact arithmetic.** The end of a range is `pages` compared with the pages
   from the address to the end of the window, after the check that the address
   is not above it, or a `checked_add` taken apart with `match` (`arithmetic`,
   `checked`), so that no sum wraps. The usage with the pages of a commit, and
   the tables in use with those that it needs, are sums of 64 bits whose
   operands their fields bound. An alignment is a mask of the low 12 bits, a
   page number a shift or a quotient by 4096, and the pages of the metadata a
   quotient with one more for a remainder. The four fields of a record are
   read byte by byte and put together with shifts, after the check of its
   length (`slices`, `integer-conversions`).
5. **Index loops, bounded.** The walk of the rows, the pages of a range, the
   takes of a commit, the pages that a step of a release examines, the pages
   that `acknowledge` passes over, and the entries that `Pool::new` writes are
   loops with a counter, each in a helper function with one loop, not iterator
   adapters or `for` loops (R2, `index-loop`, `single-loop`), bounded by
   `vm_regions`, `MAX_CALL_PAGES`, `RELEASE_BATCH` and the frames of the pool
   ([rule
   4](../../../conventions/provable-subset.md#4-bounded-work-per-entry)). The
   walk of the rows carries the number of the next row and a count of the rows
   walked, so that it ends without the premise that the links do not turn back
   (`link-walk-through-tables`). The check that every page of a range is
   committed walks it from its end and carries the last page with work that it
   found (`last-kept-option`).
6. **Sets as words.** The set of rows in use is an array of four words of 64
   bits and that of the 2 MiB slots one of eight, read and written with a shift
   and a mask, as the packed words of a record are (`record-in-words`). The
   lowest free row is found by a loop over the rows, not by a count of bits,
   whose functions have no model. The shift by the number of an element has a
   case of its own (`shift-by-element`).
7. **Rows and metadata of fixed size.** A row and the metadata of a frame hold
   integers, a link being a number with one value for none, and not an `Option`
   in an array. A phase and a cursor are enumerations that a function takes by
   value after it has read the row or the VM head (`element-enum-match`,
   `element-enum-by-value`, `nested-enum-payload`). The metadata is storage of
   the boot, one slice taken by `&mut` for the life of the kernel
   (`table-of-mut-slices`, `slice-element-by-mut`); the module allocates
   nothing ([rule
   2](../../../conventions/provable-subset.md#2-no-allocation-at-run-time)).
8. **The neighbours of a row and of a frame.** The write set holds the keys of
   the VM head and of the rows and no copy. After the write-back a function that
   takes the head and the rows alone writes the row that is new or leaves, and
   then in each of its two neighbours one link, where the head stands for the
   row before the first. The choice of a place by a link has a case of its own
   (`write-by-link`). The links of a frame change after the write-back as well,
   in a function that takes the pool alone, first those of the neighbours, then
   the head or the top. None of these writes can fail.
9. **Plans as values.** The plans of `map_page` and `unmap_page` are values, so
   a `Step` has no lifetime and borrows nothing when `acknowledge` is called.
   `acknowledge` works out the next plan from the cursor and the state in one
   function that matches on the cursor by value and gives the next cursor with
   the plan (`element-enum-by-value`). It stages the VM head before it calls
   `map_page`, which records the tables that it takes in the set itself, and
   writes back after it. The arm in which a revocation completes writes the
   whole VM head (`overwrite-in-arm`).
10. **One shape for every board.** The rows, the cap and the frames of the pool
    are values, not a `cfg` ([rule
    7](../../../conventions/provable-subset.md#7-no-shape-changing-cfg),
    `cfg-shape`), and a fault-injection point is the armed point of the
    write-set buffer, whose test configuration the objects component keeps
    apart from the image that is proved.
11. **Visibility.** The items are `pub(crate)`, except `check_config`,
    `Pool::new`, `Pool::range`, which gives the boot wiring the frames of a
    pool, the constants of the entry table and the value types that cross the
    crate, as [extractability](contract.md#extractability) states.

The qualification cases cover these shapes one by one. A shape of the
implementation that no case records gets a case of its own before the code that
has it merges.

## Not proved

- **Functions outside the premises of their theorems.** Each theorem states its
  premises, and none says what its function does on other arguments. They
  exclude: an entry, and its operation at a fault-injection point, without the
  premises of its statement; the functions of `checks.rs` that read the tables,
  on a table set that stands for no space of the shape that the invariants
  give, on a frame outside the pool or on a page outside the window,
  `all_committed` on an end before the first page, `has_work` on a descriptor
  that is no leaf, and `live` on a row that is no region; the functions of
  `regions.rs` and `checks.rs` that read or link the rows, on rows that stand
  for no region table (`RowsRepr`) or for one whose regions are not apart in
  address order (`Rows`); `place`, for an address that is given, on a range
  that passes the end of the window and meets a region, where the theorem of
  its loop admits either error; `plan` and `idle` on a cursor that stands for
  none of the specification; `start` with items in the buffer; and the
  functions of the pool on metadata that stand for no pool (`PoolRepr`), for
  one that breaks the invariants (`Sound`) or for a slot beyond it, `hold` and
  `top_frame` on an empty stack, `take_committed` for more pages than frames
  are free and `give_back` on a frame that is not on the chain; some theorems
  say which words these write there, and none relates them to a pool. The
  functions that compute or index ask for an alignment that is not 0, a width
  below 64, a pool of at least one table, an address or a sum that fits 64
  bits, a count or a next page that is not 0, a page of the window, slots below
  512, a bit within its set, a word within the four of a frame, a link within
  the rows, and metadata and bytes that are long enough. The theorems on the
  parts of `acknowledge`, and on refusals, take the results of the functions
  that are called as equations, and that of `return_frame` takes what
  `give_back` leaves as a triple.
- **A refused plan.** What `plan` gives when `map_page` or `unmap_page` refuses
  the plan of its cursor, and so what `commit`, `decommit`, `mprotect` and
  `release` of `operations.rs` give, which have written back by then: the
  theorems of these five have no such case. Those of the functions between,
  `map`, `unmap`, `given` and `start`, say what becomes of the error. The case
  does not arise on a state that keeps the invariants with its own cursor and a
  table set that stands for the space of the process (`plan_ready`).
- **Words that the code does not read.** A row has five unused words. The
  theorems of the entries, and those of `join` and `leave`, do not state them
  for a row of the write set, but that the row which a region leaves is then
  the empty row (`leave_spec`); a row outside the write set keeps every word
  (`RowsKept`). No theorem states the words and links of the metadata that the
  relation leaves open ([the chains and the free stack](#vm)).
- **The functions that no root reaches.** The eight of [unclosed
  dependencies](#unclosed-dependencies), carried by the proof of object
  lifetimes, waits and sequential composition, by release 0.2.
- **The vectors.** The replay of the frozen vectors compares, for their 107
  cases alone, the answers of the specification with those that the host tests
  record of the code. It says nothing of another input nor of a composer.
- **The execution of the plans.** That a write plan changes the tables as the
  page-tables component states and completes the invalidation, that a zero plan
  writes 0 into the frame, and so that a committed page reads 0 at EL0, that an
  access to a page after its unmap takes a translation fault and a store to a
  read-only page a permission fault ([VM-R02](requirements.md#vm-r02),
  [VM-R04](requirements.md#vm-r04), [VM-R05](requirements.md#vm-r05)): the
  proof of contexts, user copies and the private VM, by release 0.2, and the
  QEMU tests of the [contract](contract.md#testing-obligations). The
  specification has a number for the bytes of each frame, which the code does
  not hold.
- **The steps of the other components.** That the dispatch, the creation of a
  process and its destruction make the steps that `State.other` admits, call
  the entries under their premises, and execute one plan before the next
  ([VM-R06](requirements.md#vm-r06), [VM-R07](requirements.md#vm-r07)): the
  proof of object lifetimes, waits and sequential composition, by release 0.2,
  with the specification of the lifecycle component. What each step of
  `State.other` writes and leaves alone is stated, by `OthersWriteWithin`; and
  the statements of preservation take no reachability, so both compose with it.
- **A long operation among others.** That a release or a revocation completes
  with the steps of other processes between its calls is not one statement:
  `LongOperationsComplete` is about the calls of one process alone, and about
  the rest of one step of a revocation in any state. `WritesWithin`,
  `OthersWriteWithin` and the invariants are what the same proof is to compose
  it from. Whether a call that ended with `Again` is made again is of the
  dispatch, and no statement bounds the time until it is.
- **The usages at the end of a revocation.** `LongOperationsComplete` states
  that the usage of private pages of loaded images is 0 for a process that has
  none to take and none outside the pool; that every process that is destroyed
  is one is of the creation and lifecycle contracts
  ([limits](specification.md#limits)), carried by the same proof.
- **Reads.** That an operation reads no page and no frame of another process
  ([VM-R09](requirements.md#vm-r09)) is no theorem of its own: the refinement
  theorem gives the result as the function of the specification, which computes
  it from the state of its process, the `Config` and the pool.
- **The boot.** That the boot wiring checks the record once, carves and zeroes
  the two allocations, forms the slice of the metadata and that of the rows of
  the region tables, of `vm_regions` rows for each process slot, and stops at an
  error,
  and that the default record of each board passes
  ([VM-R08](requirements.md#vm-r08)): the proof of the boot and board assembly,
  the kernel boot and initialization code and the unsafe sites, by release 0.2,
  and the host tests.
- **Constants.** That the EL0 window holds the VM window and that the boot
  ranges of the root lie apart from it ([VM-R01](requirements.md#vm-r01)) is a
  host test; `WindowAboveImages` states the relation to the image window. The
  module `objects` has the value of `MAX_REGIONS` as a constant of its own
  ([entry points](contract.md#entry-points)); a host test compares the two, and
  no theorem of the target does.
- **Results at EL0.** The numbers of the operations and of the errors and the
  registers of the results belong to the ABI inventory, which holds these
  operations, and their write to the dispatch.
- **Faults.** That a test build arms the point that the entry table names, and
  that the image has none, is a host test and a rule of the build; the
  specification states one armed point for each operation.
- **Steps.** The [work bounds](contract.md#work-bounds) bound the steps of each
  entry; the refinement theorems show that each function returns, and no
  theorem states the number of its steps or the time of a decommit of 2 MiB,
  the longest work of this component without a preemption point.
- **Concurrency.** The tokens of a process and of the page pool are held by one
  CPU at a time, and with one CPU by the executing CPU; the transactions of
  `Krepi.Spec.Vm.Tokens` are sequential, and no theorem states the order in
  which several CPUs take them. That a call needs its tokens is shown by the
  witness `poolTakesToken`, and that the `Config` is published once by
  `configPublishedOnce`, by no registered statement.
