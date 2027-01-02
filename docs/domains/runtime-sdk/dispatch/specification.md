---
specifications:
  - Krepi.Spec.Dispatch.Basic
  - Krepi.Spec.Dispatch.Syscall
  - Krepi.Spec.Dispatch.Operations
  - Krepi.Spec.Dispatch.Results
  - Krepi.Spec.Dispatch.Stops
  - Krepi.Spec.Dispatch.Witnesses
  - Krepi.Spec.Loader.Basic
  - Krepi.Spec.Loader.Validate
  - Krepi.Spec.Loader.Tokens
  - Krepi.Spec.Loader.Witnesses
---

# Dispatch specification

The Lean specification of the dispatch component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from an
implementation. It is an executable model: every definition is computable and
public (`@[expose]`), none is `noncomputable` or chooses with
`Classical.choice`, and none loops: each makes a fixed number of comparisons
and of passes over the rows of a table, over the six argument registers or
over the segments of a plan. The modules lie below
[`verification/Krepi/Spec/Dispatch/`](../../../../verification/Krepi/Spec/Dispatch/)
and
[`verification/Krepi/Spec/Loader/`](../../../../verification/Krepi/Spec/Loader/),
one directory for each of the two modules `dispatch` and `loader` of the core.
The [proof path](proof.md) plans the proof of the code against this
specification, as the planned targets `dispatch` and `loader`.

The specification states three functions of the
[entry table](contract.md#entry-points), none of which writes anything:
`dispatch::syscall`, over any dispatch table, and `loader::validate` with
`Plan::new`. Beside them it holds the operations of release 0.1 with the
rights of their handles; two models of parts of the composition of a
transition, what the end of a call leaves in the saved context and how a
stop of a scheduler dispatch charges the budget ledger, which no target
refines; and the one shared field of the
[state fields](contract.md#state-fields) as a transaction. The entries
`dispatch::entry`, `dispatch::resume` and `dispatch::compose_return` compose
the entries of other components, are
[open obligations](contract.md#open-obligations) and have no definition here.

The rules, the invariants, the properties and the alignment are stated in
[`verification/Krepi/SpecProperties/Dispatch/`](../../../../verification/Krepi/SpecProperties/Dispatch/),
`Rules`, `Properties` and `Align`, and in
[`verification/Krepi/SpecProperties/Loader/`](../../../../verification/Krepi/SpecProperties/Loader/),
`Rules`, `Invariants` and `Properties`; the specification tests in the module
`Stp` of
[`verification/Krepi/SpecTests/Dispatch/`](../../../../verification/Krepi/SpecTests/Dispatch/)
and of
[`verification/Krepi/SpecTests/Loader/`](../../../../verification/Krepi/SpecTests/Loader/);
all on the statement side. Each proposition that a theorem is to prove is a
definition there, registered in
[`verification/statements.json`](../../../../verification/statements.json) with
its theorem below
[`verification/Krepi/Proofs/Dispatch/`](../../../../verification/Krepi/Proofs/Dispatch/)
or
[`verification/Krepi/Proofs/Loader/`](../../../../verification/Krepi/Proofs/Loader/),
68 in all, 28 of `Dispatch` and 40 of `Loader` ([statements and
proofs](../../../formal-verification.md#statements-and-proofs)). The witnesses
that the specification is not vacuous are proved in the two modules `Witnesses`
([Witnesses](#witnesses)).
[`Krepi.SpecTests.Dispatch.Replay`](../../../../verification/Krepi/SpecTests/Dispatch/Replay.lean)
replays the cases of the [vector
file](../../../../verification/vectors/runtime-sdk/dispatch.vectors) through
the specification ([vector notation](#vector-notation)).

## Widths and quantifiers

`syscall` gives an `Except Status (Call α)`, `validate` an
`Except Error Accepted` and `Plan.new` a plan. A failure is one status or
one error and nothing else, so a refused call or step gives no state and no
plan, and what the caller held stays as it was; that these functions write
nothing is their type. Each is stated for all of its inputs at their machine
widths:

| Value | Lean type | Range |
| --- | --- | --- |
| The immediate of the `SVC` | `UInt16` | $[0, 2^{16})$ |
| `x0` to `x5` | `Vector UInt64 6` | $[0, 2^{64})$ each |
| `x6`, `x7`, `x8` | `UInt64` | $[0, 2^{64})$, every bit of `x8` |
| The version and the number of a row | `UInt64` | $[0, 2^{64})$; which numbers a row has is the premise `Table.WellFormed` |
| The dispatch table | `List (Row α)`, for any type `α` of operations | Every table, among them those that are not well-formed |
| The fields of a segment, of a plan and of the facts of the boot; `entry` | `UInt64` | $[0, 2^{64})$ each |
| The segments of a plan | `List Segment` | Every list, among them those that no sequence of steps gives |
| The seven limits | `UInt32` | $[0, 2^{32})$ each, among them values that the step `Limits` refuses |
| The private pages of an image, which a commit gives | `Nat` | Exact |
| The plan of a segment or commit step | `Option Plan` | None, or any plan |

Inside a definition of `Loader`, arithmetic is on `Nat`, which does not
wrap, and no comparison uses a subtraction: that a range ends below the
guard is `end + 4096 (s + 1) <= top`. So each check has a meaning for any
values of the limits; when the stack and its guard take the whole window or
more, no segment that is not empty lies in the segment range. The functions
are total, so "for every input the entry returns" holds by construction.

Three premises restrict the tables, the plans and the ledgers of the
statements:

- `Table.WellFormed`, of the rules `UnusedRefused` and `CallAccepted` of
  `syscall` and of `EveryRowReached`: no two rows have one version and
  number, every number is from `0x0001` to `0xFFFF`, and no row names an
  argument register twice. The ABI inventory gives it for the table of every
  image ([premises](proof.md#premises)); the other three rules,
  `DiagnosticRefused` and `OperationFromNumber` hold without it.
- `Plan.Reachable l`, of `ReachableHolds` and of the three properties of an
  accepted image: the plan comes from `Plan.new` by segment steps with the
  limits `l`, one value for all of them.
- `Composed.Reachable`, of two statements of the alignment, `StopProjects`
  and `StopReachable`: the ledger is a reachable state of the composed layer
  of the budget ledger.

Beside them, `DiagnosticRefused` is of the tables without a diagnostic row, a
statement of the preservation of an invariant has that invariant as its
premise, and `SegmentsShareNoPage` has `Plan.WellFormed` and `Plan.Disjoint`.

## Model

### Dispatch: Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Dispatch/Basic.lean): the
values that the other modules share. `Registers` holds the registers of a
call, `x0` to `x5` by number, `x6`, `x7` and `x8`. `Status` has the three
statuses of a refusal, with `Status.name`; their numeric codes belong to the
ABI inventory. A `Row` of the dispatch table has a version, a number, the
argument registers that its operation uses, the register of the first
argument first, and the operation, of a type that is a parameter: the
decoding of a call does not depend on what its operation does, so each
statement about it holds for every such type. `Table.row?` finds the row of a
version and a number. `Table.WellFormed` is the premise of the inventory, and
`Table.NoDiagnostic` says that a table has no row from `0x8000` to `0xFFFF`,
as that of the default image. A `Call` is the operation of a row with the
values of its argument registers.

The numbers and the registers of the operations of the kernel are not here:
they come with the table of the ABI inventory, against which the code is to
be refined.

### Dispatch: Syscall

[`Syscall.lean`](../../../../verification/Krepi/Spec/Dispatch/Syscall.lean):
`syscall`, the five checks of [rejection](contract.md#rejection) in their
order, and then the operation of the row with the values of the registers
that it uses. `VERSION` is 1. The definition refuses an `x8` above `0xFFFF`
and the number 0 itself, so these refusals do not rest on the premise of the
table; and the registers that a row does not use, `Row.unused`, are checked
in ascending order of their numbers.

### Dispatch: Operations

[`Operations.lean`](../../../../verification/Krepi/Spec/Dispatch/Operations.lean):
the 31 operations of release 0.1 (`Operation`, `Operation.all`, with
`Operation.name`), and `Operation.lookups`, the table of
[rights](contract.md#rights): for each operation the arguments that hold a
handle, each with the checks of its resolution, which are those of the
[capabilities
specification](../../objects-capabilities/capabilities/specification.md)
(`Checks` and `Use` of `Krepi.Spec.Capabilities.Lookup`). A lookup for a kind
and a right makes all eight checks of a resolution; the source of a new
capability has any kind and needs GRANT and every right that the call requests
for that capability; `close` and `revoke` make the checks of their own entries;
and `wait_set_add` has one set of checks for a notification and one for an
endpoint, which the kind of the capability selects. The mask that a call
requests is an argument, and it only adds rights that the source must hold. The
module is one choice of the operations of a table: `syscall` and the statements
about it do not name it.

### Dispatch: Results

[`Results.lean`](../../../../verification/Krepi/Spec/Dispatch/Results.lean): a
model of the end of a call, from [results](contract.md#results) and
[execution again](contract.md#execution-again). `Ending` has the five ends of
a call in its transition: a success with the results of the operation, a
failure with the code of its status, a block, no return, and `Again`.
`Ending.apply` gives the saved context after each:

- a success or a failure writes the six result registers
  (`resultRegisters`) with `Context.setReturnRegisters` of the
  [context specification](../../boot-platform/context/specification.md),
  which writes nothing when `validate` refuses the saved context;
- a block and no return write nothing, and the completer of a wait writes
  its result later;
- `Again` moves `elr` back by 4 and writes nothing else.

`Registers.ofContext` gives the registers of the call that a saved context
holds, with which the same call is decoded when the thread executes it again.
The codes of the statuses, that of `OK` among them, are arguments.

### Dispatch: Stops

[`Stops.lean`](../../../../verification/Krepi/Spec/Dispatch/Stops.lean): a
model of the part of a transition that decides whether the current thread keeps
its scheduler dispatch, from [the return](contract.md#the-return) and from the
stops of the [scheduler
contract](../../scheduling/scheduler/contract.md#selection-and-time-slices). A
`Cpu` holds a state of the composed layer of the [budget-ledger
specification](../../scheduling/budget-ledger/specification.md), the scheduler
dispatch of the CPU, if any, with its thread, the owner of its context, its
start and its deadline, and the reschedule flag.

- `Cpu.preempt`, `Cpu.yieldNow` and `Cpu.block` end the dispatch: each
  charges the interval from its start to `now` to the owner of its context,
  with one step `account` of the layer, and leaves no dispatch and a clear
  flag. Each needs a dispatch, and `preempt` one whose deadline is not later
  than `now` or a set flag; otherwise it gives `InvalidState` and no state. A
  charge that the ledger refuses gives its error.
- `Cpu.stopOrContinue` is step 1 of the return up to `choose`: a dispatch
  that is to stop is stopped with `preempt`, and any other continues with
  nothing changed.
- `Cpu.choose` is a step of the environment: the thread, the owner and the
  deadline that the scheduler gives are any values.

The run queues, the time slices, the readiness of a thread and the timer are
not in the model, so `yield_now` and `block`, which differ only in the
scheduling state of the thread, have one effect here. The charges of `call`
and `receive` and of a `requeue` are stated by the
[IPC specification](../../ipc-waits/ipc/specification.md), and the stop by the
removal of a thread belongs to the lifecycle component.

### Loader: Basic

[`Basic.lean`](../../../../verification/Krepi/Spec/Loader/Basic.lean): the
constants of [the image window](contract.md#the-image-window) and the hard
limits, `PAGE`, `IMAGE_BASE`, `IMAGE_END`, `MAX_WINDOW_PAGES`, `MAX_SEGMENTS`,
`MAX_BUNDLE_PAGES` and `LOADING_PART_END`; `Segment`, `Plan`, `Limits` and
`Boot` with the fields of the contract; and `Error`, the fourteen errors of
`loader::Error`, with `Error.name`.

The window of a child for given limits is `Limits.top`, its end and the
initial stack pointer; `Limits.inStack` and `Limits.inGuard`, whether an
address lies in the stack or in the guard below it; and
`Limits.inSegmentRange`, whether a segment lies below the guard.
`Segment.meets` says whether the ranges of two segments meet.
`Plan.writablePage` and `Plan.executablePage` name the pages of an image that
would be mapped writable, those of the stack and of a segment whose flags
have the bit of W, and executable, those of a segment whose flags have the
bit of X.

### Loader: Validate

[`Validate.lean`](../../../../verification/Krepi/Spec/Loader/Validate.lean):
`Plan.new`, the plan of an image without a segment, and `validate`, which
makes the checks of its step in the order of the contract:

| Step | Checks | Gives |
| --- | --- | --- |
| `segmentStep` | The eleven of [segments](contract.md#segments) | The plan with the segment after those that it held |
| `commitStep` | The four of [commit](contract.md#commit), of which the second has two parts | `Plan.privatePages`: the pages of the RW segments and of the stack |
| `limitsStep` | The six of the [loading configuration](contract.md#loading-configuration) | The seven limits as they were given |

`Limits.tables` counts the tables of a child for check 4 of the last step: the
level 2 tables of the slots of the image window and of the VM window, one
level 3 table for each 2 MiB of the image window, and one of the VM window.
The step `Limits` does not read the plan.

### Loader: Tokens

[`Tokens.lean`](../../../../verification/Krepi/Spec/Loader/Tokens.lean): the
one row of the [state fields](contract.md#state-fields), the limits of the
loading part in the kernel root, as a transaction. `Shared` holds the limits,
none until they are published. `Shared.publish` is the step `Limits` by the
boot CPU, whose evidence `BootCpu` it takes: it is enabled only while no limits
are published, and gives the limits that the step accepts, or the error of the
step and no state. No transaction writes the field afterwards, so its readers
hold no token.

### Invariants

[`Invariants.lean`](../../../../verification/Krepi/SpecProperties/Loader/Invariants.lean):
the invariants of the plan of an image and of the limits, a check that decides
each, and 25 statements: that each check decides its invariant (`Check...`, 8);
the establishment of each invariant of a plan by `Plan::new` (`New...`, 7) and
of that of the limits by the step `Limits` (`LimitsCompatible`); the
preservation of each invariant of a plan by a segment step that accepts
(`Segment...`, 7); that two segments of a well-formed plan with disjoint ranges
share no page (`SegmentsShareNoPage`); and that every reachable plan keeps them
all (`ReachableHolds`). A commit and the step `Limits` give no plan, so the
segment steps are the operations. The dispatch function keeps no state and has
no invariant.

| Invariant | Kind | States | Established by | Preserved by | Read by |
| --- | --- | --- | --- | --- | --- |
| `Plan.WellFormed` | Structural, of a plan | At most 8 segments, each with an address, an offset and a size that are multiples of 4096, a size that is not 0, ends below $2^{64}$ and the access R, RX or RW | `Plan::new` (`NewWellFormed`) | A segment step, checks 1 to 4 and 10 (`SegmentWellFormed`) | The loops over the segments, which it bounds; `SegmentsShareNoPage` |
| `Plan.Disjoint` | Functional | Of any two segments one ends before the other starts | `Plan::new` (`NewDisjoint`) | A segment step, check 9 (`SegmentDisjoint`) | `SegmentsShareNoPage`; the mapping of the image, which maps each page once |
| `Plan.InWindow l` | Functional | Every segment starts at `IMAGE_BASE` or later and ends at or before the guard | `Plan::new` (`NewInWindow`) | A segment step with the limits `l`, check 6 (`SegmentInWindow`) | The guard and the stack of the child; `SegmentsBelowGuard`, `NoWritableExecutablePage` |
| `Plan.InImage` | Functional | The bytes of every segment lie in the entry of its image, rounded up to a page | `Plan::new` (`NewInImage`) | A segment step, check 8 (`SegmentInImage`) | The commit, which maps and copies pages of that entry alone |
| `Plan.SizesFit` | Functional | A segment has no more bytes of the file than of memory, and an R or RX segment as many | `Plan::new` (`NewSizesFit`) | A segment step, checks 1 and 5 (`SegmentSizesFit`) | The commit, which maps the pages of R and RX segments from the bundle and zeroes the rest of an RW segment |
| `Plan.SegmentsWithin l` | Functional | At most `image_segments` segments | `Plan::new` (`NewSegmentsWithin`) | A segment step with the limits `l`, check 10 (`SegmentSegmentsWithin`) | The limit of the capacity record |
| `Plan.PrivateWithin l` | Functional | The pages of the RW segments are at most `image_private_pages` | `Plan::new` (`NewPrivateWithin`) | A segment step with the limits `l`, check 11 (`SegmentPrivateWithin`) | The quota of the image; a commit checks the limit again with the stack |
| `Limits.Compatible` | Functional, of the limits | Each field at least 1 and each but `root_private_pages` at most its hard limit; the stack and its guard leave a page of the window; the stack is within the private pages | The step `Limits` (`LimitsCompatible`) | No transaction writes the limits after their publication | The boot, before it carves storage; in the kernel the segment and commit steps take no other limits |

`Plan.Holds l` is the conjunction of the six functional invariants of a plan.
Each preservation is stated by itself, with no other invariant as a premise,
and for any limits. Each invariant is decidable: its check, `checkWellFormed`,
`checkDisjoint`, `checkInWindow`, `checkInImage`, `checkSizesFit`,
`checkSegmentsWithin` and `checkPrivateWithin` of a plan and
`checkCompatible` of the limits, agrees with it on every value.

### Rules

`Rules.lean` of each component states the rules of its function, exactly: the
result of the function on every input that the premise admits.

For `syscall`
([`Rules.lean`](../../../../verification/Krepi/SpecProperties/Dispatch/Rules.lean)),
five statements, the first five of the [six rules](contract.md#rejection) of
the contract, the first three over every table and the last two over every
well-formed one; the sixth, that the function writes nothing, is its type. On a
well-formed table their premises cover every call and exclude each other.

| Statement | Premise beside the table | Result |
| --- | --- | --- |
| `ImmediateRefused` | An immediate other than 0 | `UNSUPPORTED_OPERATION` |
| `VersionRefused` | The immediate 0 and an `x7` other than 1 | `UNSUPPORTED_VERSION` |
| `NumberRefused` | The immediate 0, the version 1, and an `x8` above `0xFFFF`, or 0, or that no row of the version 1 has | `UNSUPPORTED_OPERATION` |
| `UnusedRefused` | The immediate 0, the version 1, the number of a row of the version 1, and an `x6` or a register that the row does not use other than 0 | `INVALID_ARGUMENT` |
| `CallAccepted` | The immediate 0, the version 1, the number of a row of the version 1, and 0 in `x6` and in every register that the row does not use | The operation of the row with the values of the registers that it uses, in the order of its arguments |

For `validate`
([`Rules.lean`](../../../../verification/Krepi/SpecProperties/Loader/Rules.lean)),
one statement for each step, `SegmentRules`, `CommitRules` and `LimitsRules`,
over every plan, or none, every argument and any limits. Each is a table of the
checks in the order of the contract, a row being whether the input breaks the
check and the error of the check, in the numbers of the contract and on exact
values. The result is the error of the first row that is broken
(`firstBroken`), and with none broken what the contract gives: the plan with
the segment after those that it held and its other fields as they were; the
private pages of the image; or the seven limits as they were given.

### Properties

The two modules `Properties` state eight cross-cutting properties, four of
each component:

| Property | States | Requirements | Contract |
| --- | --- | --- | --- |
| `EveryRowReached` | In a well-formed table, each row of the version 1 is reached through its number, with any values of its arguments | [DISP-R01](requirements.md#disp-r01) | [Operation numbers and versions](contract.md#operation-numbers-and-versions) |
| `DiagnosticRefused` | With a table that has no diagnostic row, a call with an `x8` from `0x8000` to `0xFFFF` reaches no operation, whatever its immediate and its other registers; with the immediate 0 and the version 1 it gets `UNSUPPORTED_OPERATION` | [DISP-R01](requirements.md#disp-r01) | The diagnostic range, in the same section |
| `OperationFromNumber` | A call that a table accepts reaches the operation of a row of the version 1 with the number of its `x8`, and any other call that the table accepts with the same `x8` reaches the same operation | [DISP-R05](requirements.md#disp-r05) | Rule 5 of [rejection](contract.md#rejection); [rights](contract.md#rights) |
| `ResultsKeepOthers` | Of the model of the results: which registers each end of a call writes, that every other field of the saved context stays, that a success and a failure leave a refused context as it was, and that `Again` moves `elr` alone and leaves the registers of the same call | [DISP-R06](requirements.md#disp-r06), [DISP-R08](requirements.md#disp-r08) | [Results](contract.md#results), [execution again](contract.md#execution-again) |
| `NoWritableExecutablePage` | No page of a reachable plan is a page of the stack or of a segment with W and also a page of a segment with X | [DISP-R10](requirements.md#disp-r10) | W^X by construction, in [commit](contract.md#commit) |
| `SegmentsBelowGuard` | Every address of a segment of a reachable plan is at least `IMAGE_BASE` and below the guard, so it lies in neither the guard nor the stack | [DISP-R11](requirements.md#disp-r11) | The segment range of [the image window](contract.md#the-image-window) |
| `CommitWithinPrivatePages` | A commit of a reachable plan that is accepted gives the pages of the RW segments and of the stack, at most `image_private_pages`, and its entry starts an instruction whose four bytes lie in an RX segment | [DISP-R10](requirements.md#disp-r10) | [Commit](contract.md#commit) |
| `LimitsKeepWindow` | Limits that the step `Limits` accepts are given as they were, and with them the window ends at most at `IMAGE_END`, the stack is its highest pages with the guard below, a segment may take a page at least, the stack is within the private pages, no image has more than 8 segments, and the window is at most 512 pages for each table beyond three that the table pool leaves | [DISP-R11](requirements.md#disp-r11), [DISP-R12](requirements.md#disp-r12) | [The image window](contract.md#the-image-window), [loading configuration](contract.md#loading-configuration) |

The statement of W^X counts the pages of the segments, not their access
alone. A single segment is never both, since no step accepts W with X; two
segments share no page; and the guard lies between the stack and every
segment.

### Alignment statements

[`Align.lean`](../../../../verification/Krepi/SpecProperties/Dispatch/Align.lean):
the budget-ledger component leaves to the components that compose its entries
that their transactions project to steps of its composed layer. Three
statements make it of the stops of a scheduler dispatch that the dispatch
composes, on the model of `Stops`. They are neither obligations of a target nor
cross-cutting properties.

| Statement | States |
| --- | --- |
| `StopProjects` | On a CPU that runs a dispatch over a reachable ledger, a stop, `preempt` only when the dispatch is due, gives a state exactly when the layer takes the one step `account` with the charge of that dispatch; the state holds that ledger, no dispatch and a clear flag. When the ledger refuses the charge, the stop gives its error. A return stops a dispatch that is due as `preempt` does |
| `ContinueProjects` | A return with no dispatch, or with one that is not due, changes nothing; a stop without a dispatch, and `preempt` of one that is not due, give `InvalidState`; and `choose` starts the dispatch that it is given on an idle CPU, leaves the ledger and the flag, and is refused while a dispatch runs |
| `StopReachable` | From a reachable ledger, a stop, a return and a `choose` that succeed leave a reachable one |

### Specification tests

For each requirement, inputs that the specification must accept, with the
results that it must give, and inputs that it must reject, with the errors or
the outcomes that it must give: 24 propositions,
[16 of `Dispatch`](../../../../verification/Krepi/SpecTests/Dispatch/Stp.lean)
and
[8 of `Loader`](../../../../verification/Krepi/SpecTests/Loader/Stp.lean),
registered with their theorems in `Krepi.Proofs.Dispatch.Stp` and
`Krepi.Proofs.Loader.Stp`, the name of the test with a lower-case first
letter. Each but the two of DISP-R07 instantiates the criterion of its
requirement, or words of the requirement itself, and quotes what it
instantiates in its documentation comment. The criterion of DISP-R07 is of
`dispatch::entry` and `compose_return`, so its two tests are of the first step
of the return, on the model of the stops. The expected results are literals
written from the requirements and the contract, never computed by the
specification.

The calls of the tests of `Dispatch` run on the table and the state of
[`Builder.lean`](../../../../verification/Krepi/SpecTests/Dispatch/Builder.lean):
a table `IMAGE` of the default image, with a row of the version 1 for each of
the 31 operations; `TEST_BUILD`, the same with one diagnostic row; and `START`,
a state of the capabilities specification with the root R, its children C, O
and P, and the capabilities of the [fixtures](contract.md#legacy-test-vectors)
of the ABI vectors. The numbers and the registers of the table are placeholders
of the ABI inventory, so an expected value that names a number or counts the
registers of an operation is one of this table. `call` makes a system call:
`syscall`, and then the entry of the operation in the capabilities
specification, or, for `kill` and `query`, the lookup of their one handle with
the checks of `Operation.lookups`, whose success is the answer `passed`. A call
of any other operation that `syscall` accepts has an answer of its own,
`unserved`, which no test expects.

| Requirement | Test | Input | Result |
| --- | --- | --- | --- |
| [DISP-R01](requirements.md#disp-r01) | Accepted: `NumbersAccepted` | The 31 numbers with the version 1 on both tables; the diagnostic number of the test build | The 31 operations in the order of the contract; the diagnostic operation with its argument. Both tables are well-formed, and only the test build has a diagnostic row |
| [DISP-R01](requirements.md#disp-r01) | Rejected: `NumbersRejected` | The versions 0, 2, $2^{32}$, $2^{32} + 1$ and $2^{64} - 1$; diagnostic numbers in the default image and without a row in a test build; 0 and numbers beside those of rows; a table that also has a row of the version 2; two rows of one number | `UNSUPPORTED_VERSION`; `UNSUPPORTED_OPERATION`; the row of the version 2 is not reached; the table with two rows of one number is not well-formed |
| [DISP-R02](requirements.md#disp-r02) | Accepted: `RejectionsAccepted` | The last row of the table of [rejection](contract.md#rejection): a call that is right, and one with an `x6` or an unused register of 1 | The operation; `INVALID_ARGUMENT`, so the three checks before it have passed |
| [DISP-R02](requirements.md#disp-r02) | Rejected: `RejectionsRejected` | The first seven rows of that table in their order, each also with what a later check would refuse | The status of each row |
| [DISP-R03](requirements.md#disp-r03) | Accepted: `RegistersAccepted` | Each operation with $2^{64} - 1$ in every register that it uses, and with a value of its own in each; a row that takes its arguments from `x5`, `x0` and `x3` | The operation with the values in the order of its arguments |
| [DISP-R03](requirements.md#disp-r03) | Rejected: `RegistersRejected` | Each operation with `x6`, and with each register that it does not use, 1, $2^{63}$ and $2^{64} - 1$ | `INVALID_ARGUMENT` |
| [DISP-R04](requirements.md#disp-r04) | Accepted: `ErrorOrderAccepted` | For the pairs of consecutive checks of the next row, the call or the step that breaks the later check of the pair and not the earlier; a `derive` through an empty slot | The error of the later check; `NoCapability` |
| [DISP-R04](requirements.md#disp-r04) | Rejected: `ErrorOrderRejected` | Three pairs of `syscall`, eight of a segment step, three of a commit step and three of the step `Limits`, both checks broken; the segment of `loader-6`; calls that also break a check of their operation; a malformed mask through an empty slot | The error of the earlier check; `Overflow`; the status of the dispatch; `InvalidRights` |
| [DISP-R05](requirements.md#disp-r05) | Accepted: `RightsAccepted` | Capabilities to P that C derives with OBSERVE alone, with CONTROL alone, without each of these, and with REVOKE alone | The lookup of `query`, or that of `kill`, passes; REVOKE alone revokes; a capability with OBSERVE alone is closed |
| [DISP-R05](requirements.md#disp-r05) | Rejected: `RightsRejected` | `kill`, `revoke` and `derive` with OBSERVE alone; `query` with CONTROL alone, with three selectors; both with GRANT and REVOKE alone, and with every right but the one that they need; `2@1` in the table of O | `PermissionDenied`; `NoCapability` for O, whose table is empty |
| [DISP-R06](requirements.md#disp-r06) | Accepted: `ResultsAccepted` | A success with one result, none and five; a failure with several codes; a `derive` into a full table | `OK`, the results and 0 after them; the code and 0 in `x1` to `x5`; every other field as it was; `SlotOccupied` and `InvalidSlot`, with every capability to P still there |
| [DISP-R06](requirements.md#disp-r06) | Rejected: `ResultsRejected` | A block and no return; a success and a failure on saved contexts that `validate` refuses | The saved context as it was |
| [DISP-R07](requirements.md#disp-r07) | Accepted: `ReturnsAccepted` | A return at 30 of dispatches from 10 with the deadlines 30 and 29, and with the flag set; `yield_now` and `block` before the deadline; the deadlines 31 and $2^{64} - 1$; an idle CPU | One charge of 20 ticks and no second one; the same charge; nothing changed; nothing changed, and `choose` starts a dispatch at 30 |
| [DISP-R07](requirements.md#disp-r07) | Rejected: `ReturnsRejected` | The three stops without a dispatch; `preempt` before the deadline; `choose` while a dispatch runs; a stop of a thread that is gone | `InvalidState`; the error `StaleReference` of the ledger |
| [DISP-R08](requirements.md#disp-r08) | Accepted: `AgainAccepted` | One step and a second of a `kill`; the registers of a call that uses all six; a `revoke` with five capabilities below its own | `elr` at the `SVC` and no other field changed; the same operation with the same arguments; `Again` twice and then the result |
| [DISP-R08](requirements.md#disp-r08) | Rejected: `AgainRejected` | A call that has completed, that blocks or that does not return | `elr` after the `SVC`; the status in `x0`, so the registers are not those of the call; `Again` alone writes no result and moves `elr` |
| [DISP-R09](requirements.md#disp-r09) | Accepted: `SegmentsAccepted` | Segments at both edges of the segment range, beside another segment, at the end of the entry of the image, the eighth of 8, and with the 64th private page | The plan with the segment after those that it held |
| [DISP-R09](requirements.md#disp-r09) | Rejected: `SegmentsRejected` | A segment for each reason of each of the eleven checks, among them the ninth when `image_segments` is 9; six segments in turn, of which one is accepted | The error of the check; the plan holds that one alone after those that it held |
| [DISP-R10](requirements.md#disp-r10) | Accepted: `CommitsAccepted` | An entry at the first and the last instruction of an RX segment and in a second one; private pages at their limit; the pages of one plan | The private pages; the writable pages are those of the RW segment and of the stack, and the executable page that of the RX segment |
| [DISP-R10](requirements.md#disp-r10) | Rejected: `CommitsRejected` | An entry off a multiple of 4, in an R and an RW segment, and outside every segment; a plan without a segment and a plan of none; one private page more; the flags 3 and 7 | `Entry`, `Capacity`, `NotStaged`, `PrivatePages`, `Permissions` |
| [DISP-R11](requirements.md#disp-r11) | Accepted: `WindowsAccepted` | Segments at the ends of the segment range and one that fills it; the smallest window for a stack of 4 pages and the largest window; the ends of the stack and of the guard; the constants | Accepted; the top of three windows; where the stack and the guard lie; the window starts where the bundle window ends, and the largest ends where the VM window starts |
| [DISP-R11](requirements.md#disp-r11) | Rejected: `WindowsRejected` | Segments below the window, on the guard, in the stack and above the window; windows that leave no page to a segment | `Bounds` |
| [DISP-R12](requirements.md#disp-r12) | Accepted: `LimitsAccepted` | The largest window for 22, 21 and 14 tables, 9,728, 9,216 and 5,632 pages; a record that the boot meets exactly; the smallest and the largest value of each field | The seven values as they were, with a plan and without |
| [DISP-R12](requirements.md#disp-r12) | Rejected: `LimitsRejected` | A record that ends before or within its loading part; each field 0; six fields one above their hard limits; a stack beyond the window or the private pages; one page, one private page of the root, one page and one entry of the bundle more | `InvalidConfiguration`, `WindowTables`, `RootPrivatePages`, `BundleLimits` |

An input of a rejecting test of `Loader` breaks one check, or checks that give
one error, such as a window of 0 pages, which breaks checks 2 and 3 of the step
`Limits`, with three exceptions, whose error is that of the first check that
they break. A range of addresses whose end is beyond 64 bits lies outside the
window too, and so breaks checks 3 and 6 of a segment step, and with a size of
$2^{64} - 4096$ check 11 as well; a range of the image whose end is beyond 64
bits lies beyond the entry too, and breaks checks 3 and 8; and a commit of a
plan without a segment finds no RX segment either, and breaks checks 2 and 3.
The inputs that break several checks for the sake of their order are in
`RejectionsRejected` and `ErrorOrderRejected`.

### Witnesses

[`Dispatch/Witnesses.lean`](../../../../verification/Krepi/Spec/Dispatch/Witnesses.lean)
and
[`Loader/Witnesses.lean`](../../../../verification/Krepi/Spec/Loader/Witnesses.lean):
the 64 theorems, 20 and 44, that witness that the specification is not vacuous
([specifications](../../../formal-verification.md#specifications)), registered
under `specifications` in `verification/targets.json` and proved in the two
modules. The expected values are literals worked out from the contract. For
each function and each step of `validate`, an input that succeeds, and for each
check inputs that fail it, one for each reason that the contract gives; for
each pair of consecutive checks that give different errors and can both fail,
an input that breaks both; and for each function that can fail, two theorems
that refute the variants that reject or accept every input. A plan without a
segment has no RX segment either, so `commitEmpty` breaks checks 2 and 3 of a
commit and is the witness of their order too.

| Function | Success | Errors | Order |
| --- | --- | --- | --- |
| `syscall` | `syscallOk` | `syscallImmediate`, `syscallVersion`, `syscallNumber`, `syscallReserved`, `syscallUnused` | `immediateBeforeVersion`, `versionBeforeNumber`, `numberBeforeReserved` |
| `Plan::new` | `planNewOk` | None: it cannot fail | - |
| `validate`, a segment step | `segmentOk` | `segmentSizes`, `segmentAlignment`, `segmentOverflow`, `segmentPermissions`, `segmentImmutableTail`, `segmentRange`, `segmentNotStaged`, `segmentTruncated`, `segmentOverlap`, `segmentCapacity`, `segmentPrivatePages` | `sizesBeforeAlignment`, `alignmentBeforeOverflow`, `overflowBeforePermissions`, `permissionsBeforeRange`, `rangeBeforeNotStaged`, `truncatedBeforeOverlap`, `overlapBeforeCapacity`, `capacityBeforePrivatePages` |
| `validate`, a commit step | `commitOk` | `commitAlignment`, `commitNotStaged`, `commitEmpty`, `commitEntry`, `commitPrivatePages` | `commitAlignmentBeforeNotStaged`, `commitEntryBeforePrivatePages` |
| `validate`, the step `Limits` | `limitsOk` | `limitsLength`, `limitsRange`, `limitsStack`, `limitsTables`, `limitsRoot`, `limitsBundle` | `limitsStackBeforeTables`, `limitsTablesBeforeRoot`, `limitsRootBeforeBundle` |
| The two targets | `syscallNotAlwaysRejecting`, `validateNotAlwaysRejecting` | `syscallNotAlwaysSucceeding`, `validateNotAlwaysSucceeding` | - |

The other 12 witness the forms of the specification:

- `tablesWellFormed`: the tables of the witnesses are well-formed, only that
  of the default image has no diagnostic row, and a table that breaks each
  part of the premise is not well-formed;
- `rightsOfOperations`: the table of [rights](contract.md#rights) row by row,
  the 31 operations with the names of the arguments that hold a handle and the
  checks of each, and that no operation is missing or given twice. The tests
  and the vectors reach the rights of `query`, `kill`, `revoke`, `derive` and
  `close`; those of the other 26 operations are stated by this witness alone.
  The lookups of each operation are for the specification of its component to
  state; the scheduler component has none yet;
- `preemptCharges`, `yieldCharges`, `blockCharges`, `continueChargesNothing`
  and `stopsRefused`: the values that each stop of the model charges, that a
  dispatch that continues is not charged, and the refusals;
- `resultForms` and `refusedContextKept`: what each of the five ends of a call
  leaves, and that a success and a failure leave a refused context as it was;
- `pagesOfImage`: the writable and the executable pages of one image, and that
  a segment with W and X, which no step accepts, has a page that is both;
- `bootPublishes` and `publishedOnce`: the limits are published once, by a
  step that accepts them. No property and no test states the publication.

## Design decisions

### Readings of the contract

Where the contract leaves a rule open, the specification takes the reading
below. None changes what the contract requires.

| Reading | Contract | Basis |
| --- | --- | --- |
| The table is an argument of `syscall`, and its operations are of any type. The version and the number of a row are 64-bit values, so a table that the inventory would never give can be written down. The number 0 and a number above `0xFFFF` are refused also when such a table has a row for them, as check 3 names them apart from the row. The rules of a call whose number has a row take `Table.WellFormed` as a premise and state nothing of a table with one key twice or with a row that names a register twice | [Operation numbers and versions](contract.md#operation-numbers-and-versions); check 3 of [rejection](contract.md#rejection) | "bits 16 to 63 of `x8` are 0, the number is not 0, and the dispatch table of the running image has a row for the version and the number" |
| The statements write the version as 1 and not as `VERSION` | [Operation numbers and versions](contract.md#operation-numbers-and-versions) | "`VERSION` is 1, the only version that release 0.1 accepts" |
| `EveryRowReached` is of the rows of the version 1. A row of another version is refused by check 2 | [Operation numbers and versions](contract.md#operation-numbers-and-versions) | "once a version 2 exists, the table holds the rows of both" |
| Checks that give one error in a row have an order that shows in no result: `x6` and the unused registers of `syscall`, checks 5 and 6 of a segment step, and checks 1 to 3 of the step `Limits`. The definitions follow the order of the contract, and no statement can tell it from another. Checks 4 and 5, and 7 and 8, of a segment step and the two parts of check 2 of a commit cannot both fail | [Rejection](contract.md#rejection), [segments](contract.md#segments), [loading configuration](contract.md#loading-configuration) | The order of the lists |
| The rights of an operation are the checks of the resolution of its handles in the capabilities specification. That `create` names the process of the caller, that `receive` is called by the bound thread of its endpoint and that `reap` is called by the owner are rules of the components after the lookup, which the [creation specification](../../objects-capabilities/creation/specification.md), the [IPC specification](../../ipc-waits/ipc/specification.md) and the [lifecycle specification](../../objects-capabilities/lifecycle/specification.md) state | [Rights](contract.md#rights) | "The dispatch makes no check of rights" |
| The results of a call are a list in the order of the inventory: a register after the last result is 0, and a result after the fifth has no register. `ResultsKeepOthers` states both, for a list of any length | [Results](contract.md#results), success | "its results in `x1` to `x5`, in the order of the ABI inventory" |
| A success and a failure write with `set_return_registers`, so they leave a saved context that `validate` refuses as it was | [Results](contract.md#results), a refused context | "When `set_return_registers` finds that the saved context fails `validate`, it writes nothing" |
| `Again` takes 4 from `elr` without a check. The `elr` of an `SVC` is the address after it, at least 4, so nothing wraps | [Execution again](contract.md#execution-again) | "from the address after the `SVC` to the `SVC`" |
| The stops of a dispatch charge with the step `account` of the composed layer, which is enabled only once the root has been admitted. `StopProjects` takes a reachable ledger, since one that is not reachable could accept a charge while the layer admits no step | [The return](contract.md#the-return); the [stops](../../scheduling/scheduler/contract.md#selection-and-time-slices) of the scheduler contract | The composed layer of the budget-ledger specification |
| `choose` gives any thread, owner and deadline, and starts its dispatch at `now` | [The return](contract.md#the-return) | The selection is the scheduler's |
| Two segments share a page when each starts before the other ends. No accepted segment is empty, so on every reachable plan this is the rule of the contract; for a plan with an empty segment, which no sequence of steps gives, the contract gives the words no meaning | [Segments](contract.md#segments), Pages | "two segments share a page exactly when their ranges meet" |
| The pages that would be writable or executable are read from the bits of W and X of the flags, not from the three values that check 4 accepts, so a plan with the flags 7 would have a page that is both, and `NoWritableExecutablePage` rests on that check | [Commit](contract.md#commit), W^X by construction | "no page of a child is writable and executable" |
| A plan that holds `MAX_SEGMENTS` segments is refused another with `Capacity`, also when `image_segments` is larger, a value that the step `Limits` refuses | [Segments](contract.md#segments), check 10 | "whatever `image_segments` is, a plan holds at most `MAX_SEGMENTS` segments" |
| The limits are an argument of every step, and no statement about a segment or a commit step asks that the step `Limits` accepts them. The plans of the properties are those of one value of the limits: with limits that change between two steps a plan could hold a segment in the stack of the later ones | [Load validation](contract.md#load-validation) | "the limits that it has accepted, which do not change after boot" |
| `CommitWithinPrivatePages` states of an accepted entry that the four bytes of its instruction lie in an RX segment, which follows from its alignment and that of the segment | [Commit](contract.md#commit), the entry | "An entry in an RX segment lies in the image window" |
| Of the facts of a boot, the length of the record is that of the default record of the board when the directory holds none. The type does not tell the two apart | [Loading configuration](contract.md#loading-configuration), defaults | "the length of that record, at least 92 bytes" |
| `root_private_pages` has no hard limit: check 2 asks only that it is at least 1 | [Loading configuration](contract.md#loading-configuration) | "each but the root's limit within its hard limit", [DISP-R12](requirements.md#disp-r12) |
| No check reads `IMAGE_END`: check 2 of the step `Limits` bounds the window in pages, `LimitsKeepWindow` states that the window ends at most at `IMAGE_END`, and `WindowsAccepted` that the largest window ends there | [The image window](contract.md#the-image-window) | "The check of the loading part keeps `top` at most `IMAGE_END`" |

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors), one line for each step
of a test and each value that its row asserts, numbered in the order of the
test, which for `loader-2`, `loader-7`, `abi-validation-3` and `abi-waits-3`
is not the order in which the row lists them. An input is these fields, in this
order and each once, separated by single spaces:

| Field | Meaning |
| --- | --- |
| `fixture=` | `loader` or `abi`, below |
| `bytes=` | For `loader`: the bytes of the entry of the image I |
| `do=` | The earlier steps of the test, `-` for none, joined by `;`, run in order, their outputs dropped |
| `call=` | The step of the case |

For `loader`, `do=` holds the segments of the plan on which the case runs, and
in `loader-4` also the refused steps before it; for `abi` it holds every
earlier step of the test, the refused ones and those without a line among them.
So a step that was to change nothing shows in the steps after it: the commit of
`loader-4` after its two refusals gives the 4 private pages of the plan before
them, and the last case of `abi-validation-2` derives into the slot that the
refused calls named.

A step is `<name>(<arguments>)`, the arguments joined by `,`. A value is a
decimal number; `B`, `G` or `M` of the contract; the name of an operation, for
its number; a handle `<slot>@<generation>`; or two of these joined by `+` or
`-`: `x8=4294967296+kill` is $2^{32}$ plus the number of `kill`.

| Fixture | Step | Meaning | Output |
| --- | --- | --- | --- |
| `loader` | `seg(o,f,a,m,x)` | The segment step with that segment and the limits L of the contract, on the plan that the steps before it left | `ok plan=` with the segments of the plan, in the same form with decimal numbers, joined by `;` |
| `loader` | `commit(e)` | The commit step at `e` | `ok private_pages=<n>` |
| `abi` | `<operation>(X,<value>,...)` | The system call of the operation by the thread of X, C or O, with the values in `x0` and the registers after it; each `x<i>=<value>` after them sets another of `x0` to `x8`. A register that the call does not name holds 0, `x7` the version 1 and `x8` the number of the operation. A `revoke` is called again until its result | `ok`, with the handle after it for a `derive` or a `copy`; `passes` for a `kill` or a `query` whose handle has passed its lookup |
| `abi` | `reap(P)`, `child()` | R kills and reaps P; R creates its next child | `ok` |

A refusal of either fixture is `err=<error>`, by its name in the contract, and
an input that cannot be read, or that names an unknown fixture, step, process
or operation, gives `malformed`; so does one with a part that is not a field of
its fixture, with a field twice or out of its order, or with a register named
twice, and one with a call that `syscall` accepts of an operation that the
builder does not run. The state of the fixture `abi` is `START` of the builder,
and its table that of the default image. `x1` to `x5` after a refusal, which
the row of `abi-notification-3` gives as 0, show in no output: they are the
result of the failure, which `ResultsKeepOthers` and `ResultsAccepted` state.
No case has a call that passes its lookup as its expected output.

### Vector disposition

Of the 20 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
18 have cases, 8,318 in all, and 2 have none. The vector file also holds the 5
[vectors of other pages](contract.md#vectors-of-other-pages), in 62 cases,
which the count of 20 leaves out: 8,380 cases in all.

| Disposition | Vectors | Cases | Reason |
| --- | --- | ---: | --- |
| Replayed, 13 | `loader-1` to `loader-7`, `loader-9`; `abi-validation-1` to `-3`; `abi-authority-3` and `-5` | 8,293 | Every case is a line; `loader-1` has 8,192, one for each length of the entry |
| Replayed in part, 5 | `abi-authority-1`, `-2` and `-4`; `abi-lifecycle-2` and `-3` | 25 | The 8 cases whose results are lifecycle state keep their numbers and have no line in this file; the vector file of the [lifecycle](../../objects-capabilities/lifecycle/specification.md) component holds them ([legacy test vectors](contract.md#legacy-test-vectors)) |
| No case, 2 | `loader-8`; `abi-lifecycle-1` | 0 | There is one image window; every result is lifecycle state but the last, which is that of `abi-authority-5.1`, and the vector file of the lifecycle component holds its cases |
| Of other pages, 5 | `abi-ipc-validation-1` and `-2`; `waits-transfers-5`; `abi-notification-3`; `abi-waits-3` | 62 | Their cases of the dispatch. A `call` uses all six argument registers here, so it has no case of an unused one |

A comment of the vector file gives the source of each vector, its number of
cases and the numbers of those without a line. The replay module checks with
`#guard` at least one case of each vector that has cases, inputs that cannot
be read, and the names of the fourteen errors and of the three statuses
against the contract; the whole file is replayed through the same `replay` by
the driver of `cargo xtask formal vectors`. The contract names the module as the
`replay` of the file, so the command compares its answers with the results that
the host tests write ([host results](../../../formal-verification.md#host-results)).

Seven of the errors of `validate` are the result of no vector: `NotStaged`,
`Capacity`, `PrivatePages`, `InvalidConfiguration`, `WindowTables`,
`RootPrivatePages` and `BundleLimits`. The witnesses, the rules and the tests
cover them.

### Coverage

Each error and each field of a result, with what states it: the statements,
the witnesses, the specification tests and the vectors. A witness of the order
stands with the error that it gives. The two tests of DISP-R04, which the rows
of the errors leave out, give each of the three statuses and each of the
fourteen errors at least once more.

| Error or result | Cause | Statements | Witnesses | Tests | Vectors |
| --- | --- | --- | --- | --- | --- |
| `UNSUPPORTED_OPERATION` | An immediate other than 0 | `ImmediateRefused` | `syscallImmediate`, `immediateBeforeVersion` | `RejectionsRejected` | None: no vector has an immediate |
| `UNSUPPORTED_OPERATION` | A bit of `x8` above bit 15, the number 0, a number without a row of the version 1 | `NumberRefused` | `syscallNumber`, `numberBeforeReserved` | `NumbersRejected`, `RejectionsRejected` | `abi-validation-1`, `abi-ipc-validation-1`, `abi-notification-3` |
| `UNSUPPORTED_OPERATION` | A diagnostic number in the default image | `DiagnosticRefused`, `NumberRefused` | `syscallNumber` | `NumbersRejected`, `RejectionsRejected` | None |
| `UNSUPPORTED_VERSION` | An `x7` other than 1 | `VersionRefused` | `syscallVersion`, `versionBeforeNumber` | `NumbersRejected`, `RejectionsRejected` | `abi-validation-1`, `abi-ipc-validation-1`, `waits-transfers-5`, `abi-notification-3`, `abi-waits-3` |
| `INVALID_ARGUMENT` | `x6`; a register that the operation does not use | `UnusedRefused` | `syscallReserved`, `syscallUnused` | `RegistersRejected`, `RejectionsAccepted` | `abi-validation-2`, `abi-ipc-validation-2`, `waits-transfers-5`, `abi-notification-3`, `abi-waits-3` |
| The operation and its arguments | A call that is accepted | `CallAccepted`, `EveryRowReached`, `OperationFromNumber` | `syscallOk` | `NumbersAccepted`, `RejectionsAccepted`, `RegistersAccepted`, `AgainAccepted` | The calls of the ABI vectors that reach their operation |
| `Bounds` | The sizes; an R or RX segment with fewer bytes of the file; the segment range | `SegmentRules` | `segmentSizes`, `segmentImmutableTail`, `segmentRange`, `sizesBeforeAlignment`, `rangeBeforeNotStaged` | `SegmentsRejected`, `WindowsRejected` | `loader-5`, `loader-7` |
| `Alignment` | The address, the offset, the size | `SegmentRules` | `segmentAlignment`, `alignmentBeforeOverflow` | `SegmentsRejected` | `loader-2` |
| `Overflow` | The end in memory, the end in the image | `SegmentRules` | `segmentOverflow`, `overflowBeforePermissions` | `SegmentsRejected` | `loader-2`, `loader-6` |
| `Permissions` | Flags other than 4, 5 and 6 | `SegmentRules` | `segmentPermissions`, `permissionsBeforeRange` | `SegmentsRejected`, `CommitsRejected` | `loader-2`, `loader-4`, `loader-7` |
| `NotStaged` | A plan of none, at a segment and at a commit | `SegmentRules`, `CommitRules` | `segmentNotStaged`, `commitNotStaged` | `SegmentsRejected`, `CommitsRejected` | None |
| `Truncated` | Bytes beyond the last page of the entry | `SegmentRules` | `segmentTruncated`, `truncatedBeforeOverlap` | `SegmentsRejected` | `loader-1` |
| `Overlap` | A page of a segment of the plan | `SegmentRules` | `segmentOverlap`, `overlapBeforeCapacity` | `SegmentsRejected` | `loader-3`, `loader-4` |
| `Capacity` | `image_segments` segments; `MAX_SEGMENTS` segments; a commit without a segment | `SegmentRules`, `CommitRules` | `segmentCapacity`, `commitEmpty`, `capacityBeforePrivatePages` | `SegmentsRejected`, `CommitsRejected` | None |
| `PrivatePages` | The RW segments at a segment; with the stack at a commit | `SegmentRules`, `CommitRules` | `segmentPrivatePages`, `commitPrivatePages` | `SegmentsRejected`, `CommitsRejected` | None |
| `Entry` | Not a multiple of 4; in no RX segment | `CommitRules` | `commitAlignment`, `commitEntry`, `commitAlignmentBeforeNotStaged`, `commitEntryBeforePrivatePages` | `CommitsRejected` | `loader-2`, `loader-3`, `loader-7`, `loader-9` |
| `InvalidConfiguration` | The length of the record; the range of a field; the stack | `LimitsRules` | `limitsLength`, `limitsRange`, `limitsStack`, `limitsStackBeforeTables` | `LimitsRejected` | None |
| `WindowTables` | More tables than the table pool leaves | `LimitsRules` | `limitsTables`, `limitsTablesBeforeRoot` | `LimitsRejected` | None |
| `RootPrivatePages` | A limit below the root's private pages | `LimitsRules` | `limitsRoot`, `limitsRootBeforeBundle` | `LimitsRejected` | None |
| `BundleLimits` | More pages; more entries | `LimitsRules` | `limitsBundle` | `LimitsRejected` | None |
| The four fields of a plan | `Plan::new`; a segment step that accepts | `SegmentRules`, for the step; for `Plan::new` its invariants alone, `New...` and `ReachableHolds` | `planNewOk`, for every index, offset and length; `segmentOk` | `SegmentsAccepted`, `SegmentsRejected`, `CommitsAccepted`, `WindowsAccepted` | `loader-1`, `loader-5`, `loader-7` |
| The private pages | A commit that accepts | `CommitRules`, `CommitWithinPrivatePages` | `commitOk` | `CommitsAccepted` | `loader-4`, `loader-7`, `loader-9` |
| The seven limits | The step `Limits` that accepts | `LimitsRules`, `LimitsKeepWindow` | `limitsOk` | `LimitsAccepted` | None |
| The published limits | The boot | None | `bootPublishes`, `publishedOnce` | None | None |
| The rights of a handle | Each of the 31 operations | None | `rightsOfOperations` | `RightsAccepted`, `RightsRejected`, of five operations | `abi-authority-1` to `-3` and `-5`, `abi-lifecycle-3` |
| The ledger, the dispatch and the flag of a CPU | A stop, a return and `choose` | `StopProjects`, `ContinueProjects`, `StopReachable` | `preemptCharges`, `yieldCharges`, `blockCharges`, `continueChargesNothing`, `stopsRefused` | `ReturnsAccepted`, `ReturnsRejected` | None |
| `x0` to `x5`, `elr` and the other fields of a saved context | The five ends of a call; a refused context | `ResultsKeepOthers` | `resultForms`, `refusedContextKept` | `ResultsAccepted`, `ResultsRejected`, `AgainAccepted`, `AgainRejected` | None |

## Contract correspondence

The rows of the [entry table](contract.md#entry-points) that the specification
states, and the Lean definitions that state them:

| Line | Entry | Lean |
| ---: | --- | --- |
| 140 | `dispatch::VERSION` | `VERSION` of `Krepi.Spec.Dispatch` |
| 140 | `loader::IMAGE_BASE`, `IMAGE_END`, `MAX_WINDOW_PAGES`, `MAX_SEGMENTS`, `MAX_BUNDLE_PAGES` | The constants of the same names of `Krepi.Spec.Loader` |
| 142 | `dispatch::syscall` with `dispatch::Call` | `syscall` with `Table.row?` and `Row.unused`; `Registers`, `Status`, `Call`, of `Krepi.Spec.Dispatch` |
| 145 | `loader::validate` with `Plan::new` and its value types | `validate` with `segmentStep`, `commitStep` and `limitsStep`; `Plan.new`; `Plan`, `Segment`, `Step`, `Boot`, `Limits`, `Accepted` and `Error`, of `Krepi.Spec.Loader` |

The rules of the contract and the definitions that state them:

| Contract | Lean |
| --- | --- |
| [Terms](contract.md#terms): registers of a call, operation, dispatch table, scheduler dispatch | `Registers`; `Row`, `Operation`; `Table`; `SchedulerDispatch` |
| [Operation numbers and versions](contract.md#operation-numbers-and-versions) | `VERSION`, `Table.WellFormed`, `isDiagnostic`, `Table.NoDiagnostic`, `Table.row?`; `EveryRowReached`, `DiagnosticRefused` |
| [Rejection](contract.md#rejection) | `syscall`; the five rules |
| [Order of errors](contract.md#order-of-errors) | The order of the checks of each definition; the witnesses of the order, `ErrorOrderAccepted`, `ErrorOrderRejected` |
| [Rights](contract.md#rights) | `Operation.lookups`; `rightsOfOperations`, `OperationFromNumber` |
| [Results](contract.md#results), [execution again](contract.md#execution-again) | `Ending`, `Ending.apply`, `resultRegisters`, `Registers.ofContext`; `ResultsKeepOthers` |
| [The return](contract.md#the-return), the choice | `Cpu.stopOrContinue`, `Cpu.mustStop`, `Cpu.choose`; the statements of the alignment |
| [Load validation](contract.md#load-validation) | `Step`, `Accepted`, `validate`, `Plan.new` |
| [The image window](contract.md#the-image-window) | `Limits.top`, `Limits.inStack`, `Limits.inGuard`, `Limits.inSegmentRange`; `SegmentsBelowGuard`, `LimitsKeepWindow` |
| [Segments](contract.md#segments) | `segmentStep`, `Segment.meets`, `pageCeil`, `rwPages`; `SegmentRules` and the invariants of a plan |
| [Commit](contract.md#commit) | `commitStep`, `Plan.privatePages`; `CommitRules`, `CommitWithinPrivatePages`, `NoWritableExecutablePage` |
| [Loading configuration](contract.md#loading-configuration) | `Limits`, `Boot`, `limitsStep`, `Limits.tables`; `LimitsRules`, `Limits.Compatible`, `LimitsKeepWindow` |
| [Errors](contract.md#errors) | `Status`, `Error`, with their names; the totality of the definitions |
| [Check and execute](contract.md#check-and-execute) | A failure gives an error alone; `syscall` and `validate` have no state |
| [Work bounds](contract.md#work-bounds) | A fixed number of passes over the rows, the registers or the segments; `Plan.WellFormed` bounds the segments |
| [Determinism](contract.md#determinism) | Every definition is a function of its arguments, the table and the limits among them |
| [State fields](contract.md#state-fields) | `Shared`, `BootCpu`, `Shared.publish` |

## Requirement correspondence

Each requirement, the definitions that state it, its registered statements, its
specification tests and its vectors. "The composition" is the proof of object
lifetimes, waits and sequential composition, which carries by release 0.2 the
three rows of the [open obligations](contract.md#open-obligations) and what the
last column gives it. The last row is the section of liveness, time and
performance of the requirements, which has no ID.

| Requirement | Stated by | Registered statements | Specification tests | Vectors | Not stated by the specification |
| --- | --- | --- | --- | --- | --- |
| [DISP-R01](requirements.md#disp-r01) | `syscall`, `VERSION`, `Table` | `EveryRowReached`, `DiagnosticRefused` | `NumbersAccepted`, `NumbersRejected` | `abi-validation-1` | That the table of an image is that of the ABI inventory: the refinement of the target; that a number is never reused: the check of the inventory |
| [DISP-R02](requirements.md#disp-r02) | `syscall` | `ImmediateRefused`, `VersionRefused`, `NumberRefused` | `RejectionsAccepted`, `RejectionsRejected` | `abi-validation-1`, `abi-ipc-validation-1`, `waits-transfers-5`, `abi-notification-3`, `abi-waits-3` | That a refused call does not end its caller, and that the entry changes nothing for it: the composition |
| [DISP-R03](requirements.md#disp-r03) | `syscall`, `Row.unused` | `UnusedRefused`, `CallAccepted` | `RegistersAccepted`, `RegistersRejected` | `abi-validation-2`, `abi-ipc-validation-2`, `waits-transfers-5`, `abi-notification-3`, `abi-waits-3` | That the refusal comes before every check of the operation, and that the entry changes nothing for it: the composition |
| [DISP-R04](requirements.md#disp-r04) | `syscall`, `validate` | The five rules, `SegmentRules`, `CommitRules`, `LimitsRules` | `ErrorOrderAccepted`, `ErrorOrderRejected` | `abi-validation-3`, `loader-6`, `waits-transfers-5` | That the checks of the dispatch come before those of the operation: the composition; the order within an operation: the specification of its component |
| [DISP-R05](requirements.md#disp-r05) | `Operation.lookups` | `OperationFromNumber` | `RightsAccepted`, `RightsRejected` | `abi-authority-1`, `-2`, `-3` and `-5`, `abi-lifecycle-3` | That the entry makes these lookups on the table of the process of its caller: the composition |
| [DISP-R06](requirements.md#disp-r06) | `Ending.apply` of the model of the results | `ResultsKeepOthers` | `ResultsAccepted`, `ResultsRejected` | `abi-validation-1` to `-3`, `abi-authority-4` | That `dispatch::entry` ends a call so, that a refused call changes no field of the kernel state, and that the settlements before it stay: the composition |
| [DISP-R07](requirements.md#disp-r07) | `Cpu.stopOrContinue` and the stops of the model | `StopProjects`, `ContinueProjects`, `StopReachable` | `ReturnsAccepted`, `ReturnsRejected` | None with a line | The one reading of the time, the expiry before the event, the faults and the refused contexts, the interrupt pending at a return, the wait of an idle CPU and the end of the root: the composition |
| [DISP-R08](requirements.md#disp-r08) | `Ending.again` of the model of the results | `ResultsKeepOthers` | `AgainAccepted`, `AgainRejected` | `abi-lifecycle-2` | The round trip of the plans, one in flight at a time, the zeroing of a frame before its return to the pool, and when the call is executed again at once: the composition |
| [DISP-R09](requirements.md#disp-r09) | `segmentStep`, `Plan.new` | `SegmentRules`; the statements of the invariants of a plan | `SegmentsAccepted`, `SegmentsRejected` | `loader-1` to `loader-7` | - |
| [DISP-R10](requirements.md#disp-r10) | `commitStep`, `Plan.writablePage`, `Plan.executablePage` | `CommitRules`, `CommitWithinPrivatePages`, `NoWritableExecutablePage` | `CommitsAccepted`, `CommitsRejected` | `loader-2`, `loader-3`, `loader-4`, `loader-7`, `loader-9` | That the pages of a child are mapped with the access of their segments, and that its initial context, with the entry and the top of the window, passes `validate`: the composition |
| [DISP-R11](requirements.md#disp-r11) | `Limits.inSegmentRange`, `Limits.top`, the constants | `SegmentsBelowGuard`, `LimitsKeepWindow` | `WindowsAccepted`, `WindowsRejected` | `loader-7`, `loader-9` | That the initial stack pointer is the top of the window: the composition; the relations of the constants with those of the address-space and VM components: a host test |
| [DISP-R12](requirements.md#disp-r12) | `limitsStep`, `Shared.publish` | `LimitsRules`, `LimitsKeepWindow`, `LimitsCompatible`, `CheckCompatible` | `LimitsAccepted`, `LimitsRejected` | None, as the requirement states | That the boot wiring makes the step once, before it carves storage, and stops at its error: the proof of the boot; that the default record of each board passes: a host test |
| [Liveness, time and performance](requirements.md#liveness-time-and-performance) | Every definition is total and none loops | - | - | Every case returns | The time of a call and of a step |

### DISP-R01

[DISP-R01](requirements.md#disp-r01), the numbers and versions, is `syscall`
with the table of the image and `VERSION`. `EveryRowReached` states that the
number of each row of the version 1 reaches its operation with any arguments,
and `DiagnosticRefused` that a table without a diagnostic row refuses the whole
range. The specification takes any table; that the table in the code is that
of the ABI inventory is stated when the target is refined against a concrete
table ([premises](proof.md#premises)), and that a number is never reused is a
rule of the inventory.

### DISP-R02

[DISP-R02](requirements.md#disp-r02), rejection, is the first three checks of
`syscall`. `ImmediateRefused`, `VersionRefused` and `NumberRefused` state the
first seven rows of the table of the contract for every value of the
registers, and so also that each check comes before the later ones. A refusal
is a status and no state. That a call with another immediate does not end its
caller, and that the entry changes nothing for a refused call, is the
composition, the row `kernel/src/dispatch.rs#entry` of the
[open obligations](contract.md#open-obligations). That random registers give
the results of an independent model of the table is a host test.

### DISP-R03

[DISP-R03](requirements.md#disp-r03), reserved and unused registers, is the
last two checks of `syscall`, which `UnusedRefused` and `CallAccepted` state
for every well-formed table: a call that passes the three checks before them
reaches its operation exactly when `x6` and every unused register is 0. That a
refused call reaches no check of its operation, and that the entry changes
nothing for it, is the composition, as for DISP-R02 and DISP-R04.

### DISP-R04

[DISP-R04](requirements.md#disp-r04), the order of errors, is the order of the
checks of `syscall` and of the three steps of `validate`. The rules state it:
each premise of the rules of `syscall` names the checks before it, and each
table of a step gives the error of its first broken row. The tests make both
calls of a pair, one with the later check of the pair broken and not the
earlier, and one with both broken. That the dispatch refuses a call before the
entry of its operation runs is the composition; the tests show it of the two in
sequence for `derive` and `kill`.

### DISP-R05

[DISP-R05](requirements.md#disp-r05), the rights, is the table
`Operation.lookups`, whose rows the witness `rightsOfOperations` states one by
one, and `OperationFromNumber`: no register but `x8` selects an operation, so
none selects the rights that it needs; the mask of a new capability only adds
rights that its source must hold. The replay and the tests run `query`, `kill`,
`revoke`, `derive` and `close` through the lookups of the capabilities
specification. That a `query` or a `kill` succeeds is here that its handle
passes the lookup; its result is the lifecycle component's. That the entry
makes the lookups of its operation on the table of the process of its caller
is the composition, and the lookups themselves are for the specification of
each component to state, once it has one.

### DISP-R06

[DISP-R06](requirements.md#disp-r06), the results, is stated on the model of
the end of a call: `ResultsKeepOthers` gives the registers of each end and
that every other field stays. A call into a full capability table is refused by
the slot that it names, as `ResultsAccepted` and `abi-authority-4` show through
the capabilities specification. That `dispatch::entry` writes its results so,
and that a refused call changes no field of the kernel state, is the
composition, the row `kernel/src/dispatch.rs#entry`.

### DISP-R07

[DISP-R07](requirements.md#disp-r07), the composition of a transition, has one
part here, the first step of the return: a dispatch that has reached its
deadline, or whose flag is set, is stopped with one charge, and any other
continues without one. `StopProjects` and `ContinueProjects` state it on the
model of the stops, for `yield_now` and `block` too. The rest of the criterion,
the expiry before the operation, a user fault, a refused context, a pending
interrupt, an idle CPU and the end of the root, is the composition, the rows
`kernel/src/dispatch.rs#entry` and `kernel/src/dispatch.rs#compose_return`.
`abi-lifecycle-1`, the vector of the requirement, has no line in this file,
since its results are lifecycle state; the vector file of the lifecycle
component holds its cases.

### DISP-R08

[DISP-R08](requirements.md#disp-r08), plans and execution again, has one part
here: `Again` writes no result and moves `elr` to the `SVC`, and the registers
that it leaves are those of the same call. `AgainAccepted` runs a revocation in
three steps so, and `abi-lifecycle-2` replays one. That the call is executed
again at once, unless an interrupt is pending, the deadline of the scheduler
dispatch has passed or the reschedule flag is set, and the plans, their order,
their round trip and the zeroing of frames are the composition, the rows
`kernel/src/dispatch.rs#entry` and `kernel/src/dispatch.rs#resume`.

### DISP-R09

[DISP-R09](requirements.md#disp-r09), the segments, is `segmentStep`, which
`SegmentRules` states exactly for every plan and any limits. A refused step
gives no plan, so the staging record keeps the plan that it had. A step that
accepts preserves each of the seven invariants of a plan, so every reachable
plan keeps them all. The three refusals that the creation contract gives for
`as-16` of the address-space contract, a segment without a page, an unaligned
one and one whose additions overflow, are among the cases of
`SegmentsRejected`. That a creation passes the plan of its own staging record
is a rule of the creation component.

### DISP-R10

[DISP-R10](requirements.md#disp-r10), the commit and W^X, is `commitStep`,
which `CommitRules` states exactly, and `NoWritableExecutablePage` for every
plan that steps with one value of the limits form. That the creation component
maps the pages of R and RX segments read-only from the bundle, and no private
page executable, and that the initial context that it makes from the entry
passes `validate` with the bounds of the EL0 window, are the composition, the
rows of the [open
obligations](../../objects-capabilities/creation/contract.md#open-obligations)
of the creation contract; `CommitWithinPrivatePages` gives the entry in an RX
segment. Random plans are a host test.

### DISP-R11

[DISP-R11](requirements.md#disp-r11), the image window, is `Limits.top` with
the ranges below it. `SegmentsBelowGuard` states that no segment of a reachable
plan reaches the guard or the stack, for any limits, and `LimitsKeepWindow`
where the window, the stack and the guard lie for limits that the boot accepts.
That the creation component gives `top` as the initial stack pointer is the
composition, and the relations of `IMAGE_BASE` and `IMAGE_END` with the
constants of the other components, whose values `WindowsAccepted` holds as
literals, are a host test.

### DISP-R12

[DISP-R12](requirements.md#disp-r12), the loading configuration, is
`limitsStep`, which `LimitsRules` states exactly, and its publication
`Shared.publish`. `LimitsCompatible` and `LimitsKeepWindow` state what accepted
limits give, and the hard limits are constants that no record changes. That the
boot wiring makes the step once, before it carves any storage, and stops at its
error without a fallback, is of the wiring, code of the board crate, which the
proof of the boot covers; that the default record of each board passes is a
host test of its values.

## Dependencies

- `Loader` imports Lean core and its own modules alone.
- `Dispatch` imports three modules of other specifications and what they
  import: `Krepi.Spec.Capabilities.Lookup`, the checks of a resolution, for
  `Operations`; `Krepi.Spec.Context.Results`, the saved context with
  `set_return_registers`, for `Results`; and
  `Krepi.Spec.BudgetLedger.Composed`, the composed layer of the budget ledger,
  for `Stops`. It changes none of them, and `syscall`, the root of the target,
  uses none.
- The specification tests import the test builder of the capabilities
  specification, `Krepi.SpecTests.Capabilities.Builder`, for the state of the
  ABI fixtures, and use a state of the witnesses of the composed layer.
- The [creation](../../objects-capabilities/creation/contract.md) component
  calls `Plan::new` and `validate` and keeps the plan of an image in its
  staging record; the boot wiring gives the limits and the facts of the boot.
- The dispatch table with its numbers and registers comes from the ABI
  inventory, which gives the premise `Table.WellFormed`.
- The vectors come from the prototype tree at the commit of the contract's
  [legacy test vectors](contract.md#legacy-test-vectors).
