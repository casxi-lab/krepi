---
id: krepi.kernel.scheduling
title: Scheduling and budgets
status: implemented
modules:
  - kernel/src/ledger.rs
  - kernel/src/ledger/accounts.rs
  - kernel/src/ledger/admission.rs
  - kernel/src/ledger/charging.rs
  - kernel/src/ledger/copies.rs
  - kernel/src/ledger/lending.rs
  - kernel/src/scheduler.rs
  - kernel/src/scheduler/copies.rs
  - kernel/src/scheduler/parameters.rs
  - kernel/src/scheduler/queues.rs
  - kernel/src/scheduler/readiness.rs
  - kernel/src/scheduler/selection.rs
  - kernel/src/scheduler/stops.rs
  - kernel/src/scheduling_rig.rs
  - kernel/arch/src/percpu.rs
  - kernel/arch/src/timer.rs
operations:
  - yield
tests:
  - kernel/src/ledger/tests.rs
  - kernel/src/ledger/tests/admission.rs
  - kernel/src/ledger/tests/arithmetic.rs
  - kernel/src/ledger/tests/examples.rs
  - kernel/src/ledger/tests/lending.rs
  - kernel/src/ledger/tests/results.rs
  - kernel/src/ledger/tests/writes.rs
  - kernel/src/scheduler/tests.rs
  - kernel/src/scheduler/tests/budget.rs
  - kernel/src/scheduler/tests/examples.rs
  - kernel/src/scheduler/tests/model.rs
  - kernel/src/scheduler/tests/rules.rs
  - kernel/src/scheduler/tests/vectors.rs
  - kernel/src/scheduler/tests/writes.rs
  - kernel/src/scheduling_rig/tests.rs
  - kernel/arch/src/percpu/tests.rs
  - kernel/arch/src/timer/tests.rs
  - kernel/boards/qemu-virt/src/tests.rs
  - kernel/boards/qemu-virt/src/object_table/tests.rs
  - kernel/boards/pi5/src/tests.rs
  - kernel/boards/pi5/src/object_wiring/tests.rs
suites:
  - qemu-boot
theorems:
  - Krepi.Proofs.BudgetLedger.Refinement.Ledger.ledgerNew
  - Krepi.Proofs.BudgetLedger.Refinement.Admission.ledgerAdmit
  - Krepi.Proofs.BudgetLedger.Refinement.Admission.ledgerRelease
  - Krepi.Proofs.BudgetLedger.Refinement.Charge.ledgerCharge
  - Krepi.Proofs.BudgetLedger.Refinement.Replenish.ledgerReplenish
  - Krepi.Proofs.BudgetLedger.Refinement.Lending.ledgerLend
  - Krepi.Proofs.BudgetLedger.Refinement.Lending.ledgerWithdraw
  - Krepi.Proofs.BudgetLedger.Refinement.Replenish.ledgerAvailable
  - Krepi.Proofs.BudgetLedger.Refinement.Charge.ledgerCpuTime
related:
  - krepi.kernel.object-table
---

# Scheduling and budgets

## Summary

The scheduling of krepi runs each thread in one of three priority classes,
control, interactive and background, on a budget per period that its
creator carves from its own holdings. This document covers so far the
budget ledger and the scheduler of each CPU. The budget ledger, the module
`ledger` of the core, holds the period,
the cap of each class and the ledger of each class; the budget record of
each thread, with its holdings of each class, its spent, its CPU time and
the context that it borrows; the charge of a stopped dispatch, with the
debt of an overrun; the replenishment at period boundaries; the admission
that carves the holdings of a new thread from those of its creator, class
by class, and the release that returns them; the loan of a caller's
context to the service of its call and its withdrawal; and the dispatch
credit that the scheduler reads. The scheduler, the module `scheduler` of
the core, holds a FIFO run queue for each class; the selection of the
thread that runs, with the deadline of its dispatch; time slices;
preemption at the deadline and by the reschedule flag; the stops of a
dispatch, each of which the ledger charges; blocking, readiness and
removal; and the checks of admission and of the time slice.

The ledger and the scheduler record are kernel state in EL1, one of each
for each CPU, which the per-CPU record of the architecture crate holds; one
entry, `yield_now`, is an operation of the ABI, `yield`. When a thread blocks
and when its wait completes belongs to the waits component and IPC, when a loan
is made and withdrawn to IPC, and the creation and the reap of a process to the
modules that compose the admission and the release. The [dispatch](dispatch.md)
composes the choice, the preemption, the yield, the block of a sleep and its
end. Each board gives the platform parameters of the ledger and the scheduler
and installs the per-CPU record at boot, before any entry from EL0, and the test
composition `scheduling_rig` of the core composes the entries for a test image
of QEMU virt, which schedules threads at EL0 by their budgets under the timer of
the board. So the status is `implemented` for the ledger, the scheduler and the
per-CPU record; the rest of their composition belongs to the features of
the modules that compose them.

## Interface

The module `ledger` of the core crate `krepi-kernel` has no ABI operation.
Its entries are those of the component's
[contract](../../domains/scheduling/budget-ledger/contract.md#entry-points):

- `Ledger::new(parameters, frequency, now)`, with the value types
  `Parameters`, the five platform parameters of a board in microseconds,
  and `LedgerError`: the ledger of one CPU, which the boot wiring of a
  board is to build once for each CPU that it starts.
- `ledger::admit` and `ledger::release`: the admission of the root's
  thread or of the thread of a new process, and the release of a thread at
  its reap.
- `ledger::charge` and `ledger::replenish`: the charge of the interval of
  a dispatch to the owner of its context, and the replenishment of a
  record or a class ledger.
- `ledger::lend` and `ledger::withdraw`: the loan of a context and its
  withdrawal, which gives `Withdrawal::Withdrawn` or `Withdrawal::None`.
- `ledger::available` and `ledger::cpu_time`: the dispatch credit of a
  thread, with the owner of its context, the end of the period and its
  effective class, and its CPU time.
- `Ledger::commit` and `Ledger::discard`: the write-back and the drop of
  the copies that the write entries change, which the composer calls with
  the commit and the discard of its write-set buffer.
- `ledger::charge_if`: the charge of `ledger::charge`, or none, through
  which the scheduler charges a stop; and `ledger::check_loan_depth`: the
  check that `lend` makes of the depth of a loan, without one.
- `ledger::check_amounts`, `check_holdings` and `scheduler::check_class`: the
  checks of `admit` on the amounts, the holding of the creator, the class and
  the ceiling, without a write; a commit of a child calls them before its first
  write.

`Ledger::new`, `Parameters`, `Ledger`, `LedgerError` and the constant
`MAX_THREADS` are `pub`, for the boot wiring; every other item is
`pub(crate)`. Every entry but `Ledger::new` takes the ledger of the
executing CPU, the object table by `&`, with which it resolves its thread
references, and, for a write entry, the write-set buffer of that CPU by
`&mut`. Every error is one of `LedgerError`: `InvalidConfiguration`,
`Overflow`, `WrongPool`, `StaleReference`, `OutstandingLoan`,
`AdmissionRejected` and `LoanDepth`.

The module `scheduler` serves the operation `yield` with `yield_now`. Its
entries are those of the component's
[contract](../../domains/scheduling/scheduler/contract.md#entry-points):

- `validate_parameters(parameters, frequency)`, with the value type
  `Parameters`, the time slice and the period of a board in microseconds:
  the check of the time slice, which gives it in ticks; and
  `RunQueues::new(time_slice)`, the empty scheduler record of one CPU.
- `scheduler::admit(admitter, thread, class, ceiling, now)`: the admission
  of a new thread, which the creation composes with `ledger::admit`.
- `scheduler::enqueue(thread, now)`: a blocked thread made ready.
- `scheduler::choose(now, external)`: the thread that runs with the
  deadline of its dispatch, `Selection::Thread`, or an idle CPU with its
  wake time, if it has one, `Selection::Idle`.
- `scheduler::running()` and `scheduler::timer()`: the current thread with its
  deadline and the reschedule flag, and the timer deadline of the record.
- `scheduler::preempt(now)`, `scheduler::yield_now(now)` and
  `scheduler::block(now)`: the stops of the current dispatch.
- `scheduler::remove(thread, now)` and `scheduler::requeue(thread, now)`: a
  thread taken out of scheduling, and a thread moved after a loan changed
  its context.
- `RunQueues::commit` and `RunQueues::discard`, which the composer calls
  with those of its buffer and of the ledger.

`validate_parameters`, `Parameters`, `RunQueues` with `RunQueues::new`, and
`SchedulerError` are `pub`, for the boot wiring; every other item is
`pub(crate)`. `running` and `timer` take the scheduler record alone, by `&`.
Every other entry takes the scheduler record of the
executing CPU by `&mut`, its ledger by `&mut` for the entries that charge
and by `&` for `admit`, `enqueue` and `choose`, the object table by `&`
and the write-set buffer by `&mut`. Every error is one of
`SchedulerError`: `InvalidConfiguration`, `WrongPool`, `StaleReference`,
`InvalidState` and `AdmissionRejected`.

The module `percpu` of `krepi-arch` holds the per-CPU record `Cpu`, with
the ledger and the scheduler record of the CPU: `percpu::install` writes
it once at boot, and `percpu::enter_masked` lends it to one caller at a
time with the interrupts of the CPU masked.

Each board crate holds the platform parameters `REPLENISH_PERIOD`,
`TIME_SLICE`, `CONTROL_CAP`, `INTERACTIVE_CAP`, `BACKGROUND_CAP` and
`KERNEL_MARGIN` in microseconds, gathered in `BUDGETS` and `SCHEDULING`,
which its boot wiring passes to `percpu::install` with the counter
frequency and the virtual count, and `stop_install`, which stops the boot
with the error of the checks. The constant `ledger::MAX_THREADS`, equal
to `RECORDS`, bounds the thread capacity of the capacity record that the
boot wiring of each board accepts.

The module `timer` of `krepi-arch` sets the timer of the board to the
timer deadline of the scheduler, which is in the virtual count:
`timer::set_virtual_deadline` for the virtual timer of QEMU virt, and
`timer::set_physical_deadline` for the physical timer of the Pi 5, which
converts the deadline into the compare value of that timer with
`timer::physical_compare`.

The module `scheduling_rig` of the core is a test composition for the
test image `budget-schedule` of QEMU virt, which no production code calls:
`spawn`, the occupation of a thread slot with the admission of its
thread; `choose`; and `preempt`, each with the write-back or the discard
of its write sets, with the value types `Buffers`, `Thread`, `Priority`,
`Holdings`, `Choice` and `RigError` of the module.

## Semantics

- **Ticks.** Every time and amount is in ticks of the virtual counter.
  `Ledger::new` converts each parameter $u$ at the frequency $f$ into
  $\lfloor u f / 10^6 \rfloor$ ticks, and the margin into
  $\lceil u f / 10^6 \rceil$, so no conversion enlarges a cap or shrinks
  the margin. It refuses a frequency of 0, a value that does not fit 64
  bits, a period of 0 or of $2^{62}$ ticks or more, and caps and a margin
  above the period, in this order. The epoch is the time `now` of its
  call, and every record and class ledger replenishes at the boundaries
  $E + nP$.
- **Charge and debt.** `charge` charges the whole interval of a dispatch,
  whatever ended it, to the record of the owner of its context and to the
  class ledger of the owner's class, by a closed form that equals a model
  that charges one tick at a time; the part beyond the credit is debt, in
  full. `charge` adds the interval to the CPU time of the thread that ran.
- **Replenishment.** At each boundary the credit of a record becomes the
  smaller of its credit plus its budget and its budget, so a debt is
  repaid first and no credit accumulates; a class ledger is replenished
  by its cap the same way. A record is brought up to date across any
  number of boundaries in one step, with no loop over periods.
- **Dispatch credit.** `available` gives the smaller of the remaining
  credit of the context and of its class, both brought up to date at its
  time; a context with a budget of 0, or with debt in its record or its
  class, gives 0.
- **Holdings.** The admission of the root gives the root's thread every
  cap, once. The admission of a thread carves its budget and its holdings
  of the classes below its own from its creator's holdings of the same
  classes, and the release returns them, so the holdings of each class and
  its unallocated holding always add up to its cap.
- **Loans.** `lend` lends the context of the lender, or the context that
  it borrows one level deeper, up to `MAX_LOAN_DEPTH` = 8; the borrower
  runs at the higher of its own class and the lower of the lender's
  effective class and its ceiling, and every interval that it runs is
  charged to the owner of the context. `lend` refuses a borrower that has
  a source, is the lender or is the owner of the context with
  `OutstandingLoan`, and a ninth level with `LoanDepth`; `release` refuses
  a thread that has a source with `OutstandingLoan`.
- **Checks first.** Each entry makes all its checks before its first write
  and returns the error of the first that fails; a refused entry changes
  no record, class ledger or holding. The write entries change only the
  copies of the write set in progress, which the composer commits or
  discards.
- **Bounds of work.** Every entry makes a fixed number of steps, with no
  loop of its own; staging an item searches the at most 64 keys of the
  buffer. An entry writes at most three items of a write set; nothing is
  allocated.

The scheduler:

- **Time slice.** `validate_parameters` converts the time slice and the
  period by the rule of `Ledger::new` and refuses a time slice below 1 tick
  or not below the period with `InvalidConfiguration`.
- **Queues.** A thread that `admit`, `enqueue` or `yield_now` makes ready
  joins the tail of the queue of its effective class with a whole time
  slice, as does one whose dispatch stops with no slice or no credit left.
  A thread that `preempt` stops with slice and credit left returns to the
  head with the rest of its slice, and `requeue` moves a ready thread to
  the tail of its new queue with its slice left.
- **Selection.** `choose` walks the queues from control to background and
  takes the first thread whose dispatch credit is above 0; a thread
  without credit is passed over and keeps its place. The dispatch of the
  chosen thread ends at $\min(\mathit{now} + s,\ \mathit{now} + a,\ p,\ e)$
  for its slice left $s$, its credit $a$, the end of the period $p$ and
  the external deadline $e$, if any. With no thread taken, the CPU is idle
  until the earlier of $p$, when a ready thread is throttled, and $e$, or
  has no wake time.
- **Stops.** A dispatch ends only with `preempt`, `yield_now`, `block` or
  `remove` of the current thread. Each charges the interval since the
  start of the dispatch, or since its last charge by `requeue`, to the
  context of the dispatch with `ledger::charge`, and takes it from the
  slice left.
- **Preemption.** `preempt` needs a dispatch at or past its deadline, or
  the reschedule flag. During a dispatch, `admit`, `enqueue` and `requeue`
  set the flag when the thread that they make ready or move has credit and
  an effective class above that of the current thread, and `requeue` of
  the current thread sets it always; every stop clears it.
- **States.** A thread is new until `admit` makes it ready, and then
  ready, running, blocked or removed; only a ready thread is chosen, and a
  removed one is never chosen or admitted again.
- **Admission.** `admit` checks the references of the creator and of the
  thread, that the thread is new, and that its class and its ceiling are
  not above the class of the creator, and refuses the last with
  `AdmissionRejected`; `ledger::admit` checks the amounts.
- **Checks first.** As in the ledger, each entry makes all its checks
  before its first write and returns the first error of its order; a
  refused entry changes no field of the record, no scheduling state and no
  budget record.

At boot:

- **Platform parameters.** Both boards give, in microseconds, a period of
  100,000, caps of 20,000, 50,000 and 20,000, a margin of 10,000 and a time
  slice of 7,812, a 128th of a second rounded down. The boot wiring passes
  them to `percpu::install` once, before any entry from EL0, and stops the
  boot with `ledger: <error>` or `scheduler: <error>` when `Ledger::new` or
  `validate_parameters` refuses them; there is no fallback value.
- **Thread capacity.** The boot wiring of each board refuses a capacity
  record with more threads than `ledger::MAX_THREADS` before it carves the
  object table, with `ledger: RecordCapacity`, so every thread slot has a
  budget record.
- **The timer.** An image whose scheduler takes the timer over arms it at
  the deadline of each dispatch or the wake time of an idle CPU. The
  compare value of the physical timer is the deadline moved by the
  difference of a read of the virtual count and a later read of the
  physical count, so the timer fires once the virtual count has reached the
  deadline, at most the ticks between the two reads after it; a compare
  value beyond the range of 64 bits saturates.

## Examples

### ex1: The platform parameters in ticks

At the counter frequency of QEMU virt, 62,500,000 Hz, a period of 100
microseconds, caps of 20, 50 and 20 and a margin of 10 give a period of
6,250 ticks, the caps 1,250, 3,125 and 1,250 and the margin 625, and every
cap is unallocated.

### ex2: Parameters beyond the period are refused

With the period and the caps of ex1, a margin of 11 microseconds exceeds
the period by one, and `Ledger::new` refuses it with
`InvalidConfiguration`, as it refuses the parameters of ex1 at the
frequency 0. This is the rejected input of the feature.

### ex3: An overrun is repaid at the next boundaries

At 1,000,000 Hz, where a tick is a microsecond, with the parameters of ex1
and the epoch 0, a thread of control with the budget 20 runs from 0 to 45:
it has no credit and the debt 25, and its class has spent 45. At 100 its
debt is 5; at 200 its dispatch credit is 15, up to the end of the period
at 300.

### ex4: Holdings carved and returned by class

With the parameters of ex3, the root's thread holds 20, 50 and 20 of
control, interactive and background. It admits A in interactive with 30
of interactive and 10 of background, after which it holds 20, 20 and 10;
A admits B in background with 10, after which A holds 30 of interactive
alone. The release of B returns 10 of background to A, and the release of
A returns 30 and 10 to the root, which holds 20, 50 and 20 again.

### ex5: A loan charges the lender

With the parameters of ex3, A of control with the budget 20 lends its
context to B of background with the budget 10 and the ceiling control. B
runs on A's context in control with the dispatch credit 20; after it runs
for 7 ticks, A has spent 7 and B nothing, B's CPU time is 7, and the
control class has spent 7 and the background class nothing. The
withdrawal of B gives `Withdrawn`, and B runs on its own context again, in
background with the dispatch credit 10.

### ex6: The ninth loan is refused

With the parameters of ex3, T0 of control lends its context along a chain
of eight threads of background, T1 to T8, each with the ceiling control;
T8 borrows the context of T0 at depth 8. A loan from T8 to T9 would be the
ninth level: `lend` refuses it with `LoanDepth`, and no record, class
ledger or holding changes.

### ex7: A dispatch ends at its earliest limit

With the parameters of ex3 and a time slice of 10 microseconds, the root
admits A in control with the budget 13 at 0. `choose` at 0 runs A with the
deadline 10, the end of its slice. Preempted at 10 with the credit 3, A
takes the tail with a whole slice, and `choose` runs it again with the
deadline 13, the end of its credit. Preempted at 13 without credit, A is
throttled, and `choose` leaves the CPU idle with the wake time 100, the end
of the period. At 197 A has the credit 13 again, and `choose` runs it with
the deadline 200, the end of the period.

### ex8: A woken control thread preempts

With the parameters and the time slice of ex7, H in control and L in
background each have the budget 20. H runs from 0 and blocks at 2, and L
runs from 2 with the deadline 12. A timer interrupt at 5 comes early:
`preempt` refuses it with `InvalidState`, and L keeps its dispatch. At 7
`enqueue` makes H ready and sets the reschedule flag; `preempt` at 7 puts L
back at the head of its queue with 5 ticks of its slice left, and `choose`
runs H with the deadline 17.

## Design

- **A ledger for each CPU.** The ledger holds the state of the component
  on one CPU: the epoch, the period, the caps and the margin, read-only
  after boot; the class ledgers; the unallocated holdings with the root
  flag; and a record table with one budget record for each thread slot
  of a thread pool of at most 256 slots, by its slot number. The object
  slots hold no record.
- **One model.** A budget is a field of a record and a cap a field of a
  class ledger; there is no scheduling-context object, replenishment list
  or timeout handler, and a charge changes one record and one class ledger
  ([references](#references)).
- **Copies and write sets.** The write entries stage each thread slot that
  they change under its key, and each class ledger and the unallocated
  holdings under keys that the module numbers, so that the composer's
  buffer counts the items of the write set; they change copies that the
  ledger keeps, found by slot number, which `Ledger::commit` writes back
  and `Ledger::discard` drops with the commit or the discard of the
  buffer. So an operation that fails after an entry leaves the ledger as
  it was, as long as its write set stays within the capacity of the
  buffer, which the composer keeps
  ([check and execute](../../domains/scheduling/budget-ledger/contract.md#check-and-execute)).
- **Layer 4.** The module refers to the module `objects` alone, for the
  references, their resolution and the write sets; it defines no callback,
  and the scheduler, IPC, the creation and the reap compose its entries.
- **Several CPUs.** With one CPU every record belongs to the ledger of the
  executing CPU, and the pending charges of another CPU stay 0. The record
  of a thread on another CPU, the charge to it and the move of a record
  between ledgers belong to the multicore domain.
- **Provable shapes.** The module follows the provable Rust subset in the
  code shapes of its
  [proof path](../../domains/scheduling/budget-ledger/proof.md#code-shapes):
  an entry that takes the object table holds no branch, a value for each
  class is a structure of three fields written out one by one, a
  conversion is computed in `u128` and narrowed after a comparison, and a
  truncated subtraction is a comparison and a subtraction.
- **A scheduler record for each CPU.** The record holds the run queues,
  the current dispatch with its start, its deadline, the owner of its
  context and its class, the timer deadline, the reschedule flag and the
  time slice. It also holds a table of the scheduling states of the
  threads by slot number, each with the reference of the thread that it
  describes, so that an entry of another generation reads as a new thread;
  the table holds `RECORDS` = 256 entries, as the record table of the
  ledger does, and the thread slots of the objects component hold no
  scheduling state.
- **Queues as links.** A run queue is the slots of its first and its last
  thread, with a link from each thread to the next in its scheduling
  state, so joining and leaving write a fixed number of states; a thread
  that leaves from the middle is found by a walk to the thread before it.
- **Copies.** As the ledger does, the write entries stage each thread slot
  that they change under its key and the record under a key that the
  module numbers, and change copies that `RunQueues::commit` writes back
  and `RunQueues::discard` drops.
- **Layer 5.** The module refers to `objects` and to `ledger` alone; it
  defines no callback, and dispatch, the waits, IPC, the creation and the
  lifecycle compose its entries.
- **The per-CPU record.** The architecture crate keeps the record of the
  CPU in a static in `.bss`, never on the boot stack, and writes the
  ledger and the scheduler record there once at boot on an init stack of
  its own. It lends the record with the interrupts masked and refuses a
  second lend while the first lasts.
- **One CPU.** The run queues of another CPU, the choice of a CPU and the
  pending queues between CPUs belong to the multicore domain.
- **A test composition.** `scheduling_rig` writes the occupation of a
  thread slot back before it admits the thread in a write set of its own,
  since a slot that the buffer occupies does not resolve for the entries
  of the ledger and the scheduler before its write-back; a refused
  admission releases the slot in a third write set, which leaves its
  generation one higher. The boot of the root of the creation contract admits
  its thread after a write-back in the same way, but excludes every refusal
  before its first write; the module goes once the operations on calls and waits
  exist and its image makes its calls from EL0 (planned).
- **One exception to the subset.** The entries hold no branch: they
  resolve, read the ledger, stage their keys and pass values to a
  submodule. The walk of a run queue calls an entry of the ledger, which
  takes the object table, in a loop. The pinned tools reject such a
  function, and the scheduler has no proof target yet
  ([extractability](../../domains/scheduling/scheduler/contract.md#extractability)).

## References

- A. Lyons, K. McLeod, H. Almatary, G. Heiser, "Scheduling-context
  capabilities: a principled, light-weight operating-system mechanism for
  managing time", EuroSys 2018,
  <https://trustworthy.systems/publications/full_text/Lyons_MAH_18.pdf>:
  the scheduling contexts, replenishment lists and timeout handlers that
  this model leaves out, and the donation of a client's budget to a server
  that its loans resemble.
- Arm Limited, *Arm Architecture Reference Manual for A-profile
  architecture*, DDI 0487, version M.d, 2026: the generic timer, its
  virtual counter `CNTVCT_EL0` and its frequency `CNTFRQ_EL0`.

## Implementation

- `kernel/src/ledger.rs`: the types `Parameters`, `LedgerError`, `Class`,
  `Amounts`, `ClassLedger`, `Source`, `Record` and `Ledger`, the constants
  `MAX_LOAN_DEPTH`, `RECORDS` and `MAX_THREADS`, and the entries, each of
  which resolves its references, stages its keys and passes the results to
  a submodule.
- `kernel/src/ledger/accounts.rs`: the conversion and the checks of
  `Ledger::new`, the period index, the bringing up to date of a record and
  a class ledger, and the closed form of a charge.
- `kernel/src/ledger/admission.rs`: the admission of the root and of a
  thread, the carving and the return of the holdings, and the release.
- `kernel/src/ledger/charging.rs`: the charge, the replenishment, the
  dispatch credit and the CPU time.
- `kernel/src/ledger/lending.rs`: the loan with its depth and effective
  class, and the withdrawal.
- `kernel/src/ledger/copies.rs`: the keys of the items, the copies of the
  write set in progress, their write-back and their drop.
- `kernel/src/scheduler.rs`: the types `Parameters`, `SchedulerError`,
  `Selection` and `RunQueues` with the scheduling state of a thread, the
  constant `PRIORITIES`, and the entries, each of which resolves its
  references, reads the ledger, stages its keys and passes the results to
  a submodule.
- `kernel/src/scheduler/parameters.rs`: the check of the time slice.
- `kernel/src/scheduler/copies.rs`: the empty record, the copies of the
  write set in progress with their reads and writes, their write-back and
  their drop, and the keys of the items.
- `kernel/src/scheduler/queues.rs`: a thread that joins the tail or the
  head of a queue or leaves it, and the walk to the thread before another.
- `kernel/src/scheduler/readiness.rs`: the checks and the writes of
  `admit`, `enqueue`, `remove` and `requeue`.
- `kernel/src/scheduler/selection.rs`: the walk of each queue for its first
  thread with credit, the choice of the highest class, the deadline of a
  dispatch and the wake time of an idle CPU.
- `kernel/src/scheduler/stops.rs`: `preempt`, `yield_now` and `block`,
  with the charge of each stop, and the end of the current dispatch that
  `remove` shares.
- `kernel/src/scheduling_rig.rs`: the test composition, `Buffers` and the
  value types of its functions, and `spawn`, `choose` and `preempt`.
- `kernel/arch/src/percpu.rs`: the per-CPU record `Cpu` with its storage,
  `install` with the init stack and its canary, and `enter_masked`.
- `kernel/arch/src/timer.rs`: the conversion of a timer deadline into the
  compare value of the physical timer, and the setting of the virtual and
  the physical timer to a deadline of the scheduler.
- The board crates: the platform parameters and `stop_install` in their
  `lib.rs`, the call of `percpu::install` in the boot of their default
  images, and the check of the thread capacity in the boot wiring of the
  object table, `object_table.rs` on QEMU virt and `object_wiring.rs` on
  the Pi 5.

## Verification

- **Host.** The tests of the module run in the `test` and `test-release`
  steps of `cargo xtask check`: the checks of `Ledger::new` at their limits
  and in their order, at 1,000,000 Hz and at the frequencies of QEMU virt
  and the Pi 5; the closed form of a charge against a model that charges
  one tick at a time; replenishments across 0, 1 and $10^{12}$ boundaries
  and the repayment of a debt; the carving by class and the conservation
  of the holdings in a property test with a fixed seed; the root admitted
  once; chains of loans of every depth, the effective class of each of the
  27 combinations of classes and the charge of a borrowed context;
  admissions, releases and loans within a dispatch that the scheduler
  charges up to them; every error, which changes nothing, and a fault at
  the fault-injection point of the commit after each write entry; the
  largest write set of each entry; the examples above; and the 39 frozen
  [vectors](../../domains/scheduling/budget-ledger/contract.md#legacy-test-vectors)
  that have cases of the component, 38,918 cases, whose outputs the
  results test writes to `scheduling/budget-ledger.results` and
  `cargo xtask formal vectors` compares line by line with the replay of the
  specification. The tests establish the rules on values in host memory.
- **Host, scheduler.** The tests of the module `scheduler` run in the same
  steps and drive the ledger through its entries: the check of the time
  slice at its limits; the run queues against an independent model of the
  queues, the states, the slices and the reschedule flag, in a property
  test of 8 fixed seeds with 400 random steps each that admit, choose,
  stop, block, wake, remove, lend, withdraw and requeue; the deadline at
  each of its four limits and the wake time of an idle CPU; a higher class
  made ready at the return of a call and at the timer interrupt; the
  states of a thread; the order of the errors of the composed admission;
  every error, which changes no field of the record, no scheduling state
  and no budget record; the largest write set of each entry, counted in a
  write-set buffer; the examples ex7 and ex8; and the 52 frozen
  [vectors](../../domains/scheduling/scheduler/contract.md#legacy-test-vectors)
  that have a case of the component, with `objects-13` of the objects
  contract, each a test that asserts the expected outputs of its row. The
  vectors are not in a file of the repository yet, so no results are
  written. The tests of `percpu` write the record into storage of their own
  and check that the errors of `Ledger::new` come before those of
  `validate_parameters`.
- **Host, composition and boards.** The tests of `scheduling_rig` spawn,
  choose and preempt through the three functions, a refused admission
  among them, which releases the slot in a third write set, and an idle
  CPU until the end of a period. The tests of the board crates pass the
  parameters of each board at 62.5 MHz, 54 MHz and 1 MHz through
  `Cpu::new` and `validate_parameters`, and see the time slice refused at
  1 Hz; they check the thread capacity, 256 accepted and 257 refused, and
  its order among the checks of the capacity record. The tests of
  `timer::physical_compare` cover the offset with its wrap, both
  saturations, and the firing at or after the deadline. Every test passes
  `now` and the parameters itself and reads no counter.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  three compile-fail cases below `kernel/compile-fail/`: a struct literal
  of `Ledger` and one of `Record` outside the module, which their private
  fields refuse, and a derive of `Clone` on `Ledger`, which the guard of
  the module refuses.
- **Proofs, ledger.** The proof target `budget-ledger` of
  `verification/targets.json` has the nine functions of the contract's
  [entry table](../../domains/scheduling/budget-ledger/contract.md#entry-points)
  as its roots. For each root, a theorem listed in `theorems` states that
  the function returns what the specification gives, for a write entry the
  state of the copies after it, or its error in the same order, and that a
  failure writes nothing of the ledger, for every input of its machine
  widths, under the premises of the
  [proof path](../../domains/scheduling/budget-ledger/proof.md), the
  premises of time among them; the gate builds and audits them and runs the
  registered mutants of the target, which the proofs reject. The
  specification of the component and its statements are proved. The proof
  target `ipc` ([IPC](ipc.md#verification)) proves `ledger::charge_if` (the
  charge of `ledger::charge` as the scheduler makes it),
  `ledger::check_loan_depth`, the write-back of the copies,
  `Ledger::commit`, and their drop, `Ledger::discard`. No theorem covers
  `check_amounts`, `check_holdings` or the composition of the entries by their
  callers, which are open obligations.
- **Proofs, scheduler.** The scheduler has no specification and no target
  yet. The target `ipc` proves the write-back and the drop of its copies,
  `RunQueues::commit` and `RunQueues::discard`, and the read of the copy of
  the record of the CPU, `record` of `copies.rs`, and assumes what it needs
  of `block`, `enqueue` and `requeue`; no theorem covers the rest. The
  statics, the masking and the init stack of `percpu`, the functions of
  `scheduling_rig`, the conversion of `timer` and the calls of
  `percpu::install` by the boards are open obligations of
  [`verification/open.json`](../../../verification/open.json).
- **QEMU.** The default image of `cargo xtask qemu-boot` installs the
  per-CPU record at each of its boots. Its case `budget-schedule` runs
  three spinning threads of the three classes on QEMU virt until it has
  judged four whole periods, each with the cap of its class as its budget,
  and judges by the period boundaries and the board's parameters, with no time
  threshold, that a thread without credit does not run before the boundary
  that replenishes it, that the control thread replenished at the end of a
  period runs at the timer interrupt that then stops a lower class, that
  under that load the control thread runs first in each judged period on its
  whole credit, and that a nested lend of the record is refused
  ([testing](../../conventions/testing.md#entry-points)). The one call that the
  case then makes ([IPC](ipc.md#verification)) blocks its caller, and the image
  does not preempt the thread whose signal makes another ready
  ([Waits](waits.md#verification)), so the preemption of a running thread by one
  that a call or a signal makes ready is covered by the host tests alone.
- **Board.** None: no run on the Raspberry Pi 5 exercises its parameters,
  the record or the physical timer.

## Limitations

- The [dispatch](dispatch.md) schedules the thread of the root, for the
  test images `root-boot`, `dispatch`, `creation` and `vm` of QEMU
  virt. In the image `creation` it schedules the threads of two children as
  well. The reap of a child process is not implemented, and no operation makes
  a call, by which the module `ipc` lends budgets. For more threads only the
  test compositions `scheduling_rig`, with a spawn that differs from the
  creation contract, and `ipc_rig` compose the entries.
- The default images install the per-CPU record but run no thread at EL0
  and do not arm the timer by the scheduler.
- The record table holds 256 records, one for each thread slot of a thread
  pool of at most that capacity
  ([budget records](../../domains/scheduling/budget-ledger/contract.md#budget-records)).
- The scheduling state of a thread is kept for a thread pool of at most
  256 slots, the same bound; a slot beyond it reads as new.
- The init stack of `percpu` takes 256 KiB of `.bss` while `Ledger::new`
  and `RunQueues::new` return their records by value, and its canary
  detects an overrun only after it happened.
- One CPU: the charges between CPUs, the move of a record between ledgers
  and the run queues of other CPUs are not covered.
