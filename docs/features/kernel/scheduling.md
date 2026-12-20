---
id: krepi.kernel.scheduling
title: Scheduling and budgets
status: partial
modules:
  - kernel/src/ledger.rs
  - kernel/src/ledger/accounts.rs
  - kernel/src/ledger/admission.rs
  - kernel/src/ledger/charging.rs
  - kernel/src/ledger/copies.rs
  - kernel/src/ledger/lending.rs
tests:
  - kernel/src/ledger/tests.rs
  - kernel/src/ledger/tests/admission.rs
  - kernel/src/ledger/tests/arithmetic.rs
  - kernel/src/ledger/tests/examples.rs
  - kernel/src/ledger/tests/lending.rs
  - kernel/src/ledger/tests/results.rs
  - kernel/src/ledger/tests/writes.rs
suites: none
theorems: none
related:
  - krepi.kernel.object-table
---

# Scheduling and budgets

## Summary

The scheduling of krepi runs each thread in one of three priority classes,
control, interactive and background, on a budget per period that its
creator carves from its own holdings. This document covers so far the
budget ledger of each CPU, the module `ledger` of the core: the period,
the cap of each class and the ledger of each class; the budget record of
each thread, with its holdings of each class, its spent, its CPU time and
the context that it borrows; the charge of a stopped dispatch, with the
debt of an overrun; the replenishment at period boundaries; the admission
that carves the holdings of a new thread from those of its creator, class
by class, and the release that returns them; the loan of a caller's
context to the service of its call and its withdrawal; and the dispatch
credit that the scheduler is to read.

The ledger is kernel state in EL1, one for each CPU, which the kernel
owns; no entry is an operation of the ABI. The run queues, the selection
of the thread that runs, time slices and preemption belong to the
scheduler, when a loan is made and withdrawn to IPC, and the creation and
the reap of a process to the modules that compose the admission and the
release; none of them exists yet, so the status is `partial`.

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

`Ledger::new`, `Parameters`, `Ledger` and `LedgerError` are `pub`, for the
boot wiring; every other item is `pub(crate)`. Every entry but
`Ledger::new` takes the ledger of the executing CPU, the object table by
`&`, with which it resolves its thread references, and, for a write entry,
the write-set buffer of that CPU by `&mut`. Every error is one of
`LedgerError`: `InvalidConfiguration`, `Overflow`, `WrongPool`,
`StaleReference`, `OutstandingLoan`, `AdmissionRejected` and `LoanDepth`.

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
  `MAX_LOAN_DEPTH` and `RECORDS`, and the entries, each of which resolves
  its references, stages its keys and passes the results to a submodule.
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
  results test writes to `scheduling/budget-ledger.results`. The contract
  names no replay of the specification yet, so no comparison of those
  results runs. The tests establish the rules on values in host memory.
- **Compile-time guards.** The `subset` step of `cargo xtask check` builds
  three compile-fail cases below `kernel/compile-fail/`: a struct literal
  of `Ledger` and one of `Record` outside the module, which their private
  fields refuse, and a derive of `Clone` on `Ledger`, which the guard of
  the module refuses.
- **Proofs.** The planned target `budget-ledger` of
  `verification/targets.json` has the nine functions of the contract's
  [entry table](../../domains/scheduling/budget-ledger/contract.md#entry-points)
  as its roots; a run that names it extracts and type-checks them. No
  theorem covers the code: the specification of the component and its
  statements are proved, and the refinement proof of the target is an open
  obligation of the module.
- **QEMU and board.** None: no board builds a ledger yet.

## Limitations

- No module of the core composes the entries: the scheduler, IPC, the
  creation and the reap of a process are not implemented, and no board
  calls `Ledger::new`.
- The record table holds 256 records, one for each thread slot of a thread
  pool of at most that capacity
  ([budget records](../../domains/scheduling/budget-ledger/contract.md#budget-records)).
- One CPU: the charges between CPUs and the move of a record between
  ledgers are not covered.
