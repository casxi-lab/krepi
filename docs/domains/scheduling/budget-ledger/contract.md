# Budget-ledger contract

This page governs the code of the `budget-ledger` component of the
[scheduling and budgets](../README.md) domain: the ledger of each CPU with
its period, its class caps and the ledger of each class; the budget record
of each thread with its holdings, its credit and its CPU time; the charge
of a stopped dispatch, with the debt of an overrun; the replenishment at
period boundaries; the admission that carves the holdings of a new thread
from those of its creator, class by class, and the release that returns
them at the reap; and the loan of a caller's context to the service of its
call and its withdrawal. The run queues of the classes, the selection of
the thread that runs, its time slice, preemption and the admission checks
of the class and the ceiling belong to the
[scheduler](../scheduler/contract.md) component, the module `scheduler` of
the core, which reads the dispatch credit that this page gives;
when a loan is made and withdrawn belongs to the
[IPC](../../ipc-waits/ipc/contract.md) component, the module `ipc`;
the creation and the reap of the thread of a process belong to `creation` and
`lifecycle`, which compose the admission and the
release of this page. The observable behaviour that these rules serve,
with its evidence, is in the [requirements](requirements.md). The
[specification](specification.md) states these rules in Lean, and the
[proof path](proof.md) gives the proof of the code against it.

## Terms

- **Tick.** One count of the virtual counter `CNTVCT_EL0`, which EL0 also
  reads ([EL0 controls](../../memory/address-space/contract.md#el0-controls)).
  Every time and every amount of this page is in ticks.
- **Time.** The value of the virtual counter that the architecture crate
  reads once on entry to a transition and passes to the entries of this
  page as their argument `now` ([ND-01](../../../security.md#nd-01)). The
  **premises of time** are that the time does not decrease within a boot
  and stays below $2^{63}$; no entry checks them.
- **Ledger.** `ledger::Ledger`: the ledger of one CPU, with the
  epoch $E$, the period $P$, the cap $C_k$ of each class $k$, the kernel
  margin $M$, the class ledger of each class, and the unallocated holdings
  with the root flag ([Classes](#classes)).
- **Class.** One of the three priority classes, control, interactive and
  background, from the highest to the lowest. `ledger::Class`
  defines the classes and this order, which [Lending](#lending) and
  [Admission and release](#admission-and-release) compare, and the
  scheduler's
  [priority classes](../scheduler/contract.md#priority-classes) select by
  it; the module of this page is below the scheduler's.
- **Period index.** $\pi(t) = \lfloor (t - E) / P \rfloor$ for a time
  $t \ge E$. The **boundaries** are the times $E + nP$ for $n \ge 1$, and
  the **current period** at $t$ runs from $E + \pi(t) P$ to its **end**,
  $E + (\pi(t) + 1) P$.
- **Budget record.** `ledger::Record`: the fields of
  [Budget records](#budget-records), held by the ledger for a thread slot.
- **Holding.** The amount per period that a record holds of one class. The
  **budget** $b$ of a record is its holding of its own class. A record
  holds nothing of a class above its own, and its holdings of the classes
  below its own are what it can give, besides its budget, to the threads
  that it admits ([Admission and release](#admission-and-release)).
- **Spent.** The amount $s$ that a record or a class ledger has used, net
  of the replenishments it has received, as of its **stamp**, the period
  index at which it was last brought up to date. The **remaining credit**
  is $\max(b - s, 0)$ and the **debt** $\max(s - b, 0)$, with the cap in
  place of $b$ for a class ledger.
- **Context.** The record that pays for a dispatch: the record of the
  thread that runs, or the record that it borrows. The thread of that
  record is the **owner** of the context.
- **Source.** The context that a record borrows, written as its owner and
  the **depth**, the number of loans from the owner to the borrower, from 1
  to `MAX_LOAN_DEPTH`; or none.
- **Lender and borrower.** The two threads of a loan: the caller of a call
  and the receiver to which it is delivered.
- **Effective class.** The class at which the scheduler runs a thread: its
  own class without a source, and with one the class that
  [Lending](#lending) gives.
- **Ceiling.** The highest class at which a thread may run on a borrowed
  context, which its creator sets at its admission, not above the creator's
  class; a ceiling at or below the thread's own class lends it no higher
  class.
- **Dispatch credit.** What `available` gives for a thread at a time: the
  smaller of the remaining credit of its context and of the class ledger
  of the owner's class, both brought up to date at that time.
- **Kernel domain.** The calling domain of the kernel itself
  ([objects](../../objects-capabilities/objects/contract.md#terms)), which
  admits the root's thread at boot from the unallocated holdings.

## Entry points

The entries of the core are in the module `ledger` of `krepi-kernel`. No
entry of this page is an operation of the ABI inventory: the
class, the amount of each class and the ceiling of a thread are arguments
of the creation of its process, and its CPU time is a result of the query
of the lifecycle component.

| Entry point | Kind | Called by | ABI operation | Rules |
| --- | --- | --- | --- | --- |
| `Ledger::new`, with the value types `ledger::Parameters` and `ledger::LedgerError` | Function that writes nothing but the ledger it returns, host-testable | The boot wiring of each board crate, once for each CPU that it starts, with the platform parameters of the board and the value of `CNTFRQ_EL0`, before any entry from EL0 | None | [Classes](#classes), [Replenishment](#replenishment) |
| `ledger::admit` | Write entry on the copies of a write set, host-testable | The module `creation`, with the [admission](../scheduler/contract.md#admission) of the scheduler, after the write-back that occupies the thread slot of the new thread: the boot of the root, [`creation::boot_root`](../../objects-capabilities/creation/contract.md#the-boot-of-the-root), once, for the root's thread; and the commit of a child, which makes the checks of the scheduler and those of this entry before its first write, with `scheduler::check_class`, `ledger::check_amounts` and `ledger::check_holdings`, in the order of errors | None | [Admission and release](#admission-and-release), [Budget records](#budget-records) |
| `ledger::release` | Write entry on the copies of a write set, host-testable | The module `lifecycle`, in the write set that reaps a process and releases its thread slot, which no composer calls yet | None | [Admission and release](#admission-and-release) |
| `ledger::charge` | Write entry on the copies of a write set, host-testable | The tests. The [scheduler](../scheduler/contract.md#entry-points) makes this charge through `ledger::charge_if` ([Extractability](#extractability)), when the dispatch of the current thread stops, by its preemption, yield, block or removal, and when `requeue` charges the current dispatch up to a change of its context or of the record of the owner of its context, with the start of the dispatch or its last charge and the owner of its context | None | [Charging and debt](#charging-and-debt), [CPU time](#cpu-time) |
| `ledger::replenish` | Write entry on the copies of a write set, host-testable | The write entries of this page, for each record and class ledger that they change, before they change it; and the tests. The scheduler needs no call of its own, since `available` gives the credit as brought up to date | None | [Replenishment](#replenishment) |
| `ledger::lend` | Write entry on the copies of a write set, host-testable | The module `ipc`, when a call is delivered to its receiver, in `ipc::call` and `ipc::receive` | None | [Lending](#lending) |
| `ledger::withdraw` | Write entry on the copies of a write set, host-testable | The module `ipc`, when a call ends for any reason, in `ipc::reply`, `ipc::settle`, `ipc::reply_deleted` and `ipc::drain_step`, for its receiver and each thread downstream of it, at most `MAX_LOAN_DEPTH` in one transition | None | [Lending](#lending) |
| `ledger::available` | Read entry, host-testable | The [scheduler](../scheduler/contract.md#selection-and-time-slices), in its selection, for the deadline of a dispatch, and for the place and the reschedule flag of a thread that it makes ready or moves; and the modules `creation`, in the commit of a child, and `lifecycle`, in a reap, for the owner of the context of the current dispatch | None | [Charging and debt](#charging-and-debt), [Replenishment](#replenishment), [Lending](#lending) |
| `ledger::cpu_time` | Read entry, host-testable | The module `lifecycle`, for the query of the CPU time of a process, which has no caller yet, and the tests | None | [CPU time](#cpu-time) |

## Extractability

The module `ledger` of the core, below `kernel/src/`, follows the
[provable Rust subset](../../../conventions/provable-subset.md): the
classes and their order, the ledgers and their class ledgers, the budget
records, the charge, the replenishment, the admission and release, the
loans and the CPU time. Its items are `pub(crate)` except `Ledger::new`,
the row of the entry table that the boot wiring calls, with the value
types that it takes and returns, `ledger::Parameters`, `ledger::Ledger`
and `ledger::LedgerError`
([provable core](../../../architecture.md#the-provable-core)), and the
constant `ledger::MAX_THREADS`, equal to `RECORDS`, which the boot wiring of
each board reads to refuse a capacity record with more threads than the
record table holds ([budget records](#budget-records)). The module is
in layer 4 of the
[module order](../../../architecture.md#module-order-in-the-core): it
refers to the module `objects`, for the references, the resolution of
thread references and the write sets, and to no module of its own layer,
such as `capabilities`, or above, such as `scheduler`, `waits`, `ipc`,
`lifecycle` and `creation`.

An entry of this page does not receive the one kernel root, which only the
composers above it take by `&mut`; it takes the state of the specification,
the ledger with its record table and the object table, as arguments, by
[rule 3](../../../conventions/provable-subset.md#3-flat-relations-and-one-kernel-root):
every entry other than `Ledger::new` receives the ledger of the executing
CPU, by `&mut` for a write entry and by `&` for a read entry, and the
object table by `&`, with which it resolves its thread references; a write
entry also receives the write-set buffer of that CPU by `&mut`
([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability)).
A write entry stages each thread slot that it changes under the key of the
slot, and each class ledger and the unallocated holdings with the root
flag under a key of another component that the module numbers, so that the
buffer counts the items of [Check and execute](#check-and-execute) while
the write set stays within the capacity of the buffer, a premise of the
composition; it changes the copies of those items that the ledger keeps
for the write set in progress, which `Ledger::commit` writes back and
`Ledger::discard` drops, called by the composer with the commit and the
discard of its buffer, and the buffer holds no copy of the records, the
class ledgers or the holdings: for a thread slot it holds the copy of the
object slot, which no entry of this page changes. The object table that an
entry receives is the table as the last commit of a buffer left it: a
reference to a slot that the composer's buffer occupies and has not yet
written back does not resolve. An entry that takes the object table holds
no branch: it resolves its references, stages its keys and passes the
results, as values, to a function of the module that makes the checks. The
module defines no callback: the stop of a dispatch, the delivery and end of
a call, the creation and the reap of a process are composed by the
scheduler and by `ipc`, `creation` and `lifecycle`, and each entry of this
page gives only the checks and the writes of its own part.

Five functions of `ledger.rs` that other modules call are no entries, and
no roots of the target. `ledger::charge_if` takes a `ledger::Charge`, the
thread that ran, the owner of the context of its dispatch and the start of
the interval, or none: for a charge it has the checks, the writes and the
items of `charge`, and for none it stages one key, which its caller gives
and stages in any case, and writes nothing. The scheduler charges only the
outcomes whose checks pass, so this function lets it hold no branch while it
holds the object table. `ledger::check_loan_depth` resolves a lender and
makes the check of `lend` on the depth of a new loan (`LoanDepth`), without
a borrower and without a write: the module `ipc` makes it among the checks
of a delivery. `ledger::check_root_flag` makes the check of `admit` of the
root on the root flag (`AdmissionRejected`), without a thread and without a
write: the boot of the root makes it before its first write
([the boot of the root](../../objects-capabilities/creation/contract.md#the-boot-of-the-root)).
`admit` keeps its own comparison of the flag.
`ledger::check_amounts` and `ledger::check_holdings` make the checks
of `admit` on the form of the amounts (`InvalidConfiguration`)
and on each amount against the holding of the creator (`AdmissionRejected`),
with the functions of `admit`, without the new thread and without a write. The
commit of a child makes them before its first write
([child processes](../../objects-capabilities/creation/contract.md#child-processes)).

The ledger of each CPU is in the per-CPU record of the architecture crate.
Finding the record of the executing CPU and masking its
interrupts is the adapter that the objects contract lists among its
[open obligations](../../objects-capabilities/objects/contract.md#open-obligations);
lending the ledger by `&mut` for no longer than the token of the CPU lives
is an adapter of the architecture crate, outside the proof target, which
[Open obligations](#open-obligations) lists. The source paths of the
module:

```paths
kernel/src/ledger.rs
kernel/src/ledger
```

## Budget records

The record table of the ledger of each CPU holds a budget record for each
thread slot, by its slot number: the record of the thread that the slot
holds, and the cleared record of a slot that holds none. The table holds
`RECORDS` = 256 records: a thread slot at or beyond it holds the cleared
record and a write there changes nothing, so that the thread pool has at
most `RECORDS` slots is a premise of the composition. The default capacity
record of each board has 256 threads, and the boot wiring of each board
refuses a capacity record with more than `ledger::MAX_THREADS` threads, as
many as `RECORDS`, before it carves the object table, with a stop whose
message is `ledger: RecordCapacity`. With one thread to a process, the
record of a thread is also the record of the process. A record has these
fields:

| Field | Content | Written by |
| --- | --- | --- |
| `class` | The class of the thread | `admit` |
| `ceiling` | The class of its ceiling | `admit` |
| `holdings` | One amount for each class, 0 for each class above `class`; the one of `class` is the budget $b$ | `admit`, `release` |
| `spent` and `stamp` | The spent $s$ and the period index at which it is up to date | `admit`, `charge`, `replenish`, `release` |
| `cpu` | The CPU time | `admit`, `charge` |
| `source` | None, or the owner of the borrowed context and the depth | `admit`, `lend`, `withdraw` |
| `effective` | The effective class | `admit`, `lend`, `withdraw` |
| `pending` | The pending ticks: charges from another CPU that its own ledger has not yet added to `spent` | `admit`; a `charge` on another CPU, and the write entries that add it to `spent` |

- **One model.** The record and the class ledgers are the whole budget
  model: each thread has one budget per period, each class one cap per
  period, and every record and class of a CPU shares one epoch and one
  period.
- **Bounds.** Every holding, every budget and every cap is at most $P$,
  and $P < 2^{62}$; the `spent` of a record or a class ledger and the `cpu`
  of a record are at most the time less $E$, so below $2^{63}$, since the
  intervals of the dispatches of one CPU do not overlap and every charge
  adds one of them.
- **Holdings by class.** A record holds nothing of a class above its own:
  the root's class is control, the highest; an admission gives a thread
  holdings of its own class and of the classes below it only; and a
  release adds them to the record of the creator, whose class is not below
  the thread's ([Admission and release](#admission-and-release)).
- **References.** A record names other threads only by thread references
  of the objects component: the owner in its `source`. No record holds a
  copy of the credit of another.
- **Released threads.** No `source` names a thread whose slot has been
  released: the IPC component withdraws every loan downstream of a thread
  when it settles the calls of that thread, before the reap of the
  thread's process, a premise of the composition that `release` does not
  check ([Lending](#lending)). No dispatch outlives the record of the
  owner of its context either: a withdrawal during a dispatch is followed
  by the scheduler's `requeue`, which charges the dispatch up to that
  time.

## Classes

The ledger of a CPU has the class ledger of each class: its cap $C_k$,
its `spent` $S_k$ and its `stamp`. The class ledger counts every interval
that a context of a record of its class pays for, whichever thread runs
on it, and its remaining credit bounds the dispatch credit of every thread
whose context is of that class.

- **No borrowing between classes.** A class never uses the cap of another,
  and an admission carves each holding from a holding of the same class
  ([Admission and release](#admission-and-release)). The cap of a class
  that its threads leave unused in a period is lost at the next boundary,
  as unused credit always is ([Replenishment](#replenishment)).
- **One period.** Every class ledger and every record of the ledger counts
  its periods from the epoch $E$ with the period $P$, so all of them
  replenish at the same boundaries.
- **Platform parameters.** `Ledger::new(parameters, frequency, now)` takes
  the replenishment period `REPLENISH_PERIOD`, the caps `CONTROL_CAP`,
  `INTERACTIVE_CAP` and `BACKGROUND_CAP` and the kernel margin
  `KERNEL_MARGIN` of the board in microseconds, which the table of the
  scheduler's
  [platform parameters](../scheduler/contract.md#platform-parameters-and-time)
  lists, and the frequency of the counter in hertz, the value of
  `CNTFRQ_EL0`. It converts each value $u$ into
  $\lfloor u \cdot f / 10^6 \rfloor$ ticks, and the margin into
  $\lceil u \cdot f / 10^6 \rceil$ ticks, so that no conversion enlarges a
  cap or shrinks the margin. It makes these checks in this order and
  returns the first error:
  1. the frequency is not 0 (`InvalidConfiguration`);
  2. each converted value, computed without overflow, fits 64 bits
     (`Overflow`);
  3. the period is at least 1 tick and below $2^{62}$ ticks
     (`InvalidConfiguration`);
  4. the caps and the margin, summed without overflow, do not exceed the
     period (`InvalidConfiguration`).
- **A cap of 0.** The checks accept a cap of 0, as the vectors of a class
  without capacity have it: the class then admits no thread, except that
  the root's thread is still admitted in control, with the budget 0, when
  the control cap is 0. The root's thread runs on its holding of control
  ([Admission and release](#admission-and-release)), so the values of a
  board, which the scheduler's table of platform parameters gives, have a
  `CONTROL_CAP` of at least 1 tick; this is a rule for those values, which
  `Ledger::new` does not check.
- **Starting state.** A ledger that passes the checks has the epoch $E$
  equal to `now`, every class ledger with `spent` 0 and `stamp` 0, an
  unallocated holding of each class equal to its cap, and the root flag
  clear. The epoch, the period, the caps and the margin are read-only
  after boot.
- **Margin.** The part of the period above the caps is the margin of the
  kernel and of interrupt handling; no class and no record holds it. Since
  the caps and the margin do not exceed the period, the dispatch credit
  that the classes give in a period leaves at least the margin to the
  kernel, the bound that the scheduler's
  [reserved control capacity](../scheduler/contract.md#reserved-control-capacity)
  relies on. An overrun of a dispatch can use the margin; it is debt of its
  record and its class, repaid by later periods.

## Charging and debt

`charge(thread, owner, since, now)` charges the interval from `since`, the
time at which the scheduler started the dispatch of `thread` or last charged
it, to `now`, the time at which that dispatch stops or the scheduler's
`requeue` charges it. `owner` is the owner $O$ of the context that the
dispatch has, which `available` gave when the dispatch started and which the
scheduler keeps with the dispatch. `since` is not later than `now`, a
premise of the scheduler, and the stamps of the record of $O$ and of the
class ledger of its class are at most $\pi(\mathit{since})$: no entry has
brought them up to date at a later time while the dispatch ran, which the
composers of admission and release ensure
([Admission and release](#admission-and-release)).

- **Context.** The interval is charged to the record of $O$: `thread`
  itself when it had no source at the start of the dispatch, and the owner
  of its source when it had one. A loan or a withdrawal during a dispatch
  does not change the record that the dispatch is charged to: the
  scheduler's `requeue` charges the dispatch up to that time to $O$ and
  continues it on the new context. The charge writes nothing in the credit
  of a borrower; the class ledger charged is that of the class of $O$,
  never that of the borrower or of the borrower's effective class.
- **Whole interval.** Every stop charges its whole interval, whatever its
  reason: the end of a time slice or of the dispatch credit, a yield, a
  block, a sleep, an exit, a fault or a kill. The interval includes the
  work of the kernel between the start of the dispatch and its stop.
- **Debt.** The part of a charge beyond the remaining credit becomes debt
  of the record, and the part beyond the remaining credit of the class
  debt of the class ledger, in full: it is not reduced, not forgiven and
  not charged to any other record.
- **Closed form.** The charge first brings the record of $O$ up to date at
  `since` ([Replenishment](#replenishment)), and then sets its `spent`
  $s$ and its `stamp` from the budget $b$ of $O$:

  ```math
  s' =
  \begin{cases}
  s + (\mathit{now} - \mathit{since})
    & \text{if } \pi(\mathit{now}) = \pi(\mathit{since}), \\
  \max\bigl(s + (e - \mathit{since}) - b,\ 0\bigr)
    + (n - 1)(P - b) + (\mathit{now} - E - \pi(\mathit{now}) P)
    & \text{otherwise},
  \end{cases}
  ```

  where $e = E + (\pi(\mathit{since}) + 1) P$ is the end of the period of
  `since` and $n = \pi(\mathit{now}) - \pi(\mathit{since})$ the number of
  boundaries that the interval crosses; the new `stamp` is
  $\pi(\mathit{now})$. The class ledger of the class of $O$ is charged by
  the same rule with its cap in place of $b$. For a budget or cap of at
  most the period, as every one is ([Budget records](#budget-records),
  Bounds), the value equals that of a model that charges one tick at a time
  and, at each boundary, sets the credit to the smaller of the credit plus
  $b$ and $b$; a stop exactly at a boundary charges the old period and then
  replenishes.
- **CPU time.** The charge adds $\mathit{now} - \mathit{since}$ to the
  `cpu` of `thread` ([CPU time](#cpu-time)).
- **Dispatch credit.** `available(thread, now)` writes nothing and gives
  four values: the owner $O$ of the context of `thread`, `thread` itself
  without a source and the owner of its source with one; the dispatch
  credit, the smaller of the remaining credit of the record of $O$ and of
  the class ledger of its class, both as brought up to date at `now`; the
  end of the current period at `now`; and the effective class of `thread`.
  A thread whose context has a budget of 0, or whose context or class has
  debt, has the dispatch credit 0, and the scheduler starts no dispatch on
  it.
- **Other CPUs.** A charge to an owner whose record belongs to the ledger
  of another CPU adds the interval to the `pending` of that record, which
  the next write entry of this page on the owner's own CPU adds to its
  `spent` first. With one CPU every record belongs to the ledger of that
  CPU, and `pending` stays 0.
- **No other mechanism.** The model has no scheduling-context object, no
  replenishment list, no sporadic server, no timeout handler and no charge
  to an ancestor of a process: a budget is a field of a record, and a
  charge changes one record and one class ledger.

## Replenishment

Bringing a record up to date at a time $t$ applies the boundaries since
its `stamp` $q$: with $k = \pi(t) - q$ boundaries and the budget $b$, its
`spent` becomes $\max(s - k b, 0)$ and its `stamp` $\pi(t)$. A class
ledger is brought up to date by the same rule with its cap.
`replenish(target, now)` writes the result: for a thread, of its record and
of the class ledger of its class; for a class, of its class ledger. Every
write entry of this page brings the records and class ledgers that it
changes up to date at its time before it changes them, so a budget that an
admission or a release changes applies only from the time of that change.

- **One boundary.** At each boundary, the credit $r - d$ of a record becomes
  the smaller of $r - d + b$ and $b$: a debt is repaid first, and a
  positive credit never exceeds one budget. The cap of a class ledger
  replenishes it the same way. The rule above applies $k$ boundaries at
  once and equals $k$ applications of this one.
- **First termination.** Each access makes a fixed number of steps: one
  division of 64-bit values for $\pi(t)$, one multiplication and one
  subtraction, whatever the number of boundaries since the stamp. No entry
  loops over periods.
- **Second termination.** While no admission or release of its thread
  changes its budget, a record with debt $d$ and budget $b > 0$ has the
  dispatch credit 0, so no dispatch on its context starts and no charge
  reaches it; at each boundary its debt falls by $b$ or to 0, a measure
  that decreases strictly while it is positive, and it is 0 within
  $\lceil d / b \rceil$ boundaries. The measure is the debt for a fixed
  budget: its thread, which may run on a borrowed context while its own
  record has debt, lowers $b$ and keeps `spent` when it admits a thread of
  its own class, the only admission that changes its budget, so it can
  raise the debt; its admission of a thread of a lower class takes only
  holdings of the classes below its own and leaves $b$ and the debt as
  they were; and a budget of 0 keeps a debt until a release returns a
  holding of its class
  ([Admission and release](#admission-and-release)). A class ledger with
  debt $d$ and cap $c > 0$ is 0 within $\lceil d / c \rceil$ boundaries by
  the same argument, since no entry changes a cap. A dispatch that runs at
  a boundary is charged by the closed form of
  [Charging and debt](#charging-and-debt), which applies the same rule to
  each boundary it crosses.
- **Budget 0.** A record with budget 0 is never replenished and has the
  dispatch credit 0; a record has budget 0 when it has given its whole
  holding of its own class to the threads that it admitted, or, for the
  root's thread, when the control cap is 0.
- **Waits and sleeps.** A record changes only by the entries of this page:
  blocking, waking and sleeping add and remove nothing, and a record that
  was blocked across boundaries has, when it is next brought up to date,
  the credit that the same boundaries give a record that was ready.
- **No overflow.** By the premises of time and the bounds of
  [Budget records](#budget-records), $k b \le \pi(t) P \le t - E < 2^{63}$
  and the end of a period is below $2^{64}$, so no step of a replenishment
  or of a charge overflows 64 bits.

## Admission and release

- **The root.** `admit(kernel, root, now)`, which the boot of the root
  makes once, gives the root's thread the class control, the ceiling
  control and every unallocated holding of the ledger as its holdings,
  sets the unallocated holdings to 0 and sets the root flag. It refuses
  with `AdmissionRejected` when the root flag is set, since the root has
  been admitted already; the flag decides this also when every cap is 0.
- **A thread.** `admit(creator, child, class, amounts, ceiling, now)`
  admits the thread of a new process for the thread `creator` of the
  process that creates it. `amounts` gives one amount for each class: the
  amount of `class` is the budget of `child`, and the amount of each class
  below `class`, which may be 0, is the holding of that class that `child`
  receives, from which its process can admit threads of that class. It
  makes these checks in this order and returns the first error:
  1. the amount of `class` is not 0, and the amount of each class above
     `class` is 0 (`InvalidConfiguration`);
  2. `creator` and `child` resolve as the objects component states;
  3. the amount of each class does not exceed the holding of `creator` of
     that class (`AdmissionRejected`).

  That `class` and `ceiling` are not above the class of `creator` is a
  check of the scheduler's
  [admission](../scheduler/contract.md#admission); the composer makes the
  checks of both entries in the order of errors that the scheduler's
  [errors](../scheduler/contract.md#errors) give. It then brings the
  record of `creator` up to date at `now`, lowers its holding of each
  class by the amount of that class, and writes the record of `child`: the
  `class`, the `ceiling`, the holdings that `amounts` gives, `spent` 0 at
  the stamp $\pi(\mathit{now})$, `cpu` 0, no source, the effective class
  `class` and `pending` 0.
- **The creator's budget.** The budget of `creator` falls by the budget of
  `child` when `class` is the class of `creator`, and stays as it was when
  `class` is lower, since the amounts of the classes below its own come
  from holdings that are not its budget. Its `spent` is kept, so an
  admission of a thread of its own class can leave it with less remaining
  credit or with debt in the current period. With the class of `child` and
  each class below it carved separately, the process of `child` can admit
  threads of its own class from its budget and threads of each lower class
  from its holding of that class.
- **Release.** `release(owner, child, now)` releases the record of the
  thread `child` of a process that its owner reaps, with `owner` the
  thread of the owner's process, which created it, since no ownership of a
  process is transferred
  ([metadata quotas](../../objects-capabilities/objects/contract.md#metadata-quotas)),
  a premise of the composition that `release` does not check. It checks
  that both resolve and that `child` has no source (`OutstandingLoan`),
  brings the record of `owner` up to date at `now`, adds every holding of
  `child`, of each class, to the holding of `owner` of the same class and
  clears the record of `child`. The `spent` of `child`, including its
  debt, leaves with the record; the class ledger keeps every charge that it
  has counted, so the spending of the class in its period and its debt are
  not erased by a release or a new admission.
- **The current dispatch.** `admit` and `release` bring the record of the
  creator or of the owner up to date at `now`. When that record is the
  owner of the context of the current dispatch of the CPU, as it is when
  the caller runs on its own context, the composer first calls `requeue`
  of the scheduler for the current thread, which charges the dispatch up
  to `now` and continues it from `now`
  ([run queues](../scheduler/contract.md#run-queues)). So the premise of
  [Charging and debt](#charging-and-debt) holds, the interval before the
  change is charged with the budget from before it, and the reschedule
  flag that `requeue` sets makes the return choose again, with a deadline
  for the new budget.
- **Order.** A process is reaped after its children, so the holdings that
  a release returns are those that its admission gave: what its children
  took has returned to it before.
- **Conservation.** From the return of `Ledger::new` on, for each class
  $k$, the holdings of class $k$ of the records of all live threads and
  the unallocated holding of $k$ add up to $C_k$: `Ledger::new` sets the
  unallocated holding to $C_k$, and each admission and each release moves,
  for each class separately, one amount between two of these terms, from
  the unallocated holdings to the root, from a creator to its child or
  from a child back to its owner. So the budgets of all threads of a class
  never add up to more than its cap.

## Lending

`lend(lender, borrower)` lends the context of `lender`: the record of
`lender` at depth 1 when it has no source, and otherwise its source, the
owner $O$ with depth $d$, at depth $d + 1$. It makes these checks in this
order and returns the first error: both resolve as the objects component
states; `borrower` has no source, and is neither `lender` nor $O$
(`OutstandingLoan`); the new depth does not exceed `MAX_LOAN_DEPTH` = 8
(`LoanDepth`). It then writes the record of `borrower` alone: its source
becomes $O$ with the new depth, and its effective class the higher of its
own class and the lower of the effective class of `lender` and the
ceiling of `borrower`.

- **Nested loans.** A borrower that calls lends the same context on, one
  level deeper, so every thread of a chain from $O$ runs on the context of
  $O$, and the effective class is bounded again by the ceiling at each
  level.
- **One holder.** The IPC component lends at the delivery of a call from
  its caller, which blocks until the call ends and withdraws the loans
  before it makes the caller ready. So the threads that use a context form
  one chain from its owner, each blocked in a call but the last, and only
  the last runs. The checks above refuse two loans that would break the
  chain, for different reasons:
  - a loan back to the lender or to the owner of its context, which a call
    to oneself or a cycle of calls would need, and which the IPC component
    refuses before delivery;
  - a second loan to a borrower that has a source, which a delivery to a
    receiver that still serves an earlier call would need; the IPC
    component refuses the receive of such a receiver
    ([budget lending](../../ipc-waits/ipc/contract.md#budget-lending)).
- **Premises of the composition.** `lend` and `release` rely on two rules
  of the IPC component, which they do not check and which no case of
  `OutstandingLoan` covers:
  - the lender has lent its context to no other thread, since a caller
    blocks in its call until the call ends and its loans are withdrawn, so
    the lender of `lend` is the last thread of the chain of its context;
  - the loans downstream of a thread are withdrawn before the reap of its
    process, so no `source` names a released thread
    ([Budget records](#budget-records)).
- **No duplication.** A loan moves no credit and writes no `spent`; every
  charge goes to the owner of the context, so a loan neither adds credit
  nor charges any record twice, and the sum of the credits of the records
  is the same with and without it.
- **No fallback.** The dispatch credit of a borrower is that of the
  borrowed context; a borrower whose borrowed context has no credit does not
  run on its own credit until the context is replenished or the loan is
  withdrawn.
- **Withdrawal.** `withdraw(borrower)` clears the source of `borrower` and
  sets its effective class to its own class, and gives `withdrawn`; for a
  record without a source it writes nothing and gives `none`. When a call
  ends, for any reason, the IPC component withdraws its receiver and each
  thread downstream of it, the threads that hold the context that the call
  lent ([chain of a call](../../ipc-waits/ipc/contract.md#terms)), at most
  `MAX_LOAN_DEPTH` withdrawals, and leaves the loans upstream as they are;
  a withdrawn thread that waits for the reply of a call of its own stays
  blocked in that call, with no context lent to it, until that call ends.
  For a thread that is ready or running when a loan or a withdrawal
  changes its context, the IPC component calls `requeue` of the scheduler,
  which charges a running dispatch up to that time and moves the thread to
  the run queue of its effective class
  ([run queues](../scheduler/contract.md#run-queues)).
- **Full return.** Every end of a call, by reply, timeout, kill, revocation
  or peer closure, withdraws in the same way: the owner's context returns
  whole, less what has been charged to it, and nothing is refunded.

## CPU time

- **Rule.** The `cpu` of a record is the sum of the intervals that
  `charge` has charged for its thread as `thread`, on its own context and
  on borrowed ones; a charge to the owner of a borrowed context adds to the
  `cpu` of the borrower that ran, not to the owner's.
- **Reading.** `cpu_time(thread)` gives the `cpu` of its record: every
  interval that `charge` has charged for it. The part of a dispatch that is
  running, from its start or its last charge, is added when the dispatch
  stops; with one CPU, a thread that is not the current thread has no such
  part.
- **Output.** The CPU time of a process is an observable output for an
  observer with OBSERVE on the process; scheduling decides it, which the
  [observable outputs](../../../security.md#observable-outputs) of the
  security model exempt from the output sources.

## Errors

| Error | Rule broken | Entries | Place in the order of errors |
| --- | --- | --- | --- |
| `InvalidConfiguration` | A counter frequency of 0, a period of 0 ticks or of $2^{62}$ ticks or more, or caps and a margin whose sum exceeds the period; a budget of 0, or an amount above 0 for a class above the class of the thread | `Ledger::new`; `admit` | At boot; for `admit`, the form of the arguments: of the register arguments, or of an argument structure copied in, as their encoding in the ABI inventory gives |
| `Overflow` | A platform parameter whose ticks do not fit 64 bits | `Ledger::new` | At boot |
| `WrongPool` of the objects component | A reference of another pool than the thread pool | Every entry that takes a thread | Handle resolution: the type |
| `StaleReference` of the objects component | A thread reference that is not live | Every entry that takes a thread | Handle resolution: the liveness of the object |
| `OutstandingLoan` | For `lend`, a borrower that has a source, or that is the lender or the owner of the lender's context; for `release`, a record that has a source | `lend`, `release` | Object state |
| `AdmissionRejected` | An amount beyond the creator's holding of the same class; the admission of the root when the root flag is set | `admit` | The caller's quota |
| `LoanDepth` | A loan whose depth would exceed `MAX_LOAN_DEPTH` | `lend` | Shared capacity |

- **Order.** Each entry checks in the order that its rule section states
  and returns the first error. The places of the last column are those of
  the order of errors of the
  [security model](../../../security.md#internal-choices). `LoanDepth`
  depends on the calls of other threads, so it is an error of shared
  capacity, one of the declared global flows of the
  [information-flow boundary](../../../security.md#information-flow-boundary).
- **No change on failure.** No error changes state: an entry of this page
  that returns an error leaves every record, class ledger and holding as it
  was, the copies in the write set included; the keys that it staged before
  its checks stay in the buffer until the composer discards it, a key that
  the buffer held before with its copy, and a new key of a thread slot with
  a copy of the slot as the object table holds it. It writes no counter. A
  composing operation that meets an error discards its buffer and the
  copies, so the kernel state after any failed operation whose write set
  stays within the capacity of a buffer, the premise of
  [Check and execute](#check-and-execute), equals the state before it.
  There is no other exception. An error of `Ledger::new` stops the boot
  before any entry from EL0.
- **Results.** `withdraw` has no error of its own: a record without a
  source is its result `none`, and a reference that does not resolve gives
  the error of its resolution, as for every entry that takes a thread.
  `withdraw`, `charge`, `replenish`, `available` and `cpu_time` have no
  error of their own beyond those of the resolution of their thread, which
  their callers never meet.
- **Names.** The names are those of this contract; the numeric values of
  the errors that reach EL0 through a composing operation belong to the ABI
  inventory.

The prototype's scheduler had 23 errors. This page maps the ten below,
whose rules are here; four of them, `InvalidConfiguration`,
`ClockWentBackwards`, `Object(_)` and `PermissionDenied`, the
[scheduler contract](../scheduler/contract.md#errors) maps as well. That
contract maps the other thirteen and the activation part of the
prototype's `Busy` of its object pool. One of the thirteen,
`AdmissionRejected`, is also an error of `admit` here, for an amount
beyond the creator's holding of the same class and for a second admission
of the root. Here:

| Prototype error | Here |
| --- | --- |
| `InvalidConfiguration` | Kept, for the platform parameters of `Ledger::new` and, for `admit`, a budget of 0 and an amount above 0 for a class above the thread's; the form of the prototype's loan identities does not apply, since a loan has no identity |
| `ClockWentBackwards` | Not applicable: the time is an argument that does not decrease within a boot, a premise of time that no entry checks |
| `Overflow` | Kept, for the conversion of a platform parameter at boot; the overflow of a charge, of a period boundary, of an admission sum and of a count does not apply, since the bounds of [Budget records](#budget-records) and the premises of time exclude it and the counts of the prototype are not kept |
| `Object(_)` | Not kept as a wrapper: the errors of the objects component that this page meets, `WrongPool` and `StaleReference`, are returned as they are |
| `PermissionDenied` | Moved to the capabilities component: the rights of the operations that create and reap a process, CREATE and CONTROL, are checked by their lookups; a loan needs no right of its own, since it is a part of a call, and every record has a ceiling |
| `OutstandingBudget` | Not applicable: a record is released at the reap of its thread at once, its holdings return to the owner, and the spending of its class stays in the class ledger |
| `OutstandingLoan` | Kept, for a borrower that has a source or would close a cycle, and for the release of a record that has a source; that the lender is the last thread of the chain of its context is a premise of the composition of the IPC component, which `lend` does not check ([Lending](#lending)) |
| `StaleLoan` | Not applicable: a loan has no identity; the call that made it identifies it, and the withdrawal of a record without a source is `none` |
| `LoanCycle` | Not applicable: the IPC component refuses a call to oneself and a call that closes a cycle before delivery, so no loan closes a cycle; `lend` refuses such a borrower with `OutstandingLoan` |
| `LoanDepth` | Kept, for a ninth level of depth |

## Check and execute

- `available` and `cpu_time` write nothing.
- `Ledger::new` makes the checks of [Classes](#classes) before it builds
  the ledger that it returns; it runs once for each CPU at boot and cannot
  fail after its checks.
- `admit`, `release`, `charge`, `replenish`, `lend` and `withdraw` make all
  their checks, the resolution of their threads, of the `owner` of
  `charge` and of the owner of a source among them, before their first
  write, and then change only the copies in the write set of their caller.
  Before their checks they stage their keys, which changes no item: for a
  key that the buffer does not hold, `stage` copies a thread slot as the
  object table holds it into the buffer, and stores the key of a class
  ledger or of the unallocated holdings alone, whose value the copies of
  the ledger hold. The composing entry has made the same checks before its
  first write, so its write phase meets none of them.
- The class ledgers and the unallocated holdings with the root flag are
  per-CPU state that the write entries stage in the write set with the
  thread slots, each class ledger keyed by its CPU and its class and the
  unallocated holdings by their CPU, so that the write-back of the
  composing operation changes them together with the records. These kinds
  of keys are this component's, as the
  [write-set transactions](../../objects-capabilities/objects/contract.md#write-set-transactions)
  of the objects component leave the items of the composing components to
  their contracts, like the queue links of other components; with more
  than one CPU, an entry stages only the items of the executing CPU.
- The write entries of this page stage their keys before their checks
  and do not read the result of `stage`, so they return no error of the
  objects component beyond those of the resolution of their threads. That
  the write set of a composing operation, counted by the items of the
  table below and of the components that it composes, stays within
  `WRITE_SET_CAPACITY` items is a premise of the composition, which the
  composer keeps; the write sets below never reach that capacity. Beyond
  it, `stage` refuses the keys that do not fit, which the entries do not
  report, and once the copies of the ledger hold the records of
  `WRITE_SET_CAPACITY` thread slots, the record of a further slot is
  written into the record table, which `Ledger::discard` does not undo. A
  fault-injection point of a test build (`InjectedFault`) discards the
  buffer, and the composer discards the copies with it, which leaves the
  state from before the operation
  ([write-set transactions](../../objects-capabilities/objects/contract.md#write-set-transactions)).

The write set of each write entry of this page, by its items: the thread
slot of a thread, under whose key its record is staged, a class ledger and
the unallocated holdings with the root flag:

| Entry | Write set | Items |
| --- | --- | ---: |
| `Ledger::new` | The ledger that it returns, before any token exists | - |
| `admit` | The thread slots of the creator and of the child, whose records hold the holdings of every class that it moves; for the root, the thread slot of the root and the unallocated holdings with the root flag | 2 |
| `release` | The thread slots of the owner and of the child | 2 |
| `charge` | The thread slot of the owner of the context; the class ledger of its class; the thread slot of the thread that ran, when it is not that owner | 3 |
| `replenish` | The thread slot; the class ledger of its class | 2 |
| `lend` | The thread slot of the borrower | 1 |
| `withdraw` | The thread slot of the borrower, staged also when it has no source and nothing changes | 1 |

The withdrawal of a chain when a call ends writes at most 11 items:

- at most `MAX_LOAN_DEPTH` = 8 items of this page, the thread slots of the
  threads that `withdraw` returns to their own records;
- at most 3 more for `requeue` of the scheduler, for the last thread of the
  chain, the only one of them that can be ready or running, by its
  [check and execute](../scheduler/contract.md#check-and-execute). A write
  set holds each key once, and the slot of that thread is among the 8, so
  `requeue` adds, for a ready thread, the slots of the thread before it in
  its old queue and of the last thread of its new queue and the scheduler
  record; for the current thread, the scheduler record and the two items
  of `charge` other than that slot, the thread slot of the owner of the
  context, which is upstream of the threads withdrawn, and the class
  ledger of its class. The other threads of the chain are blocked in their
  calls and in no run queue.

The [IPC](../../ipc-waits/ipc/contract.md#check-and-execute) component
counts these items with the settlement of the call.

## Work bounds

- `Ledger::new` makes five conversions, one sum and four checks, and
  writes the ledger once, at boot.
- `admit` and `release` resolve two thread references, bring one record up
  to date and write two items. `admit` makes, for each of the three
  classes, one check of the form of its amount, one comparison with the
  creator's holding and one subtraction; `release` checks the source of
  the child and makes one addition for each class. For the root, `admit`
  resolves one reference, reads the root flag and writes two items.
- `charge` resolves its thread and its `owner`, brings one record and one
  class ledger up to date at `since` and charges each with the closed form,
  and writes at most three items.
- `replenish` resolves its thread, brings one record and one class ledger
  up to date, and writes at most two items; `available` makes the same
  steps and writes nothing.
- `lend` resolves two thread references and the owner of the lender's
  source, and writes one item; `withdraw` resolves one reference and
  writes at most one item.
- `cpu_time` reads one record.
- Each bringing up to date is one 64-bit division, one multiplication and
  one subtraction; each closed-form charge is a fixed number of 64-bit
  operations ([Replenishment](#replenishment)). Each write entry also
  stages its items, each a search of at most `WRITE_SET_CAPACITY` keys of
  the buffer by `stage` of the objects component. No entry has a loop of
  its own: none iterates over periods, records, classes beyond three or
  loans.
- The component has no long operation: every entry runs to its end, and no
  progress is stored between two calls. The withdrawal of a chain is at
  most `MAX_LOAN_DEPTH` calls of `withdraw` by the IPC component in one
  transition.
- The constant is `MAX_LOAN_DEPTH` = 8, the bound of the prototype's
  synchronous budgets, which the frozen vectors test.

## Determinism

- **Time.** Every entry takes its times as arguments: `now`, and `since`
  for `charge`, which the scheduler recorded when it started or last
  charged the dispatch. The time of each transition is the entry
  [ND-01](../../../security.md#nd-01) of the register of
  [permitted nondeterminism](../../../security.md#permitted-nondeterminism);
  for each value of it, the rules of this page fix the result.
- **Arithmetic.** Charges, replenishments, admissions and releases are
  fixed arithmetic on the fields of the records and class ledgers and on
  the arguments; the conversion of the platform parameters rounds down,
  and up for the margin.
- **Boundaries.** A stop exactly at a boundary charges the old period and
  then replenishes; a charge across boundaries charges the old period's
  part before the first replenishment, by the closed form.
- **Context.** The record charged is the owner of the context that the
  dispatch had at its start, which `available` gives from the loans of the
  IPC component; the class charged is the owner's.
- **Effective class.** The effective class of a borrower is the rule of
  [Lending](#lending), from its own class, its ceiling and its lender's
  effective class.
- **Admission.** The class, the amount of each class and the ceiling of a
  thread are its creator's arguments; the holdings that move are fixed by
  them.
- **Requests.** The dispatches of one CPU stop one at a time, and requests
  that change the same records take effect in the order in which they
  enter the kernel, as the
  [internal choices](../../../security.md#internal-choices) state. With
  more than one CPU, the order in which CPUs take the tokens of the
  lending fields and the pending ticks of the same records is the
  multicore interleaving that [ND-03](../../../security.md#nd-03) allows;
  for each such order, the rules of this page fix the result.

The component leaves no other choice open, and its
[specification](specification.md) leaves none either.

## State fields

| Field | Class | Lock or owner | Linearization point | Publication |
| --- | --- | --- | --- | --- |
| The epoch, the period, the caps and the margin of the ledger of each CPU | Per-CPU, read-only after boot | Its CPU, which `Ledger::new` builds the ledger for before any entry from EL0 | The return of `Ledger::new` | `none`: its single owner never changes |
| The `spent` and `stamp` of each class ledger, and the unallocated holdings with the root flag, of the ledger of each CPU | Per-CPU | Its CPU, with its interrupts masked, which the adapter lends the ledger to by `&mut` for one entry | The write-back of the write set that changes them | `none`: its single owner never changes |
| The `class`, `ceiling`, `holdings`, `spent`, `stamp` and `cpu` of the budget record of each thread, in the record table of the ledger by its thread slot | Per-CPU, with the ledger of the CPU that the record belongs to | That CPU, with its interrupts masked; a charge from another CPU goes to `pending` instead | The write-back of the write set that changes them | `none` while the record belongs to one CPU; the move of a record to the ledger of another CPU is a handover that the cross-CPU budgets of the multicore domain define |
| The `source` and `effective` of the budget record of each thread | Shared | The token of the thread slot of the borrower, which `lend`, `withdraw`, `charge`, `available` and `release` hold; with one CPU, the executing CPU | The release of the token after the write-back of the `lend` or `withdraw` that changes them | Under the token, by the release of the lock that provides it once CPUs share it |
| The `pending` of the budget record of each thread | Shared | The token of the thread slot of the owner, which a charge from another CPU and the write entries of this page on the owner's CPU hold; with one CPU it stays 0 | The release of the token after the write-back of the charge that adds to it, or of the entry that adds it to `spent` and clears it | Under the token |

The thread slots by which the record tables hold the records are slots of
the objects component, whose state, generation and owner the
[objects contract](../../objects-capabilities/objects/contract.md#state-fields)
classifies. The run queues of each CPU, per-CPU like the ledger, and the
current thread with the start, the deadline and the context of its
dispatch are fields of the
[scheduler](../scheduler/contract.md#state-fields); the reply records and
endpoint bindings of the [IPC](../../ipc-waits/ipc/contract.md#state-fields)
component and the wait records of the
[waits](../../ipc-waits/waits/contract.md#state-fields) component tie the
threads of a chain of loans. No lock order is stated here.

## Testing obligations

- The host tests of the module `ledger` replay every vector of
  [Legacy test vectors](#legacy-test-vectors) whose entry is on this page,
  with its expected output, and write their results for the comparison
  with the specification
  ([host results](../../../formal-verification.md#host-results)); the parts
  of a vector whose entry belongs to the scheduler or the IPC component are
  driven through the entries of this page in the order that the row gives.
- Time and parameters: every test passes its times and its platform
  parameters, among them a frequency of 1,000,000 Hz, at which a
  microsecond is a tick, and the frequencies of the counters of QEMU virt
  and of the Pi 5; no test reads a counter, depends on the speed of the
  host or uses a fixed instruction count
  ([testing](../../../conventions/testing.md#determinism-and-time)).
- Boot checks: a frequency of 0; a parameter whose ticks are
  $2^{64} - 1$ and one whose ticks are $2^{64}$; periods of 1 tick and of
  $2^{62} - 1$ ticks accepted and of 0 and $2^{62}$ ticks refused; caps and
  a margin that add up to the period accepted and to one tick more refused;
  a margin that rounds up and caps that round down at a frequency that
  does not divide $10^6$. For each pair of consecutive checks whose errors
  differ, parameters that break both give the error of the earlier. Checks
  1 and 2 cannot fail together, since at the frequency 0 every parameter
  converts to 0 ticks; for that pair, the frequency 0 with a parameter
  whose ticks overflow at another frequency gives `InvalidConfiguration`.
- Closed form: a property test with fixed seeds compares `charge` with an
  independent model that charges one tick at a time, for periods from 1 to
  1,000, budgets from 0 to the period, `spent` from 0 to three periods and
  intervals that start in any period and cross up to five boundaries, for
  a record and for a class ledger.
- Terminations: replenishments across $0$, $1$ and $10^{12}$ boundaries
  make the same number of steps; a record with debt $d$ and budget $b$
  that is not charged has, at each boundary, a smaller debt or 0, and 0
  after $\lceil d / b \rceil$ boundaries, for $d$ from 1 to $5b$; a record
  with budget 0 is never replenished.
- Carving by class: for a creator of each class that holds at least 1
  tick of its class and of each class below it, and for a thread of each
  class not above the creator's, an admission whose amount of the thread's
  class and of each class below it equals the creator's holding of that
  class, with 0 for each class above, is ok, and one with one tick more of
  one of those classes is `AdmissionRejected`; an amount above 0 for a
  class above the class of the thread is `InvalidConfiguration`, also when
  it exceeds the creator's holding, and so is a budget of 0 with a stale
  reference of the creator; the creator's budget falls by the budget of
  the thread when the thread is of its own class and stays as it was
  otherwise; a thread that has received a holding of a lower class admits
  a thread of that class from it; and the release returns every holding of
  each class to the creator.
- `check_amounts` and `check_holdings` give for each case of the carving by
  class what `admit` gives for a new thread, and change nothing.
- Conservation: a property test admits and releases threads in a tree of
  processes of every class, among them creators that give their whole own
  budget away and creators that give holdings of lower classes to threads
  that admit from them in turn, and checks after every write-back that the
  holdings of each class and its unallocated holding add up to its cap and
  that no record holds anything of a class above its own.
- The root: a second admission of the root is `AdmissionRejected`, also
  with every cap 0.
- The current dispatch: an admission and a release by a thread that runs
  on its own context, within a dispatch that has crossed a boundary by a
  late stop, composed after `requeue` as
  [Admission and release](#admission-and-release) states, after which the
  `spent` of the record equals that of the tick model with the budget from
  before the change up to it and the new budget after it.
- Loans: chains of every depth from 1 to 8 and a ninth loan refused; the
  withdrawal of the receiver of a call in the middle of a chain, which
  leaves the upstream loans; the effective class for each of the 27
  combinations of own class, ceiling and lender's effective class; and
  intervals on a borrowed context, which change the `spent` of the owner
  and of the owner's class only; and a loan and a withdrawal during a
  dispatch, after which the interval up to the change stays charged to the
  owner of the context that the dispatch had.
- For each error of [Errors](#errors), a call that gives it leaves every
  record, class ledger and holding as before, compared field by field.
- Write sets: for each fault-injection point, an operation that fails there
  leaves the records and ledgers as before; the largest write set of each
  entry is reached and stays within the item counts of
  [Check and execute](#check-and-execute).
- QEMU tests: the boot of QEMU virt with its platform parameters passes
  `Ledger::new`, and a thread that spins from EL0 is charged by the
  scheduler's preemption, through the dispatch of the core, in the case
  `budget-schedule` of the QEMU boot suite.
- The tests take their expected values from this page, from the vectors and
  from independent models, never from an earlier run of the code under test
  ([testing](../../../conventions/testing.md#independent-evidence)).

## Open obligations

The module `ledger` has no `unsafe` code, no assembly and no MMIO, and its
entries are those that the [specification](specification.md) of the
component covers. The target `budget-ledger` of its [proof path](proof.md)
proves them and lists the functions that it proves and reaches, so no row
covers them. The target
[`ipc`](../../ipc-waits/ipc/proof.md#cluster-and-budget) proves and lists
those that its entries reach and no root of this one does, so no row covers
these either: `charge_if` and `check_loan_depth`, with the functions of
`charging.rs` and `lending.rs` that only they reach, `Ledger::commit`,
with the functions `commit` and `write_back` of `copies.rs`, by the
write-back that `ipc::receive` makes itself, and `Ledger::discard`, with the
functions `discard` and `forget` of `copies.rs`, by the discard of
`IpcCopies::finish`. `ledger::check_root_flag`, `ledger::check_amounts` and
`ledger::check_holdings`, which no entry of this page reaches, have rows that
the composition carries; that of `admission.rs` is for the functions that the
last two call, `check_amounts` and `check_holdings`, alone. An entry
that a later contract adds to the ledger beyond the entries of this
page is an open obligation of the contract that adds it, carried by the
proof of object lifetimes, waits and sequential composition, by release 0.2.
The entries receive the ledger of the executing CPU from an adapter of the
architecture crate
([rule 8](../../../conventions/provable-subset.md#8-no-interior-mutability));
finding the per-CPU record and masking interrupts is the row of the
[objects contract](../../objects-capabilities/objects/contract.md#open-obligations)
for that record, and the lending of the ledger is the row below.

| Obligation | Kind | Verified state | Carrier | Stage |
| --- | --- | --- | --- | --- |
| `kernel/src/ledger.rs#check_root_flag` | `code` | - | The proof of object lifetimes, waits and sequential composition | `0.2` |
| `kernel/src/ledger.rs#check_amounts` | `code` | - | The proof of object lifetimes, waits and sequential composition | `0.2` |
| `kernel/src/ledger.rs#check_holdings` | `code` | - | The proof of object lifetimes, waits and sequential composition | `0.2` |
| `kernel/src/ledger/admission.rs` | `code` | Reads (the functions `check_amounts` and `check_holdings` alone: the target `budget-ledger` proves the others) | The proof of object lifetimes, waits and sequential composition | `0.2` |
| `kernel/arch/src/percpu.rs#Cpu::ledger_mut` | `code` | - | The proof of the SMP primitives and of the concurrency backend | `0.2` |

## Legacy test vectors

The vectors are host tests of the prototype tree at
`prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e`, 45 in all. Their
expected outputs are those that the test bodies assert, written in the
rules of this page. The block names the vector file and replay module.

```vectors
vectors = "verification/vectors/scheduling/budget-ledger.vectors"
replay = "Krepi.SpecTests.BudgetLedger.Replay"
```

| File | Vectors |
| --- | ---: |
| `src/scheduler/budget/credit.rs` | 2 |
| `src/scheduler/budget/scopes/tests/accounting.rs` | 8 |
| `src/scheduler/budget/scopes/tests/lifecycle.rs` | 3 |
| `src/scheduler/budget/tests.rs` | 3 |
| `src/scheduler/budget/tests/accounting.rs` | 9 |
| `src/scheduler/budget/tests/failures.rs` | 2 |
| `src/scheduler/budget/tests/lifecycle.rs` | 2 |
| `src/scheduler/budget/tests/loan_scopes.rs` | 2 |
| `src/scheduler/budget/tests/loans.rs` | 11 |
| `src/scheduler/budget/tests/waits.rs` | 3 |

- `src/scheduler` holds 114 tests. The 45 above assert chiefly charges,
  replenishment, debt, loans and their withdrawal, and are frozen here; the
  other 69, which assert chiefly selection, time slices, preemption,
  blocking and readiness, classes and admission, and removal, are vectors
  of the [scheduler contract](../scheduler/contract.md#legacy-test-vectors):
  2 of `budget/scopes/tests.rs`, 8 of `budget/scopes/tests/admission.rs`,
  4 of `budget/scopes/tests/lifecycle.rs`, 5 of `budget/tests.rs`, 8 of
  `budget/tests/failures.rs`, 6 of `budget/tests/lifecycle.rs`, 6 of
  `budget/tests/waits.rs`, and the 14, 11 and 5 of `tests.rs`,
  `tests/failures.rs` and `tests/waits.rs`.
- The id of a vector is the path of its file below `src/`, without every
  path component `tests` and the suffix `.rs`, with `/` and `_` written as
  `-`, followed by the position of its test among all the tests of that
  file, counted from 1. The positions that this page skips are the vectors
  of the scheduler contract.

A vector of this page is one test function. The vector file holds one
line for each case of it through an entry of this page, with the id
`<vector>.<n>`, `n` counting those cases from 1 in the order of the test; a
case that its row marks not applicable has no line, and a vector whose
Entry column names no entry of this page has none.

**Notation.** Times, amounts and counts are decimal ticks and counts. A
ledger is written `period=<P> caps=<c>/<i>/<b> margin=<M> epoch=<E>`, with
the caps of control, interactive and background, as `Ledger::new` gives it
for parameters in microseconds at a frequency of 1,000,000 Hz. A process and
its thread have one name. "X admits T in class k with b" is
`admit(X, T, k, amounts, k, now)` with the amount b of class k and 0 of
every other class, and with the ceiling the class itself unless the row
gives another. An admission whose class neither the row nor a fixture
names is in the class of X, and, when X is R, in the class of the
admission of R before it in the row. R is the root's thread, admitted at
the epoch by the admission of the root of this page alone, which holds
every cap and which no vector makes ready, and its holdings fall by what
it admits. "T runs from s to t" is a dispatch of T that the scheduler
starts at s and stops at t, which `charge(T, O, s, t)` accounts, with O
the owner of the context that `available` gives for T at s; a deadline,
where the row gives one, is that of the scheduler's selection, from
`available`. "Nothing is selectable at t" is the scheduler's selection at
t finding no ready thread whose dispatch credit is above 0. A record is
written by its remaining credit and its debt, `remaining` and `debt`, as
brought up to date at the time of the row, and `cpu` for its CPU time; a
class by those of its class ledger. "A loan A to B" is `lend(A, B)`,
which the IPC component makes when it delivers the call of A to B; "a
withdrawal of B" is `withdraw(B)`. Blocking, waking and sleeping are the
waits component's and the scheduler's, and change no record. The output
of a call is `ok`, followed by its fields, or `err=<error>`.

**Fixtures.**

- `budget/tests.rs`, `budget/tests/` and `budget/scopes/tests/`:
  `period=100 caps=20/50/20 margin=10 epoch=0`, with the time slice of the
  scheduler 10. The prototype's sum of caps had to be below the period,
  and its 10 ticks of slack are the margin.
- `budget/tests/loans.rs` also starts from its `blocked_caller`: R admits A
  in control with 20; A runs from 0 to 2 and calls; R admits B and C in
  background with 10 each, with the ceiling control. A row that admits D
  admits it in interactive with 50.
- `budget/credit.rs` tests the arithmetic of a record alone, with the
  epoch 0.

**Vectors of a property.** `scheduler-budget-credit-1` and
`scheduler-budget-credit-2` assert a property over a generated family of
inputs; their rows state the property and the generation rule.

**Behaviour changes.** These rules differ from the prototype:

- An admission carves a thread's budget, and its holdings of the classes
  below its own, from its creator's holdings of the same classes, and the
  reap returns them; a charge changes the record of the context and its
  class only. A creator may admit a thread of a class below its own, where
  the prototype's child scopes took the class of their parent. The
  prototype's CPU scopes, with their roots, delegation, scoped admission,
  receipts, generations, the charge of every ancestor and the refusal to
  release a scope with spending (`OutstandingBudget`, `DuplicateOwner`,
  `StaleScope`), do not apply; where a vector asserts the spending of a
  scope, its row gives that of the record or of the class.
- A process has one thread, so the prototype's replacement threads within
  one process or scope do not apply; a thread admitted after a reap is the
  thread of a new process, with a record of its own.
- The time is an argument that does not decrease within a boot and stays
  below $2^{63}$: the prototype's refusals of a time before the last
  (`ClockWentBackwards`) and its overflows at times near $2^{64}$ do not
  apply.
- A record keeps its `spent`, `stamp` and CPU time, and a class ledger its
  `spent` and `stamp`: the prototype's counts of replenishments, of late
  stops and of charged ticks are not kept, and where a vector asserts one,
  its row gives the credit or the number of boundaries that it stands for;
  its counts of dispatches, preemptions, yields, sleeps, waits and wake-ups
  are not on this page; the overflow of any count does not apply.
- A loan has no identity: the prototype's loan identities with their
  registry, their staleness (`StaleLoan`), duplicates (`Duplicate`) and form
  (`InvalidConfiguration`) do not apply, and a withdrawal without a source
  is `none`.
- No loan closes a cycle, since the IPC component refuses a call to oneself
  and a cycle of calls: the prototype's `LoanCycle` does not apply.
- Every record has the ceiling that its creator gives at its admission:
  the prototype's services without a ceiling, which could not borrow
  (`PermissionDenied`), and its later change of a ceiling do not apply.
- A dispatch is charged to the context that it had at its start, and a
  change of a loan during a dispatch is followed by `requeue` of the
  scheduler, which charges the dispatch up to that time: the prototype's
  refusals to change a loan during an unsettled dispatch (`Busy`) do not
  apply.
- A lender blocks in its call until the IPC component has withdrawn its
  loans, so the prototype's refusals to wake, kill, remove or lend again
  from a lender while its loan is out are rules of that composition, not
  of this page; this page refuses the release of a borrower and a second
  lender of one borrower.
- The ready, running, sleeping and waiting states and the next wake-up are
  the scheduler's; the rows give them where the test asserts them, and the
  ledger gives the end of the period for the next replenishment.
- The caps and the margin may add up to the period, where the prototype
  required the caps to be below it.
- References carry no rights: the prototype's observation-only handles of
  a budget source and its lenders with restricted rights do not apply.

### `src/scheduler/budget/credit.rs`

`src/scheduler/budget/credit.rs`, 2 vectors, on the arithmetic of a
record.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-credit-1` | 143 | `active_accounting_matches_independent_tick_oracle` | Property. For each period $P$ of 3, 7, 17 and 100, budget $b$ of 1, $\lfloor P/2 \rfloor$ and $P - 1$, `spent` $s$ of 0, $\lfloor b/2 \rfloor$, $b$, $b + 7$ and $3P$ up to date in period 0, `since` of 0, 1, $\lfloor P/2 \rfloor$ and $P - 1$, and each `now` from `since` to `since` $+ 5P - 1$: the `spent` after `charge` from `since` to `now` equals that of the tick model, which starts from the credit $b - s$, takes 1 for each tick from `since` to `now` and, at each boundary, sets the credit to the smaller of the credit plus $b$ and $b$ | `charge` |
| `scheduler-budget-credit-2` | 162 | `idle_refill_matches_repeated_capped_credit_without_banking` | Property. For each budget $b$ of 0, 1, 7 and 23, `spent` $s$ of 0, 1, 17 and 1000, and $k$ from 0 to 29 boundaries: the `spent` that `replenish` gives after $k$ boundaries equals that of $k$ applications of the rule that sets the credit $b - s$ to the smaller of the credit plus $b$ and $b$; with $b$ = 0 it never changes. The prototype's two cases with `spent`, budget and boundaries of $2^{64} - 1$ lie outside the premises of time and the bounds of a record, and have no line | `replenish` |

### `src/scheduler/budget/scopes/tests/accounting.rs`

`src/scheduler/budget/scopes/tests/accounting.rs`, 8 vectors; their
scopes are records and classes here.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-scopes-accounting-1` | 19 | `a_cross_period_stop_matches_independent_credit_at_every_ancestor` | For each $t$ of 0, 9, 10, 99, 100, 101, 267 and 999, on a fresh ledger: R admits T in interactive with 10; T runs from 0, with the deadline 10, to $t$. T then has `remaining` and `debt` 10 and 0, 1 and 0, 0 and 0, 0 and 89, 0 and 80, 0 and 81, 0 and 237, 0 and 899, the tick model with the limit 10, and the interactive class 50 and 0, 41 and 0, 40 and 0, 0 and 49, 0 and 0, 0 and 1, 0 and 117, 0 and 499, the tick model with the limit 50; T's `cpu` is $t$. The prototype's three ancestor scopes of 40, 30 and 20 above T do not apply: a charge reaches the record and its class only | `admit`, `charge`; the scheduler, for the deadline |
| `scheduler-budget-scopes-accounting-2` | 45 | `sibling_service_charges_the_shared_ancestor_once_per_elapsed_interval` | R admits A in interactive with 30 and D with 20; A admits B with 20 and B admits C with 10, so that A, B and C have the budget 10 each and D 20. A, B, C, D and D run, in this order, for 10 ticks each from 0, 10, 20, 30 and 40: A, B and C have `spent` 10 and D 20, each with `remaining` 0, and the interactive class `remaining` 0 and `debt` 0; nothing is selectable at 50, and the end of the period is 100. The prototype's ancestor totals of 30, 20 and 10 do not apply: no ancestor is charged | `admit`, `charge`, `available` |
| `scheduler-budget-scopes-accounting-3` | 73 | `sleep_wait_and_yield_cannot_refill_parent_credit` | For a yield, a sleep until 3 and a block that ends at 3 in turn: R admits T in control with 20; T runs from 0 to 3: `remaining` 17; T runs from 3, with the deadline 13, to 20: its dispatch credit is 0 and nothing is selectable at 20 | `admit`, `charge`, `available` |
| `scheduler-budget-scopes-accounting-4` | 95 | `parent_debt_throttles_replacement_threads_without_harming_other_roots` | R admits O in interactive with 20 and Q with 30; O runs from 0 to 45 and exits: O has `debt` 25 and the interactive class `remaining` 5. At the reap of O, `release` returns its 20 to R; the class keeps its spending of 45. Q, of the other root, runs from 45 to 50 with the dispatch credit 5 that the class leaves it, and is selected again at 100, where the class has `remaining` 50. The prototype's replacement thread in the scope of O, which the debt of 25 of that scope throttles until 200, does not apply: a process has one thread, the debt of O leaves with its record, and a process that R admits in its place has a record of its own, which only the class ledger limits | `admit`, `charge`, `release`, `available` |
| `scheduler-budget-scopes-accounting-5` | 124 | `ancestor_credit_clamps_a_fresh_threads_timer_deadline` | R admits P in control with 20; P runs from 0 to 17 and exits; at its reap `release` returns 20 to R, and R admits Q in control with 20: Q has `remaining` 20 and the dispatch credit 3, which the control class's `remaining` 3 bounds, and runs from 17 with the deadline 20. The prototype's ancestor scope is the class ledger here | `admit`, `charge`, `release`, `available`; the scheduler, for the deadline |
| `scheduler-budget-scopes-accounting-6` | 140 | `scope_overflow_cannot_partially_charge_other_scopes_or_advance_time` | Not applicable: the test sets the spending of a scope to $2^{64} - 1$; there is no scope, and the `spent` of a record and of a class stays below $2^{63}$, so a charge does not overflow | None |
| `scheduler-budget-scopes-accounting-7` | 160 | `huge_idle_gaps_repay_empty_scope_debt_without_banking_credit` | R admits P in control with 20; P runs from 0 to 250 and faults: the control class has `debt` 190. P's reap releases its record at once, where the prototype refused the release of its scope with `OutstandingBudget`. At $10^{12}$ nothing is selectable, and the control class has `remaining` 20 and `debt` 0, brought up to date across $10^{10} - 2$ boundaries in one step, and no credit beyond its cap | `admit`, `charge`, `release`, `replenish` |
| `scheduler-budget-scopes-accounting-8` | 179 | `clock_and_period_overflow_failures_preserve_scope_ledgers` | Not applicable: a time before the last, the prototype's `ClockWentBackwards`, and a time of $2^{64} - 1$, its `Overflow`, lie outside the premises of time, which no entry checks | None |

### `src/scheduler/budget/scopes/tests/lifecycle.rs`

`src/scheduler/budget/scopes/tests/lifecycle.rs`, 3 vectors; its tests at
positions 2, 4, 5 and 6 are vectors of the scheduler contract.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-scopes-lifecycle-1` | 4 | `removing_a_thread_preserves_its_scope_spending_and_reservation_root` | R admits P in control with 20; P runs from 0 to 20 and exits; at its reap `release` returns 20 to R at once, where the prototype kept the reservation of 20 of the scope in the class and refused the release of the scope with `OutstandingBudget`. R admits Q in control with 20: Q has `remaining` 20 and the dispatch credit 0, since the control class has `remaining` 0, and nothing is selectable at 20 | `admit`, `charge`, `release`, `available` |
| `scheduler-budget-scopes-lifecycle-3` | 46 | `partial_period_spending_prevents_scope_recreation_before_replenishment` | R admits P in control with 20, and P admits Q with 10, so that P and Q have the budget 10 each; Q runs from 0 to 3 and exits: Q has `debt` 0. At its reap `release` returns 10 to P, whose budget is 20 again; the control class keeps `remaining` 17 until 100, where it has 20. P admits a new process S with 10: S has `remaining` 10. The prototype's refusals to release and re-create a scope with spending in its period, `OutstandingBudget`, `DuplicateOwner` and `StaleScope`, do not apply: the spending stays in the class ledger | `admit`, `charge`, `release`, `replenish` |
| `scheduler-budget-scopes-lifecycle-7` | 161 | `maximum_tree_depth_has_bounded_charging_and_cleanup` | R admits N0 in control with 20, and each of N0 to N4 admits the next of N1 to N5 with 20, so that N0 to N4 have the budget 0 and N5 has 20; N5 runs from 0 to 10 and exits: N5 has `remaining` 10 and the control class `remaining` 10, one record and one class charged where the prototype charged six scopes; N0 to N4, with the budget 0, are not replenished and have the dispatch credit 0, and nothing is selectable at 100. The reaps then release N5, N4, N3, N2, N1 and N0 in this order, each returning 20 to its owner, and R holds 20 of control again | `admit`, `charge`, `release`, `available` |

### `src/scheduler/budget/tests.rs`

`src/scheduler/budget/tests.rs`, 3 vectors; its tests at positions 1, 2,
3, 5 and 7 are vectors of the scheduler contract.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-4` | 125 | `a_high_class_cannot_borrow_unused_lower_class_capacity` | R admits T in control with 20; T runs from 0 to 10 and from 10 to 20: nothing is selectable at 20, while the interactive class has `remaining` 50 and the background class 20, which no thread of control uses; the end of the period is 100 | `admit`, `charge`, `available` |
| `scheduler-budget-6` | 155 | `no_positive_credit_accumulates_after_many_idle_periods` | R admits T in control with 20; T runs from 0 to 3; selected at $10^{12}$, T has `remaining` 20 and the control class 20, brought up to date across $10^{10}$ boundaries in one step. The prototype's count of 10,000,000,000 replenishments is that number of boundaries, which `replenish` computes and does not count | `admit`, `charge`, `replenish`, `available` |
| `scheduler-budget-8` | 182 | `epoch_offsets_align_replenishment_to_one_shared_period` | The ledger `period=100 caps=20/50/20 margin=10 epoch=37`. R admits A in control with 20, and A runs from 40 to 60; R admits B in background with 20, and B runs from 135 to 137: the current period starts at 137, A and B each have `remaining` 20, and A is selected at 137 | `Ledger::new`, `admit`, `charge`, `available`; the scheduler, for the selection |

### `src/scheduler/budget/tests/accounting.rs`

`src/scheduler/budget/tests/accounting.rs`, 9 vectors. In each, R admits T
in control with 20 unless the row says otherwise.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-accounting-1` | 4 | `same_period_overrun_is_charged_and_repaid_before_full_credit_returns` | T runs from 0 to 27: the charge is the 27 ticks, all of them, and T has `debt` 7 and the control class `debt` 7; nothing is selectable at 27; at 100 T runs with the deadline 110 and `remaining` 13; it stops at 110 and runs from 110 with the deadline 113. The prototype's count of one late stop is not kept | `admit`, `charge`, `available`; the scheduler, for the deadlines |
| `scheduler-budget-accounting-2` | 27 | `stop_across_many_boundaries_matches_explicit_split_charges` | T runs from 0 to 10, and from 90 to 250: T has `remaining` 0, `debt` 110 and `cpu` 170, and the control class `debt` 110; the end of the period is 300; at 700 nothing is selectable and T has `debt` 10; at 800 T runs with the deadline 810, `debt` 0 and `remaining` 10. The prototype's count of 2 replenishments is the two boundaries 100 and 200 of the charge | `admit`, `charge`, `replenish`, `available` |
| `scheduler-budget-accounting-3` | 51 | `first_boundary_does_not_forget_service_in_the_final_period` | T runs from 90 to 110: T has `remaining` 10 and `cpu` 20, and the control class `remaining` 10 | `admit`, `charge` |
| `scheduler-budget-accounting-4` | 63 | `exact_boundary_replenishes_after_charging_the_old_period` | T runs from 90 to 100: T has `remaining` 20 and `cpu` 10, and the end of the period is 200 | `admit`, `charge`, `available` |
| `scheduler-budget-accounting-5` | 75 | `short_yields_and_immediate_sleeps_never_refresh_credit` | For a yield and for a sleep until 0 in turn: T runs from $n$ to $n + 1$ for each $n$ from 0 to 19, and after each has `remaining` $19 - n$; nothing is selectable at 20, T has `cpu` 20, and the end of the period is 100. The prototype's count of no wake-up is the waits component's: a sleep whose time has come does not block | `admit`, `charge`, `available` |
| `scheduler-budget-accounting-6` | 93 | `sleeping_preserves_spending_and_period_debt_before_waking` | T runs from 0 to 45 and sleeps until 150: `debt` 25; at 150 nothing is selectable and T has `debt` 5, and the end of the period is 200; at 200 T runs with the deadline 210 and `remaining` 15. The prototype's count of one wake-up is the waits component's | `admit`, `charge`, `replenish`, `available` |
| `scheduler-budget-accounting-7` | 109 | `every_stop_reason_charges_even_when_before_the_timer_deadline` | For a yield, a sleep until 50, an exit with the code 7, a fault and a kill in turn: T runs from 0 to 3: the charge is 3 ticks, and T has `remaining` 17 and `cpu` 3 and the control class `remaining` 17 | `admit`, `charge` |
| `scheduler-budget-accounting-8` | 129 | `another_thread_and_class_refill_as_idle_while_active_thread_carries_debt` | R admits A and B in interactive with 25 each and C in background with 20; A runs from 0 to 5, B from 5 to 15 and C from 15 to 20, each then sleeping; A runs from 90 to 250: A has `debt` 100, B `remaining` 25, C `remaining` 20, the background class `remaining` 20 and the interactive class `debt` 50 | `admit`, `charge`, `available` |
| `scheduler-budget-accounting-9` | 151 | `trillion_period_active_gap_is_accounted_without_period_iteration` | T runs from 0 to $10^{14}$: T has `cpu` 100,000,000,000,000 and `debt` 79,999,999,999,980, in one step across $10^{12}$ boundaries; nothing is selectable at $10^{14}$. The prototype's count of $10^{12}$ replenishments is that number of boundaries | `admit`, `charge`, `available` |

### `src/scheduler/budget/tests/failures.rs`

`src/scheduler/budget/tests/failures.rs`, 2 vectors; its tests at
positions 1 to 6, 9 and 10 are vectors of the scheduler contract.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-failures-7` | 147 | `unrepresentable_period_boundary_does_not_refill_wake_or_advance_time` | Not applicable: the selection at $2^{64} - 2$, the prototype's `Overflow`, lies outside the premise that a time stays below $2^{63}$, under which the end of every period is representable | None |
| `scheduler-budget-failures-8` | 159 | `stop_overflow_preserves_every_ledger_and_running_context` | Not applicable: the test sets a count to $2^{64} - 1$; the `spent` and `cpu` of a record and the `spent` of a class stay below $2^{63}$, and the prototype's counts of preemptions, late stops and replenishments are not kept | None |

### `src/scheduler/budget/tests/lifecycle.rs`

`src/scheduler/budget/tests/lifecycle.rs`, 2 vectors; its tests at
positions 1, 2 and 5 to 8 are vectors of the scheduler contract.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-lifecycle-3` | 39 | `termination_and_removal_preserve_class_spending_for_new_threads` | R admits A in control with 20, after which R holds 0 of control; A runs from 0 to 12 and exits; at its reap `cpu_time(A)` is 12 and `release` returns 20 to R, and the control class has `remaining` 8. R admits B with 20: `remaining` 20 and the dispatch credit 8; B runs from 12 with the deadline 20, and is killed at 20; after its reap R admits C with 20: nothing is selectable at 20, and the end of the period is 100. The prototype's class reservations of 20 and 0 are R's holdings of 0 and 20 of control, and its one throttled thread is C, ready with the dispatch credit 0 | `admit`, `charge`, `cpu_time`, `release`, `available` |
| `scheduler-budget-lifecycle-4` | 62 | `removed_thread_debt_remains_in_class_ledger_until_repaid` | R admits A in control with 20; A runs from 0 to 45 and faults; at its reap `release` returns 20 to R, and the control class keeps `debt` 25. R admits B with 20: at 100 nothing is selectable, B has `remaining` 20 and the dispatch credit 0, and the class `debt` 5; at 200 B runs with the deadline 210 and the dispatch credit 15 | `admit`, `charge`, `release`, `available` |

### `src/scheduler/budget/tests/loan_scopes.rs`

`src/scheduler/budget/tests/loan_scopes.rs`, 2 vectors.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-loan-scopes-1` | 5 | `borrowed_execution_debits_caller_ancestors_and_retains_debt_after_recreation` | R admits P in interactive with 40 and S in background with 20, with the ceiling control; P admits C with 20, so that P and C have the budget 20 each. C runs from 0 to 1 and calls S: a loan C to S; S runs from 1 to 65: C has `debt` 45 and `cpu` 1, S has `remaining` 20 and `cpu` 64, the interactive class has `debt` 15, and P, an ancestor, is not charged. After the withdrawal of S and the kill and reap of C, `release` returns 20 to P and C's debt leaves with its record, while the interactive class keeps `debt` 15; a loan from C is then `err=StaleReference`, the prototype's `UnknownThread`. The prototype's ancestor debt of 25, its observation-only handle of the budget source and its replacement thread of C do not apply: no ancestor is charged, references carry no rights, and a process has one thread | `admit`, `lend`, `charge`, `withdraw`, `release` |
| `scheduler-budget-loan-scopes-2` | 49 | `charged_counter_overflow_rolls_back_all_borrowed_ledgers` | Not applicable: the test sets the prototype's count of charged ticks, which no record keeps, to $2^{64} - 1$; the `spent` of a record stays below $2^{63}$ | None |

### `src/scheduler/budget/tests/loans.rs`

`src/scheduler/budget/tests/loans.rs`, 11 vectors, each from the fixture
`blocked_caller` unless the row says otherwise.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-loans-1` | 23 | `one_context_bills_caller_and_keeps_service_credit_separate` | R admits D. A loan A to B: B's effective class is control, and B, not D, is selected at 2; B runs from 2 to 9: A has `remaining` 11 and `cpu` 2, B `cpu` 7 and `remaining` 10, the control class `remaining` 11 and the background class 20. The withdrawal of B is `ok withdrawn`: B's effective class is background and its dispatch credit 10; A is made ready with `remaining` 11. The prototype's dispatch credit of 0 of A while its context is lent is A's blocking in its call, outside this page | `admit`, `lend`, `charge`, `withdraw`, `available`; the scheduler, for the selection |
| `scheduler-budget-loans-2` | 46 | `nested_priority_is_clipped_at_each_hop_but_charges_original_class` | R admits B with the ceiling interactive instead of control, the prototype's later change of the ceiling. A loan A to B: B's effective class is interactive; B runs from 2 to 5 and calls C: a loan B to C gives C the source A at depth 2 and the effective class interactive; C runs from 5 to 12: the control class has `remaining` 8, the interactive class 50 and the background class 20. The withdrawal of C leaves C without a source and B with the source A at depth 1; the withdrawal of B leaves B without a source | `admit`, `lend`, `charge`, `withdraw` |
| `scheduler-budget-loans-3` | 81 | `withdrawal_of_outer_call_detaches_downstream_without_automatic_relending` | A loan A to B; B runs from 2 to 3 and calls C: a loan B to C. A's call ends: the IPC component withdraws B and C, two withdrawals, each `ok withdrawn`; B stays blocked in its call to C, and C's effective class is background. A further withdrawal of C is `ok none`, where the prototype refused the identity of the old loan with `StaleLoan`; A is made ready with `remaining` 17 | `lend`, `charge`, `withdraw` |
| `scheduler-budget-loans-4` | 98 | `exhausted_loan_cannot_fall_back_to_own_credit_or_duplicate_refill` | The prototype first ends C, which plays no part here. A loan A to B; B runs from 2 to 20: B has `remaining` 10 and the dispatch credit 0; nothing is selectable at 20, and the end of the period is 100; at 100 B is selected, with A's `remaining` 20 after one boundary; B stops at 103; after the withdrawal of B, A has `remaining` 17, one boundary applied once | `lend`, `charge`, `available`, `withdraw` |
| `scheduler-budget-loans-5` | 119 | `late_stop_keeps_all_cross_period_debt_on_original_context` | A loan A to B; B runs from 2 to 250: A has the `debt` of the tick model over the 250 ticks from the credit 20 with the boundaries 100 and 200, 190, and so has the control class; B has `debt` 0; after the withdrawal of B, A's dispatch credit at 250 is 0. The prototype's count of 250 charged ticks is A's `spent` of 210, the 250 ticks less two replenishments of 20 | `lend`, `charge`, `withdraw`, `available` |
| `scheduler-budget-loans-6` | 142 | `unsettled_dispatch_cannot_change_any_loan_or_erase_charge` | Not applicable: a dispatch is charged to the context that it had at its start, and `requeue` of the scheduler charges it up to a change of its loan, so no change erases a charge and the prototype's refusals during an unsettled dispatch, `Busy` for a withdrawal, a reconciliation, a change of the ceiling and a loan, do not exist; the ceiling is set at admission | None |
| `scheduler-budget-loans-7` | 155 | `exact_receipts_and_attached_lifecycle_reject_without_mutation` | A loan A to B: `release` of B is `err=OutstandingLoan` and leaves every record as before; after the withdrawal of B, a loan A to C is `ok`. The prototype's refusal of a wrong loan identity (`StaleLoan`) and its refusals to wake, kill or remove A, to kill B, to change the ceiling of B and to lend from A to C while the loan is out do not apply on this page: a loan has no identity, the ceiling is set at admission, and A blocks in its call until the IPC component has withdrawn the loan | `lend`, `release`, `withdraw` |
| `scheduler-budget-loans-8` | 178 | `self_cycles_and_unauthorized_services_fail_atomically` | A loan A to A is `err=OutstandingLoan`. A loan A to B; B runs from 2 to 3 and calls A: a loan B to A, to the owner of B's context, is `err=OutstandingLoan`. Both refusals leave every record as before; the IPC component refuses the calls that would need them, a call to oneself and a call that closes a cycle, before delivery, so the prototype's `LoanCycle` does not arise. The prototype's loan to D without a ceiling (`PermissionDenied`) does not apply, since every record has a ceiling, nor does its lender with rights restricted to OBSERVE, since references carry no rights | `lend` |
| `scheduler-budget-loans-9` | 198 | `depth_is_bounded_and_all_downstream_edges_are_withdrawn` | The ledger `period=1000 caps=100/600/200 margin=100 epoch=0`. R admits T0 in control with 100, and T1 to T9 in background with 10 each, with the ceiling control. For $n$ from 0 to 7, T$n$ runs from $n$ to $n + 1$ and calls T$(n+1)$: a loan T$n$ to T$(n+1)$, at depth $n + 1$. T8 runs from 8 to 9 and calls T9: the loan T8 to T9, at depth 9, is `err=LoanDepth` and leaves every record as before. The end of the call of T0: the IPC component withdraws T1 to T8, eight withdrawals, and no record has a source | `admit`, `lend`, `charge`, `withdraw` |
| `scheduler-budget-loans-10` | 232 | `class_pairs_never_double_bill_or_move_consumption_to_inherited_priority` | Without the fixture, for each of the nine pairs of a class X and a class Y: R admits A in X with 10; A runs from 0 to 0 and calls; R admits B in Y with 5, with the ceiling control; a loan A to B; B is selected at 0 with the external deadline 4, which is its deadline, and stops at 7: the class X has `remaining` its cap less 7, and the other classes their caps; A has `remaining` 3 and B 5; the 7 ticks are charged to A, none to B | `admit`, `lend`, `charge`; the scheduler, for the external deadline |
| `scheduler-budget-loans-11` | 261 | `second_donor_cannot_reuse_an_existing_recipient_or_identity` | A loan A to B; R admits D, which a test makes block in a call: a loan D to B is `err=OutstandingLoan` and leaves every record as before. The prototype's duplicate loan identity (`Duplicate`) and its identities with a part of 0 (`InvalidConfiguration`) do not apply: a loan has no identity | `admit`, `lend` |

### `src/scheduler/budget/tests/waits.rs`

`src/scheduler/budget/tests/waits.rs`, 3 vectors, in each of which R
admits T in control with 20; its tests at positions 4 to 9 are vectors of
the scheduler contract.

| Vector | Line | Test | Expected output | Entry |
| --- | ---: | --- | --- | --- |
| `scheduler-budget-waits-1` | 4 | `external_wait_keeps_credit_and_cannot_launder_repeated_short_dispatches` | Four times, for $n$ from 0 to 3: T runs from $5n$ to $5n + 5$, blocks and is made ready at $5n + 5$, with the same `remaining` and `debt` before and after the block and no boundary between. Then T has `remaining` 0 and `cpu` 20; nothing is selectable at 20, and the end of the period is 100. The prototype's counts of waits, wake-ups and throttled threads are not on this page | `admit`, `charge`, `available` |
| `scheduler-budget-waits-2` | 31 | `waiting_spans_periods_without_auto_wake_or_accumulating_unused_credit` | T runs from 0 to 45 and blocks: `debt` 25; at 100 T has `debt` 5 and stays blocked, which no boundary changes; made ready at 1000, T has `remaining` 20 after 10 boundaries and `cpu` 45 | `admit`, `charge`, `replenish` |
| `scheduler-budget-waits-3` | 51 | `waiting_wake_after_one_period_keeps_unpaid_debt_and_reservation` | T runs from 0 to 45 and blocks; made ready at 100, T has `debt` 5, the control class `debt` 5, and R still holds 0 of control, the prototype's reservation of 20; nothing is selectable at 100 | `admit`, `charge`, `replenish`, `available` |

## References

- The kernel's own rules, which this page instantiates:
  [Scheduling and budgets](../../../architecture.md#scheduling-and-budgets)
  for the per-domain budgets with replenishment periods, the budget of a
  child cut from its parent's, the control capacity and the overhead set
  aside at admission and the per-CPU budget records;
  [IPC, notifications and waits](../../../architecture.md#ipc-notifications-and-waits)
  for budget lending within a ceiling, its one active holder and its
  withdrawal before the caller is woken; the execution model under
  [System calls and the ABI](../../../architecture.md#system-calls-and-the-abi)
  for entries that run to completion and blocking by wait records; and
  [Multicore by design](../../../architecture.md#multicore-by-design) for
  the per-CPU ledger and its shared lending and settlement fields.
- The security model's
  [internal choices](../../../security.md#internal-choices), for the order
  of errors, the run queues and the settlement of a loan as a whole, and
  its [permitted nondeterminism](../../../security.md#permitted-nondeterminism),
  for the time of a transition and the interleaving of CPUs.
- A. Lyons, K. McLeod, H. Almatary, G. Heiser, "Scheduling-context
  capabilities: a principled, light-weight operating-system mechanism for
  managing time", EuroSys 2018,
  <https://trustworthy.systems/publications/full_text/Lyons_MAH_18.pdf>:
  the scheduling contexts, passive servers, replenishment lists and timeout
  handlers that this model leaves out, and the donation of a client's
  budget to a server that its loans resemble.
- The rules of this page take, as clauses of their own, the rules of the
  prototype tree at `prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e`:
  - `docs/features/kernel/synchronous-budgets.md`, lines 77 to 137:
    ownership and scheduling of a loan, nested loans of one context with
    at most eight edges, the effective priority clipped by the ceiling, no
    fallback to own credit, settlement before waking, the withdrawal of the
    downstream loans and the integrated profile; the time at which a loan
    is made and withdrawn belongs to the IPC component;
  - `docs/features/kernel/scheduling.md`, lines 86 to 116: admission and
    credit, the class caps with the kernel slack, the charge of every stop,
    debt, credit that never accumulates and the bounded arithmetic of long
    gaps;
  - `docs/features/kernel/scheduling.md`, lines 117 to 147: the deadline
    of a dispatch from the credit and the period boundary, waiting and
    waking without a change of credit, the CPU time of a dispatch and the
    atomicity of failures; the selection belongs to the scheduler;
  - `docs/features/kernel/quotas.md`, lines 55 to 134: of its CPU scopes,
    only the budget of a child carved from its parent's, which the holdings
    take;
  - `docs/kernel-state.md`, lines 43 to 76: the objects of the resource
    managers and the division into per-CPU, per-thread, per-process and
    shared state, with the aggregate parent budget that donated execution
    cannot multiply;
  - `docs/kernel-state.md`, lines 110 to 131: the owner of waits, IPC and
    loans, with the rule that no IRQ path borrows this state and that an
    owner cannot wake while its context is lent.
