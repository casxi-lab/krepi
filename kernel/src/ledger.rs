//! The budget ledger of each CPU: its period, its class caps and the ledger
//! of each class; the record table with the budget record of each thread
//! slot; the charge of a stopped dispatch, with the debt of an overrun; the
//! replenishment at period boundaries; the admission that carves the
//! holdings of a new thread from those of its creator, class by class, and
//! the release that returns them; the loan of a caller's context to the
//! service of its call and its withdrawal; and the copies through which the
//! write entries change the ledger.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The rules are those of the component's contract,
//! `docs/domains/scheduling/budget-ledger/contract.md`. The module is in
//! layer 4 of the module order of the core: it refers to the module
//! `objects`, for the references, the resolution of thread slots and the
//! write sets, and to no module of its own layer or above. Every entry but
//! [`Ledger::new`] takes the ledger of the executing CPU, the object table
//! by `&`, with which it resolves its thread references, and, for a write
//! entry, the write-set buffer of the executing CPU by `&mut`. Every entry
//! makes all its checks before its first write and returns one error of
//! [`LedgerError`], the first of its order, and nothing else; a refused
//! entry changes no record, class ledger or holding.
//!
//! The ledger holds the state of the component on one CPU, as the
//! specification's state holds it beside the object table: the epoch, the
//! period, the caps and the margin; the class ledger of each class; the
//! unallocated holdings with the root flag; and the record table, one
//! budget record for each thread slot by its slot number, of which a slot
//! that holds no thread holds the cleared record. The object slots hold no
//! record. The write entries change the copies that the ledger keeps for
//! the write set in progress: a copy of the class ledgers, of the
//! unallocated holdings and of the root flag, and a copy of each record
//! that they change, up to the capacity of a write-set buffer. Each item
//! also takes its place in the caller's write-set buffer, a thread slot by
//! its key and a class ledger or the unallocated holdings by a key of
//! another component that this module numbers, so that the buffer counts
//! the items that the contract lists. `Ledger::commit` writes the copies
//! back and `Ledger::discard` drops them; the composer calls one of them
//! with the commit or the discard of its buffer. Every entry, the read
//! entries among them, reads the records and the class ledgers through the
//! copies, so it sees the changes of the write set in progress.
//!
//! The state of the component, as the contract's state fields classify it:
//!
//! - The epoch, the period, the caps and the margin are per-CPU and
//!   read-only after boot: only [`Ledger::new`] writes them, before any
//!   entry from EL0, and its return is their linearization point. The
//!   fields of [`Ledger`] are private and a ledger is neither `Clone` nor
//!   `Copy`, so every ledger is one that `Ledger::new` returned. They are
//!   not published: their single owner never changes.
//! - The `spent` and `stamp` of each class ledger, and the unallocated
//!   holdings with the root flag, are per-CPU. The CPU, with its interrupts
//!   masked, lends the ledger by `&mut` to one entry at a time, which
//!   changes them only in the copies; the write-back of the write set is
//!   their linearization point. They are not published.
//! - The `class`, `ceiling`, `holdings`, `spent`, `stamp` and `cpu` of each
//!   budget record are per-CPU, with the ledger of the CPU that the record
//!   belongs to: the record table is part of the ledger, in the per-CPU
//!   record with it, and is changed and written back as the class ledgers
//!   are. With one CPU every record belongs to the ledger of that CPU.
//! - The `source` and `effective` of a record are shared: the token of the
//!   thread slot of the borrower guards them, which `lend`, `withdraw`,
//!   `charge`, `available` and `release` hold; with one CPU the executing
//!   CPU holds every token. The release of the token after the write-back
//!   is their linearization point and publishes them.
//! - The `pending` of a record is shared: the token of the thread slot of
//!   the owner guards it. No entry of this module adds to it, so with one
//!   CPU it stays 0.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/scheduling/budget-ledger/proof.md`).
//! The nine entries are defined in this file at the paths of the roots of
//! the target, with `charge_if`, `check_loan_depth`, `check_root_flag`,
//! `check_amounts` and `check_holdings`, which are for the scheduler and the
//! modules `ipc` and `creation` and are no roots of it; the submodules hold
//! the bodies, but for that of `check_root_flag`. The entries that take the
//! object table by `&` hold no branch themselves, as those of the objects
//! module do: they resolve their references, stage their keys and pass the
//! results, as values, with the ledger to a function of a submodule that
//! holds the checks. The types whose values keep an invariant have private
//! fields; a value for each class is a structure of three fields; the
//! three classes are written out one by one, never walked by a loop; a
//! subtraction that the rules truncate at 0 is a comparison and a
//! subtraction; classes are compared by their level and threads by their
//! slot numbers, never with a derived method.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator, `is_some`, the `?` of an `Option`, `if let` or `matches!`, a
// comparison where it suggests `saturating_sub` and a sum before the
// division where it suggests `div_ceil`: each of those would reach a library
// function without a model or a shape that the pinned tools reject. The
// admission takes the arguments of its rule one by one.
#![allow(
    clippy::implicit_saturating_sub,
    clippy::manual_div_ceil,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod accounts;
mod admission;
mod charging;
mod copies;
mod lending;

#[cfg(test)]
mod tests;

use crate::objects::{ObjectKind, ObjectRef, ObjectTable, WRITE_SET_CAPACITY, WriteKey, WriteSet};

/// `MAX_LOAN_DEPTH` = 8: the most loans from the owner of a context to the
/// thread that runs on it.
pub(crate) const MAX_LOAN_DEPTH: u8 = 8;

/// The records of the record table of a ledger: one for each thread slot of
/// the thread pool, whose capacity the boot wiring keeps at most this, as
/// [`MAX_THREADS`] gives it to the boards. A thread slot at or beyond it
/// holds the cleared record, and a write there changes nothing.
pub(crate) const RECORDS: usize = 256;

/// `MAX_THREADS`, equal to `RECORDS`: the largest capacity of the thread
/// pool for which a ledger holds a record of every slot. The boot wiring of
/// each board refuses a capacity record with more threads.
pub const MAX_THREADS: usize = RECORDS;

/// The records that the copies of a ledger hold: those of the largest write
/// set of an entry of the core, the capacity of a write-set buffer.
const STAGE: usize = WRITE_SET_CAPACITY;

/// The platform parameters of a board in microseconds, as the scheduler's
/// table of platform parameters lists them: `REPLENISH_PERIOD`,
/// `CONTROL_CAP`, `INTERACTIVE_CAP`, `BACKGROUND_CAP` and `KERNEL_MARGIN`.
/// Any five values form one; [`Ledger::new`] checks them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    /// `REPLENISH_PERIOD`, the period.
    pub replenish_period: u64,
    /// `CONTROL_CAP`, the cap of the class control.
    pub control_cap: u64,
    /// `INTERACTIVE_CAP`, the cap of the class interactive.
    pub interactive_cap: u64,
    /// `BACKGROUND_CAP`, the cap of the class background.
    pub background_cap: u64,
    /// `KERNEL_MARGIN`, the margin of the kernel and of interrupt handling.
    pub kernel_margin: u64,
}

/// An error of the budget ledger: the rule that the input breaks, as the
/// error table of the contract names it, in the order of that table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerError {
    /// A counter frequency of 0, a period of 0 ticks or of $2^{62}$ ticks or
    /// more, or caps and a margin whose sum exceeds the period; a budget of
    /// 0, or an amount above 0 for a class above the class of the thread.
    InvalidConfiguration,
    /// A platform parameter whose ticks do not fit 64 bits.
    Overflow,
    /// A reference of another pool than the thread pool, the error of the
    /// objects component.
    WrongPool,
    /// A thread reference that is not live, the error of the objects
    /// component.
    StaleReference,
    /// For `lend`, a borrower that has a source, or that is the lender or the
    /// owner of the lender's context; for `release`, a record that has a
    /// source.
    OutstandingLoan,
    /// An amount beyond the creator's holding of the same class; the
    /// admission of the root when the root flag is set.
    AdmissionRejected,
    /// A loan whose depth would exceed `MAX_LOAN_DEPTH`.
    LoanDepth,
}

/// The three priority classes, from the highest to the lowest, which the
/// module compares by their level.
// The boot of the root gives `Control` alone; the other variants are given by
// the creation of a child, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    /// The highest class.
    Control,
    /// The middle class.
    Interactive,
    /// The lowest class.
    Background,
}

/// An amount for each class, in ticks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Amounts {
    /// The amount of the class control.
    pub(crate) control: u64,
    /// The amount of the class interactive.
    pub(crate) interactive: u64,
    /// The amount of the class background.
    pub(crate) background: u64,
}

/// The ledger of one class: its `spent`, net of the replenishments that it
/// has received, and its `stamp`, the period index at which `spent` is up to
/// date. Its cap is that of the ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ClassLedger {
    /// The spent.
    spent: u64,
    /// The period index of the spent.
    stamp: u64,
}

/// The class ledger of each class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Classes {
    /// The class ledger of the class control.
    control: ClassLedger,
    /// The class ledger of the class interactive.
    interactive: ClassLedger,
    /// The class ledger of the class background.
    background: ClassLedger,
}

/// A borrowed context: the reference of the thread of its owner and the
/// depth, the number of loans from the owner to the borrower, from 1 to
/// [`MAX_LOAN_DEPTH`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Source {
    /// The owner of the context.
    owner: ObjectRef,
    /// The depth.
    depth: u8,
}

/// The budget record of a thread slot. Its fields are private, so only the
/// entries of this module write a record, and a thread slot gets a record
/// only from the cleared record and from `admit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Record {
    /// The class of the thread.
    class: Class,
    /// The class of its ceiling.
    ceiling: Class,
    /// One amount for each class; the one of `class` is the budget.
    holdings: Amounts,
    /// The spent, net of the replenishments that the record has received.
    spent: u64,
    /// The period index at which `spent` is up to date.
    stamp: u64,
    /// The CPU time.
    cpu: u64,
    /// None, or the owner of the borrowed context and the depth.
    source: Option<Source>,
    /// The effective class.
    effective: Class,
    /// The pending ticks: charges from another CPU not yet added to
    /// `spent`.
    pending: u64,
}

/// The copies of a ledger for the write set in progress: the class ledgers,
/// the unallocated holdings and the root flag, which equal those of the
/// ledger between two write sets, and the records that the write set
/// changes, the first `len` of `records`, each with the slot number of the
/// same index in `slots`, each slot once, and found by the slot number in
/// `at`.
struct Copies {
    /// The class ledgers.
    classes: Classes,
    /// The unallocated holdings.
    unallocated: Amounts,
    /// The root flag.
    root: bool,
    /// For each slot of the record table, 0 when the copies hold no record
    /// of it, and otherwise one more than the index of its copy.
    at: [u8; RECORDS],
    /// The slot numbers of the records.
    slots: [u32; STAGE],
    /// The records.
    records: [Record; STAGE],
    /// The number of records.
    len: usize,
}

/// The ledger of one CPU: the epoch, the period, the caps and the margin in
/// ticks; the class ledgers, the unallocated holdings with the root flag and
/// the record table as the last write-back left them; and the copies of the
/// write set in progress. Its fields are private, so only [`Ledger::new`]
/// builds one and only the entries of this module change one; it is neither
/// `Clone` nor `Copy`.
pub struct Ledger {
    /// The epoch $E$: the time of `Ledger::new`.
    epoch: u64,
    /// The period $P$.
    period: u64,
    /// The cap of each class.
    caps: Amounts,
    /// The margin, which no class and no record holds.
    // No entry reads the margin: the checks of `Ledger::new` keep it out of
    // the caps.
    #[allow(dead_code)]
    margin: u64,
    /// The class ledgers.
    classes: Classes,
    /// The unallocated holding of each class, which the admission of the root
    /// gives to the root's thread.
    unallocated: Amounts,
    /// The root flag: set once the root's thread is admitted.
    root: bool,
    /// The record of each thread slot, by its slot number.
    records: [Record; RECORDS],
    /// The copies of the write set in progress.
    copies: Copies,
}

/// The first argument of `admit`: the kernel domain, which admits the root's
/// thread, or the thread of the process that creates a new one.
// The variant `Creator` is given by the creation of a child in the module
// creation, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Admitter {
    /// The kernel domain.
    Kernel,
    /// The thread of the creator.
    Creator(ObjectRef),
}

/// The target of `replenish`: a thread, by its reference, or a class.
// The variants are given by the tests: the write entries bring the items
// that they change up to date themselves.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReplenishTarget {
    /// The record of the thread and the class ledger of its class.
    Thread(ObjectRef),
    /// The class ledger of the class.
    Class(Class),
}

/// The interval of a dispatch that [`charge_if`] charges, up to the time of
/// the call.
#[derive(Clone, Copy)]
pub(crate) struct Charge {
    /// The thread that ran.
    pub(crate) thread: ObjectRef,
    /// The owner of the context of the dispatch.
    pub(crate) owner: ObjectRef,
    /// The start of the interval.
    pub(crate) since: u64,
}

/// The result of `withdraw`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Withdrawal {
    /// The source was cleared.
    Withdrawn,
    /// The record had no source; nothing changed.
    None,
}

/// The four values that `available` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Available {
    /// The owner of the context of the thread.
    pub(crate) owner: ObjectRef,
    /// The dispatch credit: the smaller of the remaining credit of the record
    /// of the owner and of the class ledger of its class.
    pub(crate) credit: u64,
    /// The end of the current period.
    pub(crate) end: u64,
    /// The effective class of the thread.
    pub(crate) effective: Class,
}

/// The trait of the assertion of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// A ledger is neither `Clone` nor `Copy`: the ledger of a CPU has a single
// owner, which lends it by `&mut` for one entry, and a copy would let two
// ledgers of one CPU diverge and count the cap of a class twice.
const _: () = <Ledger as AmbiguousIfClone<_>>::CHECK;

/// No amount of any class.
const NO_AMOUNTS: Amounts = Amounts {
    control: 0,
    interactive: 0,
    background: 0,
};

/// A class ledger with `spent` 0 at the stamp 0.
const FRESH_CLASS: ClassLedger = ClassLedger { spent: 0, stamp: 0 };

/// The record of a thread slot that holds no thread: nothing of any class,
/// no spending, no CPU time, no source and no pending ticks, with the lowest
/// class as its class, its ceiling and its effective class. `release` leaves
/// the record of a released thread so.
const CLEARED: Record = Record {
    class: Class::Background,
    ceiling: Class::Background,
    holdings: NO_AMOUNTS,
    spent: 0,
    stamp: 0,
    cpu: 0,
    source: None,
    effective: Class::Background,
    pending: 0,
};

impl Ledger {
    /// `Ledger::new(parameters, frequency, now)`: the ledger of one CPU for
    /// the platform parameters in microseconds and the counter frequency in
    /// hertz, the value of `CNTFRQ_EL0`, at the time `now`. It converts each
    /// parameter $u$ into $\lfloor u f / 10^6 \rfloor$ ticks and the margin
    /// into $\lceil u f / 10^6 \rceil$ ticks, and checks in this order: the
    /// frequency is not 0 (`InvalidConfiguration`); each converted value
    /// fits 64 bits (`Overflow`); the period is at least 1 tick and below
    /// $2^{62}$ ticks (`InvalidConfiguration`); the caps and the margin add
    /// up to at most the period (`InvalidConfiguration`). The ledger has the
    /// epoch `now`, every class ledger with `spent` 0 at the stamp 0, an
    /// unallocated holding of each class equal to its cap, the root flag
    /// clear and every record cleared. It writes nothing else. The boot
    /// wiring calls it once for each CPU that it starts, before any entry
    /// from EL0.
    pub fn new(parameters: Parameters, frequency: u64, now: u64) -> Result<Ledger, LedgerError> {
        accounts::new_ledger(parameters, frequency, now)
    }

    /// `commit()`: writes the copies of the write set in progress back into
    /// the ledger, the class ledgers, the unallocated holdings, the root flag
    /// and each record that the copies hold, and empties the copies. The
    /// composer calls it when it commits its write-set buffer.
    pub(crate) fn commit(&mut self) {
        copies::commit(self)
    }

    /// `discard()`: drops the copies of the write set in progress, so that
    /// the ledger is as the last write-back left it, for a write set within
    /// the capacity of a write-set buffer. The composer calls it when it
    /// discards its write-set buffer, and when a commit of the buffer fails
    /// at a fault-injection point.
    pub(crate) fn discard(&mut self) {
        copies::discard(self)
    }
}

/// `admit(admitter, child, class, amounts, ceiling, now)`, on the copies of
/// `ledger`. For the kernel domain, the admission of the root, which reads
/// `child`, the root's thread, and `now` alone: it resolves `child`, refuses
/// with `AdmissionRejected` when the root flag is set, gives the root's
/// thread the class control, the ceiling control and every unallocated
/// holding, sets the unallocated holdings to 0 and sets the root flag. For a
/// creator, the admission of the thread of a new process, which checks in
/// this order: the amount of `class` is not 0 and the amount of each class
/// above `class` is 0 (`InvalidConfiguration`); the creator and then the
/// child resolve; the amount of each class does not exceed the holding of
/// the creator of that class (`AdmissionRejected`); it then brings the
/// record of the creator up to date at `now`, lowers its holding of each
/// class by the amount of that class, and writes the record of the child:
/// `class`, `ceiling`, the holdings of `amounts`, `spent` 0 at the stamp of
/// `now`, `cpu` 0, no source, the effective class `class` and `pending` 0.
/// It stages the thread slots of the creator, or the unallocated holdings,
/// and of the child.
pub(crate) fn admit(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    admitter: Admitter,
    child: ObjectRef,
    class: Class,
    amounts: Amounts,
    ceiling: Class,
    now: u64,
) -> Result<(), LedgerError> {
    let creator = admission::creator_reference(admitter, child);
    let creator_slot = table.resolve(creator, ObjectKind::Thread);
    let child_slot = table.resolve(child, ObjectKind::Thread);
    let _ = buffer.stage(table, admission::creator_key(admitter));
    let _ = buffer.stage(table, copies::slot_key(child));
    admission::admit(
        ledger,
        admitter,
        creator_slot,
        child,
        child_slot,
        class,
        amounts,
        ceiling,
        now,
    )
}

/// `release(owner, child, now)`, on the copies of `ledger`: the release of
/// the record of the thread `child` of a process that its owner reaps. It
/// checks that `owner` and then `child` resolve and that `child` has no
/// source (`OutstandingLoan`), brings the record of `owner` up to date at
/// `now`, adds every holding of `child` to the holding of `owner` of the
/// same class and clears the record of `child`. It stages the thread slots
/// of both.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn release(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    owner: ObjectRef,
    child: ObjectRef,
    now: u64,
) -> Result<(), LedgerError> {
    let owner_slot = table.resolve(owner, ObjectKind::Thread);
    let child_slot = table.resolve(child, ObjectKind::Thread);
    let _ = buffer.stage(table, copies::slot_key(owner));
    let _ = buffer.stage(table, copies::slot_key(child));
    admission::release(ledger, owner, owner_slot, child, child_slot, now)
}

/// `charge(thread, owner, since, now)`, on the copies of `ledger`: the
/// charge of the interval from `since` to `now` of a dispatch of `thread`
/// on the context of `owner`. It resolves `thread` and then `owner`, its
/// only checks, then charges the record of `owner` and the class ledger of
/// its class by the closed form, each brought up to date at `since` first,
/// and adds `now - since` to the `cpu` of `thread`. It stages the thread
/// slot of the owner, the class ledger of its class and the thread slot of
/// `thread`.
// Called by the tests; the scheduler, which charges only some of its
// outcomes, calls `charge_if`.
#[allow(dead_code)]
pub(crate) fn charge(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    owner: ObjectRef,
    since: u64,
    now: u64,
) -> Result<(), LedgerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let owner_slot = table.resolve(owner, ObjectKind::Thread);
    let class = copies::class_of(ledger, owner);
    let _ = buffer.stage(table, copies::slot_key(owner));
    let _ = buffer.stage(table, copies::class_key(class));
    let _ = buffer.stage(table, copies::slot_key(thread));
    charging::charge(ledger, thread, thread_slot, owner, owner_slot, since, now)
}

/// `charge_if(charge, key, now)`, on the copies of `ledger`: `charge` of the
/// interval of `charge` up to `now`, with the same checks, writes and items,
/// or, for none, nothing but the stage of `key`, an item that its caller
/// stages in any case. A caller that charges only some of its outcomes so
/// holds no branch while it holds the object table.
pub(crate) fn charge_if(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    charge: Option<Charge>,
    key: WriteKey,
    now: u64,
) -> Result<(), LedgerError> {
    let (thread, owner) = charging::references(charge);
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let owner_slot = table.resolve(owner, ObjectKind::Thread);
    let keys = charging::keys(ledger, charge, key);
    let _ = buffer.stage(table, keys[0]);
    let _ = buffer.stage(table, keys[1]);
    let _ = buffer.stage(table, keys[2]);
    charging::charge_if(ledger, charge, thread_slot, owner_slot, now)
}

/// `replenish(target, now)`, on the copies of `ledger`: for a thread, it
/// resolves the thread, its only check, and brings its record and the class
/// ledger of its class up to date at `now`; for a class, it brings its class
/// ledger up to date, and has no error. It stages the items that it writes.
// Called by the write entries of the module and by the tests; the scheduler
// reads the credit through `available`.
#[allow(dead_code)]
pub(crate) fn replenish(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    target: ReplenishTarget,
    now: u64,
) -> Result<(), LedgerError> {
    let thread = charging::target_reference(target);
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    let class = charging::target_class(ledger, target);
    let _ = buffer.stage(table, charging::target_key(target));
    let _ = buffer.stage(table, copies::class_key(class));
    charging::replenish(ledger, target, thread_slot, now)
}

/// `lend(lender, borrower)`, on the copies of `ledger`: the loan of the
/// context of `lender`, its own record at depth 1 when it has no source and
/// otherwise its source one level deeper. It checks in this order: the
/// lender, the borrower and, when the lender has a source, the owner of the
/// source resolve; the borrower has no source and is neither the lender nor
/// that owner, by slot number (`OutstandingLoan`); the new depth does not
/// exceed [`MAX_LOAN_DEPTH`] (`LoanDepth`). It then writes the record of the
/// borrower alone: its source and its effective class, the higher of its
/// own class and the lower of the lender's effective class and its ceiling.
/// It stages the thread slot of the borrower.
pub(crate) fn lend(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    lender: ObjectRef,
    borrower: ObjectRef,
) -> Result<(), LedgerError> {
    let owner = lending::lent_owner(ledger, lender);
    let lender_slot = table.resolve(lender, ObjectKind::Thread);
    let borrower_slot = table.resolve(borrower, ObjectKind::Thread);
    let owner_slot = table.resolve(owner, ObjectKind::Thread);
    let _ = buffer.stage(table, copies::slot_key(borrower));
    lending::lend(
        ledger,
        lender,
        lender_slot,
        borrower,
        borrower_slot,
        owner_slot,
    )
}

/// `check_loan_depth(lender)`: the check that `lend` makes of the depth of a
/// new loan, for a caller that makes it before its own first write: it
/// resolves the lender, and the loan of the lender's context would be at most
/// [`MAX_LOAN_DEPTH`] deep (`LoanDepth`). It writes nothing.
pub(crate) fn check_loan_depth(
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    lender: ObjectRef,
) -> Result<(), LedgerError> {
    let lender_slot = table.resolve(lender, ObjectKind::Thread);
    lending::check_loan_depth(ledger, lender, lender_slot)
}

/// `check_root_flag()`: the check that `admit` makes for the root of the root
/// flag, for a caller that makes it before its own first write: no root has
/// been admitted (`AdmissionRejected`). It names no thread and writes
/// nothing.
pub(crate) fn check_root_flag(ledger: &Ledger) -> Result<(), LedgerError> {
    if ledger.copies.root {
        return Err(LedgerError::AdmissionRejected);
    }
    Ok(())
}

/// `check_amounts(class, amounts)`: the check that `admit` makes for a
/// creator of the form of the amounts, for a caller that makes it before its
/// own first write: the amount of `class` is not 0 and the amount of each
/// class above `class` is 0 (`InvalidConfiguration`). It reads no ledger,
/// names no thread and writes nothing.
// Called by the commit of a child in the module creation, which is planned.
#[allow(dead_code)]
pub(crate) fn check_amounts(class: Class, amounts: Amounts) -> Result<(), LedgerError> {
    admission::check_amounts(class, amounts)
}

/// `check_holdings(creator, amounts)`: the check that `admit` makes for a
/// creator of each amount against its holding, for a caller that makes it
/// before its own first write: it resolves the creator, and the amount of
/// each class does not exceed the holding of the creator of that class
/// (`AdmissionRejected`). It names no new thread and writes nothing.
// Called by the commit of a child in the module creation, which is planned.
#[allow(dead_code)]
pub(crate) fn check_holdings(
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    creator: ObjectRef,
    amounts: Amounts,
) -> Result<(), LedgerError> {
    let creator_slot = table.resolve(creator, ObjectKind::Thread);
    admission::check_holdings(ledger, creator, creator_slot, amounts)
}

/// `withdraw(borrower)`, on the copies of `ledger`: it resolves the
/// borrower, its only check; for a record with a source it clears the
/// source, sets the effective class to the thread's own class and gives
/// `Withdrawn`, and for a record without one it writes nothing and gives
/// `None`. It stages the thread slot of the borrower.
pub(crate) fn withdraw(
    ledger: &mut Ledger,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    borrower: ObjectRef,
) -> Result<Withdrawal, LedgerError> {
    let borrower_slot = table.resolve(borrower, ObjectKind::Thread);
    let _ = buffer.stage(table, copies::slot_key(borrower));
    lending::withdraw(ledger, borrower, borrower_slot)
}

/// `available(thread, now)`: it resolves the thread, its only check, and
/// writes nothing. It gives the owner of the context of the thread, itself
/// without a source and the owner of its source with one; the dispatch
/// credit, the smaller of the remaining credit of the record of the owner
/// and of the class ledger of its class, both brought up to date at `now`;
/// the end of the current period at `now`; and the effective class of the
/// thread.
pub(crate) fn available(
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    thread: ObjectRef,
    now: u64,
) -> Result<Available, LedgerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    charging::available(ledger, thread, thread_slot, now)
}

/// `cpu_time(thread)`: it resolves the thread, its only check, writes
/// nothing and gives the `cpu` of its record, every interval that `charge`
/// has charged for it.
// Called by the module lifecycle, which is planned.
#[allow(dead_code)]
pub(crate) fn cpu_time(
    ledger: &Ledger,
    table: &ObjectTable<'_>,
    thread: ObjectRef,
) -> Result<u64, LedgerError> {
    let thread_slot = table.resolve(thread, ObjectKind::Thread);
    charging::cpu_time(ledger, thread, thread_slot)
}

/// The level of a class in the order: control 2, interactive 1, background
/// 0, so that a higher class has the higher level.
fn level(class: Class) -> u8 {
    match class {
        Class::Control => 2,
        Class::Interactive => 1,
        Class::Background => 0,
    }
}

/// The amount of a class.
fn amount(amounts: Amounts, class: Class) -> u64 {
    match class {
        Class::Control => amounts.control,
        Class::Interactive => amounts.interactive,
        Class::Background => amounts.background,
    }
}

/// $\max(a - b, 0)$: the difference truncated at 0.
fn minus(a: u64, b: u64) -> u64 {
    if a > b { a - b } else { 0 }
}
