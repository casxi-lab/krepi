//! The host tests of the module `ipc_rig`: the round trip of a call to a
//! server that waits and of a queued one, a chain of two loans, the ends of a
//! wait on a notification and of one on a wait set by a signal and by a deadline,
//! and the refusals, which leave nothing in the write set and the copies of the
//! CPU.
//!
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//!
//! The expected values come from the contracts of ipc and of the components
//! below it, for the budget fixture of the scheduler contract at a counter
//! frequency at which a microsecond is a tick. Every test passes its times;
//! none reads a counter. The storage of each table is leaked.

extern crate std;

use super::*;
use crate::ledger::{Admitter, Amounts, Class, Parameters};
use crate::objects::{
    AuditCounts, CapabilityEntry, ObjectSlot, ProcessSlot, Storage, validate_capacities,
};
use crate::scheduler::{self, Selection};
use core::fmt::Debug;
use std::boxed::Box;
use std::vec::Vec;

/// The pool number of the thread pool, after the process pool of number 1.
const POOL: u64 = 2;
/// The badge of the client.
const BADGE: u64 = 9;
/// The words of a call and of a reply.
const CALL: [u64; 2] = [7, 8];
const REPLY: [u64; 2] = [5, 6];
/// The handle of slot 2, the reply slot, at the generation 1.
const HANDLE: u64 = 65_536 + 2;
/// The registers of the server after a delivery: the code, the handle of the
/// reply, the badge, the two words and no transferred capability.
const DELIVERED: Registers = [SUCCESS, HANDLE, BADGE, 7, 8, 0];
/// The registers of the client after the reply.
const REPLIED: Registers = [SUCCESS, 5, 6, 0, 0, 0];
/// The error of an operation while the CPU has no dispatch.
const IDLE: RigError = RigError::Scheduler(SchedulerError::InvalidState);
/// The error of a slot beyond the table of a process.
const SLOT: RigError = RigError::Capability(CapabilityError::InvalidSlot);

/// The registers of the results of a wait: the code and its first two values.
fn results(code: u64, first: u64, second: u64) -> Registers {
    [code, first, second, 0, 0, 0]
}

/// The loan of the depth with the credits of the server and of the client.
fn loan(depth: u64, server: u64, client: u64) -> Loan {
    Loan {
        depth,
        server,
        client,
    }
}

/// The value, leaked.
fn leaked<T>(value: T) -> &'static mut T {
    Box::leak(Box::new(value))
}

/// The state of the CPU after boot at the epoch 0, with six processes of
/// `slots` capability slots, six threads, three endpoints and two notifications.
fn boot(slots: u32) -> Cpu<'static, 'static> {
    let fields: [u32; 12] = [6, 6, 3, 2, 1, slots, 1, 0, 0, 0, 0, 0];
    let bytes: Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
    let capacities = validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record");
    let entries = std::vec![CapabilityEntry { words: [7; 92] }; 6 * slots as usize];
    let entries = leaked(entries);
    let tables = Tables::new(capacities, entries).expect("the tables");
    let storage = Storage {
        processes: leaked([ProcessSlot::UNWRITTEN; 6]),
        threads: leaked([ObjectSlot::UNWRITTEN; 6]),
        endpoints: leaked([ObjectSlot::UNWRITTEN; 3]),
        notifications: leaked([ObjectSlot::UNWRITTEN; 2]),
        device_grants: leaked([ObjectSlot::UNWRITTEN]),
        capability_tables: entries,
    };
    let budgets = Parameters {
        replenish_period: 100,
        control_cap: 20,
        interactive_cap: 50,
        background_cap: 20,
        kernel_margin: 10,
    };
    let zero = AuditCounts {
        occupied: 0,
        released: 0,
    };
    let buffers = Buffers {
        buffer: WriteSet::empty(),
        audit: Audit { pools: [zero; 6] },
    };
    let table = ObjectTable::new(capacities, POOL - 1, storage);
    Cpu {
        state: leaked(State::empty()),
        tables: leaked(tables),
        queues: leaked(RunQueues::new(10)),
        ledger: leaked(Ledger::new(budgets, 1_000_000, 0).expect("the ledger")),
        table: leaked(table.expect("the table")),
        buffers: leaked(buffers),
    }
}

/// The end of a write set, which passes.
fn end<T>(cpu: &mut Cpu<'_, '_>, result: Result<T, RigError>) -> T {
    let bounds = bounds().expect("the bounds");
    finish(cpu, &bounds, result).expect("a write set")
}

/// The thread of an occupied slot, which is not admitted.
fn occupied(cpu: &mut Cpu<'_, '_>) -> Thread {
    let occupied = occupy(cpu, Pool::Thread, POOL);
    let thread = end(cpu, occupied);
    Thread {
        pool: thread.pool,
        slot: thread.slot,
        generation: thread.generation,
    }
}

/// Three threads, admitted at 0: the root's, of the class control with its
/// whole cap, and two that it creates, of the class interactive with half of
/// its cap each.
fn threads(cpu: &mut Cpu<'_, '_>) -> [Thread; 3] {
    let reference = |slot| ObjectRef {
        pool: POOL,
        slot,
        generation: 1,
    };
    let child = (Admitter::Creator(reference(0)), Class::Interactive);
    [(Admitter::Kernel, Class::Control), child, child].map(|(admitter, class)| {
        let thread = occupied(cpu);
        let amounts = Amounts {
            control: 0,
            interactive: 25,
            background: 0,
        };
        let (queues, ledger, table) = (&mut *cpu.queues, &mut *cpu.ledger, &*cpu.table);
        let (buffer, own) = (&mut cpu.buffers.buffer, reference(thread.slot));
        let carved = ledger::admit(
            ledger, table, buffer, admitter, own, class, amounts, class, 0,
        );
        carved.expect("a budget");
        let admitted = scheduler::admit(
            queues, ledger, table, buffer, admitter, own, class, class, 0,
        );
        end(cpu, admitted.map_err(RigError::Scheduler));
        thread
    })
}

/// The slot of the thread that the CPU, without a dispatch, runs at `now`.
fn run(cpu: &mut Cpu<'_, '_>, now: u64) -> Option<u32> {
    let buffer = &mut cpu.buffers.buffer;
    let chosen = scheduler::choose(cpu.queues, cpu.ledger, cpu.table, buffer, now, None);
    match end(cpu, chosen.map_err(RigError::Scheduler)) {
        Selection::Thread(thread, _) => Some(thread.slot),
        Selection::Idle(_) => None,
    }
}

/// The server and the client of a pair, each with its capability to a
/// notification; the server runs from 0.
fn holders(cpu: &mut Cpu<'_, '_>) -> ([Thread; 2], [Holder; 2]) {
    let [server, client, _] = threads(cpu);
    let pair = create(cpu, server, client, BADGE).expect("a pair");
    let holders = create_notification(cpu, &pair).expect("a notification");
    assert_eq!(run(cpu, 0), Some(server.slot));
    ([server, client], holders)
}

/// Everything that the functions change, with the copies that they leave, but
/// the records of the component `ipc`.
fn snapshot(cpu: &Cpu<'_, '_>) -> impl PartialEq + use<> {
    let waits = cpu.state.waits.snapshot(&cpu.state.wait_copies);
    let (ledger, queues) = (cpu.ledger.snapshot(), cpu.queues.snapshot());
    let registers = cpu.state.contexts.map(|context| context.x);
    let entries = cpu.table.entries().to_vec();
    (waits, ledger, queues, registers, entries, cpu.buffers.audit)
}

/// The operation is refused with the error and changes nothing.
fn refused<T: Debug>(
    cpu: &mut Cpu<'_, '_>,
    error: RigError,
    operation: impl FnOnce(&mut Cpu<'_, '_>) -> Result<T, RigError>,
) {
    let before = snapshot(cpu);
    assert_eq!(operation(cpu).err(), Some(error));
    assert!(snapshot(cpu) == before, "{error:?} changed the state");
}

/// A server that waits gets the call at once and runs on the context of the
/// client, which pays for it until the reply. An operation without a dispatch,
/// which the scheduler refuses at the end of the write phase, leaves nothing
/// that the next one would find. The reply is sent once.
#[test]
fn a_waiting_server_serves_a_call_on_the_context_of_the_client() {
    let cpu = &mut boot(4);
    let [server, client, _] = threads(cpu);
    let pair = &create(cpu, server, client, BADGE).expect("a pair");
    refused(cpu, IDLE, |cpu| receive(cpu, pair, 0));
    assert_eq!(run(cpu, 0), Some(server.slot));
    assert_eq!(receive(cpu, pair, 1), Ok(None));
    refused(cpu, IDLE, |cpu| call(cpu, pair, CALL, 1));
    assert_eq!(run(cpu, 1), Some(client.slot));
    let called = call(cpu, pair, CALL, 3);
    assert_eq!(called, Ok((Some(DELIVERED), loan(1, 23, 23))));
    assert_eq!(run(cpu, 3), Some(server.slot));
    refused(cpu, RigError::ReplyPending, |cpu| receive(cpu, pair, 4));
    // The endpoint, a slot beyond the table and the next generation.
    let handles = [
        (65_536, CapabilityError::WrongType),
        (65_536 + 4, CapabilityError::InvalidHandle),
        (65_536 + HANDLE, CapabilityError::StaleHandle),
    ];
    for (handle, error) in handles {
        let error = RigError::Capability(error);
        refused(cpu, error, |cpu| reply(cpu, pair, handle, REPLY, 4));
    }
    let replied = reply(cpu, pair, HANDLE, REPLY, 8);
    assert_eq!(replied, Ok((REPLIED, loan(0, 19, 18))));
    let sent = RigError::Capability(CapabilityError::NoCapability);
    refused(cpu, sent, |cpu| reply(cpu, pair, HANDLE, REPLY, 9));
}

/// A call to a server that does not wait is queued and lends nothing; the next
/// receive gives its results at once, and the server then runs on the context
/// of the client. A server of that server would run two loans deep, and it
/// cannot call the first client.
#[test]
fn a_queued_call_goes_to_the_next_receive_and_loans_chain() {
    let cpu = &mut boot(4);
    let [client, last, middle] = threads(cpu);
    let mut pair = |server, client| create(cpu, server, client, BADGE);
    let outer = &pair(middle, client).expect("a pair");
    let inner = &pair(last, middle).expect("a pair");
    let back = &pair(client, last).expect("a pair");
    assert_eq!(run(cpu, 0), Some(client.slot));
    let called = call(cpu, outer, CALL, 2);
    assert_eq!(called, Ok((None, loan(0, 25, 18))));
    assert_eq!(run(cpu, 2), Some(last.slot));
    assert_eq!(receive(cpu, inner, 3), Ok(None));
    assert_eq!(run(cpu, 3), Some(middle.slot));
    assert_eq!(receive(cpu, outer, 5), Ok(Some(DELIVERED)));
    let called = call(cpu, inner, CALL, 8);
    assert_eq!(called, Ok((Some(DELIVERED), loan(2, 15, 15))));
    assert_eq!(run(cpu, 8), Some(last.slot));
    refused(cpu, RigError::Cycle, |cpu| call(cpu, back, CALL, 9));
}

/// `create` refuses a thread that is not live or has no saved context before
/// its first write set. A refusal of the third write set discards the endpoint
/// with its binding and leaves the two processes.
#[test]
fn a_refused_pair_leaves_no_endpoint() {
    let cpu = &mut boot(4);
    let [server, client, _] = threads(cpu);
    let [mut stale, mut foreign] = [client; 2];
    (stale.generation, foreign.pool) = (2, POOL + 1);
    let threads = [
        (occupied(cpu), RigError::NoContext),
        (stale, RigError::Objects(ObjectError::StaleReference)),
        (foreign, RigError::Objects(ObjectError::WrongPool)),
    ];
    for (thread, error) in threads {
        refused(cpu, error, |cpu| create(cpu, server, thread, BADGE));
        refused(cpu, error, |cpu| create(cpu, thread, client, BADGE));
    }
    let cpu = &mut boot(1);
    let [server, client] = [occupied(cpu), occupied(cpu)];
    for processes in [2, 4, 6] {
        assert_eq!(create(cpu, server, client, BADGE), Err(SLOT));
        let occupied = cpu.buffers.audit.pools.map(|counts| counts.occupied);
        assert_eq!(occupied, [processes, 2, 0, 0, 0, 0]);
    }
    let full = RigError::Objects(ObjectError::PoolExhausted);
    refused(cpu, full, |cpu| create(cpu, server, client, BADGE));
}

/// A call to oneself is refused, and so is a receive into a table without its
/// two slots. A thread that is live but not admitted never runs, so the
/// scheduler refuses its receive.
#[test]
fn an_operation_that_breaks_a_rule_is_refused_with_its_error() {
    let cpu = &mut boot(4);
    let [server, ..] = threads(cpu);
    let itself = &create(cpu, server, server, BADGE).expect("a pair");
    assert_eq!(run(cpu, 0), Some(server.slot));
    refused(cpu, RigError::SelfCall, |cpu| call(cpu, itself, CALL, 1));
    for (slots, error) in [(2, SLOT), (4, IDLE)] {
        let cpu = &mut boot(slots);
        let [server, client] = [occupied(cpu), occupied(cpu)];
        let pair = &create(cpu, server, client, BADGE).expect("a pair");
        assert_eq!(run(cpu, 0), None);
        refused(cpu, error, |cpu| receive(cpu, pair, 0));
    }
}

/// A signal ends a wait that blocked, with its bits, and makes the thread ready.
/// Without a waiter the bits of the signals gather, and the next wait takes them
/// at once, but not one whose deadline has passed; the wait after it blocks.
#[test]
fn a_signal_ends_a_wait_with_its_bits() {
    let cpu = &mut boot(5);
    let ([server, client], [on_server, on_client]) = holders(cpu);
    assert_eq!(wait(cpu, &on_server, 0, 1), Ok(None));
    refused(cpu, IDLE, |cpu| wait(cpu, &on_client, 0, 1));
    assert_eq!(run(cpu, 1), Some(client.slot));
    refused(cpu, RigError::InvalidBits, |cpu| {
        signal(cpu, &on_client, 0, 2)
    });
    let woken = signal(cpu, &on_client, 5, 2);
    assert_eq!(woken, Ok(Some((server, results(SUCCESS, 5, 0)))));
    for bits in [1, 6] {
        assert_eq!(signal(cpu, &on_client, bits, 3), Ok(None));
    }
    let waited = wait(cpu, &on_client, 3, 3);
    assert_eq!(waited, Ok(Some(results(TIMEOUT, 0, 0))));
    let waited = wait(cpu, &on_client, 4, 3);
    assert_eq!(waited, Ok(Some(results(SUCCESS, 7, 0))));
    assert_eq!(wait(cpu, &on_client, 0, 3), Ok(None));
    assert_eq!(run(cpu, 3), Some(server.slot));
}

/// Each expiry ends the first wait of the deadline table, at its deadline and not
/// before it, whatever the wait is on, and makes the thread ready. The signal
/// after them finds no waiter.
#[test]
fn an_expiry_ends_the_first_wait_at_its_deadline() {
    let cpu = &mut boot(5);
    let ([server, client], [on_server, on_client]) = holders(cpu);
    assert_eq!(wait(cpu, &on_server, 6, 1), Ok(None));
    assert_eq!(run(cpu, 1), Some(client.slot));
    assert_eq!(wait_set(cpu, &on_client, 1, 4, 2), Ok(None));
    let timeout = results(TIMEOUT, 0, 0);
    for (now, thread) in [(3, None), (4, Some(client)), (5, None), (6, Some(server))] {
        let expired = expire(cpu, now);
        assert_eq!(expired, Ok(thread.map(|thread| (thread, timeout))));
        let before = snapshot(cpu);
        assert_eq!(expire(cpu, now), Ok(None));
        assert!(snapshot(cpu) == before, "an expiry of no wait at {now}");
    }
    assert_eq!(run(cpu, 6), Some(server.slot));
    assert_eq!(signal(cpu, &on_server, 3, 7), Ok(None));
    assert_eq!(
        wait(cpu, &on_server, 9, 7),
        Ok(Some(results(SUCCESS, 3, 0)))
    );
    // The client joined the run queue of its class after the third thread, which
    // is ready since 0.
    let (ready, _) = cpu.queues.ready(Class::Interactive);
    assert_eq!(ready, [2, client.slot]);
}

/// A signal ends a wait on a wait set with the position of the notification, and
/// leaves the bits, so a wait on another set reports them at once and a wait on
/// the notification takes them. A registration stays after the wait, and after
/// one whose deadline has passed: its position is occupied and its notification
/// has no second one.
#[test]
fn a_signal_reports_its_position_to_a_wait_set() {
    let cpu = &mut boot(5);
    let ([server, client], [on_server, on_client]) = holders(cpu);
    assert_eq!(wait_set(cpu, &on_server, 3, 0, 1), Ok(None));
    // Refused at the block, after the registration in the same write set.
    refused(cpu, IDLE, |cpu| wait_set(cpu, &on_client, 1, 0, 1));
    assert_eq!(run(cpu, 1), Some(client.slot));
    let woken = signal(cpu, &on_client, 8, 2);
    assert_eq!(woken, Ok(Some((server, results(SUCCESS, 1 << 3, 0)))));
    let reported = wait_set(cpu, &on_client, 0, 0, 2);
    assert_eq!(reported, Ok(Some(results(SUCCESS, 1, 0))));
    let taken = wait(cpu, &on_client, 0, 2);
    assert_eq!(taken, Ok(Some(results(SUCCESS, 8, 0))));
    assert_eq!(wait(cpu, &on_client, 0, 3), Ok(None));
    assert_eq!(run(cpu, 3), Some(server.slot));
    let refusals = [
        (4, RigError::InvalidPosition),
        (0, RigError::DuplicateSource),
        (3, RigError::PositionOccupied),
    ];
    for (position, error) in refusals {
        refused(cpu, error, |cpu| wait_set(cpu, &on_server, position, 0, 4));
    }
    // The last generation refuses a wait that would block, and with it the
    // registration, so the position is free afterwards.
    let cpu = &mut boot(5);
    let (_, [on_server, _]) = holders(cpu);
    let thread = on_server.caller.thread;
    cpu.state.waits.set_generation(thread, u64::MAX);
    refused(cpu, RigError::Excluded, |cpu| {
        wait_set(cpu, &on_server, 2, 0, 1)
    });
    let passed = wait_set(cpu, &on_server, 2, 1, 1);
    assert_eq!(passed, Ok(Some(results(TIMEOUT, 0, 0))));
    refused(cpu, RigError::PositionOccupied, |cpu| {
        wait_set(cpu, &on_server, 2, 0, 1)
    });
}

/// A pair gets one notification. A refusal discards the whole write set, also the
/// capability of the server when that of the client is refused after it, so the
/// next pair finds every slot free.
#[test]
fn a_refused_notification_leaves_no_capability() {
    let cpu = &mut boot(5);
    let [first, second, _] = threads(cpu);
    let pairs = [(first, second), (second, first), (first, first)];
    let [one, two, three] =
        pairs.map(|(server, client)| create(cpu, server, client, BADGE).expect("a pair"));
    let taken = RigError::Capability(CapabilityError::SlotOccupied);
    create_notification(cpu, &one).expect("a notification");
    // The table of the server has room, and that of the client has none.
    let mixed = Pair {
        client: one.client,
        ..two
    };
    for pair in [&one, &mixed, &one] {
        refused(cpu, taken, |cpu| create_notification(cpu, pair));
    }
    create_notification(cpu, &two).expect("the other notification");
    let full = RigError::Objects(ObjectError::PoolExhausted);
    refused(cpu, full, |cpu| create_notification(cpu, &three));
    // A table without the slot of the capability.
    let cpu = &mut boot(4);
    let [server, client, _] = threads(cpu);
    let pair = create(cpu, server, client, BADGE).expect("a pair");
    refused(cpu, SLOT, |cpu| create_notification(cpu, &pair));
}
