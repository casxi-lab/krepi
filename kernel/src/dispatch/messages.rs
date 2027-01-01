//! What the operations of the modules `ipc` and `waits` take from the dispatch
//! beside their entries: for `call` its transfer, from two registers, and for `call`
//! and `receive` whether the endpoint is served; for `wait_set_add` and
//! `wait_set_wait` the checks that the module `ipc` makes of an endpoint in a wait
//! set; and the `close` of a capability, which ends a call when it deletes the reply
//! capability of that call.
//!
//! Feature: krepi.kernel.dispatch

use super::operations::{self, Ending, NO_RESULTS};
use super::{Cpu, Status, status};
use crate::capabilities::{Handle, Rights, Tables, TransferMode};
use crate::ipc::{self, Ipc, IpcCopies, Transfer};
use crate::lifecycle::is_alive;
use crate::objects::{ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Occupant, Pool};
use crate::waits::{self, Party, WAIT_SET_SOURCES};
use crate::{CallTables, SlotTables, process_of};

/// The bit of `rights_and_mode` with which a call moves the source of its transfer
/// and does not copy it.
const TRANSFER_MOVE: u64 = 1 << 32;

/// The transfer that the registers `source` and `rights_and_mode` of a call name:
/// none when both are 0. The bits beside [`TRANSFER_MOVE`] are the rights, which the
/// call checks, a mask of 0 and bits that no right has among them.
pub(super) fn transfer_of(source: u64, rights_and_mode: u64) -> Option<Transfer> {
    let rights = rights_and_mode & !TRANSFER_MOVE;
    let mode = if rights == rights_and_mode {
        TransferMode::Copy
    } else {
        TransferMode::Move
    };
    if source == 0 && rights_and_mode == 0 {
        None
    } else {
        Some(Transfer {
            source,
            rights,
            mode,
        })
    }
}

/// Whether the endpoint that the handle names in the table of `process`, for an
/// operation that needs `right`, is served: its bound thread is live, and the process
/// that owns it and that of the thread are alive. The thread is resolved before its
/// process is read, since its slot may hold a thread of another process. It is false
/// when the lookup fails, which the operation makes again and whose error it gives. It
/// writes nothing.
pub(super) fn served(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    slots: &SlotTables,
    ipc: &Ipc,
    copies: &IpcCopies,
    process: ObjectRef,
    handle: u64,
    right: Rights,
) -> bool {
    let (handle, kind) = (Handle(handle), ObjectKind::Endpoint);
    match tables.lookup(objects, process, handle, kind, right) {
        Ok(found) => {
            let bound = ipc::bound_thread(ipc, copies, found.object);
            let server = match objects.resolve(bound, ObjectKind::Thread) {
                Ok(_) => process_of(&slots.processes, bound),
                Err(_) => None,
            };
            let owner = match objects.occupant(Pool::Endpoint, found.object.slot) {
                Some(Occupant { owner, .. }) => owner,
                None => ObjectOwner::Kernel,
            };
            match (owner, server) {
                (ObjectOwner::Process(owner), Some(server)) => {
                    let records = &slots.records;
                    is_alive(objects, records, owner) && is_alive(objects, records, server)
                }
                _ => false,
            }
        }
        Err(_) => false,
    }
}

/// `close`, on the copies. The deletion of a reply capability ends its call in the
/// same write set. The caller of the call and the generation of the reply are read
/// before it, by the lookup of a reply; a capability that this lookup refuses has no
/// call to end.
pub(super) fn close(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    process: ObjectRef,
    handle: Handle,
    now: u64,
) -> Result<Ending, Status> {
    let (kind, buffer) = (ObjectKind::Reply, &mut cpu.buffers.buffer);
    let reply = tables.lookup(objects, process, handle, kind, Rights::REPLY);
    match (tables.close(objects, buffer, process, handle), reply) {
        (Ok(()), Ok(reply)) => {
            let (caller, generation) = (reply.object, reply.badge);
            let (ipc, copies, waits) = (&calls.ipc, &mut cpu.working.ipc, &calls.waits);
            let (w_copies, queues, ledger) =
                (&mut cpu.working.waits, &mut *cpu.queues, &mut *cpu.ledger);
            let ended = ipc::reply_deleted(
                ipc, copies, waits, w_copies, queues, ledger, objects, buffer, caller, generation,
                now,
            );
            match ended {
                Ok(_) => Ok(Ending::Success(NO_RESULTS)),
                Err(error) => Err(status::of_ipc(error)),
            }
        }
        (Ok(()), Err(_)) => Ok(Ending::Success(NO_RESULTS)),
        (Err(error), _) => Err(status::of_capabilities(error)),
    }
}

/// `wait_set_add`, on the copies. An endpoint is registered only for its bound thread.
pub(super) fn wait_set_add(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    caller: Party,
    position: u64,
    handle: u64,
) -> Result<Ending, Status> {
    let (ipc, waits, working) = (&calls.ipc, &calls.waits, &mut *cpu.working);
    match waits::check_source(tables, objects, caller, position, handle) {
        Ok(source) => {
            let (copies, thread) = (&working.ipc, caller.thread);
            let checked = match source.endpoint() {
                Some(endpoint) => ipc::check_receiver(ipc, copies, objects, endpoint, thread),
                None => Ok(()),
            };
            let (copies, buffer) = (&mut working.waits, &mut cpu.buffers.buffer);
            match checked {
                Ok(()) => operations::registered(waits::wait_set_add(
                    waits, copies, objects, buffer, caller, position, source,
                )),
                Err(error) => Err(status::of_ipc(error)),
            }
        }
        Err(error) => Err(status::of_waits(error)),
    }
}

/// `wait_set_wait`, on the copies: the caller, the current thread, blocks or gets the
/// report of its wait set at once.
pub(super) fn wait_set_wait(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    caller: Party,
    deadline: u64,
    now: u64,
) -> Result<Ending, Status> {
    let (ipc, waits, working) = (&calls.ipc, &calls.waits, &mut *cpu.working);
    let sources = waits::sources(waits, &working.waits, objects, caller);
    let queued = queued(objects, ipc, &working.ipc, sources)?;
    let (copies, buffer) = (&mut working.waits, &mut cpu.buffers.buffer);
    let waited = waits::wait_set_wait(
        waits, copies, tables, objects, buffer, caller, deadline, queued, now,
    );
    operations::waited(objects, cpu, waited, now)
}

/// Whether a call is queued on the endpoint at each position.
fn queued(
    objects: &mut ObjectTable<'_>,
    ipc: &Ipc,
    copies: &IpcCopies,
    endpoints: [Option<ObjectRef>; WAIT_SET_SOURCES],
) -> Result<[bool; WAIT_SET_SOURCES], Status> {
    let mut queued = [false; WAIT_SET_SOURCES];
    let mut position = 0;
    while position < WAIT_SET_SOURCES {
        queued[position] = has_call(objects, ipc, copies, endpoints[position])?;
        position += 1;
    }
    Ok(queued)
}

/// Whether a call is queued on the endpoint, not for none.
fn has_call(
    objects: &mut ObjectTable<'_>,
    ipc: &Ipc,
    copies: &IpcCopies,
    endpoint: Option<ObjectRef>,
) -> Result<bool, Status> {
    match endpoint {
        Some(endpoint) => match ipc::has_call(ipc, copies, objects, endpoint) {
            Ok(called) => Ok(called),
            Err(error) => Err(status::of_ipc(error)),
        },
        None => Ok(false),
    }
}
