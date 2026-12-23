//! The capability side of a transfer: the check of its source and of the
//! depth of its new path at the call, the same checks at a delivery by a
//! receive, and its reservation and commit in the write set of a delivery.
//!
//! Feature: krepi.kernel.ipc
//!
//! A reservation lives only between two calls of one function here: nothing
//! can fail between it and its commit, so the module never aborts one.

use super::{IpcError, QueuedTransfer, Receiver, Transfer, checks};
use crate::capabilities::{CapabilityError, EntryRef, Handle, Rights, Tables};
use crate::objects::{ObjectRef, ObjectTable, WriteSet};
use crate::waits::DeliveryError;

/// The handle of the entry of a reference in the table of its process: the
/// slot number in the low 16 bits and the generation above them.
fn handle_of(entry: EntryRef) -> Handle {
    Handle((entry.generation << 16) | entry.slot as u64)
}

/// The process whose table holds the entry of a reference: a slot of the pool
/// of `process`, which is another process or the same.
fn process_of(process: ObjectRef, entry: EntryRef) -> ObjectRef {
    ObjectRef {
        pool: process.pool,
        slot: entry.process,
        generation: entry.epoch,
    }
}

/// The transfer that a call of the process `sender` keeps, with the entry
/// reference of its source: the lookup of the source for any kind with GRANT
/// and the requested rights. None without a transfer.
pub(super) fn source(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &WriteSet,
    sender: ObjectRef,
    transfer: Option<Transfer>,
) -> Result<Option<QueuedTransfer>, CapabilityError> {
    let Transfer {
        source,
        rights,
        mode,
    } = match transfer {
        Some(transfer) => transfer,
        None => return Ok(None),
    };
    let requested = Rights(rights as u8);
    match tables.check_source(table, buffer, sender, Handle(source), requested) {
        Ok(source) => Ok(Some(QueuedTransfer {
            source,
            rights,
            mode,
        })),
        Err(error) => Err(error),
    }
}

/// The source of the transfer of a call, an entry of its wait, or none.
pub(super) fn source_of(transfer: Option<QueuedTransfer>) -> Option<EntryRef> {
    match transfer {
        Some(queued) => Some(queued.source),
        None => None,
    }
}

/// The check of the depth of the new path of a transfer (`DepthExceeded`).
pub(super) fn depth(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &WriteSet,
    transfer: Option<QueuedTransfer>,
) -> Result<(), IpcError> {
    match transfer {
        Some(queued) => checks::slot(tables.check_depth(table, buffer, queued.source)),
        None => Ok(()),
    }
}

/// The checks that a delivery by a receive makes again for the transfer of a
/// queued call, whose receiver is of the process `receiver`. Only the release
/// of the object of the source since the call can refuse one: the caller is
/// blocked, and a revocation or a teardown ends its call first.
pub(super) fn check_again(
    tables: &Tables,
    table: &mut ObjectTable<'_>,
    buffer: &WriteSet,
    receiver: ObjectRef,
    transfer: Option<QueuedTransfer>,
) -> Result<(), DeliveryError> {
    let queued = match transfer {
        Some(queued) => queued,
        None => return Ok(()),
    };
    let sender = process_of(receiver, queued.source);
    let requested = Rights(queued.rights as u8);
    let source = handle_of(queued.source);
    match tables.check_source(table, buffer, sender, source, requested) {
        Ok(_) => {}
        Err(_) => return Err(DeliveryError::StaleReference),
    }
    match tables.check_depth(table, buffer, queued.source) {
        Ok(()) => Ok(()),
        Err(_) => Err(DeliveryError::StaleReference),
    }
}

/// The transfer of a delivery, reserved into the transfer slot of the receiver
/// and committed: the value of the handle of the received capability, 0
/// without a transfer.
pub(super) fn commit(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    transfer: Option<QueuedTransfer>,
    receiver: Receiver,
) -> Result<u64, IpcError> {
    let QueuedTransfer {
        source,
        rights,
        mode,
    } = match transfer {
        Some(queued) => queued,
        None => return Ok(0),
    };
    let process = receiver.party.process;
    let sender = process_of(process, source);
    let source = handle_of(source);
    let slot = receiver.transfer;
    let reserved = tables.reserve(table, buffer, sender, source, rights, mode, process, slot);
    match reserved {
        Ok(reservation) => checks::filled(tables.commit(table, buffer, reservation)),
        Err(error) => Err(IpcError::Capability(error)),
    }
}
