//! The test composition of the capability tables: six functions that
//! compose the entries of the objects and capabilities components for test
//! images of QEMU virt, a process with the capability to itself, the lookup,
//! a derivation, the close and one call of a revocation, each write with the
//! write-back or the discard of its write set, and the lookup of the two
//! capabilities that the boot of the root installs, on the kernel root.
//!
//! Feature: krepi.kernel.capabilities
//!
//! Only the test images of the object table and of the boot of the root call
//! the module, while the core
//! composes these entries in the boot of the root alone; no production code
//! calls it, and it is
//! removed once the modules `creation` and `dispatch` compose them. The
//! module is in layer 5 of the core: it refers to `objects`,
//! `capabilities` and the kernel root. It is outside the roles of the
//! provable Rust subset, and
//! it keeps the mechanical checks of the subset, as every listed file does;
//! its functions are rows of the capabilities contract's entry points and
//! open obligations. Its value types are its own, a handle and a slot are
//! integers and the error is that of the capabilities component, so that no
//! `pub(crate)` type of another module leaves the core.
//!
//! The image holds [`Buffers`], the write-set buffer and the audit counters
//! of its CPU, in a zeroed static, which is an empty buffer and counters of
//! 0, and lends it by `&mut` with the tables and the object table to one
//! function at a time. Each function that writes makes one write set, as the
//! capabilities component asks of a composer: it writes the buffer back and
//! then the changed counts when every entry has passed, and otherwise
//! discards the buffer and drops the changed counts, so both are empty
//! between two calls. The largest write set, that of a step of a revocation,
//! is within the capacity of the buffer. The write-back increases the audit
//! counters; the objects contract publishes them by a Release store for a
//! reader on another CPU, which one CPU does not have, so the module makes
//! none.
//!
//! [`root`] is not the boot of the root of the creation contract, which
//! occupies the root's process and thread in the control class, charges the
//! pair to the kernel domain, writes the root's starting limits and installs
//! a capability to each of the two, among its other steps. It occupies one
//! process slot of the ordinary range for the kernel domain and installs the
//! capability of the process to itself. So the process has no thread, the
//! kernel domain counts no usage for it, and its quota record starts as
//! `ObjectTable::occupy` leaves it: the limit of the capability slots is the
//! size of its table, and that of every item that a creator splits is 0.

#[cfg(test)]
mod tests;

use crate::KernelRoot;
use crate::capabilities::{CapabilityError, Handle, RevokeResult, Rights, Tables};
use crate::objects::{
    AllocClass, Audit, FaultPoint, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Pool, WriteKey,
    WriteSet,
};

/// Every right of a capability to a process: OBSERVE, CONTROL, GRANT, REVOKE
/// and CREATE.
const EVERY_RIGHT: u64 = 31;

/// The handles of the two capabilities that the boot of the root installs:
/// `0@1`, that of the root to itself, with every right to a process, and
/// `1@1`, that to its thread, with every right to a thread, those but CREATE.
const ROOT_HANDLES: [(u64, ObjectKind, u8); 2] = [
    (1 << 16, ObjectKind::Process, 31),
    ((1 << 16) | 1, ObjectKind::Thread, 15),
];

/// The write-set buffer and the audit counters of the CPU, which the test
/// image lends to the functions of this module. Its fields are private, and
/// the layout is that of C: zeroed storage holds an empty buffer, as the
/// objects component states for its buffer, and audit counters of 0, which
/// hold integers alone.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
}

/// A process: the pool number, the slot number and the generation of its
/// reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Process {
    /// The number of the process pool.
    pub pool: u64,
    /// The number of the slot.
    pub slot: u32,
    /// The generation.
    pub generation: u64,
}

/// `root(pool)`: a new process in the lowest free slot of the ordinary range
/// of the process pool, whose number is `pool`, with the capability to itself
/// in slot 0 of its table, with every right; the process and the handle of
/// the capability, or the first error, such as `PoolExhausted` of the objects
/// component without a free slot.
pub fn root(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    pool: u64,
) -> Result<(Process, u64), CapabilityError> {
    let made = occupy(tables, table, &mut buffers.buffer, pool);
    finish(tables, table, buffers, made)
}

/// `lookup(caller, handle)`: whether the handle names a usable capability to
/// a process with OBSERVE in the table of the process `caller`, or the error
/// of `Tables::lookup`. It writes nothing.
pub fn lookup(
    tables: &Tables,
    table: &ObjectTable<'_>,
    caller: Process,
    handle: u64,
) -> Result<(), CapabilityError> {
    let (caller, handle) = (reference(caller), Handle(handle));
    let (kind, rights) = (ObjectKind::Process, Rights::OBSERVE);
    let found = tables.lookup(table, caller, handle, kind, rights);
    found.map(|_| ())
}

/// `derive(caller, source, slot)`: a child of the capability that the handle
/// `source` names in the table of the process, with every right and no badge,
/// in the slot `slot` of the same table, and its handle, or the error of
/// `Tables::derive`.
pub fn derive(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    caller: Process,
    source: u64,
    slot: u64,
) -> Result<u64, CapabilityError> {
    let (caller, source) = (reference(caller), Handle(source));
    let buffer = &mut buffers.buffer;
    let derived = tables.derive(table, buffer, caller, source, EVERY_RIGHT, slot, 0);
    finish(tables, table, buffers, derived).map(|handle| handle.0)
}

/// `close(caller, handle)`: deletes the capability that the handle names in
/// the table of the process, or gives the error of `Tables::close`.
pub fn close(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    caller: Process,
    handle: u64,
) -> Result<(), CapabilityError> {
    let buffer = &mut buffers.buffer;
    let closed = tables.close(table, buffer, reference(caller), Handle(handle));
    finish(tables, table, buffers, closed)
}

/// `revoke(caller, handle)`: one call of `Tables::revoke` for the capability
/// that the handle names in the table of the process, the pending transition
/// or one step. It gives whether the revocation is complete, and when it is
/// not, the same call goes on with it; or the error of `Tables::revoke`.
pub fn revoke(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    caller: Process,
    handle: u64,
) -> Result<bool, CapabilityError> {
    let buffer = &mut buffers.buffer;
    let revoked = tables.revoke(table, buffer, reference(caller), Handle(handle));
    finish(tables, table, buffers, revoked).map(|result| result == RevokeResult::Complete)
}

/// `lookup_root(root, process)`: on the kernel root, whether each of the two
/// handles that the boot of the root fixes names the capability of that boot in
/// the table of the process: `0@1` one to the process itself, with every right
/// to a process, and `1@1` one to a thread of the process, with every right to
/// a thread. It writes nothing.
pub fn lookup_root(root: &mut KernelRoot<'_>, process: Process) -> [bool; 2] {
    let caller = reference(process);
    let [own, thread] = ROOT_HANDLES.map(|(handle, kind, rights)| {
        let (handle, rights) = (Handle(handle), Rights(rights));
        let found = root
            .capabilities
            .lookup(&root.objects, caller, handle, kind, rights);
        found.ok().map(|found| found.object)
    });
    let owner = thread.and_then(|thread| root.slots.processes[thread.slot as usize]);
    [own == Some(caller), owner == Some(caller)]
}

/// The reference of the process.
fn reference(process: Process) -> ObjectRef {
    ObjectRef {
        pool: process.pool,
        slot: process.slot,
        generation: process.generation,
    }
}

/// The entries of [`root`], on the copies of the buffer.
fn occupy(
    tables: &mut Tables,
    table: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    pool: u64,
) -> Result<(Process, u64), CapabilityError> {
    let object = CapabilityError::Object;
    let slot = table.choose(pool, AllocClass::Ordinary).map_err(object)?;
    for key in [
        WriteKey::Slot(Pool::Process, slot),
        WriteKey::Counts(Pool::Process),
    ] {
        buffer.stage(table, key).map_err(object)?;
    }
    let process = table
        .occupy(buffer, pool, slot, ObjectOwner::Kernel)
        .map_err(object)?;
    let handle = tables.install(
        table,
        buffer,
        process,
        0,
        ObjectKind::Process,
        process,
        EVERY_RIGHT,
        0,
    )?;
    let process = Process {
        pool: process.pool,
        slot: process.slot,
        generation: process.generation,
    };
    Ok((process, handle.0))
}

/// The end of a write set: when its entries passed, the write-back of the
/// buffer and then of the changed counts, and their result; otherwise their
/// error, after the discard of both.
fn finish<T>(
    tables: &mut Tables,
    table: &mut ObjectTable<'_>,
    buffers: &mut Buffers,
    result: Result<T, CapabilityError>,
) -> Result<T, CapabilityError> {
    let Buffers { buffer, audit } = buffers;
    let value = match result {
        Ok(value) => value,
        Err(error) => {
            buffer.discard();
            tables.drop_counts();
            return Err(error);
        }
    };
    if let Err(error) = buffer.commit(table, audit, FaultPoint::NONE) {
        tables.drop_counts();
        return Err(CapabilityError::Object(error));
    }
    tables.write_counts(table);
    Ok(value)
}
