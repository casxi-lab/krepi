//! The counts of capabilities: the counts that the write set in progress
//! changes, their write in place after the write-back, and the query of the
//! count of an object.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The write entries read a count with the changes of the write set in
//! progress and add the changed count to them, since the buffer copies no
//! count and the count in the table changes only after the write-back.

use super::reads::is_pool_error;
use super::{CapabilityError, Change, Changes, of_object};
use crate::objects::{ObjectError, ObjectTable, Pool, Slot, WRITE_SET_CAPACITY};

/// The pools, and so the results that [`found`] takes.
const POOLS: usize = 6;

/// The value of the places that hold no changed count.
const UNUSED: Change = Change {
    pool: Pool::Process,
    slot: 0,
    count: 0,
};

/// No changed count.
pub(super) const NO_CHANGES: Changes = Changes {
    items: [UNUSED; WRITE_SET_CAPACITY],
    len: 0,
};

/// The count of slot `slot` of the pool as the write set in progress leaves
/// it: its changed count, or the count `stored` of the table, 0 for none.
pub(super) fn current(changes: &Changes, pool: Pool, slot: u32, stored: Option<u64>) -> u64 {
    match position(changes, pool, slot) {
        Some(index) => changes.items[index].count,
        None => match stored {
            Some(count) => count,
            None => 0,
        },
    }
}

/// Makes `count` the count of slot `slot` of the pool after the write set.
/// It fails with `WriteSetFull` for a new slot when every place holds a
/// changed count, which the write set of a buffer never reaches, since each
/// slot with a changed count is staged in the buffer.
pub(super) fn change(
    changes: &mut Changes,
    pool: Pool,
    slot: u32,
    count: u64,
) -> Result<(), CapabilityError> {
    match position(changes, pool, slot) {
        Some(index) => {
            changes.items[index].count = count;
            Ok(())
        }
        None => {
            if changes.len >= WRITE_SET_CAPACITY {
                return Err(CapabilityError::Object(ObjectError::WriteSetFull));
            }
            changes.items[changes.len] = Change { pool, slot, count };
            changes.len += 1;
            Ok(())
        }
    }
}

/// The index of the changed count of slot `slot` of the pool, or none.
fn position(changes: &Changes, pool: Pool, slot: u32) -> Option<usize> {
    let mut index = 0;
    while index < changes.len && index < WRITE_SET_CAPACITY {
        if names(changes.items[index], pool, slot) {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// Whether the changed count is that of slot `slot` of the pool.
fn names(change: Change, pool: Pool, slot: u32) -> bool {
    pool_number(change.pool) == pool_number(pool) && change.slot == slot
}

/// The number of a pool in the order of [`Pool`], by which two pools are
/// compared.
fn pool_number(pool: Pool) -> u8 {
    match pool {
        Pool::Process => 0,
        Pool::Thread => 1,
        Pool::Endpoint => 2,
        Pool::Notification => 3,
        Pool::DeviceDirectory => 4,
        Pool::DeviceGrant => 5,
    }
}

/// The body of `write_counts`: each changed count in place.
pub(super) fn write(changes: &Changes, table: &mut ObjectTable<'_>) {
    let mut index = 0;
    while index < changes.len && index < WRITE_SET_CAPACITY {
        let change = changes.items[index];
        table.set_capability_count(change.pool, change.slot, change.count);
        index += 1;
    }
}

/// The count of an object of the table, 0 for none, or the error of its
/// resolution.
pub(super) fn read(
    resolved: Result<Slot, ObjectError>,
    stored: Option<u64>,
) -> Result<u64, ObjectError> {
    match resolved {
        Ok(_) => match stored {
            Some(count) => Ok(count),
            None => Ok(0),
        },
        Err(error) => Err(error),
    }
}

/// The body of `count` on the results of [`read`] for the kind of each pool:
/// that of the pool whose number the reference has, whose resolution alone
/// does not refuse the pool, and `WrongPool` when no pool has it.
pub(super) fn found(results: [Result<u64, ObjectError>; POOLS]) -> Result<u64, CapabilityError> {
    let mut index = 0;
    while index < POOLS {
        if !refuses_pool(results[index]) {
            return answer(results[index]);
        }
        index += 1;
    }
    Err(CapabilityError::WrongPool)
}

/// Whether the result is the refusal of the pool of the reference.
fn refuses_pool(result: Result<u64, ObjectError>) -> bool {
    match result {
        Ok(_) => false,
        Err(error) => is_pool_error(error),
    }
}

/// A result with its error as the entries return it.
fn answer(result: Result<u64, ObjectError>) -> Result<u64, CapabilityError> {
    match result {
        Ok(count) => Ok(count),
        Err(error) => Err(of_object(error)),
    }
}
