//! The write-set buffer: staging the items of a write set, writing them
//! back with the audit counts, discarding them, finding the copy of a key,
//! reading the copy of a slot, and reading and replacing the copy of a
//! capability entry and of a quota record.
//!
//! Feature: krepi.kernel.object-table
//!
//! The keys of a buffer are distinct, so the write-back stores them in any
//! order with the same result; it stores them in the order of the buffer.
//! The buffer is empty after `commit` and `discard`, whatever their outcome.

use super::table::{TableView, item, slot_copy};
use super::{
    Audit, CapabilityEntry, FaultPoint, ObjectError, ObjectTable, Pool, QuotaRecord, Slot,
    WRITE_SET_CAPACITY, WriteCopy, WriteKey, WriteSet, same_pool,
};

impl WriteSet {
    /// `stage(key)`: copies the item of the key from the table into the
    /// buffer. It keeps the first copy of a key that the buffer holds
    /// already, and refuses a new key in a buffer of `WRITE_SET_CAPACITY`
    /// items with `WriteSetFull`; it checks the room before it copies. A key
    /// of another component, a slot beyond its pool and an entry beyond the
    /// tables are staged without a copy. It writes nothing into the table.
    // Called by the entries of the core that change more than one item,
    // which are planned.
    #[allow(dead_code)]
    pub(crate) fn stage(
        &mut self,
        table: &ObjectTable<'_>,
        key: WriteKey,
    ) -> Result<(), ObjectError> {
        self.stage_in(table.view(), key)
    }

    /// `commit(point)`: writes every copy of the buffer back into the table,
    /// increases the audit counters `audit` of the executing CPU for each copy
    /// of an allocated slot over a free one and each copy of a free or retired
    /// slot over an allocated one, and empties the buffer. At an armed
    /// fault-injection point of a test build it writes nothing, empties the
    /// buffer and gives `InjectedFault`; [`FaultPoint::NONE`] never fails.
    // Called by the entries of the core that change more than one item,
    // which are planned.
    #[allow(dead_code)]
    pub(crate) fn commit(
        &mut self,
        table: &mut ObjectTable<'_>,
        audit: &mut Audit,
        point: FaultPoint,
    ) -> Result<(), ObjectError> {
        if point.armed {
            self.len = 0;
            return Err(ObjectError::InjectedFault);
        }
        self.write_back(table, audit);
        self.len = 0;
        Ok(())
    }

    /// `discard()`: empties the buffer without a write.
    // Called by the entries of the core that change more than one item,
    // which are planned.
    #[allow(dead_code)]
    pub(crate) fn discard(&mut self) {
        self.len = 0;
    }

    /// `entry(process, slot)`: the copy of entry `slot` of the capability
    /// table of process slot `process` that the buffer holds, or none when
    /// it holds no copy of that entry. It writes nothing.
    // Called by the module capabilities, which is planned.
    #[allow(dead_code)]
    pub(crate) fn entry(&self, process: u32, slot: u32) -> Option<CapabilityEntry> {
        match self.position(WriteKey::Entry(process, slot)) {
            Some(at) => entry_copy(self.copies[at]),
            None => None,
        }
    }

    /// `set_entry(process, slot, entry)`: replaces the copy of that entry
    /// that the buffer holds with `entry`, or changes nothing and gives
    /// `InvalidState` when it holds none.
    // Called by the module capabilities, which is planned.
    #[allow(dead_code)]
    pub(crate) fn set_entry(
        &mut self,
        process: u32,
        slot: u32,
        entry: CapabilityEntry,
    ) -> Result<(), ObjectError> {
        match self.position(WriteKey::Entry(process, slot)) {
            Some(at) => match entry_copy(self.copies[at]) {
                Some(_) => {
                    self.copies[at] = WriteCopy::Entry(entry);
                    Ok(())
                }
                None => Err(ObjectError::InvalidState),
            },
            None => Err(ObjectError::InvalidState),
        }
    }

    /// `slot(pool, slot)`: the copy of slot `slot` of the pool that the
    /// buffer holds, or none when it holds no copy of that slot. It writes
    /// nothing.
    pub(crate) fn slot(&self, pool: Pool, slot: u32) -> Option<Slot> {
        match self.position(WriteKey::Slot(pool, slot)) {
            Some(index) => slot_copy(self.copies[index]),
            None => None,
        }
    }

    /// `record(key)`: the quota record in the copy of `key` that the buffer
    /// holds, the record of a slot or that of the kernel domain, or none when
    /// it holds no copy with a record. It writes nothing.
    pub(crate) fn record(&self, key: WriteKey) -> Option<QuotaRecord> {
        match self.position(key) {
            Some(index) => record_copy(self.copies[index]),
            None => None,
        }
    }

    /// `set_record(key, record)`: replaces the quota record in the copy of
    /// `key` that the buffer holds with `record`, leaving the state and the
    /// generation of a slot as they are, or changes nothing and gives
    /// `InvalidState` when it holds no copy with a record.
    pub(crate) fn set_record(
        &mut self,
        key: WriteKey,
        record: QuotaRecord,
    ) -> Result<(), ObjectError> {
        match self.position(key) {
            Some(index) => match with_record(self.copies[index], record) {
                Some(copy) => {
                    self.copies[index] = copy;
                    Ok(())
                }
                None => Err(ObjectError::InvalidState),
            },
            None => Err(ObjectError::InvalidState),
        }
    }

    /// The body of `stage` on the view of the table, which holds its checks.
    fn stage_in(&mut self, view: TableView<'_>, key: WriteKey) -> Result<(), ObjectError> {
        match self.position(key) {
            Some(_) => return Ok(()),
            None => {}
        }
        if self.len >= WRITE_SET_CAPACITY {
            return Err(ObjectError::WriteSetFull);
        }
        self.copies[self.len] = item(view, key);
        self.keys[self.len] = key;
        self.len += 1;
        Ok(())
    }

    /// The index of the key in the buffer, or none.
    pub(super) fn position(&self, key: WriteKey) -> Option<usize> {
        let mut index = 0;
        while index < self.len && index < WRITE_SET_CAPACITY {
            if same_key(self.keys[index], key) {
                return Some(index);
            }
            index += 1;
        }
        None
    }

    /// Writes back every copy of the buffer, in its order, with its audit
    /// counts.
    fn write_back(&self, table: &mut ObjectTable<'_>, audit: &mut Audit) {
        let mut index = 0;
        while index < self.len && index < WRITE_SET_CAPACITY {
            table.store(audit, self.keys[index], self.copies[index]);
            index += 1;
        }
    }
}

/// Whether the two keys are the same, compared field by field.
fn same_key(a: WriteKey, b: WriteKey) -> bool {
    match a {
        WriteKey::Slot(pool, slot) => match b {
            WriteKey::Slot(other, other_slot) => same_pool(pool, other) && slot == other_slot,
            _ => false,
        },
        WriteKey::Counts(pool) => match b {
            WriteKey::Counts(other) => same_pool(pool, other),
            _ => false,
        },
        WriteKey::Kernel => match b {
            WriteKey::Kernel => true,
            _ => false,
        },
        WriteKey::Other(number) => match b {
            WriteKey::Other(other) => number == other,
            _ => false,
        },
        WriteKey::Entry(process, slot) => match b {
            WriteKey::Entry(other, other_slot) => process == other && slot == other_slot,
            _ => false,
        },
    }
}

/// The entry of a copy of a capability entry, or none for another copy.
fn entry_copy(copy: WriteCopy) -> Option<CapabilityEntry> {
    match copy {
        WriteCopy::Entry(entry) => Some(entry),
        _ => None,
    }
}

/// The quota record of a copy of a slot or of the copy of the record of the
/// kernel domain, or none for another copy.
fn record_copy(copy: WriteCopy) -> Option<QuotaRecord> {
    match copy {
        WriteCopy::Slot(slot) => Some(slot.record),
        WriteCopy::Record(record) => Some(record),
        _ => None,
    }
}

/// A copy of a slot or of the record of the kernel domain with `record` as
/// its quota record and nothing else changed, or none for another copy.
fn with_record(copy: WriteCopy, record: QuotaRecord) -> Option<WriteCopy> {
    match copy {
        WriteCopy::Slot(slot) => Some(WriteCopy::Slot(Slot {
            state: slot.state,
            generation: slot.generation,
            record,
        })),
        WriteCopy::Record(_) => Some(WriteCopy::Record(record)),
        _ => None,
    }
}
