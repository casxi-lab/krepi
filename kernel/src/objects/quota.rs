//! The quota records: the check of an item, the charges and credits of the
//! two allocation classes, the split and the merge of limits between a
//! parent and its child, the root's starting limits and the usage of an
//! item.
//!
//! Feature: krepi.kernel.object-table
//!
//! Every entry checks its rule on the record before it changes it and
//! refuses a result beyond 64 bits; the sum of an ordinary usage and a
//! charge is compared with the limit as the room that the limit leaves, so
//! it never leaves 64 bits.

use super::{
    AllocClass, ITEM_CHILD_PROCESSES, ITEM_COMMITTED_PAGES, ITEM_ENDPOINTS, ITEM_LOADED_PAGES,
    ITEM_NOTIFICATIONS, ItemQuota, Limits, ObjectError, QuotaItem, QuotaRecord, SplitItem,
    item_index, split_index,
};

impl QuotaRecord {
    /// `check(item, n)`: `QuotaExceeded` when the ordinary usage of the item
    /// plus `n` exceeds its limit. It writes nothing.
    // Called by the module creation, which is planned.
    #[allow(dead_code)]
    pub(crate) fn check(&self, item: QuotaItem, n: u64) -> Result<(), ObjectError> {
        if within(self.items[item_index(item)], n) {
            Ok(())
        } else {
            Err(ObjectError::QuotaExceeded)
        }
    }

    /// `charge(item, n, class)`: adds `n` to the ordinary usage of the item,
    /// refusing with `QuotaExceeded` as `check` does, or, for the control
    /// class, to its control usage, which no limit bounds, refusing with
    /// `QuotaExceeded` a control usage that would not fit 64 bits.
    // Called by the modules creation, capabilities and vm and the boot of the
    // root, which are planned.
    #[allow(dead_code)]
    pub(crate) fn charge(
        &mut self,
        item: QuotaItem,
        n: u64,
        class: AllocClass,
    ) -> Result<(), ObjectError> {
        let index = item_index(item);
        let quota = self.items[index];
        match class {
            AllocClass::Ordinary => {
                if within(quota, n) {
                    self.items[index] = ItemQuota {
                        limit: quota.limit,
                        ordinary: quota.ordinary + n,
                        control: quota.control,
                    };
                    Ok(())
                } else {
                    Err(ObjectError::QuotaExceeded)
                }
            }
            AllocClass::Control => match quota.control.checked_add(n) {
                Some(control) => {
                    self.items[index] = ItemQuota {
                        limit: quota.limit,
                        ordinary: quota.ordinary,
                        control,
                    };
                    Ok(())
                }
                None => Err(ObjectError::QuotaExceeded),
            },
        }
    }

    /// `credit(item, n, class)`: takes `n` from the usage of the class of the
    /// item, refusing with `InvalidState` when that usage is smaller than
    /// `n`.
    // Called by the modules lifecycle, capabilities and vm, which are
    // planned.
    #[allow(dead_code)]
    pub(crate) fn credit(
        &mut self,
        item: QuotaItem,
        n: u64,
        class: AllocClass,
    ) -> Result<(), ObjectError> {
        let index = item_index(item);
        let quota = self.items[index];
        match class {
            AllocClass::Ordinary => {
                if n <= quota.ordinary {
                    self.items[index] = ItemQuota {
                        limit: quota.limit,
                        ordinary: quota.ordinary - n,
                        control: quota.control,
                    };
                    Ok(())
                } else {
                    Err(ObjectError::InvalidState)
                }
            }
            AllocClass::Control => {
                if n <= quota.control {
                    self.items[index] = ItemQuota {
                        limit: quota.limit,
                        ordinary: quota.ordinary,
                        control: quota.control - n,
                    };
                    Ok(())
                } else {
                    Err(ObjectError::InvalidState)
                }
            }
        }
    }

    /// `split(child, item, share)`: lowers this record's limit of the split
    /// item by the share and raises the child's by it, a transfer of limit
    /// and no usage of this record. It refuses with `QuotaExceeded` when the
    /// share exceeds this record's limit less its ordinary usage, and then
    /// when the child's limit would not fit 64 bits.
    // Called by the module creation, which is planned.
    #[allow(dead_code)]
    pub(crate) fn split(
        &mut self,
        child: &mut QuotaRecord,
        item: SplitItem,
        share: u64,
    ) -> Result<(), ObjectError> {
        let index = split_index(item);
        let parent = self.items[index];
        let own = child.items[index];
        if !within(parent, share) {
            return Err(ObjectError::QuotaExceeded);
        }
        let raised = match own.limit.checked_add(share) {
            Some(limit) => limit,
            None => return Err(ObjectError::QuotaExceeded),
        };
        self.items[index] = ItemQuota {
            limit: parent.limit - share,
            ordinary: parent.ordinary,
            control: parent.control,
        };
        child.items[index] = ItemQuota {
            limit: raised,
            ordinary: own.ordinary,
            control: own.control,
        };
        Ok(())
    }

    /// `merge(child)`: adds the child's limits of the five split items to
    /// this record's and leaves the child's at 0, the limits returning to the
    /// parent. It refuses with `InvalidState` while a usage, ordinary or
    /// control, of the child in one of these items is not 0, and then when a
    /// limit of this record would not fit 64 bits.
    // Called by the module lifecycle, which is planned.
    #[allow(dead_code)]
    pub(crate) fn merge(&mut self, child: &mut QuotaRecord) -> Result<(), ObjectError> {
        if holds_split_usage(child) {
            return Err(ObjectError::InvalidState);
        }
        let processes = match merged(
            self.items[ITEM_CHILD_PROCESSES],
            child.items[ITEM_CHILD_PROCESSES],
        ) {
            Some(quota) => quota,
            None => return Err(ObjectError::InvalidState),
        };
        let endpoints = match merged(self.items[ITEM_ENDPOINTS], child.items[ITEM_ENDPOINTS]) {
            Some(quota) => quota,
            None => return Err(ObjectError::InvalidState),
        };
        let notifications = match merged(
            self.items[ITEM_NOTIFICATIONS],
            child.items[ITEM_NOTIFICATIONS],
        ) {
            Some(quota) => quota,
            None => return Err(ObjectError::InvalidState),
        };
        let committed = match merged(
            self.items[ITEM_COMMITTED_PAGES],
            child.items[ITEM_COMMITTED_PAGES],
        ) {
            Some(quota) => quota,
            None => return Err(ObjectError::InvalidState),
        };
        let loaded = match merged(
            self.items[ITEM_LOADED_PAGES],
            child.items[ITEM_LOADED_PAGES],
        ) {
            Some(quota) => quota,
            None => return Err(ObjectError::InvalidState),
        };
        self.items[ITEM_CHILD_PROCESSES] = processes;
        self.items[ITEM_ENDPOINTS] = endpoints;
        self.items[ITEM_NOTIFICATIONS] = notifications;
        self.items[ITEM_COMMITTED_PAGES] = committed;
        self.items[ITEM_LOADED_PAGES] = loaded;
        child.items[ITEM_CHILD_PROCESSES] = no_limit(child.items[ITEM_CHILD_PROCESSES]);
        child.items[ITEM_ENDPOINTS] = no_limit(child.items[ITEM_ENDPOINTS]);
        child.items[ITEM_NOTIFICATIONS] = no_limit(child.items[ITEM_NOTIFICATIONS]);
        child.items[ITEM_COMMITTED_PAGES] = no_limit(child.items[ITEM_COMMITTED_PAGES]);
        child.items[ITEM_LOADED_PAGES] = no_limit(child.items[ITEM_LOADED_PAGES]);
        Ok(())
    }

    /// `start_root(limits)`: writes the root's starting limits of the five
    /// split items into the record, after `occupy` has set its starting
    /// state. It refuses with `InvalidState` unless the limit and both usages
    /// of each of the five items are 0.
    // Called by the boot of the root, which is planned.
    #[allow(dead_code)]
    pub(crate) fn start_root(&mut self, limits: Limits) -> Result<(), ObjectError> {
        if !split_items_clear(self) {
            return Err(ObjectError::InvalidState);
        }
        self.items[ITEM_CHILD_PROCESSES] = only_limit(limits.child_processes);
        self.items[ITEM_ENDPOINTS] = only_limit(limits.endpoints);
        self.items[ITEM_NOTIFICATIONS] = only_limit(limits.notifications);
        self.items[ITEM_COMMITTED_PAGES] = only_limit(limits.committed_pages);
        self.items[ITEM_LOADED_PAGES] = only_limit(limits.loaded_pages);
        Ok(())
    }

    /// `usage(item)`: the limit, the ordinary usage and the control usage of
    /// the item. It writes nothing.
    // Called by the modules creation and lifecycle, which are planned.
    #[allow(dead_code)]
    pub(crate) fn usage(&self, item: QuotaItem) -> ItemQuota {
        self.items[item_index(item)]
    }
}

/// Whether the ordinary usage of the item plus `n` is at most its limit,
/// compared exactly.
fn within(quota: ItemQuota, n: u64) -> bool {
    quota.ordinary <= quota.limit && n <= quota.limit - quota.ordinary
}

/// Whether the record counts a usage, ordinary or control, of one of the
/// five split items.
fn holds_split_usage(record: &QuotaRecord) -> bool {
    used(record.items[ITEM_CHILD_PROCESSES])
        || used(record.items[ITEM_ENDPOINTS])
        || used(record.items[ITEM_NOTIFICATIONS])
        || used(record.items[ITEM_COMMITTED_PAGES])
        || used(record.items[ITEM_LOADED_PAGES])
}

/// Whether the item counts a usage, ordinary or control.
fn used(quota: ItemQuota) -> bool {
    quota.ordinary != 0 || quota.control != 0
}

/// Whether the limit and both usages of each of the five split items of the
/// record are 0.
fn split_items_clear(record: &QuotaRecord) -> bool {
    clear(record.items[ITEM_CHILD_PROCESSES])
        && clear(record.items[ITEM_ENDPOINTS])
        && clear(record.items[ITEM_NOTIFICATIONS])
        && clear(record.items[ITEM_COMMITTED_PAGES])
        && clear(record.items[ITEM_LOADED_PAGES])
}

/// Whether the limit and both usages of the item are 0.
fn clear(quota: ItemQuota) -> bool {
    quota.limit == 0 && quota.ordinary == 0 && quota.control == 0
}

/// The parent's item with the child's limit added to its limit, or none
/// when the sum does not fit 64 bits.
fn merged(parent: ItemQuota, child: ItemQuota) -> Option<ItemQuota> {
    match parent.limit.checked_add(child.limit) {
        Some(limit) => Some(ItemQuota {
            limit,
            ordinary: parent.ordinary,
            control: parent.control,
        }),
        None => None,
    }
}

/// The item with its limit set to 0.
fn no_limit(quota: ItemQuota) -> ItemQuota {
    ItemQuota {
        limit: 0,
        ordinary: quota.ordinary,
        control: quota.control,
    }
}

/// The item of the limit with both usages 0.
fn only_limit(limit: u64) -> ItemQuota {
    ItemQuota {
        limit,
        ordinary: 0,
        control: 0,
    }
}
