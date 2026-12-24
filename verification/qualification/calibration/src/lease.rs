//! Leases: the handle that a holder has on a slot of a table, through
//! functions that another target proves.

use crate::handle;
use crate::table::Table;

/// Renews the lease `held`: the handle of the same slot at its next
/// generation or, when it has none left, that of the next slot of `table`
/// at the generation 0, unless every slot of the capacity is in use.
pub fn renew(table: &mut Table, held: u32) -> Option<u32> {
    if let Some(later) = handle::next(held) {
        return Some(later);
    }
    match table.alloc() {
        Some(index) => handle::encode(index, 0),
        None => None,
    }
}
