//! The host test of the empty staging record.
//!
//! Feature: krepi.kernel.root

extern crate std;

use super::*;
use std::format;

/// The empty record has 0 in every number and `false` in both marks, so a
/// record of zeroed storage is the empty one. The fields are compared one by
/// one, since the bytes between them hold no value; a new field does not
/// compile here. The tests of the crate root hold that the access and the
/// source of the mappings of an empty root plan are the first of their
/// enumerations, which are 0 as well.
#[test]
fn an_empty_record_is_a_record_of_zeroed_storage() {
    let Staging {
        cursor,
        staged,
        plan,
    } = Staging::EMPTY;
    let Cursor {
        active,
        plan: root,
        mapping,
        page,
        private_base,
        bundle_base,
        thread,
    } = cursor;
    assert_eq!((active, staged), (false, false));
    let numbers = (mapping, page, private_base, bundle_base);
    let shown = format!("{root:?} {numbers:?} {thread:?} {plan:?}");
    // The plan of a root has 36 numbers, a reference 3 and that of an image 44.
    assert_eq!(shown.matches('0').count(), 36 + 4 + 3 + 44, "{shown}");
    assert!(!shown.contains(|digit: char| ('1'..='9').contains(&digit)));
}
