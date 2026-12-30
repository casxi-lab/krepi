//! The host tests of the staging record on its own, and the view of it that the
//! tests of the module compare.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root

extern crate std;

use super::*;
use crate::creation::tests::Held;
use std::boxed::Box;
use std::format;

impl Staging {
    /// Every field beside the cursor. Only this test module defines it.
    /// A new field does not compile here.
    pub(crate) fn held(&self) -> Held {
        let Staging {
            cursor: _,
            staged,
            plan,
            request,
            grants,
        } = self;
        let Request {
            process_slot,
            thread_slot,
            process_mask,
            thread_mask,
            shares,
        } = *request;
        let Grants { items, count } = *grants;
        Held {
            staged: *staged,
            plan: *plan,
            request: [process_slot, thread_slot, process_mask, thread_mask],
            shares,
            grants: items.map(|grant| [grant.source, grant.rights, grant.slot]),
            count,
        }
    }

    /// Whether every number is 0 and both marks are `false`, as in a record of
    /// zeroed storage. The fields are read one by one, since the bytes between them
    /// hold no value. The tests of the crate root hold that the access and the
    /// source of the mappings of an empty root plan are the first of their
    /// enumerations, which are 0 as well. Only this test module defines it.
    pub(crate) fn is_zero(&self) -> bool {
        let Cursor {
            active,
            plan,
            mapping,
            page,
            copied,
            private_base,
            bundle_base,
            thread,
            child,
            handles,
            entry,
            frame,
        } = self.cursor;
        let objects = (thread, child, handles);
        let cursor = (
            plan,
            mapping,
            page,
            private_base,
            bundle_base,
            objects,
            entry,
            frame,
        );
        let held = self.held();
        let shown = format!("{cursor:?} {held:?}");
        // The plan of a root has 36 numbers, the rest of a cursor 14, the plan of an
        // image 44, a request 9 and the grants 13.
        let zeros = shown.matches('0').count() == 36 + 14 + 44 + 9 + 13;
        let others = shown.contains(|digit: char| ('1'..='9').contains(&digit));
        zeros && !others && !active && !copied && !held.staged
    }
}

#[test]
fn an_empty_record_is_a_record_of_zeroed_storage() {
    assert!(Staging::EMPTY.is_zero());
}

/// A place beyond the number of grants gives none, whatever lies there.
#[test]
fn a_place_beyond_the_grants_has_no_grant() {
    let mut grants = NO_GRANTS.add(1, 2, 3).expect("room");
    let rights = |grants: &Grants| [0, 3, 4].map(|index| grants.at(index).rights);
    grants.items[3] = grants.items[0];
    assert_eq!(rights(&grants), [2, 0, 0]);
    grants.count = SPAWN_GRANTS + 1;
    assert_eq!(rights(&grants), [2, 2, 0]);
}

/// A creation that begins has no grant, also in a record in which something lay
/// that no operation leaves there; and a slot without a record is answered as one
/// with an empty record, and takes nothing.
#[test]
fn a_begin_writes_the_whole_of_what_is_staged() {
    let mut slots = Box::new(SlotTables::empty());
    let grants = NO_GRANTS.add(1, 2, 3).expect("room");
    slots.staging[254].grants = grants;
    for slot in [254, 255] {
        assert!(is_empty(&slots, slot));
        assert!(grants_at(&slots, slot).is_none());
        begin(&mut slots, slot, NO_REQUEST, Plan::new(1, 0, 1));
    }
    assert!(!is_empty(&slots, 254) && is_empty(&slots, 255));
    assert_eq!(slots.staging[254].held().grants, [[0; 3]; 4]);
    assert_eq!(slots.staging[254].held().count, 0);
    for slot in [254, 255] {
        set_grants(&mut slots, slot, grants);
    }
    assert_eq!(slots.staging[254].held().count, 1);
    assert!(grants_at(&slots, 255).is_none());
}
