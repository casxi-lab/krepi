//! The staging of a segment: the plan that it leaves in the staging record of
//! its caller, a caller without a staged creation, and a write set that fails.
//! No operation begins a creation yet, so the tests stage the plan themselves.
//! The checks of a segment are tested in the module `loader`.
//!
//! Feature: krepi.kernel.dispatch

use super::*;
use crate::loader::{Accepted, Plan, validate};

/// A page of instructions at the start of the image window, from the start of
/// the image, and a page for writing after it: the arguments of two calls.
const TEXT: [u64; 5] = [0, 0x1000, 0x40_2000_0000, 0x1000, 5];
const DATA: [u64; 5] = [0x1000, 0x800, 0x40_2000_1000, 0x1000, 6];

/// The plan of an image of two pages, without a segment.
const IMAGE_PLAN: Plan = Plan::new(3, 0x7000, 0x1800);

/// The error of the check that the caller has staged a creation.
const NOT_STAGED: CreationError = CreationError::Loader(loader::Error::NotStaged);

/// The segment of the five arguments.
fn segment([offset, file_bytes, address, memory_bytes, flags]: [u64; 5]) -> loader::Segment {
    loader::Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    }
}

/// The plan of the image with these segments, as the loading component gives
/// it.
fn planned(segments: &[[u64; 5]]) -> Plan {
    segments.iter().fold(IMAGE_PLAN, |plan, arguments| {
        let step = loader::Step::Segment(segment(*arguments));
        match validate(Some(plan), step, LIMITS) {
            Ok(Accepted::Segment(next)) => next,
            other => panic!("{other:?}"),
        }
    })
}

impl Fixture {
    /// The state after the boot of the root, which has staged the image.
    fn staged() -> Fixture {
        let mut fixture = Fixture::booted();
        fixture.complete();
        staging::set_plan(fixture.root.slots, ROOT.slot, IMAGE_PLAN);
        fixture
    }

    /// Calls `spawn_segment` for the root.
    fn spawn_segment(&mut self, arguments: [u64; 5]) -> Result<(), CreationError> {
        let [offset, file, address, memory, flags] = arguments;
        let (root, buffers) = (&mut self.root, &mut self.buffers);
        spawn_segment(root, buffers, ROOT, offset, file, address, memory, flags)
    }

    /// The same call with the fault-injection point of its write set armed.
    fn spawn_segment_at_fault(&mut self, arguments: [u64; 5]) -> Option<CreationError> {
        let (root, point) = (&mut self.root, FaultPoint::armed());
        let (objects, slots) = (&mut root.objects, &mut *root.slots);
        let (buffers, segment) = (&mut self.buffers, segment(arguments));
        segments::spawn_segment(objects, root.limits, slots, buffers, ROOT, segment, point).err()
    }
}

/// Each segment comes after those that the plan holds, and nothing else of the
/// state changes.
#[test]
fn a_segment_joins_the_plan_of_its_caller_and_changes_nothing_else() {
    let mut fixture = Fixture::staged();
    let mut expected = fixture.state();
    assert_eq!(expected.plans[3], Some(IMAGE_PLAN));
    for (arguments, after) in [(TEXT, &[TEXT][..]), (DATA, &[TEXT, DATA])] {
        assert_eq!(fixture.spawn_segment(arguments), Ok(()));
        expected.plans[3] = Some(planned(after));
        assert_eq!(fixture.state(), expected);
        fixture.settled();
    }
}

/// A segment that the loading component refuses gives the error of that
/// component, here for a page that the plan has already.
#[test]
fn a_refused_segment_leaves_the_plan() {
    let mut fixture = Fixture::staged();
    assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
    let overlap = CreationError::Loader(loader::Error::Overlap);
    fixture.refuses(overlap, |f| f.spawn_segment(TEXT).err());
}

/// A caller whose record is empty has staged nothing, and neither has one
/// whose record holds a cursor, whatever the plan beside it; the end of the
/// boot empties the plan too.
#[test]
fn a_caller_without_a_staged_creation_is_refused() {
    let mut fixture = Fixture::new();
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
    assert_eq!(fixture.boots(), Ok(ROOT));
    staging::set_plan(fixture.root.slots, ROOT.slot, IMAGE_PLAN);
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
    fixture.complete();
    fixture.refuses(NOT_STAGED, |f| f.spawn_segment(TEXT).err());
}

/// A write set that fails, at its fault-injection point or for want of room in
/// the buffer, is discarded and leaves the plan, to which the same segment is
/// then added.
#[test]
fn a_failed_write_set_leaves_the_plan() {
    let mut fixture = Fixture::staged();
    let fault = CreationError::Object(ObjectError::InjectedFault);
    fixture.refuses(fault, |f| f.spawn_segment_at_fault(TEXT));
    let before = fixture.state();
    let full = CreationError::Object(ObjectError::WriteSetFull);
    let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
    // Other keys than those with which `settled` counts the items.
    for key in 64..128 {
        let staged = buffer.stage(objects, WriteKey::Other(key));
        staged.expect("room in the buffer");
    }
    assert_eq!(fixture.spawn_segment(TEXT), Err(full));
    fixture.settled();
    assert_eq!(fixture.state(), before);
    assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
    assert_eq!(fixture.state().plans[3], Some(planned(&[TEXT])));
}
