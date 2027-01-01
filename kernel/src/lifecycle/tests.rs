//! The host tests of the lifecycle records: the record of a slot without a process,
//! that of a new one with its links, and the question whether a process is alive. The
//! processes are those of the tests of the module `creation`, which compare the chains
//! of whole trees: the root in the slot 3 and its children in the slots from 0 on.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The expected values come from the contract of the component.

extern crate std;

use super::states::{fill, is_new, links, set_alive, set_dead, set_dying};
use super::*;
use crate::creation::tests::{Fixture, ROOT};
use std::format;

/// The state after the boot of the root and the commits of its children A and B, in
/// slots whose records had other values, with the process and the thread of each.
fn family() -> (Fixture, [(ObjectRef, ObjectRef); 2]) {
    let fixture = Fixture::new();
    for slot in [0, 1, ROOT.slot] {
        fill(&mut fixture.root.slots.records, slot);
    }
    let mut fixture = fixture.ended();
    let records = &fixture.root.slots.records;
    assert!(is_new(records, ROOT.slot));
    assert_eq!(links(records, ROOT.slot), [None; 4]);
    let children = [4, 6].map(|slot| fixture.spawns(slot));
    (fixture, children)
}

/// ex1: the root is alive after its boot, without a child and a neighbour; after
/// two commits it has the children A and B in this order, each alive and the
/// neighbour of the other.
#[test]
fn ex1_a_new_process_is_alive_and_the_last_child_of_its_creator() {
    let (fixture, [(a, _), (b, _)]) = family();
    let records = &fixture.root.slots.records;
    let new = [ROOT, a, b].map(|process| is_new(records, process.slot));
    assert_eq!(new, [true; 3]);
    let (first, last) = (Some(a.slot), Some(b.slot));
    assert_eq!(links(records, ROOT.slot), [first, last, None, None]);
    assert_eq!(links(records, a.slot), [None, None, None, last]);
    assert_eq!(links(records, b.slot), [None, None, first, None]);
}

/// ex2: A is alive until its record says dying or dead. No other reference is that
/// of an alive process, whatever the record of its slot says: the slot of A at the
/// generation before and after it, the thread of A in the slot of the same number,
/// and a free slot. No answer changes anything.
#[test]
fn ex2_only_the_reference_of_an_alive_process_is_alive() {
    let (mut fixture, [(a, thread), _]) = family();
    set_alive(&mut fixture.root.slots.records, 2);
    assert_eq!((a.slot, thread.slot), (0, 0));
    let (mut before, mut after, mut free) = (a, a, a);
    (before.generation, after.generation, free.slot) = (a.generation - 1, a.generation + 1, 2);
    type Set = fn(&mut [Record; PROCESSES], u32);
    let made: Set = |_, _| ();
    let sets = [made, set_dying, set_dead, set_alive].into_iter();
    for (set, expected) in sets.zip([true, false, false, true]) {
        set(&mut fixture.root.slots.records, a.slot);
        let (state, root) = (fixture.state(), &mut fixture.root);
        let alive = |process| is_alive(&mut root.objects, &root.slots.records, process);
        let asked = [a, ROOT, before, after, thread, free].map(alive);
        assert_eq!(asked, [expected, true, false, false, false, false]);
        assert_eq!(fixture.state(), state);
    }
}

/// The record of a slot without a process says dead, and has no registration and no
/// link. Every number of it is 0, and its state, its reason and its phase are the
/// first of their kinds, so that the records can lie in zeroed storage.
#[test]
fn the_empty_record_is_dead_and_zero() {
    let empty = format!("{:?}", Record::EMPTY);
    assert!(empty.starts_with("Record { state: Dead, reason: None, code: 0, "));
    assert!(!empty.contains(|c| matches!(c, '1'..='9')));
    assert_eq!(Record::EMPTY.progress.phase, Phase::None);
    assert_eq!((State::Dead as u8, Reason::None as u8), (0, 0));
    let phase = core::mem::discriminant(&Phase::None);
    assert_eq!(format!("{phase:?}"), "Discriminant(0)");
}
