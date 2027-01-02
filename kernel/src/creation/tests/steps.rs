//! The round trip of the plans of the root: the plan of each page in the order
//! of the root plan, the end with the initial context, and the
//! acknowledgements that are refused.
//!
//! Feature: krepi.kernel.root

use super::*;
use crate::context::Bounds;

/// The mappings of the root of [`IMAGE`] in the order of the contract, each as
/// its address, its physical address, its pages and its kind: the boot
/// information, the segments, the stack below its top and the bundle.
const MAPPINGS: [(u64, u64, u64, Kind); 7] = [
    (BOOT_INFO, PRIVATE, 1, Kind::UserReadOnly),
    (ENTRY, BUNDLE + 0x1000, 2, Kind::UserReadExecute),
    (ENTRY + 0x2000, BUNDLE + 0x3000, 1, Kind::UserReadOnly),
    (ENTRY + 0x3000, PRIVATE + 0x1000, 2, Kind::UserReadWrite),
    (ENTRY + 0x5000, PRIVATE + 0x3000, 1, Kind::UserReadWrite),
    (0x40_001f_0000, PRIVATE + 0x4000, 16, Kind::UserReadWrite),
    (BUNDLE_WINDOW, BUNDLE, 6, Kind::UserReadOnly),
];

/// The error of a call that no composer makes.
const REFUSED: CreationError = CreationError::InvalidState;

/// Each acknowledgement gives the plan of the next page, the first of its
/// mapping after the last of the one before it, and changes the cursor and the
/// segment alone: an empty segment takes a level 2 and a level 3 table for it.
/// The end comes after the last page; there is no first return before it.
#[test]
fn ex3_the_plans_map_the_pages_of_the_root_plan_in_their_order() {
    let mut fixture = Fixture::booted();
    let mut expected = fixture.state();
    expected.tables[3].0 = 3;
    for (index, (address, physical, pages, kind)) in MAPPINGS.into_iter().enumerate() {
        for page in 0..pages {
            let offset = 0x1000 * page;
            let (address, physical) = (address + offset, physical + offset);
            let plan = tables().map_page(address, physical, kind, SEGMENT, BITS);
            match fixture.step() {
                Ok(Step::MapPage(given, 3)) => assert_eq!(Ok(given), plan, "{address:#x}"),
                Ok(_) => panic!("another step at {address:#x}"),
                Err(error) => panic!("{error:?} at {address:#x}"),
            }
            let cursor = expected.cursors[3].as_mut().expect("the cursor");
            (cursor.1, cursor.2) = match page + 1 {
                next if next < pages => (index, next),
                _ => (index + 1, 0),
            };
            let first = fixture.root.first_return(Process { reference: ROOT }, 0);
            assert!(first.is_none(), "{address:#x}");
            assert_eq!(fixture.state(), expected, "{address:#x}");
        }
    }
    assert!(matches!(fixture.step(), Ok(Step::Complete)));
    fixture.settled();
}

/// The end writes the initial context of the thread, its entry and the top of
/// the stack of the root, which the bounds of the EL0 window allow; it empties
/// the staging record and changes nothing else.
#[test]
fn ex4_the_end_writes_the_context_of_the_thread_and_empties_the_record() {
    let mut fixture = Fixture::booted();
    let mut expected = fixture.state();
    assert_eq!(fixture.complete(), 29);
    expected.cursors[3] = None;
    let zero = std::vec![0; 38];
    assert_eq!(expected.contexts[7], (zero.clone(), [0; 32]));
    let (sp, elr, spsr) = (31, 32, 33);
    let mut context = zero;
    (context[sp], context[elr], context[spsr]) = (0x40_0020_0000, 0x40_0000_1000, 0x340);
    expected.contexts[7].0 = context;
    assert_eq!(fixture.state(), expected);
    let (start, bytes) = (0x40_0000_0000, 0x40_0000_0000);
    let bounds = Bounds::new(start, bytes, start, bytes).expect("the EL0 window");
    let context = &fixture.root.slots.contexts[7];
    assert_eq!(context.validate(&bounds), Ok(()));
    fixture.settled();
}

/// The largest object table of a kernel root gives the root and its thread the
/// last rows of the tables of the slots; the default record of the boards gives
/// the thread the last row too.
#[test]
fn the_boot_reaches_the_last_rows_of_the_tables() {
    let mut fixture = Fixture::of([255, 256, 8, 8, 1, 2, 1, 1, 1, 0, 0, 0]);
    let root = fixture.boots().expect("the root");
    assert_eq!(root.slot, 254);
    assert_eq!(fixture.root.slots.processes[255], Some(root));
    assert!(fixture.root.slots.spaces[254].is_some());
    for _ in 0..29 {
        fixture.segments[254].tables = tables();
        assert!(matches!(
            fixture.acknowledge(root),
            Ok(Step::MapPage(_, 254))
        ));
    }
    assert!(matches!(fixture.acknowledge(root), Ok(Step::Complete)));
    assert_eq!(fixture.root.slots.contexts[255].elr, ENTRY);
    assert!(staging::cursor_at(fixture.root.slots, 254).is_none());
}

/// Only a process that is live and has a cursor is acknowledged: not the root
/// before its boot or after its end, nor, during it, a reference of another
/// generation or of another pool.
#[test]
fn an_acknowledgement_without_a_cursor_is_refused() {
    let mut fixture = Fixture::new();
    fixture.refuses(REFUSED, |f| f.acknowledge(ROOT).err());
    assert_eq!(fixture.boots(), Ok(ROOT));
    let generation = |generation| ObjectRef { generation, ..ROOT };
    let pool = ObjectRef { pool: 2, ..ROOT };
    for reference in [generation(0), generation(2), pool, THREAD] {
        fixture.refuses(REFUSED, |f| f.acknowledge(reference).err());
    }
    assert_eq!(fixture.complete(), 29);
    fixture.refuses(REFUSED, |f| f.acknowledge(ROOT).err());
}

/// Storage without the segment of the root is refused at a page and at the
/// end.
#[test]
fn an_acknowledgement_without_the_segment_is_refused() {
    let mut fixture = Fixture::booted();
    for _ in 0..=29 {
        fixture.lent = 3;
        fixture.refuses(REFUSED, |f| f.acknowledge(ROOT).err());
        fixture.lent = 4;
        assert!(fixture.step().is_ok());
    }
    assert_eq!(fixture.root.slots.contexts[7].elr, ENTRY);
}

/// The copy of the kernel set for a slot beyond the segments is refused. The
/// entries check the number of the segments first, so the function is called
/// here itself, with the last slot of the storage beside it.
#[test]
fn a_copy_for_a_slot_beyond_the_segments_is_refused() {
    let mut fixture = Fixture::new();
    let (base, kernel) = (fixture.kernel_base, &fixture.kernel);
    for (slot, refused) in [(3, None), (4, Some(REFUSED)), (u32::MAX, Some(REFUSED))] {
        let segments = Segments::new(&mut fixture.segments[..4], kernel, base, BITS);
        let step = plans::clone_kernel(segments, slot, SEGMENT);
        assert_eq!(step.err(), refused, "{slot}");
    }
}

/// A segment whose tables run out, since no plan is executed here, refuses the
/// mapping: neither the cursor nor its table record changes, and with an empty
/// segment the next plan is that of the same page.
#[test]
fn a_refused_mapping_changes_nothing_and_its_page_comes_next() {
    let mut fixture = Fixture::booted();
    // A plan that is not executed leaves the root of the segment empty, so
    // each page takes two tables more, up to 31 of the 32.
    for _ in 0..15 {
        assert!(fixture.acknowledge(ROOT).is_ok());
    }
    let refused = CreationError::Table(TableError::OutOfTables);
    fixture.refuses(refused, |f| f.acknowledge(ROOT).err());
    assert_eq!(fixture.segments[3].tables.used(), 31);
    // Page 15 is the ninth of the stack, after the 7 pages before it.
    let (address, physical) = (0x40_001f_8000, PRIVATE + 0xc000);
    let plan = tables().map_page(address, physical, Kind::UserReadWrite, SEGMENT, BITS);
    match fixture.step() {
        Ok(Step::MapPage(given, 3)) => assert_eq!(Ok(given), plan),
        _ => panic!("another step"),
    }
}

/// No process slot has a cursor or a staged plan in the tables that an image
/// starts with.
#[test]
fn the_staging_records_start_empty() {
    let slots = Box::new(SlotTables::empty());
    for slot in 0..255 {
        assert!(staging::cursor_at(&slots, slot).is_none(), "{slot}");
        assert!(staging::plan_at(&slots, slot).is_none(), "{slot}");
    }
}
