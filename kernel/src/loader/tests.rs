//! The host tests of the module `loader`: each step of `validate` accepts a
//! request and refuses others at the edges of its checks, and the bounds of
//! the image window meet the windows beside it. The order of the checks, the
//! model of the segment and commit steps with random plans, and the frozen
//! vectors have modules of their own.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The expected values come from the contract of the dispatch component, never
//! from an earlier run. The limits and the image are those of the fixtures of
//! its frozen vectors.

extern crate std;

use super::*;
use crate::address_space::{
    BUNDLE_WINDOW, BUNDLE_WINDOW_END, EL0_END, EL0_START, MAX_ROOT_SEGMENTS,
};

mod model;
mod order;
pub(crate) mod results;

/// A page in bytes, as the tests count them.
const PAGE: u64 = 4096;

/// `IMAGE_BASE` as the contract writes it.
const BASE: u64 = 0x40_2000_0000;

/// The guard of a window of 512 pages with a stack of 4: the end of its
/// segment range.
const GUARD: u64 = BASE + 0x1f_b000;

/// The last page of the 64-bit addresses.
const M: u64 = u64::MAX - 4095;

/// The limits of the fixtures, with values for the three fields that a segment
/// and a commit do not read.
const LIMITS: Limits = Limits {
    image_window_pages: 512,
    image_segments: 8,
    image_private_pages: 64,
    image_stack_pages: 4,
    root_private_pages: 40,
    bundle_pages: 1000,
    bundle_entries: 100,
};

/// The facts of a boot that meet the limits exactly.
const BOOT: Boot = Boot {
    record_bytes: 92,
    tables: 4,
    root_private_pages: 40,
    bundle_pages: 1000,
    bundle_entries: 100,
};

/// The segment of the fixtures: a page of instructions at the start of the
/// window.
const TEXT: Segment = seg(PAGE, PAGE, BASE, PAGE, 5);

/// A segment, its fields in the order of the arguments of `spawn_segment`.
const fn seg(offset: u64, file_bytes: u64, address: u64, memory_bytes: u64, flags: u64) -> Segment {
    Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    }
}

impl Plan {
    /// The segments of the plan, for the tests of the module `dispatch`. Only
    /// this test module defines it.
    pub(crate) fn held(&self) -> &[Segment] {
        &self.segments[..self.count]
    }
}

/// The plan of the image of the fixtures, whose entry holds `file_bytes`
/// bytes.
fn image(file_bytes: u64) -> Plan {
    Plan::new(3, 0x7000, file_bytes)
}

/// The result of a segment step with the limits of the fixtures.
fn add(plan: Option<Plan>, segment: Segment) -> Result<Accepted, Error> {
    validate(plan, Step::Segment(segment), LIMITS)
}

/// The plan of an image of two pages with these segments, each accepted.
fn staged(segments: &[Segment]) -> Plan {
    let mut plan = image(2 * PAGE);
    for segment in segments {
        let Ok(Accepted::Segment(next)) = add(Some(plan), *segment) else {
            panic!("a refused segment");
        };
        plan = next;
    }
    plan
}

/// The result of a commit with the limits of the fixtures.
fn commit(plan: Option<Plan>, entry: u64) -> Result<Accepted, Error> {
    validate(plan, Step::Commit(entry), LIMITS)
}

/// The result of the step of the limits.
fn boot(boot: Boot, limits: Limits) -> Result<Accepted, Error> {
    validate(None, Step::Limits(boot), limits)
}

/// An accepted segment comes after those that the plan held, and nothing else
/// of the plan changes.
#[test]
fn a_segment_step_adds_the_segment_after_the_others() {
    let data = seg(2 * PAGE, 0, BASE + PAGE, 16 * PAGE, 6);
    let plan = staged(&[TEXT, data]);
    assert_eq!(
        (plan.image, plan.offset, plan.file_bytes),
        (3, 0x7000, 8192)
    );
    assert_eq!(plan.count, 2);
    assert_eq!(plan.segments[..3], [TEXT, data, NO_SEGMENT]);
}

/// The first page of the window and the last below the guard are in the
/// segment range, and so is a segment of all 507 pages between; the page below
/// the window, the guard, the four pages of the stack and the page above are
/// not, and no segment reaches into the first two.
#[test]
fn a_segment_lies_between_the_base_and_the_guard() {
    let plan = Some(image(2 * PAGE));
    let at = |address| add(plan, seg(PAGE, PAGE, address, PAGE, 5)).map(|_| ());
    assert_eq!((at(BASE), at(GUARD - PAGE)), (Ok(()), Ok(())));
    assert_eq!(at(BASE - PAGE), Err(Error::Bounds));
    for page in 0..=5 {
        assert_eq!(at(GUARD + page * PAGE), Err(Error::Bounds), "{page}");
    }
    let limits = Limits {
        image_private_pages: 507,
        ..LIMITS
    };
    for (address, pages, error) in [
        (BASE, 507, None),
        (BASE, 508, Some(Error::Bounds)),
        (BASE - PAGE, 508, Some(Error::Bounds)),
    ] {
        let data = Step::Segment(seg(0, 0, address, pages * PAGE, 6));
        assert_eq!(validate(plan, data, limits).err(), error, "{address:#x}");
    }
    // A stack that leaves the window no page, or fewer, refuses every segment.
    for image_stack_pages in [511, 512, u32::MAX] {
        let limits = Limits {
            image_stack_pages,
            ..LIMITS
        };
        let refused = validate(plan, Step::Segment(TEXT), limits);
        assert_eq!(refused, Err(Error::Bounds));
    }
}

/// The page that holds the last byte of an entry belongs to it, also for an
/// entry whose rounded size does not fit 64 bits.
#[test]
fn a_segment_reaches_the_end_of_the_last_page_of_its_image() {
    let within = |file_bytes, segment| add(Some(image(file_bytes)), segment).map(|_| ());
    assert_eq!(within(PAGE, TEXT), Err(Error::Truncated));
    assert_eq!(within(PAGE + 1, TEXT), Ok(()));
    let last = seg(u64::MAX - 4095, 4095, BASE, PAGE, 6);
    assert_eq!(within(u64::MAX, last), Ok(()));
    assert_eq!(within(u64::MAX - 4095, last), Err(Error::Truncated));
}

/// A segment of any place and length around one of the pages 3 to 5 is refused
/// exactly when the two share a page.
#[test]
fn two_segments_share_no_page() {
    let data = |start, pages| seg(0, 0, BASE + start * PAGE, pages * PAGE, 6);
    let held = Some(staged(&[data(3, 3)]));
    for start in 0..8 {
        for pages in 1..8 {
            let shared = (start..start + pages).any(|page| (3..=5).contains(&page));
            let expected = shared.then_some(Error::Overlap);
            assert_eq!(add(held, data(start, pages)).err(), expected);
        }
    }
}

/// A plan holds at most eight segments, also under limits that admit more, and
/// its RW segments have at most the private pages.
#[test]
fn the_quota_refuses_a_ninth_segment_and_a_page_too_many() {
    let page = |n: u64, flags| seg(PAGE, PAGE, BASE + n * PAGE, PAGE, flags);
    let full: [Segment; 8] = core::array::from_fn(|n| page(n as u64, 4));
    let full = Some(staged(&full));
    let limits = Limits {
        image_segments: u32::MAX,
        ..LIMITS
    };
    let ninth = Step::Segment(page(8, 4));
    assert_eq!(validate(full, ninth, limits), Err(Error::Capacity));

    let data = |pages| seg(0, 0, BASE + PAGE, pages * PAGE, 6);
    let one = Some(staged(&[page(0, 6)]));
    assert!(add(one, data(63)).is_ok());
    assert_eq!(add(one, data(64)), Err(Error::PrivatePages));
}

/// A commit gives the pages of the RW segments with those of the stack, for an
/// entry within an RX segment.
#[test]
fn a_commit_gives_the_private_pages() {
    let plan = Some(staged(&[TEXT, seg(0, 0, BASE + PAGE, 60 * PAGE, 6)]));
    assert_eq!(commit(plan, BASE), Ok(Accepted::Commit(64)));
    assert_eq!(commit(plan, BASE + 4092), Ok(Accepted::Commit(64)));
}

/// Each field is refused at 0 and above its hard limit; the stack leaves a
/// page of the window and is within the private pages.
#[test]
fn the_step_of_the_limits_refuses_a_field_out_of_its_range() {
    let refused = |change: fn(&mut Limits)| {
        let mut limits = LIMITS;
        change(&mut limits);
        assert_eq!(boot(BOOT, limits), Err(Error::InvalidConfiguration));
    };
    refused(|l| l.image_window_pages = 0);
    refused(|l| l.image_window_pages = 131_073);
    refused(|l| l.image_segments = 0);
    refused(|l| l.image_segments = 9);
    refused(|l| l.image_private_pages = 0);
    refused(|l| l.image_private_pages = 131_073);
    refused(|l| l.image_stack_pages = 0);
    refused(|l| l.image_stack_pages = u32::MAX);
    refused(|l| l.root_private_pages = 0);
    refused(|l| l.bundle_pages = 0);
    refused(|l| l.bundle_pages = 130_561);
    refused(|l| l.bundle_entries = 0);
    refused(|l| l.bundle_entries = 130_561);
    refused(|l| l.image_window_pages = 5);
    refused(|l| l.image_private_pages = 3);
    let least = Limits {
        image_window_pages: 6,
        image_private_pages: 4,
        ..LIMITS
    };
    assert_eq!(boot(BOOT, least), Ok(Accepted::Limits(least)));
}

/// The largest windows that the contract gives for the tables that the lower
/// kernel sets leave, and that of the hard limits, are accepted, and one page
/// or one table more is refused.
#[test]
fn the_largest_window_of_a_boot_is_that_of_its_tables() {
    for (tables, image_window_pages) in [(22, 9_728), (21, 9_216), (14, 5_632)] {
        let facts = Boot { tables, ..BOOT };
        let limits = |image_window_pages| Limits {
            image_window_pages,
            ..LIMITS
        };
        let largest = limits(image_window_pages);
        assert_eq!(boot(facts, largest), Ok(Accepted::Limits(largest)));
        let refused = boot(facts, limits(image_window_pages + 1));
        assert_eq!(refused, Err(Error::WindowTables), "{tables}");
    }
    let hard = Limits {
        image_window_pages: 131_072,
        image_segments: 8,
        image_private_pages: 131_072,
        image_stack_pages: 131_070,
        root_private_pages: u32::MAX,
        bundle_pages: 130_560,
        bundle_entries: 130_560,
    };
    let facts = |tables| Boot { tables, ..BOOT };
    assert_eq!(boot(facts(259), hard), Ok(Accepted::Limits(hard)));
    assert_eq!(boot(facts(258), hard), Err(Error::WindowTables));
}

/// The image window is the second half of the first 1 GiB slot of the EL0
/// window, between the bundle window and the VM window, which starts at
/// `0x4040000000`, and the hard limits are those of the windows and of the
/// segments of the root.
#[test]
fn the_image_window_meets_the_windows_beside_it() {
    assert_eq!((IMAGE_BASE, IMAGE_BASE), (BASE, BUNDLE_WINDOW_END));
    assert_eq!(IMAGE_END, 0x40_4000_0000);
    assert_eq!(IMAGE_END - IMAGE_BASE, 131_072 * PAGE);
    assert_eq!((IMAGE_END - EL0_START, EL0_START % (1 << 30)), (1 << 30, 0));
    assert_eq!(MAX_WINDOW_PAGES, 131_072);
    assert_eq!(MAX_BUNDLE_PAGES, 130_560);
    assert_eq!(BUNDLE_WINDOW_END - BUNDLE_WINDOW, 130_560 * PAGE);
    assert_eq!((MAX_SEGMENTS, MAX_ROOT_SEGMENTS), (8, 8));
    const { assert!(IMAGE_END <= EL0_END) };
}
