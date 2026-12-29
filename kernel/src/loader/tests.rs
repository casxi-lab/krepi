//! The host tests of the module `loader`: each step of `validate` accepts a
//! request and refuses others at the edges of its checks, and the bounds of
//! the image window meet the windows beside it.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The expected values come from the contract of the dispatch component, never
//! from an earlier run. The limits and the image are those of the fixtures of
//! its frozen vectors.

extern crate std;

use super::*;
use crate::address_space::{BUNDLE_WINDOW, BUNDLE_WINDOW_END, EL0_END, MAX_ROOT_SEGMENTS};

/// A page in bytes, as the tests count them.
const PAGE: u64 = 4096;

/// `IMAGE_BASE` as the contract writes it.
const BASE: u64 = 0x40_2000_0000;

/// The guard of a window of 512 pages with a stack of 4: the end of its
/// segment range.
const GUARD: u64 = BASE + 0x1f_b000;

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
/// segment range; the page below the window and the guard are not.
#[test]
fn a_segment_lies_between_the_base_and_the_guard() {
    let plan = Some(image(2 * PAGE));
    let at = |address| add(plan, seg(PAGE, PAGE, address, PAGE, 5)).map(|_| ());
    assert_eq!((at(BASE), at(GUARD - PAGE)), (Ok(()), Ok(())));
    for address in [BASE - PAGE, GUARD, GUARD + PAGE, BASE + 0x20_0000] {
        assert_eq!(at(address), Err(Error::Bounds));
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

/// Two segments share no page, a plan holds at most eight, also under limits
/// that admit more, and its RW segments have at most the private pages.
#[test]
fn the_object_state_and_the_quota_refuse_a_segment() {
    let page = |n: u64, flags| seg(PAGE, PAGE, BASE + n * PAGE, PAGE, flags);
    assert_eq!(add(None, TEXT), Err(Error::NotStaged));
    let two = Some(staged(&[page(0, 4), page(2, 5)]));
    assert_eq!(add(two, page(2, 4)), Err(Error::Overlap));
    let across = seg(0, 0, BASE + PAGE, 2 * PAGE, 6);
    assert_eq!(add(two, across), Err(Error::Overlap));
    assert!(add(two, page(1, 4)).is_ok());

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
    let data = |pages| seg(0, 0, BASE + PAGE, pages * PAGE, 6);
    let plan = Some(staged(&[TEXT, data(60)]));
    assert_eq!(commit(plan, BASE), Ok(Accepted::Commit(64)));
    assert_eq!(commit(plan, BASE + 4092), Ok(Accepted::Commit(64)));
    for entry in [BASE + 2, BASE - 4, BASE + PAGE] {
        assert_eq!(commit(plan, entry), Err(Error::Entry));
    }
    let more = Some(staged(&[TEXT, data(61)]));
    assert_eq!(commit(more, BASE), Err(Error::PrivatePages));
    assert_eq!(commit(None, BASE), Err(Error::NotStaged));
    assert_eq!(commit(Some(image(8192)), BASE), Err(Error::Capacity));
}

/// The step of the limits gives the limits back when the facts of the boot
/// meet each exactly, and refuses one byte, table, page or entry beyond.
#[test]
fn the_step_of_the_limits_checks_them_with_the_boot() {
    assert_eq!(boot(BOOT, LIMITS), Ok(Accepted::Limits(LIMITS)));
    let mut facts = [BOOT; 5];
    facts[0].record_bytes = 91;
    facts[1].tables = 3;
    facts[2].root_private_pages = 41;
    facts[3].bundle_pages = 1001;
    facts[4].bundle_entries = 101;
    let errors = facts.map(|facts| boot(facts, LIMITS).err());
    let expected = [
        Error::InvalidConfiguration,
        Error::WindowTables,
        Error::RootPrivatePages,
        Error::BundleLimits,
        Error::BundleLimits,
    ];
    assert_eq!(errors, expected.map(Some));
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

/// The image window lies between the bundle window and the VM window, which
/// starts at `0x4040000000`, and the hard limits are those of the windows and
/// of the segments of the root.
#[test]
fn the_image_window_meets_the_windows_beside_it() {
    assert_eq!((IMAGE_BASE, IMAGE_BASE), (BASE, BUNDLE_WINDOW_END));
    assert_eq!(IMAGE_END, 0x40_4000_0000);
    assert_eq!(IMAGE_END - IMAGE_BASE, 131_072 * PAGE);
    assert_eq!(MAX_WINDOW_PAGES, 131_072);
    assert_eq!(MAX_BUNDLE_PAGES, 130_560);
    assert_eq!(BUNDLE_WINDOW_END - BUNDLE_WINDOW, 130_560 * PAGE);
    assert_eq!((MAX_SEGMENTS, MAX_ROOT_SEGMENTS), (8, 8));
    const { assert!(IMAGE_END <= EL0_END) };
}
