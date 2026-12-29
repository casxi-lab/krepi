//! A model of the steps of a segment and of a commit, written from the
//! contract: for each check, whether a request breaks it. It counts in 128
//! bits and compares pages one by one, where the module compares the ends of
//! ranges. The property test draws plans from fixed seeds, compares each
//! result with the model and looks at every page of each accepted plan.
//!
//! Feature: krepi.kernel.dispatch

use super::*;
use core::ops::Range;
use std::vec::Vec;

/// A plan of the model: the bytes of the entry of its image and its segments.
#[derive(Clone, Default)]
pub(super) struct Image {
    pub(super) bytes: u64,
    pub(super) segments: Vec<Segment>,
}

/// The errors of the checks of a segment, in the order of the contract.
pub(super) const SEGMENT: [Error; 11] = [
    Error::Bounds,
    Error::Alignment,
    Error::Overflow,
    Error::Permissions,
    Error::Bounds,
    Error::Bounds,
    Error::NotStaged,
    Error::Truncated,
    Error::Overlap,
    Error::Capacity,
    Error::PrivatePages,
];

/// The errors of the checks of a commit, in the order of the contract, whose
/// second check has the two parts `NotStaged` and `Capacity`.
pub(super) const COMMIT: [Error; 5] = [
    Error::Entry,
    Error::NotStaged,
    Error::Capacity,
    Error::Entry,
    Error::PrivatePages,
];

impl Image {
    /// The same plan as the module holds it.
    pub(super) fn plan(&self) -> Plan {
        let mut plan = image(self.bytes);
        plan.count = self.segments.len();
        plan.segments[..plan.count].copy_from_slice(&self.segments);
        plan
    }

    /// The pages of the RW segments.
    fn writable(&self) -> u128 {
        let writable = self.segments.iter().filter(|segment| segment.flags == 6);
        writable.map(|segment| pages(segment).count() as u128).sum()
    }
}

/// The numbers of the pages that hold a byte of the segment.
fn pages(segment: &Segment) -> Range<u128> {
    let start = u128::from(segment.address);
    start / 4096..(start + u128::from(segment.memory_bytes)).div_ceil(4096)
}

/// Whether the segment breaks each check of its step. A plan of none breaks
/// the seventh and counts as an image of no byte for those after it.
pub(super) fn broken_by_segment(
    plan: Option<&Image>,
    segment: &Segment,
    limits: &Limits,
) -> [bool; 11] {
    let none = Image::default();
    let image = plan.unwrap_or(&none);
    let Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    } = *segment;
    let file_end = u128::from(offset) + u128::from(file_bytes);
    let memory_end = u128::from(address) + u128::from(memory_bytes);
    let top = u128::from(BASE) + 4096 * u128::from(limits.image_window_pages);
    let reserved = 4096 * (u128::from(limits.image_stack_pages) + 1);
    let added = pages(segment);
    let private = match flags {
        6 => image.writable() + (added.end - added.start),
        _ => image.writable(),
    };
    [
        memory_bytes == 0 || file_bytes > memory_bytes,
        [address, offset, memory_bytes]
            .iter()
            .any(|n| n % 4096 != 0),
        file_end >= 1 << 64 || memory_end >= 1 << 64,
        ![4, 5, 6].contains(&flags),
        flags != 6 && file_bytes != memory_bytes,
        address < BASE || memory_end + reserved > top,
        plan.is_none(),
        file_end > u128::from(image.bytes).next_multiple_of(4096),
        (image.segments.iter()).any(|held| pages(held).any(|page| added.contains(&page))),
        image.segments.len() >= 8 || image.segments.len() >= limits.image_segments as usize,
        private > u128::from(limits.image_private_pages),
    ]
}

/// Whether a commit at `entry` breaks each check of its step, with the parts
/// of [`COMMIT`]. A plan of none counts as one without a segment.
pub(super) fn broken_by_commit(plan: Option<&Image>, entry: u64, limits: &Limits) -> [bool; 5] {
    let none = Image::default();
    let image = plan.unwrap_or(&none);
    let page = u128::from(entry / 4096);
    let mut code = image.segments.iter().filter(|segment| segment.flags == 5);
    [
        entry % 4 != 0,
        plan.is_none(),
        image.segments.is_empty(),
        !code.any(|segment| pages(segment).contains(&page)),
        image.writable() + u128::from(limits.image_stack_pages)
            > u128::from(limits.image_private_pages),
    ]
}

/// A generator of fixed seeds: xorshift64*.
struct Draw(u64);

impl Draw {
    /// The next value from `low` to `high`, both included.
    fn range(&mut self, low: u64, high: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        low + self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % (high - low + 1)
    }

    /// A segment in or near a window of `window` pages, which one time in four
    /// has a field of another value, most of them refused by some check.
    fn segment(&mut self, window: u64) -> Segment {
        let (memory, flags) = (PAGE * self.range(1, 4), self.range(4, 6));
        let file = if flags == 6 {
            self.range(0, memory)
        } else {
            memory
        };
        let address = BASE + PAGE * self.range(0, window);
        let mut segment = seg(PAGE * self.range(0, 2), file, address, memory, flags);
        let others = [0, 1, 7, 4095, 4097, BASE - PAGE, M, u64::MAX];
        let other = others[self.range(0, 7) as usize];
        match self.range(0, 19) {
            0 => segment.offset = other,
            1 => segment.file_bytes = other,
            2 => segment.address = other,
            3 => segment.memory_bytes = other,
            4 => segment.flags = other,
            _ => {}
        }
        segment
    }

    /// An entry at an edge of a segment of the image, or in the window.
    fn entry(&mut self, image: &Image, window: u64) -> u64 {
        let index = self.range(0, 8) as usize;
        let Some(segment) = image.segments.get(index) else {
            return BASE + 4 * self.range(0, 1024 * window);
        };
        let end = segment.address + segment.memory_bytes;
        let edges = [segment.address, segment.address + 2, end - 4, end];
        edges[self.range(0, 3) as usize]
    }
}

/// Checks the pages of a plan that the module has accepted: every segment lies
/// between `BASE` and the guard, no page is of two, and no page is mapped
/// writable, as those of the stack are, and executable.
fn holds_no_writable_and_executable_page(plan: &Plan, limits: &Limits) {
    let window =
        u128::from(BASE / 4096)..u128::from(BASE / 4096 + limits.image_window_pages as u64);
    let guard = window.end - u128::from(limits.image_stack_pages) - 1;
    let segments = &plan.segments[..plan.count];
    let inside = |s: &Segment| window.start <= pages(s).start && pages(s).end <= guard;
    assert!(segments.iter().all(inside), "{plan:?}");
    for page in window {
        let on = segments.iter().filter(|s| pages(s).contains(&page));
        let flags: Vec<u64> = on.map(|segment| segment.flags).collect();
        let writable = page > guard || flags.iter().any(|flags| flags & 2 != 0);
        let executable = flags.iter().any(|flags| flags & 1 != 0);
        assert!(!(writable && executable), "{page:#x} of {plan:?}");
        assert!(flags.len() <= 1, "{page:#x} of {plan:?}");
    }
}

/// The steps of random plans give what the model gives, a refused segment
/// leaves the plan, and no accepted plan holds a page that would be mapped
/// writable and executable. Every check refuses some request, and some are
/// accepted.
#[test]
fn no_accepted_plan_holds_a_writable_and_executable_page() {
    let mut segments = [0; SEGMENT.len() + 1];
    let mut commits = [0; COMMIT.len() + 1];
    for seed in 1..=500 {
        let mut draw = Draw(0x5eed_0000 + seed);
        let window = draw.range(4, 40);
        let limits = Limits {
            image_window_pages: window as u32,
            image_segments: draw.range(1, 10) as u32,
            image_private_pages: draw.range(1, 32) as u32,
            image_stack_pages: draw.range(1, 3) as u32,
            ..LIMITS
        };
        let mut image = Image {
            bytes: draw.range(0, 4 * PAGE),
            ..Image::default()
        };
        let mut plan = image.plan();
        for step in 0..16 {
            let staged = draw.range(0, 15) > 0;
            let (held, shown) = (staged.then_some(&image), staged.then_some(plan));
            let place = std::format!("seed {seed}, step {step}");

            let segment = draw.segment(window);
            let broken = broken_by_segment(held, &segment, &limits);
            let check = broken.iter().position(|broken| *broken);
            let given = validate(shown, Step::Segment(segment), limits);
            segments[check.unwrap_or(SEGMENT.len())] += 1;

            let entry = draw.entry(&image, window);
            let broken = broken_by_commit(held, entry, &limits);
            let refused = broken.iter().position(|broken| *broken);
            let pages = image.writable() as u64 + u64::from(limits.image_stack_pages);
            let expected = refused.map_or(Ok(Accepted::Commit(pages)), |n| Err(COMMIT[n]));
            let committed = validate(shown, Step::Commit(entry), limits);
            assert_eq!(committed, expected, "{place}: {entry:#x} into {shown:?}");
            commits[refused.unwrap_or(COMMIT.len())] += 1;

            if let Some(check) = check {
                assert_eq!(given, Err(SEGMENT[check]), "{place}: {segment:?}");
                continue;
            }
            image.segments.push(segment);
            plan = image.plan();
            assert_eq!(given, Ok(Accepted::Segment(plan)), "{place}: {segment:?}");
            holds_no_writable_and_executable_page(&plan, &limits);
        }
    }
    assert!(segments.iter().all(|count| *count > 9), "{segments:?}");
    assert!(commits.iter().all(|count| *count > 9), "{commits:?}");
}
