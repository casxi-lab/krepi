//! The checks of the three steps in the order of the contract: requests that
//! break one check each, and requests that break two that follow one another,
//! which get the error of the first. The model states which checks a segment or
//! a commit breaks, so a row that breaks another one as well fails.
//!
//! Feature: krepi.kernel.dispatch

use super::model::{COMMIT, Image, SEGMENT, broken_by_commit, broken_by_segment};
use super::*;
use std::vec::Vec;

/// The numbers, from 1, of the checks that are broken.
fn numbers(broken: &[bool]) -> Vec<usize> {
    let numbers = broken.iter().enumerate().filter(|(_, broken)| **broken);
    numbers.map(|(index, _)| index + 1).collect()
}

/// Checks that the rows break each of the `checks` checks as the first, and
/// each two that follow one another together.
fn covers(rows: &[&[usize]], checks: usize) {
    for check in 1..=checks {
        assert!(rows.iter().any(|row| row[0] == check), "{check}");
        let both = |row: &&[usize]| row.contains(&check) && row.contains(&(check + 1));
        assert!(check == checks || rows.iter().any(both), "{check}");
    }
}

/// The plans are one of an image of two pages with a page of instructions, and
/// one of an image whose rounded end is $2^{64}$; the limits below those of the
/// fixtures admit one segment, one private page or one of both.
#[test]
fn each_check_of_a_segment_gives_its_error_and_of_two_the_first() {
    let code = &Image {
        bytes: 2 * PAGE,
        segments: std::vec![TEXT],
    };
    let endless = &Image {
        bytes: u64::MAX,
        ..Image::default()
    };
    let (code, endless) = (Some(code), Some(endless));
    let one_segment = Limits {
        image_segments: 1,
        ..LIMITS
    };
    let [one_page, one_of_both] = [LIMITS, one_segment].map(|limits| Limits {
        image_private_pages: 1,
        ..limits
    });
    let at = BASE + 2 * PAGE;
    type Row<'a> = (Option<&'a Image>, Segment, Limits, &'a [usize]);
    let rows: [Row<'_>; 34] = [
        (code, seg(0, 0, at, 0, 6), LIMITS, &[1]),
        (code, seg(0, PAGE + 1, at, PAGE, 6), LIMITS, &[1]),
        (code, seg(1, 0, at, 0, 6), LIMITS, &[1, 2]),
        (code, seg(PAGE, PAGE, at + 1, PAGE, 5), LIMITS, &[2]),
        (code, seg(1, PAGE, at, PAGE, 5), LIMITS, &[2]),
        (code, seg(0, 1, at, PAGE + 1, 6), LIMITS, &[2]),
        (endless, seg(M + 1, PAGE, at, PAGE, 5), LIMITS, &[2, 3, 8]),
        (endless, seg(M, PAGE, at, PAGE, 5), LIMITS, &[3]),
        (code, seg(0, 0, M, PAGE, 6), LIMITS, &[3, 6]),
        (endless, seg(M, PAGE, at, PAGE, 7), LIMITS, &[3, 4]),
        (code, seg(0, PAGE, at, PAGE, 0), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 1), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 2), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 3), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 7), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 12), LIMITS, &[4]),
        (code, seg(0, PAGE, at, PAGE, 6 | 1 << 32), LIMITS, &[4]),
        (code, seg(0, 0, at, PAGE, 7), LIMITS, &[4, 5]),
        (code, seg(0, PAGE - 1, at, PAGE, 4), LIMITS, &[5]),
        (code, seg(0, PAGE - 1, at, PAGE, 5), LIMITS, &[5]),
        (code, seg(0, 0, GUARD, PAGE, 5), LIMITS, &[5, 6]),
        (code, seg(0, 0, GUARD, PAGE, 6), LIMITS, &[6]),
        (code, seg(0, 0, BASE - PAGE, PAGE, 6), LIMITS, &[6]),
        (None, seg(0, 0, GUARD, PAGE, 6), LIMITS, &[6, 7]),
        (None, seg(0, 0, at, PAGE, 6), LIMITS, &[7]),
        (None, TEXT, LIMITS, &[7, 8]),
        (code, seg(2 * PAGE, 1, at, PAGE, 6), LIMITS, &[8]),
        (code, seg(2 * PAGE, PAGE, BASE, PAGE, 4), LIMITS, &[8, 9]),
        (code, TEXT, LIMITS, &[9]),
        (code, TEXT, one_segment, &[9, 10]),
        (code, seg(0, PAGE, at, PAGE, 5), one_segment, &[10]),
        (code, seg(0, 0, at, 2 * PAGE, 6), one_of_both, &[10, 11]),
        (code, seg(0, 0, at, 2 * PAGE, 6), one_page, &[11]),
        (code, seg(0, 0, at, PAGE, 6), one_page, &[]),
    ];
    for (image, segment, limits, checks) in &rows {
        let broken = broken_by_segment(*image, segment, limits);
        assert_eq!(numbers(&broken), *checks, "{segment:x?}");
        let plan = image.map(Image::plan);
        let given = validate(plan, Step::Segment(*segment), *limits);
        let expected = checks.first().map(|check| SEGMENT[check - 1]);
        assert_eq!(given.err(), expected, "{segment:x?}");
    }
    covers(&rows.map(|row| row.3)[..33], SEGMENT.len());
}

/// The second check of a commit has two parts, here the second and the third.
/// Only instructions hold an entry, up to their last.
#[test]
fn each_check_of_a_commit_gives_its_error_and_of_two_the_first() {
    let data = |pages| seg(0, 0, BASE + PAGE, pages * PAGE, 6);
    let plans = [
        std::vec![],
        std::vec![TEXT],
        std::vec![TEXT, data(60)],
        std::vec![TEXT, data(61)],
        std::vec![seg(PAGE, PAGE, BASE, PAGE, 4)],
    ];
    let plans = plans.map(|segments| Image {
        bytes: 2 * PAGE,
        segments,
    });
    let [empty, code, most, more, read] = plans.each_ref().map(Some);
    let (last, next) = (BASE + PAGE - 4, BASE + PAGE);
    type Row<'a> = (Option<&'a Image>, u64, &'a [usize]);
    let rows: [Row<'_>; 14] = [
        (code, BASE + 2, &[1]),
        (code, last + 3, &[1]),
        (None, BASE + 1, &[1, 2, 3, 4]),
        (None, BASE, &[2, 3, 4]),
        (empty, BASE, &[3, 4]),
        (code, next, &[4]),
        (code, BASE - 4, &[4]),
        (read, BASE, &[4]),
        (more, next, &[4, 5]),
        (more, BASE, &[5]),
        (more, last, &[5]),
        (most, BASE, &[]),
        (most, last, &[]),
        (code, last, &[]),
    ];
    for (image, entry, checks) in &rows {
        let broken = broken_by_commit(*image, *entry, &LIMITS);
        assert_eq!(numbers(&broken), *checks, "{entry:#x}");
        let given = commit(image.map(Image::plan), *entry);
        let expected = checks.first().map(|check| COMMIT[check - 1]);
        assert_eq!(given.err(), expected, "{entry:#x}");
    }
    covers(&rows.map(|row| row.2)[..11], COMMIT.len());
}

/// The step of the limits gives them back when the facts of the boot meet each
/// exactly, and refuses one byte, table, page or entry beyond; of any two
/// checks that fail the first gives the error. The first three have the same.
#[test]
fn each_check_of_the_limits_gives_its_error_and_of_two_the_first() {
    assert_eq!(boot(BOOT, LIMITS), Ok(Accepted::Limits(LIMITS)));
    type Break = fn(&mut Boot, &mut Limits);
    let breaks: [(Error, Break); 7] = [
        (Error::InvalidConfiguration, |b, _| b.record_bytes = 91),
        (Error::InvalidConfiguration, |_, l| l.image_segments = 9),
        (Error::InvalidConfiguration, |_, l| {
            l.image_private_pages = 3
        }),
        (Error::WindowTables, |b, _| b.tables = 3),
        (Error::RootPrivatePages, |b, _| b.root_private_pages = 41),
        (Error::BundleLimits, |b, _| b.bundle_pages = 1001),
        (Error::BundleLimits, |b, _| b.bundle_entries = 101),
    ];
    for (index, (error, first)) in breaks.iter().enumerate() {
        for (_, second) in &breaks[index..] {
            let (mut facts, mut limits) = (BOOT, LIMITS);
            second(&mut facts, &mut limits);
            first(&mut facts, &mut limits);
            assert_eq!(boot(facts, limits), Err(*error), "{facts:?} {limits:?}");
        }
    }
}
