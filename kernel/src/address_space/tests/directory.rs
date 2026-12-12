//! The seven checks of the boot-bundle directory: for each, a directory
//! that passes at its limit and one that fails by one beyond it; for each
//! pair of consecutive checks whose errors differ, a directory that breaks
//! both and gets the error of the earlier; a directory without a capacity
//! record, one with 8 and one with 9 root's segments, and segments that
//! share a page; and the entries and the capacity record of a directory.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The error of `bundle`.
fn refused(bundle: &Bundle) -> AddressSpaceError {
    bundle.outcome().expect_err("the bundle is refused")
}

/// A bundle of `count` root's segments of one page each, the first RX at
/// the start of the root image range, the others RO in the pages after it,
/// each in the bundle page after the one before it.
fn segments(count: u64) -> Bundle {
    let entries: Vec<Raw> = (0..count)
        .map(|index| {
            let access = if index == 0 { RX } else { RO };
            let address = ROOT_IMAGE_START + index * PAGE;
            Raw::segment(access, (index + 1) * PAGE, PAGE, PAGE, address)
        })
        .collect();
    Bundle::new(count + 1, &entries)
}

/// The bundle of the tests passes every check.
#[test]
fn the_bundle_of_the_tests_passes() {
    assert_eq!(standard().outcome(), Ok(()));
}

/// Check 1: the start and the length on page boundaries and at least the
/// header. One page passes the check, and then fails at check 5 since its
/// entry cannot follow the directory.
#[test]
fn check_1_the_bundle_lies_on_page_boundaries() {
    let bytes = standard().bytes();
    assert!(Directory::parse(&bytes, START).is_ok());
    let range = Err(AddressSpaceError::BundleRange);
    for start in [START + 1, START + 0x800, START + PAGE - 1] {
        assert_eq!(Directory::parse(&bytes, start).map(|_| ()), range);
    }
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(Directory::parse(&longer, START).map(|_| ()), range);
    let shorter = &bytes[..bytes.len() - 1];
    assert_eq!(Directory::parse(shorter, START).map(|_| ()), range);
    assert_eq!(Directory::parse(&[], START).map(|_| ()), range);
    assert_eq!(Directory::parse(&bytes[..63], START).map(|_| ()), range);
    let one = Bundle::new(1, &[Raw::plain(IMAGE, PAGE, 1)]);
    assert_eq!(refused(&one), AddressSpaceError::EntryRange);
}

/// Check 2: the magic and the version.
#[test]
fn check_2_the_magic_and_the_version() {
    let mut magic = standard();
    magic.magic += 1;
    assert_eq!(refused(&magic), AddressSpaceError::Magic);
    magic.magic = u64::from_le_bytes(*b"KREPIBI1");
    assert_eq!(refused(&magic), AddressSpaceError::Magic);
    for version in [0, 2, u32::MAX] {
        let mut bundle = standard();
        bundle.version = version;
        assert_eq!(refused(&bundle), AddressSpaceError::Version);
    }
}

/// Check 3: at least one entry, the size of the directory that follows
/// from its entries, and the size of the bundle. A directory of 84 entries
/// takes exactly the first page of a one-page bundle and passes the check;
/// 85 take 48 bytes more and fail it.
#[test]
fn check_3_the_entries_and_the_sizes() {
    let mut empty = standard();
    (empty.entry_count, empty.directory_bytes) = (0, 64);
    assert_eq!(refused(&empty), AddressSpaceError::DirectoryRange);
    for delta in [1, 48] {
        let mut more = standard();
        more.directory_bytes += delta;
        assert_eq!(refused(&more), AddressSpaceError::DirectoryRange);
        let mut less = standard();
        less.directory_bytes -= delta;
        assert_eq!(refused(&less), AddressSpaceError::DirectoryRange);
    }
    let mut full = Bundle::new(1, &[]);
    (full.entry_count, full.directory_bytes) = (84, 64 + 48 * 84);
    assert_eq!(full.directory_bytes, PAGE);
    assert_eq!(refused(&full), AddressSpaceError::EntryKind);
    (full.entry_count, full.directory_bytes) = (85, 64 + 48 * 85);
    assert_eq!(refused(&full), AddressSpaceError::DirectoryRange);
    for bundle_bytes in [8 * PAGE - 1, 8 * PAGE + 1, 7 * PAGE, 9 * PAGE, 0] {
        let mut bundle = standard();
        bundle.bundle_bytes = bundle_bytes;
        assert_eq!(refused(&bundle), AddressSpaceError::DirectoryRange);
    }
}

/// Check 4: each reserved word of the header.
#[test]
fn check_4_the_reserved_field_of_the_header() {
    for (word, value) in [(0, 1), (1, 1 << 63), (2, u64::MAX)] {
        let mut bundle = standard();
        bundle.reserved[word] = value;
        assert_eq!(refused(&bundle), AddressSpaceError::Reserved);
    }
}

/// Check 5, the kind and the reserved field of an entry: kinds 1 to 4 pass,
/// 0 and 5 do not.
#[test]
fn check_5_the_kind_and_the_reserved_field_of_an_entry() {
    for kind in [0, 5, u32::MAX] {
        let mut bundle = standard();
        bundle.entries[4].kind = kind;
        assert_eq!(refused(&bundle), AddressSpaceError::EntryKind);
    }
    for kind in [SERVICE_MANIFEST, IMAGE] {
        let mut bundle = standard();
        bundle.entries[5].kind = kind;
        assert_eq!(bundle.outcome(), Ok(()));
    }
    let mut reserved = standard();
    reserved.entries[1].reserved = 1;
    assert_eq!(refused(&reserved), AddressSpaceError::Reserved);
}

/// Check 5, the range of an entry: page aligned, not empty, within the
/// bundle without wrapping, after the directory and after the end of the
/// entry before it, each at its limit and one beyond.
#[test]
fn check_5_the_range_of_an_entry() {
    let range = AddressSpaceError::EntryRange;
    let mut unaligned = standard();
    unaligned.entries[3].offset += 1;
    assert_eq!(refused(&unaligned), range);
    let mut empty = standard();
    empty.entries[4].file_bytes = 0;
    empty.entries[4].memory_bytes = 0;
    assert_eq!(refused(&empty), range);
    let mut one = standard();
    (one.entries[4].file_bytes, one.entries[4].memory_bytes) = (1, 1);
    assert_eq!(one.outcome(), Ok(()));
    let mut beyond = standard();
    (beyond.entries[5].file_bytes, beyond.entries[5].memory_bytes) = (PAGE + 1, PAGE + 1);
    assert_eq!(refused(&beyond), range);
    let mut wraps = standard();
    let size = u64::MAX - 0x6fff;
    (wraps.entries[5].file_bytes, wraps.entries[5].memory_bytes) = (size, size);
    assert_eq!(refused(&wraps), range);
    let mut far = standard();
    far.entries[5].offset = !(PAGE - 1);
    assert_eq!(refused(&far), range);
    let mut in_directory = standard();
    in_directory.entries[0].offset = 0;
    assert_eq!(refused(&in_directory), range);
    let mut overlaps = standard();
    overlaps.entries[1].offset = 0x2000;
    assert_eq!(refused(&overlaps), range);
}

/// Check 5, an entry after a directory of more than one page: its first
/// entry may start at the page after the directory and no earlier.
#[test]
fn check_5_the_first_entry_follows_the_directory() {
    let mut entries = std::vec![Raw::plain(IMAGE, 0x1000, PAGE); 85];
    entries[0] = Raw::segment(RX, 0x2000, PAGE, PAGE, ROOT_IMAGE_START);
    for (index, entry) in entries.iter_mut().enumerate().skip(1) {
        entry.offset = 0x2000 + index as u64 * PAGE;
    }
    let bundle = Bundle::new(87, &entries);
    assert_eq!(bundle.directory_bytes, 64 + 48 * 85);
    assert_eq!(bundle.outcome(), Ok(()));
    let mut early = bundle.clone();
    early.entries[0].offset = 0x1000;
    assert_eq!(refused(&early), AddressSpaceError::EntryRange);
}

/// Check 5, the form of an entry that is not a root's segment: no access,
/// no address and a memory size equal to its file size.
#[test]
fn check_5_the_form_of_other_entries() {
    for index in 3..6 {
        let mut access = standard();
        access.entries[index].access = 1;
        assert_eq!(refused(&access), AddressSpaceError::EntryForm);
        let mut address = standard();
        address.entries[index].address = ROOT_IMAGE_START;
        assert_eq!(refused(&address), AddressSpaceError::EntryForm);
        let mut memory = standard();
        memory.entries[index].memory_bytes += 1;
        assert_eq!(refused(&memory), AddressSpaceError::EntryForm);
    }
}

/// Check 5, the number of root's segments: 8 pass and a ninth is refused.
#[test]
fn check_5_eight_segments_pass_and_a_ninth_is_refused() {
    assert_eq!(segments(8).outcome(), Ok(()));
    assert_eq!(refused(&segments(9)), AddressSpaceError::Segment);
    let bytes = segments(8).bytes();
    let directory = Directory::parse(&bytes, START).unwrap();
    assert_eq!(directory.segment_count, 8);
}

/// Check 5, the access, the address and the sizes of a root's segment.
#[test]
fn check_5_the_access_address_and_sizes_of_a_segment() {
    let segment = AddressSpaceError::Segment;
    for access in [0, 4, u32::MAX] {
        let mut bundle = standard();
        bundle.entries[1].access = access;
        assert_eq!(refused(&bundle), segment);
    }
    let mut unaligned = standard();
    unaligned.entries[1].address += 0x800;
    assert_eq!(refused(&unaligned), segment);
    for index in [0, 1] {
        let mut larger = standard();
        larger.entries[index].memory_bytes += 1;
        assert_eq!(refused(&larger), segment);
    }
    let mut equal = standard();
    equal.entries[2].memory_bytes = equal.entries[2].file_bytes;
    assert_eq!(equal.outcome(), Ok(()));
    let mut smaller = standard();
    smaller.entries[2].memory_bytes = smaller.entries[2].file_bytes - 1;
    assert_eq!(refused(&smaller), segment);
}

/// Check 5, the range of a root's segment in memory: from the start of the
/// root image range and to its end, rounded up to a page, and no further.
#[test]
fn check_5_a_segment_lies_in_the_root_image_range() {
    let segment = AddressSpaceError::Segment;
    let mut below = standard();
    below.entries[0].address = ROOT_IMAGE_START - PAGE;
    assert_eq!(refused(&below), segment);
    let last = ROOT_IMAGE_END - PAGE;
    let mut end = standard();
    (end.entries[1].address, end.entries[1].memory_bytes) = (last, PAGE);
    end.entries[1].file_bytes = PAGE;
    assert_eq!(end.outcome(), Ok(()));
    let mut partial = standard();
    partial.entries[1].address = last;
    assert_eq!(partial.outcome(), Ok(()));
    let mut beyond = standard();
    beyond.entries[2].address = last;
    assert_eq!(refused(&beyond), segment);
    let mut after = standard();
    after.entries[1].address = ROOT_IMAGE_END;
    assert_eq!(refused(&after), segment);
    let mut high = standard();
    high.entries[1].address = !(PAGE - 1);
    assert_eq!(refused(&high), segment);
}

/// Check 5, segments that share a page in memory are refused, adjacent
/// ones pass, and every earlier segment is compared.
#[test]
fn check_5_segments_that_share_a_page_are_refused() {
    let segment = AddressSpaceError::Segment;
    let mut shared = standard();
    shared.entries[1].address = ROOT_IMAGE_START + PAGE;
    assert_eq!(refused(&shared), segment);
    let mut same = standard();
    same.entries[2].address = ROOT_IMAGE_START;
    assert_eq!(refused(&same), segment);
    let mut wide = standard();
    wide.entries[2].address = ROOT_IMAGE_START + 0x5000;
    wide.entries[1].address = ROOT_IMAGE_START + 0x8000;
    wide.entries[2].memory_bytes = 0x3001;
    assert_eq!(refused(&wide), segment);
    let mut before = standard();
    before.entries[0].address = ROOT_IMAGE_START + 0x4000;
    before.entries[1].address = ROOT_IMAGE_START;
    before.entries[2].address = ROOT_IMAGE_START + 0x1000;
    before.root_entry = ROOT_IMAGE_START + 0x4000;
    assert_eq!(before.outcome(), Ok(()));
    before.entries[2].address = ROOT_IMAGE_START + 0x2000;
    assert_eq!(refused(&before), segment);
    let mut eight = segments(8);
    eight.entries[7].address = ROOT_IMAGE_START;
    assert_eq!(refused(&eight), segment);
}

/// Check 6: at least one root's segment, and a root entry that is a
/// multiple of 4 in an RX segment, up to its last word.
#[test]
fn check_6_the_root_entry() {
    let root = AddressSpaceError::RootEntry;
    let none = Bundle::new(2, &[Raw::plain(CAPACITY_RECORD, PAGE, 0x40)]);
    assert_eq!(refused(&none), root);
    let mut last = standard();
    last.root_entry = ROOT_IMAGE_START + 0x1800 - 4;
    assert_eq!(last.outcome(), Ok(()));
    last.root_entry += 4;
    assert_eq!(refused(&last), root);
    let mut below = standard();
    below.root_entry = ROOT_IMAGE_START - 4;
    assert_eq!(refused(&below), root);
    for offset in [1, 2, 3] {
        let mut odd = standard();
        odd.root_entry += offset;
        assert_eq!(refused(&odd), root);
    }
    let mut data = standard();
    data.root_entry = ROOT_IMAGE_START + 0x2000;
    assert_eq!(refused(&data), root);
    data.root_entry = ROOT_IMAGE_START + 0x3000;
    assert_eq!(refused(&data), root);
    let mut second = segments(3);
    second.entries[2].access = RX;
    second.root_entry = ROOT_IMAGE_START + 2 * PAGE + 0x100;
    assert_eq!(second.outcome(), Ok(()));
}

/// Check 7: one capacity record passes, a second is refused.
#[test]
fn check_7_at_most_one_capacity_record() {
    let mut two = standard();
    two.entries[4].kind = CAPACITY_RECORD;
    assert_eq!(refused(&two), AddressSpaceError::CapacityRecords);
    let mut three = two.clone();
    three.entries[5].kind = CAPACITY_RECORD;
    assert_eq!(refused(&three), AddressSpaceError::CapacityRecords);
}

/// For each pair of consecutive checks whose errors differ, a directory
/// that breaks both gets the error of the earlier.
#[test]
fn the_earlier_of_two_broken_checks_gives_its_error() {
    let bytes = {
        let mut bundle = standard();
        bundle.magic = 0;
        bundle.bytes()
    };
    let range = Err(AddressSpaceError::BundleRange);
    assert_eq!(Directory::parse(&bytes, START + 1).map(|_| ()), range);
    let mut magic = standard();
    (magic.magic, magic.version) = (0, 2);
    assert_eq!(refused(&magic), AddressSpaceError::Magic);
    let mut version = standard();
    (version.version, version.entry_count) = (2, 0);
    assert_eq!(refused(&version), AddressSpaceError::Version);
    let mut directory = standard();
    (directory.bundle_bytes, directory.reserved[0]) = (0, 1);
    assert_eq!(refused(&directory), AddressSpaceError::DirectoryRange);
    let mut reserved = standard();
    (reserved.reserved[2], reserved.entries[0].kind) = (1, 0);
    assert_eq!(refused(&reserved), AddressSpaceError::Reserved);
    let mut entries = standard();
    (entries.entries[3].kind, entries.root_entry) = (9, 2);
    assert_eq!(refused(&entries), AddressSpaceError::EntryKind);
    let mut root = standard();
    (root.root_entry, root.entries[4].kind) = (2, CAPACITY_RECORD);
    assert_eq!(refused(&root), AddressSpaceError::RootEntry);
}

/// Within check 5 an entry is checked in the order of its rule, and an
/// earlier entry before a later one.
#[test]
fn the_parts_of_check_5_keep_their_order() {
    let mut kind = standard();
    (kind.entries[3].kind, kind.entries[3].reserved) = (0, 1);
    assert_eq!(refused(&kind), AddressSpaceError::EntryKind);
    let mut reserved = standard();
    (reserved.entries[3].reserved, reserved.entries[3].offset) = (1, 0x5001);
    assert_eq!(refused(&reserved), AddressSpaceError::Reserved);
    let mut form = standard();
    (form.entries[3].offset, form.entries[3].access) = (0x5001, 1);
    assert_eq!(refused(&form), AddressSpaceError::EntryRange);
    let mut segment = standard();
    (segment.entries[1].offset, segment.entries[1].access) = (0x2000, 0);
    assert_eq!(refused(&segment), AddressSpaceError::EntryRange);
    let mut earlier = standard();
    (earlier.entries[1].access, earlier.entries[4].kind) = (0, 0);
    assert_eq!(refused(&earlier), AddressSpaceError::Segment);
    let mut later = standard();
    (later.entries[1].kind, later.entries[4].access) = (0, 1);
    assert_eq!(refused(&later), AddressSpaceError::EntryKind);
}

/// The entries in the order of the directory, with the access of a root's
/// segment and none for the other kinds; no entry beyond the last.
#[test]
fn the_entries_are_given_in_their_order() {
    let bytes = standard().bytes();
    let directory = Directory::parse(&bytes, START).unwrap();
    let rx = directory.entry(0).unwrap();
    let expected = Entry {
        kind: EntryKind::RootSegment,
        access: Some(Access::ReadExecute),
        offset: 0x1000,
        file_bytes: 0x1800,
        memory_bytes: 0x1800,
        address: ROOT_IMAGE_START,
    };
    assert_eq!(rx, expected);
    let rw = directory.entry(2).unwrap();
    assert_eq!(
        (rw.access, rw.memory_bytes),
        (Some(Access::ReadWrite), 0x2100)
    );
    let kinds = [
        EntryKind::CapacityRecord,
        EntryKind::ServiceManifest,
        EntryKind::Image,
    ];
    for (index, kind) in (3..6).zip(kinds) {
        let entry = directory.entry(index).unwrap();
        assert_eq!((entry.kind, entry.access, entry.address), (kind, None, 0));
    }
    assert_eq!(directory.entry(6), None);
    assert_eq!(directory.entry(u32::MAX), None);
}

/// The capacity record is the bytes of its entry; a directory without one
/// gives none.
#[test]
fn the_capacity_record_is_the_bytes_of_its_entry() {
    let mut bundle = standard();
    let mut bytes = bundle.bytes();
    for (index, byte) in bytes[0x5000..0x5040].iter_mut().enumerate() {
        *byte = index as u8 + 1;
    }
    let directory = Directory::parse(&bytes, START).unwrap();
    let record = directory.capacity_record().unwrap();
    assert_eq!(record.len(), 0x40);
    assert_eq!((record[0], record[0x3f]), (1, 0x40));
    bundle.entries[3].kind = SERVICE_MANIFEST;
    let without = bundle.bytes();
    let directory = Directory::parse(&without, START).unwrap();
    assert_eq!(directory.capacity_record(), None);
}
