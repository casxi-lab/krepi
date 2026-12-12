//! The examples of the feature document
//! `docs/features/kernel/user-execution.md`, one test for each, named by
//! its number.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// Example 1: an allocator of two ASIDs gives ASIDs 1 and 2 at generation
/// 1; after the release of ASID 1 it gives ASID 1 again at generation 2.
#[test]
fn ex1_the_lowest_free_asid_with_a_new_generation() {
    let mut asids = Asids::new(2, asid_capacity(0b0010, 0)).unwrap();
    assert_eq!(allocate(&mut asids), Ok(token(1, 1)));
    assert_eq!(allocate(&mut asids), Ok(token(2, 1)));
    release(&mut asids, token(1, 1)).unwrap();
    assert_eq!(allocate(&mut asids), Ok(token(1, 2)));
}

/// Example 2: the plan of an address space that CPUs 0 and 1 joined names
/// both CPUs; until `release` confirms it, ASID 1 stays held.
#[test]
fn ex2_an_asid_stays_held_until_its_plan_is_confirmed() {
    let mut asids = Asids::new(1, 255).unwrap();
    let mut space = Space::new(allocate(&mut asids).unwrap());
    space.join(0);
    space.join(1);
    let plan = asids.release_plan(&space).unwrap();
    assert_eq!((plan.asid(), plan.cpus()), (1, 0b11));
    assert_eq!(asids.choose(), Err(AddressSpaceError::Exhausted));
    asids.release(plan).unwrap();
    assert_eq!(asids.choose().map(|choice| choice.asid), Ok(1));
}

/// Example 3: the value of `TTBR0_EL1` for ASID 3 and a root at
/// `0x40080000`.
#[test]
fn ex3_the_value_of_ttbr0() {
    let space = Space::new(token(3, 1));
    assert_eq!(space.ttbr0(0x4008_0000), 0x0003_0000_4008_0000);
}

/// Example 4: a buffer of `0x2001` bytes at address 0 with a limit of
/// `0x2000` is refused with `TooLong`, although its address lies outside
/// the window; this is the rejected input of the feature.
#[test]
fn ex4_a_buffer_longer_than_its_limit_is_refused_first() {
    let result = check_range(0, 0x2001, EL0_START, EL0_END, 0x2000);
    assert_eq!(result, Err(AddressSpaceError::TooLong));
    let shorter = check_range(0, 0x2000, EL0_START, EL0_END, 0x2000);
    assert_eq!(shorter, Err(AddressSpaceError::Address));
}

/// Example 5: a directory with nine root's segments is refused with
/// `Segment`; with eight it passes.
#[test]
fn ex5_a_ninth_root_segment_is_refused() {
    let segment = |index: u64| {
        let access = if index == 0 { RX } else { RO };
        let address = ROOT_IMAGE_START + index * PAGE;
        Raw::segment(access, (index + 1) * PAGE, PAGE, PAGE, address)
    };
    let nine: Vec<Raw> = (0..9).map(segment).collect();
    let bundle = Bundle::new(10, &nine);
    assert_eq!(bundle.outcome(), Err(AddressSpaceError::Segment));
    assert_eq!(Bundle::new(9, &nine[..8]).outcome(), Ok(()));
}

/// Example 6: a read of the guard of a stack, a Data Abort with a
/// translation fault at level 3, is the class `DataAbort` with the cause
/// `DataTranslation`.
#[test]
fn ex6_a_read_of_a_guard_page_is_a_data_translation_fault() {
    let esr = 0x24 << 26 | 1 << 25 | 0b00_0111;
    let class = Some((Exception::DataAbort, Some(Cause::DataTranslation)));
    assert_eq!(classify(8, esr), class);
}
