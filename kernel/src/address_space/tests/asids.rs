//! The ASID width and the process capacity at boot, the allocator with its
//! choices, takes, generations, release plans and releases, the CPU record
//! and the value of `TTBR0_EL1`.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

impl Asids {
    /// Gives every free ASID the last generation, which the tests of the module
    /// `creation` cannot reach. Only this test module defines it.
    pub(crate) fn spend(&mut self) {
        for slot in self.slots.iter_mut().filter(|slot| !slot.held) {
            slot.generation = u64::MAX;
        }
    }
}

/// The four combinations of `ASIDBits` `0b0010` or another value and
/// `TCR_EL1.AS` 1 or 0: 16-bit ASIDs only for `0b0010` with `AS` 1.
#[test]
fn asid_capacity_gives_255_unless_both_fields_select_16_bits() {
    assert_eq!(asid_capacity(0b0010, 1), 65_535);
    assert_eq!(asid_capacity(0b0010, 0), 255);
    assert_eq!(asid_capacity(0b0000, 1), 255);
    assert_eq!(asid_capacity(0b0000, 0), 255);
}

/// 255 processes fit 8-bit ASIDs and 256 do not; with 16-bit ASIDs the 255
/// slots of an allocator still bound the process capacity.
#[test]
fn check_processes_refuses_a_capacity_above_the_asids_or_the_slots() {
    assert_eq!(check_processes(255, 255), Ok(()));
    assert_eq!(
        check_processes(256, 255),
        Err(AddressSpaceError::AsidCapacity)
    );
    assert_eq!(check_processes(0, 255), Ok(()));
    assert_eq!(check_processes(255, 65_535), Ok(()));
    assert_eq!(
        check_processes(256, 65_535),
        Err(AddressSpaceError::AsidCapacity)
    );
    assert_eq!(
        check_processes(65_536, 65_535),
        Err(AddressSpaceError::AsidCapacity)
    );
}

/// `Asids::new` refuses 0 ASIDs, more than the ASID capacity and more than
/// the 255 slots of an allocator, and gives every slot free at generation 0
/// otherwise.
#[test]
fn new_refuses_zero_and_more_than_the_capacity_or_the_slots() {
    assert_eq!(
        Asids::new(0, 255).err(),
        Some(AddressSpaceError::AsidCapacity)
    );
    assert_eq!(
        Asids::new(3, 2).err(),
        Some(AddressSpaceError::AsidCapacity)
    );
    assert_eq!(
        Asids::new(256, 255).err(),
        Some(AddressSpaceError::AsidCapacity)
    );
    assert_eq!(
        Asids::new(256, 65_535).err(),
        Some(AddressSpaceError::AsidCapacity)
    );
    let asids = Asids::new(255, 65_535).unwrap();
    assert_eq!(asids.count, 255);
    let free = AsidSlot {
        held: false,
        generation: 0,
    };
    assert!(asids.slots.iter().all(|slot| *slot == free));
    assert_eq!(Asids::new(2, 2).unwrap().count, 2);
}

/// `choose` gives the lowest free ASID with the next generation of its slot
/// and writes nothing; `take` marks it held and gives the token, whose
/// `asid` is the ASID of the choice.
#[test]
fn choose_gives_the_lowest_free_asid_and_take_holds_it() {
    let mut asids = Asids::new(3, 255).unwrap();
    let before = asids.slots;
    let choice = asids.choose().unwrap();
    assert_eq!(
        choice,
        AsidChoice {
            slot: 0,
            asid: 1,
            generation: 1,
        }
    );
    assert_eq!(asids.choose().as_ref(), Ok(&choice));
    assert_eq!(asids.slots, before);
    let first = asids.take(choice);
    assert_eq!(first, token(1, 1));
    assert_eq!(first.asid(), 1);
    assert_eq!(allocate(&mut asids), Ok(token(2, 1)));
    assert_eq!(allocate(&mut asids), Ok(token(3, 1)));
    assert_eq!(asids.choose(), Err(AddressSpaceError::Exhausted));
    release(&mut asids, token(2, 1)).unwrap();
    assert_eq!(asids.choose().unwrap().asid, 2);
    assert_eq!(allocate(&mut asids), Ok(token(2, 2)));
}

/// A generation grows by one at each take and stays at its last value: an
/// ASID at $2^{64} - 1$ is skipped, and when it is the only free one
/// `choose` gives `GenerationExhausted`, not `Exhausted`.
#[test]
fn an_exhausted_generation_is_skipped_and_never_wraps() {
    let mut asids = Asids::new(2, 255).unwrap();
    asids.slots[0].generation = u64::MAX - 1;
    let last = allocate(&mut asids).unwrap();
    assert_eq!(last, token(1, u64::MAX));
    release(&mut asids, last).unwrap();
    assert_eq!(asids.slots[0].generation, u64::MAX);
    assert_eq!(allocate(&mut asids), Ok(token(2, 1)));
    let before = asids.slots;
    assert_eq!(asids.choose(), Err(AddressSpaceError::GenerationExhausted));
    assert_eq!(asids.slots, before);
    release(&mut asids, token(2, 1)).unwrap();
    assert_eq!(allocate(&mut asids), Ok(token(2, 2)));
    let mut spent = Asids::new(1, 255).unwrap();
    spent.slots[0].generation = u64::MAX;
    assert_eq!(spent.choose(), Err(AddressSpaceError::GenerationExhausted));
}

/// An allocator scans only its own ASIDs: a free slot beyond its number of
/// ASIDs is never chosen.
#[test]
fn choose_scans_only_the_asids_of_the_allocator() {
    let mut asids = Asids::new(1, 255).unwrap();
    assert_eq!(allocate(&mut asids), Ok(token(1, 1)));
    assert_eq!(asids.choose(), Err(AddressSpaceError::Exhausted));
    assert!(!asids.slots[1].held);
}

/// The release plan holds the token and the CPUs of the CPU record; the
/// ASID stays held until `release`, which frees it and keeps its
/// generation.
#[test]
fn a_release_plan_keeps_the_asid_held_until_release() {
    let mut asids = Asids::new(1, 255).unwrap();
    let held = allocate(&mut asids).unwrap();
    let mut space = Space::new(held);
    space.join(0);
    space.join(3);
    let plan = asids.release_plan(&space).unwrap();
    assert_eq!(plan.asid(), 1);
    assert_eq!(plan.cpus(), 0b1001);
    assert_eq!(asids.choose(), Err(AddressSpaceError::Exhausted));
    assert_eq!(asids.release(plan), Ok(()));
    assert_eq!(
        asids.slots[0],
        AsidSlot {
            held: false,
            generation: 1,
        }
    );
    assert_eq!(allocate(&mut asids), Ok(token(1, 2)));
}

/// `release_plan` and `release` refuse a token of ASID 0, of an ASID above
/// the number of ASIDs, of a free ASID and of another generation with
/// `InvalidToken`, and change nothing.
#[test]
fn invalid_tokens_give_no_plan_and_change_nothing() {
    let mut asids = Asids::new(2, 255).unwrap();
    let held = allocate(&mut asids).unwrap();
    let before = asids.slots;
    for wrong in [
        token(0, 1),
        token(3, 1),
        token(1, 2),
        token(1, 0),
        token(2, 0),
        token(2, 1),
    ] {
        let refused = asids.release_plan(&Space::new(wrong));
        assert_eq!(refused, Err(AddressSpaceError::InvalidToken), "{wrong:?}");
        let plan = ReleasePlan {
            token: wrong,
            cpus: 0,
        };
        assert_eq!(asids.release(plan), Err(AddressSpaceError::InvalidToken));
        assert_eq!(asids.slots, before);
    }
    let plan = asids.release_plan(&Space::new(held)).unwrap();
    asids.release(plan).unwrap();
    let after = asids.slots;
    assert_eq!(asids.release(plan), Err(AddressSpaceError::InvalidToken));
    assert_eq!(asids.slots, after);
}

/// A plan of an earlier generation is refused by `release` once the ASID
/// has been released and taken again.
#[test]
fn release_checks_the_token_of_the_plan_again() {
    let mut asids = Asids::new(1, 255).unwrap();
    let first = allocate(&mut asids).unwrap();
    let plan = asids.release_plan(&Space::new(first)).unwrap();
    asids.release(plan).unwrap();
    let second = allocate(&mut asids).unwrap();
    assert_eq!(second, token(1, 2));
    assert_eq!(asids.release(plan), Err(AddressSpaceError::InvalidToken));
    assert!(asids.slots[0].held);
}

/// All 255 ASIDs of an allocator of 255 are taken in order, each at
/// generation 1, and the 256th allocation is refused.
#[test]
fn an_allocator_of_255_gives_asids_1_to_255() {
    let mut asids = Asids::new(255, 255).unwrap();
    for asid in 1..=255 {
        assert_eq!(allocate(&mut asids), Ok(token(asid, 1)));
    }
    assert_eq!(asids.choose(), Err(AddressSpaceError::Exhausted));
}

/// `Space::new` starts with an empty CPU record; `join` sets the bit of its
/// CPU once and keeps the others. A number of 64 or more, which no caller
/// gives since it is not a CPU of the topology, adds nothing: the defence of
/// the check.
#[test]
fn join_adds_one_cpu_to_the_record() {
    let mut space = Space::new(token(5, 7));
    assert_eq!(space.cpus, 0);
    space.join(2);
    space.join(2);
    assert_eq!(space.cpus, 0b100);
    space.join(63);
    assert_eq!(space.cpus, 0b100 | 1 << 63);
    space.join(64);
    space.join(u32::MAX);
    assert_eq!(space.cpus, 0b100 | 1 << 63);
    assert_eq!(space.token, token(5, 7));
}

/// `ttbr0` puts the root in bits 1 to 47 with `CnP` 0 and the ASID in bits
/// 48 to 63.
#[test]
fn ttbr0_holds_the_root_and_the_asid() {
    let space = Space::new(token(1, 1));
    assert_eq!(space.ttbr0(0x4321_5000), 0x0001_0000_4321_5000);
    let last = Space::new(token(255, 9));
    assert_eq!(last.ttbr0(0x7f_ffff_f000), 0x00ff_007f_ffff_f000);
    let wide = Space::new(token(0xffff, 1));
    assert_eq!(wide.ttbr0(0x1000), 0xffff_0000_0000_1000);
    assert_eq!(space.ttbr0(0x4321_5001), 0x0001_0000_4321_5000);
    assert_eq!(space.ttbr0(0xffff_8000_0000_1000), 0x0001_8000_0000_1000);
}
