//! The ASID allocator and the record of an address space: the allocation of
//! an ASID as a choice and its take, the release of an ASID as a plan and
//! its confirmation, the CPU record and the value of `TTBR0_EL1`.
//!
//! Feature: krepi.kernel.user-execution
//!
//! An ASID is allocated in two phases: `choose` writes nothing and gives the
//! lowest free ASID whose generation is not exhausted, and `take` marks it
//! held. It is released in two phases as well: `release_plan` checks the
//! token and writes nothing, the architecture crate invalidates the ASID on
//! each CPU of the plan, and `release` checks the token again and frees the
//! slot. A generation grows by one at each take and never wraps.

use super::{
    AddressSpaceError, AsidChoice, AsidSlot, AsidToken, Asids, MAX_ASIDS, ReleasePlan, Space,
};

/// A slot that no take has reached: free at generation 0.
const FREE: AsidSlot = AsidSlot {
    held: false,
    generation: 0,
};

/// The bits of `TTBR0_EL1` that hold the base address of the root, bits 1
/// to 47; bit 0, `CnP`, stays 0.
const BASE_ADDRESS: u64 = 0x0000_ffff_ffff_fffe;

/// The bit of the ASID in `TTBR0_EL1`.
const ASID_SHIFT: u64 = 48;

/// The CPU numbers that the 64 bits of a CPU record hold, 0 to 63; the
/// topology has at most 4 CPUs.
const RECORD_CPUS: u32 = 64;

impl Asids {
    /// `Asids::new(processes, capacity)`: the allocator of the ASIDs 1 to
    /// `processes`, every slot free at generation 0. It refuses a number of
    /// ASIDs of 0, above the ASID capacity `capacity` or above the 255 ASIDs
    /// that an allocator holds with `AsidCapacity`.
    pub fn new(processes: u32, capacity: u32) -> Result<Asids, AddressSpaceError> {
        if processes == 0 || processes > capacity || processes as usize > MAX_ASIDS {
            return Err(AddressSpaceError::AsidCapacity);
        }
        Ok(Asids {
            slots: [FREE; MAX_ASIDS],
            count: processes as usize,
        })
    }

    /// `choose`: the lowest ASID whose slot is free and whose generation is
    /// below $2^{64} - 1$, without writing. It refuses with `Exhausted` when
    /// every ASID is held, and with `GenerationExhausted` when the only free
    /// ASIDs have reached the last generation.
    pub fn choose(&self) -> Result<AsidChoice, AddressSpaceError> {
        lowest_free(&self.slots, self.count)
    }

    /// `take(choice)`, under the token under which `choose` gave the
    /// choice: marks the slot held, raises its generation by one and gives
    /// the token of the ASID with the new generation. It does not fail.
    pub fn take(&mut self, choice: AsidChoice) -> AsidToken {
        self.slots[choice.slot] = AsidSlot {
            held: true,
            generation: choice.generation,
        };
        AsidToken {
            asid: choice.asid,
            generation: choice.generation,
        }
    }

    /// `release_plan(space)`: checks the token of the address space without
    /// writing and gives the release plan, the token with the CPUs of the
    /// CPU record. It refuses a token of ASID 0 or above the number of
    /// ASIDs, of a free ASID or of another generation with `InvalidToken`
    /// and gives no plan.
    #[allow(dead_code)]
    pub(crate) fn release_plan(&self, space: &Space) -> Result<ReleasePlan, AddressSpaceError> {
        let token = space.token;
        if holds(&self.slots, self.count, token) {
            Ok(ReleasePlan {
                token,
                cpus: space.cpus,
            })
        } else {
            Err(AddressSpaceError::InvalidToken)
        }
    }

    /// `release(plan)`, after the ASID of the plan was invalidated on each
    /// CPU of the plan: checks the token of the plan again, frees the slot
    /// and leaves its generation as it is. It refuses a token that names no
    /// held ASID of its generation with `InvalidToken` and changes nothing.
    #[allow(dead_code)]
    pub(crate) fn release(&mut self, plan: ReleasePlan) -> Result<(), AddressSpaceError> {
        let token = plan.token;
        if holds(&self.slots, self.count, token) {
            let slot = (token.asid - 1) as usize;
            self.slots[slot].held = false;
            Ok(())
        } else {
            Err(AddressSpaceError::InvalidToken)
        }
    }
}

/// The lowest free ASID among the first `count` slots whose generation is
/// not exhausted, or the error of `choose`.
fn lowest_free(
    slots: &[AsidSlot; MAX_ASIDS],
    count: usize,
) -> Result<AsidChoice, AddressSpaceError> {
    let mut index = 0;
    let mut spent = false;
    while index < count {
        let slot = slots[index];
        if !slot.held {
            if slot.generation < u64::MAX {
                return Ok(AsidChoice {
                    slot: index,
                    asid: (index + 1) as u16,
                    generation: slot.generation + 1,
                });
            }
            spent = true;
        }
        index += 1;
    }
    if spent {
        Err(AddressSpaceError::GenerationExhausted)
    } else {
        Err(AddressSpaceError::Exhausted)
    }
}

/// Whether `token` names a held ASID of the first `count` slots at its
/// generation.
fn holds(slots: &[AsidSlot; MAX_ASIDS], count: usize, token: AsidToken) -> bool {
    if token.asid == 0 || token.asid as usize > count {
        return false;
    }
    let slot = slots[(token.asid - 1) as usize];
    slot.held && slot.generation == token.generation
}

impl AsidToken {
    /// The ASID of the token.
    pub fn asid(self) -> u16 {
        self.asid
    }
}

impl ReleasePlan {
    /// The ASID that the plan invalidates.
    pub fn asid(self) -> u16 {
        self.token.asid
    }

    /// The CPUs of the plan, on each of which the ASID is invalidated: bit
    /// `n` set for CPU `n`.
    pub fn cpus(self) -> u64 {
        self.cpus
    }
}

impl Space {
    /// `Space::new(token)`: the record of a new address space with the
    /// token of its ASID and an empty CPU record.
    pub fn new(token: AsidToken) -> Space {
        Space { token, cpus: 0 }
    }

    /// `join(cpu)`: adds CPU `cpu`, a logical ID of the topology, to the CPU
    /// record, before that CPU first writes the root of the address space
    /// into its `TTBR0_EL1`. It does not fail. A number of 64 or more is not
    /// a CPU of the topology and no caller gives it; the check is only a
    /// defence, which adds nothing.
    pub fn join(&mut self, cpu: u32) {
        if cpu < RECORD_CPUS {
            self.cpus |= 1 << cpu;
        }
    }

    /// `ttbr0(root)`: the value of `TTBR0_EL1` for the address space: the
    /// physical address of the root, a multiple of 4096, in bits 1 to 47,
    /// `CnP`, bit 0, 0, and the ASID in bits 48 to 63.
    pub fn ttbr0(&self, root: u64) -> u64 {
        (root & BASE_ADDRESS) | ((self.token.asid as u64) << ASID_SHIFT)
    }
}
