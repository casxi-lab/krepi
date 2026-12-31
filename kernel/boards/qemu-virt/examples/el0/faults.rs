//! The user faults that the image `vm` takes for its program: the decision which it
//! takes and where the thread goes on after it. It is plain code apart from the
//! image, so the host tests of the board crate have it too.
//!
//! Feature: krepi.kernel.private-memory

use krepi_kernel::address_space::{Cause, classify};

/// The faults of the program of the image.
pub struct Faults {
    /// Whether the next fault of one of the four kinds is taken.
    armed: bool,
    /// The number of the cause of the last one taken and its address, 0 for none.
    taken: [u64; 2],
}

impl Faults {
    /// No fault taken and none to take.
    pub const NONE: Faults = Faults {
        armed: false,
        taken: [0; 2],
    };

    /// Forgets the last fault and lets the image take the next one.
    pub fn arm(&mut self) {
        *self = Faults {
            armed: true,
            ..Faults::NONE
        };
    }

    /// The cause and the address of the fault taken since [`Faults::arm`], 0 for
    /// none, after which none is taken before the next `arm`.
    pub fn read(&mut self) -> [u64; 2] {
        core::mem::replace(self, Faults::NONE).taken
    }

    /// Takes the entry from EL0 at `vector` with `esr` and `far` when it is a data or
    /// an instruction fault, by the translation or by the access, and [`Faults::arm`]
    /// has let it: it keeps the number of the cause in the address-space contract with
    /// the address, takes no further one, and gives the `elr` at which the thread goes
    /// on. After an access that is the instruction after the one at `elr`; after a
    /// fetch it is `link`, the return address in `x30` of the call that made the jump.
    /// None for every other entry, which stays with the core.
    pub fn take(&mut self, vector: u64, esr: u64, far: u64, elr: u64, link: u64) -> Option<u64> {
        let (cause, next) = match classify(vector, esr)?.1? {
            Cause::DataTranslation => (1, elr + 4),
            Cause::DataPermission => (2, elr + 4),
            Cause::InstructionTranslation => (3, link),
            Cause::InstructionPermission => (4, link),
            _ => return None,
        };
        if !self.armed {
            return None;
        }
        *self = Faults {
            armed: false,
            taken: [cause, far],
        };
        Some(next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The vector of a synchronous exception from EL0.
    const SYNCHRONOUS: u64 = 8;
    const FAR: u64 = 0x40_4000_1008;
    const ELR: u64 = 0x40_0000_2000;
    const LINK: u64 = 0x40_0000_3004;

    /// `ESR_EL1` of the exception class `class` with the fault status code `status`.
    fn esr(class: u64, status: u64) -> u64 {
        class << 26 | 1 << 25 | status
    }

    /// Each of the four kinds is taken once for each time that it is armed, with its
    /// cause and its address, at each level of the tables; the thread goes on after
    /// the access or after the jump.
    #[test]
    fn each_kind_of_fault_is_taken_once_for_each_arming() {
        for (class, status, cause, next) in [
            (0x24, 0b0100, 1, ELR + 4),
            (0x24, 0b1100, 2, ELR + 4),
            (0x20, 0b0100, 3, LINK),
            (0x20, 0b1100, 4, LINK),
        ] {
            for level in 0..4 {
                let mut faults = Faults::NONE;
                let entry = |faults: &mut Faults, far| {
                    faults.take(SYNCHRONOUS, esr(class, status | level), far, ELR, LINK)
                };
                assert_eq!(entry(&mut faults, FAR), None, "not armed");
                faults.arm();
                assert_eq!(entry(&mut faults, FAR), Some(next));
                assert_eq!(entry(&mut faults, 0), None, "a second one");
                assert_eq!(faults.read(), [cause, FAR]);
                assert_eq!(faults.read(), [0; 2]);
                assert_eq!(entry(&mut faults, FAR), None, "read");
                faults.arm();
                assert_eq!(faults.read(), [0; 2], "none since the arming");
                assert_eq!(entry(&mut faults, FAR), None, "read without a fault");
            }
        }
    }

    /// Every other entry stays with the core, also while a fault is armed: a
    /// call, the other classes, the other status codes of an abort, and the other
    /// vectors, that of an interrupt among them. The arming stays.
    #[test]
    fn every_other_entry_stays_with_the_core() {
        let mut faults = Faults::NONE;
        faults.arm();
        let abort = |class| (0..64).map(move |status| esr(class, status));
        let other = |esr: &u64| !matches!(esr >> 2 & 0xf, 0b0001 | 0b0011);
        let aborts = [0x20, 0x24].into_iter().flat_map(abort).filter(other);
        let classes = (0..64).filter(|class| ![0x20, 0x24].contains(class));
        for esr in aborts.chain(classes.map(|class| esr(class, 0b0111))) {
            let taken = faults.take(SYNCHRONOUS, esr, FAR, ELR, LINK);
            assert_eq!(taken, None, "{esr:#x}");
        }
        let fault = esr(0x24, 0b0111);
        for vector in (0..16).filter(|&vector| vector != SYNCHRONOUS) {
            let taken = faults.take(vector, fault, FAR, ELR, LINK);
            assert_eq!(taken, None, "{vector}");
        }
        let taken = faults.take(SYNCHRONOUS, fault, FAR, ELR, LINK);
        assert_eq!(taken, Some(ELR + 4));
    }
}
