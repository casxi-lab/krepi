//! The root program of the test image of the creation operations: it creates
//! endpoints and notifications at EL0 and has the staging of a child refused, with
//! the numbers and the statuses of `krepi-abi`.
//!
//! Feature: krepi.kernel.creation
//!
//! Its self-checks `created`, `denied`, `quota`, `occupied` and `rounds` are each
//! about one case, for an endpoint from bit 0 on and for a notification from bit
//! 32 on, a bit for each step; `staging` is about the staging calls. The functions
//! give the steps in the order of their bits. The steps compare the counts of the
//! four pools, which the image gives, with those that they expect, and each case
//! closes what it has made. Every slot of the table is free before the first case
//! that names it, so its first handle has the generation 1. After its self-checks
//! the program ends the case.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use core::array::from_fn;
    use krepi_abi::operation::{CLOSE, COPY, CREATE_ENDPOINT, CREATE_NOTIFICATION, DERIVE};
    use krepi_abi::operation::{SPAWN_ABORT, SPAWN_BEGIN, SPAWN_GRANT};
    use krepi_abi::right::{GRANT, OBSERVE};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE};
    use krepi_abi::status::{OK, OVERFLOW, PERMISSION_DENIED};
    use krepi_harness::{ROOT, THREAD, check, counts, finish, handle, operate};

    /// A kind of object that the root creates.
    #[derive(Clone, Copy)]
    struct Kind {
        /// The operation that creates one.
        operation: u64,
        /// The place of its pool in the counts.
        pool: usize,
        /// The objects that the root can have at once: the capacity of the pool
        /// less its control reserve, in the capacity record of the image.
        limit: u64,
        /// The first slot of the table of the root that its cases use.
        first: u64,
    }

    /// The kinds, in the order of their bits. The root has two capabilities from
    /// its boot, and the limits are far below the other 254 slots of its table.
    const KINDS: [Kind; 2] = [
        Kind {
            operation: CREATE_ENDPOINT,
            pool: 2,
            limit: 5,
            first: 2,
        },
        Kind {
            operation: CREATE_NOTIFICATION,
            pool: 3,
            limit: 7,
            first: 32,
        },
    ];

    impl Kind {
        /// A creation by the right of the handle `create`, with the first
        /// capability in `slot`; an endpoint is bound to the thread of the root.
        fn create(self, create: u64, slot: u64) -> [u64; 6] {
            let arguments = if self.operation == CREATE_ENDPOINT {
                [create, THREAD, slot, 0, 0]
            } else {
                [create, slot, 0, 0, 0]
            };
            operate(self.operation, arguments)
        }

        /// The counts `before` with `number` more objects of the kind.
        fn more(self, before: [u64; 4], number: u64) -> [u64; 4] {
            from_fn(|pool| before[pool] + if pool == self.pool { number } else { 0 })
        }
    }

    /// The registers of a call that passes with the result `result` in `x1`.
    const fn gives(result: u64) -> [u64; 6] {
        [OK, result, 0, 0, 0, 0]
    }

    /// The registers of a call that is refused with `status`.
    const fn refused(status: u64) -> [u64; 6] {
        [status, 0, 0, 0, 0, 0]
    }

    /// A copy of the capability `source` into `slot`.
    fn copy(source: u64, slot: u64) -> [u64; 6] {
        operate(COPY, [source, slot, 0, 0, 0])
    }

    /// The close of the capability `handle`.
    fn close(handle: u64) -> [u64; 6] {
        operate(CLOSE, [handle, 0, 0, 0, 0])
    }

    /// A creation: it passes with the handle of the slot; the pool has one more
    /// object and the others are as they were; a copy of the capability passes;
    /// the object goes with the last of the two.
    fn created(kind: Kind) -> [bool; 6] {
        let (slot, other, before) = (kind.first, kind.first + 1, counts());
        [
            kind.create(ROOT, slot) == gives(handle(slot, 1)),
            counts() == kind.more(before, 1),
            copy(handle(slot, 1), other) == gives(handle(other, 1)),
            close(handle(slot, 1)) == gives(0),
            close(handle(other, 1)) == gives(0),
            counts() == before,
        ]
    }

    /// A creation without the right: the root derives a capability to its process
    /// without CREATE; by that one the creation is refused and changes no count; by
    /// the first capability the same creation passes, with the first handle of the
    /// slot; and the two capabilities close.
    fn denied(kind: Kind) -> [bool; 7] {
        let (weak, slot, before) = (kind.first + 2, kind.first + 3, counts());
        let rights = OBSERVE | GRANT;
        [
            operate(DERIVE, [ROOT, rights, weak, 0, 0]) == gives(handle(weak, 1)),
            kind.create(handle(weak, 1), slot) == refused(PERMISSION_DENIED),
            counts() == before,
            kind.create(ROOT, slot) == gives(handle(slot, 1)),
            close(handle(weak, 1)) == gives(0),
            close(handle(slot, 1)) == gives(0),
            counts() == before,
        ]
    }

    /// The limit of the root. Bits 0 to 6: a creation for each object of the limit,
    /// each into a slot of its own; bits 8 to 15: the close of each of these slots
    /// and of the one after them. Bit 16: one creation more, into that empty slot,
    /// is refused; bit 17: the count stays at the limit; bit 18: once the first
    /// object is closed, the same creation passes; bit 19: the count is at the limit
    /// again; bit 20: after the other closes the counts are as they were.
    fn quota(kind: Kind) -> [bool; 21] {
        let (first, before) = (kind.first + 4, counts());
        let (last, full) = (first + kind.limit, kind.more(before, kind.limit));
        let mut held = [true; 21];
        for slot in first..last {
            let made = kind.create(ROOT, slot);
            held[(slot - first) as usize] = made == gives(handle(slot, 1));
        }
        held[16] = kind.create(ROOT, last) == refused(OVERFLOW);
        held[17] = counts() == full;
        held[8] = close(handle(first, 1)) == gives(0);
        held[18] = kind.create(ROOT, last) == gives(handle(last, 1));
        held[19] = counts() == full;
        for slot in first + 1..=last {
            held[(8 + slot - first) as usize] = close(handle(slot, 1)) == gives(0);
        }
        held[20] = counts() == before;
        held
    }

    /// A creation into a slot that is taken: a copy of a capability takes it; the
    /// creation is refused and changes no count; the capability in the slot can
    /// still be copied; the two copies close; the same creation passes, with the
    /// next handle of the slot; and it closes.
    fn occupied(kind: Kind) -> [bool; 9] {
        let (slot, other, before) = (kind.first + 12, kind.first + 13, counts());
        [
            copy(ROOT, slot) == gives(handle(slot, 1)),
            kind.create(ROOT, slot) == refused(INVALID_STATE),
            counts() == before,
            copy(handle(slot, 1), other) == gives(handle(other, 1)),
            close(handle(other, 1)) == gives(0),
            close(handle(slot, 1)) == gives(0),
            kind.create(ROOT, slot) == gives(handle(slot, 2)),
            close(handle(slot, 2)) == gives(0),
            counts() == before,
        ]
    }

    /// Three rounds in the same two slots. Bits 0 to 2: the rounds, each with all
    /// of its steps; from bits 8, 16 and 24 on the steps of each: the creation, with
    /// the next handle of the slot; a copy; the close of the copy, after which the
    /// object is still there; the close of the last capability, after which the
    /// counts are those before the first round; and the refusal of both handles.
    fn rounds(kind: Kind) -> [bool; 32] {
        let (slot, other, before) = (kind.first + 14, kind.first + 15, counts());
        let mut held = [true; 32];
        for round in 0..3 {
            let [made, copied] = [slot, other].map(|slot| handle(slot, round as u64 + 1));
            let steps = [
                kind.create(ROOT, slot) == gives(made),
                copy(made, other) == gives(copied),
                close(copied) == gives(0),
                counts() == kind.more(before, 1),
                close(made) == gives(0),
                counts() == before,
                close(made) == refused(INVALID_HANDLE),
                close(copied) == refused(INVALID_HANDLE),
            ];
            held[round] = steps == [true; 8];
            held[8 * (round + 1)..][..8].copy_from_slice(&steps);
        }
        held
    }

    /// The staging calls, each refused, since the boot bundle holds no image for a
    /// child: the counts are those of the boot, one process with its thread; a
    /// `spawn_begin` with a handle of an empty slot, for the handle, so that the
    /// form of its registers has passed; the same call with the right handle, whose
    /// image is entry 0 of the bundle, a segment of the root; a grant and an abort
    /// without a staged creation; and the counts are as before.
    fn staging() -> [bool; 6] {
        let begin = |create| operate(SPAWN_BEGIN, [create, 49 << 16 | 48, 0, 0, 0]);
        let before = counts();
        [
            before == [1, 1, 0, 0],
            begin(handle(48, 1)) == refused(INVALID_HANDLE),
            begin(ROOT) == refused(INVALID_ARGUMENT),
            operate(SPAWN_GRANT, [ROOT, GRANT, 2, 0, 0]) == refused(INVALID_STATE),
            operate(SPAWN_ABORT, [0; 5]) == refused(INVALID_STATE),
            counts() == before,
        ]
    }

    /// Runs the case for each kind and reports the self-check `name`.
    fn report<const N: usize>(name: &str, case: fn(Kind) -> [bool; N]) {
        let mut held = [true; 64];
        for (kind, held) in KINDS.into_iter().zip(held.chunks_mut(32)) {
            held[..N].copy_from_slice(&case(kind));
        }
        check(name, &held);
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_: u64, _: u64, _: u64) -> ! {
        report("created", created);
        report("denied", denied);
        report("quota", quota);
        report("occupied", occupied);
        report("rounds", rounds);
        check("staging", &staging());
        finish()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
