//! The root program of the test image of the creation operations: it creates
//! endpoints and notifications at EL0 and two children from an image of its boot
//! bundle, with the numbers and the statuses of `krepi-abi`.
//!
//! Feature: krepi.kernel.creation
//!
//! Its self-checks `created`, `denied`, `quota`, `occupied` and `rounds` are each
//! about one case, for an endpoint from bit 0 on and for a notification from bit
//! 32 on, a bit for each step; `staging` is about the staging calls while nothing
//! is staged, `registers` about a register that an operation does not use, and
//! `child-denied`, `child-quota`, `child-staging` and `child-refused` about a child
//! that is not created. `child-created` and `child-occupied` are each about a child
//! that is. It reports self-checks of its own before them, with the program
//! `creation-child`, while the root reports nothing. The functions give the steps
//! in the order of their bits. The steps compare the counts of the four pools,
//! which the image gives, with those that they expect. Each case closes what it has made
//! and discards what it has staged; each of the two children gets its start information
//! by a call and exits, and the root kills it to the end and reaps it. Every slot of the
//! table is free before the first case that names it, so its first handle has the
//! generation 1. After its self-checks the program ends the case.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use core::array::from_fn;
    use krepi_abi::class::INTERACTIVE;
    use krepi_abi::operation::{CLOSE, COPY, CREATE_ENDPOINT, CREATE_NOTIFICATION, DERIVE};
    use krepi_abi::operation::{KILL, QUERY, REAP, SLEEP, SPAWN_ABORT, SPAWN_BEGIN, SPAWN_COMMIT};
    use krepi_abi::operation::{SPAWN_GRANT, SPAWN_SEGMENT};
    use krepi_abi::right::{GRANT, OBSERVE, SEND};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE};
    use krepi_abi::status::{OK, OVERFLOW, PERMISSION_DENIED};
    use krepi_abi::{QUERY_STATE, REASON_EXITED, STATE_ALIVE, STATE_DEAD, STATE_DYING};
    use krepi_harness::{BUNDLE_WINDOW, COUNTS, HEADER_BYTES, PAGE, ROOT, STATE, THREAD};
    use krepi_harness::{VERSION, WORDS, call, check, counter, counts, finish, first_handles};
    use krepi_harness::{handle, images, later, le64, load_segments, mapped, operate, receive};
    use krepi_harness::{reply, svc};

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

    /// The child processes that the root can have at once: the processes of the
    /// capacity record of the image less their control reserve.
    const CHILDREN: u64 = 63;

    /// A `spawn_begin` by the right of the handle `create`, for the slots 48 and 49:
    /// of a child from the entry `image` of the bundle, with a share of `children`
    /// child processes.
    fn begin(create: u64, children: u64, image: u64) -> [u64; 6] {
        operate(SPAWN_BEGIN, [create, 49 << 16 | 48, 0, children, image])
    }

    /// The discard of the staged creation.
    fn abort() -> [u64; 6] {
        operate(SPAWN_ABORT, [0; 5])
    }

    /// A `spawn_segment` with its five arguments.
    fn add(segment: [u64; 5]) -> [u64; 6] {
        operate(SPAWN_SEGMENT, segment)
    }

    /// The last page of an R or RX segment, as a segment of its own.
    fn last_page([offset, bytes, address, memory, flags]: [u64; 5]) -> [u64; 5] {
        let (from, at) = (offset + bytes - PAGE, address + memory - PAGE);
        [from, PAGE, at, PAGE, flags]
    }

    /// The commit of the staged child, by the first capability of the root: its
    /// thread starts at the entry of the ELF file `file`, in the class interactive,
    /// which is its ceiling too, with 10 ms of each period.
    fn commit(file: &[u8]) -> [u64; 6] {
        let (entry, class) = (le64(file, 24), INTERACTIVE | INTERACTIVE << 8);
        operate(SPAWN_COMMIT, [ROOT, entry, class, 0, counter().2 / 100])
    }

    /// Bits 0 to 5: each of the six operations that create is refused for a register
    /// that it does not use, in a call that is else not refused for its arguments.
    /// Bits 8 to 13: after each the root can still derive from its two first
    /// capabilities and has its value of `TTBR0_EL1`.
    fn registers(image: u64) -> [bool; 14] {
        let calls = [
            (CREATE_ENDPOINT, [ROOT, THREAD, 55, 1, 0, 0, 0]),
            (CREATE_NOTIFICATION, [ROOT, 55, 1, 0, 0, 0, 0]),
            (SPAWN_BEGIN, [ROOT, 49 << 16 | 48, 0, 0, image, 1, 0]),
            (SPAWN_GRANT, [ROOT, GRANT, 2, 1, 0, 0, 0]),
            (SPAWN_COMMIT, [ROOT, 0, 0, 0, 0, 1, 1]),
            (SPAWN_ABORT, [1, 0, 0, 0, 0, 0, 0]),
        ];
        let mut held = [true; 14];
        for (at, (operation, [x0, x1, x2, x3, x4, x5, x6])) in calls.into_iter().enumerate() {
            let results = svc::<0>([x0, x1, x2, x3, x4, x5, x6, VERSION, operation]);
            held[at] = results == refused(INVALID_ARGUMENT);
            held[8 + at] = first_handles() == [true; 2] && call(STATE, 0, 0).0 == 0;
        }
        held
    }

    /// The staging calls while nothing is staged, each refused: the counts are those
    /// of the boot, one process with its thread; a `spawn_begin` with a handle of an
    /// empty slot, for the handle, so that the form of its registers has passed; the
    /// same call with the right handle, whose image is entry 0 of the bundle, a
    /// segment of the root; a grant and an abort; and the counts are as before.
    fn staging() -> [bool; 6] {
        let before = counts();
        [
            before == [1, 1, 0, 0],
            begin(handle(48, 1), 0, 0) == refused(INVALID_HANDLE),
            begin(ROOT, 0, 0) == refused(INVALID_ARGUMENT),
            operate(SPAWN_GRANT, [ROOT, GRANT, 2, 0, 0]) == refused(INVALID_STATE),
            abort() == refused(INVALID_STATE),
            counts() == before,
        ]
    }

    /// The begin of a child that is refused with `status`: it has staged nothing, so
    /// an abort is refused, and changed no count; by the first capability of the root
    /// the same call passes with a share of one child less, if it has one, and with
    /// none, each followed by its abort; and the counts are as before.
    fn refusal(create: u64, children: u64, image: u64, status: u64) -> [bool; 5] {
        let before = counts();
        let passes = |share| begin(ROOT, share, image) == gives(0) && abort() == gives(0);
        [
            begin(create, children, image) == refused(status),
            abort() == refused(INVALID_STATE),
            counts() == before,
            [children.saturating_sub(1), 0].map(passes) == [true; 2],
            counts() == before,
        ]
    }

    /// The staging of a child whose ELF file is `file`: an endpoint of the root; the
    /// begin, and a second one, refused; the first segment; its last page once more,
    /// refused; the two other segments; a grant of the endpoint; no count has
    /// changed; the abort, and a second one, refused; in a new staging the refused
    /// segment passes; its abort; the close of the endpoint; and the counts are as
    /// before.
    fn child_staging(image: u64, file: &[u8]) -> [bool; 15] {
        let before = counts();
        let (endpoint, one) = (handle(51, 1), KINDS[0].more(before, 1));
        let mut segments = load_segments(file);
        let first = segments.next().expect("a segment");
        let last = last_page(first);
        [
            KINDS[0].create(ROOT, 51) == gives(endpoint),
            begin(ROOT, 0, image) == gives(0),
            begin(ROOT, 0, image) == refused(INVALID_STATE),
            add(first) == gives(0),
            add(last) == refused(INVALID_STATE),
            segments.map(add).eq([gives(0); 2]),
            operate(SPAWN_GRANT, [endpoint, SEND, 2, 0, 0]) == gives(0),
            counts() == one,
            abort() == gives(0),
            abort() == refused(INVALID_STATE),
            begin(ROOT, 0, image) == gives(0),
            add(last) == gives(0),
            abort() == gives(0),
            close(endpoint) == gives(0),
            counts() == before,
        ]
    }

    /// The child of the image `bad`, the entry of the bundle whose ELF file is
    /// `file` and has every segment writable and executable: the begin; each segment,
    /// refused; the commit, refused without a segment; no count has changed; the
    /// abort; and the begin of a child from the image `image`, with its abort.
    fn child_refused(bad: u64, file: &[u8], image: u64) -> [bool; 7] {
        let before = counts();
        [
            begin(ROOT, 0, bad) == gives(0),
            (load_segments(file).map(add)).eq([refused(INVALID_ARGUMENT); 3]),
            commit(file) == refused(INVALID_STATE),
            counts() == before,
            abort() == gives(0),
            begin(ROOT, 0, image) == gives(0),
            abort() == gives(0),
        ]
    }

    /// The staging of the child from the image `image`, whose ELF file is `file`: an
    /// endpoint in the slot 54 of the root, with the handle `endpoint`; the begin for
    /// the slots `process` and `thread` of the root, with every right of the child to
    /// itself and to its thread, 8 private pages of its image and one of each other
    /// share; the first segment; its last page once more, refused; the two other
    /// segments; and a grant of the endpoint, for SEND alone, for the slot 2 of the
    /// child.
    fn stage(process: u64, thread: u64, endpoint: u64, image: u64, file: &[u8]) -> [bool; 6] {
        let slots = process | thread << 16 | 31 << 32 | 15 << 37;
        let (pages, objects) = (1 | 8 << 32, 1 | 1 << 21 | 1 << 42);
        let mut segments = load_segments(file);
        let first = segments.next().expect("a segment");
        [
            KINDS[0].create(ROOT, 54) == gives(endpoint),
            operate(SPAWN_BEGIN, [ROOT, slots, pages, objects, image]) == gives(0),
            add(first) == gives(0),
            add(last_page(first)) == refused(INVALID_STATE),
            segments.map(add).eq([gives(0); 2]),
            operate(SPAWN_GRANT, [endpoint, SEND, 2, 0, 0]) == gives(0),
        ]
    }

    /// The seven counts, in the registers of the call that gives them.
    fn uses() -> [u64; 6] {
        operate(COUNTS, [0; 5])
    }

    /// The commit of the staged child and its life: the commit gives the handles `process`
    /// and `thread`; there are one process and one thread more, and no other object; the
    /// child calls `endpoint` with [`WORDS`] after its self-checks, within 4 s, and the call
    /// takes the handle `replies` of the slot 56; the reply gives it the two words in the
    /// other order, its start information; the root closes `endpoint`, whose endpoint stays
    /// while the child has its grant; the child, which runs while the root sleeps, exits
    /// within 200 sleeps of 20 ms with the code 0, as its checks of the two words and of the
    /// close of its grant have passed; the endpoint has gone with that close; one `kill`
    /// passes; the child is dead, with the same reason, code and time; the reap passes; the
    /// two handles close; and the seven counts are those of `before`, before the creation.
    fn lives(
        [process, thread]: [u64; 2],
        [endpoint, replies]: [u64; 2],
        file: &[u8],
        before: [u64; 6],
    ) -> [bool; 12] {
        let [processes, threads, endpoints, notifications] = counts();
        let with = |endpoints| [processes + 1, threads + 1, endpoints, notifications];
        let state = || operate(QUERY, [process, QUERY_STATE, 0, 0, 0]);
        let committed = commit(file) == [OK, process, thread, 0, 0, 0];
        let more = counts() == with(endpoints);
        let called = [OK, replies, 0, WORDS[0], WORDS[1], 0];
        let called = receive(endpoint, later(800), 56, 57) == called;
        let replied = reply(replies, [WORDS[1], WORDS[0]]) == gives(0);
        let closed = close(endpoint) == gives(0);
        let ended = (0..200).find_map(|_| {
            operate(SLEEP, [later(4), 0, 0, 0, 0]);
            let state = state();
            (state[1] != STATE_ALIVE).then_some(state)
        });
        let ended = ended.unwrap_or_default();
        let is = |state| [OK, state, REASON_EXITED, 0, ended[4], 0];
        [
            committed,
            more,
            called,
            replied,
            closed,
            ended == is(STATE_DYING),
            counts() == with(endpoints - 1),
            operate(KILL, [process, 0, 0, 0, 0]) == gives(0),
            state() == is(STATE_DEAD),
            operate(REAP, [process, 0, 0, 0, 0]) == gives(0),
            [process, thread].map(close) == [gives(0); 2],
            uses() == before,
        ]
    }

    /// The first child: its staging, in bits 0 to 5, and its life; its slots are new.
    fn child_created(image: u64, file: &[u8]) -> [bool; 18] {
        let (before, endpoint) = (uses(), handle(54, 1));
        let (child, ends) = ([handle(48, 1), handle(49, 1)], [endpoint, handle(56, 1)]);
        let mut held = [true; 18];
        held[..6].copy_from_slice(&stage(48, 49, endpoint, image, file));
        held[6..].copy_from_slice(&lives(child, ends, file, before));
        held
    }

    /// The second child, whose slot for its thread a copy of a capability takes once
    /// the child is staged, in bits 0 to 5: the commit is refused and changes no count; the
    /// copy closes; and from bit 10 on the same commit passes, without another staging, with
    /// the next handle of the slot, and the life of the child follows.
    fn child_occupied(image: u64, file: &[u8]) -> [bool; 22] {
        let (before, endpoint) = (uses(), handle(54, 2));
        let (child, ends) = ([handle(52, 1), handle(53, 2)], [endpoint, handle(56, 2)]);
        let mut held = [true; 22];
        held[..6].copy_from_slice(&stage(52, 53, endpoint, image, file));
        let staged = counts();
        held[6] = copy(ROOT, 53) == gives(handle(53, 1));
        held[7] = commit(file) == refused(INVALID_STATE);
        held[8] = counts() == staged;
        held[9] = close(handle(53, 1)) == gives(0);
        held[10..].copy_from_slice(&lives(child, ends, file, before));
        held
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
        // SAFETY: the kernel maps the bundle, from its directory, for reads at EL0,
        // and nothing writes it.
        let header = unsafe { mapped(BUNDLE_WINDOW, HEADER_BYTES) };
        // SAFETY: as above, for the bytes of the bundle that its header gives.
        let bundle = unsafe { mapped(BUNDLE_WINDOW, le64(header, 24)) };
        let mut images = images(bundle);
        let (image, file) = images.next().expect("an image");
        let (bad, bad_file) = images.next().expect("a second image");
        check("registers", &registers(image));
        // A capability to the process of the root without CREATE. Its derivation and
        // its close are the last two steps of the self-check.
        let weak = handle(50, 1);
        let derived = operate(DERIVE, [ROOT, OBSERVE | GRANT, 50, 0, 0]) == gives(weak);
        let [a, b, c, d, e] = refusal(weak, 0, image, PERMISSION_DENIED);
        let closed = close(weak) == gives(0);
        check("child-denied", &[a, b, c, d, e, derived, closed]);
        check("child-quota", &refusal(ROOT, CHILDREN, image, OVERFLOW));
        check("child-staging", &child_staging(image, file));
        check("child-refused", &child_refused(bad, bad_file, image));
        check("child-created", &child_created(image, file));
        check("child-occupied", &child_occupied(image, file));
        finish()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
