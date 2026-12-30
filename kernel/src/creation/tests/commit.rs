//! The checks of a commit: each error, the order of the checks, and the commits
//! that fail for a cause that arose since the staging and pass once it is gone.
//!
//! Feature: krepi.kernel.creation

use super::handles::*;
use super::spawn::{DATA, TEXT, planned};
use super::staged::{PACKED, objects};
use super::*;
use crate::capabilities::RevokeResult;
use crate::creation::commit;
use crate::ledger::{self, Admitter};
use crate::scheduler;
use CapabilityError as C;
use CreationError as E;
use loader::Error as L;

/// The arguments of a commit.
#[derive(Clone, Copy)]
pub(super) struct Call {
    /// The thread that makes the call.
    pub(super) creator: ObjectRef,
    pub(super) create: u64,
    pub(super) entry: u64,
    pub(super) classes: u64,
    /// The amounts of the classes control, interactive and background.
    pub(super) amounts: [u64; 3],
}

/// The arguments of a commit that passes: the last instruction of [`TEXT`], the
/// class interactive with the ceiling control, and amounts of the two lower classes.
pub(super) const COMMIT: Call = Call {
    creator: THREAD,
    create: OWN,
    entry: TEXT[2] + 0xffc,
    classes: 1 | 2 << 8,
    amounts: [0, 10, 5],
};

/// The thread of the child that [`Fixture::child`] makes.
pub(super) const S: ObjectRef = ObjectRef {
    pool: POOL + 1,
    slot: 0,
    generation: 1,
};

/// The process of [`S`].
const P: ObjectRef = ObjectRef { pool: POOL, ..S };

/// The handle at the end of the longest path of [`Fixture::furnished`].
const DEEPEST: u64 = at(35);

/// The errors of several components, as a commit gives them.
const NO_SEGMENT: CreationError = E::Loader(L::Capacity);
const TOO_LARGE: CreationError = E::Loader(L::PrivatePages);
pub(super) const MALFORMED: CreationError = E::Ledger(LedgerError::InvalidConfiguration);
pub(super) const NOT_HELD: CreationError = E::Ledger(LedgerError::AdmissionRejected);
const NO_GENERATION: CreationError = E::AddressSpace(AddressSpaceError::GenerationExhausted);
const NOT_LIVE: CreationError = E::Capability(C::StaleHandle);
const MOVED: CreationError = E::Capability(C::TransferPending);
pub(super) const TOO_HIGH: CreationError = E::Scheduler(SchedulerError::AdmissionRejected);

impl Fixture {
    /// Calls `spawn_commit` at `point`: none for its first plan, the copy of the
    /// lower kernel set, whose steps it keeps, or the error of a failure.
    pub(super) fn commits_at(
        &mut self,
        call: Call,
        point: FaultPoint,
    ) -> Result<Option<CreationError>, CreationError> {
        let lent = &mut self.segments[..self.lent];
        let segments = Segments::new(lent, &self.kernel, self.kernel_base, BITS);
        let images = Images::new(self.directory, BUNDLE);
        let (root, create, amounts) = (&mut self.root, Handle(call.create), amounts(call.amounts));
        let step = if point == FaultPoint::NONE {
            spawn_commit(
                root,
                &mut self.ledger,
                &mut self.queues,
                &mut self.buffers,
                segments,
                images,
                self.caller,
                call.creator,
                create,
                call.entry,
                call.classes,
                amounts,
                self.now,
            )
        } else {
            commit::commit(
                &mut root.objects,
                root.first_pool,
                &mut root.capabilities,
                &mut root.asids,
                root.tables,
                root.limits,
                &mut root.pool,
                root.slots,
                &mut self.ledger,
                &mut self.queues,
                &mut self.buffers,
                segments,
                images.base,
                self.caller,
                call.creator,
                create,
                arguments(call),
                self.now,
                point,
            )
        };
        match step? {
            Step::CloneKernel(mut plan, slot) => {
                let steps = std::iter::from_fn(|| plan.next()).collect();
                self.copy = (slot, steps);
                Ok(None)
            }
            Step::Failed(error) => Ok(Some(error)),
            _ => panic!("another first step"),
        }
    }

    /// Calls `spawn_commit`.
    pub(super) fn commits(&mut self, call: Call) -> Result<Option<CreationError>, CreationError> {
        self.commits_at(call, FaultPoint::NONE)
    }

    /// Stages the child of [`COMMIT`] of the segments [`TEXT`] and [`DATA`], with
    /// shares that no two items have alike.
    pub(super) fn stages(&mut self) {
        let begun = [OWN, PACKED, 6 << 32 | 5, objects(1, 2, 3), CHILD_IMAGE];
        assert_eq!(self.begins(begun), Ok(()));
        for segment in [TEXT, DATA] {
            assert_eq!(self.spawn_segment(segment), Ok(()));
        }
    }

    /// The state of [`Fixture::furnished`] with that child and four grants.
    fn ready() -> Fixture {
        let (mut fixture, deepest) = Fixture::furnished();
        assert_eq!(deepest, DEEPEST);
        fixture.stages();
        for slot in 2..6 {
            assert_eq!(fixture.grants([WEAK_THREAD, 1, slot]), Ok(()));
        }
        fixture
    }

    /// Writes other sources and rights into the four grants, those that
    /// `spawn_grant` refuses as well.
    fn sources(&mut self, sources: [(u64, u64); 4]) {
        let mut grants = staging::NO_GRANTS;
        for (slot, (source, rights)) in (2..).zip(sources) {
            grants = grants.add(source, rights, slot).expect("room");
        }
        staging::set_grants(self.root.slots, ROOT.slot, grants);
    }

    /// The same for the grant at `index` alone.
    fn source(&mut self, index: usize, source: u64, rights: u64) {
        let grants = staging::grants_at(self.root.slots, ROOT.slot).expect("a staged child");
        let mut sources = [0, 1, 2, 3].map(|i| (grants.at(i).source, grants.at(i).rights));
        sources[index] = (source, rights);
        self.sources(sources);
    }

    /// Changes the request in the record.
    pub(super) fn request(&mut self, change: impl FnOnce(&mut staging::Request)) {
        let slots = &mut *self.root.slots;
        let mut request = staging::request_at(slots, ROOT.slot).expect("a staged child");
        let grants = staging::grants_at(slots, ROOT.slot).expect("a staged child");
        let plan = staging::plan_at(slots, ROOT.slot).expect("a staged child");
        change(&mut request);
        staging::begin(slots, ROOT.slot, request, plan);
        staging::set_grants(slots, ROOT.slot, grants);
    }

    /// Makes the entry of the ledger or of the scheduler in a write set of its own.
    pub(super) fn cpu<T, E: std::fmt::Debug>(
        &mut self,
        entry: impl FnOnce(&mut Fixture) -> Result<T, E>,
    ) -> T {
        let made = entry(self);
        assert_eq!(self.finish(made.is_ok(), FaultPoint::NONE), Ok(()));
        made.expect("an entry that passes")
    }

    /// Admits [`S`] by the thread of the root, with the ceiling of its class.
    pub(super) fn admits(&mut self, class: Class, given: [u64; 3]) {
        let (by, given, now) = (Admitter::Creator(THREAD), amounts(given), self.now);
        self.cpu(|f| {
            let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
            let ledger = &mut f.ledger;
            ledger::admit(ledger, objects, buffer, by, S, class, given, class, now)
        });
        self.cpu(|f| {
            let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
            let (queues, ledger) = (&mut f.queues, &f.ledger);
            scheduler::admit(queues, ledger, objects, buffer, by, S, class, class, now)
        });
    }

    /// The handles of the root to the child of the cursor and to its thread, each from
    /// the place and the generation of the one entry of the table that names it.
    fn in_table(&self) -> [u64; 2] {
        let cursor = staging::cursor_at(self.root.slots, ROOT.slot).expect("a cursor");
        let entries = self.root.objects.entries();
        let slots = entries.len() / self.segments.len();
        let table = &entries[ROOT.slot as usize * slots..][..slots];
        [cursor.child, cursor.thread].map(|object| {
            let named = [object.pool, object.slot.into(), object.generation];
            let mut found = (table.iter().enumerate())
                .filter(|(_, entry)| entry.words[0] == 1 && entry.words[4..7] == named);
            let (slot, entry) = found.next().expect("a capability");
            assert!(found.next().is_none());
            entry.words[1] << 16 | slot as u64
        })
    }

    /// Releases the slot of [`S`], whose capabilities stay.
    pub(super) fn releases(&mut self) {
        let released = self.table(|_, objects, buffer| {
            buffer.stage(objects, WriteKey::Slot(Pool::Thread, S.slot))?;
            buffer.stage(objects, WriteKey::Counts(Pool::Thread))?;
            objects.release(buffer, S, ObjectKind::Thread)
        });
        assert_eq!(released, Ok(()));
    }

    /// Makes the change of a test of the commits that are tried again.
    pub(super) fn does(&mut self, act: Act, call: &mut Call) {
        match act {
            Act::Marked(handle) => assert_eq!(self.revokes(handle), RevokeResult::Again),
            Act::Revoked(handle) => while self.revokes(handle) == RevokeResult::Again {},
            Act::Closed(handle) => assert_eq!(self.close(handle), Ok(())),
            Act::Filled(slot) => self.derive(OWN, 1, slot),
            Act::Used => {
                for slot in 12..19 {
                    let made = self.creates(Pool::Endpoint, [OWN, OWN_THREAD, slot]);
                    assert_eq!(made, Ok(Handle(at(slot))));
                }
            }
            Act::Moved => {
                let (source, mode) = (Handle(SOURCE), TransferMode::Move);
                let moved = self.table(|tables, objects, buffer| {
                    let kept = tables.reserve(objects, buffer, ROOT, source, 1, mode, P, 9)?;
                    tables.commit(objects, buffer, kept)
                });
                assert_eq!(moved, Ok(Handle(at(9))));
            }
            Act::Released => self.releases(),
            Act::With(create) => call.create = create,
            Act::Again => {
                assert_eq!(self.aborts(), Ok(()));
                self.stages();
            }
        }
    }

    /// Makes one step of the revocation of the handle of the root.
    fn revokes(&mut self, handle: u64) -> RevokeResult {
        let step = self
            .table(|tables, objects, buffer| tables.revoke(objects, buffer, ROOT, Handle(handle)));
        step.expect("a revocation")
    }
}

/// The amounts of control, interactive and background.
pub(super) fn amounts([control, interactive, background]: [u64; 3]) -> Amounts {
    Amounts {
        control,
        interactive,
        background,
    }
}

/// The arguments of the body of a commit.
pub(super) fn arguments(call: Call) -> commit::Arguments {
    commit::Arguments {
        entry: call.entry,
        class_and_ceiling: call.classes,
        amounts: amounts(call.amounts),
    }
}

/// A change of a state and of the arguments with which a commit passes.
type Break = fn(&mut Fixture, &mut Call);

/// The checks of a commit in the order of the contract, each with its error and a
/// change that fails it, also after the change of the row after it. The thread of
/// the root is of the highest class, so the check of the class needs another.
const CHECKS: [(CreationError, Break); 25] = [
    (E::InvalidClass, |_, call| call.classes |= 1 << 16),
    (MALFORMED, |_, call| call.amounts[0] = 1),
    (E::EntryAlignment, |_, call| call.entry += 2),
    (NO_CAPABILITY, |_, call| call.create = EMPTY),
    (NOT_LIVE, |f, _| f.source(0, STALE, 1)),
    (DENIED, |_, call| call.create = WEAK),
    (DENIED, |f, _| f.source(1, WEAK_THREAD, 2)),
    (PENDING, |_, call| call.create = MARKED_OTHER),
    (MOVED, |f, _| f.source(2, MOVING, 16)),
    (E::NotOwnProcess, |_, call| call.create = OTHER),
    (NO_SEGMENT, |f, _| {
        staging::set_plan(f.root.slots, ROOT.slot, IMAGE_PLAN);
    }),
    (E::EntrySegment, |_, call| call.entry += 0x1000),
    (OCCUPIED, |f, _| f.derive(OWN_THREAD, 1, FREE)),
    (EXHAUSTED, |f, _| f.request(|r| r.thread_slot = RETIRED)),
    (QUOTA, |f, _| f.charge(ROOT, QuotaItem::ChildProcesses, 2)),
    (TOO_LARGE, |f, _| f.root.limits.image_private_pages = 4),
    (E::ImageShare, |f, _| {
        f.request(|r| r.shares.loaded_pages = 4)
    }),
    (TOO_HIGH, |f, call| {
        f.admits(Class::Interactive, [0, 20, 10]);
        call.creator = S;
    }),
    (NOT_HELD, |_, call| call.amounts[2] = 26),
    (POOL_FULL, |f, _| f.exhaust(Pool::Process)),
    (POOL_FULL, |f, _| f.exhaust(Pool::Thread)),
    (E::AddressSpace(AddressSpaceError::Exhausted), |f, _| {
        while let Ok(choice) = f.root.asids.choose() {
            f.root.asids.take(choice);
        }
    }),
    (E::Vm(vm::Error::OutOfPages), |f, _| {
        while f.root.pool.free() > 4 {
            let taken = f.root.pool.take(&mut f.root.objects, ROOT);
            taken.expect("a free frame");
        }
    }),
    (TOO_DEEP, |f, _| f.source(3, DEEPEST, 1)),
    (E::InvalidState, |f, _| f.lent = 1),
];

/// Other changes that fail one check: every bit and value of the two classes, the
/// forms of the amounts, the empty record and one that holds a cursor, the other
/// slot, each of the shares, and a creator that no dispatch gives.
const OTHERS: [(CreationError, Break); 20] = [
    (E::InvalidClass, |_, call| call.classes = 1 | 1 << 63),
    (E::InvalidClass, |_, call| call.classes = 3),
    (E::InvalidClass, |_, call| call.classes = 1 | 3 << 8),
    (E::InvalidClass, |_, call| call.classes = 1 | 0xff << 8),
    (MALFORMED, |_, call| call.amounts[1] = 0),
    (E::NotStaged, |f, _| assert_eq!(f.aborts(), Ok(()))),
    (E::NotStaged, |f, _| assert_eq!(f.commits(COMMIT), Ok(None))),
    (E::EntrySegment, |_, call| call.entry = TEXT[2] - 4),
    (EXHAUSTED, |f, _| f.request(|r| r.process_slot = RETIRED)),
    (OCCUPIED, |f, _| f.derive(OWN_THREAD, 1, FREE_TOO)),
    (QUOTA, |f, _| f.charge(ROOT, QuotaItem::Endpoints, 7)),
    (QUOTA, |f, _| f.charge(ROOT, QuotaItem::Notifications, 6)),
    (QUOTA, |f, _| f.charge(ROOT, QuotaItem::CommittedPages, 252)),
    (QUOTA, |f, _| f.charge(ROOT, QuotaItem::LoadedPages, 486)),
    (NOT_HELD, |_, call| call.amounts[1] = 51),
    (NOT_HELD, |_, call| {
        (call.classes, call.amounts) = (2, [21, 0, 0]);
    }),
    (TOO_HIGH, |f, call| {
        f.admits(Class::Background, [0, 0, 10]);
        (call.creator, call.classes) = (S, 1);
    }),
    (E::Scheduler(SchedulerError::WrongPool), |_, call| {
        call.creator = ROOT;
    }),
    (E::Scheduler(SchedulerError::StaleReference), |_, call| {
        call.creator.generation = 2;
    }),
    (NO_GENERATION, |f, _| f.root.asids.spend()),
];

#[test]
fn each_failed_check_refuses_a_commit_and_changes_nothing() {
    for (error, broken) in CHECKS.into_iter().chain(OTHERS) {
        let (mut fixture, mut call) = (Fixture::ready(), COMMIT);
        broken(&mut fixture, &mut call);
        fixture.refuses(error, |f| f.commits(call).err());
    }
}

/// Each error of a lookup, of `create` and of the source of the first and of the
/// last grant, whose kind may be any.
#[test]
fn each_failed_lookup_refuses_a_commit_and_changes_nothing() {
    let mut fixture = Fixture::ready();
    for (error, own, thread) in REFUSED {
        let call = Call {
            create: own,
            ..COMMIT
        };
        fixture.refuses(E::Capability(error), |f| f.commits(call).err());
        for index in [0, 3] {
            if error != C::WrongType {
                fixture.source(index, thread, 1 | 2);
                fixture.refuses(E::Capability(error), |f| f.commits(COMMIT).err());
                fixture.source(index, OWN, 16);
            }
        }
    }
    // A source with the right of the grant and without GRANT.
    fixture.derive(OWN_THREAD, 1 | 2, 39);
    fixture.source(3, at(39), 1);
    fixture.refuses(DENIED, |f| f.commits(COMMIT).err());
    fixture.source(3, OWN_THREAD, 15);
    assert_eq!(fixture.commits(COMMIT), Ok(None));
}

/// Two checks that fail together, those that follow one another in [`CHECKS`],
/// others that the contract names, and each share with the check after the shares:
/// the error is that of the first.
#[test]
fn of_two_failed_checks_of_a_commit_the_first_gives_the_error() {
    let adjacent = (1..CHECKS.len()).map(|second| (CHECKS[second - 1], CHECKS[second]));
    let (marked, own): (Break, _) = (|f, _| f.source(3, MARKED_THREAD, 1), CHECKS[9]);
    let others = [
        ((PENDING, marked), own),
        (own, OTHERS[5]),
        (CHECKS[11], OTHERS[8]),
        (OTHERS[8], OTHERS[9]),
        (CHECKS[12], CHECKS[14]),
        (CHECKS[20], OTHERS[19]),
        (OTHERS[19], CHECKS[22]),
        ((TOO_DEEP, |f, _| f.source(0, DEEPEST, 1)), CHECKS[24]),
    ];
    let shares = (10..14).map(|share| (OTHERS[share], CHECKS[15]));
    for ((error, first), (other, second)) in adjacent.chain(others).chain(shares) {
        let (mut fixture, mut call) = (Fixture::ready(), COMMIT);
        second(&mut fixture, &mut call);
        first(&mut fixture, &mut call);
        assert_eq!(fixture.commits(call).err(), Some(error), "before {other:?}");
    }
}

/// Of several sources that are refused the error of the earliest place decides,
/// resolution before rights before object state, wherever its grant is staged, and
/// at the same place that of the first.
#[test]
fn of_several_refused_sources_the_earliest_place_and_then_the_first_decides() {
    let (good, denied) = ((WEAK_THREAD, 1), (WEAK_THREAD, 2));
    let (stale, empty) = ((STALE, 1), (EMPTY, 1));
    let (marked, moving) = ((MARKED_THREAD, 1), (MOVING_THREAD, 1));
    let mut fixture = Fixture::ready();
    for (error, sources) in [
        (NOT_LIVE, [stale, empty, good, good]),
        (NO_CAPABILITY, [good, empty, good, stale]),
        (NO_CAPABILITY, [marked, denied, good, empty]),
        (NOT_LIVE, [denied, stale, marked, empty]),
        (DENIED, [moving, marked, good, denied]),
        (PENDING, [good, marked, moving, good]),
        (MOVED, [good, good, moving, marked]),
    ] {
        fixture.sources(sources);
        fixture.refuses(error, |f| f.commits(COMMIT).err());
    }
}

/// The handles of a creation right and of the source of a grant, each derived from
/// a capability in the slot before it and with a capability derived from it.
const RIGHT: u64 = at(36);
const SOURCE: u64 = at(9);

/// A change since a child was staged.
#[derive(Clone, Copy, Debug)]
pub(super) enum Act {
    /// The first step of the revocation of a handle, or the whole of it.
    Marked(u64),
    Revoked(u64),
    /// The close of a handle, and a capability in a slot of the root.
    Closed(u64),
    Filled(u64),
    /// Seven endpoints in the slots from 12 on, which leave quota for one.
    Used,
    /// The move of [`SOURCE`] to another process, and the end of its object.
    Moved,
    Released,
    /// A commit with this creation right.
    With(u64),
    /// The abort of what is staged, and the same child staged without a grant.
    Again,
}

/// A commit that a cause refuses is refused every time and keeps what is staged.
/// Once the cause is gone the same record is committed, by the same handles or with
/// another creation right; a grant whose source is gone, or on the way to be, has to
/// be staged again. The result has the two handles of the table of the creator, that of
/// a slot that was taken with its next generation.
#[test]
fn a_refused_commit_passes_once_its_cause_is_gone() {
    for (cause, error, end) in [
        (Act::Marked(at(35)), PENDING, Act::With(OWN)),
        (Act::Revoked(at(35)), NO_CAPABILITY, Act::With(OWN)),
        (Act::Marked(RIGHT), PENDING, Act::Revoked(RIGHT)),
        (Act::Marked(SOURCE), PENDING, Act::Revoked(SOURCE)),
        (Act::Used, QUOTA, Act::Closed(at(12))),
        (Act::Filled(FREE), OCCUPIED, Act::Closed(EMPTY)),
        (Act::Filled(FREE_TOO), OCCUPIED, Act::Closed(at(FREE_TOO))),
        (Act::Marked(at(8)), PENDING, Act::Again),
        (Act::Revoked(at(8)), NO_CAPABILITY, Act::Again),
        (Act::Closed(SOURCE), NO_CAPABILITY, Act::Again),
        (Act::Moved, NO_CAPABILITY, Act::Again),
        (Act::Released, E::Capability(C::StaleReference), Act::Again),
    ] {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.child();
        let chains = [(OWN, 31, 35), (OTHER_THREAD, 15, 8)];
        for (source, rights, slot) in chains {
            fixture.derive(source, rights, slot);
            fixture.derive(at(slot), rights, slot + 1);
            fixture.derive(at(slot + 1), 1, slot + 2);
        }
        fixture.stages();
        assert_eq!(fixture.grants([SOURCE, 1, 5]), Ok(()));
        let mut call = Call {
            create: RIGHT,
            ..COMMIT
        };
        fixture.does(cause, &mut call);
        for _ in 0..2 {
            fixture.refuses(error, |f| f.commits(call).err());
        }
        fixture.does(end, &mut call);
        assert_eq!(fixture.commits(call), Ok(None), "{cause:?}");
        fixture.settled();
        let held = fixture.in_table();
        let reused = matches!(cause, Act::Filled(_));
        assert_eq!(held != [at(FREE), at(FREE_TOO)], reused, "{cause:?}");
        assert_eq!(fixture.completes(), held, "{cause:?}");
    }
}

/// The images of which the loading component refuses every segment, one between
/// two others, and none: the first is not created, and the others with the plan of
/// the segments that it has accepted.
#[test]
fn a_commit_takes_the_accepted_segments_of_an_image_alone() {
    let refused = [0, 0x1000, TEXT[2], 0x1000, 7];
    let error = E::Loader(L::Permissions);
    let begun = [OWN, PACKED, 6 << 32, 0, CHILD_IMAGE];
    for (segments, accepted) in [
        (&[refused, refused][..], &[][..]),
        (&[TEXT, refused, DATA], &[TEXT, DATA]),
        (&[TEXT, DATA], &[TEXT, DATA]),
    ] {
        let mut fixture = Fixture::completed(SLOTS as u32);
        assert_eq!(fixture.begins(begun), Ok(()));
        for segment in segments {
            let staged = fixture.spawn_segment(*segment);
            assert_eq!(staged.err(), (*segment == refused).then_some(error));
        }
        if accepted.is_empty() {
            fixture.refuses(NO_SEGMENT, |f| f.commits(COMMIT).err());
        } else {
            assert_eq!(fixture.commits(COMMIT), Ok(None));
            assert_eq!(fixture.state().staged[3].plan, planned(accepted));
        }
    }
}
