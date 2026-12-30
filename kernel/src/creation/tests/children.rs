//! What a commit writes: the child with its thread, the items of its write sets,
//! the fault-injection point of the first, the admission after it, which succeeds
//! whenever the checks pass, and the errors that a broken state gives there.
//!
//! Feature: krepi.kernel.creation

use super::commit::*;
use super::handles::*;
use super::spawn::{DATA, TEXT};
use super::staged::PACKED;
use super::writes::FAULT;
use super::*;
use crate::creation::commit::{self, Checked};
use crate::ledger;
use crate::scheduler::{self, Selection};
use CreationError as E;

/// The child of the root in the lowest slot of the process pool.
const CHILD: ObjectRef = ObjectRef {
    pool: POOL,
    slot: 0,
    generation: 1,
};

/// The classes in the order of their numbers.
const CLASSES: [Class; 3] = [Class::Background, Class::Interactive, Class::Control];

/// The keys of a capability slot of the root and of the process of slot 1.
const fn of_root(slot: u32) -> WriteKey {
    WriteKey::Entry(ROOT.slot, slot)
}
const fn of_child(slot: u32) -> WriteKey {
    WriteKey::Entry(1, slot)
}

impl Fixture {
    /// Starts the dispatch of the thread, which the scheduler chooses.
    fn dispatches(&mut self, thread: ObjectRef) {
        let chosen = self.cpu(|f| {
            let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
            scheduler::choose(&mut f.queues, &f.ledger, objects, buffer, f.now, None)
        });
        assert!(matches!(chosen, Selection::Thread(chosen, _) if chosen == thread));
    }

    /// The checks of the commit of [`COMMIT`], which passes.
    fn checked(&mut self) -> Checked {
        let (free, root) = (self.root.pool.free(), &mut self.root);
        let checked = commit::check(
            &mut root.objects,
            POOL,
            &root.capabilities,
            &root.asids,
            root.tables,
            root.limits,
            free,
            root.slots,
            &self.ledger,
            &self.queues,
            &self.buffers.buffer,
            self.lent,
            ROOT,
            THREAD,
            Handle(COMMIT.create),
            arguments(COMMIT),
            self.now,
        );
        checked.unwrap_or_else(|error| panic!("{error:?}"))
    }

    /// Makes the first write set on the copies: the child and its thread.
    fn occupies(&mut self, checked: &Checked) -> (ObjectRef, ObjectRef) {
        let (root, buffer) = (&mut self.root, &mut self.buffers.buffer);
        let (objects, capabilities) = (&mut root.objects, &mut root.capabilities);
        let made = commit::create(objects, POOL, capabilities, buffer, ROOT, checked);
        made.expect("the first write set")
    }

    /// Makes the second write set of the call on the copies, for the thread.
    fn admission(&mut self, call: Call, thread: ObjectRef) -> Result<(), CreationError> {
        commit::admit(
            &mut self.root.objects,
            &mut self.ledger,
            &mut self.queues,
            &mut self.buffers.buffer,
            call.creator,
            thread,
            CLASSES[call.classes as usize & 0xff],
            CLASSES[call.classes as usize >> 8],
            amounts(call.amounts),
            self.now,
        )
    }

    /// Discards the write set in progress.
    fn discards(&mut self) {
        assert_eq!(self.finish(false, FaultPoint::NONE), Ok(()));
    }
}

/// The state after the commit of [`COMMIT`] by the root, from the state before it,
/// in which no thread but that of the root is admitted: the pair in the lowest
/// slots with its quota record and `held` capabilities, the shares and the charges
/// of the root, the process of the thread, its admission and its place in the queue
/// of its class, ASID 2 of the first generation, the frames 1 to 5 for its private
/// pages, the last of which is that of the first page, and the cursor beside what
/// is staged. The entries of the capability tables are not in it.
fn with_child(before: &State, held: u64) -> State {
    let mut state = before.clone();
    let owned = SlotState::Allocated(ObjectOwner::Process(ROOT));
    let record = [
        item(1, 0, 0),
        item(2, 0, 0),
        item(3, 0, 0),
        item(SLOTS, held, 0),
        item(5, 0, 0),
        item(6, 5, 0),
        item(33, 33, 0),
    ];
    state.slots[0][0] = (owned, 1, record, 2);
    state.slots[1][0] = (owned, 1, [item(0, 0, 0); 7], 2);
    for pool in [0, 1] {
        state.counts[pool].free -= 1;
        state.counts[pool].allocated += 1;
        state.audit.pools[pool].occupied += 1;
    }
    let root = &mut state.slots[0][ROOT.slot as usize].2;
    for (item, share) in [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)] {
        root[item].limit -= share;
    }
    root[0].ordinary += 1;
    root[3].ordinary += 2;
    state.processes[0] = Some(CHILD);
    let (class, ceiling) = (Class::Interactive, Class::Control);
    state.holdings.0[0] = (class, ceiling, amounts([0, 10, 5]));
    state.holdings.0[7].2 = amounts([20, 40, 20]);
    state.threads.0.insert(0, (S, true, class, class, 10));
    state.ready[1].0.push(0);
    let (free, taken) = ("held: false, generation: 0", "held: true, generation: 1");
    state.asids = state.asids.replacen(free, taken, 1);
    let space = "Space { token: AsidToken { asid: 2, generation: 1 }, cpus: 0 }";
    state.spaces[0] = Some(space.into());
    state.tables[0] = 1;
    state.free -= 5;
    for frame in 2..6 {
        state.chained[frame] = Some(FRAMES + 0x1000 * (frame as u64 - 1));
    }
    let child = (CHILD, COMMIT.entry, FRAMES + 0x5000);
    state.cursors[3] = Some((RootPlan::EMPTY, 0, 0, 0, BUNDLE, S, child));
    state
}

/// A commit creates the child and its thread, gives the creator every right to
/// both, and the child what the masks and the grants ask for, each from its own
/// source; nothing else of the state changes, no context among it, and what was
/// staged stays beside the cursor. Each pool keeps a slot of its control reserve,
/// and the frames join the chain of the child, not that of another process.
#[test]
fn a_commit_creates_the_child_and_its_thread() {
    let mut fixture = Fixture::of([5, 9, 8, 8, 1, SLOTS as u32, 1, 2, 2, 0, 0, 0]);
    assert_eq!(fixture.boots(), Ok(ROOT));
    fixture.complete();
    let taken = fixture.root.pool.take(&mut fixture.root.objects, ROOT);
    assert_eq!(taken, Ok(FRAMES));
    for (pool, slot) in [(Pool::Endpoint, 10), (Pool::Notification, 11)] {
        let made = fixture.creates(pool, [OWN, OWN_THREAD, slot]);
        assert_eq!(made, Ok(Handle(at(slot))));
    }
    fixture.stages();
    fixture.request(|request| (request.process_mask, request.thread_mask) = (21, 11));
    for call in [[at(11), 2, 7], [at(10), 5, 2], [OWN_THREAD, 8, 39]] {
        assert_eq!(fixture.grants(call), Ok(()));
    }
    let before = fixture.state();
    assert_eq!(fixture.commits(COMMIT), Ok(None));
    fixture.settled();
    let after = fixture.state();
    let mut expected = with_child(&before, 5);
    for (pool, slot) in [(1, 7), (2, 0), (3, 0)] {
        expected.slots[pool][slot].3 += 1;
    }
    let root = |slot| (ROOT.slot as usize) * SLOTS as usize + slot;
    // The number of the kind, the rights and the object of each new capability.
    for (index, kind, rights, object) in [
        (root(4), 0, 31, [POOL, 0, 1]),
        (root(5), 1, 15, [POOL + 1, 0, 1]),
        (0, 0, 21, [POOL, 0, 1]),
        (1, 1, 11, [POOL + 1, 0, 1]),
        (7, 4, 2, [POOL + 3, 0, 1]),
        (2, 2, 5, [POOL + 2, 0, 1]),
        (39, 1, 8, [POOL + 1, 7, 1]),
    ] {
        let words = &after.entries[index].words;
        assert_eq!(words[..4], [1, 1, 1, kind | rights << 8], "{index}");
        assert_eq!(words[4..7], object, "{index}");
        expected.entries[index] = after.entries[index];
    }
    // The three sources, whose derivation links have changed.
    for index in [root(1), root(10), root(11)] {
        assert_eq!(
            after.entries[index].words[..7],
            before.entries[index].words[..7]
        );
        expected.entries[index] = after.entries[index];
    }
    assert_eq!(after, expected);
}

/// A mask of 0 gives no capability for its slot, and a child without a private page
/// takes no frame, so its cursor holds none.
#[test]
fn a_child_without_a_mask_or_a_private_page_gets_none() {
    for (own, of_thread, held) in [(0, 15, 1), (31, 0, 1), (0, 0, 0)] {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.root.limits.image_stack_pages = 0;
        let begun = [OWN, PACKED, 0, 0, CHILD_IMAGE];
        assert_eq!(fixture.begins(begun), Ok(()));
        assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
        fixture.request(|request| (request.process_mask, request.thread_mask) = (own, of_thread));
        assert_eq!(fixture.commits(COMMIT), Ok(None));
        let state = fixture.state();
        assert_eq!(state.slots[0][0].2[3], item(SLOTS, held, 0));
        for (slot, mask) in [own, of_thread].into_iter().enumerate() {
            assert_eq!(state.entries[slot].words[0] == 1, mask != 0, "{slot}");
        }
        let cursor = state.cursors[3].expect("the cursor");
        assert_eq!((cursor.6, state.free), ((CHILD, COMMIT.entry, 0), 64));
    }
}

/// The largest image that the limits allow takes every frame of the pool, and the
/// chain of the child has them in the order of its pages.
#[test]
fn the_largest_image_takes_exactly_its_private_pages() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    let begun = [OWN, PACKED, 64 << 32, 0, CHILD_IMAGE];
    assert_eq!(fixture.begins(begun), Ok(()));
    for segment in [TEXT, [0, 0, DATA[2], 60 * 0x1000, 6]] {
        assert_eq!(fixture.spawn_segment(segment), Ok(()));
    }
    assert_eq!(fixture.commits(COMMIT), Ok(None));
    let state = fixture.state();
    let mut frame = state.cursors[3].expect("the cursor").6.2;
    for left in (0..64).rev() {
        assert_eq!(frame, FRAMES + 0x1000 * left);
        frame = fixture.root.pool.next(frame).unwrap_or(0);
    }
    assert_eq!((frame, state.free, state.tables[0]), (0, 0, 1));
}

/// The fault-injection point of the first write set leaves the state from before
/// the commit, which then succeeds as if there had been no fault.
#[test]
fn a_fault_in_the_first_write_set_leaves_the_state_from_before_the_commit() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.dispatches(THREAD);
    fixture.stages();
    fixture.now += 70;
    fixture.refuses(FAULT, |f| f.commits_at(COMMIT, FaultPoint::armed()).err());
    assert_eq!(fixture.commits(COMMIT), Ok(None));
    fixture.settled();
}

/// With four grants of four objects, each with a capability derived earlier from
/// its source, a thread in the queue of the class of the new one, and a creator
/// that runs on its own context, the first write set has 25 items and the second 5,
/// of which they share the slot of the new thread. The VM head and the sibling link
/// of the contract are planned.
#[test]
fn the_two_write_sets_of_a_commit_have_25_and_5_items() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.child();
    fixture.admits(Class::Interactive, [0, 20, 10]);
    fixture.dispatches(THREAD);
    fixture.stages();
    let mut first = std::vec![
        WriteKey::Slot(Pool::Process, ROOT.slot),
        WriteKey::Slot(Pool::Process, 1),
        WriteKey::Slot(Pool::Thread, 1),
        WriteKey::Counts(Pool::Process),
        WriteKey::Counts(Pool::Thread),
        of_root(FREE as u32),
        of_root(FREE_TOO as u32),
        of_child(0),
        of_child(1),
    ];
    for index in 0..4 {
        let slot = 10 + index as u64;
        let made = fixture.creates(Pool::Endpoint, [OWN, OWN_THREAD, slot]);
        assert_eq!(made, Ok(Handle(at(slot))));
        fixture.derive(at(slot), 1, slot + 10);
        assert_eq!(fixture.grants([at(slot), 1, slot]), Ok(()));
        let (source, earlier) = (of_root(10 + index), of_root(20 + index));
        first.extend([source, earlier, of_child(10 + index)]);
        first.push(WriteKey::Slot(Pool::Endpoint, index));
    }
    let checked = fixture.checked();
    for keys in [&[][..], &first] {
        fixture.occupies(&checked);
        assert_eq!(fixture.items_with(keys), 25);
        fixture.discards();
    }
    let (_, thread) = fixture.occupies(&checked);
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    fixture.now += 70;
    for (keys, count) in [(&[][..], 5), (&first, 29)] {
        assert_eq!(fixture.admission(COMMIT, thread), Ok(()));
        assert_eq!(fixture.items_with(keys), count);
        fixture.discards();
    }
}

/// Each error of the ledger and of the scheduler in the second write set, by a
/// creator, amounts or classes that the checks refuse, or by a thread that the first
/// write set does not give: nothing stays of the discarded write set.
#[test]
fn an_admission_refuses_only_what_is_excluded_before_it() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.child();
    fixture.admits(Class::Interactive, [0, 20, 10]);
    fixture.stages();
    let checked = fixture.checked();
    let (process, new) = fixture.occupies(&checked);
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    let later = |thread: ObjectRef| ObjectRef {
        generation: 2,
        ..thread
    };
    let by = |creator| Call { creator, ..COMMIT };
    let with = |amounts| Call { amounts, ..COMMIT };
    let (pool, stale) = (LedgerError::WrongPool, LedgerError::StaleReference);
    for (error, call, thread) in [
        (E::Ledger(pool), by(ROOT), new),
        (E::Ledger(stale), by(later(THREAD)), new),
        (E::Ledger(pool), COMMIT, process),
        (E::Ledger(stale), COMMIT, later(new)),
        (MALFORMED, with([0, 0, 5]), new),
        (NOT_HELD, with([0, 51, 5]), new),
        (TOO_HIGH, by(S), new),
        (E::Scheduler(SchedulerError::InvalidState), COMMIT, S),
    ] {
        let before = (fixture.state(), fixture.records());
        assert_eq!(fixture.admission(call, thread), Err(error));
        fixture.discards();
        fixture.settled();
        assert!((fixture.state(), fixture.records()) == before, "{error:?}");
    }
    assert_eq!(fixture.admission(COMMIT, new), Ok(()));
}

/// A state that no operation leaves and that the checks pass gives a failure after
/// the first write-back and no refusal: the write set in progress is discarded, and
/// those before it stay. The cases are a current thread whose slot is released, run
/// queues that hold the reference of the new thread already, and a lower kernel set
/// that overlaps the segment of the child.
#[test]
fn a_broken_state_gives_a_failure_after_the_first_write_back() {
    let stale = E::Ledger(LedgerError::StaleReference);
    let held = E::Scheduler(SchedulerError::InvalidState);
    let refused = E::Table(TableError::TableBacking);
    for error in [stale, held, refused] {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.stages();
        let slot = if error == stale {
            fixture.child();
            fixture.admits(Class::Interactive, [0, 20, 10]);
            fixture.dispatches(THREAD);
            fixture.cpu(|f| {
                let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
                scheduler::block(&mut f.queues, &mut f.ledger, objects, buffer, f.now)
            });
            fixture.dispatches(S);
            fixture.releases();
            1
        } else {
            0
        };
        if error == held {
            let mut other = Fixture::completed(SLOTS as u32);
            other.stages();
            assert_eq!(other.commits(COMMIT), Ok(None));
            fixture.queues = other.queues;
        }
        if error == refused {
            fixture.kernel_base = SEGMENTS + 0x1000;
        }
        let (before, records) = (fixture.state(), fixture.records());
        assert_eq!(fixture.commits(COMMIT), Ok(Some(error)));
        fixture.settled();
        let after = fixture.state();
        assert_eq!(after.counts[0].allocated, before.counts[0].allocated + 1);
        assert!(after.cursors[3].is_some());
        assert_eq!(after.spaces[slot].is_some(), error == refused);
        assert_eq!(fixture.records() == records, error != refused);
        assert_eq!(after.free, if error == refused { 59 } else { 64 });
    }
}

/// The next number of a sequence that its seed fixes, below `end`.
fn next(seed: &mut u64, end: u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed % end
}

/// The spent of a record with the budget after the charge of an interval: one tick
/// at a time, with the budget back at each end of a period of 100 ticks.
fn charged(spent: u64, budget: u64, since: u64, now: u64) -> u64 {
    (since..now).fold(spent, |spent, tick| {
        let back = if (tick + 1) % 100 == 0 { budget } else { 0 };
        (spent + 1).saturating_sub(back)
    })
}

/// Whether the thread of the root runs on its own context, on that of [`S`], or not
/// at all.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Context {
    Own,
    Lent,
    None,
}

/// Commits with random classes, amounts and times: the model decides by the rules
/// of the contract which pass, and each that passes admits the thread. On the own
/// context of the creator the dispatch is charged up to `now` first, with the budget
/// from before the admission, and the charge changes no answer of the checks.
#[test]
fn a_commit_that_the_checks_pass_always_admits_the_thread() {
    let (mut admitted, mut refused) = (0, 0);
    for (context, seed) in [Context::Own, Context::Lent, Context::None]
        .into_iter()
        .flat_map(|context| (1..9).map(move |seed| (context, seed)))
    {
        let mut fixture = Fixture::completed(SLOTS as u32);
        let (start, mut made) = (fixture.now, 0);
        let (mut spent, mut since) = (0, start);
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64.wrapping_mul(seed);
        if context == Context::Lent {
            fixture.child();
            fixture.admits(Class::Interactive, [0, 20, 10]);
            fixture.cpu(|f| {
                let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
                ledger::lend(&mut f.ledger, objects, buffer, S, THREAD)
            });
        }
        if context != Context::None {
            fixture.dispatches(THREAD);
        }
        for round in 0..12 {
            if made == 3 {
                // The root has no child process left.
                break;
            }
            if !fixture.state().staged[3].staged {
                let begun = [OWN, PACKED, 6 << 32, 0, CHILD_IMAGE];
                assert_eq!(fixture.begins(begun), Ok(()));
                assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
            }
            fixture.now += next(&mut seed, 150);
            let class = next(&mut seed, 3) as usize;
            let ceiling = next(&mut seed, 3) as usize;
            // By class, from background on; those above the class mostly 0.
            let above = |given: u64, one: usize| if one > class && given > 2 { 0 } else { given };
            let given = [0, 1, 2].map(|one| above(next(&mut seed, 24), one));
            let call = Call {
                classes: (class | ceiling << 8) as u64,
                amounts: [given[2], given[1], given[0]],
                ..COMMIT
            };
            let of_root = fixture.ledger.admitted().0[7].2;
            let own = [of_root.background, of_root.interactive, of_root.control];
            let well_formed = given[class] != 0 && (class + 1..3).all(|one| given[one] == 0);
            let within = (0..3).all(|one| given[one] <= own[one]);
            let expected = match (well_formed, within) {
                (false, _) => Err(MALFORMED),
                (_, false) => Err(NOT_HELD),
                _ if fixture.root.objects.counts(Pool::Process).free == 0 => Err(POOL_FULL),
                _ => Ok(None),
            };
            if context == Context::Own && round % 2 == 1 {
                // The form of the amounts is a check of the arguments alone.
                let answers = |f: &Fixture| {
                    let (queues, ledger, objects) = (&f.queues, &f.ledger, &f.root.objects);
                    let (class, ceiling) = (CLASSES[class], CLASSES[ceiling]);
                    (
                        ledger::check_holdings(ledger, objects, THREAD, amounts(call.amounts)),
                        scheduler::check_class(
                            queues, ledger, objects, THREAD, class, ceiling, f.now,
                        ),
                    )
                };
                let before = answers(&fixture);
                fixture.cpu(|f| {
                    let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
                    scheduler::requeue(&mut f.queues, &mut f.ledger, objects, buffer, THREAD, f.now)
                });
                assert_eq!(answers(&fixture), before);
                (spent, since) = (charged(spent, own[2], since, fixture.now), fixture.now);
            }
            let slot = fixture.root.objects.choose(POOL + 1, AllocClass::Ordinary);
            assert_eq!(fixture.commits(call), expected, "{context:?} {round}");
            fixture.settled();
            if expected.is_err() {
                refused += 1;
                continue;
            }
            let holdings = fixture.ledger.admitted().0;
            let new = holdings[slot.expect("a slot") as usize];
            assert_eq!(
                new,
                (CLASSES[class], CLASSES[ceiling], amounts(call.amounts))
            );
            let left = [2, 1, 0].map(|one| own[one] - given[one]);
            assert_eq!(holdings[7].2, amounts(left));
            let mut cpu = 0;
            if context == Context::Own {
                cpu = fixture.now - start;
                (spent, since) = (charged(spent, own[2], since, fixture.now), fixture.now);
            }
            let account = fixture.ledger.account(THREAD);
            assert_eq!((account.cpu, account.spent.0), (cpu, spent));
            // The end of the commit, which leaves the record empty.
            staging::clear(fixture.root.slots, ROOT.slot);
            made += 1;
            for slot in [FREE, FREE_TOO] {
                fixture.close(made << 16 | slot).expect("a capability");
            }
        }
        admitted += made;
    }
    assert!(admitted > 40 && refused > 40, "{admitted} {refused}");
}
