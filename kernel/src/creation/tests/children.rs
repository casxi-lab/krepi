//! What a commit writes: the child with its thread and its first capabilities, the
//! items of its write sets, the fault-injection point of the first, the admission
//! after it, which succeeds whenever the checks pass, and the errors that a broken
//! state gives there; and what the child creates and its creator withdraws.
//!
//! Feature: krepi.kernel.creation

use super::commit::*;
use super::handles::*;
use super::spawn::{DATA, TEXT};
use super::staged::{PACKED, objects, packed};
use super::writes::FAULT;
use super::*;
use crate::creation::commit::{self, Checked};
use crate::ledger;
use crate::scheduler::{self, Selection};
use CreationError as E;

/// The child of the root in the lowest slot of the process pool.
pub(super) const CHILD: ObjectRef = ObjectRef {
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
        let (process, thread, _) = made.expect("the first write set");
        (process, thread)
    }

    /// Checks what excludes, at the start of the second write set, the errors that no
    /// state of a test gives there: no item is in the buffer (`WriteSetFull`); the
    /// thread of the root, which makes the call, and the new one are live (`WrongPool`
    /// and `StaleReference` of `scheduler::admit`); and so is the current thread, if any
    /// (`WrongPool` of `requeue`), which runs (`InvalidState`).
    fn excludes(&mut self, new: ObjectRef) {
        assert_eq!(self.items_with(&[]), 0);
        let live = |thread| {
            self.root
                .objects
                .resolve(thread, ObjectKind::Thread)
                .is_ok()
        };
        assert!(live(THREAD) && live(new));
        if let Some(running) = scheduler::running(&self.queues) {
            let threads = self.queues.admitted().0;
            let mut ready = threads
                .iter()
                .filter(|admitted| admitted.0 == running.thread);
            assert!(live(running.thread) && ready.next().is_some_and(|admitted| !admitted.1));
        }
    }

    /// The object, the rights and the badge of the capability in the slot of the table
    /// of the process, or none.
    pub(super) fn held(&self, process: ObjectRef, slot: u64) -> Option<(ObjectRef, u64, u64)> {
        let entries = self.root.objects.entries();
        let slots = entries.len() / self.segments.len();
        let words = entries[process.slot as usize * slots + slot as usize].words;
        let object = ObjectRef {
            pool: words[4],
            slot: words[5] as u32,
            generation: words[6],
        };
        (words[0] == 1).then_some((object, words[3] >> 8 & 0xff, words[7]))
    }

    /// Creates a child with these masks, 20 private pages, the shares of the objects and
    /// the grants, after the fourth of which another is refused.
    fn makes_child(&mut self, masks: [u64; 2], shares: u64, grants: &[[u64; 3]]) {
        let slots_and_masks = packed(FREE, FREE_TOO, masks[0], masks[1]);
        let begun = [OWN, slots_and_masks, 20 << 32 | 5, shares, CHILD_IMAGE];
        assert_eq!(self.begins(begun), Ok(()));
        for segment in [TEXT, DATA] {
            assert_eq!(self.spawn_segment(segment), Ok(()));
        }
        for grant in grants {
            assert_eq!(self.grants(*grant), Ok(()));
        }
        if grants.len() == 4 {
            self.refuses(E::GrantsFull, |f| f.grants([OWN, 1, 9]).err());
        }
        assert_eq!(self.commits(COMMIT), Ok(None));
        assert_eq!(self.completes(), [at(FREE), at(FREE_TOO)]);
    }

    /// A child of the root by a commit of [`TEXT`] without a share and a grant, whose
    /// handles are in the slot and in the next one: its process and its thread.
    pub(crate) fn spawns(&mut self, slot: u64) -> (ObjectRef, ObjectRef) {
        let begun = [OWN, packed(slot, slot + 1, 0, 0), 5 << 32, 0, CHILD_IMAGE];
        assert_eq!(self.begins(begun), Ok(()));
        assert_eq!(self.spawn_segment(TEXT), Ok(()));
        assert_eq!(self.commits(COMMIT), Ok(None));
        let cursor = staging::cursor_at(self.root.slots, ROOT.slot).expect("a cursor");
        assert_eq!(self.completes(), [at(slot), at(slot + 1)]);
        (cursor.child, cursor.thread)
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
/// is staged. The VM head of the child is empty, and the child is alive and the only
/// one of the root. The entries of the capability tables are not in it.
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
    state.regions[0] = None;
    state.records[0] = alive([0; 4]);
    state.records[3] = alive([1, 1, 0, 0]);
    let (class, ceiling) = (Class::Interactive, Class::Control);
    state.holdings.0[0] = (class, ceiling, amounts([0, 10, 5]));
    state.holdings.0[7].2 = amounts([20, 40, 20]);
    state.threads.0.insert(0, (S, true, class, class, 10));
    state.ready[1].0.push(0);
    let (free, taken) = ("held: false, generation: 0", "held: true, generation: 1");
    state.asids = state.asids.replacen(free, taken, 1);
    let space = "Space { token: AsidToken { asid: 2, generation: 1 }, cpus: 0 }";
    state.spaces[0] = Some(space.into());
    state.tables[0].0 = 1;
    let (free, chains) = (
        (6..64).collect::<Vec<_>>(),
        [(0, 2, &[5, 4, 3, 2, 1][..]), (3, 2, &[0])],
    );
    state.pool = pages(before.pool.1[1], &free, &chains);
    let handles = [at(FREE), at(FREE_TOO)];
    let child = (CHILD, handles, COMMIT.entry, FRAMES + 0x5000, false);
    state.cursors[3] = Some((RootPlan::EMPTY, 0, 0, 0, BUNDLE, S, child));
    state
}

/// A commit creates the child and its thread, gives the creator every right to
/// both, and the child what the masks and the grants ask for, each from its own
/// source; nothing else of the state changes, no context among it, and what was
/// staged stays beside the cursor. Each pool keeps a slot of its control reserve,
/// and the frames join the chain of the child, not that of another process. The VM head
/// of the child is empty and its lifecycle record new, whatever its slot held; the VM
/// head of the creator stays, and its lifecycle record gains the child alone. The
/// result then writes the initial context of the thread, at the entry with the top of
/// the image window, and empties the record; beside them only the tables of the child
/// have changed, which the fixture empties.
#[test]
fn ex5_a_commit_creates_the_child_with_its_first_capabilities() {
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
    for slot in [0, 3] {
        fixture.root.slots.regions[slot] = used_head();
    }
    states::fill(&mut fixture.root.slots.records, 0);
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
    let records = fixture.records();
    assert_eq!(fixture.completes(), [at(FREE), at(FREE_TOO)]);
    expected.cursors[3] = None;
    expected.staged[3] = Staging::EMPTY.held();
    expected.tables[0].0 = 1;
    let context = &mut expected.contexts[0].0;
    (context[31], context[32], context[33]) = (0x40_2020_0000, COMMIT.entry, 0x340);
    assert_eq!(fixture.state(), expected);
    assert!(fixture.records() == records);
}

/// Each mask alone, none and every right for each of the two fixed slots: the child
/// holds itself and its thread with the rights of the mask and without a badge, and
/// nothing for a mask of 0. Its quota and the two objects count what it holds.
#[test]
fn a_child_holds_what_its_masks_ask_for() {
    let own = (0..5).map(|bit| (1 << bit, 0));
    let of_thread = (0..4).map(|bit| (0, 1 << bit));
    let others = [(0, 0), (31, 15), (31, 0), (0, 15)];
    for (own, of_thread) in own.chain(of_thread).chain(others) {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.makes_child([own, of_thread], 0, &[]);
        let state = fixture.state();
        let mut held = 0;
        for (index, (object, mask)) in [(CHILD, own), (S, of_thread)].into_iter().enumerate() {
            let given = (mask != 0) as u64;
            let expected = (mask != 0).then_some((object, mask, 0));
            assert_eq!(fixture.held(CHILD, index as u64), expected);
            assert_eq!(state.slots[index][0].3, 1 + given);
            held += given;
        }
        assert_eq!(state.slots[0][0].2[3], item(SLOTS, held, 0));
        assert_eq!(
            state.entries.iter().filter(|e| e.words[0] == 1).count() as u64,
            4 + held
        );
    }
}

/// Four grants, each with fewer rights than its source and with the badge of the
/// source, which the child holds; a fifth is refused. The revocation of the capability
/// of the creator to the child, and of the source of a grant, removes what the child
/// holds by it, and nothing else; the target of each stays.
#[test]
fn a_revocation_of_the_creator_removes_what_the_child_holds_by_it() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    let made = fixture.creates(Pool::Endpoint, [OWN, OWN_THREAD, 10]);
    assert_eq!(made, Ok(Handle(at(10))));
    let badged = [(20, 1), (21, 2), (22, 3), (23, 1 | 2)].map(|(slot, rights)| {
        let source = fixture.table(|tables, objects, buffer| {
            let badge = 0x1_0000_0000 + slot;
            tables.derive(objects, buffer, ROOT, Handle(at(10)), 15, slot, badge)
        });
        assert_eq!(source, Ok(Handle(at(slot))));
        [at(slot), rights, slot + 10]
    });
    fixture.makes_child([31, 15], 0, &badged);
    let endpoint = ObjectRef {
        pool: POOL + 2,
        ..S
    };
    let mut expected = std::vec![(0, Some((CHILD, 31, 0))), (1, Some((S, 15, 0)))];
    for [source, rights, slot] in badged {
        let badge = 0x1_0000_0000 + (source & 0xffff);
        expected.push((slot, Some((endpoint, rights, badge))));
    }
    for (row, target) in [(None, 0), (Some(0), at(FREE)), (Some(4), at(22))] {
        if let Some(row) = row {
            fixture.does(Act::Revoked(target), &mut { COMMIT });
            assert!(fixture.held(ROOT, target & 0xffff).is_some());
            expected[row].1 = None;
        }
        for (slot, held) in &expected {
            assert_eq!(fixture.held(CHILD, *slot), *held, "{slot}");
        }
    }
}

/// The grants of one source join its children in the order of their staging, which that
/// of their slots is not.
#[test]
fn the_grants_of_one_source_are_its_children_in_their_order() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.stages();
    for slot in [9, 7, 8] {
        assert_eq!(fixture.grants([OWN_THREAD, 1, slot]), Ok(()));
    }
    assert_eq!(fixture.commits(COMMIT), Ok(None));
    let entries = fixture.root.objects.entries();
    // The slots of `first_child` of the source and of `next` of each copy.
    let source = &entries[(ROOT.slot as usize) * SLOTS as usize + 1].words;
    let next = [9, 7, 8].map(|slot| entries[slot].words[82]);
    assert_eq!((source[86], next), (9, [7, 8, 0]));
}

/// A child creates with CREATE on itself alone: without that right it is refused, and
/// with the right on another process too. What it creates, endpoints up to its share
/// and a child, it owns and pays for, and the usage of its creator stays.
#[test]
fn a_child_creates_for_itself_within_its_shares() {
    for own in [15, 31] {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.makes_child([own, 15], objects(1, 2, 3), &[[OWN, 16, 2]]);
        fixture.caller = CHILD;
        let before = fixture.state().slots[0][ROOT.slot as usize];
        let begun = [OWN, PACKED, 6 << 32, 0, CHILD_IMAGE];
        let other = [at(2), OWN_THREAD, 10];
        fixture.refuses(E::NotOwnProcess, |f| f.creates(Pool::Endpoint, other).err());
        if own == 15 {
            let endpoint = [OWN, OWN_THREAD, 10];
            fixture.refuses(DENIED, |f| f.creates(Pool::Endpoint, endpoint).err());
            fixture.refuses(DENIED, |f| f.begins(begun).err());
            continue;
        }
        for slot in [10, 11] {
            let made = fixture.creates(Pool::Endpoint, [OWN, OWN_THREAD, slot]);
            assert_eq!(made, Ok(Handle(at(slot))));
        }
        let third = [OWN, OWN_THREAD, 12];
        fixture.refuses(QUOTA, |f| f.creates(Pool::Endpoint, third).err());
        assert_eq!(fixture.begins(begun), Ok(()));
        assert_eq!(fixture.spawn_segment(TEXT), Ok(()));
        let call = Call {
            creator: S,
            classes: 1 | 1 << 8,
            amounts: [0, 4, 2],
            ..COMMIT
        };
        assert_eq!(fixture.commits(call), Ok(None));
        assert_eq!(fixture.completes(), [at(FREE), at(FREE_TOO)]);
        let state = fixture.state();
        let owned = SlotState::Allocated(ObjectOwner::Process(CHILD));
        let (owner, _, paid, _) = state.slots[1][1];
        assert_eq!((owner, paid), (owned, [item(0, 0, 0); 7]));
        let paid = state.slots[0][0].2.map(|item| (item.limit, item.ordinary));
        assert_eq!(paid[..4], [(1, 1), (2, 2), (3, 0), (SLOTS, 7)]);
        assert_eq!(paid[4..], [(5, 0), (14, 5), (33, 33)]);
        assert_eq!(state.slots[0][ROOT.slot as usize], before);
        fixture.refuses(QUOTA, |f| {
            f.begins([OWN, packed(20, 21, 31, 15), 0, 0, 1]).err()
        });
    }
}

/// The fault-injection point of the first write set leaves the state from before
/// the commit, with the VM head and the lifecycle record that the slot of the child
/// had and the chain of the former child of the root, and the commit then succeeds as
/// if there had been no fault, and links the child after the former one.
#[test]
fn a_fault_in_the_first_write_set_leaves_the_state_from_before_the_commit() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.spawns(6);
    fixture.dispatches(THREAD);
    fixture.stages();
    fixture.root.slots.regions[1] = used_head();
    states::fill(&mut fixture.root.slots.records, 1);
    fixture.now += 70;
    fixture.refuses(FAULT, |f| f.commits_at(COMMIT, FaultPoint::armed()).err());
    assert_eq!(fixture.commits(COMMIT), Ok(None));
    let [former, new, root] = [[0, 0, 0, 2], [0, 0, 1, 0], [1, 2, 0, 0]].map(alive);
    assert_eq!(fixture.state().records[..4], [former, new, None, root]);
    fixture.settled();
}

/// With four grants of four objects, each with a capability derived earlier from
/// its source, a thread in the queue of the class of the new one, and a creator
/// that runs on its own context, the first write set has 26 items and the second 5,
/// of which they share the slot of the new thread. A thread beside that of the root
/// makes the slot of the new thread another number than that of the new process. The
/// lifecycle record of the creator names no child before, so the commit stages the
/// process slot of the creator again, the same item.
#[test]
fn the_two_write_sets_of_a_commit_have_26_and_5_items() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.child();
    fixture.object(Pool::Thread, ObjectOwner::Process(ROOT));
    fixture.admits(Class::Interactive, [0, 20, 10]);
    fixture.dispatches(THREAD);
    fixture.stages();
    let mut first = std::vec![
        WriteKey::Slot(Pool::Process, ROOT.slot),
        WriteKey::Slot(Pool::Process, 1),
        WriteKey::Slot(Pool::Thread, 2),
        WriteKey::Counts(Pool::Process),
        WriteKey::Counts(Pool::Thread),
        of_root(FREE as u32),
        of_root(FREE_TOO as u32),
        of_child(0),
        of_child(1),
        head_of(1),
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
        assert_eq!(fixture.items_with(keys), 26);
        fixture.discards();
    }
    let (_, thread) = fixture.occupies(&checked);
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    fixture.excludes(thread);
    fixture.now += 70;
    for (keys, count) in [(&[][..], 5), (&first, 30)] {
        assert_eq!(fixture.admission(COMMIT, thread), Ok(()));
        assert_eq!(fixture.items_with(keys), count);
        fixture.discards();
    }
}

/// The same commit by a creator that has a child already: the slot of that child is
/// one item more of the first write set, which has 27, and the two have 31 different
/// ones.
#[test]
fn a_creator_with_a_child_has_27_and_5_items() {
    let mut fixture = Fixture::completed(SLOTS as u32);
    fixture.child();
    fixture.object(Pool::Thread, ObjectOwner::Process(ROOT));
    let (former, _) = fixture.spawns(6);
    fixture.admits(Class::Interactive, [0, 20, 10]);
    fixture.dispatches(THREAD);
    fixture.stages();
    let mut first = std::vec![
        WriteKey::Slot(Pool::Process, ROOT.slot),
        WriteKey::Slot(Pool::Process, former.slot),
        WriteKey::Slot(Pool::Process, 2),
        WriteKey::Slot(Pool::Thread, 3),
        WriteKey::Counts(Pool::Process),
        WriteKey::Counts(Pool::Thread),
        of_root(FREE as u32),
        of_root(FREE_TOO as u32),
        WriteKey::Entry(2, 0),
        WriteKey::Entry(2, 1),
        head_of(2),
    ];
    for index in 0..4 {
        let slot = 10 + index as u64;
        let made = fixture.creates(Pool::Endpoint, [OWN, OWN_THREAD, slot]);
        assert_eq!(made, Ok(Handle(at(slot))));
        fixture.derive(at(slot), 1, slot + 10);
        assert_eq!(fixture.grants([at(slot), 1, slot]), Ok(()));
        first.extend([of_root(10 + index), of_root(20 + index)]);
        first.push(WriteKey::Entry(2, 10 + index));
        first.push(WriteKey::Slot(Pool::Endpoint, index));
    }
    let checked = fixture.checked();
    for keys in [&[][..], &first] {
        fixture.occupies(&checked);
        assert_eq!(fixture.items_with(keys), 27);
        fixture.discards();
    }
    let (_, thread) = fixture.occupies(&checked);
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    fixture.now += 70;
    for (keys, count) in [(&[][..], 5), (&first, 31)] {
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
    fixture.excludes(new);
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
        assert_eq!(after.pool.1[3], if error == refused { 59 } else { 64 });
    }
}

/// The next number of a sequence that its seed fixes, below `end`.
pub(super) fn next(seed: &mut u64, end: u64) -> u64 {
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
            fixture.excludes(THREAD);
            assert_eq!(fixture.commits(call), expected, "{context:?} {round}");
            fixture.settled();
            if expected.is_err() {
                refused += 1;
                continue;
            }
            let slot = slot.expect("a slot");
            let queue = fixture.queues.ready(CLASSES[class]).0;
            assert_eq!(queue.last(), Some(&slot), "the last of its class");
            let holdings = fixture.ledger.admitted().0;
            let new = holdings[slot as usize];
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

/// The function that makes the first write set of a commit.
type Create = fn(
    &mut ObjectTable<'_>,
    u64,
    &mut CapabilityTables,
    &mut WriteSet,
    ObjectRef,
    &Checked,
) -> Result<(ObjectRef, ObjectRef, [Handle; 2]), CreationError>;

/// The first write set gives the result and the state of its code before: without and
/// with the masks and the four grants, with room for all its items and for fewer, and
/// where a slot that the checks chose or a share is taken after them. The creator has
/// no child before, since the code before had no link of the children. The two name a
/// full buffer by the component whose item met it, which is not the same for both; no
/// commit meets one.
#[test]
fn the_first_write_set_of_a_commit_agrees_with_its_code_before() {
    let ended = |create: Create, masks: [u64; 2], grants: u64, broken: u8, room: usize| {
        let mut fixture = Fixture::completed(SLOTS as u32);
        fixture.stages();
        fixture.request(|r| (r.process_mask, r.thread_mask) = (masks[0], masks[1]));
        for slot in 10..10 + grants {
            let made = fixture.creates(Pool::Endpoint, [OWN, OWN_THREAD, slot]);
            assert_eq!(made, Ok(Handle(at(slot))));
            fixture.derive(at(slot), 1, slot + 10);
            assert_eq!(fixture.grants([at(slot), 1, slot]), Ok(()));
        }
        let checked = fixture.checked();
        match broken {
            0 => {}
            1 => drop(fixture.object(Pool::Process, ObjectOwner::Process(ROOT))),
            2 => drop(fixture.object(Pool::Thread, ObjectOwner::Process(ROOT))),
            _ => {
                let left = fixture.root.objects.resolve(ROOT, ObjectKind::Process);
                let left = left.expect("the root").record.usage(QuotaItem::Endpoints);
                let taken = left.limit - left.ordinary;
                fixture.charge(ROOT, QuotaItem::Endpoints, taken);
            }
        }
        fixture.fill(None, room);
        let (root, buffer) = (&mut fixture.root, &mut fixture.buffers.buffer);
        let (objects, capabilities) = (&mut root.objects, &mut root.capabilities);
        let made = create(objects, POOL, capabilities, buffer, ROOT, &checked);
        let made = made.map_err(|error| match error {
            E::Capability(CapabilityError::Object(ObjectError::WriteSetFull)) => {
                E::Object(ObjectError::WriteSetFull)
            }
            error => error,
        });
        match made {
            Ok(_) => assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(())),
            Err(_) => fixture.discards(),
        }
        fixture.settled();
        (made, fixture.state())
    };
    for (masks, grants) in [([0, 0], 0), ([21, 11], 0), ([21, 11], 4)] {
        for (broken, room) in (0..27)
            .map(|room| (0, room))
            .chain([(1, 64), (2, 64), (3, 64)])
        {
            let new = ended(commit::create, masks, grants, broken, room);
            let old = ended(commit::old::create_old, masks, grants, broken, room);
            assert_eq!(new, old, "{masks:?} {grants} {broken} {room}");
        }
    }
}
