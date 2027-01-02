//! The write sets of the boot of the root and of its acknowledgements: their
//! items; the fault-injection point of the first; the errors after it, which
//! keep the write sets before them; and the functions that make every call
//! before they look at a result.
//!
//! Feature: krepi.kernel.root

use super::*;
use crate::scheduler::{self, Selection};

/// The keys of the first write set: the slots of the process and of the
/// thread, the counts of their pools, the record of the kernel domain, the two
/// entries of the table of the process and its VM head.
const PAIR: [WriteKey; 8] = [
    WriteKey::Slot(Pool::Process, 3),
    WriteKey::Slot(Pool::Thread, 7),
    WriteKey::Counts(Pool::Process),
    WriteKey::Counts(Pool::Thread),
    WriteKey::Kernel,
    WriteKey::Entry(3, 0),
    WriteKey::Entry(3, 1),
    head_of(3),
];

/// The error of an armed fault-injection point.
pub(super) const FAULT: CreationError = CreationError::Object(ObjectError::InjectedFault);

/// The error of a full buffer.
const FULL: CreationError = CreationError::Object(ObjectError::WriteSetFull);

/// The function that makes the first write set of the boot of the root.
type Create = fn(
    &mut ObjectTable<'_>,
    Capacities,
    u64,
    &mut CapabilityTables,
    &mut WriteSet,
    &root::Checked,
    &RootBoot,
) -> Result<(ObjectRef, ObjectRef), CreationError>;

impl Fixture {
    /// Makes the first write set on the copies.
    fn create(&mut self) -> Result<(ObjectRef, ObjectRef), CreationError> {
        self.creates_by(root::create, |_| {})
    }

    /// Makes the first write set on the copies by the function, after a change of the
    /// state that the checks have passed.
    fn creates_by(
        &mut self,
        create: Create,
        change: impl FnOnce(&mut Fixture),
    ) -> Result<(ObjectRef, ObjectRef), CreationError> {
        let (boot, root) = (self.arguments(), &mut self.root);
        let (capacities, pool) = (root.capacities, root.tables);
        let (objects, ledger) = (&mut root.objects, &self.ledger);
        let (asids, limits) = (&root.asids, root.limits);
        let checked = root::check(
            objects, capacities, POOL, asids, pool, limits, ledger, 4, &boot,
        );
        let Ok(checked) = checked else {
            panic!("the checks pass")
        };
        change(self);
        let root = &mut self.root;
        create(
            &mut root.objects,
            capacities,
            POOL,
            &mut root.capabilities,
            &mut self.buffers.buffer,
            &checked,
            &boot,
        )
    }

    /// Makes the second write set on the copies.
    fn admit(&mut self) -> Result<(), CreationError> {
        let (objects, buffer) = (&self.root.objects, &mut self.buffers.buffer);
        let (ledger, queues) = (&mut self.ledger, &mut self.queues);
        root::admit(objects, ledger, queues, buffer, THREAD, self.now)
    }

    /// Writes the write set in progress back, at `point`.
    pub(super) fn write_back(&mut self, point: FaultPoint) -> Result<(), CreationError> {
        let (objects, capabilities) = (&mut self.root.objects, &mut self.root.capabilities);
        let (ledger, queues) = (&mut self.ledger, &mut self.queues);
        let buffers = &mut self.buffers;
        root::write_back(objects, capabilities, ledger, queues, buffers, point)
    }

    /// Stages the keys on top of the items in the buffer, counts the items
    /// and empties the buffer.
    pub(super) fn items_with(&mut self, keys: &[WriteKey]) -> usize {
        let (objects, buffer) = (&self.root.objects, &mut self.buffers.buffer);
        for key in keys {
            buffer.stage(objects, *key).expect("room in the buffer");
        }
        items(objects, buffer)
    }

    /// Fills the empty buffer with the item `held`, when there is one, and
    /// items of no component until `room` more fit.
    pub(crate) fn fill(&mut self, held: Option<WriteKey>, room: usize) {
        let (objects, buffer) = (&self.root.objects, &mut self.buffers.buffer);
        let others = (0..64).map(WriteKey::Other);
        for key in held.into_iter().chain(others).take(64 - room) {
            buffer.stage(objects, key).expect("room in the buffer");
        }
    }

    /// Boots the root with the fault-injection point of the first write set
    /// armed.
    fn boot_at_fault(&mut self) -> Option<CreationError> {
        let (boot, root) = (self.arguments(), &mut self.root);
        let segments = Segments::new(&mut self.segments, &self.kernel, KERNEL, BITS);
        let booted = root::boot(
            &mut root.objects,
            root.capacities,
            root.first_pool,
            &mut root.capabilities,
            &mut root.asids,
            root.tables,
            root.limits,
            root.slots,
            &mut self.ledger,
            &mut self.queues,
            &mut self.buffers,
            segments,
            boot,
            FaultPoint::armed(),
        );
        booted.err()
    }

    /// Makes the write set of the first page on the copies, and its plan.
    fn stage_page(&mut self) -> Result<WritePlan, CreationError> {
        let page = plans::next_page(staging::first(&self.arguments(), THREAD));
        let (page, _) = page.expect("a page");
        let segments = Segments::new(&mut self.segments, &self.kernel, KERNEL, BITS);
        let (objects, buffer) = (&self.root.objects, &mut self.buffers.buffer);
        plans::stage_page(objects, buffer, segments, 3, 3, SEGMENT, page)
    }
}

/// The plan of the first page, that of the boot information, in the empty
/// segment of the root.
fn first_plan() -> Result<WritePlan, CreationError> {
    let plan = tables().map_page(BOOT_INFO, PRIVATE, Kind::UserReadOnly, SEGMENT, BITS);
    plan.map_err(CreationError::Table)
}

/// The keys of [`PAIR`] are the items of the first write set: staged again,
/// they add none.
#[test]
fn the_first_write_set_has_the_8_items_of_the_pair() {
    let mut fixture = Fixture::new();
    assert_eq!(fixture.create(), Ok((ROOT, THREAD)));
    assert_eq!(fixture.items_with(&[]), 8);
    fixture.root.capabilities.drop_counts();
    assert_eq!(fixture.create(), Ok((ROOT, THREAD)));
    assert_eq!(fixture.items_with(&PAIR), 8);
}

/// The admission changes the thread slot, which the first write set has too,
/// and two items of the ledger and of the scheduler, which it has not: 10 items
/// in all, those of the contract.
#[test]
fn the_admission_has_3_items_and_shares_1_with_the_pair() {
    for (keys, count) in [(&PAIR[1..2], 3), (&PAIR[..], 10)] {
        let mut fixture = Fixture::new();
        assert_eq!(fixture.create(), Ok((ROOT, THREAD)));
        assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
        assert_eq!(fixture.admit(), Ok(()));
        assert_eq!(fixture.items_with(keys), count);
    }
}

/// The record of the address space and each page take the process slot, and
/// the end the thread slot as well.
#[test]
fn the_write_sets_after_the_admission_have_1_item_and_the_last_2() {
    let mut fixture = Fixture::new();
    let process = &PAIR[..1];
    for keys in [&[][..], process] {
        let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
        assert_eq!(root::stage_space(objects, buffer, 3), Ok(()));
        assert_eq!(fixture.items_with(keys), 1);
        assert!(fixture.stage_page().is_ok());
        assert_eq!(fixture.items_with(keys), 1);
        fixture.segments[3].tables = tables();
    }
    for keys in [&[][..], &PAIR[..2]] {
        let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
        assert_eq!(plans::stage_end(objects, buffer, 3, 7), Ok(()));
        assert_eq!(fixture.items_with(keys), 2);
    }
}

/// The last acknowledgement stages both slots itself: with one of them in the
/// full buffer already the other has no room, and with both in it the boot
/// ends.
#[test]
fn the_end_holds_the_slots_of_the_root_and_of_its_thread() {
    let mut fixture = Fixture::booted();
    for _ in 0..29 {
        assert!(fixture.step().is_ok());
    }
    for key in &PAIR[..2] {
        fixture.fill(Some(*key), 0);
        assert_eq!(fixture.step().err(), Some(FULL), "{key:?}");
    }
    fixture.fill(Some(PAIR[0]), 1);
    let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
    buffer.stage(objects, PAIR[1]).expect("room in the buffer");
    assert!(matches!(fixture.step(), Ok(Step::Complete)));
}

/// A fault writes neither the ledger nor the run queues, which follow the
/// buffer: here in the write-back of the admission, which changes both.
#[test]
fn a_fault_leaves_the_ledger_and_the_run_queues_as_they_were() {
    let mut fixture = Fixture::new();
    assert_eq!(fixture.create(), Ok((ROOT, THREAD)));
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    let cpu = (fixture.ledger.snapshot(), fixture.queues.snapshot());
    assert_eq!(fixture.admit(), Ok(()));
    assert_eq!(fixture.write_back(FaultPoint::armed()), Err(FAULT));
    assert!(!fixture.ledger.settled() && !fixture.queues.settled());
    fixture.ledger.discard();
    fixture.queues.discard();
    assert!((fixture.ledger.snapshot(), fixture.queues.snapshot()) == cpu);
}

/// The fault-injection point of the first write set leaves the state from
/// before the boot, with the VM head that the slot had, and the boot then
/// succeeds as if there had been no fault.
#[test]
fn a_fault_in_the_first_write_set_leaves_the_state_from_before() {
    let mut fixture = Fixture::new();
    fixture.root.slots.regions[3] = used_head();
    let before = fixture.state();
    fixture.refuses(FAULT, Fixture::boot_at_fault);
    assert_eq!(fixture.boots(), Ok(ROOT));
    let mut expected = with_root(&before);
    expected.tables[3].0 = 1;
    assert_eq!(fixture.state(), expected);
}

/// An error discards the copies of every component, also those that the boot
/// has not reached: here the timer deadline that a choice of the scheduler,
/// whose write set no one ended, left on its copies.
#[test]
fn an_error_empties_the_copies_of_every_component() {
    let mut fixture = Fixture::new();
    let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
    let (ledger, queues) = (&mut fixture.ledger, &mut fixture.queues);
    let deadline = Some(300);
    let idle = scheduler::choose(queues, ledger, objects, buffer, 250, deadline);
    assert_eq!(idle, Ok(Selection::Idle(deadline)));
    assert!(!fixture.queues.settled());
    assert_eq!(fixture.boot_at_fault(), Some(FAULT));
    fixture.settled();
}

/// A lower kernel set whose pool overlaps the segment, which no boot wiring
/// gives, is refused by the page tables after the three write sets, which
/// stay.
#[test]
fn a_refused_copy_of_the_kernel_tables_keeps_the_three_write_sets() {
    let mut fixture = Fixture::new();
    let before = fixture.state();
    fixture.kernel_base = SEGMENT + 0x1000;
    let refused = CreationError::Table(TableError::TableBacking);
    assert_eq!(fixture.boot().err(), Some(refused));
    assert_eq!(fixture.state(), with_root(&before));
    fixture.settled();
}

/// Run queues that hold a thread of the same reference, which no boot wiring
/// gives, refuse the admission: the first write set stays, and the ledger and
/// the run queues are as before it, although the ledger had admitted the
/// thread on its copies.
#[test]
fn a_refused_admission_keeps_the_first_write_set_alone() {
    let mut fixture = Fixture::new();
    fixture.queues = Fixture::booted().queues;
    let before = fixture.state();
    let cpu = (fixture.ledger.snapshot(), fixture.queues.snapshot());
    let refused = CreationError::Scheduler(SchedulerError::InvalidState);
    assert_eq!(fixture.boot().err(), Some(refused));
    assert_eq!(fixture.state(), with_pair(&before));
    assert!((fixture.ledger.snapshot(), fixture.queues.snapshot()) == cpu);
    fixture.settled();
}

/// The items that [`Fixture::fill`] leaves are all counted, so a buffer that
/// a test has filled does not pass for an empty one.
#[test]
fn the_items_of_a_filled_buffer_are_counted() {
    let mut fixture = Fixture::new();
    for room in [0, 1, 63, 64] {
        fixture.fill(None, room);
        assert_eq!(fixture.items_with(&[]), 64 - room);
    }
}

/// With room for no item or for one, or with the second item in the full
/// buffer already, an occupation and the end give the error of the buffer.
#[test]
fn an_item_without_room_gives_the_error_of_the_buffer() {
    let mut fixture = Fixture::new();
    for (held, room) in [(false, 0), (false, 1), (true, 0)] {
        fixture.fill(held.then_some(PAIR[2]), room);
        assert_eq!(fixture.create(), Err(FULL), "{held} {room}");
        fixture.buffers.buffer.discard();
        fixture.fill(held.then_some(PAIR[1]), room);
        let (objects, buffer) = (&fixture.root.objects, &mut fixture.buffers.buffer);
        let ended = plans::stage_end(objects, buffer, 3, 7);
        assert_eq!(ended, Err(FULL), "{held} {room}");
        fixture.buffers.buffer.discard();
    }
}

/// Without room for the item of the cursor no plan of the page is made, since
/// a plan takes effect in the table record of the segment at once.
#[test]
fn a_page_without_room_for_its_cursor_takes_no_table() {
    let mut fixture = Fixture::new();
    fixture.segments[3].tables = tables();
    fixture.fill(None, 0);
    assert_eq!(fixture.stage_page(), Err(FULL));
    assert_eq!(fixture.segments[3].tables.used(), 1);
    fixture.buffers.buffer.discard();
    assert_eq!(fixture.stage_page(), first_plan());
}

/// A ledger that has admitted a root gives its error although the scheduler
/// admits the thread on its copies, which the discard empties.
#[test]
fn the_error_of_the_ledger_comes_before_the_scheduler() {
    let mut fixture = Fixture::new();
    assert_eq!(fixture.create(), Ok((ROOT, THREAD)));
    assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(()));
    fixture.ledger = Fixture::booted().ledger;
    let cpu = (fixture.ledger.snapshot(), fixture.queues.snapshot());
    let rejected = CreationError::Ledger(LedgerError::AdmissionRejected);
    assert_eq!(fixture.admit(), Err(rejected));
    assert!(!fixture.queues.settled(), "the scheduler was not called");
    fixture.buffers.buffer.discard();
    fixture.ledger.discard();
    fixture.queues.discard();
    assert!((fixture.ledger.snapshot(), fixture.queues.snapshot()) == cpu);
}

/// The first write set of the boot gives the result and the state of its code before:
/// with room for its 8 items or for fewer, and where a slot that the checks chose is
/// taken after them or the kernel domain has no room for the charge. No case makes the
/// start of the limits or the charge of the private pages fail, since they do not for a
/// state that the checks pass. The two name a full buffer by the component whose item
/// met it, which is not the same for both; no boot meets one.
#[test]
fn the_first_write_set_of_the_boot_agrees_with_its_code_before() {
    let ended = |create: Create, broken: u8, room: usize| {
        let mut fixture = Fixture::new();
        fixture.fill(None, room);
        let made = fixture.creates_by(create, |f| {
            let changed = |f: &mut Fixture, pool: Pool, slot| {
                f.table(|_, objects, buffer| {
                    buffer.stage(objects, WriteKey::Slot(pool, slot))?;
                    buffer.stage(objects, WriteKey::Counts(pool))?;
                    objects.occupy(buffer, POOL + pool as u64, slot, ObjectOwner::Kernel)
                })
            };
            match broken {
                0 => {}
                1 => assert_eq!(changed(f, Pool::Process, ROOT.slot), Ok(ROOT)),
                2 => assert_eq!(changed(f, Pool::Thread, THREAD.slot), Ok(THREAD)),
                _ => {
                    let charged = f.table(|_, objects, buffer| {
                        buffer.stage(objects, WriteKey::Kernel)?;
                        let mut record = buffer.record(WriteKey::Kernel).expect("a record");
                        record.charge(QuotaItem::ChildProcesses, u64::MAX, AllocClass::Control)?;
                        buffer.set_record(WriteKey::Kernel, record)
                    });
                    assert_eq!(charged, Ok(()));
                }
            }
        });
        match made {
            Ok(_) => assert_eq!(fixture.write_back(FaultPoint::NONE), Ok(())),
            Err(_) => fixture.buffers.buffer.discard(),
        }
        fixture.root.capabilities.drop_counts();
        fixture.settled();
        let full = CreationError::Capability(CapabilityError::Object(ObjectError::WriteSetFull));
        let made = made.map_err(|error| if error == full { FULL } else { error });
        (made, fixture.state())
    };
    let rooms = (0..9).map(|room| (0, room));
    for (broken, room) in rooms.chain([(1, 64), (2, 64), (3, 64)]) {
        let new = ended(root::create, broken, room);
        let old = ended(root::old::create_old, broken, room);
        assert_eq!(new, old, "{broken} {room}");
        assert_eq!(new.0.is_ok(), room == 8, "{broken} {room}");
        if broken != 0 {
            let error = match broken {
                3 => ObjectError::QuotaExceeded,
                _ => ObjectError::InvalidState,
            };
            assert_eq!(new.0, Err(CreationError::Object(error)), "{broken}");
        }
    }
}
