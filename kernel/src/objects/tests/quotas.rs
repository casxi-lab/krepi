//! Quotas: a creation at the limit of each counted kind of object, the
//! rules of each quota entry, the records of the kernel domain and of the
//! root, the shared capacity that only control allocations take, and
//! Conservation over a tree of processes against an independent model.
//!
//! Feature: krepi.kernel.object-table

use super::kernel::{
    Pair, SPLIT, Simple, boot_root, count, create, finish, number, reap, record_of, release_object,
    share, spawn, split_item,
};
use super::*;

/// Limits of 0.
const NONE: Limits = Limits {
    child_processes: 0,
    endpoints: 0,
    notifications: 0,
    committed_pages: 0,
    loaded_pages: 0,
};

/// A record whose seven items hold the limit, ordinary and control usage of
/// `items`.
fn quota(items: [(u64, u64, u64); ITEMS]) -> QuotaRecord {
    QuotaRecord {
        items: items.map(|(limit, ordinary, control)| ItemQuota {
            limit,
            ordinary,
            control,
        }),
    }
}

/// Runs a prepared composed entry to its commit.
fn run<T>(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    prepare: impl FnOnce(&mut ObjectTable<'_>, &mut WriteSet) -> Result<T, ObjectError>,
) -> Result<T, ObjectError> {
    let prepared = prepare(table, set);
    finish(table, set, audit, prepared, FaultPoint::NONE)
}

/// A creation beyond the limit of a counted item is `QuotaExceeded` at the
/// check of its caller's record and at the charge of the copy, and changes
/// no field of the table, of the two records or of the buffer.
fn refused_at_the_limit(kind: Option<Simple>) {
    let capacities = caps([4, 4, 4, 4, 1, 16, 1, 0, 0, 0, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let root = run(&mut table, &mut set, &mut audit, |t, s| {
        boot_root(t, s, (0, 0), 0, 0)
    })
    .unwrap();
    let shares = Limits {
        child_processes: 1,
        endpoints: 1,
        notifications: 1,
        ..NONE
    };
    let child = run(&mut table, &mut set, &mut audit, |t, s| {
        spawn(t, s, root.process, shares, 0, 0)
    })
    .unwrap();
    let caller = child.process;
    let item = match kind {
        Some(kind) => {
            let object = run(&mut table, &mut set, &mut audit, |t, s| {
                create(t, s, caller, kind, AllocClass::Ordinary)
            })
            .unwrap();
            assert_eq!(
                table.resolve(object, kind.kind()).unwrap().state,
                SlotState::Allocated(ObjectOwner::Process(caller))
            );
            kind.item()
        }
        None => {
            run(&mut table, &mut set, &mut audit, |t, s| {
                spawn(t, s, caller, NONE, 0, 0)
            })
            .unwrap();
            QuotaItem::ChildProcesses
        }
    };
    let own = record_of(&table, ObjectOwner::Process(caller)).usage(item);
    assert_eq!((own.limit, own.ordinary), (1, 1));
    let parent = record_of(&table, ObjectOwner::Process(root.process)).usage(item);
    assert_eq!(parent.ordinary, if kind.is_some() { 0 } else { 1 });
    let before = (snapshot(&table), contents(&set), audit);
    let result = match kind {
        Some(kind) => create(&mut table, &mut set, caller, kind, AllocClass::Ordinary).err(),
        None => spawn(&mut table, &mut set, caller, NONE, 0, 0).err(),
    };
    assert_eq!(result, Some(ObjectError::QuotaExceeded));
    assert_eq!((snapshot(&table), contents(&set), audit), before);
    let own = record_of(&table, ObjectOwner::Process(caller));
    assert_eq!(own.check(item, 1), Err(ObjectError::QuotaExceeded));
    set.stage(&table, WriteKey::Slot(Pool::Process, caller.slot))
        .unwrap();
    let staged = contents(&set);
    let charged = super::kernel::with_record(&mut set, staged.0[0], |record| {
        record.charge(item, 1, AllocClass::Ordinary)
    });
    assert_eq!(charged, Err(ObjectError::QuotaExceeded));
    assert_eq!(contents(&set), staged);
    set.discard();
    assert_eq!(snapshot(&table), before.0);
}

#[test]
fn a_child_process_beyond_the_limit_is_refused() {
    refused_at_the_limit(None);
}

#[test]
fn an_endpoint_beyond_the_limit_is_refused() {
    refused_at_the_limit(Some(Simple::Endpoint));
}

/// Device grants and the device directory are counted by no item, and
/// replies and VM regions are not created here, so the three counted kinds
/// are child processes, endpoints and notifications.
#[test]
fn a_notification_beyond_the_limit_is_refused() {
    refused_at_the_limit(Some(Simple::Notification));
}

#[test]
fn the_quota_entries_keep_their_rules() {
    let mut record = quota([(5, 3, 0); ITEMS]);
    assert_eq!(record.check(QuotaItem::Endpoints, 2), Ok(()));
    assert_eq!(
        record.check(QuotaItem::Endpoints, 3),
        Err(ObjectError::QuotaExceeded)
    );
    assert_eq!(
        record.check(QuotaItem::Endpoints, u64::MAX),
        Err(ObjectError::QuotaExceeded)
    );
    let over = quota([(2, 3, 0); ITEMS]);
    assert_eq!(
        over.check(QuotaItem::Endpoints, 0),
        Err(ObjectError::QuotaExceeded)
    );
    record
        .charge(QuotaItem::Endpoints, 2, AllocClass::Ordinary)
        .unwrap();
    assert_eq!(
        record.usage(QuotaItem::Endpoints),
        ItemQuota {
            limit: 5,
            ordinary: 5,
            control: 0
        }
    );
    record
        .charge(QuotaItem::Endpoints, 9, AllocClass::Control)
        .unwrap();
    assert_eq!(record.usage(QuotaItem::Endpoints).control, 9);
    let full = quota([(0, 0, u64::MAX); ITEMS]);
    let mut copy = full;
    let control = copy.charge(QuotaItem::LoadedPages, 1, AllocClass::Control);
    assert_eq!(control, Err(ObjectError::QuotaExceeded));
    assert_eq!(copy, full);
    record
        .credit(QuotaItem::Endpoints, 9, AllocClass::Control)
        .unwrap();
    let before = record;
    let credit = record.credit(QuotaItem::Endpoints, 6, AllocClass::Ordinary);
    assert_eq!(credit, Err(ObjectError::InvalidState));
    let credit = record.credit(QuotaItem::Endpoints, 1, AllocClass::Control);
    assert_eq!(credit, Err(ObjectError::InvalidState));
    assert_eq!(record, before);
    record
        .credit(QuotaItem::Endpoints, 5, AllocClass::Ordinary)
        .unwrap();
    assert_eq!(
        record.usage(QuotaItem::Endpoints),
        ItemQuota {
            limit: 5,
            ordinary: 0,
            control: 0
        }
    );
}

#[test]
fn split_and_merge_move_limits_between_two_records() {
    let mut parent = quota([(10, 4, 1); ITEMS]);
    let mut child = quota([(0, 0, 0); ITEMS]);
    for item in SPLIT {
        parent.split(&mut child, item, 6).unwrap();
        let own = parent.usage(split_item(item));
        assert_eq!(
            own,
            ItemQuota {
                limit: 4,
                ordinary: 4,
                control: 1
            }
        );
        assert_eq!(child.usage(split_item(item)).limit, 6);
    }
    let (p, c) = (parent, child);
    assert_eq!(
        parent.split(&mut child, SplitItem::Endpoints, 1),
        Err(ObjectError::QuotaExceeded)
    );
    assert_eq!((parent, child), (p, c));
    let mut wide = quota([(u64::MAX, 0, 0); ITEMS]);
    let mut top = quota([(1, 0, 0); ITEMS]);
    assert_eq!(
        top.split(&mut wide, SplitItem::LoadedPages, 1),
        Err(ObjectError::QuotaExceeded)
    );
    let mut used = child;
    used.charge(QuotaItem::CommittedPages, 1, AllocClass::Ordinary)
        .unwrap();
    let u = used;
    assert_eq!(parent.merge(&mut used), Err(ObjectError::InvalidState));
    let mut controlled = child;
    controlled
        .charge(QuotaItem::ChildProcesses, 1, AllocClass::Control)
        .unwrap();
    assert_eq!(
        parent.merge(&mut controlled),
        Err(ObjectError::InvalidState)
    );
    assert_eq!((parent, used), (p, u));
    let mut fullest = quota([(u64::MAX, 0, 0); ITEMS]);
    let mut small = child;
    assert_eq!(fullest.merge(&mut small), Err(ObjectError::InvalidState));
    assert_eq!(small, child);
    child
        .charge(QuotaItem::CapabilitySlots, 3, AllocClass::Control)
        .unwrap();
    parent.merge(&mut child).unwrap();
    for item in SPLIT {
        assert_eq!(parent.usage(split_item(item)).limit, 10);
        assert_eq!(child.usage(split_item(item)).limit, 0);
    }
    assert_eq!(child.usage(QuotaItem::CapabilitySlots).control, 3);
}

#[test]
fn start_root_writes_only_clear_records() {
    let limits = Limits {
        child_processes: 1,
        endpoints: 2,
        notifications: 3,
        committed_pages: 4,
        loaded_pages: 5,
    };
    let capacities = caps([1, 1, 1, 1, 1, 16, 1, 0, 0, 0, 0, 0]);
    let mut store = Store::of(&capacities);
    let table = store.table(capacities, 1);
    let mut set = buffer();
    set.stage(&table, WriteKey::Slot(Pool::Process, 0)).unwrap();
    set.stage(&table, WriteKey::Counts(Pool::Process)).unwrap();
    table.occupy(&mut set, 1, 0, ObjectOwner::Kernel).unwrap();
    let mut fresh = match set.copies[0] {
        WriteCopy::Slot(slot) => slot.record,
        _ => panic!("the copy of the process slot"),
    };
    fresh.start_root(limits).unwrap();
    for item in SPLIT {
        let usage = fresh.usage(split_item(item));
        assert_eq!(
            usage,
            ItemQuota {
                limit: share(&limits, item),
                ordinary: 0,
                control: 0
            }
        );
    }
    assert_eq!(fresh.usage(QuotaItem::CapabilitySlots).limit, 16);
    assert_eq!(
        fresh.usage(QuotaItem::PageTables),
        ItemQuota {
            limit: 32,
            ordinary: 32,
            control: 0
        }
    );
    for (limit, ordinary, control) in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] {
        for item in SPLIT {
            let mut record = NO_USAGE;
            record.items[item_index(split_item(item))] = ItemQuota {
                limit,
                ordinary,
                control,
            };
            let before = record;
            assert_eq!(record.start_root(limits), Err(ObjectError::InvalidState));
            assert_eq!(record, before);
        }
    }
}

#[test]
fn the_kernel_record_holds_only_the_root_pair() {
    for (fields, expected) in [
        ([4, 6, 5, 3, 1, 8, 1, 0, 0, 0, 0, 0], (4, 5, 3)),
        ([4, 6, 5, 3, 1, 8, 1, 4, 6, 5, 3, 0], (0, 0, 0)),
        ([4, 5, 5, 3, 1, 8, 1, 1, 3, 2, 1, 0], (2, 3, 2)),
    ] {
        let capacities = caps(fields);
        let mut store = Store::of(&capacities);
        let mut table = store.table(capacities, 1);
        assert_eq!(table.kernel, NO_USAGE);
        let (mut set, mut audit) = (buffer(), audit());
        let root = run(&mut table, &mut set, &mut audit, |t, s| {
            boot_root(t, s, (7, 9), 2, 3)
        })
        .unwrap();
        let mut kernel = NO_USAGE;
        kernel.items[ITEM_CHILD_PROCESSES].control = 1;
        assert_eq!(table.kernel, kernel);
        let own = record_of(&table, ObjectOwner::Process(root.process));
        let limits = [expected.0, expected.1, expected.2, 7, 9];
        for (index, item) in SPLIT.into_iter().enumerate() {
            assert_eq!(own.usage(split_item(item)).limit, limits[index]);
        }
        assert_eq!(own.usage(QuotaItem::LoadedPages).ordinary, 2);
        assert_eq!(
            own.usage(QuotaItem::CapabilitySlots),
            ItemQuota {
                limit: 8,
                ordinary: 3,
                control: 0
            }
        );
        let credited = run(&mut table, &mut set, &mut audit, |t, s| {
            count(t, s, root.process, QuotaItem::LoadedPages, 2, false)
        });
        credited.unwrap();
        let before = snapshot(&table);
        let result = run(&mut table, &mut set, &mut audit, |t, s| {
            reap(t, s, root, AllocClass::Control)
        });
        assert_eq!(result, Err(ObjectError::InvalidState));
        assert_eq!(snapshot(&table), before);
    }
}

#[test]
fn ordinary_creations_meet_pool_exhausted_only_after_control_allocations() {
    let capacities = caps([3, 3, 2, 1, 1, 8, 1, 1, 1, 1, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let root = run(&mut table, &mut set, &mut audit, |t, s| {
        boot_root(t, s, (0, 0), 0, 0)
    })
    .unwrap();
    assert_eq!((root.process.slot, root.thread.slot), (2, 2));
    let endpoints = number(&table, Pool::Endpoint);
    let control = AllocClass::Control;
    let tail = run(&mut table, &mut set, &mut audit, |t, s| {
        create(t, s, root.process, Simple::Endpoint, control)
    });
    assert_eq!(tail.unwrap().slot, 1);
    assert_eq!(table.choose(endpoints, AllocClass::Ordinary), Ok(0));
    let beyond = run(&mut table, &mut set, &mut audit, |t, s| {
        create(t, s, root.process, Simple::Endpoint, control)
    });
    assert_eq!(beyond.unwrap().slot, 0);
    let own = record_of(&table, ObjectOwner::Process(root.process));
    assert_eq!(own.check(QuotaItem::Endpoints, 1), Ok(()));
    let before = snapshot(&table);
    let ordinary = run(&mut table, &mut set, &mut audit, |t, s| {
        create(t, s, root.process, Simple::Endpoint, AllocClass::Ordinary)
    });
    assert_eq!(ordinary, Err(ObjectError::PoolExhausted));
    assert_eq!(snapshot(&table), before);

    let capacities = caps([2, 2, 1, 1, 1, 8, 1, 0, 0, 0, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let root = run(&mut table, &mut set, &mut audit, |t, s| {
        boot_root(t, s, (0, 0), 0, 0)
    })
    .unwrap();
    assert_eq!((root.process.slot, root.thread.slot), (0, 0));
    let own = record_of(&table, ObjectOwner::Process(root.process));
    assert_eq!(own.usage(QuotaItem::ChildProcesses).limit, 2);
    run(&mut table, &mut set, &mut audit, |t, s| {
        spawn(t, s, root.process, NONE, 0, 0)
    })
    .unwrap();
    let own = record_of(&table, ObjectOwner::Process(root.process));
    assert_eq!(own.check(QuotaItem::ChildProcesses, 1), Ok(()));
    let last = run(&mut table, &mut set, &mut audit, |t, s| {
        spawn(t, s, root.process, NONE, 0, 0)
    });
    assert_eq!(last, Err(ObjectError::PoolExhausted));
}

/// The independent model of Conservation: for each live calling domain,
/// its owner and the objects, capability entries and pages that it holds,
/// as the test drives them.
#[derive(Clone, Copy, Debug)]
struct Domain {
    /// The process and its thread.
    pair: Pair,
    /// The owner of the process.
    owner: ObjectOwner,
    /// The capability entries filled in its table.
    entries: u64,
    /// The committed VM pages.
    committed: u64,
    /// The private pages of its loaded images.
    loaded: u64,
}

/// A generator of the steps of the property test: a linear congruential
/// sequence of a fixed seed, so that each run makes the same steps.
struct Steps(u64);

impl Steps {
    /// The next value below `bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % bound as u64) as usize
    }
}

/// Both statements of Conservation and the sum of the split limits, checked
/// on the table against the model.
fn check_conservation(table: &ObjectTable<'_>, model: &[Domain], start: Limits) {
    let mut domains = std::vec![ObjectOwner::Kernel];
    domains.extend(model.iter().map(|d| ObjectOwner::Process(d.pair.process)));
    for owner in &domains {
        let record = record_of(table, *owner);
        let owned = |slots: &[ObjectSlot]| {
            let held = slots
                .iter()
                .filter(|slot| slot.state == SlotState::Allocated(*owner));
            held.count() as u64
        };
        let processes = table.processes.iter();
        let children = processes.filter(|slot| slot.state == SlotState::Allocated(*owner));
        let usage = |item| {
            let quota = record.usage(item);
            quota.ordinary + quota.control
        };
        assert_eq!(usage(QuotaItem::ChildProcesses), children.count() as u64);
        assert_eq!(usage(QuotaItem::Endpoints), owned(table.endpoints));
        assert_eq!(usage(QuotaItem::Notifications), owned(table.notifications));
        let domain = model
            .iter()
            .find(|d| ObjectOwner::Process(d.pair.process) == *owner);
        let held = domain.map_or((0, 0, 0, 0), |d| {
            (d.entries, d.committed, d.loaded, TABLE_POOL)
        });
        assert_eq!(usage(QuotaItem::CapabilitySlots), held.0);
        assert_eq!(usage(QuotaItem::CommittedPages), held.1);
        assert_eq!(usage(QuotaItem::LoadedPages), held.2);
        assert_eq!(usage(QuotaItem::PageTables), held.3);
    }
    let total = |item| -> u64 {
        let quota = |owner: &ObjectOwner| record_of(table, *owner).usage(item);
        domains
            .iter()
            .map(|owner| quota(owner).ordinary + quota(owner).control)
            .sum()
    };
    let allocated = |pool| table.counts(pool).allocated;
    assert_eq!(total(QuotaItem::ChildProcesses), allocated(Pool::Process));
    assert_eq!(total(QuotaItem::Endpoints), allocated(Pool::Endpoint));
    assert_eq!(
        total(QuotaItem::Notifications),
        allocated(Pool::Notification)
    );
    assert_eq!(
        total(QuotaItem::CapabilitySlots),
        model.iter().map(|d| d.entries).sum()
    );
    assert_eq!(
        total(QuotaItem::CommittedPages),
        model.iter().map(|d| d.committed).sum()
    );
    assert_eq!(
        total(QuotaItem::LoadedPages),
        model.iter().map(|d| d.loaded).sum()
    );
    assert_eq!(
        total(QuotaItem::PageTables),
        TABLE_POOL * allocated(Pool::Process)
    );
    for item in SPLIT {
        let limits: u64 = domains
            .iter()
            .map(|o| record_of(table, *o).usage(split_item(item)).limit)
            .sum();
        assert_eq!(limits, share(&start, item), "{item:?}");
    }
    assert!(conserved(table));
}

/// The objects that a domain owns: the endpoints and notifications of its
/// pools whose owner it is.
fn objects_of(table: &ObjectTable<'_>, process: ObjectRef) -> Vec<(ObjectRef, Simple)> {
    let mut objects = Vec::new();
    for (slots, kind) in [
        (&*table.endpoints, Simple::Endpoint),
        (&*table.notifications, Simple::Notification),
    ] {
        for (index, slot) in slots.iter().enumerate() {
            if slot.state == SlotState::Allocated(ObjectOwner::Process(process)) {
                let pool = number(table, kind.pool());
                objects.push((reference(pool, index as u32, slot.generation), kind));
            }
        }
    }
    objects
}

/// Destroys the domain at `index` of the model with its children first: its
/// pages and capability entries credited, its objects released, then its
/// reap, which merges its limits into its owner's.
fn destroy(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    model: &mut Vec<Domain>,
    index: usize,
    start: Limits,
) {
    let process = model[index].pair.process;
    while let Some(child) = model
        .iter()
        .position(|d| d.owner == ObjectOwner::Process(process))
    {
        destroy(table, set, audit, model, child, start);
    }
    let index = model
        .iter()
        .position(|d| d.pair.process == process)
        .unwrap();
    let domain = model[index];
    for (object, kind) in objects_of(table, process) {
        run(table, set, audit, |t, s| {
            release_object(t, s, object, kind, AllocClass::Ordinary, Some(process))
        })
        .unwrap();
        model[index].entries -= 1;
        check_conservation(table, model, start);
    }
    for (item, n) in [
        (QuotaItem::CapabilitySlots, model[index].entries),
        (QuotaItem::CommittedPages, domain.committed),
        (QuotaItem::LoadedPages, domain.loaded),
    ] {
        run(table, set, audit, |t, s| {
            count(t, s, process, item, n, false)
        })
        .unwrap();
    }
    model[index].entries = 0;
    model[index].committed = 0;
    model[index].loaded = 0;
    check_conservation(table, model, start);
    run(table, set, audit, |t, s| {
        reap(t, s, domain.pair, AllocClass::Ordinary)
    })
    .unwrap();
    model.remove(index);
    if let ObjectOwner::Process(owner) = domain.owner {
        let parent = model.iter_mut().find(|d| d.pair.process == owner).unwrap();
        parent.entries -= 2;
        let credited = run(table, set, audit, |t, s| {
            count(t, s, owner, QuotaItem::CapabilitySlots, 2, false)
        });
        credited.unwrap();
    }
    check_conservation(table, model, start);
}

/// Conservation over a tree of processes: creations with shares, objects,
/// pages, charges and credits, releases and the destruction of parents with
/// their children, checked after every write-back against the model.
#[test]
fn conservation_holds_over_a_tree_of_processes() {
    let capacities = caps([16, 20, 24, 24, 1, 64, 1, 1, 1, 0, 0, 0]);
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    let (mut set, mut audit) = (buffer(), audit());
    let start = capacities.root_limits(1_000, 500);
    check_conservation(&table, &[], NONE);
    let root = run(&mut table, &mut set, &mut audit, |t, s| {
        boot_root(t, s, (1_000, 500), 7, 4)
    })
    .unwrap();
    let mut model = std::vec![Domain {
        pair: root,
        owner: ObjectOwner::Kernel,
        entries: 4,
        committed: 0,
        loaded: 7,
    }];
    check_conservation(&table, &model, start);
    let mut steps = Steps(0x6f62_6a65_6374);
    let mut successes = [0u32; 6];
    for _ in 0..600 {
        let at = steps.below(model.len());
        let process = model[at].pair.process;
        let choice = steps.below(6);
        let done = match choice {
            0 => {
                let shares = Limits {
                    child_processes: steps.below(3) as u64,
                    endpoints: steps.below(3) as u64,
                    notifications: steps.below(3) as u64,
                    committed_pages: steps.below(40) as u64,
                    loaded_pages: steps.below(20) as u64,
                };
                let (pages, entries) = (steps.below(3) as u64, steps.below(3) as u64);
                let made = run(&mut table, &mut set, &mut audit, |t, s| {
                    spawn(t, s, process, shares, pages, entries)
                });
                made.map(|pair| {
                    model[at].entries += 2;
                    model.push(Domain {
                        pair,
                        owner: ObjectOwner::Process(process),
                        entries,
                        committed: 0,
                        loaded: pages,
                    });
                })
            }
            1 | 2 => {
                let kind = if choice == 1 {
                    Simple::Endpoint
                } else {
                    Simple::Notification
                };
                let made = run(&mut table, &mut set, &mut audit, |t, s| {
                    create(t, s, process, kind, AllocClass::Ordinary)
                });
                made.map(|_| model[at].entries += 1)
            }
            3 => match objects_of(&table, process).first() {
                Some(&(object, kind)) => run(&mut table, &mut set, &mut audit, |t, s| {
                    release_object(t, s, object, kind, AllocClass::Ordinary, Some(process))
                })
                .map(|()| model[at].entries -= 1),
                None => Err(ObjectError::InvalidState),
            },
            4 => {
                let charge = steps.below(2) == 0;
                let n = steps.below(8) as u64;
                let made = run(&mut table, &mut set, &mut audit, |t, s| {
                    count(t, s, process, QuotaItem::CommittedPages, n, charge)
                });
                made.map(|()| {
                    if charge {
                        model[at].committed += n
                    } else {
                        model[at].committed -= n
                    }
                })
            }
            _ => {
                if at == 0 {
                    Err(ObjectError::InvalidState)
                } else {
                    destroy(&mut table, &mut set, &mut audit, &mut model, at, start);
                    Ok(())
                }
            }
        };
        if done.is_ok() {
            successes[choice] += 1;
        }
        check_conservation(&table, &model, start);
    }
    assert!(successes.iter().all(|n| *n > 0), "{successes:?}");
    while model.len() > 1 {
        destroy(&mut table, &mut set, &mut audit, &mut model, 1, start);
    }
    let own = record_of(&table, ObjectOwner::Process(root.process));
    for item in SPLIT {
        assert_eq!(own.usage(split_item(item)).limit, share(&start, item));
    }
    assert_eq!(table.counts(Pool::Process).allocated, 1);
    assert_eq!(table.counts(Pool::Thread).allocated, 1);
}
