//! Generations: a reference of a released slot of each kind of pool goes
//! stale, a slot released `n` times has generation `n + 1`, and a slot at
//! the largest generation retires when it is released and is never chosen
//! again.
//!
//! Feature: krepi.kernel.object-table
//!
//! The tests occupy and release slots without charges, as the vectors do,
//! and check after every step that the counts of each pool add up to its
//! capacity.

use super::kernel::number;
use super::*;

/// Occupies the lowest free slot of the pool in the class for the owner,
/// through `stage`, `occupy` and `commit`.
fn occupy(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    pool: Pool,
    class: AllocClass,
    owner: Owner,
) -> Result<ObjectRef, ObjectError> {
    let slot = table.choose(number(table, pool), class)?;
    set.stage(table, WriteKey::Slot(pool, slot))?;
    set.stage(table, WriteKey::Counts(pool))?;
    let object = table.occupy(set, number(table, pool), slot, owner)?;
    set.commit(table, audit, FaultPoint::NONE)?;
    Ok(object)
}

/// Releases the object of the reference through `stage`, `release` and
/// `commit`; on an error the buffer is discarded.
fn release(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    object: ObjectRef,
    pool: Pool,
    kind: ObjectKind,
) -> Result<(), ObjectError> {
    set.stage(table, WriteKey::Slot(pool, object.slot))?;
    set.stage(table, WriteKey::Counts(pool))?;
    let released = table.release(set, object, kind);
    super::kernel::finish(table, set, audit, released, FaultPoint::NONE)
}

/// A table of two slots in each carved pool.
fn pools() -> Capacities {
    caps([2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0])
}

/// After the release of an object of the pool, its old reference resolves
/// and releases as `StaleReference`, and neither changes a field of the
/// table or of the buffer.
fn stale_after_release(pool: Pool, kind: ObjectKind, owner: Owner) {
    let mut store = Store::of(&pools());
    let mut table = store.table(pools(), 1);
    let (mut set, mut audit) = (buffer(), audit());
    let object = occupy(
        &mut table,
        &mut set,
        &mut audit,
        pool,
        AllocClass::Ordinary,
        owner,
    );
    let object = object.expect("an occupation");
    assert!(conserved(&table));
    release(&mut table, &mut set, &mut audit, object, pool, kind).expect("a release");
    assert!(conserved(&table));
    let before = snapshot(&table);
    assert_eq!(
        table.resolve(object, kind),
        Err(ObjectError::StaleReference)
    );
    set.stage(&mut table, WriteKey::Slot(pool, object.slot))
        .unwrap();
    set.stage(&mut table, WriteKey::Counts(pool)).unwrap();
    let staged = contents(&set);
    assert_eq!(
        table.release(&mut set, object, kind),
        Err(ObjectError::StaleReference)
    );
    assert_eq!(contents(&set), staged);
    set.discard();
    assert_eq!(snapshot(&table), before);
    let next = ObjectRef {
        generation: object.generation + 1,
        ..object
    };
    assert_eq!(table.resolve(next, kind), Err(ObjectError::StaleReference));
}

#[test]
fn a_released_process_is_stale() {
    stale_after_release(Pool::Process, ObjectKind::Process, Owner::Kernel);
}

#[test]
fn a_released_thread_is_stale() {
    stale_after_release(Pool::Thread, ObjectKind::Thread, Owner::Kernel);
}

#[test]
fn a_released_endpoint_is_stale() {
    let owner = Owner::Process(reference(1, 0, 1));
    stale_after_release(Pool::Endpoint, ObjectKind::Endpoint, owner);
}

#[test]
fn a_released_notification_is_stale() {
    let owner = Owner::Process(reference(1, 0, 1));
    stale_after_release(Pool::Notification, ObjectKind::Notification, owner);
}

/// A device grant, owned by the root. The device directory is never
/// released, and a reply and a VM region have no pool, so the three have no
/// such test: their release is `InvalidState` and `WrongPool`.
#[test]
fn a_released_device_grant_is_stale() {
    let root = Owner::Process(reference(1, 0, 1));
    stale_after_release(Pool::DeviceGrant, ObjectKind::DeviceGrant, root);
    let mut store = Store::of(&pools());
    let mut table = store.table(pools(), 1);
    let (mut set, mut audit) = (buffer(), audit());
    let directory = reference(5, 0, 1);
    let result = release(
        &mut table,
        &mut set,
        &mut audit,
        directory,
        Pool::DeviceDirectory,
        ObjectKind::DeviceDirectory,
    );
    assert_eq!(result, Err(ObjectError::InvalidState));
    for kind in [ObjectKind::Reply, ObjectKind::VmRegion] {
        assert_eq!(
            table.resolve(reference(1, 0, 1), kind),
            Err(ObjectError::WrongPool)
        );
        set.stage(&mut table, WriteKey::Slot(Pool::Process, 0))
            .unwrap();
        set.stage(&mut table, WriteKey::Counts(Pool::Process))
            .unwrap();
        assert_eq!(
            table.release(&mut set, reference(1, 0, 1), kind),
            Err(ObjectError::WrongPool)
        );
        set.discard();
    }
}

#[test]
fn a_slot_released_n_times_has_generation_n_plus_one() {
    let mut store = Store::of(&pools());
    let mut table = store.table(pools(), 1);
    let (mut set, mut audit) = (buffer(), audit());
    for n in 1..=5u64 {
        let pool = Pool::Endpoint;
        let owner = Owner::Kernel;
        let object = occupy(
            &mut table,
            &mut set,
            &mut audit,
            pool,
            AllocClass::Ordinary,
            owner,
        );
        let object = object.unwrap();
        assert_eq!((object.slot, object.generation), (0, n));
        let kind = ObjectKind::Endpoint;
        release(&mut table, &mut set, &mut audit, object, pool, kind).unwrap();
        assert_eq!(table.endpoints[0].generation, n + 1);
        assert!(conserved(&table));
    }
    let index = pool_index(Pool::Endpoint);
    assert_eq!(
        audit.pools[index],
        AuditCounts {
            occupied: 5,
            released: 5
        }
    );
}

/// The generation-limit reading: the generation keeps its 64 bits in every
/// build, and a test sets the slots to the largest generation, so that each
/// release retires its slot.
#[test]
fn slots_at_the_largest_generation_retire() {
    let capacities = caps(fields(&[("processes", 2), ("threads", 3)]));
    let mut store = Store::of(&capacities);
    let mut table = store.table(capacities, 1);
    for slot in table.processes.iter_mut() {
        slot.generation = u64::MAX;
    }
    for slot in table.threads.iter_mut() {
        slot.generation = u64::MAX;
    }
    let (mut set, mut audit) = (buffer(), audit());
    let mut retired = Vec::new();
    for round in 0..2u32 {
        let mut pair = [None, None];
        for (index, pool) in [Pool::Process, Pool::Thread].into_iter().enumerate() {
            let class = AllocClass::Ordinary;
            let object = occupy(&mut table, &mut set, &mut audit, pool, class, Owner::Kernel);
            let object = object.unwrap();
            assert_eq!((object.slot, object.generation), (round, u64::MAX));
            pair[index] = Some(object);
            assert!(conserved(&table));
        }
        let process = pair[0].unwrap();
        let thread = pair[1].unwrap();
        for (object, pool, kind) in [
            (process, Pool::Process, ObjectKind::Process),
            (thread, Pool::Thread, ObjectKind::Thread),
        ] {
            release(&mut table, &mut set, &mut audit, object, pool, kind).unwrap();
            assert!(conserved(&table));
            retired.push((object, kind));
        }
        assert_eq!(table.processes[round as usize].state, SlotState::Retired);
        assert_eq!(table.processes[round as usize].generation, u64::MAX);
        assert_eq!(table.threads[round as usize].state, SlotState::Retired);
    }
    assert_eq!(retired.len(), 4);
    for (object, kind) in retired {
        assert_eq!(
            table.resolve(object, kind),
            Err(ObjectError::StaleReference)
        );
        let wrapped = ObjectRef {
            generation: 0,
            ..object
        };
        assert_eq!(
            table.resolve(wrapped, kind),
            Err(ObjectError::StaleReference)
        );
    }
    let process = number(&table, Pool::Process);
    for class in [AllocClass::Ordinary, AllocClass::Control] {
        assert_eq!(
            table.choose(process, class),
            Err(ObjectError::PoolExhausted)
        );
    }
    let thread = table.choose(number(&table, Pool::Thread), AllocClass::Ordinary);
    assert_eq!(thread, Ok(2));
    let retired = |retired| Counts {
        free: 0,
        allocated: 0,
        retired,
    };
    assert_eq!(table.counts(Pool::Process), retired(2));
    assert_eq!(
        table.counts(Pool::Thread),
        Counts {
            free: 1,
            ..retired(2)
        }
    );
    for pool in [Pool::Process, Pool::Thread] {
        let index = pool_index(pool);
        assert_eq!(
            audit.pools[index],
            AuditCounts {
                occupied: 2,
                released: 2
            }
        );
    }
}
