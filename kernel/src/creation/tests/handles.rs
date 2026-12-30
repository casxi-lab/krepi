//! A table of the root with a handle for each error of a lookup, which the tests
//! of the operations share, and the calls of the operations by plain numbers.
//!
//! Feature: krepi.kernel.creation

use super::*;
use crate::capabilities::RevokeResult;
use CapabilityError as C;
use CreationError as E;

/// The capability slots of the table, so that `SLOTS` is the lowest one beyond
/// it.
pub(super) const SLOTS: u64 = 40;

/// The handle of the first capability of the slot.
pub(super) const fn at(slot: u64) -> u64 {
    1 << 16 | slot
}

/// The handles of the root: to itself and to its thread, with every right, and
/// to its child P and the thread S of P.
pub(super) const OWN: u64 = at(0);
pub(super) const OWN_THREAD: u64 = at(1);
pub(super) const OTHER: u64 = at(2);
pub(super) const OTHER_THREAD: u64 = at(3);

/// Two slots that hold no capability, and one that has retired.
pub(super) const FREE: u64 = 4;
pub(super) const FREE_TOO: u64 = 5;
pub(super) const RETIRED: u64 = 6;

/// The handles that no lookup resolves: one beyond the table, one of an empty
/// slot, one of the capability before that of its slot, and two whose object is
/// gone.
pub(super) const BEYOND: u64 = at(SLOTS);
pub(super) const EMPTY: u64 = at(FREE);
pub(super) const STALE: u64 = at(7);
pub(super) const GONE: u64 = at(8);
pub(super) const GONE_THREAD: u64 = at(9);

/// The handles of the root to itself with every right but CREATE, and to its
/// thread with every right but CONTROL.
pub(super) const WEAK: u64 = at(10);
pub(super) const WEAK_THREAD: u64 = at(11);

/// The handles with every right whose object state refuses them: marked for
/// revocation, to the root, to its thread and to P, and the source of a pending
/// move, to the root and to its thread.
pub(super) const MARKED: u64 = at(12);
pub(super) const MARKED_THREAD: u64 = at(13);
pub(super) const MARKED_OTHER: u64 = at(14);
pub(super) const MOVING: u64 = at(15);
pub(super) const MOVING_THREAD: u64 = at(16);

/// The generation at which a capability slot retires.
const LAST: u64 = (1 << 48) - 1;

impl Fixture {
    /// The state after the boot of the root and the creation of P, with the table
    /// above and the handle at the end of the longest path.
    pub(super) fn furnished() -> (Fixture, u64) {
        let mut fixture = Fixture::completed(SLOTS as u32);
        let (child, _) = fixture.child();
        fixture.last_generation(RETIRED);
        fixture.derive(OWN_THREAD, 1, RETIRED);
        fixture.close(LAST << 16 | RETIRED).expect("a capability");
        fixture.derive(OWN_THREAD, 1, 7);
        fixture.close(STALE).expect("a capability");
        fixture.derive(OWN_THREAD, 1, 7);
        for (handle, pool, kind, rights) in [
            (GONE, Pool::Process, ObjectKind::Process, 31),
            (GONE_THREAD, Pool::Thread, ObjectKind::Thread, 15),
        ] {
            let object = fixture.object(pool, ObjectOwner::Kernel);
            let slot = handle & 0xffff;
            let made = fixture.table(|tables, objects, buffer| {
                tables.install(objects, buffer, ROOT, slot, kind, object, rights, 0)
            });
            assert_eq!(made, Ok(Handle(handle)));
            let released = fixture.table(|_, objects, buffer| {
                buffer.stage(objects, WriteKey::Slot(pool, object.slot))?;
                buffer.stage(objects, WriteKey::Counts(pool))?;
                objects.release(buffer, object, kind)
            });
            assert_eq!(released, Ok(()));
        }
        fixture.derive(OWN, 15, 10);
        fixture.derive(OWN_THREAD, 1 | 4 | 8, 11);
        for (source, rights, slot) in [(OWN, 31, 12), (OWN_THREAD, 15, 13), (OTHER, 31, 14)] {
            fixture.derive(source, rights, slot);
            // With a descendant, the first call of a revocation sets the mark alone.
            fixture.derive(at(slot), 1, slot + 5);
            let revoked = fixture.table(|tables, objects, buffer| {
                tables.revoke(objects, buffer, ROOT, Handle(at(slot)))
            });
            assert_eq!(revoked, Ok(RevokeResult::Again));
        }
        for (source, rights, slot) in [(OWN, 31, 15), (OWN_THREAD, 15, 16)] {
            fixture.derive(source, rights, slot);
            let reserved = fixture.table(|tables, objects, buffer| {
                let (source, mode) = (Handle(at(slot)), TransferMode::Move);
                tables.reserve(objects, buffer, ROOT, source, rights, mode, child, slot)
            });
            reserved.expect("a reservation");
        }
        let (mut deepest, mut rest) = (OWN_THREAD, 20);
        while let Ok(handle) = fixture.try_derive(deepest, 15, rest) {
            (deepest, rest) = (handle.0, rest + 1);
        }
        assert!(rest < SLOTS);
        (fixture, deepest)
    }

    /// Gives an empty slot of the table of the root the last generation.
    fn last_generation(&mut self, slot: u64) {
        let (process, slot) = (ROOT.slot, slot as u32);
        let written = self.table(|_, objects, buffer| {
            buffer.stage(objects, WriteKey::Entry(process, slot))?;
            let mut entry = buffer.entry(process, slot).expect("an entry");
            // The generation, and the epoch, that of the process.
            entry.words[1..3].copy_from_slice(&[LAST, ROOT.generation]);
            buffer.set_entry(process, slot, entry)
        });
        written.expect("an entry");
    }

    /// Derives a capability with the rights into the slot of the table of the
    /// root.
    pub(super) fn try_derive(
        &mut self,
        source: u64,
        rights: u64,
        slot: u64,
    ) -> Result<Handle, CapabilityError> {
        self.table(|tables, objects, buffer| {
            tables.derive(objects, buffer, ROOT, Handle(source), rights, slot, 0)
        })
    }

    /// The same for a derivation that passes.
    pub(super) fn derive(&mut self, source: u64, rights: u64, slot: u64) {
        let made = self.try_derive(source, rights, slot);
        made.expect("a derivation");
    }

    /// Closes a capability of the caller.
    pub(super) fn close(&mut self, handle: u64) -> Result<(), CapabilityError> {
        let caller = self.caller;
        self.table(|tables, objects, buffer| tables.close(objects, buffer, caller, Handle(handle)))
    }

    /// Occupies every free slot of the pool for the kernel domain.
    pub(super) fn exhaust(&mut self, pool: Pool) {
        for _ in 0..self.root.objects.counts(pool).free {
            self.object(pool, ObjectOwner::Kernel);
        }
    }

    /// Calls `create_endpoint`, or `create_notification` for the pool of
    /// notifications, which takes no `thread`, and leaves the write set open.
    pub(super) fn makes(
        &mut self,
        pool: Pool,
        [create, thread, slot]: [u64; 3],
    ) -> Result<Handle, CreationError> {
        let (root, caller) = (&mut self.root, self.caller);
        let buffer = &mut self.buffers.buffer;
        let (create, thread) = (Handle(create), Handle(thread));
        match pool {
            Pool::Endpoint => {
                create_endpoint(root, self.copies, buffer, caller, create, thread, slot)
            }
            _ => create_notification(root, buffer, caller, create, slot),
        }
    }

    /// The same with the end of the write set as the dispatch makes it.
    pub(super) fn creates(&mut self, pool: Pool, call: [u64; 3]) -> Result<Handle, CreationError> {
        let made = self.makes(pool, call);
        assert_eq!(self.finish(made.is_ok(), FaultPoint::NONE), Ok(()));
        made
    }

    /// Calls `spawn_begin` with the five registers.
    pub(super) fn begins(&mut self, call: [u64; 5]) -> Result<(), CreationError> {
        let [create, slots_and_masks, page_shares, object_shares, image] = call;
        let images = self.images();
        spawn_begin(
            &mut self.root,
            &mut self.buffers,
            images,
            self.caller,
            Handle(create),
            slots_and_masks,
            page_shares,
            object_shares,
            image,
        )
    }

    /// Calls `spawn_grant` with the three registers.
    pub(super) fn grants(&mut self, [source, rights, slot]: [u64; 3]) -> Result<(), CreationError> {
        let (root, buffers) = (&mut self.root, &mut self.buffers);
        spawn_grant(root, buffers, self.caller, Handle(source), rights, slot)
    }

    /// Calls `spawn_abort`.
    pub(super) fn aborts(&mut self) -> Result<(), CreationError> {
        spawn_abort(&mut self.root, &mut self.buffers, self.caller)
    }
}

/// The errors of the capabilities component, and of the two parts of the objects
/// component, as the operations give them.
pub(super) const INVALID_RIGHTS: CreationError = E::Capability(C::InvalidRights);
pub(super) const INVALID_SLOT: CreationError = E::Capability(C::InvalidSlot);
pub(super) const NO_CAPABILITY: CreationError = E::Capability(C::NoCapability);
pub(super) const DENIED: CreationError = E::Capability(C::PermissionDenied);
pub(super) const PENDING: CreationError = E::Capability(C::RevocationPending);
pub(super) const OCCUPIED: CreationError = E::Capability(C::SlotOccupied);
pub(super) const EXHAUSTED: CreationError = E::Capability(C::GenerationExhausted);
pub(super) const TOO_DEEP: CreationError = E::Capability(C::DepthExceeded);
pub(super) const QUOTA: CreationError = E::Object(ObjectError::QuotaExceeded);
pub(super) const POOL_FULL: CreationError = E::Object(ObjectError::PoolExhausted);

/// The errors of the handles that a lookup refuses, for a process and for a
/// thread, each with the error of its first check that fails.
pub(super) const REFUSED: [(CapabilityError, u64, u64); 8] = [
    (C::InvalidHandle, BEYOND, BEYOND),
    (C::NoCapability, EMPTY, EMPTY),
    (C::StaleHandle, STALE, STALE),
    (C::WrongType, OWN_THREAD, OWN),
    (C::StaleReference, GONE, GONE_THREAD),
    (C::PermissionDenied, WEAK, WEAK_THREAD),
    (C::RevocationPending, MARKED, MARKED_THREAD),
    (C::TransferPending, MOVING, MOVING_THREAD),
];
