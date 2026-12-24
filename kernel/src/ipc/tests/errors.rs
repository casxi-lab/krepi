//! The errors: each one of each entry, which leaves every field of the state
//! and of the copies as before and stages nothing, and the order of the checks
//! where two of them fail at once.
//!
//! Feature: krepi.kernel.ipc
//!
//! The states that no operation reaches while its thread runs, a reply
//! capability without its right, under a revocation or in a pending move and a
//! slot that has retired, are written into the entry.

use super::*;
use crate::capabilities::MAX_DEPTH;

/// A handle of a slot that stays empty.
const EMPTY: u64 = handle(15, 1);

/// A handle of the slot after the last one of a table.
const BEYOND: u64 = handle(16, 1);

/// Two slots that stay empty.
const FREE: [u64; 2] = [13, 14];

/// A move of the source with the mask of rights.
fn moved(source: u64, rights: u64) -> Option<Transfer> {
    let mode = TransferMode::Move;
    Some(Transfer {
        source,
        rights,
        mode,
    })
}

impl Bench {
    /// A handle of `party` to a released endpoint bound to its thread, with the
    /// rights, in the slot.
    fn gone(&mut self, party: Party, slot: u64, rights: Rights) -> u64 {
        let endpoint = self.endpoint(party);
        let handle = self.grant(party, slot, ObjectKind::Endpoint, endpoint, rights);
        self.release(endpoint, ObjectKind::Endpoint);
        handle
    }

    /// A handle of `party` to the endpoint, with the rights, under a pending
    /// revocation of its parent in the slot before it.
    fn revoked(&mut self, party: Party, slot: u64, endpoint: ObjectRef, rights: Rights) -> u64 {
        let all = Rights(rights.0 | Rights::GRANT.0 | Rights::REVOKE.0);
        let parent = self.grant(party, slot - 1, ObjectKind::Endpoint, endpoint, all);
        let child = self.derive((party, parent), slot, rights, 0);
        self.mark(party, parent);
        child
    }

    /// A handle of `party` to the endpoint, with the rights and GRANT, that a
    /// pending move into the table of `to` names as its source.
    fn moving(
        &mut self,
        party: Party,
        slot: u64,
        endpoint: ObjectRef,
        rights: Rights,
        to: Party,
    ) -> u64 {
        let all = Rights(rights.0 | Rights::GRANT.0);
        let source = self.grant(party, slot, ObjectKind::Endpoint, endpoint, all);
        self.reserve((party, source), to, 12, rights, TransferMode::Move);
        source
    }

    /// A handle of `party`, in the slot, of a notification with as many
    /// references in its path as one can have: a copy of the last of the
    /// derivations that fill the table of another process.
    fn deep(&mut self, party: Party, slot: u64) -> u64 {
        let store = self.party();
        let (_, mut last) = self.signal(store, 0);
        for slot in 1..MAX_DEPTH as u64 {
            last = self.derive((store, last), slot, GIVEN, 0);
        }
        let reserved = self.reserve((store, last), party, slot, GIVEN, TransferMode::Copy);
        let passed = (self.tables).commit(&self.table, &mut self.buffer, reserved);
        self.end(true);
        passed.expect("a transfer").0
    }
}

#[test]
fn a_refused_call_changes_nothing_and_gives_the_first_error() {
    let (mut bench, (client, send), server, endpoint) = pair();
    let peer = bench.server();
    let own = bench.endpoint(client);
    let own = bench.grant(client, 2, ObjectKind::Endpoint, own, SEND);
    let weak = bench.grant(client, 3, ObjectKind::Endpoint, endpoint, Rights::GRANT);
    let gone = bench.gone(client, 4, Rights(SEND.0 | Rights::GRANT.0));
    let marked = bench.revoked(client, 6, endpoint, Rights(SEND.0 | Rights::GRANT.0));
    let moving = bench.moving(client, 7, endpoint, SEND, server.0);
    let (signal, given) = bench.signal(client, 8);
    let mute = bench.grant(client, 9, ObjectKind::Notification, signal, Rights::SIGNAL);
    let deep = bench.deep(client, 10);
    // The bound thread of the endpoint of `ring` waits in a call to the
    // endpoint of the client.
    let ring = bench.grant(client, 11, ObjectKind::Endpoint, peer.1, SEND);
    let back = bench.found((client, own), SEND).object;
    let back = bench.grant(peer.0.0, 1, ObjectKind::Endpoint, back, SEND);
    assert_eq!(bench.call((peer.0.0, back), [0, 0], 0, None, 10), BLOCKED);
    bench.run(client, 10);

    let refuse = |bench: &mut Bench, called, transfer, deadline, error| {
        bench.keeps(Err(error), |bench| {
            bench.stage_call((client, called), [1, 2], deadline, transfer, 10)
        });
    };
    for (called, transfer, error) in [
        (send, moved(given, 0), IpcError::InvalidRights),
        (send, moved(given, 0x20), IpcError::InvalidRights),
        (send, moved(given, 0x101), IpcError::InvalidRights),
        (send, moved(send, 0), IpcError::InvalidRights),
        (send, moved(send, 1), IpcError::SelfTransfer),
        (EMPTY, moved(EMPTY, 1), IpcError::SelfTransfer),
        (BEYOND, None, IpcError::InvalidHandle),
        (EMPTY, None, IpcError::NoCapability),
        (handle(1, 2), None, IpcError::StaleHandle),
        (given, None, IpcError::WrongType),
        (gone, None, IpcError::StaleReference),
        (weak, None, IpcError::PermissionDenied),
        (marked, None, IpcError::RevocationPending),
        (moving, None, IpcError::TransferPending),
        (send, moved(BEYOND, 1), IpcError::InvalidHandle),
        (send, moved(EMPTY, 1), IpcError::NoCapability),
        (send, moved(handle(8, 2), 1), IpcError::StaleHandle),
        (send, moved(gone, 1), IpcError::StaleReference),
        (send, moved(mute, 1), IpcError::PermissionDenied),
        (send, moved(given, 2), IpcError::PermissionDenied),
        (send, moved(marked, 1), IpcError::RevocationPending),
        (send, moved(moving, 1), IpcError::TransferPending),
        // Of two failed lookups the one of the earlier place decides, and at
        // the same place that of the endpoint.
        (EMPTY, moved(BEYOND, 1), IpcError::NoCapability),
        (BEYOND, moved(EMPTY, 1), IpcError::InvalidHandle),
        (EMPTY, moved(mute, 1), IpcError::NoCapability),
        (weak, moved(EMPTY, 1), IpcError::NoCapability),
        (weak, moved(marked, 1), IpcError::PermissionDenied),
        (marked, moved(mute, 1), IpcError::PermissionDenied),
        (marked, moved(gone, 1), IpcError::StaleReference),
        (marked, moved(moving, 1), IpcError::RevocationPending),
        (moving, moved(marked, 1), IpcError::TransferPending),
        (own, moved(EMPTY, 1), IpcError::NoCapability),
        (own, moved(deep, 1), IpcError::SelfCall),
        (ring, moved(deep, 1), IpcError::Cycle),
        (send, moved(deep, 1), IpcError::DepthExceeded),
    ] {
        refuse(&mut bench, called, transfer, 0, error);
        // A deadline that has passed ends no call that a check refuses.
        refuse(&mut bench, called, transfer, 9, error);
    }
    bench.waits.set_generation(client.thread, u64::MAX);
    for (called, transfer, error) in [
        (own, None, IpcError::SelfCall),
        (ring, None, IpcError::Cycle),
        (send, moved(deep, 1), IpcError::WaitGenerationExhausted),
    ] {
        refuse(&mut bench, called, transfer, 0, error);
    }
    // One that ends at once skips the wait generation, not the depth.
    refuse(&mut bench, send, moved(deep, 1), 9, IpcError::DepthExceeded);
    bench.set_replies(client.thread, u64::MAX);
    for (called, transfer, error) in [
        (EMPTY, None, IpcError::NoCapability),
        (own, None, IpcError::ReplyExhausted),
        (ring, None, IpcError::ReplyExhausted),
        (send, None, IpcError::ReplyExhausted),
    ] {
        refuse(&mut bench, called, transfer, 0, error);
    }
}

/// A call by the last thread of eight loans to a receiver that waits.
#[test]
fn a_call_whose_loan_would_be_too_deep_is_refused() {
    let mut bench = Bench::new();
    let last = bench.chain(8, 0, 10)[8];
    let (server, endpoint) = bench.server();
    let send = bench.grant(last, 1, ObjectKind::Endpoint, endpoint, SEND);
    let deep = bench.deep(last, 4);
    assert_eq!(bench.receive(server, 0, [2, 3], 10), BLOCKED);
    bench.run(last, 10);
    for (transfer, error) in [
        (None, IpcError::LoanDepth),
        (moved(deep, 1), IpcError::DepthExceeded),
    ] {
        bench.keeps(Err(error), |bench| {
            bench.stage_call((last, send), [1, 2], 0, transfer, 10)
        });
    }
    // A call that ends at once lends nothing.
    let timeout = Ok(Returned::Results(Outcome::Timeout));
    bench.keeps(timeout, |bench| {
        bench.stage_call((last, send), [1, 2], 10, None, 10)
    });
}

#[test]
fn a_refused_receive_changes_nothing_and_gives_the_first_error() {
    let (mut bench, client, (server, receive), endpoint) = pair();
    let other = bench.party();
    let foreign = bench.endpoint(other);
    let foreign = bench.grant(server, 1, ObjectKind::Endpoint, foreign, RECEIVE);
    let weak = bench.grant(server, 2, ObjectKind::Endpoint, endpoint, SEND);
    let gone = bench.gone(server, 3, RECEIVE);
    let marked = bench.revoked(server, 5, endpoint, RECEIVE);
    let moving = bench.moving(server, 6, endpoint, RECEIVE, other);
    let (_, given) = bench.signal(server, 7);
    // The slot 8 has retired, in the table of this process.
    bench.forge(server, 8, |words| {
        (words[0], words[2]) = (4, server.process.generation);
    });
    let refuse = |bench: &mut Bench, received, slots, deadline, error| {
        bench.run(server, 20);
        bench.keeps(Err(error), |bench| {
            bench.stage_receive((server, received), deadline, slots, 20)
        });
    };
    for (received, slots, error) in [
        (receive, [16, 14], IpcError::InvalidSlot),
        (receive, [13, 0x1_0000_000e], IpcError::InvalidSlot),
        (receive, [16, 16], IpcError::InvalidSlot),
        (EMPTY, [16, 13], IpcError::InvalidSlot),
        (receive, [0, 16], IpcError::InvalidSlot),
        (receive, [13, 13], IpcError::SameSlot),
        (EMPTY, [0, 0], IpcError::SameSlot),
        (BEYOND, FREE, IpcError::InvalidHandle),
        (EMPTY, FREE, IpcError::NoCapability),
        (handle(0, 2), FREE, IpcError::StaleHandle),
        (given, FREE, IpcError::WrongType),
        (gone, FREE, IpcError::StaleReference),
        (weak, FREE, IpcError::PermissionDenied),
        (marked, FREE, IpcError::RevocationPending),
        (moving, FREE, IpcError::TransferPending),
        (EMPTY, [0, 14], IpcError::NoCapability),
        (foreign, FREE, IpcError::NotReceiver),
        (foreign, [0, 14], IpcError::NotReceiver),
        (receive, [0, 14], IpcError::SlotOccupied),
        (receive, [13, 0], IpcError::SlotOccupied),
        (receive, [8, 14], IpcError::SlotGenerationExhausted),
        (receive, [13, 8], IpcError::SlotGenerationExhausted),
        (receive, [0, 8], IpcError::SlotOccupied),
        (receive, [8, 0], IpcError::SlotGenerationExhausted),
    ] {
        refuse(&mut bench, received, slots, 0, error);
        refuse(&mut bench, received, slots, 9, error);
    }
    bench.waits.set_generation(server.thread, u64::MAX);
    refuse(&mut bench, receive, [0, 14], 0, IpcError::SlotOccupied);
    let exhausted = IpcError::WaitGenerationExhausted;
    refuse(&mut bench, receive, FREE, 0, exhausted);
    bench.waits.set_generation(server.thread, 0);
    // The server serves a call.
    bench.deliver(true, client, (server, receive), [0, 0], None, [9, 10], 20);
    refuse(&mut bench, foreign, FREE, 0, IpcError::NotReceiver);
    refuse(&mut bench, receive, FREE, 0, IpcError::ReplyPending);
    refuse(&mut bench, receive, [0, 14], 0, IpcError::ReplyPending);
    refuse(&mut bench, receive, FREE, 9, IpcError::ReplyPending);
}

/// Another thread with a capability with RECEIVE does not receive.
#[test]
fn only_the_bound_thread_receives() {
    let (mut bench, client, _, endpoint) = pair();
    let receive = bench.grant(client.0, 4, ObjectKind::Endpoint, endpoint, RECEIVE);
    bench.run(client.0, 10);
    bench.keeps(Err(IpcError::NotReceiver), |bench| {
        bench.stage_receive((client.0, receive), 0, [2, 3], 10)
    });
    bench.keeps(Err(IpcError::NotReceiver), |bench| {
        bench.check_receiver(endpoint, client.0.thread)
    });
}

#[test]
fn a_refused_reply_changes_nothing_and_gives_the_first_error() {
    let (mut bench, client, server, _) = pair();
    bench.deliver(true, client, server, [0, 0], None, [2, 3], 10);
    let reply = handle(2, 1);
    let refuse = |bench: &mut Bench, replied, error| {
        bench.run(server.0, 20);
        bench.keeps(Err(error), |bench| {
            bench.stage_reply(server.0, replied, [1, 2], 20)
        });
    };
    for (replied, error) in [
        (BEYOND, IpcError::InvalidHandle),
        (EMPTY, IpcError::NoCapability),
        (handle(2, 2), IpcError::StaleHandle),
        (server.1, IpcError::WrongType),
    ] {
        refuse(&mut bench, replied, error);
    }
    // The end of the call decides after the right of its capability and after
    // the revocations and the moves that hold it.
    for ended in [false, true] {
        if ended {
            assert_eq!(bench.settle(client.0.thread, TIMEOUT, 20), SETTLED);
            refuse(&mut bench, reply, IpcError::ReplyGone);
        }
        // The rights are bits 8 to 15 of the word 3 and the mark of a
        // revocation bits 16 to 23; the word 11 is the generation of the entry
        // that a pending move names.
        for (word, bits, error) in [
            (3, 1 << 8, IpcError::PermissionDenied),
            (3, 1 << 16, IpcError::RevocationPending),
            (11, 1, IpcError::TransferPending),
        ] {
            bench.forge(server.0, 2, |words| words[word] ^= bits);
            refuse(&mut bench, reply, error);
            bench.forge(server.0, 2, |words| words[word] ^= bits);
        }
    }
    bench.kill(client.0, 30).expect("a live thread");
    bench.teardown(client.0, 30);
    bench.reap(client.0, 30);
    refuse(&mut bench, reply, IpcError::StaleReference);
}

/// The references that no composer passes: of another pool, and of an object
/// that is not live.
#[test]
fn a_reference_that_does_not_resolve_is_refused() {
    let (mut bench, client, server, endpoint) = pair();
    let thread = server.0.thread;
    let stale = |object: ObjectRef| ObjectRef {
        generation: object.generation + 1,
        ..object
    };
    for (reference, error) in [
        (endpoint, IpcError::WrongPool),
        (stale(thread), IpcError::StaleReference),
    ] {
        bench.keeps(Err(error), |bench| {
            let (copies, table) = (&mut bench.copies, &mut bench.table);
            init_endpoint(copies, table, &mut bench.buffer, endpoint, reference)
        });
        for outcome in [TIMEOUT, SettleOutcome::Cancelled] {
            bench.keeps(Err(error), |bench| {
                bench.stage_settle(reference, outcome, 10)
            });
        }
    }
    for (reference, error) in [
        (thread, IpcError::WrongPool),
        (stale(endpoint), IpcError::StaleReference),
    ] {
        bench.keeps(Err(error), |bench| bench.stage_drain(reference, 10));
        bench.keeps(Err(error), |bench| bench.has_call(reference));
        bench.keeps(Err(error), |bench| bench.check_receiver(reference, thread));
    }
    // A thread without a wait and an endpoint without one give no error, and
    // neither does a reply capability whose caller has been reaped.
    let none = Ok(SettleResult::None);
    bench.keeps(none, |bench| bench.stage_settle(thread, TIMEOUT, 10));
    for caller in [stale(client.0.thread), client.0.thread] {
        bench.keeps(none, |bench| bench.stage_deleted(caller, 1, 10));
    }
    let drained = Ok(DrainResult::Drained(thread));
    bench.keeps(drained, |bench| bench.stage_drain(endpoint, 10));
}
