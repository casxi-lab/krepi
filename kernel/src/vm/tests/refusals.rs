//! Every error of every operation, of `acknowledge` and of `revoke_step`, by calls that
//! break two consecutive checks and get the error of the earlier.
//!
//! Feature: krepi.kernel.private-memory

use super::rig::*;
use super::*;
use Call::*;
use Error::*;
use std::vec;

impl Rig {
    /// Checks that the call for the process of the slot gives the error and changes no
    /// field, at an armed fault-injection point as well.
    pub(super) fn refuses(&mut self, slot: usize, call: Call, error: Error) {
        self.refuses_for(self.processes[slot], call, error);
    }

    /// Checks the same of the call for the reference.
    fn refuses_for(&mut self, process: ObjectRef, call: Call, error: Error) {
        let before = self.snapshot();
        for armed in [false, true] {
            let given = self.enter(process, call, armed);
            assert_eq!(given, Err(error), "{call:x?} for {process:?}");
            self.unchanged(&before, &std::format!("{call:x?}"));
        }
    }
}

/// The state of the pairs, one more for each number: without a plan in flight, and with
/// the unmap of the page 0.
///
/// Every row of A is in use: the pages 0 to 3, of which 0 and 1 are committed; 16 to 80,
/// of which 80 is committed and the release has examined the others; 1024 to 1031, in a
/// slot without a table; and 2048. Its usage is 3, with a limit of 6 and a cap of 5, and
/// it has every table in use. B holds all of the other frames but one.
pub(super) fn crowded(busy: bool) -> Rig {
    let mut rig = Rig::new(8, 4, 5, 6);
    rig.region(A, 0, 4, 2);
    rig.fill(A, at(0), 2, 0xa5);
    rig.region(A, 16, 65, 0);
    rig.complete(A, Commit(at(80), 1));
    assert_eq!(rig.run(A, Release(at(16))), (vec![], Outcome::Again));
    rig.region(A, 1_024, 8, 0);
    rig.region(A, 2_048, 1, 0);
    rig.spaces[A].used = 32;
    rig.region(B, 0, 4, 4);
    if busy {
        let given = rig.call(A, Decommit(at(0), 1));
        assert_eq!(given, Ok(Outcome::Unmap(at(0))));
    }
    rig
}

/// What a call names as its process: A, a reference of another generation, or that of
/// another pool as well.
#[derive(Clone, Copy, PartialEq)]
enum Who {
    Live,
    Stale,
    Foreign,
}

/// A call in the state without a plan or, when the first field is set, with one, and its
/// error.
type Case = (bool, Who, Call, Error);

/// The state without and with a plan in flight.
const IDLE: bool = false;
const BUSY: bool = true;

use Who::*;

/// The cases of a call on a range up to the reference. Each two cases are a pair here
/// and below: a call that breaks a check and the next one, and a call that breaks the
/// second of them and not the first.
fn forms(range: fn(u64, u64) -> Call) -> Vec<Case> {
    vec![
        (IDLE, Live, range(at(0) + 1, 0), Alignment),
        (IDLE, Live, range(at(0), 0), Length),
        (IDLE, Live, range(0x1000, 0), Length),
        (IDLE, Live, range(0x1000, 1), Window),
        (IDLE, Foreign, range(0x1000, 1), Window),
        (IDLE, Foreign, range(at(8), 1), WrongPool),
        (IDLE, Foreign, range(at(8), 1), WrongPool),
        (IDLE, Stale, range(at(8), 1), StaleReference),
    ]
}

/// The cases of a call on committed or free pages up to the cursor.
fn regions(range: fn(u64, u64) -> Call) -> Vec<Case> {
    let mut cases = forms(range);
    cases.extend([
        (IDLE, Stale, range(at(8), 1), StaleReference),
        (IDLE, Live, range(at(8), 1), NoRegion),
        (IDLE, Live, range(at(80), 2), RegionBounds),
        (IDLE, Live, range(at(80), 1), Pending),
        (BUSY, Live, range(at(80), 1), Pending),
        (BUSY, Live, range(at(1), 1), InvalidState),
        // Both later checks need a region.
        (BUSY, Live, range(at(8), 1), NoRegion),
        (BUSY, Live, range(at(1_024), 1), InvalidState),
    ]);
    cases
}

/// The cases of a call without an argument but the process, which an idle or a busy
/// state refuses.
fn references(state: bool, call: Call) -> Vec<Case> {
    vec![
        (state, Foreign, call, WrongPool),
        (state, Stale, call, StaleReference),
        (state, Stale, call, StaleReference),
        (state, Live, call, InvalidState),
    ]
}

fn reserves() -> Vec<Case> {
    let mut cases = forms(Reserve);
    cases.extend([
        (BUSY, Stale, Reserve(at(8), 1), StaleReference),
        (BUSY, Live, Reserve(at(8), 1), InvalidState),
        (BUSY, Live, Reserve(at(3), 2), InvalidState),
        (IDLE, Live, Reserve(at(3), 2), Overlap),
        (BUSY, Live, Reserve(0, 262_144), InvalidState),
        (IDLE, Live, Reserve(0, 262_144), WindowFull),
        (IDLE, Live, Reserve(at(3), 2), Overlap),
        (IDLE, Live, Reserve(at(4), 2), RegionTableFull),
        (IDLE, Live, Reserve(0, 262_144), WindowFull),
        (IDLE, Live, Reserve(0, 1), RegionTableFull),
    ]);
    cases
}

fn commits() -> Vec<Case> {
    let mut cases = regions(Commit);
    cases.extend([
        (BUSY, Live, Commit(at(1), 1), InvalidState),
        (IDLE, Live, Commit(at(1), 1), AlreadyCommitted),
        (IDLE, Live, Commit(at(0), 4), AlreadyCommitted),
        (IDLE, Live, Commit(at(1_024), 4), QuotaExceeded),
        (IDLE, Live, Commit(at(1_024), 4), QuotaExceeded),
        (IDLE, Live, Commit(at(1_024), 3), CommitLimit),
        (IDLE, Live, Commit(at(1_024), 3), CommitLimit),
        (IDLE, Live, Commit(at(1_024), 2), OutOfTables),
        (IDLE, Live, Commit(at(1_024), 2), OutOfTables),
        (IDLE, Live, Commit(at(2), 2), OutOfPages),
    ]);
    cases
}

fn decommits() -> Vec<Case> {
    let mut cases = regions(Decommit);
    cases.extend([
        (BUSY, Live, Decommit(at(1), 2), InvalidState),
        (IDLE, Live, Decommit(at(1), 2), NotCommitted),
    ]);
    cases
}

fn mprotects() -> Vec<Case> {
    let mut cases = regions(|address, pages| Mprotect(address, pages, 1));
    cases.extend([
        (IDLE, Live, Mprotect(0x1000, 1, 0), Window),
        (IDLE, Live, Mprotect(at(8), 1, 0), Protection),
        (IDLE, Foreign, Mprotect(at(8), 1, 0), Protection),
        (IDLE, Foreign, Mprotect(at(8), 1, 1), WrongPool),
        (IDLE, Live, Mprotect(at(80), 2, 5), RegionBounds),
        (IDLE, Live, Mprotect(at(80), 1, 5), ExecuteDenied),
        (IDLE, Live, Mprotect(at(80), 1, 5), ExecuteDenied),
        (IDLE, Live, Mprotect(at(80), 1, 1), Pending),
        (BUSY, Live, Mprotect(at(1), 2, 1), InvalidState),
        (IDLE, Live, Mprotect(at(1), 2, 1), NotCommitted),
        // The check of the bounds needs a region.
        (IDLE, Live, Mprotect(at(8), 1, 5), NoRegion),
        (IDLE, Live, Mprotect(at(1), 1, 5), ExecuteDenied),
    ]);
    cases
}

fn releases() -> Vec<Case> {
    vec![
        (IDLE, Live, Release(0x1001), Alignment),
        (IDLE, Live, Release(0x1000), Window),
        (IDLE, Foreign, Release(0x1000), Window),
        (IDLE, Foreign, Release(at(1)), WrongPool),
        (IDLE, Foreign, Release(at(1)), WrongPool),
        (IDLE, Stale, Release(at(1)), StaleReference),
        (IDLE, Stale, Release(at(1)), StaleReference),
        (IDLE, Live, Release(at(1)), NoRegion),
        (BUSY, Live, Release(at(1)), NoRegion),
        (BUSY, Live, Release(at(0)), InvalidState),
    ]
}

/// Each call gives its error and changes nothing, and together they give the 57 errors
/// of the seven entries but `InjectedFault`.
#[test]
fn a_call_that_breaks_two_checks_gets_the_error_of_the_earlier() {
    let mut rigs = [crowded(false), crowded(true)];
    let entries = [
        reserves(),
        commits(),
        decommits(),
        mprotects(),
        releases(),
        references(IDLE, Acknowledge),
        references(BUSY, Revoke),
    ];
    let counts = entries.map(|cases| {
        let mut errors = Vec::new();
        for pair in cases.chunks(2) {
            assert_ne!(pair[0].3, pair[1].3);
            for (state, who, call, error) in pair {
                let rig = &mut rigs[*state as usize];
                let mut process = rig.processes[A];
                process.generation += (*who != Live) as u64;
                process.pool += (*who == Foreign) as u64;
                rig.refuses_for(process, *call, *error);
                errors.push(*error);
            }
        }
        errors.sort_by_key(|error| *error as usize);
        errors.dedup();
        errors.len()
    });
    assert_eq!(counts, [9, 14, 10, 12, 6, 3, 3]);
}
