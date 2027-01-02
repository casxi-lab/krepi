//! The host tests of the module `dispatch`: each row of the dispatch table
//! gives its operation, a call without a row is refused, for every immediate,
//! every number of 16 bits and some versions and larger numbers, each register
//! that must be 0 is checked for each operation, and of two checks that follow
//! one another the first gives the status. The model of the table with random
//! calls, the statuses, the results, the calls that create, those on private memory,
//! the plans of the operations that give them, the calls between processes, the
//! revocations, the composition and the halts of a transition, what a test image
//! reads, and the frozen vectors have modules of their own.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The expected values come from the contract of the dispatch component and
//! from the inventory of the operations, never from an earlier run. That
//! `syscall` changes nothing is its type: it borrows the registers and gives a
//! value. The tests of the results compare the state after a refused call.

extern crate std;

use super::*;
use model::{ROWS, STATUSES, broken};

mod bench;
mod composition;
mod creations;
mod halts;
mod memory;
mod messages;
mod model;
mod reads;
mod results;
mod revocations;
mod round_trip;
mod statuses;
mod vectors;

/// Every bit of a register.
const ALL: u64 = u64::MAX;

/// The registers of a call with 0 in each argument register and in `x6`.
fn call(version: u64, number: u64) -> [u64; 9] {
    [0, 0, 0, 0, 0, 0, 0, version, number]
}

/// The status with which a call with the immediate 0 is refused.
fn refused(registers: [u64; 9]) -> Option<Status> {
    syscall(0, &registers).err()
}

/// Each row, with other values in the registers of its arguments, among them
/// the largest, gives its operation with these values.
#[test]
fn ex4_each_row_gives_its_operation_with_its_arguments() {
    for values in [[1, 2, 3, 4, 5, 6], [ALL, 0, ALL - 1, 1 << 63, 1 << 32, 1]] {
        let accepted = ROWS.each_ref().map(|row| {
            let mut registers = call(1, row.number);
            registers[..row.uses].copy_from_slice(&values[..row.uses]);
            syscall(0, &registers)
        });
        let [a, b, c, d, e, f] = values;
        let expected = [
            Call::Yield,
            Call::Sleep { deadline: a },
            Call::Copy { source: a, slot: b },
            Call::Derive {
                source: a,
                rights: b,
                slot: c,
                badge: d,
            },
            Call::Close { handle: a },
            Call::Revoke { handle: a },
            Call::CreateEndpoint {
                create: a,
                thread: b,
                slot: c,
            },
            Call::CreateNotification { create: a, slot: b },
            Call::SpawnBegin {
                create: a,
                slots_and_masks: b,
                page_shares: c,
                object_shares: d,
                image: e,
            },
            Call::SpawnSegment {
                offset: a,
                file_bytes: b,
                address: c,
                memory_bytes: d,
                flags: e,
            },
            Call::SpawnGrant {
                source: a,
                rights: b,
                slot: c,
            },
            Call::SpawnCommit {
                create: a,
                entry: b,
                class_and_ceiling: c,
                amount_control: d,
                amount_interactive: e,
                amount_background: f,
            },
            Call::SpawnAbort,
            Call::Call {
                endpoint: a,
                word0: b,
                word1: c,
                deadline: d,
                source: e,
                rights_and_mode: f,
            },
            Call::Receive {
                endpoint: a,
                deadline: b,
                reply_slot: c,
                transfer_slot: d,
            },
            Call::Reply {
                reply: a,
                word0: b,
                word1: c,
            },
            Call::Signal {
                notification: a,
                bits: b,
            },
            Call::Wait {
                notification: a,
                deadline: b,
            },
            Call::WaitSetAdd {
                position: a,
                source: b,
            },
            Call::WaitSetRemove { position: a },
            Call::WaitSetWait { deadline: a },
            Call::Reserve {
                address: a,
                pages: b,
            },
            Call::Commit {
                address: a,
                pages: b,
            },
            Call::Decommit {
                address: a,
                pages: b,
            },
            Call::Mprotect {
                address: a,
                pages: b,
                protection: c,
            },
            Call::Release { address: a },
            Call::Exit { code: a },
            Call::Kill { process: a },
            Call::Query {
                process: a,
                selector: b,
            },
            Call::Reap { process: a },
            Call::Watch {
                process: a,
                notification: b,
                bits: c,
            },
        ];
        assert_eq!(accepted, expected.map(Ok));
    }
}

/// The rows of the table of Rejection but for the numbers of 16 bits: every
/// immediate other than 0, with four pairs of a version and a number; versions
/// other than 1, some of them 1 in their low bits, each with seven values of
/// `x8`; and values of `x8` with a bit above 15, among them the number of each
/// row with each of these bits.
#[test]
fn ex5_an_immediate_a_version_or_a_high_bit_of_the_number_is_refused() {
    let numbers = [0, 0x0010, 0x0023, 0x7FFF, 0x8001, 1 << 32 | 0x0010, ALL];
    for immediate in 1..=u16::MAX {
        for (version, number) in [(1, 0x0010), (0, 0), (2, 0x8001), (ALL, ALL)] {
            let given = syscall(immediate, &call(version, number));
            assert_eq!(given, Err(Status::UnsupportedOperation), "{immediate:#x}");
        }
    }
    for version in [0, 2, 0x101, 1 << 32, 1 << 32 | 1, 1 << 63 | 1, ALL] {
        for number in numbers {
            let given = refused(call(version, number));
            assert_eq!(given, Some(Status::UnsupportedVersion), "{version:#x}");
        }
    }
    let unsupported = Some(Status::UnsupportedOperation);
    for row in &ROWS {
        for bit in 16..64 {
            let number = 1 << bit | row.number;
            assert_eq!(refused(call(1, number)), unsupported, "{number:#x}");
        }
    }
    for number in [1 << 16, 1 << 32, 1 << 63, ALL] {
        assert_eq!(refused(call(1, number)), unsupported, "{number:#x}");
    }
}

/// Of the numbers of 16 bits exactly those of the rows are served: not 0, no
/// other production number, and no number of the diagnostic range. No image has
/// a row in that range, so a test build gives the same.
#[test]
fn every_number_of_16_bits_has_its_result() {
    let mut served = 0;
    for number in 0..=0xFFFF {
        let given = refused(call(1, number));
        if ROWS.iter().any(|row| row.number == number) {
            assert_eq!(given, None, "{number:#x}");
            served += 1;
        } else {
            assert_eq!(given, Some(Status::UnsupportedOperation), "{number:#x}");
        }
    }
    assert_eq!(served, 31);
    assert!(ROWS.iter().all(|row| (1..0x8000).contains(&row.number)));
}

/// For each operation `x6`, and each of the argument registers that the
/// operations do not use, must be 0.
#[test]
fn ex6_a_register_that_must_be_zero_is_checked_for_every_operation() {
    let mut unused = 0;
    for row in &ROWS {
        for register in row.uses..7 {
            for value in [1, 1 << 32, 1 << 63, ALL] {
                let mut registers = call(1, row.number);
                registers[register] = value;
                let place = std::format!("{:#x}: x{register} = {value:#x}", row.number);
                let given = refused(registers);
                assert_eq!(given, Some(Status::InvalidArgument), "{place}");
            }
            unused += usize::from(register < 6);
        }
    }
    assert_eq!(unused, 114);
}

/// A call that breaks two checks that follow one another gets the status of the
/// first; `x6` and the unused registers have the same status, so their order
/// shows in no result. The model states which checks a call breaks.
#[test]
fn ex7_of_two_checks_that_follow_one_another_the_first_gives_the_status() {
    let with = |register: usize, value, mut registers: [u64; 9]| {
        registers[register] = value;
        registers
    };
    for row in &ROWS {
        let number = row.number;
        let calls = [
            (1, call(2, number), [0, 1]),
            (0, call(0, 0x7FFF), [1, 2]),
            (0, with(6, 1, call(1, 1 << 16 | number)), [2, 3]),
            (0, with(6, 1, with(5, 1, call(1, number))), [3, 4]),
        ];
        // An operation with six arguments has no unused register for the last pair.
        let pairs = if row.uses < 6 { 4 } else { 3 };
        for (immediate, registers, checks) in calls.into_iter().take(pairs) {
            let expected = core::array::from_fn(|check| checks.contains(&check));
            assert_eq!(broken(immediate, &registers), expected, "{registers:x?}");
            let given = syscall(immediate, &registers);
            assert_eq!(given, Err(STATUSES[checks[0]]), "{registers:x?}");
        }
    }
}
