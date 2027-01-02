//! A model of `syscall`, written from the inventory of the operations and from
//! the section Rejection of the contract: the rows as data, where the module
//! has a `match`, and for each check whether a call breaks it, where the module
//! stops at the first. The property test draws calls from fixed seeds and
//! compares each result with the model.
//!
//! Feature: krepi.kernel.dispatch

use super::*;

/// A row of the inventory.
pub(super) struct Row {
    /// The number of the operation.
    pub(super) number: u64,
    /// The number of its argument registers, which are the first ones.
    pub(super) uses: usize,
    /// The operation with the values of the registers.
    call: fn(&[u64; 9]) -> Call,
}

/// The rows of the inventory, all of the version 1.
pub(super) static ROWS: [Row; 31] = [
    row(0x0001, 0, |_| Call::Yield),
    row(0x0002, 1, |x| Call::Sleep { deadline: x[0] }),
    row(0x0010, 2, |x| Call::Copy {
        source: x[0],
        slot: x[1],
    }),
    row(0x0011, 4, |x| Call::Derive {
        source: x[0],
        rights: x[1],
        slot: x[2],
        badge: x[3],
    }),
    row(0x0012, 1, |x| Call::Close { handle: x[0] }),
    row(0x0013, 1, |x| Call::Revoke { handle: x[0] }),
    row(0x0020, 3, |x| Call::CreateEndpoint {
        create: x[0],
        thread: x[1],
        slot: x[2],
    }),
    row(0x0021, 2, |x| Call::CreateNotification {
        create: x[0],
        slot: x[1],
    }),
    row(0x0022, 5, |x| Call::SpawnBegin {
        create: x[0],
        slots_and_masks: x[1],
        page_shares: x[2],
        object_shares: x[3],
        image: x[4],
    }),
    row(0x0023, 5, |x| Call::SpawnSegment {
        offset: x[0],
        file_bytes: x[1],
        address: x[2],
        memory_bytes: x[3],
        flags: x[4],
    }),
    row(0x0024, 3, |x| Call::SpawnGrant {
        source: x[0],
        rights: x[1],
        slot: x[2],
    }),
    row(0x0025, 6, |x| Call::SpawnCommit {
        create: x[0],
        entry: x[1],
        class_and_ceiling: x[2],
        amount_control: x[3],
        amount_interactive: x[4],
        amount_background: x[5],
    }),
    row(0x0026, 0, |_| Call::SpawnAbort),
    row(0x0030, 6, |x| Call::Call {
        endpoint: x[0],
        word0: x[1],
        word1: x[2],
        deadline: x[3],
        source: x[4],
        rights_and_mode: x[5],
    }),
    row(0x0031, 4, |x| Call::Receive {
        endpoint: x[0],
        deadline: x[1],
        reply_slot: x[2],
        transfer_slot: x[3],
    }),
    row(0x0032, 3, |x| Call::Reply {
        reply: x[0],
        word0: x[1],
        word1: x[2],
    }),
    row(0x0040, 2, |x| Call::Signal {
        notification: x[0],
        bits: x[1],
    }),
    row(0x0041, 2, |x| Call::Wait {
        notification: x[0],
        deadline: x[1],
    }),
    row(0x0042, 2, |x| Call::WaitSetAdd {
        position: x[0],
        source: x[1],
    }),
    row(0x0043, 1, |x| Call::WaitSetRemove { position: x[0] }),
    row(0x0044, 1, |x| Call::WaitSetWait { deadline: x[0] }),
    row(0x0050, 2, |x| Call::Reserve {
        address: x[0],
        pages: x[1],
    }),
    row(0x0051, 2, |x| Call::Commit {
        address: x[0],
        pages: x[1],
    }),
    row(0x0052, 2, |x| Call::Decommit {
        address: x[0],
        pages: x[1],
    }),
    row(0x0053, 3, |x| Call::Mprotect {
        address: x[0],
        pages: x[1],
        protection: x[2],
    }),
    row(0x0054, 1, |x| Call::Release { address: x[0] }),
    row(0x0060, 1, |x| Call::Exit { code: x[0] }),
    row(0x0061, 1, |x| Call::Kill { process: x[0] }),
    row(0x0062, 2, |x| Call::Query {
        process: x[0],
        selector: x[1],
    }),
    row(0x0063, 1, |x| Call::Reap { process: x[0] }),
    row(0x0064, 3, |x| Call::Watch {
        process: x[0],
        notification: x[1],
        bits: x[2],
    }),
];

/// A row, its fields in their order.
const fn row(number: u64, uses: usize, call: fn(&[u64; 9]) -> Call) -> Row {
    Row { number, uses, call }
}

/// The statuses of the checks, in the order of the contract.
pub(super) const STATUSES: [Status; 5] = [
    Status::UnsupportedOperation,
    Status::UnsupportedVersion,
    Status::UnsupportedOperation,
    Status::InvalidArgument,
    Status::InvalidArgument,
];

/// The row of the value of `x8`, if there is one.
fn row_of(number: u64) -> Option<&'static Row> {
    ROWS.iter().find(|row| row.number == number)
}

/// Whether the call breaks each check. A call without a row uses no register
/// and leaves none unused.
pub(super) fn broken(immediate: u16, registers: &[u64; 9]) -> [bool; 5] {
    let row = row_of(registers[8]);
    [
        immediate != 0,
        registers[7] != 1,
        registers[8] >> 16 != 0 || registers[8] == 0 || row.is_none(),
        registers[6] != 0,
        row.is_some_and(|row| registers[row.uses..6].iter().any(|value| *value != 0)),
    ]
}

/// The result of the call, or the number of the first check that it breaks.
fn result(immediate: u16, registers: &[u64; 9]) -> Result<Call, usize> {
    let first = broken(immediate, registers)
        .iter()
        .position(|broken| *broken);
    match (first, row_of(registers[8])) {
        (None, Some(row)) => Ok((row.call)(registers)),
        (check, _) => Err(check.expect("a check refuses a call without a row")),
    }
}

/// A generator of fixed seeds: xorshift64*.
struct Draw(u64);

impl Draw {
    /// The next value.
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// True one time in sixteen.
    fn rarely(&mut self) -> bool {
        self.next() >> 60 == 0
    }

    /// A value of any 64 bits, a small one, or one with a single bit.
    fn value(&mut self) -> u64 {
        match self.next() >> 62 {
            0 => self.next() >> 56,
            1 => 1 << (self.next() >> 58),
            _ => self.next(),
        }
    }

    /// A call that is near one of the inventory: the number of a row, its
    /// arguments of any value and 0 elsewhere, and then, now and then, another
    /// immediate or a change of one or more of the registers, which may leave
    /// the low bits of `x7` or `x8` as they were.
    fn call(&mut self) -> (u16, [u64; 9]) {
        let row = &ROWS[(self.next() >> 32) as usize % ROWS.len()];
        let mut registers = call(1, row.number);
        for register in &mut registers[..row.uses] {
            *register = self.value();
        }
        for register in &mut registers {
            if self.rarely() {
                *register ^= self.value();
            }
        }
        let immediate = u64::from(self.rarely()) * (self.next() >> 48);
        (immediate as u16, registers)
    }
}

/// Random calls give what the model gives. Every check refuses some of them as
/// the first, and every row accepts some.
#[test]
fn random_calls_give_what_the_model_gives() {
    let mut refusals = [0; STATUSES.len()];
    let mut accepted = [0; ROWS.len()];
    for seed in 1..=64 {
        let mut draw = Draw(0x5eed_0000 + seed);
        for step in 0..1024 {
            let (immediate, registers) = draw.call();
            let expected = result(immediate, &registers);
            let given = syscall(immediate, &registers);
            let place = std::format!("seed {seed}, call {step}: {immediate:#x} {registers:x?}");
            assert_eq!(given, expected.map_err(|check| STATUSES[check]), "{place}");
            match expected {
                Err(check) => refusals[check] += 1,
                Ok(_) => {
                    let index = ROWS.iter().position(|row| row.number == registers[8]);
                    accepted[index.expect("a row")] += 1;
                }
            }
        }
    }
    assert!(refusals.iter().all(|count| *count > 999), "{refusals:?}");
    assert!(accepted.iter().all(|count| *count > 999), "{accepted:?}");
}
