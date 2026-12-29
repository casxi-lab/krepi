//! The dispatch of system calls: the decoding of a call from EL0 into the
//! operation that it names with the values of its arguments, or its refusal
//! with a status, and the status of each error of an operation.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The rules are those of the dispatch component's contract,
//! `docs/domains/runtime-sdk/dispatch/contract.md`, in its sections Operation
//! numbers and versions, Rejection and Errors. The module is in layer 9 of the
//! module order of the core and keeps no state. [`syscall`] writes nothing, so
//! a refused call changes nothing. The composition of a transition, which
//! makes the operation, is planned.
//!
//! The dispatch table is the `match` of [`syscall`], written from the inventory
//! of the operations, `kernel/abi/inventory.toml`, with an arm for each row. An
//! arm takes the values of the argument registers of its row, the first ones
//! from `x0`, and ends with a call of `accept`, which makes the checks that
//! follow the table. The table has no diagnostic number, in no image.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/runtime-sdk/dispatch/proof.md`). No
//! arm of the table returns early and no statement follows the `match`, since
//! the pinned tools translate what follows a `match` that has a `return` in an
//! arm once for each arm.

mod call;
mod status;

#[cfg(test)]
mod tests;

pub(crate) use call::Call;
pub(crate) use status::Status;

/// The major version of the ABI that the kernel serves.
pub(crate) const VERSION: u64 = 1;

/// The number of the argument registers, `x0` to `x5`.
const ARGUMENTS: usize = 6;

/// `syscall(immediate, registers)`: the operation of the system call with the
/// immediate of its `SVC` and the registers `x0` to `x8`, or the status of the
/// first check that fails: the immediate is 0 (`UnsupportedOperation`); `x7` is
/// [`VERSION`] (`UnsupportedVersion`); the table has a row for the version and
/// `x8` (`UnsupportedOperation`); `x6` is 0, and then each argument register
/// that the operation does not use (`InvalidArgument`). The arms compare all 64
/// bits of `x8`, so the number 0 and a value above 16 bits have no row.
// Called by the composition of a transition, which is planned.
#[allow(dead_code)]
pub(crate) fn syscall(immediate: u16, registers: &[u64; 9]) -> Result<Call, Status> {
    if immediate != 0 {
        return Err(Status::UnsupportedOperation);
    }
    if registers[7] != VERSION {
        return Err(Status::UnsupportedVersion);
    }
    match (registers[7], registers[8]) {
        (1, 0x0001) => accept(registers, 0, Call::Yield),
        (1, 0x0002) => {
            let deadline = registers[0];
            accept(registers, 1, Call::Sleep { deadline })
        }
        (1, 0x0010) => {
            let source = registers[0];
            let slot = registers[1];
            accept(registers, 2, Call::Copy { source, slot })
        }
        (1, 0x0011) => {
            let source = registers[0];
            let rights = registers[1];
            let slot = registers[2];
            let badge = registers[3];
            let call = Call::Derive {
                source,
                rights,
                slot,
                badge,
            };
            accept(registers, 4, call)
        }
        (1, 0x0012) => {
            let handle = registers[0];
            accept(registers, 1, Call::Close { handle })
        }
        (1, 0x0013) => {
            let handle = registers[0];
            accept(registers, 1, Call::Revoke { handle })
        }
        (1, 0x0023) => {
            let offset = registers[0];
            let file_bytes = registers[1];
            let address = registers[2];
            let memory_bytes = registers[3];
            let flags = registers[4];
            let call = Call::SpawnSegment {
                offset,
                file_bytes,
                address,
                memory_bytes,
                flags,
            };
            accept(registers, 5, call)
        }
        _ => Err(Status::UnsupportedOperation),
    }
}

/// The call of a row that uses the first `used` argument registers, unless `x6`
/// or one of the others is not 0.
fn accept(registers: &[u64; 9], used: usize, call: Call) -> Result<Call, Status> {
    if registers[6] != 0 {
        return Err(Status::InvalidArgument);
    }
    if !are_zero(registers, used) {
        return Err(Status::InvalidArgument);
    }
    Ok(call)
}

/// Whether the argument registers from the number `first` on are 0.
fn are_zero(registers: &[u64; 9], first: usize) -> bool {
    let mut index = first;
    while index < ARGUMENTS {
        if registers[index] != 0 {
            return false;
        }
        index += 1;
    }
    true
}
