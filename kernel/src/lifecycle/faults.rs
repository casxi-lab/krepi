//! The record of a user fault: its value, made from what `address_space` gives of an
//! exception, and its form in the record of a process.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::{Fault, FaultRecord};
use crate::address_space::{Cause, Exception};

/// Bit 0 of the flags: the record holds the bits of `EC`.
const HAS_CLASS: u8 = 1;

/// Bit 1 of the flags: the record holds an address.
const HAS_ADDRESS: u8 = 2;

/// The record of a slot without a fault.
pub(super) const NO_FAULT: Fault = Fault {
    cause: 0,
    flags: 0,
    ec: 0,
    address: 0,
};

/// `fault_record(exception, cause, esr, far)`: the record of the user fault to which
/// `address_space::classify` gives the class and the cause, with `ESR_EL1` and `FAR_EL1`
/// of its entry. It has an answer for every argument. The record of a saved context that
/// `validate` refuses is no exception, so its caller writes
/// [`FaultRecord::RefusedContext`] itself.
// No composer calls it yet.
#[allow(dead_code)]
pub(crate) fn fault_record(exception: Exception, cause: Cause, esr: u64, far: u64) -> FaultRecord {
    match cause {
        Cause::DataTranslation => FaultRecord::DataTranslation(far),
        Cause::DataPermission => FaultRecord::DataPermission(far),
        Cause::InstructionTranslation => FaultRecord::InstructionTranslation(far),
        Cause::InstructionPermission => FaultRecord::InstructionPermission(far),
        Cause::Alignment => alignment(exception, far),
        Cause::Undefined => FaultRecord::Undefined,
        Cause::TrappedAccess => FaultRecord::TrappedAccess(class_bits(esr)),
        Cause::Breakpoint => FaultRecord::Breakpoint,
        Cause::Other => FaultRecord::Other(class_bits(esr)),
    }
}

/// The bits of `EC` of a syndrome, bits 26 to 31.
fn class_bits(esr: u64) -> u8 {
    ((esr >> 26) & 0x3f) as u8
}

/// The record of an alignment fault by the class of its exception: a data access and
/// the program counter have an address, and the stack pointer, as every class without
/// an alignment fault, has none.
fn alignment(exception: Exception, far: u64) -> FaultRecord {
    match exception {
        Exception::DataAbort => FaultRecord::DataAlignment(far),
        Exception::PcAlignment => FaultRecord::PcAlignment(far),
        Exception::SpAlignment
        | Exception::Svc
        | Exception::InstructionAbort
        | Exception::TrappedAccess
        | Exception::Breakpoint
        | Exception::Unknown
        | Exception::Other
        | Exception::Irq => FaultRecord::SpAlignment,
    }
}

/// The form of a record in the slot of a process, whose cause has the value of the
/// table of user faults of the address-space contract.
pub(super) fn stored(record: FaultRecord) -> Fault {
    match record {
        FaultRecord::DataTranslation(address) => addressed(1, 0x24, address),
        FaultRecord::DataPermission(address) => addressed(2, 0x24, address),
        FaultRecord::InstructionTranslation(address) => addressed(3, 0x20, address),
        FaultRecord::InstructionPermission(address) => addressed(4, 0x20, address),
        FaultRecord::DataAlignment(address) => addressed(5, 0x24, address),
        FaultRecord::PcAlignment(address) => addressed(5, 0x22, address),
        FaultRecord::SpAlignment => classed(5, 0x26),
        FaultRecord::Undefined => classed(6, 0x00),
        FaultRecord::TrappedAccess(ec) => classed(7, ec),
        FaultRecord::Breakpoint => classed(8, 0x3c),
        FaultRecord::Other(ec) => classed(9, ec),
        FaultRecord::RefusedContext => Fault {
            cause: 9,
            flags: 0,
            ec: 0,
            address: 0,
        },
    }
}

/// The form of a record with the bits of `EC` and an address.
fn addressed(cause: u8, ec: u8, address: u64) -> Fault {
    Fault {
        cause,
        flags: HAS_CLASS | HAS_ADDRESS,
        ec,
        address,
    }
}

/// The form of a record with the bits of `EC` alone.
fn classed(cause: u8, ec: u8) -> Fault {
    Fault {
        cause,
        flags: HAS_CLASS,
        ec,
        address: 0,
    }
}
