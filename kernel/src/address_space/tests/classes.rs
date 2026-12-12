//! The classes of the entries from EL0 and the causes of user faults:
//! every value of `EC` at vector 8, every fault status code of an
//! Instruction Abort and of a Data Abort, both values of `TI`, and vector 9.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The class and the cause that the two tables of the contract give for an
/// `EC` at vector 8 other than an abort or a trapped `WF*` instruction.
fn expected(class: u64) -> (Exception, Option<Cause>) {
    match class {
        0x15 => (Exception::Svc, None),
        0x22 => (Exception::PcAlignment, Some(Cause::Alignment)),
        0x26 => (Exception::SpAlignment, Some(Cause::Alignment)),
        0x18 => (Exception::TrappedAccess, Some(Cause::TrappedAccess)),
        0x3c => (Exception::Breakpoint, Some(Cause::Breakpoint)),
        0x00 => (Exception::Unknown, Some(Cause::Undefined)),
        _ => (Exception::Other, Some(Cause::Other)),
    }
}

/// The value of `ESR_EL1` with `EC` `class`, `IL` 1 and `iss`.
fn esr(class: u64, iss: u64) -> u64 {
    class << 26 | 1 << 25 | iss
}

/// Every `EC` at vector 8 falls in the class of the tables, with its cause;
/// `0x01`, `0x20` and `0x24` are checked with their fields below.
#[test]
fn every_exception_class_at_vector_8_has_its_class() {
    for class in 0..64 {
        if [0x01, 0x20, 0x24].contains(&class) {
            continue;
        }
        let got = classify(8, esr(class, 0));
        assert_eq!(got, Some(expected(class)), "EC {class:#x}");
        let iss = classify(8, esr(class, 0x1ff_ffff));
        assert_eq!(iss, Some(expected(class)), "EC {class:#x} with an ISS");
    }
    assert_eq!(expected(0x07), (Exception::Other, Some(Cause::Other)));
}

/// `EC` `0x24`: `DFSC` `0b0001xx` a translation fault, `0b0011xx` a
/// permission fault, `0b100001` an alignment fault and every other code
/// `Other`, with the bits of the `ISS` above the code ignored.
#[test]
fn every_data_fault_status_code_has_its_cause() {
    for code in 0..64 {
        let cause = match code {
            0b00_0100..=0b00_0111 => Cause::DataTranslation,
            0b00_1100..=0b00_1111 => Cause::DataPermission,
            0b10_0001 => Cause::Alignment,
            _ => Cause::Other,
        };
        for iss in [code, code | 1 << 6 | 1 << 24] {
            let got = classify(8, esr(0x24, iss));
            assert_eq!(
                got,
                Some((Exception::DataAbort, Some(cause))),
                "DFSC {code:#x}"
            );
        }
    }
}

/// `EC` `0x20`: `IFSC` `0b0001xx` a translation fault, `0b0011xx` a
/// permission fault and every other code, alignment among them, `Other`.
#[test]
fn every_instruction_fault_status_code_has_its_cause() {
    for code in 0..64 {
        let cause = match code {
            0b00_0100..=0b00_0111 => Cause::InstructionTranslation,
            0b00_1100..=0b00_1111 => Cause::InstructionPermission,
            _ => Cause::Other,
        };
        for iss in [code, code | 1 << 9] {
            let got = classify(8, esr(0x20, iss));
            let class = Exception::InstructionAbort;
            assert_eq!(got, Some((class, Some(cause))), "IFSC {code:#x}");
        }
    }
}

/// `EC` `0x01`: `TI` `0b00`, a trapped `WFI`, is `TrappedAccess`; every
/// other `TI` is `Other`.
#[test]
fn a_trapped_wfi_is_a_trapped_access_and_other_wait_traps_are_other() {
    let trapped = Some((Exception::TrappedAccess, Some(Cause::TrappedAccess)));
    assert_eq!(classify(8, esr(0x01, 0b00)), trapped);
    assert_eq!(classify(8, esr(0x01, 0b100)), trapped);
    for ti in [0b01, 0b10, 0b11] {
        let other = Some((Exception::Other, Some(Cause::Other)));
        assert_eq!(classify(8, esr(0x01, ti)), other, "TI {ti:#b}");
    }
}

/// Vector 9 is `Irq` with no cause, whatever `ESR_EL1` holds; a vector
/// other than 8 and 9 takes no entry from EL0.
#[test]
fn vector_9_is_an_irq_and_other_vectors_have_no_class() {
    for value in [0, esr(0x15, 0), u64::MAX] {
        assert_eq!(classify(9, value), Some((Exception::Irq, None)));
    }
    for vector in (0..16).filter(|vector| *vector != 8 && *vector != 9) {
        assert_eq!(classify(vector, esr(0x15, 0)), None, "vector {vector}");
    }
    assert_eq!(classify(u64::MAX, 0), None);
}

/// The bits of `ESR_EL1` above `EC`, `ISS2` among them, do not change the
/// class.
#[test]
fn the_bits_above_the_exception_class_are_ignored() {
    let high = 0xffff_ffff << 32;
    assert_eq!(
        classify(8, high | esr(0x15, 0)),
        Some((Exception::Svc, None))
    );
    let breakpoint = Some((Exception::Breakpoint, Some(Cause::Breakpoint)));
    assert_eq!(classify(8, high | esr(0x3c, 0x76)), breakpoint);
}
