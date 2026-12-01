//! The check of the settings that the firmware leaves in UART10.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;

/// The settings of a firmware that transmits at 115200 baud from a 48 MHz
/// clock, 8N1 with the FIFOs on.
const FIRMWARE: Settings = Settings {
    integer_divisor: 26,
    fractional_divisor: 3,
    line_control: 0x70,
    control: 0x301,
};

#[test]
fn a_transmitting_8n1_line_is_accepted_whatever_its_divisors() {
    assert!(FIRMWARE.accepted());
    for (integer_divisor, fractional_divisor) in [(1, 0), (0xffff, 0x3f), (13, 1)] {
        let settings = Settings {
            integer_divisor,
            fractional_divisor,
            ..FIRMWARE
        };
        assert!(settings.accepted(), "{settings:?}");
    }
    // Without the FIFOs, or with the receiver off.
    for (line_control, control) in [(0x60, 0x301), (0x70, 0x101)] {
        let settings = Settings {
            line_control,
            control,
            ..FIRMWARE
        };
        assert!(settings.accepted(), "{settings:?}");
    }
}

#[test]
fn other_settings_are_refused() {
    let refused = [
        Settings {
            integer_divisor: 0,
            ..FIRMWARE
        },
        Settings {
            integer_divisor: 0x1_0000,
            ..FIRMWARE
        },
        Settings {
            fractional_divisor: 0x40,
            ..FIRMWARE
        },
        // The UART or its transmitter off.
        Settings {
            control: 0x300,
            ..FIRMWARE
        },
        Settings {
            control: 0x201,
            ..FIRMWARE
        },
        // 7 data bits, parity, two stop bits, a break.
        Settings {
            line_control: 0x50,
            ..FIRMWARE
        },
        Settings {
            line_control: 0x72,
            ..FIRMWARE
        },
        Settings {
            line_control: 0x78,
            ..FIRMWARE
        },
        Settings {
            line_control: 0x71,
            ..FIRMWARE
        },
    ];
    for settings in refused {
        assert!(!settings.accepted(), "{settings:?}");
    }
}

#[test]
fn ex4_the_settings_of_the_firmware_are_accepted_and_parity_is_not() {
    let firmware = Settings {
        integer_divisor: 26,
        fractional_divisor: 3,
        line_control: 0x70,
        control: 0x301,
    };
    assert!(firmware.accepted());
    let parity = Settings {
        line_control: 0x72,
        ..firmware
    };
    assert!(!parity.accepted());
}
