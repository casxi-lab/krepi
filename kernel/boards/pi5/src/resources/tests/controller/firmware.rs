//! The GIC-400 and the timer of the device-tree files of the Raspberry Pi
//! firmware, outside this repository: the vectors
//! `fdt-pi5-interrupts-firmware-1` and `-2` of the fdt contract. The tests
//! are ignored; each reads its files from the directory that an environment
//! variable names.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;
use crate::resources::tests::firmware::fixture;

/// Each file of `names` in the directory of `variable` gives the expected
/// interrupts.
fn check(variable: &str, names: &[&str]) {
    for name in names {
        let bytes = fixture(variable, name);
        assert_eq!(discover(&bytes).unwrap(), expected(), "{name}");
    }
}

#[test]
#[ignore = "reads the device-tree files of the firmware from KREPI_PI5_SOURCE_DTB_DIR"]
fn discovers_source_firmware_interrupts_without_resolving_dynamic_cma() {
    check(
        "KREPI_PI5_SOURCE_DTB_DIR",
        &["bcm2712-rpi-5-b.dtb", "bcm2712d0-rpi-5-b.dtb"],
    );
}

#[test]
#[ignore = "reads merged device-tree files from KREPI_PI5_VALIDATED_DTB_DIR"]
fn discovers_merged_firmware_interrupts_for_all_supported_profiles() {
    check(
        "KREPI_PI5_VALIDATED_DTB_DIR",
        &["c1.dtb", "d0.dtb", "d0-auto.dtb"],
    );
}
