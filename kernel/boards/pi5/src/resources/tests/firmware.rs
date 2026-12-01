//! The kernel resources of the device-tree files of the Raspberry Pi
//! firmware merged with the overlays of a boot configuration, outside this
//! repository: the assertions of the vector `fdt-pi5-firmware-2` of the fdt
//! contract on the Pi 5 board support. The test is ignored; it reads its
//! files from the directory that an environment variable names.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;
use std::{env, fs::File, io::Read, path::PathBuf};

/// The address of the tree in the boot configuration of the merged trees.
const FIXTURE_DTB: u64 = 0x200000;

/// The image of the merged trees.
const FIXTURE_IMAGE: Span = Span {
    start: 0x80000,
    size: 0x80000,
};

/// The bytes of the file `name` of the directory that `variable` names, of
/// 40 bytes to the `max_blob_size` of the hand-over profile.
pub(crate) fn fixture(variable: &str, name: &str) -> Vec<u8> {
    let directory = env::var_os(variable)
        .unwrap_or_else(|| panic!("{variable} must name the directory of the device-tree files"));
    let path = PathBuf::from(directory).join(name);
    let file = File::open(&path)
        .unwrap_or_else(|error| panic!("cannot open fixture {}: {error}", path.display()));
    let mut bytes = Vec::new();
    file.take(HAND_OVER.max_blob_size + 1)
        .read_to_end(&mut bytes)
        .unwrap_or_else(|error| panic!("cannot read fixture {}: {error}", path.display()));
    assert!(
        (40..=HAND_OVER.max_blob_size as usize).contains(&bytes.len()),
        "invalid fixture size for {}",
        path.display(),
    );
    bytes
}

/// The placeholder RAM of a merged tree is below 4 GiB, so the resources
/// hold no page above it.
#[test]
#[ignore = "reads merged device-tree files from KREPI_PI5_VALIDATED_DTB_DIR"]
fn merged_firmware_preserves_placeholder_ram_and_boot_exclusions() {
    for name in ["c1.dtb", "d0.dtb", "d0-auto.dtb"] {
        let bytes = fixture("KREPI_PI5_VALIDATED_DTB_DIR", name);
        let tree = Fdt::parse(&bytes).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let kernel = Resources::discover(tree, FIXTURE_DTB, FIXTURE_IMAGE)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        assert_eq!(kernel.devices.uart().start, 0x10_7d00_1000, "{name}");
        assert_eq!(kernel.devices.regions()[1].start, 0x10_7fff_9000, "{name}");
        assert_eq!(
            kernel.high_page, None,
            "placeholder RAM must not invent high memory"
        );
    }
}
