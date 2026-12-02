//! The windows of the devices against a boot memory map of 128 MiB of RAM,
//! with the image, the tree and the firmware's region below the image.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;
use krepi_kernel::fdt::ReservedRegion;

const RAM: Span = Span {
    start: 0,
    size: 0x0800_0000,
};
const BOOT_IMAGE: Span = Span {
    start: 0x80000,
    size: 0x38000,
};
const BOOT_DTB: Span = Span {
    start: 0x200000,
    size: 80596,
};
const ATF: ReservedRegion = ReservedRegion {
    span: Span {
        start: 0,
        size: 0x80000,
    },
    no_map: true,
    reusable: false,
};

/// The windows of UART10 and of the distributor and the CPU interface of
/// the GIC-400.
const DEVICES: [Span; 3] = [
    Span {
        start: 0x10_7d00_1000,
        size: 0x1000,
    },
    Span {
        start: 0x10_7fff_9000,
        size: 0x1000,
    },
    Span {
        start: 0x10_7fff_a000,
        size: 0x2000,
    },
];

/// The three GPIO windows of bank 0 of the RP1 behind the PCIe bus, as the
/// prototype's RP1 link gave them from its CPU base `0x1f_0000_0000`: test
/// data that fills the list.
const RP1_GPIO: [Span; 3] = [
    Span {
        start: 0x1f_000d_0000,
        size: 0x1000,
    },
    Span {
        start: 0x1f_000e_0000,
        size: 0x4000,
    },
    Span {
        start: 0x1f_000f_0000,
        size: 0x1000,
    },
];

fn span(start: u64, size: u64) -> Span {
    Span { start, size }
}

fn plan() -> MemoryPlan {
    MemoryPlan::new(RAM, &[RAM], &[BOOT_IMAGE, BOOT_DTB], &[ATF]).unwrap()
}

#[test]
fn preserves_high_device_addresses_and_adjacent_gic_windows() {
    let devices = Devices::new(DEVICES, &plan()).unwrap();
    assert_eq!(devices.uart(), span(0x10_7d00_1000, 4096));
    assert_eq!(devices.regions()[2], span(0x10_7fff_a000, 8192));
}

#[test]
fn device_windows_must_be_valid_disjoint_and_bounded() {
    for (device, error) in [
        (span(0x10_7d00_1001, 4096), DeviceError::Alignment),
        (span(0x10_7d00_1000, 1), DeviceError::Alignment),
        (span(0x10_7d00_1000, 0), DeviceError::InvalidRange),
        (span(u64::MAX - 4095, 4096), DeviceError::Overflow),
        (span(0x10_7d00_1000, 0x11000), DeviceError::DeviceSize),
        (DEVICES[1], DeviceError::Overlap),
        (span(0x80000, 4096), DeviceError::Overlap),
    ] {
        assert_eq!(
            Devices::new([device, DEVICES[1], DEVICES[2]], &plan()).unwrap_err(),
            error
        );
    }
}

#[test]
fn devices_cannot_alias_ram_outside_the_managed_window() {
    let memory = MemoryPlan::new(RAM, &[RAM, DEVICES[0]], &[BOOT_IMAGE, BOOT_DTB], &[ATF]).unwrap();
    assert_eq!(
        Devices::new(DEVICES, &memory).unwrap_err(),
        DeviceError::Overlap
    );
}

#[test]
fn optional_controller_window_preserves_device_order_and_failure_is_atomic() {
    let memory = plan();
    let mut devices = Devices::new(DEVICES, &memory).unwrap();
    let before = devices.regions().to_vec();
    for (device, error) in [
        (span(0x1000120000, 0x9310), DeviceError::Alignment),
        (DEVICES[0], DeviceError::Overlap),
        (RAM, DeviceError::DeviceSize),
        (span(0x1000, 0x1000), DeviceError::Overlap),
    ] {
        assert_eq!(devices.add(device, &memory), Err(error));
        assert_eq!(devices.regions(), before);
    }
    let root = span(0x1000120000, 0xa000);
    devices.add(root, &memory).unwrap();
    assert_eq!(&devices.regions()[..3], before);
    assert_eq!(devices.regions()[3], root);
    assert_eq!(devices.uart(), before[0]);
    devices.add(span(0x1000119000, 4096), &memory).unwrap();
    devices.add(span(0x1001504000, 4096), &memory).unwrap();
    devices.add(span(0x1f00000000, 4096), &memory).unwrap();
    for region in RP1_GPIO {
        devices.add(region, &memory).unwrap();
    }
    devices.add(span(0x1f00108000, 4096), &memory).unwrap();
    for address in [0x1000fff000, 0x107d517000, 0x107d504000, 0x107d510000] {
        devices.add(span(address, 4096), &memory).unwrap();
    }
    let full = devices.regions().to_vec();
    assert_eq!(
        devices.add(span(0x2000000000, 4096), &memory),
        Err(DeviceError::Capacity)
    );
    assert_eq!(devices.regions().len(), 15);
    assert_eq!(devices.regions(), full);
}
