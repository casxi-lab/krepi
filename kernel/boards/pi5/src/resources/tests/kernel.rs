//! The kernel resources of a tree with the three RAM ranges of the 8 GB
//! model, UART10 and a GIC-400, and of the trees that change one of them;
//! the vectors `fdt-pi5-kernel-1` to `-3` of the fdt contract.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;

/// The kernel tree, changed as `change` names: `disabled-bus`,
/// `missing-uart`, `wrong-uart`, `wrong-window` or `disabled-uart`, or
/// unchanged for any other text.
pub(crate) fn kernel_tree(change: &str) -> Vec<u8> {
    let mut b = root();
    b.cells("interrupt-parent", &[1]);
    ram(
        &mut b,
        &[
            0, 0, 0, 0x3fc00000, 0, 0x40000000, 0, 0xc0000000, 1, 0, 1, 0,
        ],
    );
    b.reservations.push(Span::new(0, 0x80000).unwrap());
    b.begin("soc@107c000000");
    b.cells("#address-cells", &[1]);
    b.cells("#size-cells", &[1]);
    b.cells("ranges", &[0, 0x10, 0, 0x80000000]);
    if change == "disabled-bus" {
        b.property("status", b"disabled\0");
    }
    if change != "missing-uart" {
        b.begin("serial@7d001000");
        b.property(
            "compatible",
            if change == "wrong-uart" {
                b"arm,other\0"
            } else {
                b"arm,pl011\0"
            },
        );
        b.cells(
            "reg",
            if change == "wrong-window" {
                &[0x7d001000, 0x1000]
            } else {
                &[0x7d001000, 0x200]
            },
        );
        if change == "disabled-uart" {
            b.property("status", b"disabled\0");
        }
        b.end();
    }
    b.begin("interrupt-controller@7fff9000");
    b.property("compatible", b"arm,gic-400\0");
    b.property("interrupt-controller", &[]);
    b.cells("#interrupt-cells", &[3]);
    b.cells("phandle", &[1]);
    b.cells(
        "reg",
        &[
            0x7fff9000, 0x1000, 0x7fffa000, 0x2000, 0x7fffc000, 0x2000, 0x7fffe000, 0x2000,
        ],
    );
    b.end();
    b.end();
    b.begin("timer");
    b.property("compatible", b"arm,armv8-timer\0");
    b.cells(
        "interrupts",
        &[1, 13, 0xf08, 1, 14, 0xf08, 1, 11, 0xf08, 1, 10, 0xf08],
    );
    b.end();
    finish(b)
}

#[test]
fn full_kernel_resources_preserve_high_memory_and_actual_device_windows() {
    let bytes = kernel_tree("");
    let result = Resources::discover(Fdt::parse(&bytes).unwrap(), DTB, IMAGE).unwrap();
    assert_eq!(result.memory.ram().len(), 3);
    assert_eq!(result.devices.regions()[0].start, 0x107d001000);
    assert_eq!(result.devices.regions()[1].start, 0x107fff9000);
    assert_eq!(result.devices.regions()[2].size, 0x2000);
    assert_eq!(result.high_page.unwrap().start, 0x1_0000_0000);
}

#[test]
fn kernel_rejects_missing_disabled_or_incompatible_uart_handoff() {
    for change in [
        "missing-uart",
        "wrong-uart",
        "wrong-window",
        "disabled-uart",
        "disabled-bus",
    ] {
        let bytes = kernel_tree(change);
        assert_eq!(
            Resources::discover(Fdt::parse(&bytes).unwrap(), DTB, IMAGE).unwrap_err(),
            if change == "disabled-bus" {
                Error::Fdt(FdtError::BadProperty)
            } else {
                Error::Uart
            },
            "{change}"
        );
    }
}

/// The prototype also refused a tree 8 bytes above its fixed address; the
/// board takes the address that the firmware passes and compares it with no
/// constant, so that case does not apply, and the three images remain.
#[test]
fn kernel_rejects_wrong_dtb_and_image_colliding_with_its_buffer() {
    let bytes = kernel_tree("");
    let tree = Fdt::parse(&bytes).unwrap();
    for image in [
        Span {
            start: 0x80000,
            size: 0xf80001,
        },
        Span {
            start: 0x81000,
            size: 0x20000,
        },
        Span {
            start: 0x80000,
            size: 0,
        },
    ] {
        assert_eq!(
            Resources::discover(tree, DTB, image).unwrap_err(),
            Error::Handoff,
            "{image:?}"
        );
    }
}
