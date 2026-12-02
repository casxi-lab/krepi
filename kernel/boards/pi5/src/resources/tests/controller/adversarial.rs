//! The refused descriptions of the GIC-400 and the timer: the vectors
//! `fdt-pi5-interrupts-adversarial-1` to `-8` of the fdt contract.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;

#[test]
fn rejects_wrong_board_and_root_cell_profile() {
    for (name, value) in [
        (
            "compatible",
            b"raspberrypi,4-model-b\0brcm,bcm2711\0".to_vec(),
        ),
        ("#address-cells", cells(&[1])),
        ("#size-cells", cells(&[1])),
        (
            "compatible",
            b"raspberrypi,5-model-b\0brcm,bcm2712".to_vec(),
        ),
    ] {
        let mut fixture = Fixture::default();
        put(&mut fixture.root, name, value);
        assert!(discover(&fixture.finish()).is_err(), "{name}");
    }
}

#[test]
fn rejects_disabled_gic_timer_and_ancestor() {
    for selected in 0..3 {
        let mut fixture = Fixture::default();
        let properties = match selected {
            0 => &mut fixture.gic,
            1 => &mut fixture.timer,
            _ => &mut fixture.bus,
        };
        put(properties, "status", b"disabled\0".to_vec());
        assert_eq!(discover(&fixture.finish()), Err(FdtError::BadProperty));
    }
}

#[test]
fn rejects_duplicate_compatible_nodes_and_duplicate_phandle_target() {
    for selected in 0..3 {
        let mut fixture = Fixture::default();
        fixture.extra.push(match selected {
            0 => fixture.gic.clone(),
            1 => fixture.timer.clone(),
            _ => vec![("phandle", cells(&[1]))],
        });
        assert_eq!(discover(&fixture.finish()), Err(FdtError::AmbiguousMapping));
    }
}

#[test]
fn rejects_unresolved_invalid_or_conflicting_interrupt_phandles() {
    for value in [
        cells(&[0]),
        cells(&[2]),
        cells(&[u32::MAX]),
        cells(&[1, 0]),
        vec![],
    ] {
        let mut fixture = Fixture::default();
        put(&mut fixture.timer, "interrupt-parent", value);
        assert!(discover(&fixture.finish()).is_err());
    }
    for value in [cells(&[0]), cells(&[u32::MAX]), cells(&[1, 0]), vec![]] {
        let mut fixture = Fixture::default();
        put(&mut fixture.gic, "phandle", value);
        assert!(discover(&fixture.finish()).is_err());
    }
    let mut fixture = Fixture::default();
    put(&mut fixture.gic, "linux,phandle", cells(&[2]));
    assert_eq!(discover(&fixture.finish()), Err(FdtError::BadProperty));
    let mut fixture = Fixture::default();
    remove(&mut fixture.root, "interrupt-parent");
    assert_eq!(discover(&fixture.finish()), Err(FdtError::MissingProperty));
}

#[test]
fn rejects_bad_gic_binding_and_missing_or_ambiguous_bus_translation() {
    for (name, value) in [
        ("#interrupt-cells", cells(&[2])),
        ("#interrupt-cells", cells(&[3, 0])),
        ("interrupt-controller", vec![1]),
        ("cpu-offset", cells(&[0x1000])),
        ("compatible", b"arm,gic-400\0arm,gic-v3\0".to_vec()),
        ("reg", cells(&[0x7fff9000, 0x1000, 0x7fffa000, 0x2000])),
        (
            "reg",
            cells(&[
                0x7fff9000, 0x1000, 0x7fff9000, 0x2000, 0x7fffc000, 0x2000, 0x7fffe000, 0x2000,
            ]),
        ),
    ] {
        let mut fixture = Fixture::default();
        put(&mut fixture.gic, name, value);
        assert!(discover(&fixture.finish()).is_err(), "{name}");
    }
    let mut fixture = Fixture::default();
    remove(&mut fixture.bus, "ranges");
    assert_eq!(discover(&fixture.finish()), Err(FdtError::Unmapped));
    let mut fixture = Fixture::default();
    put(
        &mut fixture.bus,
        "ranges",
        cells(&[0, 0x10, 0, 0x80000000, 0, 0x10, 0, 0x80000000]),
    );
    assert_eq!(discover(&fixture.finish()), Err(FdtError::AmbiguousMapping));
    let mut fixture = Fixture::default();
    put(&mut fixture.bus, "ranges", cells(&[0, 0, 0, 0x80000000]));
    assert_eq!(discover(&fixture.finish()), Err(FdtError::BadProperty));
}

#[test]
fn rejects_wrong_timer_type_number_trigger_cpu_mask_and_reserved_flag_bits() {
    for (cell, value) in [
        (3, 0),
        (3, 2),
        (4, 13),
        (4, 16),
        (5, 0x0f01),
        (5, 0x0f02),
        (5, 0x0f04),
        (5, 0x0f00),
        (5, 0x0e08),
        (5, 0x0008),
        (5, 0x1000f08),
        (5, 0x0f18),
    ] {
        let mut fixture = Fixture::default();
        let mut interrupts = [1, 13, 0x0f08, 1, 14, 0x0f08, 1, 11, 0x0f08, 1, 10, 0x0f08];
        interrupts[cell] = value;
        put(&mut fixture.timer, "interrupts", cells(&interrupts));
        assert_eq!(
            discover(&fixture.finish()),
            Err(FdtError::BadProperty),
            "{cell}:{value:#x}"
        );
    }
}

#[test]
fn rejects_unsupported_timer_descriptions_and_interrupt_nexus() {
    for (name, value) in [
        ("interrupts", cells(&[1, 14, 0x0f08])),
        ("interrupts", vec![]),
        ("interrupts-extended", cells(&[1, 1, 14, 0x0f08])),
        (
            "interrupt-names",
            b"phys\0virt\0hyp-phys\0hyp-virt\0".to_vec(),
        ),
        ("interrupt-map", vec![]),
        ("interrupt-map-mask", vec![]),
        (
            "compatible",
            b"arm,armv8-timer\0vendor,unknown-timer\0".to_vec(),
        ),
    ] {
        let mut fixture = Fixture::default();
        put(&mut fixture.timer, name, value);
        assert_eq!(
            discover(&fixture.finish()),
            Err(FdtError::BadProperty),
            "{name}"
        );
    }
}

#[test]
fn rejects_oversized_pi5_interrupt_handoff_tree() {
    let mut fixture = Fixture::default();
    put(
        &mut fixture.root,
        "padding",
        vec![0; HAND_OVER.max_blob_size as usize],
    );
    assert_eq!(discover(&fixture.finish()), Err(FdtError::LimitExceeded));
}
