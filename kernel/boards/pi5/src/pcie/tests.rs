//! Host tests of the steps of the link on a model of the registers.
//!
//! Feature: krepi.platform.pi5-pcie

extern crate std;

pub(crate) mod model;

use std::string::{String, ToString};
use std::vec::Vec;

use super::*;
use model::{Disturbance, Event, Model};

/// The writes and waits of the steps up to the bus numbers, in their order.
/// A window keeps the bits of its address.
const SEQUENCE: &str = "\
    +1 res:0=1 +100 res:0=0 bri:18=1000 +100 bri:1c=1000 +100 \
    roo:4064=0 roo:4304=0 +100 roo:4=140 roo:4044=1200001e \
    roo:402c=10000000 roo:40ac=10a0001e roo:4034=10100000 roo:40b4=10b0001e \
    roo:403c=10200000 roo:40bc=10c0001e roo:40d4=10300000 roo:410c=10d0001e \
    roo:40dc=10400000 roo:4114=10e0001e roo:40e4=10500000 roo:411c=10f0001e \
    roo:40ec=10600000 roo:4124=1100001e roo:40f4=10700000 roo:412c=1110001e \
    roo:40fc=10800000 roo:4134=1120001e roo:4104=10900000 roo:413c=1130001e \
    roo:4080=118000ff roo:4084=11c00000 roo:4070=ffff \
    roo:4088=119000ff roo:408c=11d00000 roo:4074=ffff \
    roo:4090=11a000ff roo:4094=11e00000 roo:4078=ffff \
    roo:4098=11b000ff roo:409c=11f00000 roo:407c=ffff \
    roo:4410=ffffffff roo:4510=ffffffff \
    roo:4008=203480 roo:4dc=40 roo:1804=8 roo:43c=60400 roo:188=0 \
    roo:40a4=82000 roo:4170=ffffffff roo:40a8=b2d0000 roo:405c=aba0000 \
    roo:416c=3800 roo:40a0=0 roo:bc=0 \
    roo:1100=1f roo:1104=80001600 +10 roo:1100=16 roo:1104=800050b9 +10 \
    roo:1100=17 roo:1104=8000bda1 +10 roo:1100=18 roo:1104=80000094 +10 \
    roo:1100=19 roo:1104=800097b4 +10 roo:1100=1b roo:1104=80005030 +10 \
    roo:1100=1c roo:1104=80005030 +10 roo:1100=1e roo:1104=80000007 +10 \
    +100 roo:184c=12 roo:4dc=42 roo:dc=2 roo:4304=0 roo:4064=4 +100000 \
    roo:4f8=10 roo:4304=110000 roo:18=10100";

/// Every register of a window, an inbound path or the MSI target, listed
/// apart from the code so that a bank which the code skips shows: the BARs
/// and the remap registers of the inbound windows, the base and limit of the
/// outbound ones, the high words of the bases and of the limits, the target.
const WINDOWS: [u32; 33] = [
    0x402c, 0x4034, 0x403c, 0x40d4, 0x40dc, 0x40e4, 0x40ec, 0x40f4, 0x40fc, 0x4104, 0x40ac, 0x40b4,
    0x40bc, 0x410c, 0x4114, 0x411c, 0x4124, 0x412c, 0x4134, 0x413c, 0x4070, 0x4074, 0x4078, 0x407c,
    0x4080, 0x4088, 0x4090, 0x4098, 0x4084, 0x408c, 0x4094, 0x409c, 0x4044,
];

fn text(records: &[Record]) -> String {
    records.iter().map(Record::to_string).collect()
}

/// The failure of a run, of which the last records say the same.
fn fail(model: &mut Model) -> Failure {
    let failure = bring_up(model).unwrap_err();
    let (records, recovery) = match model.records[..] {
        [ref records @ .., Record::Containment { held, system_error }] => {
            match (held, system_error) {
                (true, false) => (records, Recovery::HeldInReset),
                _ => (records, Recovery::Failed),
            }
        }
        ref records => (records, Recovery::Untouched),
    };
    let cause = Record::Failure(failure.stage, failure.error, failure.observation);
    assert_eq!((records.last(), recovery), (Some(&cause), failure.recovery));
    failure
}

/// The state that a contained failure leaves.
fn assert_contained(model: &Model, failure: &Failure) {
    assert_eq!(failure.recovery, Recovery::HeldInReset, "{failure:?}");
    assert_eq!(model.root(0x4064) & 5, 0);
    assert_eq!(model.get(Block::Rescal, 0) & 1, 0);
    assert_closed(model);
}

fn assert_closed(model: &Model) {
    assert_eq!(model.root(0x4) & 7, 0);
    for offset in [0x4070, 0x4074, 0x4078, 0x407c] {
        assert_eq!(model.root(offset) & 0xfff0_fff0, 0xfff0);
    }
}

#[test]
fn ex1_the_link_comes_up_and_leaves_the_baseline() {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    let stages: Vec<Stage> = model
        .events
        .iter()
        .filter_map(|event| match event {
            Event::Stage(stage) => Some(*stage),
            _ => None,
        })
        .collect();
    use Stage::*;
    let expected = [
        Firmware,
        Calibration,
        Reset,
        Host,
        Phy,
        Training,
        Endpoint,
        Baseline,
        Sysinfo,
        Close,
    ];
    assert_eq!(stages, expected);
    let [
        Record::Firmware(firmware),
        Record::Link(link),
        Record::Endpoint(endpoint),
        Record::Baseline,
        Record::Sysinfo(sysinfo),
        Record::Baseline,
    ] = model.records[..]
    else {
        panic!("{:?}", model.records)
    };
    assert_eq!(firmware.words[10], 0xabf1_cef2);
    assert_eq!(firmware.outbound[0][..2], [0x12_0000, 0x42]);
    assert_eq!((link.status, link.link, link.control), (0x1_e0b0, 0x42, 4));
    assert_eq!((link.reset, link.calibration), (8, 1));
    assert_eq!((endpoint.id, endpoint.command), (0x0001_1de4, 0x540));
    // The addresses of the firmware are recorded before they are cleared.
    assert_eq!(endpoint.bars, [0x41_0000, 0, 0x40_0000, 0, 0, 0]);
    assert_eq!((sysinfo.chip, sysinfo.platform), (0x2000_1927, 2));
    let masks = [0xffff_c000, 0xffc0_0000, 0xffff_0000, 0, 0, 0];
    assert_eq!(sysinfo.masks, masks);
    for bar in 0..6 {
        assert_eq!(model.root(0x8010 + bar * 4), 0);
    }
    for (offset, value) in [
        (0x400c, 0),
        (0x4010, 0),
        (0x20, 0x1_fff2),
        (0x4304, 0x11_0000),
        // The status bits stay: no write clears them, and no write changes
        // another command bit.
        (0x4, 0x10_0140),
        (0x8004, 0xf810_0540),
        (0xbc, 0x42_0000),
        (0xdc, 0x1_0002),
        // What the contract lists as not written.
        (0x1c, 0x2000_e1d1),
        (0x24, 0x1ff1_1001),
        (0x4014, 0x34_0000),
    ] {
        assert_eq!(model.root(offset), value, "{offset:#x}");
    }
    assert_eq!(model.reads(Block::Sysinfo), 2);
}

#[test]
fn the_writes_follow_the_sequence() {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    let trace = model.trace();
    let expected: Vec<&str> = SEQUENCE.split_whitespace().collect();
    assert_eq!(trace[..expected.len()], expected);
    let resets = |block: &str| trace.iter().filter(|w| w.starts_with(block)).count();
    assert_eq!((resets("bri"), resets("res")), (2, 2));
    // The PHY takes the address before the value.
    for (event, next) in model.events.iter().zip(&model.events[1..]) {
        if let Event::Write(Block::Root, 0x1100, _) = event {
            assert_eq!(*next, Event::Read(Block::Root, 0x1100));
        }
    }
}

/// Each bit of `mask`.
fn bits(mask: u32) -> impl Iterator<Item = u32> {
    (0..32)
        .map(|bit| 1 << bit)
        .filter(move |bit| mask & bit != 0)
}

/// Each bit that the firmware must leave as it is, changed alone.
#[test]
fn ex3_another_state_of_the_firmware_is_refused_without_a_write() {
    let cases = [
        (Block::BridgeReset, 0x20, 0x1000),
        (Block::Root, 0x0, u32::MAX),
        (Block::Root, 0x406c, u32::MAX),
        (Block::Root, 0x4068, 0xf0),
        (Block::Root, 0x4064, 5),
        (Block::Root, 0x4, 7),
        (Block::Rescal, 0x0, 1),
    ];
    for (block, offset, bit) in cases
        .into_iter()
        .flat_map(|(block, offset, mask)| bits(mask).map(move |bit| (block, offset, bit)))
    {
        let mut model = Model::new();
        let value = model.get(block, offset) ^ bit;
        model.set(block, offset, value);
        let failure = fail(&mut model);
        assert_eq!(failure.stage, Stage::Firmware);
        assert_eq!(failure.error, Error::Handoff);
        assert_eq!(failure.recovery, Recovery::Untouched);
        let last = failure.observation.unwrap();
        assert_eq!(
            (last.block, last.offset, last.value),
            (block, offset, value)
        );
        assert!(!model.written());
        if block == Block::BridgeReset {
            assert_eq!(model.reads(Block::Root), 0);
        }
    }
}

/// One of the base address registers of RP1 keeps the address of the
/// firmware although 0 was written.
#[test]
fn ex2_an_address_that_the_firmware_left_is_refused() {
    let mut model = Model::new();
    model.stuck = Some((None, Block::Root, 0x8018));
    let failure = fail(&mut model);
    assert_eq!(
        text(&model.records[3..]),
        "CASXI_PCIE_FAIL stage=Baseline error=Readback block=Root offset=0x8018 \
         value=0x00400000\nCASXI_PCIE_CONTAINED held=1 serror=0\n"
    );
    assert_contained(&model, &failure);
}

#[test]
fn ex4_a_link_that_does_not_train_leaves_rp1_in_reset() {
    let mut model = Model::new();
    model.trains = false;
    let failure = fail(&mut model);
    assert_eq!(
        text(&model.records[1..]),
        "CASXI_PCIE_FAIL stage=Training error=LinkDown block=Root offset=0x4068 \
         value=0x0001e080\nCASXI_PCIE_CONTAINED held=1 serror=0\n"
    );
    assert_contained(&model, &failure);
    assert_eq!((model.delays(5_000), model.config_reads), (20, 0));
}

#[test]
fn each_wait_is_bounded_and_ends_before_rp1_is_accessed() {
    for (calibrates, error, wait) in [(false, Error::Calibration, 100), (true, Error::Mdio, 10)] {
        let mut model = Model::new();
        model.calibrates = calibrates;
        model.answers = false;
        let failure = fail(&mut model);
        assert_eq!(failure.error, error);
        assert_contained(&model, &failure);
        assert_eq!((model.delays(wait), model.config_reads), (10, 0));
    }
}

#[test]
fn another_role_after_the_reset_is_refused() {
    let mut model = Model::new();
    model.root_port = false;
    let failure = fail(&mut model);
    assert_eq!(
        (failure.stage, failure.error),
        (Stage::Host, Error::Readback)
    );
    assert_eq!(failure.observation.unwrap().offset, 0x4068);
    assert_contained(&model, &failure);
}

#[test]
fn a_counter_that_stands_still_ends_the_step() {
    for (wait, recovery) in [
        (1, Recovery::Untouched),
        (10, Recovery::HeldInReset),
        (100, Recovery::HeldInReset),
        (5_000, Recovery::HeldInReset),
        (100_000, Recovery::HeldInReset),
    ] {
        let mut model = Model::new();
        model.stopped = Some(wait);
        model.trains = wait != 5_000;
        let failure = fail(&mut model);
        assert_eq!((failure.error, failure.recovery), (Error::Timer, recovery));
        assert_eq!((model.root(0x4064), model.config_reads), (0, 0));
        assert_eq!(model.written(), recovery != Recovery::Untouched);
    }
}

#[test]
fn another_device_or_link_is_refused() {
    use Error::*;
    for (block, offset, value, error) in [
        (Block::Root, 0x8000, u32::MAX, Identity),
        (Block::Root, 0x800c, 0x1_0000, Identity),
        (Block::Root, 0xbc, 0x41_0000, LinkProfile),
        (Block::Root, 0xbc, 0x22_0000, LinkProfile),
        (Block::Root, 0x8010, 0x41_0004, BarProfile),
        (Block::Sysinfo, 0, 0x1000_1927, Chip),
        (Block::Sysinfo, 0, u32::MAX, Chip),
        (Block::Sysinfo, 4, 0, Chip),
        (Block::Sysinfo, 4, 1, Chip),
        (Block::Sysinfo, 4, 3, Chip),
    ] {
        let mut model = Model::new();
        model.set(block, offset, value);
        let failure = fail(&mut model);
        assert_eq!(failure.error, error, "{offset:#x}");
        let last = Observation {
            block,
            offset,
            value,
        };
        assert_eq!(failure.observation, Some(last));
        assert_contained(&model, &failure);
    }
}

/// The failure names the register with the value that is refused, and the
/// record of the six registers is written before.
#[test]
fn a_base_address_register_of_another_type_or_size_is_refused() {
    for (index, mask, stage, value) in [
        (0, 0, Stage::Sysinfo, 0),
        (1, 0xffff_0000, Stage::Sysinfo, 0xffff_0000),
        (2, 0xfffd_0000, Stage::Sysinfo, 0xfffd_0000),
        (3, 0xffff_f000, Stage::Sysinfo, 0xffff_f000),
        // The type of the register shows in every read.
        (1, 0xffc0_0008, Stage::Endpoint, 8),
        (5, 4, Stage::Endpoint, 4),
    ] {
        let mut model = Model::new();
        model.masks[index] = mask;
        let offset = 0x8010 + index as u32 * 4;
        model.set(Block::Root, offset, mask & 0xf);
        let failure = fail(&mut model);
        let refused = (failure.stage, failure.error);
        assert_eq!(refused, (stage, Error::BarProfile), "{mask:#x}");
        let last = failure.observation.unwrap();
        assert_eq!((last.offset, last.value), (offset, value));
        assert!(matches!(model.records[2], Record::Endpoint(_)));
        assert_contained(&model, &failure);
        assert_eq!(model.reads(Block::Sysinfo), 0);
    }
}

#[test]
fn a_window_that_does_not_close_keeps_rp1_in_reset() {
    for offset in WINDOWS {
        let mut model = Model::new();
        model.stuck = Some((None, Block::Root, offset));
        let failure = fail(&mut model);
        assert_eq!(failure.stage, Stage::Host, "{offset:#x}");
        assert_eq!(failure.error, Error::Readback);
        assert_eq!(failure.recovery, Recovery::Failed);
        assert_eq!(failure.observation.unwrap().offset, offset);
        assert_eq!((model.root(0x4064) & 4, model.config_reads), (0, 0));
    }
}

#[test]
fn a_bridge_that_stays_in_reset_is_not_accessed() {
    // The model panics on an access to the root complex in reset.
    let mut model = Model::new();
    model.stuck = Some((None, Block::BridgeReset, 0x1c));
    let failure = fail(&mut model);
    assert_eq!(failure.stage, Stage::Reset);
    assert_eq!(failure.recovery, Recovery::Failed);
    assert_eq!(failure.observation.unwrap().offset, 0x20);
}

#[test]
fn a_failed_containment_is_reported_and_tries_every_part() {
    let failed = Record::Containment {
        held: false,
        system_error: false,
    };
    // RP1 does not return to its reset: the windows close all the same.
    let mut model = Model::new();
    model.set(Block::Sysinfo, 0, 0);
    model.stuck = Some((Some(Stage::Contain), Block::Root, 0x4064));
    assert_eq!(fail(&mut model).error, Error::Chip);
    assert_eq!(model.records.last(), Some(&failed));
    assert_eq!(model.root(0x4064) & 4, 4);
    assert_closed(&model);
    // A window stays open: the calibration stops all the same.
    let mut model = Model::new();
    model.calibrates = false;
    model.stuck = Some((None, Block::Root, 0x402c));
    assert_eq!(fail(&mut model).error, Error::Calibration);
    assert_eq!(model.records.last(), Some(&failed));
    assert_eq!(model.get(Block::Rescal, 0) & 1, 0);
    // RP1 never leaves its reset, so the containment holds.
    let mut model = Model::new();
    model.stuck = Some((None, Block::Root, 0x4064));
    let failure = fail(&mut model);
    assert_eq!(failure.error, Error::Readback);
    assert_contained(&model, &failure);
}

#[test]
fn a_root_port_of_four_lanes_keeps_the_width_of_its_phy() {
    let mut model = Model::new();
    model.set(Block::Root, 0x4dc, 0x40);
    bring_up(&mut model).unwrap();
    assert!(
        !model
            .trace()
            .iter()
            .any(|step| step.starts_with("roo:1804"))
    );
}

#[test]
fn the_stepping_decides_the_limit_of_requests() {
    for (fixed, value) in [(true, 0x3800), (false, 0x280f)] {
        let mut model = Model::new();
        model.fixed = fixed;
        bring_up(&mut model).unwrap();
        assert_eq!(model.root(0x416c), value);
    }
}

#[test]
fn a_lost_link_ends_the_accesses_to_rp1() {
    let mut whole = Model::new();
    bring_up(&mut whole).unwrap();
    for read in 1..whole.config_reads {
        let mut model = Model::new();
        model.last_config_read = Some(read);
        let failure = fail(&mut model);
        assert!(matches!(failure.error, Error::LinkDown | Error::Baseline));
        assert_contained(&model, &failure);
        assert_eq!(model.config_reads, read);
    }
    let mut model = Model::new();
    model.last_sysinfo_read = Some(0);
    let failure = fail(&mut model);
    assert_eq!(failure.error, Error::LinkDown);
    assert_contained(&model, &failure);
    assert_eq!(model.reads(Block::Sysinfo), 1);
}

#[test]
fn a_dropped_write_never_passes_for_the_baseline() {
    use Stage::*;
    let baseline = [0x8010, 0x400c, 0x4010, 0x20];
    let window = [0x4080, 0x4084, 0x4070, 0x20, 0x4, 0x8004, 0x8010, 0x8018];
    let close = [0x4, 0x4080, 0x4084, 0x4070, 0x20, 0x8004, 0x8010, 0x8018];
    let cases = (baseline.map(|offset| (Baseline, offset)).into_iter())
        .chain(window.map(|offset| (Sysinfo, offset)))
        .chain(close.map(|offset| (Close, offset)));
    for (stage, offset) in cases {
        let mut model = Model::new();
        model.stuck = Some((Some(stage), Block::Root, offset));
        let failure = fail(&mut model);
        assert_eq!(failure.stage, stage, "{offset:#x}");
        assert_contained(&model, &failure);
        let last = failure.observation.unwrap();
        assert_eq!(last.offset, offset, "{stage:?}");
        let reads = if stage == Close { 2 } else { 0 };
        assert_eq!(model.reads(Block::Sysinfo), reads);
    }
}

/// A register that changes after its last write was read back is found by the
/// check at the end of the step, in both baselines and before RP1 is read.
#[test]
fn a_register_that_changes_later_is_refused() {
    use Stage::*;
    // The last register that the step reads back, with its value.
    let closed = (0x20, 0x1_fff2);
    let opened = (0x8004, 0xf810_0542);
    for (stage, seen, offset, value) in [
        (Baseline, closed, 0x402c, 1),
        (Baseline, closed, 0x8010, 0x41_0000),
        (Close, closed, 0x410c, 1),
        (Close, closed, 0x8010, 0x41_0000),
        (Sysinfo, opened, 0x4, 3),
        (Sysinfo, opened, 0x4, 6),
        (Sysinfo, opened, 0x4044, 1),
        (Sysinfo, opened, 0x410c, 1),
        (Sysinfo, opened, 0x4074, 0),
    ] {
        let mut model = Model::new();
        model.disturbed = Some(Disturbance {
            stage,
            seen,
            then: (offset, value),
        });
        let failure = fail(&mut model);
        let error = match stage {
            Sysinfo => Error::Readback,
            _ => Error::Baseline,
        };
        assert_eq!((failure.stage, failure.error), (stage, error));
        let last = failure.observation.unwrap();
        assert_eq!((last.offset, last.value), (offset, value));
        assert_contained(&model, &failure);
        assert_eq!(
            model.reads(Block::Sysinfo),
            if stage == Close { 2 } else { 0 }
        );
    }
}

/// Each bit of the baseline that the contract fixes, changed alone.
#[test]
fn the_baseline_check_names_what_breaks_it() {
    let mut cases = std::vec![
        (Block::BridgeReset, 0x20, 0x1000),
        (Block::Rescal, 0x0, 1),
        (Block::Root, 0x4068, 0xf0),
        (Block::Root, 0x4064, 5),
        (Block::Root, 0xbc, 0x3ff_0103),
        (Block::Root, 0x18, 0xff_ffff),
        (Block::Root, 0x9000, u32::MAX),
        (Block::Root, 0x4, 7),
        (Block::Root, 0x400c, u32::MAX),
        (Block::Root, 0x4010, u32::MAX),
        (Block::Root, 0x20, 0xfff0_fff0),
        (Block::Root, 0x8004, 0x407),
    ];
    cases.extend((0..6).map(|bar| (Block::Root, 0x8010 + bar * 4, u32::MAX)));
    let masks = [(0..10, 0x1f), (10..20, 1), (20..24, 0xfff0_fff0)];
    for (range, mask) in masks.into_iter().chain([(24..32, 0xff), (32..33, 1)]) {
        cases.extend(
            WINDOWS[range]
                .iter()
                .map(|offset| (Block::Root, *offset, mask)),
        );
    }
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    for (block, offset, mask) in cases {
        let held = model.get(block, offset);
        for value in bits(mask).map(|bit| held ^ bit) {
            model.set(block, offset, value);
            let mut session = Session {
                io: &mut model,
                stage: Stage::Close,
                touched: true,
                calibrating: false,
                last: None,
            };
            let result = session.check_baseline();
            assert_eq!(result, Err(Error::Baseline), "{offset:#x} {value:#x}");
            let last = session.last.unwrap();
            let named = (last.block, last.offset, last.value);
            assert_eq!(named, (block, offset, value));
            model.set(block, offset, held);
        }
    }
}

#[test]
fn a_pending_system_error_stops_the_steps() {
    let mut model = Model::new();
    model.system_error = Some(Stage::Firmware);
    let failure = fail(&mut model);
    assert_eq!(failure.recovery, Recovery::Untouched);
    assert_eq!(
        text(&model.records),
        "CASXI_PCIE_FAIL stage=Firmware error=InheritedSystemError\n"
    );
    assert!(model.events.is_empty());
    // One that the containment raises shows in its record alone.
    let mut model = Model::new();
    model.trains = false;
    model.system_error = Some(Stage::Contain);
    let failure = fail(&mut model);
    let contained = "CASXI_PCIE_CONTAINED held=1 serror=1\n";
    assert_eq!(failure.error, Error::LinkDown);
    assert_eq!(text(&model.records[2..]), contained);
    use Stage::*;
    for stage in [
        Calibration,
        Reset,
        Host,
        Phy,
        Training,
        Endpoint,
        Baseline,
        Sysinfo,
        Close,
    ] {
        let mut model = Model::new();
        model.system_error = Some(stage);
        let failure = fail(&mut model);
        assert_eq!((failure.stage, failure.error), (stage, Error::SystemError));
        // It stays pending, so the boot must not go on.
        assert_eq!(failure.recovery, Recovery::Failed);
        assert_eq!(text(&model.records[model.records.len() - 1..]), contained);
        assert_eq!(model.root(0x4064) & 4, 0);
    }
}

#[test]
fn the_records_have_their_forms() {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    let records: Vec<_> = model.records.iter().map(Record::to_string).collect();
    let baseline = "CASXI_CHECK name=pcie-baseline failures=0x0000000000000000\n";
    // A record longer than the console takes would stop the kernel.
    assert!(records[0].len() < krepi_arch::console::RECORD_BYTES);
    assert_eq!(
        records,
        [
            "CASXI_PCIE_FIRMWARE reset=0x00000008 0000=0x271214e4 0004=0x00100140 \
             0008=0x00000000 0018=0x00000000 00bc=0x00420000 4008=0x00000000 \
             4064=0x00000000 4068=0x0001e080 406c=0x00000500 4304=0x00000000 \
             0020=0xabf1cef2 4044=0x1200001f 001c=0x2000e1d1 0024=0x1ff11001 \
             0028=0x00000004 002c=0x00000007 \
             outbound=0x00120000,0x00000042,0x1140001f,0x1180001f,0x11c0001f,\
             0x00340000,0x00000000,0x1150001f,0x1190001f,0x11d0001f,\
             0x00000000,0x00000000,0x1160001f,0x11a0001f,0x11e0001f,\
             0x00000000,0x00000000,0x1170001f,0x11b0001f,0x11f0001f \
             inbound=0x1000001f,0x10a0001f,0x1010001f,0x10b0001f,\
             0x1020001f,0x10c0001f,0x1030001f,0x10d0001f,\
             0x1040001f,0x10e0001f,0x1050001f,0x10f0001f,\
             0x1060001f,0x1100001f,0x1070001f,0x1110001f,\
             0x1080001f,0x1120001f,0x1090001f,0x1130001f\n",
            "CASXI_PCIE_LINK reset=0x00000008 calibration=0x00000001 status=0x0001e0b0 \
             link=0x0042 control=0x00000004 speed=2 width=4\n",
            "CASXI_RP1_BARS id=0x00011de4 class=0x02000002 header=0x00000000 command=0x0540 \
             bars=0x00410000,0x00000000,0x00400000,0x00000000,0x00000000,0x00000000\n",
            baseline,
            "CASXI_RP1_SYSINFO chip=0x20001927 platform=0x00000002 \
             masks=0xffffc000,0xffc00000,0xffff0000,0x00000000,0x00000000,0x00000000\n",
            baseline,
        ]
    );
}
