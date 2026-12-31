//! Host tests of the steps of the link on a model of the registers.
//!
//! Feature: krepi.platform.pi5-pcie

extern crate std;

mod model;

use std::string::ToString;
use std::vec::Vec;

use super::*;
use model::{Event, Model};

/// The writes of the steps up to the bus numbers, in their order.
const SEQUENCE: &str = "\
    res:0=1 res:0=0 bri:18=1000 bri:1c=1000 roo:4064=0 roo:4304=0 \
    roo:4=0 roo:4044=0 \
    roo:402c=0 roo:40ac=0 roo:4034=0 roo:40b4=0 roo:403c=0 roo:40bc=0 \
    roo:40d4=0 roo:410c=0 roo:40dc=0 roo:4114=0 roo:40e4=0 roo:411c=0 \
    roo:40ec=0 roo:4124=0 roo:40f4=0 roo:412c=0 roo:40fc=0 roo:4134=0 \
    roo:4104=0 roo:413c=0 \
    roo:4080=ff roo:4084=0 roo:4070=fff0 roo:4088=ff roo:408c=0 roo:4074=fff0 \
    roo:4090=ff roo:4094=0 roo:4078=fff0 roo:4098=ff roo:409c=0 roo:407c=fff0 \
    roo:4410=ffffffff roo:4510=ffffffff \
    roo:4008=203480 roo:4dc=40 roo:1804=8 roo:43c=60400 roo:188=0 \
    roo:40a4=82000 roo:4170=ffffffff roo:40a8=b2d0000 roo:405c=aba0000 \
    roo:416c=3800 roo:40a0=0 roo:bc=0 \
    roo:1100=1f roo:1104=80001600 roo:1100=16 roo:1104=800050b9 \
    roo:1100=17 roo:1104=8000bda1 roo:1100=18 roo:1104=80000094 \
    roo:1100=19 roo:1104=800097b4 roo:1100=1b roo:1104=80005030 \
    roo:1100=1c roo:1104=80005030 roo:1100=1e roo:1104=80000007 roo:184c=12 \
    roo:4dc=42 roo:dc=2 roo:4304=0 roo:4064=4 roo:4f8=10 roo:4304=110000 \
    roo:18=10100";

/// Every register of a window, an inbound path or the MSI target, listed
/// apart from the code so that a bank which the code skips shows.
const WINDOWS: [u32; 33] = [
    0x402c, 0x4034, 0x403c, 0x40d4, 0x40dc, 0x40e4, 0x40ec, 0x40f4, 0x40fc, 0x4104, 0x40ac, 0x40b4,
    0x40bc, 0x410c, 0x4114, 0x411c, 0x4124, 0x412c, 0x4134, 0x413c, 0x4070, 0x4074, 0x4078, 0x407c,
    0x4080, 0x4088, 0x4090, 0x4098, 0x4084, 0x408c, 0x4094, 0x409c, 0x4044,
];

/// A value that leaves the register of [`WINDOWS`] at `offset` open.
fn open(offset: u32) -> u32 {
    if (0x4080..0x40a0).contains(&offset) && offset.is_multiple_of(8) {
        0
    } else {
        u32::MAX
    }
}

fn fail(model: &mut Model) -> Failure {
    bring_up(model).unwrap_err()
}

/// The state that a contained failure leaves.
fn assert_contained(model: &Model, failure: &Failure) {
    assert_eq!(failure.recovery, Recovery::HeldInReset, "{failure}");
    assert_eq!(model.root(0x4064) & 5, 0);
    assert_eq!(model.root(0x4) & 7, 0);
    assert_eq!(model.get(Block::Rescal, 0) & 1, 0);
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
    assert_eq!((endpoint.id, endpoint.command), (0x0001_1de4, 0x400));
    // The addresses of the firmware are recorded before they are cleared.
    assert_eq!(endpoint.bars, [0x41_0000, 0, 0x40_0000, 0, 0, 0]);
    assert_eq!((sysinfo.chip, sysinfo.platform), (0x2000_1927, 2));
    assert_eq!(sysinfo.masks, model.masks);
    for bar in 0..6 {
        assert_eq!(model.root(0x8010 + bar * 4), 0);
    }
    for (offset, value) in [
        (0x400c, 0),
        (0x4010, 0),
        (0x20, 0x1_fff2),
        (0x4304, 0x11_0000),
        // The status bits stay: no write clears them.
        (0x4, 0x10_0000),
        (0x8004, 0xf810_0400),
        (0xbc, 0x42_0000),
    ] {
        assert_eq!(model.root(offset), value, "{offset:#x}");
    }
    assert_eq!(model.reads(Block::Sysinfo), 2);
}

#[test]
fn the_writes_follow_the_sequence() {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    let writes = model.writes();
    let expected: Vec<&str> = SEQUENCE.split_whitespace().collect();
    assert_eq!(writes[..expected.len()], expected);
    let resets = |block: &str| writes.iter().filter(|w| w.starts_with(block)).count();
    assert_eq!((resets("bri"), resets("res")), (2, 2));
    // The PHY takes the address before the value.
    for (event, next) in model.events.iter().zip(&model.events[1..]) {
        if let Event::Write(Block::Root, 0x1100, _) = event {
            assert_eq!(*next, Event::Read(Block::Root, 0x1100));
        }
    }
    // RP1 has 100 ms from its reset to the first configuration access.
    let after = |event| model.events.iter().position(|e| *e == event).unwrap();
    let released = after(Event::Write(Block::Root, 0x4064, 4));
    let first = after(Event::Read(Block::Root, 0x8000));
    assert!(model.events[released..first].contains(&Event::Delay(100_000)));
}

#[test]
fn ex3_another_state_of_the_firmware_is_refused_without_a_write() {
    for (block, offset, value) in [
        (Block::BridgeReset, 0x20, 0x1000),
        (Block::Root, 0x0, u32::MAX),
        (Block::Root, 0x406c, 0x501),
        (Block::Root, 0x4068, 0xb0),
        (Block::Root, 0x4068, 0xc0),
        (Block::Root, 0x4064, 4),
        (Block::Root, 0x4064, 1),
        (Block::Root, 0x4, 4),
        (Block::Rescal, 0x0, 1),
    ] {
        let mut model = Model::new();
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
        assert!(model.writes().is_empty());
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
        failure.to_string(),
        "CASXI_PCIE_FAIL stage=Baseline error=Readback recovery=HeldInReset block=Root \
         offset=0x8018 value=0x00400000\n"
    );
    assert_contained(&model, &failure);
    assert_eq!(model.records.len(), 3);
}

#[test]
fn ex4_a_link_that_does_not_train_leaves_rp1_in_reset() {
    let mut model = Model::new();
    model.trains = false;
    let failure = fail(&mut model);
    assert_eq!(
        failure.to_string(),
        "CASXI_PCIE_FAIL stage=Training error=LinkDown recovery=HeldInReset block=Root \
         offset=0x4068 value=0x0001e080\n"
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
        (100_000, Recovery::HeldInReset),
    ] {
        let mut model = Model::new();
        model.stopped = Some(wait);
        let failure = fail(&mut model);
        assert_eq!((failure.error, failure.recovery), (Error::Timer, recovery));
        assert_eq!((model.root(0x4064), model.config_reads), (0, 0));
        assert_eq!(model.writes().is_empty(), recovery == Recovery::Untouched);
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
        (Block::Sysinfo, 4, 1, Chip),
        (Block::Sysinfo, 4, 3, Chip),
    ] {
        let mut model = Model::new();
        model.set(block, offset, value);
        let failure = fail(&mut model);
        assert_eq!(failure.error, error, "{offset:#x}");
        assert_contained(&model, &failure);
    }
}

#[test]
fn a_base_address_register_of_another_type_or_size_is_refused() {
    for (index, mask) in [
        (0, 0),
        (1, 0xffff_0000),
        (2, 0xfffd_0000),
        (3, 0xffff_f000),
        (1, 0xffc0_0008),
    ] {
        let mut model = Model::new();
        model.masks[index] = mask;
        // The type of the register shows in every read.
        model.set(Block::Root, 0x8010 + index as u32 * 4, mask & 0xf);
        let failure = fail(&mut model);
        assert_eq!(failure.error, Error::BarProfile, "{mask:#x}");
        assert_contained(&model, &failure);
        assert_eq!(model.reads(Block::Sysinfo), 0);
    }
}

#[test]
fn a_window_that_does_not_close_keeps_rp1_in_reset() {
    for offset in WINDOWS {
        let mut model = Model::new();
        model.set(Block::Root, offset, open(offset));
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
fn a_failed_containment_is_reported() {
    for stage in [None, Some(Stage::Contain)] {
        let mut model = Model::new();
        model.set(Block::Sysinfo, 0, 0);
        model.stuck = Some((stage, Block::Root, 0x4064));
        let failure = fail(&mut model);
        let expected = match stage {
            // The link never comes up, and RP1 stays in reset.
            None => (Error::Readback, Recovery::HeldInReset),
            Some(_) => (Error::Chip, Recovery::Failed),
        };
        assert_eq!((failure.error, failure.recovery), expected);
    }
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

#[test]
fn the_baseline_check_names_what_breaks_it() {
    let mut cases: Vec<(Block, u32, u32)> = WINDOWS
        .map(|offset| (Block::Root, offset, open(offset)))
        .to_vec();
    // An address of the firmware in one of the base address registers.
    cases.extend((0..6).map(|bar| (Block::Root, 0x8010 + bar * 4, 0x41_0000)));
    cases.extend([
        (Block::BridgeReset, 0x20, 0x1000),
        (Block::Rescal, 0x0, 1),
        (Block::Root, 0x4068, 0xf0),
        (Block::Root, 0x4064, 5),
        (Block::Root, 0xbc, 0x42_0100),
        (Block::Root, 0xbc, 0x42_0002),
        (Block::Root, 0xbc, 0x41_0000),
        (Block::Root, 0x9000, 0),
        (Block::Root, 0x18, 0x2_0100),
        (Block::Root, 0x4, 2),
        (Block::Root, 0x400c, 0x12_0000),
        (Block::Root, 0x4010, 0x42),
        (Block::Root, 0x20, 0xabf1_cef2),
        (Block::Root, 0x8004, 0x402),
        (Block::Root, 0x8004, 0),
    ]);
    for (block, offset, value) in cases {
        let mut model = Model::new();
        bring_up(&mut model).unwrap();
        model.set(block, offset, value);
        let mut session = Session {
            io: &mut model,
            stage: Stage::Close,
            touched: true,
            calibrating: false,
            last: None,
        };
        assert_eq!(
            session.check_baseline(),
            Err(Error::Baseline),
            "{offset:#x}"
        );
        let last = session.last.unwrap();
        assert_eq!(
            (last.block, last.offset, last.value),
            (block, offset, value)
        );
    }
}

#[test]
fn a_pending_system_error_stops_the_steps() {
    let mut model = Model::new();
    model.system_error = Some(Stage::Firmware);
    let failure = fail(&mut model);
    assert_eq!(failure.error, Error::InheritedSystemError);
    assert_eq!(failure.recovery, Recovery::Untouched);
    assert!(model.events.is_empty());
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
        assert_eq!(model.root(0x4064) & 4, 0);
    }
}

#[test]
fn the_records_have_their_forms() {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    let records: Vec<_> = model.records.iter().map(Record::to_string).collect();
    let baseline = "CASXI_CHECK name=pcie-baseline failures=0x0000000000000000\n";
    let firmware = "CASXI_PCIE_FIRMWARE reset=0x00000008 0000=0x271214e4 0004=0x00100000 \
         0008=0x00000000 0018=0x00000000 00bc=0x00420000 4008=0x00000000 4064=0x00000000 \
         4068=0x0001e080 406c=0x00000500 4304=0x00000000 0020=0xabf1cef2 4044=0x00000000 \
         outbound=0x00120000,0x00000042,0x00000000,";
    assert!(records[0].starts_with(firmware), "{}", records[0]);
    assert_eq!(records[0].matches(',').count(), 19 + 19);
    // A record longer than the console takes would stop the kernel.
    assert!(records[0].len() <= krepi_arch::console::RECORD_BYTES);
    assert_eq!(
        records[1..],
        [
            "CASXI_PCIE_LINK reset=0x00000008 calibration=0x00000001 status=0x0001e0b0 \
             link=0x0042 control=0x00000004 speed=2 width=4\n",
            "CASXI_RP1_BARS id=0x00011de4 class=0x02000002 header=0x00000000 command=0x0400 \
             bars=0x00410000,0x00000000,0x00400000,0x00000000,0x00000000,0x00000000\n",
            baseline,
            "CASXI_RP1_SYSINFO chip=0x20001927 platform=0x00000002 \
             masks=0xffffc000,0xffc00000,0xffff0000,0x00000000,0x00000000,0x00000000\n",
            baseline,
        ]
    );
}
