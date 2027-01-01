//! Host tests of the interrupts of RP1 on the model of its registers, which
//! panics on an access to RP1 with the link down or without the window, and
//! on one to a reserved register.
//!
//! Feature: krepi.platform.pi5-pcie

extern crate std;

use super::*;
use crate::pcie::tests::model::{Event, Model};
use crate::pcie::{Record, Recovery, Stage, bring_up, open};
use std::string::ToString;
use std::vec;
use std::vec::Vec;

/// The source of the pins 0 to 27.
const PINS: u32 = 0;

/// The last source, bit 28 of the second status word.
const LAST: u32 = 60;

/// The Ethernet controller, which krepi does not own; the model raises it.
const ETHERNET: u32 = 1 << 6;

/// A model with the link up at its baseline.
fn linked() -> Model {
    let mut model = Model::new();
    bring_up(&mut model).unwrap();
    model.events.clear();
    model.records.clear();
    model
}

/// What [`Interrupts::take`] makes of `model`.
fn take(model: &mut Model) -> Result<(), Error> {
    let mut rp1 = open(model).unwrap();
    Interrupts::take(&mut rp1).map(|_| ())
}

/// The writes to the interrupt registers.
fn writes(model: &Model) -> Vec<(u32, u32)> {
    let write = |event: &Event| match *event {
        Event::Write(Block::Interrupts, offset, value) => Some((offset, value)),
        _ => None,
    };
    model.events.iter().filter_map(write).collect()
}

/// The Ethernet controller and the pins raise their sources and only the
/// pins are enabled: only they interrupt.
#[test]
fn ex6_a_source_that_krepi_does_not_own_is_not_delivered() {
    assert_eq!(demultiplex([ETHERNET | 1, 0], 1), 1);
    let ends = (1 << 60) | 1;
    assert_eq!(demultiplex([ETHERNET | 1, 1 << 28], ends), ends);
}

/// Without an enabled source nothing interrupts, and with the pins enabled
/// the Ethernet controller alone does not.
#[test]
fn ex7_a_source_that_is_not_enabled_is_not_delivered() {
    for raw in [[u32::MAX; 2], [ETHERNET, 0], [1, 0], [0; 2]] {
        assert_eq!(demultiplex(raw, 0), 0);
    }
    assert_eq!(demultiplex([ETHERNET, 0], 1), 0);
    // Source 32 does not pass for source 0.
    assert_eq!(demultiplex([0, 1], 1), 0);
}

/// Raised sources of other owners, in both status words, neither keep the
/// kernel from its own nor are touched: every write names source 0.
#[test]
fn raw_inputs_of_others_neither_block_nor_are_acknowledged() {
    let mut model = linked();
    model.set(Block::Interrupts, 0x10c, 0x1fff_ffff);
    let mut rp1 = open(&mut model).unwrap();
    rp1.enter(Stage::Interrupts).unwrap();
    let mut interrupts = Interrupts::take(&mut rp1).unwrap();
    assert_eq!(rp1.config(0x04).unwrap() & 0x407, 0x402);
    interrupts.enable(&mut rp1, PINS).unwrap();
    assert_eq!(rp1.config(0x04).unwrap() & 0x407, 0x002);
    assert_eq!(rp1.config(0x3c).unwrap(), 0x1234_0100);
    let raw = interrupts.raw(&mut rp1).unwrap();
    assert_eq!((raw, interrupts.enabled()), ([ETHERNET, 0x1fff_ffff], 1));
    interrupts.check(&mut rp1).unwrap();
    interrupts.acknowledge(&mut rp1, PINS).unwrap();
    interrupts.disable(&mut rp1, PINS).unwrap();
    assert_eq!(rp1.config(0x04).unwrap() & 0x407, 0x402);
    assert_eq!(interrupts.enabled(), 0);
    rp1.close().unwrap();
    assert_eq!(
        writes(&model),
        [(0x808, 9), (0x808, 4), (0x808, 4), (0xc08, 9)]
    );
    let pad = |event: &Event| matches!(event, Event::Write(Block::GpioPads, ..));
    assert!(!model.events.iter().any(pad));
    assert_eq!(model.records, [Record::Baseline]);
    for stage in [Stage::Open, Stage::Interrupts, Stage::Close] {
        assert!(model.events.contains(&Event::Stage(stage)), "{stage:?}");
    }
}

/// The window opens from the baseline only, and an RP1 that masters the bus,
/// decodes I/O or no longer decodes memory does not get to signal INTx.
#[test]
fn another_state_than_the_baseline_is_refused() {
    let mut model = linked();
    model.set(Block::Root, 0x8010, 0x41_0000);
    let failure = open(&mut model).err().unwrap();
    assert_eq!(
        (failure.stage, failure.error),
        (Stage::Open, Error::Baseline)
    );
    assert_eq!(failure.recovery, Recovery::HeldInReset);
    let mut model = linked();
    let mut rp1 = open(&mut model).unwrap();
    for command in [0x406, 0x403, 0x400] {
        rp1.io().set(Block::Root, 0x8004, command);
        assert_eq!(rp1.signal_intx(true), Err(Error::Readback));
    }
}

/// An SError that becomes pending while the window opens or closes is seen.
#[test]
fn a_system_error_at_the_window_is_reported() {
    let mut model = linked();
    model.system_error = Some(Stage::Open);
    assert_eq!(open(&mut model).err().unwrap().error, Error::SystemError);
    let mut model = linked();
    let mut rp1 = open(&mut model).unwrap();
    rp1.io().system_error = Some(Stage::Close);
    assert_eq!(rp1.close().unwrap_err().error, Error::SystemError);
}

/// A message interrupt that is on, or a list of capabilities that is not
/// that of RP1, is refused before any write to the interrupt registers.
#[test]
fn message_interrupts_that_are_on_are_refused() {
    assert_eq!(take(&mut linked()), Ok(()));
    for (offset, value) in [
        (0x8048, 0x0081_5005),
        (0x8050, 0x803c_0011),
        // Without MSI-X, with two, with a list that has a loop, and with
        // pointers into the header and off a word.
        (0x8050, 0x003c_0009),
        (0x8040, 0x4811),
        (0x8040, 0x4a01),
        (0x8050, 0x003c_4811),
        (0x8050, 0x003c_4009),
        (0x8034, 0),
        (0x8034, 0x3c),
        (0x8034, 0x42),
    ] {
        let mut model = linked();
        // The header may read as a capability that would do.
        model.set(Block::Root, 0x803c, 0x11);
        model.set(Block::Root, offset, value);
        let result = take(&mut model);
        assert_eq!(
            result,
            Err(Error::MessageInterrupts),
            "{offset:#x}={value:#x}"
        );
        assert_eq!(writes(&model), []);
        assert_eq!(model.root(0x803c), 0x11);
    }
}

/// Each source that is enabled or under test is refused before the interrupt
/// pin is written, and so is, before a write, the use of a source that is
/// raised or waits for an acknowledgement.
#[test]
fn a_source_that_is_not_at_rest_is_refused() {
    for source in 0..=LAST {
        for bits in [1, 2] {
            let mut model = linked();
            model.set(Block::Interrupts, 8 + 4 * source, bits);
            assert_eq!(take(&mut model), Err(Error::Source), "{source}");
            assert_eq!(model.root(0x803c), 0x1234_5600);
        }
    }
    for (source, offset, value, error) in [
        (PINS, 0x108, 1, Error::Source),
        (PINS, 0x8, 8, Error::Readback),
        (LAST, 0x10c, 1 << 28, Error::Source),
    ] {
        let mut model = linked();
        model.set(Block::Interrupts, offset, value);
        let mut rp1 = open(&mut model).unwrap();
        let mut interrupts = Interrupts::take(&mut rp1).unwrap();
        assert_eq!(interrupts.enable(&mut rp1, source), Err(error));
        assert_eq!((interrupts.enabled(), writes(&model)), (0, Vec::new()));
    }
}

/// A write that does not hold shows, and the copy keeps a source that may be
/// enabled, so that it is still stopped.
#[test]
fn a_dropped_write_is_reported() {
    let mut model = linked();
    model.stuck = Some((None, Block::Root, 0x803c));
    assert_eq!(take(&mut model), Err(Error::Readback));
    let mut model = linked();
    model.stuck = Some((None, Block::Interrupts, 0x808));
    let mut rp1 = open(&mut model).unwrap();
    let mut interrupts = Interrupts::take(&mut rp1).unwrap();
    assert_eq!(interrupts.enable(&mut rp1, PINS), Err(Error::Readback));
    assert_eq!(interrupts.enabled(), 1);
}

/// A test build sets the pad of a pin and lets it settle. When that fails, the
/// record names the register that failed and comes before the pins are turned
/// off, for which RP1 still answers.
#[test]
fn a_failure_is_recorded_before_the_pins_go_off() {
    let mut model = linked();
    let mut rp1 = open(&mut model).unwrap();
    rp1.set(Block::GpioPads, 0x48, 0xc2).unwrap();
    rp1.delay(100).unwrap();
    rp1.io().stopped = Some(100);
    assert_eq!(rp1.delay(100), Err(Error::Timer));
    rp1.io().stuck = Some((None, Block::GpioPads, 0x48));
    let error = rp1.set(Block::GpioPads, 0x48, 0x42).unwrap_err();
    let failure = rp1.fail(error, |rp1| {
        assert_eq!(
            rp1.io().records[0].to_string(),
            "CASXI_PCIE_FAIL stage=Open error=Readback block=GpioPads offset=0x0048 \
             value=0x000000c2\n"
        );
        rp1.set(Block::GpioPads, 0x70, 0xc6).unwrap();
    });
    assert_eq!(failure.recovery, Recovery::HeldInReset);
    assert_eq!(model.records.len(), 2);
    assert_eq!(model.get(Block::GpioPads, 0x70), 0xc6);
}

/// The copy and the registers are held against each other, and a source that
/// stays raised or enabled shows; `change` is made once the pins are enabled.
#[test]
fn a_source_that_does_not_stop_is_reported() {
    let after = |change: fn(&mut Model)| {
        let mut model = linked();
        let mut rp1 = open(&mut model).unwrap();
        let mut interrupts = Interrupts::take(&mut rp1).unwrap();
        interrupts.enable(&mut rp1, PINS).unwrap();
        change(rp1.io());
        let results = [
            interrupts.check(&mut rp1),
            interrupts.acknowledge(&mut rp1, PINS),
            interrupts.disable(&mut rp1, PINS),
        ];
        (results, interrupts.enabled())
    };
    let raised = after(|model| model.set(Block::Interrupts, 0x108, ETHERNET | 1));
    let refused = Err(Error::Source);
    assert_eq!(raised, ([Ok(()), refused, refused], 0));
    // Only the bit of the acknowledged level stays.
    let stuck = after(|model| {
        model.set(Block::Interrupts, 0x8, 8);
        model.stuck = Some((None, Block::Interrupts, 0xc08));
    });
    assert_eq!(stuck, ([refused, Ok(()), Err(Error::Readback)], 1));
    let dropped = after(|model| model.set(Block::Interrupts, 0x8, 0));
    assert_eq!(dropped, ([refused, Ok(()), Ok(())], 0));
    let other = after(|model| model.set(Block::Interrupts, 0xf8, 1));
    assert_eq!(other, ([refused, Ok(()), refused], 0));
}

/// With the link down nothing accesses RP1, and the failure contains it.
#[test]
fn a_lost_link_ends_the_accesses_to_the_interrupts() {
    let mut model = linked();
    let mut rp1 = open(&mut model).unwrap();
    let mut interrupts = Interrupts::take(&mut rp1).unwrap();
    interrupts.enable(&mut rp1, PINS).unwrap();
    rp1.io().lose_link();
    rp1.io().events.clear();
    let down = Err(Error::LinkDown);
    assert_eq!(interrupts.raw(&mut rp1), Err(Error::LinkDown));
    assert_eq!(interrupts.check(&mut rp1), down);
    assert_eq!(interrupts.acknowledge(&mut rp1, PINS), down);
    assert_eq!(interrupts.disable(&mut rp1, PINS), down);
    let failure = rp1.fail(Error::LinkDown, |_| {});
    assert_eq!(failure.stage, Stage::Open);
    assert_eq!(failure.recovery, Recovery::HeldInReset);
    assert_eq!(
        (model.reads(Block::Interrupts), writes(&model)),
        (0, vec![])
    );
}
