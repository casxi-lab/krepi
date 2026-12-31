//! A model of the registers that the link uses. It follows the writes as the
//! hardware does, as far as the steps depend on it, takes the faults that a
//! test sets, and panics on every access that could hang the CPU or let RP1
//! reach memory.
//!
//! Feature: krepi.platform.pi5-pcie

use std::collections::BTreeMap;
use std::string::String;
use std::vec::Vec;

use super::super::{Block, Io, Record, Stage};
use super::WINDOWS;

/// What the steps did, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Read(Block, u32),
    Write(Block, u32, u32),
    Delay(u32),
    Stage(Stage),
}

/// A register of the root complex that takes another value on its own, each
/// register with its offset and value.
#[derive(Clone, Copy)]
pub struct Disturbance {
    pub stage: Stage,
    /// The read of the step after which the other register changes.
    pub seen: (u32, u32),
    pub then: (u32, u32),
}

pub struct Model {
    words: BTreeMap<(u8, u32), u32>,
    pub events: Vec<Event>,
    pub records: Vec<Record>,
    stage: Stage,
    /// Whether the calibration finishes, the PHY answers and the link trains.
    pub calibrates: bool,
    pub answers: bool,
    pub trains: bool,
    /// Whether the root complex is a root port after its reset.
    pub root_port: bool,
    /// Whether the chip has the fix that the C1 stepping lacks.
    pub fixed: bool,
    /// What the base address registers of RP1 hold of a write.
    pub masks: [u32; 6],
    /// A register that drops the writes of one step, or of all.
    pub stuck: Option<(Option<Stage>, Block, u32)>,
    pub disturbed: Option<Disturbance>,
    /// The wait in which the counter stands still.
    pub stopped: Option<u32>,
    /// The reads of the configuration space so far, and the one of them, or
    /// of the registers of RP1, after which the link is down.
    pub config_reads: usize,
    pub last_config_read: Option<usize>,
    pub last_sysinfo_read: Option<u32>,
    /// The step from which on an SError is pending.
    pub system_error: Option<Stage>,
}

impl Model {
    /// The state that the firmware leaves, with every window open, a stale
    /// address of its own in each register of one and in two base address
    /// registers of RP1, and bits set that no step has to change.
    pub fn new() -> Self {
        let mut model = Model {
            words: BTreeMap::new(),
            events: Vec::new(),
            records: Vec::new(),
            stage: Stage::Firmware,
            calibrates: true,
            answers: true,
            trains: true,
            root_port: true,
            fixed: true,
            masks: [0xffff_c000, 0xffc0_0000, 0xffff_0000, 0, 0, 0],
            stuck: None,
            disturbed: None,
            stopped: None,
            config_reads: 0,
            last_config_read: None,
            last_sysinfo_read: None,
            system_error: None,
        };
        for (offset, index) in WINDOWS.into_iter().zip(0..) {
            model.set(Block::Root, offset, 0x1000_001f + (index << 20));
        }
        for (offset, value) in [
            (0x0, 0x2712_14e4),
            (0x4, 0x10_0140),
            (0x1c, 0x2000_e1d1),
            (0x20, 0xabf1_cef2),
            (0x24, 0x1ff1_1001),
            (0x28, 4),
            (0x2c, 7),
            (0xbc, 0x42_0000),
            (0xdc, 0x1_0000),
            (0x400c, 0x12_0000),
            (0x4010, 0x42),
            (0x4014, 0x34_0000),
            (0x4068, 0x1_e080),
            (0x406c, 0x500),
            (0x416c, 0x80),
            (0x8000, 0x0001_1de4),
            (0x8004, 0xf810_0147),
            (0x8008, 0x0200_0002),
            (0x8010, 0x41_0000),
            (0x8018, 0x40_0000),
            // A power management capability, then MSI and MSI-X, both off.
            (0x8034, 0x40),
            (0x8040, 0x4801),
            (0x8048, 0x0080_5005),
            (0x8050, 0x003c_0011),
            (0x803c, 0x1234_5600),
        ] {
            model.set(Block::Root, offset, value);
        }
        model.set(Block::BridgeReset, 0x20, 1 << 3);
        model.set(Block::Sysinfo, 0, 0x2000_1927);
        model.set(Block::Sysinfo, 4, 2);
        // The Ethernet controller raises its interrupt, which nobody enabled.
        model.set(Block::Interrupts, 0x108, 1 << 6);
        model
    }

    pub fn set(&mut self, block: Block, offset: u32, value: u32) {
        self.words.insert((block as u8, offset), value);
    }

    pub fn get(&self, block: Block, offset: u32) -> u32 {
        *self.words.get(&(block as u8, offset)).unwrap_or(&0)
    }

    pub fn root(&self, offset: u32) -> u32 {
        self.get(Block::Root, offset)
    }

    /// The writes as `<block>:<offset>=<value>`, the block by its first
    /// three letters, in hexadecimal, and the waits as `+<microseconds>`.
    pub fn trace(&self) -> Vec<String> {
        let step = |event: &Event| match *event {
            Event::Write(block, offset, value) => {
                let block = &std::format!("{block:?}").to_lowercase()[..3];
                Some(std::format!("{block}:{offset:x}={value:x}"))
            }
            Event::Delay(micros) => Some(std::format!("+{micros}")),
            _ => None,
        };
        self.events.iter().filter_map(step).collect()
    }

    pub fn written(&self) -> bool {
        let write = |event: &Event| matches!(event, Event::Write(..));
        self.events.iter().any(write)
    }

    pub fn delays(&self, micros: u32) -> usize {
        let wait = Event::Delay(micros);
        self.events.iter().filter(|event| **event == wait).count()
    }

    /// The link goes down on its own.
    pub fn lose_link(&mut self) {
        self.set(Block::Root, 0x4068, 0x1_e080);
    }

    pub fn reads(&self, block: Block) -> usize {
        let read = |event: &&Event| matches!(event, Event::Read(b, _) if *b == block);
        self.events.iter().filter(read).count()
    }

    /// `PCIE_STATUS` with the bits `up` of the link.
    fn status(&self, up: u32) -> u32 {
        0x1_e000 | u32::from(self.root_port) << 7 | up
    }

    fn up(&self) -> bool {
        self.root(0x4068) & 0x30 == 0x30
    }

    /// The rules of an access: the root complex answers only out of reset,
    /// the configuration space of RP1 only with the link up and RP1
    /// selected, and its registers only through the open window.
    fn check_access(&self, block: Block, offset: u32) {
        assert!(offset.is_multiple_of(4), "{block:?} {offset:#x}");
        match block {
            Block::Root => {
                assert_eq!(self.get(Block::BridgeReset, 0x20) & 0x1000, 0);
                assert!(offset < 0x9210);
                if (0x8000..0x9000).contains(&offset) {
                    assert!(self.up());
                    assert_eq!(self.root(0x9000), 0x10_0000);
                }
            }
            Block::BridgeReset => assert!(matches!(offset, 0x18 | 0x1c | 0x20)),
            Block::Rescal => assert!(matches!(offset, 0 | 8)),
            _ => {
                // Up to the limit of the window, in units of 1 MiB.
                let limit = match (block, offset) {
                    (Block::Sysinfo, 0 | 4) => 0,
                    (
                        Block::Interrupts,
                        0x8..0xfc | 0x108 | 0x10c | 0x808..0x8fc | 0xc08..0xcfc,
                    )
                    | (Block::GpioPads, 0x48 | 0x70) => 0x10_0000,
                    _ => panic!("access {block:?} {offset:#x}"),
                };
                assert!(self.up());
                for (offset, mask, bits) in [
                    (0x4, 7, 2),
                    (0x20, 0xfff0_fff0, limit),
                    (0x400c, u32::MAX, 0),
                    (0x4010, u32::MAX, 0),
                    (0x4070, 0xfff0_fff0, limit),
                    (0x4080, 0xff, 0x1f),
                    (0x4084, 0xff, 0x1f),
                    (0x8004, 7, 2),
                    (0x8010, u32::MAX, 0x41_0000),
                    (0x8014, u32::MAX, 0),
                    (0x8018, u32::MAX, 0x40_0000),
                ] {
                    assert_eq!(self.root(offset) & mask, bits, "{offset:#x}");
                }
            }
        }
    }

    /// RP1 out of reset has no way to memory.
    fn check_isolation(&self) {
        if self.root(0x4064) & 4 == 0 {
            return;
        }
        assert_eq!(self.root(0x4) & 5, 0);
        assert_eq!(self.root(0x4044) & 1, 0);
        for (index, offset) in WINDOWS[..20].iter().enumerate() {
            let mask = if index < 10 { 0x1f } else { 1 };
            assert_eq!(self.root(*offset) & mask, 0, "{offset:#x}");
        }
    }

    fn store(&mut self, block: Block, offset: u32, value: u32) {
        let old = self.get(block, offset);
        let value = match (block, offset) {
            (Block::BridgeReset, 0x18 | 0x1c) => {
                assert_eq!(value, 0x1000);
                let lines = self.get(block, 0x20) & !0x1000;
                let line = if offset == 0x18 { 0x1000 } else { 0 };
                self.set(Block::Root, 0x4068, self.status(0));
                return self.set(block, 0x20, lines | line);
            }
            (Block::Interrupts, 0x808..) => {
                let (register, bits) = (offset & 0xff, value & !4);
                let old = self.get(block, register);
                let set = offset < 0xc00;
                return self.set(block, register, if set { old | bits } else { old & !bits });
            }
            (Block::Rescal, _) => {
                assert_eq!(offset, 0);
                self.set(block, 8, u32::from(value & 1 != 0 && self.calibrates));
                value
            }
            (Block::Root, 0x1104) if self.answers => value & !(1 << 31),
            (Block::Root, 0x416c) if !self.fixed => value & !(1 << 12),
            (Block::Root, 0x4064) => {
                let up = if value & 4 != 0 && self.trains {
                    0x30
                } else {
                    0
                };
                self.set(block, 0x4068, self.status(up));
                value
            }
            (Block::Root, 0x8010..=0x8024) => {
                assert_eq!(self.root(0x8004) & 7, 0, "sized or moved while it decodes");
                let mask = self.masks[((offset - 0x8010) / 4) as usize];
                (value & mask & !0xf) | (mask & 0xf)
            }
            // The high half clears where 1 is written.
            (Block::Root, 0x4 | 0xbc | 0xdc | 0x8004) => {
                (old & !value & 0xffff_0000) | (value & 0xffff)
            }
            (Block::Root | Block::GpioPads, _) => value,
            _ => panic!("write {block:?} {offset:#x}"),
        };
        self.set(block, offset, value);
    }
}

impl Io for Model {
    fn read(&mut self, block: Block, offset: u32) -> u32 {
        self.events.push(Event::Read(block, offset));
        self.check_access(block, offset);
        let value = self.get(block, offset);
        let mut drop_link = false;
        if block == Block::Root && (0x8000..0x9000).contains(&offset) {
            self.config_reads += 1;
            drop_link = self.last_config_read == Some(self.config_reads);
        }
        if block == Block::Sysinfo {
            drop_link = self.last_sysinfo_read == Some(offset);
        }
        if drop_link {
            self.lose_link();
        }
        if let Some(Disturbance { stage, seen, then }) = self.disturbed
            && (stage, Block::Root, seen) == (self.stage, block, (offset, value))
        {
            self.set(Block::Root, then.0, then.1);
        }
        value
    }

    fn write(&mut self, block: Block, offset: u32, value: u32) {
        self.events.push(Event::Write(block, offset, value));
        self.check_access(block, offset);
        let stuck = self.stuck.is_some_and(|(stage, b, o)| {
            (b, o) == (block, offset) && stage.is_none_or(|stage| stage == self.stage)
        });
        if !stuck {
            self.store(block, offset, value);
            self.check_isolation();
        }
    }

    fn delay_us(&mut self, micros: u32) -> bool {
        self.events.push(Event::Delay(micros));
        self.stopped != Some(micros)
    }

    fn system_error_pending(&mut self) -> bool {
        self.system_error == Some(self.stage)
    }

    fn stage(&mut self, stage: Stage) {
        self.events.push(Event::Stage(stage));
        // An access of the containment may never return, so the failure is
        // recorded before it.
        if stage == Stage::Contain {
            assert!(matches!(self.records.last(), Some(Record::Failure(..))));
        }
        // A pending SError stays pending.
        if self.system_error == Some(self.stage) {
            self.system_error = Some(stage);
        }
        self.stage = stage;
    }

    fn record(&mut self, record: &Record) {
        self.records.push(*record);
    }
}
