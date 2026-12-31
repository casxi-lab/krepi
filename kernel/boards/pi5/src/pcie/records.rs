//! The records of the link, in the forms that the contract of the boot
//! component lists.
//!
//! Feature: krepi.platform.pi5-pcie

use core::fmt;

use super::{Endpoint, Firmware, Link, Record, Sysinfo};

impl fmt::Display for Record {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Record::Firmware(firmware) => firmware.fmt(f),
            Record::Link(link) => link.fmt(f),
            Record::Endpoint(endpoint) => endpoint.fmt(f),
            Record::Baseline => {
                writeln!(f, "CASXI_CHECK name=pcie-baseline failures={:#018x}", 0)
            }
            Record::Sysinfo(sysinfo) => sysinfo.fmt(f),
            Record::Failure(stage, error, last) => {
                write!(f, "CASXI_PCIE_FAIL stage={stage:?} error={error:?}")?;
                if let Some(last) = last {
                    write!(
                        f,
                        " block={:?} offset={:#06x} value={:#010x}",
                        last.block, last.offset, last.value
                    )?;
                }
                writeln!(f)
            }
            Record::Containment { held, system_error } => writeln!(
                f,
                "CASXI_PCIE_CONTAINED held={} serror={}",
                u8::from(*held),
                u8::from(*system_error)
            ),
        }
    }
}

impl fmt::Display for Firmware {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CASXI_PCIE_FIRMWARE reset={:#010x}", self.reset)?;
        for (offset, word) in Firmware::OFFSETS.into_iter().zip(self.words) {
            write!(f, " {offset:04x}={word:#010x}")?;
        }
        write!(f, " outbound=")?;
        list(f, self.outbound.as_flattened())?;
        write!(f, " inbound=")?;
        list(f, self.inbound.as_flattened())?;
        writeln!(f)
    }
}

impl fmt::Display for Link {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "CASXI_PCIE_LINK reset={:#010x} calibration={:#010x} status={:#010x} link={:#06x} \
             control={:#010x} speed={} width={}",
            self.reset,
            self.calibration,
            self.status,
            self.link,
            self.control,
            self.link & 0xf,
            (self.link >> 4) & 0x3f
        )
    }
}

impl fmt::Display for Endpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CASXI_RP1_BARS id={:#010x} class={:#010x} header={:#010x} command={:#06x} bars=",
            self.id, self.class, self.header, self.command
        )?;
        list(f, &self.bars)?;
        writeln!(f)
    }
}

impl fmt::Display for Sysinfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CASXI_RP1_SYSINFO chip={:#010x} platform={:#010x} masks=",
            self.chip, self.platform
        )?;
        list(f, &self.masks)?;
        writeln!(f)
    }
}

/// Writes `words` with commas between them.
fn list(f: &mut fmt::Formatter<'_>, words: &[u32]) -> fmt::Result {
    for (index, word) in words.iter().enumerate() {
        let comma = if index == 0 { "" } else { "," };
        write!(f, "{comma}{word:#010x}")?;
    }
    Ok(())
}
