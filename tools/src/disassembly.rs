//! The check that the return to EL0 of a kernel image switches the lower
//! tables without a TLB invalidation: the disassembly of `__el0_return`
//! must hold a write of `TTBR0_EL1` and an `ERET`, and no `TLBI`, as the
//! address-space contract keeps the translations of each ASID across its
//! switches, nor a call or a branch out of the routine, through which an
//! invalidation could run elsewhere.
//!
//! Feature: krepi.kernel.user-execution
//!
//! [`disassemble`] gives the text that the `llvm-objdump` of the pinned
//! toolchain, which [`symbolize::resolve_objdump`] finds, writes for the
//! routine with `-d --no-show-raw-insn --disassemble-symbols=__el0_return`
//! within the bounds of [`symbolize::bounded_command`];
//! [`switches_without_invalidation`] judges it.

use crate::Failure;
use crate::symbolize;
use std::ffi::OsStr;
use std::path::Path;

/// The routine of the arch crate that returns to EL0.
pub const ROUTINE: &str = "__el0_return";

/// The disassembly of [`ROUTINE`] in the ELF file `image`, with the
/// `llvm-objdump` of the toolchain that `root` pins.
pub fn disassemble(root: &Path, image: &Path) -> Result<String, Failure> {
    let tool = symbolize::resolve_objdump(root)?;
    let symbols = format!("--disassemble-symbols={ROUTINE}");
    let command = [
        tool.as_os_str(),
        OsStr::new("-d"),
        OsStr::new("--no-show-raw-insn"),
        OsStr::new(&symbols),
        image.as_os_str(),
    ];
    symbolize::bounded_command(
        &command,
        symbolize::TOOL_TIMEOUT,
        symbolize::MAX_TOOL_OUTPUT,
    )
}

/// The instructions of the disassembly `text`, each its mnemonic and its
/// operands in lowercase, after the label of [`ROUTINE`] and up to its
/// first `ERET`, which ends the routine: `llvm-objdump` gives the label
/// every instruction up to the next symbol, which can include code after
/// the routine whose symbol the link dropped, such as a weak default that
/// the image replaced.
fn instructions(text: &str) -> Vec<(String, String)> {
    let label = format!("<{ROUTINE}>:");
    let lines = text.lines().skip_while(|line| !line.ends_with(&label));
    let lines = lines.skip(1).take_while(|line| !line.trim().is_empty());
    let mut instructions: Vec<(String, String)> = (lines.filter_map(|line| line.split_once(':')))
        .map(|(_, rest)| {
            let mut fields = rest.split_whitespace();
            let mnemonic = fields.next().unwrap_or_default().to_ascii_lowercase();
            let operands = fields.collect::<Vec<_>>().join(" ").to_ascii_lowercase();
            (mnemonic, operands)
        })
        .collect();
    if let Some(end) = instructions
        .iter()
        .position(|(mnemonic, _)| mnemonic == "eret")
    {
        instructions.truncate(end + 1);
    }
    instructions
}

/// Whether the disassembly `text` of [`ROUTINE`] writes `TTBR0_EL1`, ends
/// in `ERET` and holds no `TLBI`, no call and no branch to a target out of
/// the routine.
pub fn switches_without_invalidation(text: &str) -> Result<(), Failure> {
    let instructions = instructions(text);
    let writes = (instructions.iter())
        .any(|(mnemonic, operands)| mnemonic == "msr" && operands.starts_with("ttbr0_el1,"));
    let returns = instructions
        .last()
        .is_some_and(|(mnemonic, _)| mnemonic == "eret");
    let invalidates = (instructions.iter()).any(|(mnemonic, _)| mnemonic == "tlbi");
    let leaves = (instructions.iter()).any(|(mnemonic, operands)| {
        let branch = ["b", "cbz", "cbnz", "tbz", "tbnz"].contains(&mnemonic.as_str())
            || mnemonic.starts_with("b.");
        ["bl", "blr", "br"].contains(&mnemonic.as_str())
            || (branch && !operands.contains(&format!("<{ROUTINE}")))
    });
    if instructions.is_empty() {
        Err(Failure::new(format!("the image has no {ROUTINE}")))
    } else if !writes || !returns {
        Err(Failure::new(format!(
            "{ROUTINE} does not write TTBR0_EL1 and end in ERET"
        )))
    } else if invalidates {
        Err(Failure::new(format!("{ROUTINE} invalidates the TLB")))
    } else if leaves {
        Err(Failure::new(format!(
            "{ROUTINE} calls or branches out of itself"
        )))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The disassembly of `__el0_return` in an image, as `llvm-objdump`
    /// writes it, with `extra` before its `ERET` and, after it, the halt of
    /// a weak default whose symbol the link dropped.
    fn text(extra: &str) -> String {
        format!(
            "\nimage.elf:\tfile format elf64-littleaarch64\n\nDisassembly of section .text:\n\n\
             0000000040206020 <__el0_return>:\n\
             40206020:      \tmsr\tTTBR0_EL1, x1\n\
             40206024:      \tisb\n\
             40206028:      \tadrp\tx3, 0x40288000 <OWNERSHIP+0x3398>\n\
             4020602c:      \tstr\tx0, [x3, #0xf8]\n\
             40206048:      \tmov\tsp, x2\n\
             40206088:      \tldp\tx0, x1, [x0]\n{extra}\
             4020608c:      \teret\n\
             40206090:      \tmsr\tDAIFSet, #0xf\n\
             40206094:      \twfe\n\
             40206098:      \tb\t0x40206090 <__el0_return+0x70>\n"
        )
    }

    #[test]
    fn the_return_switches_the_tables_without_an_invalidation() {
        assert_eq!(switches_without_invalidation(&text("")), Ok(()));
        let instructions = instructions(&text(""));
        assert_eq!(instructions.len(), 7);
        assert_eq!(
            instructions[0],
            ("msr".to_string(), "ttbr0_el1, x1".to_string())
        );
    }

    #[test]
    fn an_invalidation_or_a_missing_switch_fails() {
        let invalidated = text("40206088:      \ttlbi\taside1, x4\n");
        let failure = switches_without_invalidation(&invalidated).unwrap_err();
        assert_eq!(failure.0, "__el0_return invalidates the TLB");
        let unswitched = text("").replace("TTBR0_EL1", "TTBR1_EL1");
        assert!(switches_without_invalidation(&unswitched).is_err());
        let unreturned = text("").replace("eret", "ret");
        assert!(switches_without_invalidation(&unreturned).is_err());
        let later = text("").replace("\twfe", "\ttlbi\tvmalle1");
        assert_eq!(switches_without_invalidation(&later), Ok(()));
        let within = text("40206084:      \tb.ne\t0x40206024 <__el0_return+0x4>\n");
        assert_eq!(switches_without_invalidation(&within), Ok(()));
        for away in [
            "bl\t0x40200000 <kernel_main>",
            "blr\tx3",
            "cbz\tx0, 0x40200000 <halt>",
        ] {
            let failure = switches_without_invalidation(&text(&format!("40206084: \t{away}\n")));
            assert_eq!(
                failure.unwrap_err().0,
                "__el0_return calls or branches out of itself"
            );
        }
        let missing = "image.elf:\tfile format elf64-littleaarch64\n";
        let failure = switches_without_invalidation(missing).unwrap_err();
        assert_eq!(failure.0, "the image has no __el0_return");
    }
}
