//! The build script of the EL0 test harness: it gives the linker the link
//! script of the root programs when the crate is built for the bare-metal
//! target, and to the programs of children the same script with the start of the
//! image window, `IMAGE_BASE` of the ABI, in place of that of the root. Host
//! builds link with the host's own defaults.
//!
//! Feature: krepi.kernel.user-execution

/// The programs of children.
const CHILDREN: [&str; 2] = ["creation-child", "roles"];
/// The address of the root programs, as the link script writes it.
const ROOT: &str = "0x4000001000";

fn main() {
    println!("cargo::rerun-if-changed=link.ld");
    println!("cargo::rerun-if-changed=src/bin");
    let variable = |name| std::env::var(name).expect("Cargo sets it");
    if variable("CARGO_CFG_TARGET_OS") != "none" {
        return;
    }
    let root = variable("CARGO_MANIFEST_DIR") + "/link.ld";
    let child = variable("OUT_DIR") + "/child.ld";
    let script = std::fs::read_to_string(&root).expect("a readable script");
    assert_eq!(script.matches(ROOT).count(), 2, "the uses of the address");
    let script = script.replace(ROOT, &format!("{:#x}", krepi_abi::IMAGE_BASE));
    std::fs::write(&child, script).expect("OUT_DIR is writable");
    for program in std::fs::read_dir("src/bin").expect("a readable directory") {
        let program = program.expect("a readable directory").file_name();
        if let Some(name) = program.to_string_lossy().strip_suffix(".rs") {
            let in_window = CHILDREN.contains(&name);
            let script = if in_window { &child } else { &root };
            println!("cargo::rustc-link-arg-bin={name}=-T{script}");
        }
    }
}
