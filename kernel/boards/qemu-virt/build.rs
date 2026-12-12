//! The build script of the QEMU virt crate: it gives the linker the link
//! script of the images when the crate is built for the bare-metal target,
//! to the default image and to the test images, the examples of the crate.
//! A test image is entered at its own `krepi_test_entry`, which is
//! `_start` or, on the machine with EL2, an entry that drops to EL1 before
//! it. Host builds link with the host's own defaults.
//!
//! The script also gives each test image its boot bundle,
//! `<image>.bundle` in `OUT_DIR`: it writes the file empty for each example
//! of the crate, so that every image builds, and then copies there the
//! bundles of the directory that `KREPI_BUNDLES` names, which the QEMU boot
//! suite and `cargo xtask image` build, one for each program of the EL0
//! test harness. An image whose bundle stays empty refuses to boot.
//!
//! Feature: krepi.platform.qemu-virt-boot

use std::path::{Path, PathBuf};

/// The files of `directory` with the extension `extension`.
fn files(directory: &Path, extension: &str) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(directory).expect("a readable directory");
    let paths = entries.map(|entry| entry.expect("a readable directory").path());
    paths
        .filter(|path| path.extension().is_some_and(|found| found == extension))
        .collect()
}

fn main() {
    println!("cargo::rerun-if-changed=link.ld");
    println!("cargo::rerun-if-changed=examples");
    println!("cargo::rerun-if-env-changed=KREPI_BUNDLES");
    let output = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    for example in files(Path::new("examples"), "rs") {
        let name = example.file_stem().expect("a file name").to_string_lossy();
        std::fs::write(output.join(format!("{name}.bundle")), []).expect("OUT_DIR is writable");
    }
    if let Some(bundles) = std::env::var_os("KREPI_BUNDLES") {
        println!("cargo::rerun-if-changed={}", Path::new(&bundles).display());
        for bundle in files(Path::new(&bundles), "bundle") {
            let name = bundle.file_name().expect("a file name");
            std::fs::copy(&bundle, output.join(name)).expect("the bundles are readable");
        }
    }
    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if target_os == "none" {
        let directory = std::env::var("CARGO_MANIFEST_DIR").expect("Cargo sets CARGO_MANIFEST_DIR");
        println!("cargo::rustc-link-arg-bins=-T{directory}/link.ld");
        println!("cargo::rustc-link-arg-examples=-T{directory}/link.ld");
        println!("cargo::rustc-link-arg-examples=--entry=krepi_test_entry");
    }
}
