//! The build script of the QEMU virt crate: it gives the linker the link
//! script of the images when the crate is built for the bare-metal target,
//! to the default image and to the test images, the examples of the crate.
//! A test image is entered at its own `krepi_test_entry`, which is
//! `_start` or, on the machine with EL2, an entry that drops to EL1 before
//! it. Host builds link with the host's own defaults.
//!
//! The script also gives the test image that boots the root its boot
//! bundle: it copies the file that `KREPI_ROOT_BUNDLE` names, which the
//! QEMU boot suite and `cargo xtask image` build, to `root-boot.bundle` in
//! `OUT_DIR`, or writes that file empty without the variable, so that the
//! image builds, and refuses to boot, in the other builds of the crate.
//!
//! Feature: krepi.platform.qemu-virt-boot

use std::path::Path;

fn main() {
    println!("cargo::rerun-if-changed=link.ld");
    println!("cargo::rerun-if-env-changed=KREPI_ROOT_BUNDLE");
    let output = std::env::var("OUT_DIR").expect("Cargo sets OUT_DIR");
    let bundle = Path::new(&output).join("root-boot.bundle");
    match std::env::var_os("KREPI_ROOT_BUNDLE") {
        Some(source) => {
            println!("cargo::rerun-if-changed={}", Path::new(&source).display());
            std::fs::copy(&source, &bundle).expect("KREPI_ROOT_BUNDLE names a readable file");
        }
        None => std::fs::write(&bundle, []).expect("OUT_DIR is writable"),
    }
    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if target_os == "none" {
        let directory = std::env::var("CARGO_MANIFEST_DIR").expect("Cargo sets CARGO_MANIFEST_DIR");
        println!("cargo::rustc-link-arg-bins=-T{directory}/link.ld");
        println!("cargo::rustc-link-arg-examples=-T{directory}/link.ld");
        println!("cargo::rustc-link-arg-examples=--entry=krepi_test_entry");
    }
}
