//! The build script of the Raspberry Pi 5 crate: it gives the linker the
//! link script of the images and a SHA-1 GNU build-id when the crate is
//! built for the bare-metal target, to the default image and to the test
//! builds, the examples of the crate. Each image writes the build-id in its
//! boot record, and a fault is symbolized with the ELF of the same
//! build-id. Host builds link with the host's own defaults.
//!
//! Feature: krepi.platform.pi5-boot

fn main() {
    println!("cargo::rerun-if-changed=link.ld");
    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if target_os == "none" {
        let directory = std::env::var("CARGO_MANIFEST_DIR").expect("Cargo sets CARGO_MANIFEST_DIR");
        for targets in ["bins", "examples"] {
            println!("cargo::rustc-link-arg-{targets}=-T{directory}/link.ld");
            println!("cargo::rustc-link-arg-{targets}=--build-id=sha1");
        }
    }
}
