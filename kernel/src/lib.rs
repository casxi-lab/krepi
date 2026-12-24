//! The provable core of the krepi kernel.
//!
//! The core holds the logic of the kernel components that the proofs cover,
//! one module per component, in the provable Rust subset. The architecture
//! crate and the board crates call its `pub` entries, the rows of the entry
//! tables of the component contracts; everything else is `pub(crate)`. The
//! modules `capabilities_rig`, `scheduling_rig` and `ipc_rig`, whose functions
//! are rows of the tables of the capabilities, of the scheduler and of ipc,
//! compose entries for a test image alone, until the composers of the core
//! exist. The core defines no callback for a hardware action: an entry that
//! changes hardware state returns a plan, which the architecture crate carries
//! out.
//!
//! The core depends on no crate, forbids `unsafe` code and is `no_std`
//! without a condition, so the same code builds for the host, where its
//! tests run, and for the bare-metal target of the images.

#![no_std]

pub mod address_space;
pub mod capabilities;
pub mod capabilities_rig;
pub mod context;
pub mod fdt;
pub mod ipc;
pub mod ipc_rig;
pub mod ledger;
pub mod objects;
pub mod page_tables;
pub mod scheduler;
pub mod scheduling_rig;
pub mod waits;
