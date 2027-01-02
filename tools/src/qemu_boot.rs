//! The QEMU boot suite of the kernel, the command `cargo xtask qemu-boot`:
//! it builds the QEMU virt default image and the test images of the kernel
//! workspace, runs its cases on QEMU virt through the QEMU runner of
//! [`crate::qemu_run`] and judges the receipt and the transcript of every
//! run against fixed expected records.
//!
//! Feature: krepi.platform.qemu-virt-boot
//!
//! ```sh
//! cargo xtask qemu-boot [--qemu PATH] [--output-dir OUTPUT_DIR]
//! ```
//!
//! The suite builds the images with one command,
//! `cargo build --locked --release --target aarch64-unknown-none-softfloat
//! -p krepi-qemu-virt --bin krepi-qemu-virt --example <image>...
//! --message-format=json-render-diagnostics` in `kernel/`, with an
//! `--example` for each test image of [`CASES`], with the Cargo that `CARGO`
//! names or else `cargo` from the search path, and takes each image from the
//! artifact message of its target. Before it, it builds the boot bundles
//! of the test images that boot a root with [`bundle::build`], in `user/`,
//! and the command runs with `KREPI_BUNDLES` naming their directory. It
//! records the output of `rustc -vV` in `kernel/` as the toolchain.
//! `--qemu` names the QEMU executable, as for `cargo xtask qemu`.
//! The suite creates the output directory, which must not exist, with its
//! missing parents: by default `artifacts/qemu-boot/<%Y%m%dT%H%M%SZ>-<12
//! hex digits>` below the repository root. It holds `build.log`, the
//! standard error of both builds, a directory `<case>-<n>` for each run, which
//! the runner fills, for each of the cases `boot-memory`, `object-table` and
//! `object-table-too-large` the device tree that QEMU dumps,
//! `<case>-tree.dtb`, with QEMU's standard error in `<case>-tree.log`, and
//! the suite receipt `summary.json`, with sorted keys. Before the runs, the
//! `llvm-readobj` of the pinned toolchain must read the notes of the default
//! image ([`check_notes`]); the receipt records that check as `notes`, and a
//! failure of it fails the suite.
//!
//! The suite runs the cases of [`CASES`] in order, each run in a new QEMU
//! process with one Cortex-A76 and the host clock, on the runner's machine
//! `virt-8.2` without EL2 and EL3 or, for a test image that enters at EL2,
//! on the same machine with EL2. A run ends at its window of [`RUN_WINDOW`]
//! seconds, the platform parameter of QEMU virt for these cases, or at
//! [`RUN_MAX_BYTES`] bytes of output: no image stops by itself.
//!
//! The case `cold-boot-echo` boots the default image three times. Once the
//! transcript holds `CASXI_READY` and CR LF, the runner sends
//! `casxi-sim-check` and CR, 16 bytes. The case passes when every run shows
//! the boot records of the contract of the boot component in order, the
//! echo of the 16 bytes with a line feed after the carriage return and
//! nothing else, and when the three image digests are equal and the three
//! transcripts are identical byte for byte.
//!
//! The other cases boot a test image once each and hold its transcript
//! against an exact sequence of records: the start record of the image, the
//! exception records that the case expects, each with its vector, class,
//! syndrome and return address, and then either `CASXI_HALTED`, or the
//! self-checks of the image, each with no failure, and `CASXI_RESUMED`, or,
//! for an image whose vectors halt after its dispatch, those self-checks
//! alone; nothing else. The cases of the cache and TLB maintenance expect no
//! exception record: each passes with its start record, its self-check and
//! `CASXI_RESUMED`. The return address must be that of a symbol of the
//! image, among them an absolute symbol that names an address outside the
//! image, or lie between two of its symbols, which the suite reads from the
//! ELF file. The expected records are written here from the contract and
//! from the exception classes of the Arm Architecture Reference Manual, not
//! taken from an earlier run, and the suite judges no times.
//!
//! The case `kernel-memory` boots the test image that turns the MMU on with
//! the boot wiring of the board and expects the five faults of its probes
//! of kernel memory, each with the exception class, the fault status code
//! and the write bit of its syndrome, and then its thirteen self-checks,
//! the last that of the copy of bytes into a frame by a frame plan. It
//! also requires the image to start at `0x4020_0000` and to end on a page
//! boundary below `0x4040_0000`, the edge of the image that the addresses
//! of its probes assume.
//!
//! The case `boot-memory` boots the test image that writes the counts of the
//! boot wiring three times. Each transcript must hold the start record, the
//! two count records, the self-check of the stack with no failure and
//! `CASXI_RESUMED`, and the three must be identical byte for byte. The
//! counts must be those that the suite computes from the contracts of the
//! fdt and page-tables components for the runner's RAM, the link symbols of
//! the ELF file and the size of the device tree that QEMU builds for the
//! machine, which QEMU dumps with the machine option `dumpdtb` before the
//! runs, so that the expectation does not rest on the parse under test. A
//! dump that fails ends the case as an error.
//!
//! The case `object-table` boots the test image that runs the boot wirings
//! of memory and of the object table with the default capacity record of
//! the board three times. Each transcript must hold the start record, the
//! eight allocation records, the three self-checks of the tables and of the
//! stack with no failure and
//! `CASXI_RESUMED`, and the three must be identical byte for byte. The
//! pages and the ranges of the allocations must be those that the suite
//! computes from the objects contract for the record, the runner's RAM, the
//! link symbols of the ELF file and the size of the dumped tree: each
//! allocation carved in its order at the lowest free page of the usable
//! ranges that holds it. The case `object-table-too-large` boots the test
//! image whose record does not fit once; its transcript must hold the start
//! record, the panic record `objects: InsufficientMemory`, its location and
//! `CASXI_HALTED`, and the record must need more pages than are free by the
//! same computation.
//!
//! The case `root-boot` boots the test image that boots the root program of
//! the EL0 test harness from its boot bundle three times. Each transcript
//! must hold the start record, the publication record of the code of the
//! root's RX segment, `CASXI_PUBLISH start=0x<16> pages=<n>`, with the
//! address and the pages of that segment in the boot bundle of the image,
//! which starts at its link symbol `__boot_bundle_start` and whose
//! directory the suite reads from the ELF file, the record of the entry to
//! EL0, `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, with the root entry
//! of that directory, in the range of the root's segments of the
//! address-space contract, the stack top of the root and ASID 1, the
//! six self-checks of the root and the self-check `stack-depth` of the image,
//! each with no failure, and `CASXI_RESUMED`, and the three must be identical
//! byte for byte. Before the runs the `llvm-objdump` of the pinned toolchain
//! disassembles `__el0_return` of the image, which must write `TTBR0_EL1` and
//! end in `ERET` without a `TLBI`, a call or a branch out of it
//! ([`disassembly`]).
//! The case `dispatch` boots the test image that boots the program `dispatch`
//! of the harness in the same way once, and is judged as `root-boot` is, with
//! the self-checks of its own program: the statuses, the results, the entries
//! and the state after each of its calls, and its times. The program
//! ends with a user fault, so an empty line, `CASXI_DISPATCH_HALT` and
//! `CASXI_HALTED` come last, in place of `CASXI_RESUMED`.
//! The case `creation` boots the test image that boots the program `creation`
//! of the harness in the same way once, and is judged as `root-boot` is, with
//! the self-checks of its own program and, before each of the two that create a
//! child, those of the child.
//! The case `vm` boots the test image that boots the program `vm` of the
//! harness in the same way once, and is judged as `root-boot` is, with the
//! self-checks of its own program: the operations on private memory, their
//! refusals and limits, and the user faults that the image takes for the
//! program.
//! The case `budget-schedule` boots the test image that boots the program
//! `budget-schedule` of the harness in the same way once, and is judged as `root-boot`
//! is, with the self-checks of its own program and two of the image: calls with deadlines
//! and transfers, waits, and the schedule of three classes by their budgets.
//! The case `process-faults` boots the test image that boots the program `process-faults`
//! of the harness in the same way once, and is judged as `dispatch` is, with the records of
//! [`FAULTS`], the user faults of its children, as in `el0-processes`, before the self-checks.
//! The case `process-end` boots the test image that boots the program `process-end` of the
//! harness in the same way once, and is judged as `process-faults` is, with one user fault and
//! the self-checks of its own program: exit codes, kills, death notifications, closed peers,
//! kills that a timer interrupt preempts, one of a process with two levels of children, and
//! the baselines of the counts. Between its self-checks is the record [`SETTLE`] of the time of
//! a transition that ends many waits, by [`check_settle`]. The root then exits, so the records
//! of a halt of the core come last.
//!
//! The case `el0-processes` boots the test image that runs processes of the
//! program of its name at EL0 once. Its transcript must hold the start
//! record, the records of [`PROCESSES`] in order, each judged as a check of
//! its own, the self-checks of the processes and of the image with no
//! failure and `CASXI_RESUMED`, and nothing else: a record of the first page
//! of the RW segment of each of the first two processes,
//! `CASXI_PAGE asid=<n> va=0x<16> pa=0x<16>`, at the address of that
//! segment in the directory of the bundle and at pages of RAM outside the
//! image and the bundle that differ; and the records of the entries from
//! EL0, `CASXI_ENTRY`, each with its vector, its class of the address-space
//! contract, its syndrome, its return and fault addresses by where they lie
//! in the root's segments, its stack or the kernel sentinel
//! `krepi_test_sentinel` of the image, and for a user fault its cause, its
//! exception class and its fault address, as the contract gives them.
//! The case `asid-reuse` boots the test image that creates and ends a
//! process 256 times once; its transcript must hold the start record,
//! `CASXI_ROUNDS rounds=<n> asid=<n>` with at least [`ROUNDS`] rounds and
//! ASID 1, its four self-checks with no failure and `CASXI_RESUMED`.
//! The case `context-switch` boots the test image that switches between two
//! processes for 64 rounds of each once; its transcript must hold the start
//! record, the five self-checks of the processes and of the image with no
//! failure, and then the exception record of the FP/SIMD instruction that
//! the image executes at EL1 after an entry from EL0, vector 4 with the
//! class `fp`, a syndrome of EC `0x07` and the address of
//! `krepi_test_fp_site`, and `CASXI_HALTED` ([`Judgment::ChecksFirst`]).
//! The case `context-validate` boots the test image that changes the saved
//! contexts of three processes so that `validate` refuses them, and leaves
//! that of a control, once; its transcript must hold the start record, the
//! self-check of the supervisor and the four of the image with no failure
//! and `CASXI_RESUMED`.
//!
//! The suite exits with 0 for `PASS`, 1 for `FAIL`, 2 for `ERROR`, such as
//! a failed build or a run that could not start, and for a usage error, 130
//! for `INTERRUPTED` and 120 when it cannot write its own output, by the
//! rules of [`crate::console`]. SIGINT, SIGTERM and SIGHUP are caught from
//! immediately before the first QEMU starts, as by the runner.

use crate::console::{Console, Streams, with_process_console};
use crate::qemu::{Clock, Machine};
use crate::qemu_run::{self, Input, Options};
use crate::receipt;
use crate::report::{Value, to_json, utc_now};
use crate::serial_capture::{
    create_output, file_error, pure_path, render, run_directory, write_new,
};
use crate::symbolize;
use crate::timing::Timing;
use crate::{Failure, hex};
use crate::{bundle, disassembly, elf};
use clap::Arg;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::AtomicI32;
use std::time::{Duration, Instant};

/// The bare-metal target of the kernel images.
pub const TARGET: &str = "aarch64-unknown-none-softfloat";
/// The board crate of QEMU virt, which holds the default image.
pub const PACKAGE: &str = "krepi-qemu-virt";
/// The binary of the QEMU virt default image.
pub const DEFAULT_IMAGE: &str = "krepi-qemu-virt";
/// The bytes that the case sends once the image is ready: the challenge of
/// the prototype's boot suite.
pub const CHALLENGE: &[u8] = b"casxi-sim-check\r";
/// The trigger of the challenge: the ready record with its CR LF.
pub const READY: &[u8] = b"CASXI_READY\r\n";
/// The cold boots of the case.
pub const RUNS: usize = 3;
/// The window of one run in seconds, a platform parameter of QEMU virt: the
/// least whole number of seconds that keeps two lower bounds. One is 1.5
/// times the longest time from the start of QEMU to the last byte of a
/// transcript. The other is for an image that ends its work at a limit of
/// its own or its program's: the sum of that limit, the longest time to its start record
/// and 2 s. On the runner of CI these times are 1.1 s and 0.03 s, rounded up, so
/// `budget-schedule`, with its limit of 10 s, decides the value. A case or
/// an image that raises a bound above the window needs a longer one.
pub const RUN_WINDOW: f64 = 13.0;
/// The serial output limit of one run.
pub const RUN_MAX_BYTES: u64 = 4096;
/// The machine of the runner, which the receipt of every run of the case
/// `cold-boot-echo` must name.
pub const MACHINE: &str = "virt-8.2,secure=off,virtualization=off,gic-version=2";
/// The name of the case of the default image.
pub const CASE: &str = "cold-boot-echo";
/// The criterion of the case `cold-boot-echo`.
const CRITERION: &str = "The default image boots on QEMU virt with one Cortex-A76 into EL1, writes its CPU identity, boot and ready records, echoes the 16 bytes of the challenge with a line feed after the carriage return and nothing else, and three cold boots give equal image digests and identical transcripts";
/// The records that the transcript must hold after the CPU identity record,
/// each followed by CR LF, as the contract of the boot component writes
/// them.
const RECORDS: [&[u8]; 2] = [
    b"CASXI_BOOT kernel=krepi board=qemu-virt el=1",
    b"CASXI_READY",
];
/// The beginnings of records that no run of the case may hold.
const FATAL: [&[u8]; 4] = [
    b"CASXI_PANIC",
    b"CASXI_HALTED",
    b"CASXI_UART_FAIL",
    b"CASXI_EXCEPTION",
];
/// The variables of the environment that identify a GitHub Actions run.
const GITHUB: [&str; 5] = [
    "GITHUB_RUN_ID",
    "GITHUB_RUN_ATTEMPT",
    "GITHUB_EVENT_NAME",
    "GITHUB_REF",
    "GITHUB_SHA",
];
/// The run directories below the repository root.
const OUTPUT_DIR: &str = "artifacts/qemu-boot";
/// The standard error of the build in the output directory.
pub const BUILD_LOG: &str = "build.log";
/// The suite receipt in the output directory.
pub const SUMMARY_FILE: &str = "summary.json";
/// The name of the command in its usage and in the report of a failed
/// output write.
const PROG: &str = "cargo xtask qemu-boot";

/// What a command line asks for, apart from the help.
#[derive(Clone, Debug, PartialEq)]
pub struct SuiteOptions {
    /// `--qemu`.
    pub qemu: Option<PathBuf>,
    /// `--output-dir`.
    pub output: Option<PathBuf>,
}

fn cli() -> clap::Command {
    clap::Command::new("qemu-boot")
        .bin_name(PROG)
        .no_binary_name(true)
        .about(
            "Build the QEMU virt default image and test images and run the QEMU boot suite on them, judging every run against fixed expected records.",
        )
        .args_override_self(true)
        .arg(
            Arg::new("qemu")
                .long("qemu")
                .value_name("PATH")
                .help("QEMU executable; qemu-system-aarch64 on the search path without it"),
        )
        .arg(
            Arg::new("output-dir")
                .long("output-dir")
                .value_name("OUTPUT_DIR")
                .help("new suite directory; must not already exist"),
        )
}

/// The suite that a command line asks for, or clap's error: the help for
/// `-h` and `--help`, or a usage error.
pub fn parse(args: &[String]) -> Result<SuiteOptions, clap::Error> {
    let matches = cli().try_get_matches_from(args)?;
    let path = |name: &str| matches.get_one::<String>(name).map(PathBuf::from);
    Ok(SuiteOptions {
        qemu: path("qemu"),
        output: path("output-dir"),
    })
}

/// One check of a case: its name, whether it held and, when it did not,
/// why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Check {
    pub name: String,
    pub failure: Option<String>,
}

impl Check {
    fn of(name: impl Into<String>, result: Result<(), Failure>) -> Self {
        Check {
            name: name.into(),
            failure: result.err().map(|Failure(message)| message),
        }
    }

    /// The entry of the suite receipt: `name`, `status` (`PASS` or `FAIL`)
    /// and, for a failed check, `detail`.
    fn report(&self) -> Value {
        match &self.failure {
            None => json!({"name": self.name, "status": "PASS"}),
            Some(detail) => json!({"name": self.name, "status": "FAIL", "detail": detail}),
        }
    }
}

/// One run of a case: the receipt that the runner returned and the bytes
/// of its transcript.
#[derive(Clone, Debug, PartialEq)]
pub struct Run {
    pub receipt: Value,
    pub transcript: Vec<u8>,
}

/// The SHA-256 digest of `bytes` in lowercase hexadecimal.
fn sha256(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn require(condition: bool, message: impl FnOnce() -> String) -> Result<(), Failure> {
    if condition {
        Ok(())
    } else {
        Err(Failure::new(message()))
    }
}

/// Whether `haystack` holds `needle`.
fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    haystack
        .windows(needle.len())
        .any(|window| window == needle)
}

/// The receipt of one run of the case `cold-boot-echo` of an image with the
/// digest `image_sha256`: the checks of [`check_receipt`] on the runner's
/// machine, [`MACHINE`], and the challenge sent once after the ready record.
pub fn check_run_receipt(
    receipt: &Value,
    image_sha256: &str,
    transcript: &[u8],
) -> Result<(), Failure> {
    check_receipt(receipt, image_sha256, transcript, Machine::Virt)?;
    let input = &receipt["input"];
    let expected = json!([{
        "after": READY.escape_ascii().to_string(),
        "bytes": CHALLENGE.escape_ascii().to_string(),
    }]);
    let sent = input[0]["sent_at"].as_u64();
    let mut shown = input.clone();
    if let Some(entry) = shown.get_mut(0).and_then(Value::as_object_mut) {
        entry.remove("sent_at");
    }
    require(shown == expected && sent.is_some(), || {
        format!("the input is {input}, not the challenge sent after the ready record")
    })
}

/// The next line of `rest`, which must end in CR LF: the line without its
/// terminator and the rest after it.
fn take_line(rest: &[u8]) -> Result<(&[u8], &[u8]), Failure> {
    let Some(end) = rest.windows(2).position(|pair| pair == b"\r\n") else {
        return Err(Failure::new(format!(
            "no record line ending in CR LF in {}",
            rest.escape_ascii()
        )));
    };
    Ok((&rest[..end], &rest[end + 2..]))
}

/// The transcript of one run of the case `cold-boot-echo`, whose challenge
/// the runner sent once `sent_at` bytes of output had arrived: no fatal
/// record; the CPU identity record of a Cortex-A76, the boot record and the
/// ready record, each ending in CR LF; the challenge sent just after the
/// ready record; and after it exactly the echo of the challenge with a line
/// feed after its carriage return.
pub fn check_transcript(transcript: &[u8], sent_at: Option<u64>) -> Result<(), Failure> {
    for marker in FATAL {
        require(!contains(transcript, marker), || {
            format!(
                "the transcript holds the fatal record {}",
                marker.escape_ascii()
            )
        })?;
    }
    receipt::check_cpu_identity(transcript)?;
    let (cpu, mut rest) = take_line(transcript)?;
    require(cpu.starts_with(b"CASXI_CPU "), || {
        format!(
            "the first record is {}, not the CPU identity",
            cpu.escape_ascii()
        )
    })?;
    for expected in RECORDS {
        let (line, after) = take_line(rest)?;
        require(line == expected, || {
            format!(
                "the record {} is not {}",
                line.escape_ascii(),
                expected.escape_ascii()
            )
        })?;
        rest = after;
    }
    let ready_end = transcript.len() - rest.len();
    require(sent_at == u64::try_from(ready_end).ok(), || {
        format!(
            "the challenge was sent at byte {sent_at:?}, not just after the ready record at {ready_end}"
        )
    })?;
    let mut echo = CHALLENGE.to_vec();
    echo.push(b'\n');
    require(rest == echo.as_slice(), || {
        format!(
            "after the ready record the transcript holds {}, not {}",
            rest.escape_ascii(),
            echo.escape_ascii()
        )
    })
}

/// The checks of the case `cold-boot-echo` over its `runs` of an image with
/// the digest `image_sha256`: each run's receipt and transcript, the count of
/// runs, the equal image digests and the identical transcripts.
pub fn judge(image_sha256: &str, runs: &[Run]) -> Vec<Check> {
    let mut checks = Vec::new();
    for (index, run) in runs.iter().enumerate() {
        let number = index + 1;
        checks.push(Check::of(
            format!("run {number} receipt"),
            check_run_receipt(&run.receipt, image_sha256, &run.transcript),
        ));
        let sent_at = run.receipt["input"][0]["sent_at"].as_u64();
        checks.push(Check::of(
            format!("run {number} transcript"),
            check_transcript(&run.transcript, sent_at),
        ));
    }
    checks.push(Check::of(
        "runs",
        require(runs.len() == RUNS, || {
            format!("{} runs, not {RUNS}", runs.len())
        }),
    ));
    let digests: Vec<&Value> = runs
        .iter()
        .map(|run| &run.receipt["image"]["sha256"])
        .collect();
    checks.push(Check::of(
        "equal image digests",
        require(digests.windows(2).all(|pair| pair[0] == pair[1]), || {
            "the runs booted images with different digests".to_string()
        }),
    ));
    checks.push(Check::of(
        "identical transcripts",
        require(
            runs.windows(2)
                .all(|pair| pair[0].transcript == pair[1].transcript),
            || "the transcripts of the runs differ".to_string(),
        ),
    ));
    checks
}

/// The image that a case boots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Image {
    /// The default image, the binary [`DEFAULT_IMAGE`].
    Default,
    /// The test image of the example with this name.
    Test(&'static str),
}

impl Image {
    /// The name of the image's Cargo target.
    pub fn target(self) -> &'static str {
        match self {
            Image::Default => DEFAULT_IMAGE,
            Image::Test(name) => name,
        }
    }
}

/// What the syndrome of an expected exception record must be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Esr {
    /// Exactly this value.
    Exact(u64),
    /// Any value with this exception class, bits 26 to 31.
    Class(u64),
    /// Any value whose bits of the mask, the first value, are the second.
    Masked(u64, u64),
    /// Any value: the architecture does not define one.
    Any,
}

/// Where the return address of an expected exception record must be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Elr {
    /// At the address of this symbol of the image.
    At(&'static str),
    /// At or above the first symbol and below the second.
    Within(&'static str, &'static str),
}

/// An exception record that a case expects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exception {
    /// The vector number.
    pub vector: u64,
    /// The class name.
    pub class: &'static str,
    /// The syndrome.
    pub esr: Esr,
    /// The return address.
    pub elr: Elr,
}

/// How the records of a test image end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// `CASXI_HALTED` right after the last exception record.
    Halted,
    /// The self-checks of the image in order, then `CASXI_RESUMED`.
    Resumed(&'static [&'static str]),
    /// The self-checks of the image in order, which its dispatch writes
    /// before it returns, and nothing after them: the vectors halted.
    Silent(&'static [&'static str]),
    /// The self-checks of the image in order, then an empty line and the two
    /// records of a halt of the core, `CASXI_DISPATCH_HALT` and `CASXI_HALTED`.
    CoreHalted(&'static [&'static str]),
    /// In a [`Judgment::RootBoot`], records of user faults by [`check_entry`], then `CoreHalted`.
    Faults(&'static [Entry], &'static [&'static str]),
}

impl End {
    /// The names of the self-checks, and the records after them.
    fn records(self) -> (&'static [&'static str], &'static [&'static str]) {
        match self {
            End::Halted => (&[], &["CASXI_HALTED"]),
            End::Resumed(names) => (names, &["CASXI_RESUMED"]),
            End::Silent(names) => (names, &[]),
            End::CoreHalted(names) | End::Faults(_, names) => {
                (names, &["", "CASXI_DISPATCH_HALT", "CASXI_HALTED"])
            }
        }
    }
}

/// How a case judges its runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Judgment {
    /// The cold boots and the echo of the default image.
    ColdBootEcho,
    /// The records of a test image: the exception records in order and the
    /// end.
    Records(&'static [Exception], End),
    /// The records of the test image of kernel memory, as `Records`, and
    /// the edge of its image: `__text_start` at `0x4020_0000` and
    /// `__image_end` on a page boundary below `0x4040_0000`.
    KernelMemory(&'static [Exception], End),
    /// The records of the test image of the boot memory: its two count
    /// records, equal to the counts that the contracts give for the tree of
    /// the machine, the runner's RAM and the link symbols of the image, then
    /// the end; and the runs identical.
    BootMemory(End),
    /// The records of the test image of the object table: its eight
    /// allocation records, equal to the pages and ranges that the objects
    /// contract gives for the default record of the board, the tree of the
    /// machine, the runner's RAM and the link symbols of the image, then the
    /// end; and the runs identical.
    ObjectTable(End),
    /// The panic of the test image whose capacity record does not fit: the
    /// start record, the panic record of the objects component with
    /// `InsufficientMemory`, its location and `CASXI_HALTED`; and a record
    /// that needs more pages than the same computation leaves free.
    RecordTooLarge,
    /// The records of a test image whose root the core dispatches: the publication
    /// of the code of its RX segment, within the boot bundle of the image,
    /// the entry to EL0 at an address of the root's segments with the stack
    /// top and ASID 1, then the end; the runs identical, and the return to
    /// EL0 of the image switching the tables without a TLB invalidation.
    RootBoot(End),
    /// The records of a test image that runs processes: the start record,
    /// the records of the lines in order and then the end.
    Processes(&'static [Line], End),
    /// The records of a test image that writes its self-checks before the
    /// exceptions that end it: the start record, the self-checks in order,
    /// each with no failure, then the exception records in order and
    /// `CASXI_HALTED`.
    ChecksFirst(&'static [&'static str], &'static [Exception]),
}

/// Where an address of an entry record lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// Anywhere.
    Any,
    /// At this address.
    At(u64),
    /// In the RX segment of the program, at a multiple of 4.
    Code,
    /// In the RX segment, 2 past a multiple of 4.
    Misaligned,
    /// In the root's stack, at a multiple of 4.
    Stack,
    /// In the guard page below the root's stack.
    Guard,
    /// At the last page of the EL0 range, which nothing maps.
    Unmapped,
    /// At the kernel sentinel of the image.
    Sentinel,
    /// At the return address of the record.
    Elr,
}

/// An entry from EL0 that a test image of processes reports:
/// `CASXI_ENTRY vector=<n> ESR=0x<16> ELR=0x<16> FAR=0x<16> class=<class>`,
/// and for a user fault ` cause=<n> ec=0x<2> address=0x<16>` or
/// ` address=none`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The name of its check.
    pub label: &'static str,
    /// The vector.
    pub vector: u64,
    /// The class of the address-space contract.
    pub class: &'static str,
    /// The bits of the syndrome that are judged, and their value.
    pub esr: [u64; 2],
    /// Where the return address lies.
    pub elr: Site,
    /// Where the fault address lies.
    pub far: Site,
    /// The cause value of a user fault.
    pub cause: Option<u64>,
}

/// A record of a test image of processes after its start record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Line {
    /// The first page of the RW segment of the process of an ASID.
    Page(u64),
    /// An entry from EL0.
    Entry(Entry),
    /// A self-check with no failure.
    Check(&'static str),
    /// `CASXI_ROUNDS rounds=<n> asid=<n>`: at least [`ROUNDS`] rounds of the
    /// creation and the end of a process, each with ASID 1.
    Rounds,
}

/// The rounds of the case `asid-reuse`: more than the 255 ASIDs of the
/// address-space contract.
pub const ROUNDS: u64 = 256;

/// One case of the suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Case {
    /// The name, which also names the run directories.
    pub name: &'static str,
    /// What the case establishes.
    pub criterion: &'static str,
    /// The image that it boots.
    pub image: Image,
    /// The machine of its runs.
    pub machine: Machine,
    /// The cold boots.
    pub runs: usize,
    /// How its runs are judged.
    pub judgment: Judgment,
}

/// The cases of the suite, in the order in which it runs them.
pub const CASES: [Case; 27] = [
    Case {
        name: CASE,
        criterion: CRITERION,
        image: Image::Default,
        machine: Machine::Virt,
        runs: RUNS,
        judgment: Judgment::ColdBootEcho,
    },
    Case {
        name: "el1-brk",
        criterion: "A BRK #0xc5 at EL1 enters vector 4 and is reported with the class brk, the syndrome of EC 0x3c with the immediate and the address of the BRK; the dispatch returns past it, and the image's checks of the frame and of the return hold",
        image: Image::Test("el1-brk"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[Exception {
                vector: 4,
                class: "brk",
                esr: Esr::Exact(0xf200_00c5),
                elr: Elr::At("krepi_test_brk_site"),
            }],
            End::Resumed(&[
                "frame-records-interrupted-sp",
                "entry-saves-general-registers",
                "frame-records-system-registers",
                "return-restores-elr-and-pstate",
                "return-restores-sp",
            ]),
        ),
    },
    Case {
        name: "injected-serror",
        criterion: "On the machine with EL2, the virtual SError that the image's entry at EL2 makes pending through HCR_EL2.VSE enters vector 7 at EL1 once SErrors are unmasked, is reported with the class serror, a syndrome of EC 0x2f and an address in the code that unmasked it, and halts",
        image: Image::Test("injected-serror"),
        machine: Machine::VirtEl2,
        runs: 1,
        judgment: Judgment::Records(
            &[Exception {
                vector: 7,
                class: "serror",
                esr: Esr::Class(0x2f),
                elr: Elr::Within("krepi_test_serror", "krepi_test_serror_end"),
            }],
            End::Halted,
        ),
    },
    Case {
        name: "el1-fp-trap",
        criterion: "An FP/SIMD instruction at EL1 with CPACR_EL1.FPEN 0 traps to vector 4 and is reported with the class fp, a syndrome of EC 0x07 and the address of the instruction, and halts",
        image: Image::Test("el1-fp-trap"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[Exception {
                vector: 4,
                class: "fp",
                esr: Esr::Class(0x07),
                elr: Elr::At("krepi_test_fp_site"),
            }],
            End::Halted,
        ),
    },
    Case {
        name: "timer-irq",
        criterion: "The virtual timer interrupts through the GICv2 as interrupt 27, enters vector 5 twice while the image waits with IRQs unmasked, and is reported with the class irq and an address in the waiting code each time; the dispatch acknowledges and ends it and returns, and the image's checks of the interrupts and of the masking during the dispatch hold",
        image: Image::Test("timer-irq"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[WAIT_IRQ, WAIT_IRQ],
            End::Resumed(&["timer-irq", "dispatch-masks-daif"]),
        ),
    },
    Case {
        name: "irq-preserves-registers",
        criterion: "The timer interrupt taken at a known instruction is reported with the class irq and that instruction's address; after the return, x0 to x30, the stack pointer and NZCV are those of before the interrupt, and ELR_EL1 and SPSR_EL1 equal the frame's, as the image checks",
        image: Image::Test("irq-registers"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[Exception {
                vector: 5,
                class: "irq",
                esr: Esr::Any,
                elr: Elr::At("krepi_test_irq_resume"),
            }],
            End::Resumed(&["irq-preserves-registers"]),
        ),
    },
    Case {
        name: "sp-el0-brk",
        criterion: "A BRK #0x5e at EL1 with SP_EL0 selected enters vector 0 and is reported with the class sync, the syndrome of EC 0x3c with the immediate and the address of the BRK; the frame records the stack pointer above it on SP_EL1, as the image's check holds, and when the dispatch returns the vectors halt with nothing after its records",
        image: Image::Test("sp-el0-brk"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[Exception {
                vector: 0,
                class: "sync",
                esr: Esr::Exact(0xf200_005e),
                elr: Elr::At("krepi_test_sp0_site"),
            }],
            End::Silent(&["sp-el0-frame-records-sp-el1"]),
        ),
    },
    Case {
        name: "unexpected-irq",
        criterion: "The physical timer interrupts through the GICv2 as interrupt 30, which the board does not expect, enters vector 5 once while the image waits with IRQs unmasked and is reported with the class irq and an address in the waiting code; the board's handler disables and ends it, and the image's check that one interrupt came, that it was interrupt 30 and that it is disabled holds",
        image: Image::Test("unexpected-irq"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(&[WAIT_IRQ], End::Resumed(&["unexpected-irq-disabled"])),
    },
    Case {
        name: "clean-code-to-pou",
        criterion: "The clean of data cache lines to the point of unification runs at EL1 over a range whose ends lie inside lines of the size of CTR_EL0.DminLine and that touches more than one line, returns without an exception, and the buffer reads back unchanged, as the image checks",
        image: Image::Test("clean-code-to-pou"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(&[], End::Resumed(&["clean-keeps-data"])),
    },
    Case {
        name: "invalidate-to-poc",
        criterion: "With the MMU and the caches off, the invalidation of data cache lines to the point of coherency and of the instruction caches runs at EL1 over a range whose ends lie inside lines and that touches more than one line, returns without an exception, and the data written before it reads back unchanged, as the image checks",
        image: Image::Test("invalidate-to-poc"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(&[], End::Resumed(&["invalidate-keeps-data"])),
    },
    Case {
        name: "invalidate-tlb-page",
        criterion: "With translation tables of the image and the MMU on, a page read through a first frame is read through a second frame after its entry is replaced by break-before-make with the TLB invalidation of the page between the invalid and the new entry, without an exception, as the image checks",
        image: Image::Test("invalidate-tlb-page"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(&[], End::Resumed(&["remap-reads-new-frame"])),
    },
    Case {
        name: "code-publication",
        criterion: "Code written across the boundary of two instruction cache lines of the size of CTR_EL0.IminLine and published with the clean to the point of unification and the instruction cache invalidation runs and returns its value, and so does other code written and published at the same address, without an exception, as the image checks",
        image: Image::Test("code-publication"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(&[], End::Resumed(&["published-code-runs"])),
    },
    Case {
        name: "boot-memory",
        criterion: "Three cold boots of the test image that runs the boot wiring of the board give identical transcripts, whose count records hold the size of the device tree that QEMU dumps for the machine, one RAM bank, no firmware reservation, two spans of boot storage, one managed bank and two usable ranges, and the tables, blocks and pages that the page-tables contract gives for the lower kernel set and the direct map of the image and the tree, and whose self-check holds that the stack stayed within 48 KiB",
        image: Image::Test("boot-memory"),
        machine: Machine::Virt,
        runs: RUNS,
        judgment: Judgment::BootMemory(End::Resumed(&["stack-depth"])),
    },
    Case {
        name: "kernel-memory",
        criterion: "With the kernel tables of the boot wiring and the MMU on, the six edge pages of the usable ranges of the boot memory map are written, zeroed and read back through the direct map, which translates each to its physical address as Normal memory, and the last page of the tree and the first page of the image are not mapped there; a write to read-only data, a branch into the direct map and a read of the guard page below the stack fault, each with the syndrome and return address of the Arm Architecture Reference Manual, and resume; the registers of the PL011 translate as Device-nGnRnE memory; a frame plan copies its bytes into its frame and nothing else; the image checks each of the thirteen",
        image: Image::Test("kernel-memory"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::KernelMemory(
            &KERNEL_MEMORY,
            End::Resumed(&[
                "p1-tree-end",
                "p2-below-image",
                "p3-above-image",
                "p4-below-block",
                "p5-first-block",
                "p6-ram-end",
                "p7-tree-last",
                "p8-image-first",
                "a1-read-only",
                "a2-execute-never",
                "a3-stack-guard",
                "a4-device-console",
                "f1-frame-copy",
            ]),
        ),
    },
    Case {
        name: "object-table",
        criterion: "Three cold boots of the test image that runs the boot wirings of the board with the default capacity record give identical transcripts, whose eight allocation records hold the pages and the physical ranges that the objects contract gives for the record, each allocation carved in its order at the lowest free pages of the runner's RAM, and whose self-checks hold that the capability tables and the object table were built on them, and that the stack stayed within 48 KiB",
        image: Image::Test("object-table"),
        machine: Machine::Virt,
        runs: RUNS,
        judgment: Judgment::ObjectTable(End::Resumed(&[
            "capability-tables",
            "object-table",
            "stack-depth",
        ])),
    },
    Case {
        name: "object-table-too-large",
        criterion: "The test image whose capacity record, the default record with 65,536 capability slots for each process, needs more pages than the runner's RAM has free stops the boot with the panic record of the objects component and InsufficientMemory, its location and CASXI_HALTED",
        image: Image::Test("object-table-too-large"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RecordTooLarge,
    },
    Case {
        name: "root-boot",
        criterion: "Three cold boots of the test image that boots the root from a read-only boot bundle through the boot of the root of the core give identical transcripts, in which the kernel publishes the code of each RX segment before the first return, enters EL0 at the root entry with the stack top and ASID 1, and the root's self-checks of its two first capabilities, its first registers, boot information, bundle directory, segments and virtual counter hold, and that the stack stayed within 48 KiB, without serial input",
        image: Image::Test("root-boot"),
        machine: Machine::Virt,
        runs: RUNS,
        judgment: Judgment::RootBoot(End::Resumed(&[
            "root-handles",
            "first-registers",
            "boot-information",
            "bundle-directory",
            "root-segments",
            "virtual-counter",
            "stack-depth",
        ])),
    },
    Case {
        name: "dispatch",
        criterion: "One cold boot of the test image that boots a root which makes the operations of the ABI: each refused call gives the status of the ABI and 0 in x1 to x5 after one entry and leaves the two capabilities of the boot, the slots that it names and the address space of the root as they were, copy, derive, close, yield and the revocations of five capabilities and of a chain of ten, which enter the kernel three and four times and give their result once, pass, a sleep does not end before its deadline, and the root stops when its budget is spent and then goes on; then a user fault of the root halts the core, which writes the two records of the halt; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("dispatch"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::CoreHalted(&[
            "root-handles",
            "call-status",
            "call-results",
            "call-entries",
            "call-state",
            "time",
            "stack-depth",
        ])),
    },
    Case {
        name: "creation",
        criterion: "One cold boot of the test image that boots a root which creates endpoints, notifications and children: a creation without the right, beyond the limit of the root or into a slot that is taken is refused with the status of the ABI and changes no count, and passes once the cause is gone; each operation that creates refuses a register that it does not use; three rounds of creation, copy and close leave the counts of the pools as they were; the staging calls are refused while nothing is staged; the begin of a child without the right or beyond the limit of child processes is refused and stages nothing, and passes once the cause is gone; a segment that shares a page with a staged one is refused, after which the other segments and a grant are staged; a child that the root stages from an image of its boot bundle and commits runs at EL0 with its segments, its zero stack and its initial capabilities, and reserves, commits, uses and releases private memory of its own; it gets its start information from the root by a call to the endpoint that it was granted and exits with 0, which the root finds by a query, and after a kill and its reap the seven counts are those before its creation; a commit into a slot that has been taken is refused, changes nothing and passes once the slot is empty; an image with an access that no segment may have is refused; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("creation"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::Resumed(&[
            "created",
            "denied",
            "quota",
            "occupied",
            "rounds",
            "staging",
            "registers",
            "child-denied",
            "child-quota",
            "child-staging",
            "child-refused",
            "child-image",
            "child-handles",
            "child-memory",
            "child-created",
            "child-image",
            "child-handles",
            "child-memory",
            "child-occupied",
            "stack-depth",
        ])),
    },
    Case {
        name: "vm",
        criterion: "One cold boot of the test image that boots a root which makes the operations on private memory: reserve, commit, decommit, mprotect and release pass and give their results; a committed page reads 0, in memory that the image has filled with a pattern before, and keeps what is written until it is given back; each operation is refused for an unused register and for an illegal argument, and a call is refused that overlaps a region, leaves the window or a region, asks for the access to execute, or passes the limit of the root, the cap of the process, the regions of its table or the window, each with the status of the ABI and 0 in x1 to x5 and without a change; a commit that the pages of another region leave no room for passes once enough of them are given back; a write to a read-only page, a jump into a page of data and an access to a page without memory are user faults at their addresses, which the image takes; a release of 256 pages enters the kernel four times, with at least one timer interrupt between its first entry and its last, and gives its result once; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("vm"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::Resumed(&[
            "first-region",
            "first-commit",
            "unused-registers",
            "bad-arguments",
            "reserve",
            "commit",
            "decommit",
            "mprotect",
            "release",
            "overlap",
            "bounds",
            "no-execution",
            "many-pages",
            "denied-accesses",
            "returned-pages",
            "long-release",
            "page-limits",
            "region-limits",
            "quota",
            "quota-returned",
            "stack-depth",
        ])),
    },
    Case {
        name: "el0-processes",
        criterion: "The test image that runs processes of one program at EL0 in two slots records the first page of the RW segment of the first two at the same address and on different pages, switches between them at calls and at the timer interrupt, which preempts a spinning process, completes a blocked call through its saved context, and reports each entry from EL0 with the class and the cause of the address-space contract and the syndrome of the Arm Architecture Reference Manual: an SVC, an SVC with another immediate, the timer interrupt and thirteen user faults, each of which ends its process; the self-checks of the processes and of the image hold",
        image: Image::Test("el0-processes"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Processes(
            &PROCESSES,
            End::Resumed(&[
                "own-value",
                "return-registers",
                "svc",
                "irq-loop",
                "blocking",
                "faults",
                "kernel-stack",
                "entry-saved",
                "entry-mask",
                "return-ttbr0",
                "entry-sites",
                "preemption",
                "faults-ended",
                "sentinel",
            ]),
        ),
    },
    Case {
        name: "asid-reuse",
        criterion: "The test image that creates and ends a process of one program 256 times, more than the 255 ASIDs of the address-space contract, releases each address space in the order of the contract before the next process takes ASID 1 again with a new token, and each process reads the value of its file and not that of the process before it, reads back its own value with its own TTBR0_EL1 and gives the record of the first round",
        image: Image::Test("asid-reuse"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Processes(
            &[Line::Rounds],
            End::Resumed(&["release-order", "fresh-mapping", "own-value", "same-rounds"]),
        ),
    },
    Case {
        name: "context-switch",
        criterion: "The test image that runs two processes from their initial contexts switches between them at the call YIELD and at the timer interrupt for 64 rounds of each, 32 of each kind; each process finds x0 to x30, q0 to q31 and the TLS registers 0, FPCR, FPSR and NZCV 0 and the stack top at its first instruction, and after each round finds every register that it loaded, the 128 bits of each vector register, FPCR, FPSR and TPIDR_EL0 among them, with TPIDRRO_EL0 as the image wrote it; no entry from EL0 is an FP/SIMD trap and FPEN is 0 at each; an FP/SIMD instruction at EL1 after an entry from EL0 traps to vector 4 with the class fp, a syndrome of EC 0x07 and its address, and halts",
        image: Image::Test("context-switch"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::ChecksFirst(
            &[
                "first-clear",
                "first-defaults",
                "round-compare",
                "rounds",
                "eager-fp",
            ],
            &[Exception {
                vector: 4,
                class: "fp",
                esr: Esr::Class(0x07),
                elr: Elr::At("krepi_test_fp_site"),
            }],
        ),
    },
    Case {
        name: "context-validate",
        criterion: "The test image that runs a supervisor and, in turn, three processes whose saved contexts it changes at a call, to a return address below the code range, a stack pointer that is not a multiple of 16 and a PSTATE of EL1h, has validate refuse each at the return with ProgramCounter, StackPointer and Pstate and restores none of them; it ends each process by a user fault of the cause Other with no exception class and no address, after which no entry from EL0 comes from it, and the supervisor runs on, receives each fault record and reports; a control process of the same program whose context the image leaves returns to EL0 and reaches the call EXIT after REFUSE, the trace that the refused cases do not leave",
        image: Image::Test("context-validate"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::Records(
            &[],
            End::Resumed(&[
                "fault-records",
                "refused-pc",
                "refused-sp",
                "refused-pstate",
                "control-exit",
            ]),
        ),
    },
    Case {
        name: "budget-schedule",
        criterion: "One cold boot of the test image that boots a root which creates two children, a thread in each of the three classes with the cap of its class as its budget: a call and a receive with deadlines carry a copy and a move of a capability, the reply gives the caller its two words, and a second reply is refused; the server runs beyond its own budget in a period until its reply; a signal ends a wait with its bits, a wait and a sleep end at the timer interrupt at their deadlines and not before, a wait set reports a notification after a signal and an endpoint after a call, each alone, and the withdrawal of its capability ends a wait; each of the eight operations refuses a bad argument with the status of the ABI and 0 in x1 to x5 and changes nothing; a thread of a higher class that a deadline or a signal wakes runs first; while the three threads spin, in each of at least four periods within 10 s the control thread runs first and uses its budget up before the two others run, and each thread stops before the end of a period and goes on in a later one; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("budget-schedule"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::Resumed(&[
            "ipc-round-trip",
            "ipc-transfer",
            "ipc-loan",
            "wait-sources",
            "revoked",
            "refused",
            "wait-timeout",
            "wait-set",
            "wait-signal",
            "preemption",
            "exhausted",
            "control-reserve",
            "stack-depth",
        ])),
    },
    Case {
        name: "process-faults",
        criterion: "One cold boot of the test image that boots a root whose children end one after another: by each of ten user faults and by a BRK with another immediate, each reported with the class and the cause of the address-space contract, the syndrome of the Arm Architecture Reference Manual and the addresses of its instruction and of its access; by a saved context that validate refuses at the return; and by an exit with the largest code, after the refusal of a larger one; after each, query gives the state, the reason, the code, the CPU time and the fault record, the notification has its bit, the kernel sentinel is unchanged, another child goes on, one kill ends the destruction, and after the reap the handle names an object that is gone; a wrong argument of exit, kill, query, reap and watch is refused and changes nothing, and so is a query without the right or of a thread; a child that is killed while it is alive does not run again; no thread enters the kernel after the end of its process; the numbers of the processes, threads, endpoints, notifications, pages, capabilities and ASIDs in use are at the end as before the first child; then a child kills the root, which halts the core with the two records of the halt; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("process-faults"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::Faults(
            &FAULTS,
            &[
                "notified",
                "state",
                "fault",
                "sentinel",
                "others",
                "reaped",
                "refused",
                "alive",
                "counts",
                "ended-threads",
                "stack-depth",
                "root-kill",
            ],
        )),
    },
    Case {
        name: "process-end",
        criterion: "One cold boot of the test image that boots a root whose children exit and are killed: the exit codes 0, 1, 2, 255 and 3 reach the root by query unchanged until the reap, also after a later kill, and so do the reason and the record of a fault, read between every two steps of a kill; a death notification comes once, makes a position of a wait set ready, comes at once for a registration after the death, and never reaches a notification that took the slot of a released one; a kill of a process in a busy loop, a receive, a served call, a wait and a sleep, and of one with two levels of children, passes though a timer interrupt of another thread comes between two of its steps, no word of a target changes after it, no thread of one enters the kernel again, and its wait ends without a result; a kill without the right is refused, and one of a dead process changes nothing; the calls queued on the endpoint of a process that exited end with PEER_CLOSED at its kill, and a new one at once; after each of these the numbers of the processes, threads, endpoints, notifications, pages, capabilities and ASIDs in use are those from before, and the next child has the same slots, its own image and zeros; the time of a transition that ends 63 waits is written and not judged; then the root exits, which halts the core with the two records of the halt; and the records of the boot, the depth of the stack and the return to EL0 are as those of root-boot, without serial input",
        image: Image::Test("process-end"),
        machine: Machine::Virt,
        runs: 1,
        judgment: Judgment::RootBoot(End::Faults(
            &[FAULTS[0]],
            &[
                "kept",
                "exited",
                "notified",
                "late",
                "closed",
                "again",
                "rounds",
                "began",
                "killed",
                "sentinel",
                "silent",
                "outcome",
                "returned",
                "reused",
                "denied",
                "baseline",
                "peers",
                "observer",
                "all-gone",
                "expiry",
                SETTLE,
                "ended-threads",
                "stack-depth",
                "root-exit",
            ],
        )),
    },
];

/// The record of `process-end` among its self-checks, by [`check_settle`].
const SETTLE: &str = "CASXI_SETTLE";
/// The fewest waits that the record may have.
const SETTLED_WAITS: u64 = 32;

/// The start of the image of a child, `IMAGE_BASE` of the ABI, with the table of entries of
/// its program, 8 bytes for each role. Its stack of four pages ends 2 MiB above.
const CHILD: u64 = 0x40_2000_0000;

/// A user fault that ends a child of `process-faults`, with its syndrome, its cause and the
/// address of its instruction, or of the target of a jump, in `of`, each exactly.
const fn ended(label: &'static str, class: &'static str, of: [u64; 3], far: Site) -> Entry {
    Entry {
        label,
        vector: 8,
        class,
        esr: [u64::MAX, of[0]],
        elr: Site::At(of[2]),
        far,
        cause: Some(of[1]),
    }
}

/// The user faults of `process-faults` in their order.
const FAULTS: [Entry; 11] = {
    let (data, fetch, align) = ("data-abort", "instruction-abort", "pc-alignment");
    let (trap, brk, unknown, other) = ("trapped-access", "breakpoint", "unknown", "other");
    let top = CHILD + BLOCK;
    let (guard, elr, word, any) = (Site::At(top - 0x4008), Site::Elr, Site::Sentinel, Site::Any);
    [
        ended("guard-read", data, [0x9200_0007, 1, CHILD + 0x44], guard),
        ended("execute-data", fetch, [0x8200_000f, 4, top - 16], elr),
        ended("unmapped", fetch, [0x8200_0005, 3, UNMAPPED], elr),
        ended("misaligned", align, [0x8a00_0000, 5, CHILD + 0x5a], elr),
        ended("undefined", unknown, [0x0200_0000, 6, CHILD + 0x60], any),
        ended("cycle-counter", trap, [0x6230_e41b, 7, CHILD + 0x68], any),
        ended("breakpoint", brk, [0xf200_0076, 8, CHILD + 0x70], any),
        ended("hypercall", unknown, [0x0200_0000, 6, CHILD + 0x78], any),
        ended("abort", brk, [0xf200_0001, 8, CHILD + 0x80], any),
        ended("sentinel-write", data, [0x9200_004f, 2, CHILD + 0x94], word),
        ended("software-step", other, [0xca00_0022, 9, CHILD + 0x30], any),
    ]
};

/// The bits of the syndrome of an abort that are judged: the exception
/// class, `IL`, the write bit and the type of the fault status code.
const ABORT_BITS: u64 = 0xfe00_007c;
/// The judged bits of a Data Abort from EL0 for a read with a translation
/// fault and for a write with a permission fault, and of an Instruction
/// Abort from EL0 with a translation and a permission fault.
const ABORTS: [[u64; 2]; 4] = [
    [ABORT_BITS, (0x24 << 26) | (1 << 25) | (0b0001 << 2)],
    [
        ABORT_BITS,
        (0x24 << 26) | (1 << 25) | (1 << 6) | (0b0011 << 2),
    ],
    [ABORT_BITS, (0x20 << 26) | (1 << 25) | (0b0001 << 2)],
    [ABORT_BITS, (0x20 << 26) | (1 << 25) | (0b0011 << 2)],
];

/// The record of an entry of `class` at `vector` with the judged bits of
/// the syndrome `esr`, its return address in the RX segment, and no cause.
const fn entry(label: &'static str, vector: u64, class: &'static str, esr: [u64; 2]) -> Line {
    Line::Entry(Entry {
        label,
        vector,
        class,
        esr,
        elr: Site::Code,
        far: Site::Any,
        cause: None,
    })
}

/// The record of the user fault of a read of the system register `(op0,
/// op1, CRn, CRm, op2)` into `x0` that traps from EL0: the class
/// `trapped-access`, cause 7, and the syndrome of exception class `0x18`
/// with `IL` and the register, exactly.
const fn trapped(label: &'static str, op0: u64, op1: u64, crn: u64, crm: u64, op2: u64) -> Line {
    let iss = (op0 << 20) | (op2 << 17) | (op1 << 14) | (crn << 10) | (crm << 1) | 1;
    let esr = [u64::MAX, (0x18 << 26) | (1 << 25) | iss];
    fault(label, "trapped-access", esr, Site::Code, Site::Any, 7)
}

/// The record of a user fault of `class` and `cause` with the syndrome
/// `esr` exactly and its return address in the RX segment.
const fn exact(label: &'static str, class: &'static str, esr: u64, cause: u64) -> Line {
    fault(label, class, [u64::MAX, esr], Site::Code, Site::Any, cause)
}

/// The record of a user fault of `class` with the judged bits of the
/// syndrome `esr`, the return address at `elr`, the fault address at `far`
/// and the cause value `cause`.
const fn fault(
    label: &'static str,
    class: &'static str,
    esr: [u64; 2],
    elr: Site,
    far: Site,
    cause: u64,
) -> Line {
    Line::Entry(Entry {
        label,
        vector: 8,
        class,
        esr,
        elr,
        far,
        cause: Some(cause),
    })
}

/// The records of the case `el0-processes` after its start record, before
/// its self-checks: the page of each of the first two processes, `SVC #0`
/// and `SVC #1` of the supervisor, the timer interrupt that preempts it,
/// the self-check of its partner, and the user faults of the thirteen
/// faulting processes in order.
pub const PROCESSES: [Line; 19] = [
    Line::Page(1),
    Line::Page(2),
    entry("svc", 8, "svc", [u64::MAX, 0x5600_0000]),
    entry("svc-immediate", 8, "svc", [u64::MAX, 0x5600_0001]),
    entry("timer-irq", 9, "irq", [0, 0]),
    Line::Check("partner"),
    fault(
        "guard-read",
        "data-abort",
        ABORTS[0],
        Site::Code,
        Site::Guard,
        1,
    ),
    fault(
        "sentinel-write",
        "data-abort",
        ABORTS[1],
        Site::Code,
        Site::Sentinel,
        2,
    ),
    fault(
        "execute-data",
        "instruction-abort",
        ABORTS[3],
        Site::Stack,
        Site::Elr,
        4,
    ),
    fault(
        "branch-unmapped",
        "instruction-abort",
        ABORTS[2],
        Site::Unmapped,
        Site::Elr,
        3,
    ),
    fault(
        "branch-misaligned",
        "pc-alignment",
        [u64::MAX, 0x8a00_0000],
        Site::Misaligned,
        Site::Elr,
        5,
    ),
    trapped("physical-timer", 3, 3, 14, 2, 1),
    trapped("cycle-counter", 3, 3, 9, 13, 0),
    exact("breakpoint", "breakpoint", 0xf200_0076, 8),
    exact("undefined", "unknown", 0x0200_0000, 6),
    exact("software-step", "other", 0xca00_0022, 9),
    trapped("physical-count", 3, 3, 14, 0, 1),
    trapped("monitor-control", 3, 3, 9, 12, 0),
    trapped("debug-channel", 2, 3, 0, 5, 0),
];

/// The exception record of an IRQ that a test image takes while it waits in
/// `krepi_test_wait`.
const WAIT_IRQ: Exception = Exception {
    vector: 5,
    class: "irq",
    esr: Esr::Any,
    elr: Elr::Within("krepi_test_wait", "krepi_test_wait_end"),
};

/// The bits of a syndrome that the faults of kernel memory fix: the
/// exception class, bits 26 to 31, `IL`, bit 25, `WnR`, bit 6, and the fault
/// status code, bits 0 to 5. The other bits of the ISS, such as `ISV` and
/// the register of the access, are left out: QEMU versions may fill them
/// differently.
const FAULT_BITS: u64 = 0xfe00_007f;

/// The syndrome of a data abort at EL1, EC `0x25`, with `IL` 1.
const DATA_ABORT: u64 = (0x25 << 26) | (1 << 25);

/// The syndrome of an instruction abort at EL1, EC `0x21`, with `IL` 1.
const INSTRUCTION_ABORT: u64 = (0x21 << 26) | (1 << 25);

/// A read through `krepi_test_load` of a page that no level 3 entry maps: a
/// data abort with `WnR` 0 and a translation fault at level 3, FSC `0x07`.
const UNMAPPED_READ: Exception = Exception {
    vector: 4,
    class: "sync",
    esr: Esr::Masked(FAULT_BITS, DATA_ABORT | 0x07),
    elr: Elr::At("krepi_test_load"),
};

/// The faults of the test image of kernel memory, in the order of its
/// probes: the last page of the tree and the first page of the image read
/// through the direct map; a write through `krepi_test_store` to read-only
/// data, a permission fault at level 3, FSC `0x0f`, with `WnR` 1; a branch
/// to a page of the direct map, an instruction abort with a permission fault
/// at level 2, FSC `0x0e`, whose return address is that page, the absolute
/// symbol `krepi_test_execute_never`; and the guard page below the stack.
const KERNEL_MEMORY: [Exception; 5] = [
    UNMAPPED_READ,
    UNMAPPED_READ,
    Exception {
        vector: 4,
        class: "sync",
        esr: Esr::Masked(FAULT_BITS, DATA_ABORT | (1 << 6) | 0x0f),
        elr: Elr::At("krepi_test_store"),
    },
    Exception {
        vector: 4,
        class: "sync",
        esr: Esr::Masked(FAULT_BITS, INSTRUCTION_ABORT | 0x0e),
        elr: Elr::At("krepi_test_execute_never"),
    },
    UNMAPPED_READ,
];

/// The start of the images, 2 MiB above the start of the RAM of QEMU virt,
/// where their link script puts them.
const IMAGE_BASE: u64 = 0x4020_0000;
/// A page, 4 KiB.
const PAGE: u64 = 0x1000;
/// A block of the translation tables, 2 MiB.
const BLOCK: u64 = 0x20_0000;
/// The link symbols that bound an image of kernel memory.
const EDGE_SYMBOLS: [&str; 2] = ["__text_start", "__image_end"];

/// Whether the image of `symbols` has the edge that the cases of kernel
/// memory assume: `__text_start` at [`IMAGE_BASE`] and `__image_end` on a
/// page boundary above it and below the next 2 MiB block, so that the image
/// lies in one block.
fn check_edges(symbols: &[(String, u64)]) -> Result<(), Failure> {
    let (start, end) = (
        address(symbols, EDGE_SYMBOLS[0])?,
        address(symbols, EDGE_SYMBOLS[1])?,
    );
    require(start == IMAGE_BASE, || {
        format!("the image starts at {start:#x}, not at {IMAGE_BASE:#x}")
    })?;
    require(
        end.is_multiple_of(PAGE) && start < end && end < IMAGE_BASE + BLOCK,
        || {
            format!(
                "the image ends at {end:#x}, not on a page below {:#x}",
                IMAGE_BASE + BLOCK
            )
        },
    )
}

/// The link symbols of the parts of an image, in the order of its link
/// script.
const LINK_SYMBOLS: [&str; 7] = [
    "__text_start",
    "__text_end",
    "__rodata_start",
    "__rodata_end",
    "__stack_guard",
    "__stack_bottom",
    "__image_end",
];
/// Where QEMU's loader places the device tree: the start of the RAM of
/// QEMU virt.
const TREE_BASE: u64 = 0x4000_0000;
/// The end of the 128 MiB of RAM that the runner gives QEMU virt.
const RAM_END: u64 = 0x4800_0000;
/// The largest device tree that the board takes, `MAX_BLOB_SIZE` of the
/// fdt component: 2 MiB, the room below the image.
const MAX_TREE: u64 = 0x20_0000;
/// The pages that the lower kernel set maps as Device memory: the register
/// frame of the PL011, and the distributor and the CPU interface of the
/// GICv2, 64 KiB each.
const DEVICE_PAGES: u64 = 1 + 32;
/// The count records of the test image of the boot memory.
const COUNT_RECORDS: [&str; 2] = ["CASXI_MEMORY", "CASXI_TABLES"];

/// The count records that the test image of the boot memory must write for
/// a device tree of `tree` bytes and an image with the link symbols of
/// `symbols`, by the boot memory map of the fdt contract and the table pool
/// and the direct map of the page-tables contract. The map holds the
/// runner's one RAM bank, no firmware reservation, the image and then the
/// tree as boot storage, one managed bank and two usable ranges: from the
/// end `T` of the tree's pages to the image, and from the end `E` of the
/// image to the end of RAM. The lower kernel set uses 6 tables and one for
/// each 2 MiB block that the image touches, and maps no block and the pages
/// of the image but its guard page, of the tree and of the devices. The
/// direct map uses the root, the level 2 table of the RAM and the level 3
/// tables of the blocks of `T` and of `E`, and maps the blocks from the
/// first 2 MiB boundary `B` above `E` to the end of RAM and the pages of
/// `[T, 0x4020_0000)` and `[E, B)`.
fn boot_counts(symbols: &[(String, u64)], tree: u64) -> Result<[String; 2], Failure> {
    check_edges(symbols)?;
    let mut at = [0; 7];
    for (slot, name) in at.iter_mut().zip(LINK_SYMBOLS) {
        *slot = address(symbols, name)?;
    }
    let [text, text_end, rodata, rodata_end, guard, stack, end] = at;
    require(
        at.windows(2).all(|pair| pair[0] <= pair[1])
            && guard < stack
            && at.iter().all(|bound| bound.is_multiple_of(PAGE)),
        || format!("the link symbols {at:x?} do not bound pages in the order of the link script"),
    )?;
    let tree_end = TREE_BASE + tree.next_multiple_of(PAGE);
    require((40..=MAX_TREE).contains(&tree) && tree_end < text, || {
        format!("a tree of {tree} bytes leaves no usable page below the image")
    })?;
    let pages = |start: u64, end: u64| (end - start) / PAGE;
    let block = end.next_multiple_of(BLOCK);
    let lower_tables = 6 + (text % BLOCK + end - text).div_ceil(BLOCK);
    let lower_pages = pages(text, text_end)
        + pages(rodata, rodata_end)
        + pages(rodata_end, guard)
        + pages(stack, end)
        + pages(TREE_BASE, tree_end)
        + DEVICE_PAGES;
    let direct_blocks = (RAM_END - block) / BLOCK;
    let direct_pages = pages(tree_end, text) + pages(end, block);
    Ok([
        format!("CASXI_MEMORY tree={tree} ram=1 reserved=0 boot=2 managed=1 usable=2"),
        format!(
            "CASXI_TABLES lower={lower_tables},0,{lower_pages} direct=4,{direct_blocks},{direct_pages}"
        ),
    ])
}

/// The default capacity record of the QEMU virt board, its twelve fields in
/// their order: 64 processes, 256 threads, endpoints, notifications and
/// capability slots, 32 device grants, 64 VM regions and a control reserve
/// of one process and one thread.
const DEFAULT_RECORD: [u64; 12] = [64, 256, 256, 256, 32, 256, 64, 1, 1, 0, 0, 0];
/// The capability slots of each process in the record of the test image
/// `object-table-too-large`, the most that check 2 of the objects contract
/// allows; its other fields are those of the default record.
const TOO_LARGE_SLOTS: u64 = 65_536;
/// The names of the eight allocations of the storage of the object table,
/// in their order.
const ALLOCATIONS: [&str; 8] = [
    "processes",
    "threads",
    "endpoints",
    "notifications",
    "device-grants",
    "capability-tables",
    "region-tables",
    "write-sets",
];
/// The bytes of an item of each allocation, the sizes of the items of the
/// module `objects` of the core: a slot of the process pool, of the thread,
/// endpoint, notification and device-grant pools, an entry of a capability
/// table, a row of a VM region table and the write-set buffer of a CPU.
const ITEM_BYTES: [u64; 8] = [224, 56, 56, 56, 56, 736, 64, 48_648];
/// The pages of the segment of one process slot in the table pool, which
/// check 5 counts for each process.
const TABLE_POOL: u64 = 33;
/// The CPUs of the runner's machine.
const CPUS: u64 = 1;
/// The panic message of the objects component for a record that does not
/// fit.
const INSUFFICIENT_MEMORY: &str = "objects: InsufficientMemory";

/// The pages of the eight allocations of the capacity record `record` for
/// [`CPUS`] CPUs: the items of each times the bytes of an item, rounded up
/// to whole pages.
fn allocation_pages(record: [u64; 12]) -> [u64; 8] {
    let [
        processes,
        threads,
        endpoints,
        notifications,
        grants,
        slots,
        regions,
        ..,
    ] = record;
    let items = [
        processes,
        threads,
        endpoints,
        notifications,
        grants,
        processes * slots,
        processes * regions,
        CPUS,
    ];
    let mut pages = [0; 8];
    for ((pages, items), bytes) in pages.iter_mut().zip(items).zip(ITEM_BYTES) {
        *pages = (items * bytes).div_ceil(PAGE);
    }
    pages
}

/// The free ranges of the page ownership table of the boot for a device
/// tree of `tree` bytes and an image with the link symbols of `symbols`, as
/// `[start, end)`: the two usable ranges of the boot memory map, from the
/// end `T` of the tree's pages to the image and from the end `E` of the
/// image to the end of RAM.
fn free_ranges(symbols: &[(String, u64)], tree: u64) -> Result<[(u64, u64); 2], Failure> {
    check_edges(symbols)?;
    let text = address(symbols, EDGE_SYMBOLS[0])?;
    let end = address(symbols, EDGE_SYMBOLS[1])?;
    let tree_end = TREE_BASE + tree.next_multiple_of(PAGE);
    require((40..=MAX_TREE).contains(&tree) && tree_end < text, || {
        format!("a tree of {tree} bytes leaves no usable page below the image")
    })?;
    Ok([(tree_end, text), (end, RAM_END)])
}

/// Whether the capacity record `record` passes check 5 of the objects
/// contract on the free ranges `free`: the pages of its eight allocations
/// and of a segment of the table pool for each process, with no pages for
/// other holders, are at most the free pages.
fn record_fits(record: [u64; 12], free: &[(u64, u64); 2]) -> bool {
    let needed = allocation_pages(record).iter().sum::<u64>() + TABLE_POOL * record[0];
    let available: u64 = free.iter().map(|(start, end)| (end - start) / PAGE).sum();
    needed <= available
}

/// The allocation records that the test image of the object table must
/// write for a device tree of `tree` bytes and an image with the link
/// symbols of `symbols`, by the objects contract: the default record passes
/// check 5, and each allocation, in its order, is carved by the low
/// placement at an alignment of one page without a window, which takes the
/// first pages of the lowest free range that holds it.
fn object_records(symbols: &[(String, u64)], tree: u64) -> Result<Vec<String>, Failure> {
    let mut free = free_ranges(symbols, tree)?;
    require(record_fits(DEFAULT_RECORD, &free), || {
        "the default record does not fit the free pages".to_string()
    })?;
    let mut records = Vec::new();
    for (name, pages) in ALLOCATIONS
        .into_iter()
        .zip(allocation_pages(DEFAULT_RECORD))
    {
        let bytes = pages * PAGE;
        let range = (free.iter_mut())
            .find(|(start, end)| *end - *start >= bytes)
            .ok_or_else(|| Failure::new(format!("no free range holds the {name}")))?;
        let start = range.0;
        range.0 += bytes;
        records.push(format!(
            "CASXI_ALLOCATION name={name} pages={pages} start={start:#018x} end={:#018x}",
            start + bytes
        ));
    }
    Ok(records)
}

/// The records of a test image whose root the core dispatches before its
/// self-checks: the publication of the code of its RX segment, then the
/// entry to EL0.
const ROOT_RECORDS: [&str; 2] = ["CASXI_PUBLISH", "CASXI_EL0"];

/// The link symbols of the boot bundle of an image.
const BUNDLE_SYMBOLS: [&str; 2] = ["__boot_bundle_start", "__boot_bundle_end"];

/// The values that the directory of the boot bundle of an image gives the
/// cases of [`Judgment::RootBoot`], beside the symbols of the image: the root
/// entry, and the address and the pages of the root's one RX segment.
const ROOT_DIRECTORY: [&str; 3] = ["root entry", "root code", "root code pages"];

/// The range of the root's segments in the address-space contract,
/// `ROOT_IMAGE_START` to `ROOT_IMAGE_END`.
const ROOT_IMAGE: std::ops::Range<u64> = 0x40_0000_1000..0x40_001e_f000;

/// The top of the root's initial stack, `ROOT_STACK_TOP`.
const ROOT_STACK_TOP: u64 = 0x40_0020_0000;

/// The ASID that the root takes, the first of an allocator that holds
/// none.
const ROOT_ASID: u64 = 1;

/// The values of the fields of the record `line`: `<name>` and then, after
/// a space each, every field of `fields` in order, `<field>=` with a value,
/// `0x` and 16 lowercase hexadecimal digits for a field marked hexadecimal
/// and else a decimal without leading zeros.
fn record_fields<const N: usize>(
    line: &[u8],
    name: &str,
    fields: [(&str, bool); N],
) -> Result<[u64; N], Failure> {
    let wrong = || {
        Failure::new(format!(
            "{} is not a {name} record of the contract's form",
            line.escape_ascii()
        ))
    };
    let text = std::str::from_utf8(line).map_err(|_| wrong())?;
    let words: Vec<&str> = text.split(' ').collect();
    if words.len() != N + 1 || words[0] != name {
        return Err(wrong());
    }
    let value = |word: &str, (field, hexadecimal): (&str, bool)| {
        let value = word.strip_prefix(field)?.strip_prefix('=')?;
        if hexadecimal {
            let digits = value.strip_prefix("0x")?;
            let lower = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
            (digits.len() == 16 && digits.bytes().all(lower))
                .then(|| u64::from_str_radix(digits, 16).ok())
                .flatten()
        } else {
            let canonical = value == "0" || !value.starts_with('0');
            (canonical && !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()))
                .then(|| value.parse().ok())
                .flatten()
        }
    };
    let mut values = [0; N];
    for (slot, (word, field)) in values.iter_mut().zip(words[1..].iter().zip(fields)) {
        *slot = value(word, field).ok_or_else(wrong)?;
    }
    Ok(values)
}

/// The check of the publication record `line` of an image with `symbols`:
/// `CASXI_PUBLISH start=0x<16> pages=<n>`, with the address and the pages
/// of the RX segment that the directory of its boot bundle gives.
pub fn check_publication(line: &[u8], symbols: &[(String, u64)]) -> Result<(), Failure> {
    let [start, pages] = record_fields(line, "CASXI_PUBLISH", [("start", true), ("pages", false)])?;
    let code = address(symbols, ROOT_DIRECTORY[1])?;
    let expected = address(symbols, ROOT_DIRECTORY[2])?;
    require([start, pages] == [code, expected], || {
        format!(
            "{} does not publish the {expected} pages of the RX segment at {code:#x}",
            line.escape_ascii()
        )
    })
}

/// The check of the record of the entry to EL0 `line` of an image with
/// `symbols`: `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, with the root
/// entry of the directory of its boot bundle, in the range of the root's
/// segments, the stack top of the root and ASID 1.
pub fn check_root_entry(line: &[u8], symbols: &[(String, u64)]) -> Result<(), Failure> {
    let fields = [("entry", true), ("stack", true), ("asid", false)];
    let [entry, stack, asid] = record_fields(line, "CASXI_EL0", fields)?;
    let root = address(symbols, ROOT_DIRECTORY[0])?;
    let held = entry == root && ROOT_IMAGE.contains(&entry);
    require(held && stack == ROOT_STACK_TOP && asid == ROOT_ASID, || {
        format!(
            "{} does not enter the root at {root:#x} with the stack top \
             {ROOT_STACK_TOP:#x} and ASID {ROOT_ASID}",
            line.escape_ascii()
        )
    })
}

/// The check of the record `line` of the time of a transition that ends many waits:
/// `CASXI_SETTLE waits=<n> alone=<n> together=<n>`, with at least [`SETTLED_WAITS`] waits, and
/// the ticks with the wait of the root alone and with all of them, which have no limit.
pub fn check_settle(line: &[u8]) -> Result<(), Failure> {
    let fields = ["waits", "alone", "together"].map(|field| (field, false));
    let [waits, alone, together] = record_fields(line, SETTLE, fields)?;
    require(waits >= SETTLED_WAITS && alone > 0 && together > 0, || {
        format!("{} has too few waits or no time", line.escape_ascii())
    })
}

/// The values of [`ROOT_DIRECTORY`] for the boot bundle `bundle` at the
/// address `start`: the root entry of its header, and the address and the
/// pages of its one root's segment with the access RX.
fn root_directory(bundle: &[u8], start: u64) -> Result<[u64; 3], Failure> {
    let field = |bytes: &[u8], at: usize, width: usize| {
        let mut value = [0; 8];
        value[..width].copy_from_slice(bytes.get(at..at + width)?);
        Some(u64::from_le_bytes(value))
    };
    let wrong = || Failure::new("the boot bundle does not hold the directory of one RX segment");
    let magic = bundle.starts_with(b"KREPIBB1");
    let count = (magic.then(|| field(bundle, 12, 4)).flatten()).ok_or_else(wrong)?;
    let entries = (bundle.get(64..64 + 48 * count as usize)).ok_or_else(wrong)?;
    let code: Vec<[u64; 2]> = (entries.chunks(48))
        .filter(|entry| entry[..8] == [1, 0, 0, 0, 1, 0, 0, 0])
        .filter_map(|entry| {
            Some([
                start + field(entry, 8, 8)?,
                field(entry, 24, 8)?.div_ceil(PAGE),
            ])
        })
        .collect();
    match (field(bundle, 32, 8), &code[..]) {
        (Some(entry), [[address, pages]]) => Ok([entry, *address, *pages]),
        _ => Err(wrong()),
    }
}

/// The values of [`ROOT_DIRECTORY`] for the ELF file `image`, whose boot
/// bundle is `[start, end)`, in one of its load segments.
fn root_values(image: &Path, start: u64, end: u64) -> Result<[u64; 3], Failure> {
    root_directory(&bundle_bytes(image, start, end)?, start)
}

/// The bytes of the boot bundle `[start, end)` of the ELF file `image`, in
/// one of its load segments.
fn bundle_bytes(image: &Path, start: u64, end: u64) -> Result<Vec<u8>, Failure> {
    let data = std::fs::read(image).map_err(|error| file_error(image, error))?;
    let (_, segments) = elf::load_segments(&data)?;
    let holds = |segment: &&elf::LoadSegment| {
        segment.address <= start && end <= segment.address + segment.file_bytes
    };
    let segment = (segments.iter().find(holds)).ok_or_else(|| {
        Failure::new(format!(
            "no load segment holds the boot bundle [{start:#x}, {end:#x})"
        ))
    })?;
    let from = (segment.offset + start - segment.address) as usize;
    Ok(data[from..from + (end - start) as usize].to_vec())
}

/// The kernel sentinel of a test image of processes.
const SENTINEL_SYMBOL: &str = "krepi_test_sentinel";

/// The values that the directory of the boot bundle of an image gives a
/// case of processes: the start and the end of the RX segment of the
/// program and the start of its RW segment.
const SEGMENTS: [&str; 3] = ["code start", "code end", "data start"];

/// The guard page below the root's stack.
const GUARD: std::ops::Range<u64> = 0x40_001e_f000..0x40_001f_0000;

/// The last page of the EL0 range, which no process maps.
const UNMAPPED: u64 = 0x7f_ffff_f000;

/// The values of [`SEGMENTS`] for the boot bundle `bundle`: those of its
/// one root's segment RX and of its first root's segment RW.
fn segment_values(bundle: &[u8]) -> Result<[u64; 3], Failure> {
    let field = |entry: &[u8], at: usize, width: usize| {
        let mut value = [0; 8];
        value[..width].copy_from_slice(&entry[at..at + width]);
        u64::from_le_bytes(value)
    };
    let count = bundle.get(12..16).map_or(0, |count| field(count, 0, 4)) as usize;
    let entries = bundle
        .get(64..64 + 48 * count)
        .unwrap_or_default()
        .chunks(48);
    let segments: Vec<[u64; 3]> = (entries.filter(|entry| field(entry, 0, 4) == 1))
        .map(|entry| [field(entry, 4, 4), field(entry, 32, 8), field(entry, 24, 8)])
        .collect();
    let code: Vec<_> = segments.iter().filter(|segment| segment[0] == 1).collect();
    let data = segments.iter().find(|segment| segment[0] == 3);
    match (bundle.starts_with(b"KREPIBB1"), &code[..], data) {
        (true, [code], Some(data)) => Ok([code[1], code[1] + code[2], data[1]]),
        _ => Err(Failure::new(
            "the boot bundle does not hold one RX segment and an RW segment",
        )),
    }
}

/// The value of `field` of the words `words` of a record, `<field>=<value>`
/// at `index`: a decimal without leading zeros, or `0x` and `digits`
/// lowercase hexadecimal digits.
fn field_value(words: &[&str], index: usize, field: &str, digits: Option<usize>) -> Option<u64> {
    let value = words.get(index)?.strip_prefix(field)?.strip_prefix('=')?;
    match digits {
        Some(digits) => {
            let hex = value.strip_prefix("0x")?;
            let lower = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
            let valid = hex.len() == digits && hex.bytes().all(lower);
            valid.then(|| u64::from_str_radix(hex, 16).ok()).flatten()
        }
        None => {
            let canonical = value == "0" || !value.starts_with('0');
            let valid = canonical && !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit());
            valid.then(|| value.parse().ok()).flatten()
        }
    }
}

/// Whether `address` lies at `site`, for the return address `elr` and the
/// values of `symbols`.
fn at_site(site: Site, value: u64, elr: u64, symbols: &[(String, u64)]) -> Result<bool, Failure> {
    let code = || Ok::<_, Failure>(address(symbols, SEGMENTS[0])?..address(symbols, SEGMENTS[1])?);
    let stack = ROOT_STACK_TOP - 16 * PAGE..ROOT_STACK_TOP;
    Ok(match site {
        Site::Any => true,
        Site::At(address) => value == address,
        Site::Code => code()?.contains(&value) && value.is_multiple_of(4),
        Site::Misaligned => code()?.contains(&value) && value % 4 == 2,
        Site::Stack => stack.contains(&value) && value.is_multiple_of(4),
        Site::Guard => GUARD.contains(&value),
        Site::Unmapped => value == UNMAPPED,
        Site::Sentinel => value == address(symbols, SENTINEL_SYMBOL)?,
        Site::Elr => value == elr,
    })
}

/// The check of the entry record `line` against `entry` for an image with
/// `symbols`: its vector, class, judged syndrome bits and addresses, and
/// for a user fault its cause, its exception class and, for the causes 1
/// to 4 and an alignment fault of class `0x24` or `0x22`, its fault address
/// as its address, else `none`.
pub fn check_entry(line: &[u8], entry: &Entry, symbols: &[(String, u64)]) -> Result<(), Failure> {
    let wrong = || {
        Failure::new(format!(
            "{} is not the entry {}",
            line.escape_ascii(),
            entry.label
        ))
    };
    let text = std::str::from_utf8(line).map_err(|_| wrong())?;
    let words: Vec<&str> = text.split(' ').collect();
    let hex16 = Some(16);
    let value = |index, field, digits| field_value(&words, index, field, digits).ok_or_else(wrong);
    let vector = value(1, "vector", None)?;
    let [esr, elr, far] = [(2, "ESR"), (3, "ELR"), (4, "FAR")].map(|(i, f)| value(i, f, hex16));
    let (esr, elr, far) = (esr?, elr?, far?);
    let class = words.get(5).and_then(|word| word.strip_prefix("class="));
    let mut held = words[0] == "CASXI_ENTRY" && vector == entry.vector;
    held &= class == Some(entry.class) && esr & entry.esr[0] == entry.esr[1];
    held &= at_site(entry.elr, elr, elr, symbols)? && at_site(entry.far, far, elr, symbols)?;
    match entry.cause {
        None => held &= words.len() == 6,
        Some(cause) => {
            let exception = (esr >> 26) & 0x3f;
            let addressed = cause <= 4 || (cause == 5 && [0x24, 0x22].contains(&exception));
            let recorded = words.get(8).and_then(|word| word.strip_prefix("address="));
            held &= words.len() == 9 && value(6, "cause", None)? == cause;
            held &= value(7, "ec", Some(2))? == exception;
            held &= if addressed {
                value(8, "address", hex16)? == far
            } else {
                recorded == Some("none")
            };
        }
    }
    require(held, || {
        format!(
            "{} does not report the entry {}",
            line.escape_ascii(),
            entry.label
        )
    })
}

/// The check of the page record `line` of the process of ASID `asid` for an
/// image with `symbols`, the physical pages of the earlier page records
/// being `seen`: `CASXI_PAGE asid=<n> va=0x<16> pa=0x<16>`, at the start of
/// the RW segment of the bundle and at a page of RAM outside the image and
/// the bundle that no earlier record names.
pub fn check_page(
    line: &[u8],
    asid: u64,
    symbols: &[(String, u64)],
    seen: &mut Vec<u64>,
) -> Result<(), Failure> {
    let fields = [("asid", false), ("va", true), ("pa", true)];
    let [recorded, virtual_address, physical] = record_fields(line, "CASXI_PAGE", fields)?;
    let image = address(symbols, EDGE_SYMBOLS[0])?..address(symbols, BUNDLE_SYMBOLS[1])?;
    let held = recorded == asid
        && virtual_address == address(symbols, SEGMENTS[2])?
        && physical.is_multiple_of(PAGE)
        && (TREE_BASE..RAM_END).contains(&physical)
        && !image.contains(&physical)
        && !seen.contains(&physical);
    seen.push(physical);
    require(held, || {
        format!(
            "{} is not a page of its own for ASID {asid} at the RW segment",
            line.escape_ascii()
        )
    })
}

/// The checks of the runs of the test image of processes of `case`, an
/// image with the digest `image_sha256` and `symbols`: for each run its
/// receipt on the machine of the case, without input; its records, the
/// start record, a record of the kind of each of `lines`, those of `end`
/// and nothing else; each record of `lines`, the page records by
/// [`check_page`], the entry records by [`check_entry`] and the self-checks
/// with no failure; and each self-check of `end`; then the count of runs.
fn judge_processes(
    case: &Case,
    image_sha256: &str,
    symbols: &[(String, u64)],
    runs: &[Run],
    lines: &[Line],
    end: End,
) -> Vec<Check> {
    let (names, last) = end.records();
    let held = |name: &str| format!("CASXI_CHECK name={name} failures=0x{:016x}", 0);
    let mut checks = Vec::new();
    for (index, run) in runs.iter().enumerate() {
        let number = index + 1;
        let receipt = test_image_receipt(run, image_sha256, case.machine);
        checks.push(Check::of(format!("run {number} receipt"), receipt));
        let records = record_lines(&run.transcript).and_then(|records| {
            let start = format!("CASXI_TEST image={}", case.image.target());
            let kinds = lines.iter().map(|line| match line {
                Line::Page(_) => "CASXI_PAGE ",
                Line::Entry(_) => "CASXI_ENTRY ",
                Line::Check(_) => "CASXI_CHECK ",
                Line::Rounds => "CASXI_ROUNDS ",
            });
            let expected = 1 + lines.len() + names.len() + last.len();
            let shaped = records.len() == expected
                && records[0] == start.as_bytes()
                && (records[expected - last.len()..].iter().zip(last))
                    .all(|(record, last)| *record == last.as_bytes())
                && (records[1..].iter().zip(kinds))
                    .all(|(record, kind)| record.starts_with(kind.as_bytes()));
            require(shaped, || {
                format!(
                    "the transcript is not that of the case: {}",
                    run.transcript.escape_ascii()
                )
            })?;
            Ok(records)
        });
        checks.push(Check::of(
            format!("run {number} transcript"),
            records.as_ref().map(|_| ()).map_err(Clone::clone),
        ));
        let missing = || Failure::new("the transcript does not have the record");
        let mut seen = Vec::new();
        for (position, line) in lines.iter().enumerate() {
            let record = records.as_ref().map(|records| records[position + 1]);
            let record = record.map_err(|_| missing());
            let (label, result) = match line {
                Line::Page(asid) => (
                    format!("page asid {asid}"),
                    record.and_then(|record| check_page(record, *asid, symbols, &mut seen)),
                ),
                Line::Entry(entry) => (
                    entry.label.to_string(),
                    record.and_then(|record| check_entry(record, entry, symbols)),
                ),
                Line::Rounds => (
                    "rounds".to_string(),
                    record.and_then(|record| {
                        let fields = [("rounds", false), ("asid", false)];
                        let [rounds, asid] = record_fields(record, "CASXI_ROUNDS", fields)?;
                        require(rounds >= ROUNDS && asid == ROOT_ASID, || {
                            format!(
                                "{} is not {ROUNDS} rounds with ASID 1",
                                record.escape_ascii()
                            )
                        })
                    }),
                ),
                Line::Check(name) => (
                    name.to_string(),
                    record.and_then(|record| {
                        require(record == held(name).as_bytes(), || {
                            format!("the image reports {}", record.escape_ascii())
                        })
                    }),
                ),
            };
            checks.push(Check::of(format!("run {number} {label}"), result));
        }
        for (position, name) in names.iter().enumerate() {
            let record = records
                .as_ref()
                .map(|records| records[1 + lines.len() + position]);
            let result = record.map_err(|_| missing()).and_then(|record| {
                require(record == held(name).as_bytes(), || {
                    format!("the image reports {}", record.escape_ascii())
                })
            });
            checks.push(Check::of(format!("run {number} {name}"), result));
        }
    }
    let expected = case.runs;
    checks.push(Check::of(
        "runs",
        require(runs.len() == expected, || {
            format!("{} runs, not {expected}", runs.len())
        }),
    ));
    checks
}

/// The transcript of the test image `image` that the boot stops with the
/// panic message `message`: the start record, an empty line, `CASXI_PANIC
/// <message>`, a location record `CASXI_PANIC_LOCATION file=<path>
/// line=<n> column=<n>` and `CASXI_HALTED`, each line ending in CR LF, and
/// nothing else.
pub fn check_panic(transcript: &[u8], image: &str, message: &str) -> Result<(), Failure> {
    let lines = record_lines(transcript)?;
    let start = format!("CASXI_TEST image={image}");
    let panic = format!("CASXI_PANIC {message}");
    let held = lines.len() == 5
        && lines[0] == start.as_bytes()
        && lines[1].is_empty()
        && lines[2] == panic.as_bytes()
        && lines[3].starts_with(b"CASXI_PANIC_LOCATION file=")
        && lines[4] == b"CASXI_HALTED";
    require(held, || {
        format!(
            "the transcript {} is not {start}, the panic record {panic} with its location and CASXI_HALTED",
            transcript.escape_ascii()
        )
    })
}

/// The common checks of the receipt of one run of an image with the digest
/// `image_sha256` on `machine`: no errors; ended at its window by the
/// runner; with one Cortex-A76, the host clock and no instruction count;
/// the image of the build; and a transcript of `transcript`.
pub fn check_receipt(
    receipt: &Value,
    image_sha256: &str,
    transcript: &[u8],
    machine: Machine,
) -> Result<(), Failure> {
    require(receipt.get("errors").is_none(), || {
        format!("the run has errors: {}", receipt["errors"])
    })?;
    require(receipt["exit_reason"] == "deadline", || {
        format!(
            "the run ended as {}, not at its window",
            receipt["exit_reason"]
        )
    })?;
    require(receipt["process"]["intentional_shutdown"] == true, || {
        "the runner did not stop QEMU at the window".to_string()
    })?;
    require(receipt["clock"] == "host", || {
        format!("the clock is {}, not host", receipt["clock"])
    })?;
    let command: Vec<&str> = receipt["qemu"]["command"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let follows = |option: &str, value: &str| {
        command
            .windows(2)
            .any(|pair| pair[0] == option && pair[1] == value)
    };
    let machine = machine.option();
    require(follows("-machine", machine), || {
        format!("the QEMU command does not name the machine {machine}")
    })?;
    require(
        follows("-cpu", "cortex-a76") && follows("-smp", "1"),
        || "the QEMU command does not name one Cortex-A76".to_string(),
    )?;
    require(!command.iter().any(|arg| arg.contains("icount")), || {
        "the QEMU command holds an instruction count".to_string()
    })?;
    require(receipt["image"]["sha256"] == image_sha256, || {
        format!(
            "the image digest is {}, not that of the build, {image_sha256}",
            receipt["image"]["sha256"]
        )
    })?;
    require(
        receipt["transcript"]["sha256"] == sha256(transcript).as_str(),
        || "the receipt does not describe the transcript".to_string(),
    )
}

/// The fields of an exception record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub vector: u64,
    pub esr: u64,
    pub elr: u64,
    pub far: u64,
    pub spsr: u64,
    pub class: String,
}

/// The fields of the exception record `line`: `CASXI_EXCEPTION vector=<n>
/// ESR=0x<16> ELR=0x<16> FAR=0x<16> SPSR=0x<16> class=<name>`, the vector in
/// decimal without leading zeros and each register in 16 lowercase
/// hexadecimal digits.
pub fn parse_exception(line: &[u8]) -> Result<Record, Failure> {
    let wrong = || {
        Failure::new(format!(
            "{} is not an exception record of the contract's form",
            line.escape_ascii()
        ))
    };
    let text = std::str::from_utf8(line).map_err(|_| wrong())?;
    let words: Vec<&str> = text.split(' ').collect();
    let ["CASXI_EXCEPTION", vector, esr, elr, far, spsr, class] = words[..] else {
        return Err(wrong());
    };
    let decimal = |word: &str| {
        let digits = word.strip_prefix("vector=")?;
        let canonical = digits == "0" || !digits.starts_with('0');
        (canonical && !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
            .then(|| digits.parse().ok())
            .flatten()
    };
    let register = |word: &str, name: &str| {
        let digits = word.strip_prefix(name)?.strip_prefix("=0x")?;
        let lower = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
        (digits.len() == 16 && digits.bytes().all(lower))
            .then(|| u64::from_str_radix(digits, 16).ok())
            .flatten()
    };
    let class = class.strip_prefix("class=").filter(|name| !name.is_empty());
    Ok(Record {
        vector: decimal(vector).ok_or_else(wrong)?,
        esr: register(esr, "ESR").ok_or_else(wrong)?,
        elr: register(elr, "ELR").ok_or_else(wrong)?,
        far: register(far, "FAR").ok_or_else(wrong)?,
        spsr: register(spsr, "SPSR").ok_or_else(wrong)?,
        class: class.ok_or_else(wrong)?.to_string(),
    })
}

/// The symbols of the image that `exceptions` name, in the order of their
/// first appearance.
pub fn symbols_of(exceptions: &[Exception]) -> Vec<&'static str> {
    let mut names = Vec::new();
    for exception in exceptions {
        let pair = match exception.elr {
            Elr::At(name) => [Some(name), None],
            Elr::Within(low, high) => [Some(low), Some(high)],
        };
        for name in pair.into_iter().flatten() {
            if !names.contains(&name) {
                names.push(name);
            }
        }
    }
    names
}

/// The address of the symbol `name` in `symbols`.
fn address(symbols: &[(String, u64)], name: &str) -> Result<u64, Failure> {
    symbols
        .iter()
        .find(|(symbol, _)| symbol == name)
        .map(|(_, address)| *address)
        .ok_or_else(|| Failure::new(format!("the image has no symbol {name}")))
}

/// Whether the exception record `record` is the `expected` one of an image
/// with `symbols`: its vector, class, syndrome and return address.
pub fn check_exception(
    record: &Record,
    expected: &Exception,
    symbols: &[(String, u64)],
) -> Result<(), Failure> {
    require(record.vector == expected.vector, || {
        format!("the vector is {}, not {}", record.vector, expected.vector)
    })?;
    require(record.class == expected.class, || {
        format!("the class is {}, not {}", record.class, expected.class)
    })?;
    match expected.esr {
        Esr::Exact(esr) => require(record.esr == esr, || {
            format!("the syndrome is {:#018x}, not {esr:#018x}", record.esr)
        })?,
        Esr::Class(class) => require((record.esr >> 26) & 0x3f == class, || {
            format!(
                "the syndrome {:#018x} has not the exception class {class:#04x}",
                record.esr
            )
        })?,
        Esr::Masked(mask, value) => require(record.esr & mask == value, || {
            format!(
                "the syndrome {:#018x} has not the bits {value:#x} of the mask {mask:#x}",
                record.esr
            )
        })?,
        Esr::Any => {}
    }
    match expected.elr {
        Elr::At(name) => {
            let at = address(symbols, name)?;
            require(record.elr == at, || {
                format!(
                    "the return address is {:#018x}, not that of {name}, {at:#018x}",
                    record.elr
                )
            })
        }
        Elr::Within(low, high) => {
            let (from, to) = (address(symbols, low)?, address(symbols, high)?);
            require((from..to).contains(&record.elr), || {
                format!(
                    "the return address {:#018x} is not in [{low}, {high}) = [{from:#018x}, {to:#018x})",
                    record.elr
                )
            })
        }
    }
}

/// The lines of `transcript`, each of which must end in CR LF and hold no
/// other CR or LF.
fn record_lines(transcript: &[u8]) -> Result<Vec<&[u8]>, Failure> {
    let mut lines = Vec::new();
    let mut rest = transcript;
    while !rest.is_empty() {
        let (line, after) = take_line(rest)?;
        require(!line.contains(&b'\r') && !line.contains(&b'\n'), || {
            format!("the line {} holds a CR or an LF", line.escape_ascii())
        })?;
        lines.push(line);
        rest = after;
    }
    Ok(lines)
}

/// The count records, the exception records and the self-check records of
/// a transcript, in order, without their CR LF.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Records<'t> {
    pub counts: Vec<&'t [u8]>,
    pub exceptions: Vec<&'t [u8]>,
    pub checks: Vec<&'t [u8]>,
}

/// The count records, the exception records and the self-check records of
/// the transcript of a test image `image` that a case judges with the count
/// records `counts`, `exceptions` and `end`: the start record `CASXI_TEST
/// image=<image>`; a record of each name of `counts`, which begins with the
/// name and a space; for each expected exception an empty line and an
/// exception record; then, for [`End::Halted`], `CASXI_HALTED`, for
/// [`End::Resumed`] one `CASXI_CHECK` record of each self-check in order and
/// `CASXI_RESUMED`, for [`End::Silent`] those self-check records alone, or for
/// [`End::CoreHalted`] and [`End::Faults`] them, an empty line and the records of a
/// halt of the core; and nothing else. Among the self-checks [`SETTLE`] is a record of that name.
pub fn check_records<'t>(
    transcript: &'t [u8],
    image: &str,
    counts: &[&str],
    exceptions: &[Exception],
    end: End,
) -> Result<Records<'t>, Failure> {
    let lines = record_lines(transcript)?;
    let start = format!("CASXI_TEST image={image}");
    let (checks, last_records) = end.records();
    let expected = 1 + counts.len() + 2 * exceptions.len() + checks.len() + last_records.len();
    require(lines.len() == expected, || {
        format!(
            "the transcript has {} records, not {expected}: {}",
            lines.len(),
            transcript.escape_ascii()
        )
    })?;
    require(lines[0] == start.as_bytes(), || {
        format!(
            "the first record is {}, not {start}",
            lines[0].escape_ascii()
        )
    })?;
    let (count_lines, lines) = lines[1..].split_at(counts.len());
    for (line, name) in count_lines.iter().zip(counts) {
        require(line.starts_with(format!("{name} ").as_bytes()), || {
            format!("the record {} is not {name}", line.escape_ascii())
        })?;
    }
    let mut records = Vec::new();
    for pair in lines[..2 * exceptions.len()].chunks(2) {
        require(
            pair[0].is_empty() && pair[1].starts_with(b"CASXI_EXCEPTION "),
            || {
                format!(
                    "{} and {} are not a line break and an exception record",
                    pair[0].escape_ascii(),
                    pair[1].escape_ascii()
                )
            },
        )?;
        records.push(pair[1]);
    }
    let rest = &lines[2 * exceptions.len()..];
    let check_lines = &rest[..checks.len()];
    for (line, name) in check_lines.iter().zip(checks) {
        let prefix = match *name {
            SETTLE => format!("{SETTLE} "),
            name => format!("CASXI_CHECK name={name} failures=0x"),
        };
        require(line.starts_with(prefix.as_bytes()), || {
            format!("the record {} is not the check {name}", line.escape_ascii())
        })?;
    }
    for (line, last) in rest[checks.len()..].iter().zip(last_records) {
        require(*line == last.as_bytes(), || {
            format!("the last record is {}, not {last}", line.escape_ascii())
        })?;
    }
    Ok(Records {
        counts: count_lines.to_vec(),
        exceptions: records,
        checks: check_lines.to_vec(),
    })
}

/// The checks of the runs of the test image of `case`, an image with the
/// digest `image_sha256` and `symbols` on a machine whose device tree has
/// `tree` bytes: for each run its receipt on the machine of the case,
/// without input; the records of its transcript; for the case of the boot
/// memory each count record, which must be that of [`boot_counts`], and for
/// the case of the object table each allocation record, which must be that
/// of [`object_records`], for a case of [`Judgment::ChecksFirst`] each
/// self-check before the exception records, which must report no failure,
/// and for a case of [`Judgment::RootBoot`] its publication record, by
/// [`check_publication`], and its record of the entry
/// to EL0, by [`check_root_entry`], and those of [`End::Faults`]; each expected
/// exception record; and
/// each self-check, which passes when the image reports no failure, or by [`check_settle`]; then
/// the count of runs, for the case of kernel memory the edge of its image,
/// for those of the boot memory, of the object table and of
/// [`Judgment::RootBoot`], when they have more than one run, the identity of
/// the transcripts, and for each case of [`Judgment::RootBoot`] the
/// `disassembly` of the return to EL0 of its image, by
/// [`disassembly::switches_without_invalidation`]. A case of the default
/// image is judged by [`judge`], and the case of a record that does not fit
/// by [`judge_too_large`].
pub fn judge_records(
    case: &Case,
    image_sha256: &str,
    symbols: &[(String, u64)],
    tree: Option<u64>,
    disassembly: Option<&str>,
    runs: &[Run],
) -> Vec<Check> {
    let known =
        || tree.ok_or_else(|| Failure::new("the size of the tree of the machine is not known"));
    let (exceptions, end, counts) = match case.judgment {
        Judgment::ColdBootEcho => return judge(image_sha256, runs),
        Judgment::RecordTooLarge => {
            return judge_too_large(case, image_sha256, symbols, tree, runs);
        }
        Judgment::Processes(lines, end) => {
            return judge_processes(case, image_sha256, symbols, runs, lines, end);
        }
        Judgment::Records(exceptions, end) | Judgment::KernelMemory(exceptions, end) => {
            (exceptions, end, None)
        }
        Judgment::RootBoot(end) => (&[][..], end, None),
        Judgment::BootMemory(end) => {
            let records = known().and_then(|tree| boot_counts(symbols, tree));
            let labels = ["memory counts", "table counts"].map(str::to_string);
            let expected = (
                COUNT_RECORDS.to_vec(),
                labels.to_vec(),
                records.map(Vec::from),
            );
            (&[][..], end, Some(expected))
        }
        Judgment::ObjectTable(end) => {
            let records = known().and_then(|tree| object_records(symbols, tree));
            let labels = ALLOCATIONS.map(|name| format!("allocation {name}"));
            let names = vec!["CASXI_ALLOCATION"; ALLOCATIONS.len()];
            (&[][..], end, Some((names, labels.to_vec(), records)))
        }
        Judgment::ChecksFirst(checks, exceptions) => {
            let held = checks
                .iter()
                .map(|name| format!("CASXI_CHECK name={name} failures=0x{:016x}", 0));
            let labels = checks.iter().map(|name| name.to_string()).collect();
            let names = vec!["CASXI_CHECK"; checks.len()];
            (
                exceptions,
                End::Halted,
                Some((names, labels, Ok(held.collect()))),
            )
        }
    };
    let faults: &[Entry] = match end {
        End::Faults(entries, _) => entries,
        _ => &[],
    };
    let root = [&ROOT_RECORDS[..], &vec!["CASXI_ENTRY"; faults.len()]].concat();
    let names: &[&str] = match (&counts, case.judgment) {
        (Some((names, _, _)), _) => names,
        (None, Judgment::RootBoot(_)) => &root,
        (None, _) => &[],
    };
    let (image, machine) = (case.image.target(), case.machine);
    let mut checks = Vec::new();
    for (index, run) in runs.iter().enumerate() {
        let number = index + 1;
        let receipt = test_image_receipt(run, image_sha256, machine);
        checks.push(Check::of(format!("run {number} receipt"), receipt));
        let parsed = check_records(&run.transcript, image, names, exceptions, end);
        let missing = || Failure::new("the transcript does not have the record");
        checks.push(Check::of(
            format!("run {number} transcript"),
            parsed.as_ref().map(|_| ()).map_err(Clone::clone),
        ));
        if let Some((_, labels, expected)) = &counts {
            for (position, label) in labels.iter().enumerate() {
                let result = expected.clone().and_then(|lines| {
                    let records = parsed.as_ref().map_err(|_| missing())?;
                    let line = records.counts[position];
                    require(line == lines[position].as_bytes(), || {
                        format!(
                            "the image reports {}, not {}",
                            line.escape_ascii(),
                            lines[position]
                        )
                    })
                });
                checks.push(Check::of(format!("run {number} {label}"), result));
            }
        }
        if let Judgment::RootBoot(_) = case.judgment {
            let records = parsed.as_ref().map_err(|_| missing());
            let publication =
                (records.clone()).and_then(|r| check_publication(r.counts[0], symbols));
            checks.push(Check::of(format!("run {number} publication"), publication));
            let entry = (records.clone()).and_then(|r| check_root_entry(r.counts[1], symbols));
            checks.push(Check::of(format!("run {number} root entry"), entry));
            for (position, entry) in faults.iter().enumerate() {
                let line = records.clone().map(|records| records.counts[2 + position]);
                let result = line.and_then(|line| check_entry(line, entry, symbols));
                checks.push(Check::of(format!("run {number} {}", entry.label), result));
            }
        }
        for (position, expected) in exceptions.iter().enumerate() {
            let result = parsed
                .as_ref()
                .map_err(|_| missing())
                .and_then(|records| parse_exception(records.exceptions[position]))
                .and_then(|record| check_exception(&record, expected, symbols));
            checks.push(Check::of(
                format!("run {number} exception {}", position + 1),
                result,
            ));
        }
        for (position, name) in end.records().0.iter().enumerate() {
            let result = parsed.as_ref().map_err(|_| missing()).and_then(|records| {
                let line = records.checks[position];
                if *name == SETTLE {
                    return check_settle(line);
                }
                let held = format!("CASXI_CHECK name={name} failures=0x{:016x}", 0);
                require(line == held.as_bytes(), || {
                    format!("the image reports {}", line.escape_ascii())
                })
            });
            checks.push(Check::of(format!("run {number} {name}"), result));
        }
    }
    let expected = case.runs;
    checks.push(Check::of(
        "runs",
        require(runs.len() == expected, || {
            format!("{} runs, not {expected}", runs.len())
        }),
    ));
    match case.judgment {
        Judgment::KernelMemory(..) => checks.push(Check::of("image edges", check_edges(symbols))),
        Judgment::BootMemory(_) | Judgment::ObjectTable(_) | Judgment::RootBoot(_)
            if expected > 1 =>
        {
            checks.push(Check::of(
                "identical transcripts",
                require(
                    runs.windows(2)
                        .all(|pair| pair[0].transcript == pair[1].transcript),
                    || "the transcripts of the runs differ".to_string(),
                ),
            ))
        }
        Judgment::ColdBootEcho
        | Judgment::Records(..)
        | Judgment::RecordTooLarge
        | Judgment::Processes(..)
        | Judgment::ChecksFirst(..)
        | Judgment::BootMemory(_)
        | Judgment::ObjectTable(_)
        | Judgment::RootBoot(_) => {}
    }
    if let Judgment::RootBoot(_) = case.judgment {
        let unknown = || Failure::new("the disassembly of the image is not known");
        let switch =
            (disassembly.ok_or_else(unknown)).and_then(disassembly::switches_without_invalidation);
        checks.push(Check::of("switch without TLB invalidation", switch));
    }
    checks
}

/// The receipt of one run of a test image with the digest `image_sha256` on
/// `machine`: the checks of [`check_receipt`], and no input sent.
fn test_image_receipt(run: &Run, image_sha256: &str, machine: Machine) -> Result<(), Failure> {
    check_receipt(&run.receipt, image_sha256, &run.transcript, machine)?;
    require(run.receipt.get("input").is_none(), || {
        "the run sent input to the image".to_string()
    })
}

/// The checks of the runs of the test image of `case`, an image with the
/// digest `image_sha256` and `symbols` whose capacity record does not fit,
/// on a machine whose device tree has `tree` bytes: for each run its
/// receipt, without input, and its transcript, the panic of
/// [`check_panic`] with `objects: InsufficientMemory`; then the count of
/// runs, and that the record of the image needs more pages than the free
/// ranges hold by check 5 of the objects contract, so that the panic is
/// the outcome that the contract gives.
fn judge_too_large(
    case: &Case,
    image_sha256: &str,
    symbols: &[(String, u64)],
    tree: Option<u64>,
    runs: &[Run],
) -> Vec<Check> {
    let mut checks = Vec::new();
    for (index, run) in runs.iter().enumerate() {
        let number = index + 1;
        let receipt = test_image_receipt(run, image_sha256, case.machine);
        checks.push(Check::of(format!("run {number} receipt"), receipt));
        let image = case.image.target();
        let transcript = check_panic(&run.transcript, image, INSUFFICIENT_MEMORY);
        checks.push(Check::of(format!("run {number} transcript"), transcript));
    }
    checks.push(Check::of(
        "runs",
        require(runs.len() == case.runs, || {
            format!("{} runs, not {}", runs.len(), case.runs)
        }),
    ));
    let mut record = DEFAULT_RECORD;
    record[5] = TOO_LARGE_SLOTS;
    let unknown = || Failure::new("the size of the tree of the machine is not known");
    let refused = (tree.ok_or_else(unknown))
        .and_then(|tree| free_ranges(symbols, tree))
        .and_then(|free| {
            require(!record_fits(record, &free), || {
                "the record of the image fits the free pages".to_string()
            })
        });
    checks.push(Check::of("record exceeds the free pages", refused));
    checks
}

/// The path of the executable of the target `target`, the default image or
/// a test image, in the messages that `cargo build
/// --message-format=json-render-diagnostics` printed: the last artifact
/// message of the target with an executable.
pub fn executable_from_messages(messages: &str, target: &str) -> Option<PathBuf> {
    messages
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|message| {
            message["reason"] == "compiler-artifact" && message["target"]["name"] == target
        })
        .filter_map(|message| message["executable"].as_str().map(PathBuf::from))
        .next_back()
}

/// The test images of [`CASES`], each once, in order.
pub fn test_images() -> Vec<&'static str> {
    let mut names = Vec::new();
    for case in &CASES {
        if let Image::Test(name) = case.image
            && !names.contains(&name)
        {
            names.push(name);
        }
    }
    names
}

/// The command that builds the default image and the test images, the
/// Cargo executable first. It selects the board crate with `-p`, the
/// default image with `--bin` and each test image with `--example`.
pub fn build_command() -> Vec<String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let mut command: Vec<String> = [
        cargo.as_str(),
        "build",
        "--locked",
        "--release",
        "--target",
        TARGET,
        "-p",
        PACKAGE,
        "--bin",
        DEFAULT_IMAGE,
    ]
    .map(str::to_string)
    .to_vec();
    for name in test_images() {
        command.extend(["--example".to_string(), name.to_string()]);
    }
    command.push("--message-format=json-render-diagnostics".to_string());
    command
}

/// Builds the boot bundles with [`bundle::build`] and then the images in
/// `kernel/` of the repository `root`, with `KREPI_BUNDLES` naming their
/// directory, writing the standard error of both builds to `log`:
/// the record of the build and the messages of Cargo, or why the build
/// failed.
fn build(root: &Path, log: &Path) -> (Value, Result<String, Failure>) {
    let command = build_command();
    let mut record = json!({
        "bundle": {"command": bundle::build_command(), "directory": "user"},
        "command": command,
        "directory": "kernel",
        "log": BUILD_LOG,
        "exit_code": null,
    });
    let (bundles, mut stderr) = bundle::build(root);
    let bundles = match bundles {
        Ok(path) => path,
        Err(Failure(error)) => {
            let written = write_new(log, &stderr);
            let failure = Failure::new(format!("{error}; see {BUILD_LOG}"));
            return (record, written.and(Err(failure)));
        }
    };
    let output = Command::new(&command[0])
        .args(&command[1..])
        .current_dir(root.join("kernel"))
        .env(bundle::VARIABLE, &bundles)
        .stdin(Stdio::null())
        .output();
    let output = match output {
        Ok(output) => output,
        Err(error) => return (record, Err(file_error(Path::new(&command[0]), error))),
    };
    record["exit_code"] = output.status.code().into();
    stderr.extend_from_slice(&output.stderr);
    if let Err(failure) = write_new(log, &stderr) {
        return (record, Err(failure));
    }
    if !output.status.success() {
        return (
            record,
            Err(Failure::new(format!(
                "the build of the images failed with {}; see {BUILD_LOG}",
                output.status
            ))),
        );
    }
    (
        record,
        Ok(String::from_utf8_lossy(&output.stdout).into_owned()),
    )
}

/// One built image: its path, size and digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Built {
    pub path: PathBuf,
    pub bytes: usize,
    pub sha256: String,
}

/// The image `target` of the build whose Cargo messages are `messages`.
fn built(messages: &str, target: &str) -> Result<Built, Failure> {
    let path = executable_from_messages(messages, target)
        .ok_or_else(|| Failure::new(format!("the build named no executable of {target}")))?;
    let bytes = std::fs::read(&path).map_err(|error| file_error(&path, error))?;
    Ok(Built {
        sha256: sha256(&bytes),
        bytes: bytes.len(),
        path,
    })
}

/// The lines of `rustc -vV` run in `kernel`, or null.
fn toolchain(kernel: &Path) -> Value {
    let output = Command::new("rustc")
        .arg("-vV")
        .current_dir(kernel)
        .stdin(Stdio::null())
        .output();
    match output {
        Ok(output) if output.status.success() => String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(str::to_string)
            .collect::<Vec<_>>()
            .into(),
        _ => Value::Null,
    }
}

/// The commit that `git rev-parse HEAD` names in `root`, or null.
fn commit(root: &Path) -> Value {
    let output = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(root)
        .stdin(Stdio::null())
        .output();
    match output {
        Ok(output) if output.status.success() => {
            String::from_utf8_lossy(&output.stdout).trim().into()
        }
        _ => Value::Null,
    }
}

/// How the runs of a case ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Every run ran and every check held.
    Pass,
    /// Every run ran, and a check failed.
    Fail,
    /// A run could not run.
    Error,
    /// An interrupt ended a run.
    Interrupted,
}

impl Outcome {
    /// The status that the suite receipt records.
    pub fn name(self) -> &'static str {
        match self {
            Outcome::Pass => "PASS",
            Outcome::Fail => "FAIL",
            Outcome::Error => "ERROR",
            Outcome::Interrupted => "INTERRUPTED",
        }
    }

    /// The exit status of the suite.
    pub fn code(self) -> i32 {
        match self {
            Outcome::Pass => 0,
            Outcome::Fail => 1,
            Outcome::Error => 2,
            Outcome::Interrupted => 130,
        }
    }
}

/// The image that a case runs: its path, its digest and the addresses of
/// the symbols that the case needs.
#[derive(Clone, Copy, Debug)]
pub struct Subject<'s> {
    pub image: &'s Path,
    pub sha256: &'s str,
    pub symbols: &'s [(String, u64)],
    /// The size of the device tree of the machine of the case, which the
    /// cases of the boot memory and of the object table need.
    pub tree: Option<u64>,
    /// The disassembly of the return to EL0 of the image, which a case of
    /// [`Judgment::RootBoot`] needs.
    pub disassembly: Option<&'s str>,
}

/// The input of each run of `case`: the challenge after the ready record
/// for the case of the default image, and none for the cases of the test
/// images.
pub fn case_inputs(case: &Case) -> Vec<Input> {
    match case.judgment {
        Judgment::ColdBootEcho => vec![Input {
            after: READY.to_vec(),
            bytes: CHALLENGE.to_vec(),
        }],
        Judgment::Records(..)
        | Judgment::KernelMemory(..)
        | Judgment::BootMemory(_)
        | Judgment::ObjectTable(_)
        | Judgment::RecordTooLarge
        | Judgment::RootBoot(_)
        | Judgment::Processes(..)
        | Judgment::ChecksFirst(..) => Vec::new(),
    }
}

/// Runs `case` on the image of `subject` with the QEMU `qemu`, each run
/// into `<output>/<case>-<n>`; the entry of the case in the suite receipt
/// and its outcome. `progress` gets a line for each run. A run that the
/// runner cannot start ends the case as `Error`, and an interrupted run as
/// `Interrupted`, without the runs after it.
pub fn run_case<'a>(
    case: &Case,
    subject: Subject<'_>,
    qemu: Option<&Path>,
    output: &Path,
    timing: &Timing,
    arm: &mut dyn FnMut() -> Result<&'a AtomicI32, Failure>,
    progress: &mut dyn FnMut(&str),
) -> (Value, Outcome) {
    let options = Options {
        image: subject.image.to_path_buf(),
        timeout: RUN_WINDOW,
        max_bytes: RUN_MAX_BYTES,
        clock: Clock::Host,
        qemu: qemu.map(Path::to_path_buf),
        output: None,
    };
    let inputs = case_inputs(case);
    let mut runs = Vec::new();
    let mut entries = Vec::new();
    let mut stopped = None;
    for number in 1..=case.runs {
        let name = format!("{}-{number}", case.name);
        let directory = output.join(&name);
        let result =
            qemu_run::run_image_on(case.machine, &options, &inputs, &directory, timing, arm);
        let receipt = match result {
            Ok(receipt) => receipt,
            Err(Failure(error)) => {
                progress(&format!(
                    "{name}: the run could not start: {}",
                    render(&error)
                ));
                entries.push(json!({"directory": name, "error": error}));
                stopped = Some(Outcome::Error);
                break;
            }
        };
        let transcript =
            std::fs::read(directory.join(qemu_run::TRANSCRIPT_FILE)).unwrap_or_default();
        let reason = receipt["exit_reason"]
            .as_str()
            .unwrap_or("error")
            .to_string();
        progress(&format!(
            "{name}: {reason}, {} bytes of serial output",
            transcript.len()
        ));
        entries.push(json!({
            "directory": name,
            "exit_reason": reason,
            "receipt_sha256": sha256(to_json(&receipt).as_bytes()),
            "transcript_sha256": sha256(&transcript),
        }));
        runs.push(Run {
            receipt,
            transcript,
        });
        if reason == "interrupted" {
            stopped = Some(Outcome::Interrupted);
            break;
        }
    }
    let checks = judge_records(
        case,
        subject.sha256,
        subject.symbols,
        subject.tree,
        subject.disassembly,
        &runs,
    );
    let outcome = stopped.unwrap_or(if checks.iter().all(|check| check.failure.is_none()) {
        Outcome::Pass
    } else {
        Outcome::Fail
    });
    let entry = json!({
        "name": case.name,
        "criterion": case.criterion,
        "image": case.image.target(),
        "machine": case.machine.option(),
        "status": outcome.name(),
        "runs": entries,
        "checks": checks.iter().map(Check::report).collect::<Vec<_>>(),
    });
    (entry, outcome)
}

/// The outcome of a suite whose cases ended as `outcomes`: `Interrupted`
/// if one was, else `Error` if one was, else `Fail` if one failed, else
/// `Pass`.
pub fn suite_outcome(outcomes: &[Outcome]) -> Outcome {
    [Outcome::Interrupted, Outcome::Error, Outcome::Fail]
        .into_iter()
        .find(|worst| outcomes.contains(worst))
        .unwrap_or(Outcome::Pass)
}

/// The check of the notes of the default image `image`: the `llvm-readobj`
/// of the `llvm-tools` component of the toolchain that `root` pins, which
/// [`symbolize::llvm_tool`] finds, reads them with `--notes` within the
/// bounds of [`symbolize::bounded_command`] and must list the GNU build-id
/// note without a warning; it warns, and still exits with 0, for a note
/// section aligned to more than the 4 or 8 bytes of a note.
pub fn check_notes(root: &Path, image: &Path) -> Result<(), Failure> {
    let tool = symbolize::llvm_tool(root, "llvm-readobj")?;
    let command = [tool.as_os_str(), OsStr::new("--notes"), image.as_os_str()];
    let output = symbolize::bounded_command(
        &command,
        symbolize::TOOL_TIMEOUT,
        symbolize::MAX_TOOL_OUTPUT,
    )?;
    notes_hold_the_build_id(&output)
}

/// Whether the output of `llvm-readobj --notes` lists the GNU build-id note
/// and holds no warning.
fn notes_hold_the_build_id(output: &str) -> Result<(), Failure> {
    let read = output.contains("Type: NT_GNU_BUILD_ID") && !output.contains("warning:");
    require(read, || {
        format!(
            "llvm-readobj --notes does not read the build-id note: {}",
            output.trim()
        )
    })
}

/// The size of the device tree that QEMU builds for the machine of `case`
/// with the image `image`: the QEMU `qemu`, run with the arguments of a run
/// of the case and with `dumpdtb=<directory>/<case>-tree.dtb` added to the
/// machine, writes the tree into that file and exits, its standard error in
/// `<case>-tree.log`; the size is the `totalsize` of the header of the tree.
/// The dump is no run of the case and has no receipt. QEMU must exit with 0
/// within [`RUN_WINDOW`] seconds and write a tree, or the dump fails.
pub fn machine_tree(
    case: &Case,
    image: &Path,
    qemu: Option<&Path>,
    directory: &Path,
) -> Result<u64, Failure> {
    let file = directory.join(format!("{}-tree.dtb", case.name));
    let log = directory.join(format!("{}-tree.log", case.name));
    let mut command = crate::qemu::build_command_on(image, qemu, Clock::Host, case.machine)?;
    let dump = format!("{},dumpdtb={}", case.machine.option(), file.display());
    for argument in command
        .iter_mut()
        .filter(|arg| *arg == case.machine.option())
    {
        argument.clone_from(&dump);
    }
    let stderr = std::fs::File::create_new(&log).map_err(|error| file_error(&log, error))?;
    let mut child = Command::new(&command[0])
        .args(&command[1..])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(stderr)
        .spawn()
        .map_err(|error| file_error(Path::new(&command[0]), error))?;
    let deadline = Instant::now() + Duration::from_secs_f64(RUN_WINDOW);
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return Err(Failure::new("QEMU did not exit after the dump of the tree"));
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    require(status.success(), || {
        format!(
            "the dump of the tree failed with {status}; see {}",
            log.display()
        )
    })?;
    let tree = std::fs::read(&file).map_err(|error| file_error(&file, error))?;
    require(
        tree.len() >= 8 && tree[..4] == [0xd0, 0x0d, 0xfe, 0xed],
        || format!("{} holds no device tree", file.display()),
    )?;
    let size = u64::from(u32::from_be_bytes([tree[4], tree[5], tree[6], tree[7]]));
    require(size <= tree.len() as u64, || {
        format!("the tree of {size} bytes is longer than its dump")
    })?;
    Ok(size)
}

/// What the judgment of a case reads beside its runs: the symbols of its
/// image, for the cases of the boot memory and of the object table the size
/// of the device tree of its machine, and for a case of [`Judgment::RootBoot`]
/// the disassembly of the return to EL0 of its image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub symbols: Vec<(String, u64)>,
    pub tree: Option<u64>,
    pub disassembly: Option<String>,
}

/// The facts of `case` for the ELF file `image`, which the suite and
/// `cargo xtask suite` take before the runs of the case: the symbols that
/// the case needs, for the cases of the boot memory and of the object
/// table the size that [`machine_tree`] dumps into `directory` with the
/// QEMU `qemu`, and for a case of [`Judgment::RootBoot`] the disassembly of
/// [`disassembly::disassemble`] with the toolchain of the repository
/// `root`.
pub fn case_facts(
    case: &Case,
    image: &Path,
    qemu: Option<&Path>,
    directory: &Path,
    root: &Path,
) -> Result<Facts, Failure> {
    let symbols = case_symbols(case, image)?;
    let tree = match case.judgment {
        Judgment::BootMemory(_) | Judgment::ObjectTable(_) | Judgment::RecordTooLarge => {
            Some(machine_tree(case, image, qemu, directory)?)
        }
        _ => None,
    };
    let disassembly = match case.judgment {
        Judgment::RootBoot(_) => Some(disassembly::disassemble(root, image)?),
        _ => None,
    };
    Ok(Facts {
        symbols,
        tree,
        disassembly,
    })
}

/// A lookup of a symbol in an ELF file.
type Lookup = fn(&Path, &str) -> Result<u64, Failure>;

/// The symbols that `case` needs from its image, read from the ELF file
/// `image`: those of its exception records, each in its section or
/// absolute, and the link symbols of the edge of the image for the cases of
/// kernel memory and of the object table, of all its parts for the case of
/// the boot memory and of its boot bundle for a case of [`Judgment::RootBoot`],
/// which may end their section; for the last, then, the values of
/// [`ROOT_DIRECTORY`] that the directory of the bundle gives.
fn case_symbols(case: &Case, image: &Path) -> Result<Vec<(String, u64)>, Failure> {
    let (sites, bounds) = match case.judgment {
        Judgment::ColdBootEcho => (Vec::new(), Vec::new()),
        Judgment::Records(exceptions, _) | Judgment::ChecksFirst(_, exceptions) => {
            (symbols_of(exceptions), Vec::new())
        }
        Judgment::KernelMemory(exceptions, _) => (symbols_of(exceptions), EDGE_SYMBOLS.to_vec()),
        Judgment::BootMemory(_) => (Vec::new(), LINK_SYMBOLS.to_vec()),
        Judgment::ObjectTable(_) | Judgment::RecordTooLarge => (Vec::new(), EDGE_SYMBOLS.to_vec()),
        Judgment::RootBoot(End::Faults(..)) => (vec![SENTINEL_SYMBOL], BUNDLE_SYMBOLS.to_vec()),
        Judgment::RootBoot(_) => (Vec::new(), BUNDLE_SYMBOLS.to_vec()),
        Judgment::Processes(lines, _) => {
            let sentinel = lines
                .iter()
                .any(|line| matches!(line, Line::Entry(entry) if entry.far == Site::Sentinel));
            let sites = if sentinel {
                vec![SENTINEL_SYMBOL]
            } else {
                Vec::new()
            };
            (sites, [BUNDLE_SYMBOLS, EDGE_SYMBOLS].concat())
        }
    };
    let lookups: [(Vec<&str>, Lookup); 2] =
        [(sites, elf::symbol_address), (bounds, elf::bound_address)];
    let mut symbols = Vec::new();
    for (names, lookup) in lookups {
        for name in names {
            let address = lookup(image, name)
                .map_err(|Failure(error)| Failure::new(format!("{name}: {error}")))?;
            symbols.push((name.to_string(), address));
        }
    }
    if let Judgment::RootBoot(_) = case.judgment {
        let [start, end] = BUNDLE_SYMBOLS.map(|name| address(&symbols, name));
        let values = root_values(image, start?, end?)?;
        symbols.extend(ROOT_DIRECTORY.map(str::to_string).into_iter().zip(values));
    }
    if let Judgment::Processes(..) = case.judgment {
        let [start, end] = BUNDLE_SYMBOLS.map(|name| address(&symbols, name));
        let bundle = bundle_bytes(image, start?, end?)?;
        let values = segment_values(&bundle)?;
        symbols.extend(SEGMENTS.map(str::to_string).into_iter().zip(values));
    }
    Ok(symbols)
}

/// The command entry point: the lines go to the standard streams, the
/// interrupt handlers are installed immediately before the first QEMU
/// starts, and the runs wait as `Timing::QEMU_VIRT` gives. Returns the exit
/// status of the process.
pub fn main(root: &Path, args: &[String]) -> i32 {
    with_process_console(|console| run_with(root, args, &Timing::QEMU_VIRT, console))
}

/// [`main`] with the time values `timing` and the streams and interrupt
/// handlers of `console`.
pub fn run_with(root: &Path, args: &[String], timing: &Timing, console: &mut Console) -> i32 {
    let mut streams = Streams::new(PROG, console);
    let code = run(root, args, timing, &mut streams);
    streams.exit(code)
}

fn run(root: &Path, args: &[String], timing: &Timing, streams: &mut Streams) -> i32 {
    let options = match parse(args) {
        Ok(options) => options,
        Err(error) => return streams.clap_error(&error),
    };
    let output = pure_path(
        &options
            .output
            .clone()
            .unwrap_or_else(|| run_directory(root, OUTPUT_DIR)),
    );
    if let Err(Failure(error)) = create_output(&output) {
        streams.warn(&format!("QEMU boot suite failed: {}", render(&error)));
        return 2;
    }
    let started_at = utc_now();
    let kernel = root.join("kernel");
    let mut report = json!({
        "schema_version": 1,
        "started_at": started_at,
        "commit": commit(root),
        "github": GITHUB.iter().map(|name| (name.to_string(), std::env::var(name).ok().into())).collect::<serde_json::Map<String, Value>>(),
        "toolchain": toolchain(&kernel),
        "images": null,
        "cases": [],
    });
    let (build_record, messages) = build(root, &output.join(BUILD_LOG));
    report["build"] = build_record;
    let targets = std::iter::once(DEFAULT_IMAGE).chain(test_images());
    let images = messages.and_then(|messages| {
        targets
            .map(|target| Ok((target, built(&messages, target)?)))
            .collect::<Result<Vec<_>, Failure>>()
    });
    let outcome = match images {
        Err(Failure(error)) => {
            streams.warn(&format!("QEMU boot suite failed: {}", render(&error)));
            report["errors"] = json!([error]);
            Outcome::Error
        }
        Ok(images) => {
            report["images"] = images
                .iter()
                .map(|(target, image)| {
                    let entry = json!({
                        "path": image.path.to_string_lossy(),
                        "bytes": image.bytes,
                        "sha256": image.sha256,
                    });
                    (target.to_string(), entry)
                })
                .collect::<serde_json::Map<String, Value>>()
                .into();
            let mut cases = Vec::new();
            let mut outcomes = Vec::new();
            let (_, default) = images
                .iter()
                .find(|(target, _)| *target == DEFAULT_IMAGE)
                .expect("the default image is built");
            let notes = Check::of("default image notes", check_notes(root, &default.path));
            if let Some(detail) = &notes.failure {
                streams.print(&format!("FAILED default image notes: {detail}"));
                outcomes.push(Outcome::Fail);
            }
            report["notes"] = notes.report();
            for case in &CASES {
                let (_, image) = images
                    .iter()
                    .find(|(target, _)| *target == case.image.target())
                    .expect("every image of a case is built");
                let mut lines = Vec::new();
                let facts = case_facts(case, &image.path, options.qemu.as_deref(), &output, root);
                let (entry, outcome) = match facts {
                    Err(Failure(error)) => {
                        lines.push(format!("{}: {}", case.name, render(&error)));
                        let entry = json!({
                            "name": case.name,
                            "criterion": case.criterion,
                            "status": Outcome::Error.name(),
                            "error": error,
                        });
                        (entry, Outcome::Error)
                    }
                    Ok(facts) => run_case(
                        case,
                        Subject {
                            image: &image.path,
                            sha256: &image.sha256,
                            symbols: &facts.symbols,
                            tree: facts.tree,
                            disassembly: facts.disassembly.as_deref(),
                        },
                        options.qemu.as_deref(),
                        &output,
                        timing,
                        streams.console.arm,
                        &mut |line| lines.push(line.to_string()),
                    ),
                };
                for line in &lines {
                    streams.print(line);
                }
                cases.push(entry);
                outcomes.push(outcome);
                if outcome == Outcome::Interrupted {
                    break;
                }
            }
            report["cases"] = cases.into();
            suite_outcome(&outcomes)
        }
    };
    report["status"] = outcome.name().into();
    report["finished_at"] = utc_now().into();
    report.sort_all_objects();
    if let Err(Failure(error)) = write_new(&output.join(SUMMARY_FILE), to_json(&report).as_bytes())
    {
        streams.warn(&format!("QEMU boot suite failed: {}", render(&error)));
        return 2;
    }
    for check in report["cases"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|case| case["checks"].as_array().into_iter().flatten())
        .filter(|check| check["status"] == "FAIL")
    {
        streams.print(&format!(
            "FAILED {}: {}",
            check["name"].as_str().unwrap_or_default(),
            check["detail"].as_str().unwrap_or_default()
        ));
    }
    let summary = std::fs::canonicalize(&output)
        .unwrap_or_else(|_| output.clone())
        .join(SUMMARY_FILE);
    streams.print(&format!("{}: {}", outcome.name(), summary.display()));
    outcome.code()
}

#[cfg(test)]
mod tests;
