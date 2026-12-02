//! Fault symbolization: the command `cargo xtask symbolize`, which resolves
//! the AArch64 instruction addresses of a fault record, such as its program
//! counter, its link register and the return addresses of its frame
//! records, against the ELF of the image that wrote the record.
//!
//! ```sh
//! cargo xtask symbolize --elf PATH --build-id ID [--return-address] \
//!     [--no-lines] [--json] ADDRESS...
//! ```
//!
//! The command reads `PATH` with the bounded reader of [`crate::elf`] and
//! requires its GNU build-id to equal `ID`, 40 hexadecimal digits in either
//! case, as the record gives it: a record of another link is refused, not
//! resolved against the wrong symbols. A build-id identifies a link result;
//! it is no signature and no tamper-proof digest, so the report also gives
//! the SHA-256 of the bytes that were read, which every later step uses.
//! Each `ADDRESS`, 1 to [`MAX_ADDRESSES`] of them, is `0x` followed by 1 to
//! 16 hexadecimal digits and a multiple of 4. With `--return-address`, 4 is
//! subtracted from each address before the lookup, so that a saved return
//! address resolves to the call that saved it; an address below 4 is then
//! refused.
//!
//! An address in an executable load segment resolves to the function symbol
//! that contains it, as [`elf::symbol_at`] finds it, with its offset into
//! the function (`resolved`); in such a segment but in no function it is
//! `unknown`, and elsewhere `outside_executable`. Unless `--no-lines` is
//! given, the `llvm-objdump` of the pinned toolchain, which
//! [`resolve_objdump`] finds, then disassembles the one instruction at each
//! address in an executable segment and gives the demangled name of its
//! function and the source location of its line table, `file:line` or
//! `file:line:column`, if the image has one. The tool reads a copy of the
//! verified bytes in a new private directory below the temporary directory
//! of the system, which is removed at the end, not the path, which another
//! build may replace meanwhile. Every run of `llvm-objdump` is bounded as
//! [`bounded_command`] describes; the runs of `rustc` that [`llvm_tool`]
//! makes to find it are not.
//!
//! The command prints `BUILD_ID <id> ELF_SHA256 <digest>` and then, for each
//! address, `<address> -> <lookup address> <symbol>+0x<offset> <location>`,
//! with `??` and no offset without a symbol and `??:0` without a location,
//! each line rendered for a terminal as [`render`] does; with `--json`, it
//! prints the report of [`resolve_addresses`] as JSON with sorted keys
//! instead. It exits with 0, or with 2 after a usage error or a failure,
//! which it reports as `SYMBOLIZE FAIL: <message>` on standard error; the
//! output streams follow the rules of [`crate::console`], which give status
//! 120 for a failed write. `clap` reads the command line as it reads that of
//! the other commands of this crate: an option with a value takes it as
//! `--option=value` or as the next argument, and a repeated option keeps its
//! last value.
//!
//! This is an offline diagnostic tool on the host: it never runs the image,
//! and it is neither an unwinder nor a loader.

use crate::console::{Console, Streams, with_process_console};
use crate::elf::{self, ElfSnapshot};
use crate::qemu::spawn_reader;
use crate::report::{Value, utc_stamp};
use crate::serial_capture::{file_error, render, write_new};
use crate::{Failure, hex};
use clap::{Arg, ArgAction};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::ffi::{OsStr, OsString};
use std::os::unix::fs::DirBuilderExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

/// The most addresses that one command resolves.
pub const MAX_ADDRESSES: usize = 64;
/// The most bytes that one run of a tool may write, on its standard output
/// and error together.
pub const MAX_TOOL_OUTPUT: usize = 64 * 1024;
/// The longest time that one run of a tool may take.
pub const TOOL_TIMEOUT: Duration = Duration::from_secs(5);
/// The name of the command in its usage and in the report of a failed
/// output write.
const PROG: &str = "cargo xtask symbolize";
/// The message of a tool that ran out of time.
const TIMED_OUT: &str = "symbol tool timed out";

/// Distinguishes the directories of the verified copies of one process.
static NEXT_COPY: AtomicUsize = AtomicUsize::new(0);

fn require(condition: bool, message: impl FnOnce() -> String) -> Result<(), Failure> {
    if condition {
        Ok(())
    } else {
        Err(Failure::new(message()))
    }
}

/// `value` if it is exactly 40 hexadecimal digits, in lowercase.
pub fn validate_build_id(value: &str) -> Result<String, Failure> {
    require(
        value.len() == 40 && value.bytes().all(|b| b.is_ascii_hexdigit()),
        || "build-id must be exactly 40 hexadecimal characters".to_string(),
    )?;
    Ok(value.to_ascii_lowercase())
}

/// The address that `value` gives: `0x` or `0X` followed by 1 to 16
/// hexadecimal digits, a multiple of 4.
pub fn parse_address(value: &str) -> Result<u64, Failure> {
    let digits = value
        .strip_prefix("0x")
        .or_else(|| value.strip_prefix("0X"))
        .filter(|d| !d.is_empty() && d.len() <= 16 && d.bytes().all(|b| b.is_ascii_hexdigit()));
    let digits = digits.ok_or_else(|| {
        Failure::new(
            "addresses must be hexadecimal AArch64 values (0x followed by 1\u{2013}16 digits)",
        )
    })?;
    let address = u64::from_str_radix(digits, 16).expect("validated hexadecimal digits");
    require(address % 4 == 0, || {
        "AArch64 instruction address must be 4-byte aligned".to_string()
    })?;
    Ok(address)
}

/// The text of the standard output and error of `command`, the executable
/// and its arguments, run with no input, without debuginfod, without
/// installs by rustup and in the C locale. It fails when the tool has not
/// ended within `timeout`, when it writes more than `limit` bytes or when it
/// does not exit with status 0; the tool is then killed and collected.
pub fn bounded_command<S: AsRef<OsStr>>(
    command: &[S],
    timeout: Duration,
    limit: usize,
) -> Result<String, Failure> {
    let deadline = Instant::now() + timeout;
    let mut child = Command::new(&command[0])
        .args(&command[1..])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("DEBUGINFOD_URLS", "")
        .env("RUSTUP_AUTO_INSTALL", "0")
        .env("LC_ALL", "C")
        .spawn()?;
    let (sender, receiver) = channel();
    if let Some(stdout) = child.stdout.take() {
        spawn_reader(stdout, sender.clone());
    }
    if let Some(stderr) = child.stderr.take() {
        spawn_reader(stderr, sender);
    }
    let mut output = Vec::new();
    if let Err(error) = collect(&mut child, &receiver, deadline, limit, &mut output) {
        let _ = child.kill();
        let _ = child.wait();
        return Err(error);
    }
    Ok(String::from_utf8_lossy(&output).into_owned())
}

/// Collects the output of `child` from `receiver` into `output` until both
/// of its streams have ended, and then its status, by `deadline`.
fn collect(
    child: &mut Child,
    receiver: &Receiver<Vec<u8>>,
    deadline: Instant,
    limit: usize,
    output: &mut Vec<u8>,
) -> Result<(), Failure> {
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        require(!left.is_zero(), || TIMED_OUT.to_string())?;
        match receiver.recv_timeout(left) {
            Ok(chunk) => {
                output.extend_from_slice(&chunk);
                require(output.len() <= limit, || {
                    "symbol tool output exceeds limit".to_string()
                })?;
            }
            Err(RecvTimeoutError::Timeout) => return Err(Failure::new(TIMED_OUT)),
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }
    loop {
        if let Some(status) = child.try_wait()? {
            return match (status.code(), status.signal()) {
                (Some(0), _) => Ok(()),
                (Some(code), _) => Err(Failure::new(format!(
                    "symbol tool failed with exit status {code}"
                ))),
                (None, signal) => Err(Failure::new(format!(
                    "symbol tool ended by signal {}",
                    signal.unwrap_or(0)
                ))),
            };
        }
        require(Instant::now() < deadline, || TIMED_OUT.to_string())?;
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// The `channel` of the `[toolchain]` table of a `rust-toolchain.toml`;
/// only the basic-string form that the repository uses is read.
pub fn toolchain_channel(text: &str) -> Option<String> {
    let mut in_toolchain = false;
    for line in text.lines() {
        let line = line.trim();
        if let Some(table) = line.strip_prefix('[') {
            in_toolchain = table.strip_suffix(']').map(str::trim) == Some("toolchain");
            continue;
        }
        if !in_toolchain {
            continue;
        }
        if let Some(rest) = line.strip_prefix("channel") {
            let rest = rest.trim_start().strip_prefix('=')?.trim_start();
            let rest = rest.strip_prefix('"')?;
            let end = rest.find('"')?;
            return Some(rest[..end].to_string());
        }
    }
    None
}

/// Whether `channel` is an exact version, three dot-separated numbers.
fn is_exact_version(channel: &str) -> bool {
    let parts: Vec<&str> = channel.split('.').collect();
    parts.len() == 3
        && (parts.iter()).all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether the version text of an LLVM tool names the Rust release
/// `channel`, as the LLVM of a Rust toolchain does in its version line,
/// such as `LLVM version 23.1.1-rust-1.99.0-stable`.
fn names_release(version: &str, channel: &str) -> bool {
    let marker = format!("-rust-{channel}-");
    (version.lines()).any(|line| {
        line.trim_start().starts_with("LLVM version ") && line.contains(marker.as_str())
    })
}

/// The path of the tool `name` of the `llvm-tools` component of the
/// toolchain that `rustc` in `root` selects: `bin/<name>` in the directory
/// of the host in the `rustlib` of its sysroot. `cargo xtask image` takes
/// its `llvm-objcopy` from here.
pub fn llvm_tool(root: &Path, name: &str) -> Result<PathBuf, Failure> {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let run = |args: &[&str]| -> Result<String, Failure> {
        let output = Command::new(&rustc)
            .args(args)
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .map_err(|error| Failure::new(format!("cannot run {rustc}: {error}")))?;
        require(output.status.success(), || {
            format!("{rustc} {} failed with {}", args.join(" "), output.status)
        })?;
        Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
    };
    let sysroot = run(&["--print", "sysroot"])?;
    let version = run(&["-vV"])?;
    let host = (version.lines())
        .find_map(|line| line.strip_prefix("host: "))
        .ok_or_else(|| Failure::new(format!("{rustc} -vV names no host")))?;
    let tool = Path::new(&sysroot)
        .join("lib/rustlib")
        .join(host)
        .join("bin")
        .join(name);
    require(tool.is_file(), || {
        format!(
            "{} is missing; the llvm-tools component of rust-toolchain.toml provides it",
            tool.display()
        )
    })?;
    Ok(tool)
}

/// The `llvm-objdump` of the pinned toolchain, never one on the search
/// path: [`llvm_tool`] in `root`, whose `rust-toolchain.toml` must name an
/// exact version, and whose version text must name that release.
pub fn resolve_objdump(root: &Path) -> Result<PathBuf, Failure> {
    let path = root.join("rust-toolchain.toml");
    let text = std::fs::read_to_string(&path).map_err(|error| file_error(&path, error))?;
    let channel = toolchain_channel(&text).unwrap_or_default();
    require(is_exact_version(&channel), || {
        "symbolization requires an exact Rust toolchain version".to_string()
    })?;
    let tool = llvm_tool(root, "llvm-objdump")?;
    let version = bounded_command(
        &[tool.as_os_str(), OsStr::new("--version")],
        TOOL_TIMEOUT,
        MAX_TOOL_OUTPUT,
    )?;
    require(names_release(&version, &channel), || {
        format!(
            "{} is not the llvm-objdump of the Rust toolchain {channel}",
            tool.display()
        )
    })?;
    Ok(tool)
}

/// The address and name of a label line of `llvm-objdump`,
/// `<hex> <name>:`.
fn parse_label(line: &str) -> Option<(u64, &str)> {
    let rest = line.strip_suffix(">:")?;
    let (hex, name) = rest.split_once(" <")?;
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) || name.is_empty() {
        return None;
    }
    Some((u64::from_str_radix(hex, 16).ok()?, name))
}

/// The location of a source line of `llvm-objdump`,
/// `; <path>:<line>[:<column>]`.
fn location_of(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("; ")?;
    let (prefix, last) = rest.rsplit_once(':')?;
    if last.is_empty() || !last.bytes().all(|b| b.is_ascii_digit()) || prefix.is_empty() {
        return None;
    }
    Some(rest)
}

/// A copy of verified bytes, `verified.elf` in a new directory below the
/// temporary directory of the system that only this user may enter; the
/// directory is removed with the value.
struct VerifiedCopy {
    directory: PathBuf,
    file: PathBuf,
}

impl VerifiedCopy {
    fn new(data: &[u8]) -> Result<Self, Failure> {
        let directory = std::env::temp_dir().join(format!(
            "krepi-symbolize-{}-{}-{}",
            std::process::id(),
            NEXT_COPY.fetch_add(1, Ordering::Relaxed),
            utc_stamp()
        ));
        (std::fs::DirBuilder::new().mode(0o700))
            .create(&directory)
            .map_err(|error| file_error(&directory, error))?;
        let copy = VerifiedCopy {
            file: directory.join("verified.elf"),
            directory,
        };
        write_new(&copy.file, data)?;
        Ok(copy)
    }
}

impl Drop for VerifiedCopy {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// Finds the `llvm-objdump` that gives the source lines.
pub type Objdump<'a> = &'a dyn Fn() -> Result<PathBuf, Failure>;

/// The report of `addresses` resolved against the ELF `elf`, whose build-id
/// must equal `expected_id`: `build_id`, `elf_sha256`, the SHA-256 of the
/// bytes that were read, `return_address_adjustment`, 4 with
/// `return_address` and 0 without, and `results`, one object per address
/// with its `address`, its `lookup_address`, the `symbol` and the `offset`
/// into it, the `location` and the `status`, each value null where it has
/// none. With `lines`, the tool that it finds once the ELF is verified gives
/// the names and locations.
pub fn resolve_addresses(
    elf: &Path,
    expected_id: &str,
    addresses: &[u64],
    return_address: bool,
    lines: Option<Objdump>,
) -> Result<Value, Failure> {
    let expected_id = validate_build_id(expected_id)?;
    require(
        !addresses.is_empty() && addresses.len() <= MAX_ADDRESSES,
        || "supply between 1 and 64 addresses".to_string(),
    )?;
    require(addresses.iter().all(|a| a % 4 == 0), || {
        "invalid or unaligned AArch64 address".to_string()
    })?;
    require(!return_address || addresses.iter().all(|&a| a >= 4), || {
        "return address cannot be adjusted below zero".to_string()
    })?;
    let snapshot = elf::read_elf(elf)?;
    require(snapshot.build_id == expected_id, || {
        format!(
            "build-id mismatch: record={expected_id} ELF={}",
            snapshot.build_id
        )
    })?;
    // The tool reads the verified bytes, not a path that another build can
    // replace.
    let objdump = match lines {
        Some(find) => {
            let tool = find()?;
            Some((tool, VerifiedCopy::new(&snapshot.data)?))
        }
        None => None,
    };
    let objdump = objdump.as_ref().map(|(tool, copy)| (tool.as_path(), copy));
    let results = (addresses.iter())
        .map(|&original| resolve_one(&snapshot, original, return_address, objdump))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({
        "build_id": snapshot.build_id,
        "elf_sha256": hex(&Sha256::digest(&snapshot.data)),
        "return_address_adjustment": if return_address { 4 } else { 0 },
        "results": results,
    }))
}

/// The result of one address of [`resolve_addresses`].
fn resolve_one(
    snapshot: &ElfSnapshot,
    original: u64,
    return_address: bool,
    objdump: Option<(&Path, &VerifiedCopy)>,
) -> Result<Value, Failure> {
    let address = if return_address {
        original - 4
    } else {
        original
    };
    let executable =
        (snapshot.executable.iter()).any(|&(start, end)| start <= address && address < end);
    let symbol = if executable {
        elf::symbol_at(snapshot, address)
    } else {
        None
    };
    let mut name = symbol.map(|s| s.name.clone());
    let mut location = None;
    if let (Some((tool, copy)), true) = (objdump, executable) {
        let command: [OsString; 8] = [
            tool.into(),
            "--disassemble".into(),
            "--line-numbers".into(),
            "--demangle".into(),
            "--no-debuginfod".into(),
            format!("--start-address={address:#x}").into(),
            format!("--stop-address={:#x}", u128::from(address) + 4).into(),
            copy.file.clone().into(),
        ];
        let output = bounded_command(&command, TOOL_TIMEOUT, MAX_TOOL_OUTPUT)?;
        for line in output.lines() {
            if let Some((start, label)) = parse_label(line)
                && symbol.is_some_and(|symbol| symbol.address == start)
            {
                name = Some(label.to_string());
            }
            if let Some(found) = location_of(line) {
                location = Some(found.to_string());
            }
        }
    }
    let status = match (symbol, executable) {
        (Some(_), _) => "resolved",
        (None, true) => "unknown",
        (None, false) => "outside_executable",
    };
    Ok(json!({
        "address": format!("0x{original:016x}"),
        "lookup_address": format!("0x{address:016x}"),
        "symbol": name,
        "offset": symbol.map(|s| address - s.address),
        "location": location,
        "status": status,
    }))
}

/// The lines of the text form of a report of [`resolve_addresses`].
fn text_lines(report: &Value) -> Vec<String> {
    let text = |value: &Value| value.as_str().unwrap_or("").to_string();
    let mut lines = vec![format!(
        "BUILD_ID {} ELF_SHA256 {}",
        text(&report["build_id"]),
        text(&report["elf_sha256"])
    )];
    for item in report["results"].as_array().into_iter().flatten() {
        let mut name = item["symbol"].as_str().unwrap_or("??").to_string();
        if let Some(offset) = item["offset"].as_u64() {
            name.push_str(&format!("+0x{offset:x}"));
        }
        let location = item["location"].as_str().unwrap_or("??:0");
        lines.push(render(&format!(
            "{} -> {} {name} {location}",
            text(&item["address"]),
            text(&item["lookup_address"])
        )));
    }
    lines
}

/// What a command line asks for, apart from the help.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    /// `--elf`.
    pub elf: PathBuf,
    /// `--build-id`.
    pub build_id: String,
    /// `--return-address`.
    pub return_address: bool,
    /// Not `--no-lines`.
    pub lines: bool,
    /// `--json`.
    pub json: bool,
    /// The addresses as written.
    pub addresses: Vec<String>,
}

/// The command line as clap reads it. The help and the usage name the
/// command [`PROG`].
fn cli() -> clap::Command {
    let flag = |name: &'static str, help: &'static str| {
        Arg::new(name)
            .long(name)
            .action(ArgAction::SetTrue)
            .help(help)
    };
    clap::Command::new("symbolize")
        .bin_name(PROG)
        .no_binary_name(true)
        .about(
            "Resolve AArch64 instruction addresses of a fault record to functions and source lines of the ELF of the image that wrote it, after checking its GNU build-id.",
        )
        .args_override_self(true)
        .arg(
            Arg::new("elf")
                .long("elf")
                .value_name("PATH")
                .required(true)
                .help("unstripped ELF of the image"),
        )
        .arg(
            Arg::new("build-id")
                .long("build-id")
                .value_name("ID")
                .required(true)
                .help("the 40 hexadecimal digits of the build-id in the record"),
        )
        .arg(flag(
            "return-address",
            "subtract 4 from each address, a saved return address, before the lookup",
        ))
        .arg(flag(
            "no-lines",
            "give the function symbols only, without llvm-objdump and source lines",
        ))
        .arg(flag("json", "print the report as JSON"))
        .arg(
            Arg::new("address")
                .value_name("ADDRESS")
                .required(true)
                .num_args(1..)
                .action(ArgAction::Append)
                .help("0x followed by 1 to 16 hexadecimal digits, a multiple of 4; at most 64"),
        )
}

/// The resolution that a command line asks for, or clap's error: the help
/// for `-h` and `--help`, or a usage error.
pub fn parse(args: &[String]) -> Result<Options, clap::Error> {
    let matches = cli().try_get_matches_from(args)?;
    let text = |name: &str| matches.get_one::<String>(name).cloned().unwrap_or_default();
    Ok(Options {
        elf: PathBuf::from(text("elf")),
        build_id: text("build-id"),
        return_address: matches.get_flag("return-address"),
        lines: !matches.get_flag("no-lines"),
        json: matches.get_flag("json"),
        addresses: (matches.get_many::<String>("address").into_iter().flatten())
            .cloned()
            .collect(),
    })
}

/// The command entry point: the `llvm-objdump` of the pinned toolchain of
/// the repository `root` gives the source lines, and the lines go to the
/// standard streams. Returns the exit status of the process.
pub fn main(root: &Path, args: &[String]) -> i32 {
    with_process_console(|console| run_with(args, &|| resolve_objdump(root), console))
}

/// [`main`] with the tool that `objdump` finds and the streams of
/// `console`.
pub fn run_with(args: &[String], objdump: Objdump, console: &mut Console) -> i32 {
    let mut streams = Streams::new(PROG, console);
    let code = run(args, objdump, &mut streams);
    streams.exit(code)
}

/// One run over `streams`: the exit status of its work.
fn run(args: &[String], objdump: Objdump, streams: &mut Streams) -> i32 {
    let options = match parse(args) {
        Ok(options) => options,
        Err(error) => return streams.clap_error(&error),
    };
    let outcome = (|| {
        require(options.addresses.len() <= MAX_ADDRESSES, || {
            "supply between 1 and 64 addresses".to_string()
        })?;
        let addresses = (options.addresses.iter())
            .map(|address| parse_address(address))
            .collect::<Result<Vec<_>, _>>()?;
        let lines = options.lines.then_some(objdump);
        let (elf, id) = (&options.elf, &options.build_id);
        resolve_addresses(elf, id, &addresses, options.return_address, lines)
    })();
    match outcome {
        Ok(mut report) => {
            if options.json {
                report.sort_all_objects();
                streams.print(&format!("{report:#}"));
            } else {
                for line in text_lines(&report) {
                    streams.print(&line);
                }
            }
            0
        }
        Err(Failure(message)) => {
            streams.warn(&format!("SYMBOLIZE FAIL: {}", render(&message)));
            2
        }
    }
}

#[cfg(test)]
mod tests;
