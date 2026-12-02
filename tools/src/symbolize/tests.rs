use super::*;
use crate::scratch::Scratch;
use crate::test_elf;

/// The build-id of the test image, from `llvm-readobj --notes` of the file
/// that `test_elf::write` writes.
const BUILD_ID: &str = "1c43313ff1729454bb071380b7de7bc05631f9f1";
/// The SHA-256 of the test image, from `shasum -a 256` of that file.
const IMAGE_SHA256: &str = "976e92deeebc2bd2eb3c224f570facfef845c2c2adb987ef5960eb1061e7d7a6";
/// `_start`, 0x48 bytes, and then the object `message`, both in `.text`.
const START: u64 = test_elf::LOAD_ADDRESS;

/// The repository root, whose `rust-toolchain.toml` pins the toolchain.
fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
}

/// The test image in a new scratch directory.
fn image(label: &str) -> (Scratch, PathBuf) {
    let scratch = Scratch::new(label);
    let path = scratch.path("test.elf");
    test_elf::write(&path).unwrap();
    (scratch, path)
}

fn message<T: std::fmt::Debug>(result: Result<T, Failure>) -> String {
    result.expect_err("a failure").0
}

/// One result of a report.
fn item(status: &str, address: u64, lookup: u64, symbol: Option<(&str, u64)>) -> Value {
    json!({
        "address": format!("0x{address:016x}"),
        "lookup_address": format!("0x{lookup:016x}"),
        "symbol": symbol.map(|(name, _)| name),
        "offset": symbol.map(|(_, offset)| offset),
        "location": null,
        "status": status,
    })
}

/// The exit status and the lines on each stream of a run of the command
/// with `args`, whose source lines come from `objdump`.
fn command(args: &[&str], objdump: Objdump) -> (i32, Vec<String>, Vec<String>) {
    let args: Vec<String> = args.iter().map(|arg| arg.to_string()).collect();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_with(
        &args,
        objdump,
        &mut Console {
            print: &mut |line| {
                out.push(line.to_string());
                Ok(())
            },
            warn: &mut |line| {
                err.push(line.to_string());
                Ok(())
            },
            arm: &mut || Err(Failure::new("no interrupts")),
        },
    );
    (code, out, err)
}

#[test]
fn objdump_lines_are_recognized() {
    assert_eq!(
        parse_label("0000000040200000 <kernel_main>:"),
        Some((0x40200000, "kernel_main"))
    );
    assert_eq!(parse_label("zz <kernel_main>:"), None);
    assert_eq!(parse_label("40200000 <>:"), None);
    assert_eq!(location_of("; src/entry.rs:42"), Some("src/entry.rs:42"));
    assert_eq!(
        location_of("; src/entry.rs:42:7"),
        Some("src/entry.rs:42:7")
    );
    assert_eq!(location_of("; :42"), None);
    assert_eq!(location_of("; src/entry.rs:x"), None);
    assert_eq!(
        toolchain_channel("[toolchain]\nchannel = \"stable\"\n"),
        Some("stable".into())
    );
    assert_eq!(toolchain_channel("[other]\nchannel = \"stable\"\n"), None);
    assert!(is_exact_version("1.99.0") && !is_exact_version("stable"));
    // The lines of the pinned llvm-objdump for an instruction of a function
    // with a line table: only the label and the location are taken.
    assert_eq!(
        parse_label("0000000000082810 <pi5_test::image::take>:"),
        Some((0x82810, "pi5_test::image::take"))
    );
    assert_eq!(location_of("; pi5_test::image::take():"), None);
    let instruction = "   8281c: d42018a0     \tbrk\t#0xc5";
    assert_eq!(
        (parse_label(instruction), location_of(instruction)),
        (None, None)
    );
    let version = "LLVM (http://llvm.org/):\n  LLVM version 23.1.1-rust-1.99.0-stable\n";
    assert!(names_release(version, "1.99.0"));
    assert!(!names_release(version, "1.99.1") && !names_release(version, "1.9"));
    assert!(!names_release("  LLVM version 23.1.1\n", "1.99.0"));
}

#[test]
fn addresses_and_identities_are_validated() {
    for value in ["123", "0x", "-0x4", "0x10000000000000000", "0x3", "0x4\n"] {
        assert!(parse_address(value).is_err(), "{value}");
    }
    assert_eq!(parse_address("0X40"), Ok(0x40));
    assert!(validate_build_id(&"f".repeat(41)).is_err());
    assert_eq!(validate_build_id(&"F".repeat(40)), Ok("f".repeat(40)));
    assert_eq!(parse_address("0xfffffffffffffffc"), Ok(u64::MAX - 3));
    assert_eq!(
        message(parse_address("0x6")),
        "AArch64 instruction address must be 4-byte aligned"
    );
    assert_eq!(
        message(parse_address("40")),
        "addresses must be hexadecimal AArch64 values (0x followed by 1\u{2013}16 digits)"
    );
    assert_eq!(
        message(validate_build_id(&"g".repeat(40))),
        "build-id must be exactly 40 hexadecimal characters"
    );
}

#[test]
fn external_tool_output_time_and_exit_are_bounded() {
    let sh = |script: &str| vec!["sh".to_string(), "-c".to_string(), script.to_string()];
    assert_eq!(
        bounded_command(&sh("printf '%4096s' x"), TOOL_TIMEOUT, 128),
        Err(Failure::new("symbol tool output exceeds limit"))
    );
    assert_eq!(
        bounded_command(&sh("sleep 2"), Duration::from_millis(50), MAX_TOOL_OUTPUT),
        Err(Failure::new("symbol tool timed out"))
    );
    assert_eq!(
        bounded_command(&sh("exit 7"), TOOL_TIMEOUT, MAX_TOOL_OUTPUT),
        Err(Failure::new("symbol tool failed with exit status 7"))
    );
    assert_eq!(
        bounded_command(&sh("echo ok"), TOOL_TIMEOUT, MAX_TOOL_OUTPUT),
        Ok("ok\n".to_string())
    );
    // Standard error counts with the output, a signal is a failure, and the
    // tool runs in the C locale without debuginfod.
    let run = |script: &str, limit| bounded_command(&sh(script), TOOL_TIMEOUT, limit);
    let exceeds = Err(Failure::new("symbol tool output exceeds limit"));
    assert_eq!(run("echo out; echo err >&2", 7), exceeds);
    let signal = Err(Failure::new("symbol tool ended by signal 9"));
    assert_eq!(run("kill -9 $$", MAX_TOOL_OUTPUT), signal);
    let environment = "echo \"$LC_ALL:$DEBUGINFOD_URLS:$RUSTUP_AUTO_INSTALL\"";
    assert_eq!(run(environment, MAX_TOOL_OUTPUT), Ok("C::0\n".to_string()));
    let missing = Scratch::new("symbolize-missing");
    assert!(bounded_command(&[missing.path("none")], TOOL_TIMEOUT, MAX_TOOL_OUTPUT).is_err());
}

#[test]
fn addresses_resolve_to_functions_and_saved_return_addresses_to_their_calls() {
    let (_scratch, elf) = image("symbolize-resolve");
    let addresses = [START, START + 0x44, START + 0x48, 0];
    let report = resolve_addresses(&elf, BUILD_ID, &addresses, false, None).unwrap();
    let expected = json!({
        "build_id": BUILD_ID,
        "elf_sha256": IMAGE_SHA256,
        "return_address_adjustment": 0,
        "results": [
            item("resolved", START, START, Some(("_start", 0))),
            item("resolved", START + 0x44, START + 0x44, Some(("_start", 0x44))),
            item("unknown", START + 0x48, START + 0x48, None),
            item("outside_executable", 0, 0, None),
        ],
    });
    assert_eq!(report, expected);
    let upper = BUILD_ID.to_ascii_uppercase();
    let adjusted = resolve_addresses(&elf, &upper, &[START + 0x48], true, None).unwrap();
    assert_eq!(adjusted["return_address_adjustment"], 4);
    let lookup = START + 0x44;
    let call = item("resolved", START + 0x48, lookup, Some(("_start", 0x44)));
    assert_eq!(adjusted["results"][0], call);
}

#[test]
fn requests_and_records_of_another_image_are_refused() {
    let (scratch, elf) = image("symbolize-refuse");
    let resolve = |id: &str, addresses: &[u64], adjust: bool, lines: Option<Objdump>| {
        message(resolve_addresses(&elf, id, addresses, adjust, lines))
    };
    let between = "supply between 1 and 64 addresses";
    assert_eq!(resolve(BUILD_ID, &[], false, None), between);
    assert_eq!(resolve(BUILD_ID, &[START; 65], false, None), between);
    let unaligned = "invalid or unaligned AArch64 address";
    assert_eq!(resolve(BUILD_ID, &[3], false, None), unaligned);
    let below = "return address cannot be adjusted below zero";
    assert_eq!(resolve(BUILD_ID, &[0], true, None), below);
    let length = "build-id must be exactly 40 hexadecimal characters";
    assert_eq!(resolve(&"f".repeat(41), &[START], false, None), length);
    // A record of another link is refused before the tool is looked for.
    let wrong = format!("0{}", &BUILD_ID[1..]);
    let never: Objdump = &|| panic!("the tool is not looked for");
    let mismatch = format!("build-id mismatch: record={wrong} ELF={BUILD_ID}");
    assert_eq!(resolve(&wrong, &[START], false, Some(never)), mismatch);
    let failed: Objdump = &|| Err(Failure::new("no objdump"));
    assert_eq!(
        resolve(BUILD_ID, &[START], false, Some(failed)),
        "no objdump"
    );
    let absent = scratch.path("absent.elf");
    assert!(resolve_addresses(&absent, BUILD_ID, &[START], false, None).is_err());
}

/// A fake `llvm-objdump` that appends its arguments to `args`, requires its
/// last one to be a copy of `elf` and labels every address as
/// `start_label` at `START` with a location; it exits with 3 for an address
/// of `message`.
fn fake_objdump(scratch: &Scratch, elf: &Path) -> PathBuf {
    let args = scratch.path("args");
    scratch.script(
        "objdump",
        &format!(
            "#!/bin/sh\n[ \"$1\" = --version ] && exit 0\nprintf '%s\\n' \"$@\" >> '{}'\n\
             cmp -s \"$7\" '{}' || exit 4\n[ \"$5\" = --start-address=0x40200048 ] && exit 3\n\
             printf '\\n%s:\\tfile format elf64-littleaarch64\\n\\n0000000040200000 <start_label>:\\n; start_label():\\n; /src/entry.rs:42:7\\n   40200044: 17ffffff\\tb\\t0x40200040\\n' \"$7\"\n",
            args.display(),
            elf.display()
        ),
    )
}

#[test]
fn the_tool_names_functions_and_locations_from_a_verified_copy() {
    let (scratch, elf) = image("symbolize-fake");
    let tool = fake_objdump(&scratch, &elf);
    let find: Objdump = &|| Ok(tool.clone());
    let report = resolve_addresses(&elf, BUILD_ID, &[START + 0x44, 0], false, Some(find)).unwrap();
    let mut expected = item(
        "resolved",
        START + 0x44,
        START + 0x44,
        Some(("start_label", 0x44)),
    );
    expected["location"] = "/src/entry.rs:42:7".into();
    assert_eq!(report["results"][0], expected);
    // The tool does not run for an address outside the executable segment.
    assert_eq!(report["results"][1], item("outside_executable", 0, 0, None));
    let args = String::from_utf8(scratch.read("args")).unwrap();
    let args: Vec<&str> = args.lines().collect();
    assert_eq!(
        args[..7],
        [
            "--disassemble",
            "--line-numbers",
            "--demangle",
            "--no-debuginfod",
            "--start-address=0x40200044",
            "--stop-address=0x40200048",
            args[6],
        ]
    );
    assert_eq!(args.len(), 7);
    let copy = Path::new(args[6]);
    assert!(copy.ends_with("verified.elf") && copy != elf, "{args:?}");
    assert!(!copy.parent().unwrap().exists(), "the copy is removed");
    // A failed run of the tool fails the resolution.
    let failed = resolve_addresses(&elf, BUILD_ID, &[START + 0x48], false, Some(find));
    assert_eq!(message(failed), "symbol tool failed with exit status 3");
}

#[test]
fn the_pinned_objdump_resolves_the_test_image() {
    let tool = resolve_objdump(root()).expect("the pinned llvm-objdump");
    assert!(tool.ends_with("bin/llvm-objdump"), "{tool:?}");
    let (_scratch, elf) = image("symbolize-pinned");
    let find: Objdump = &|| resolve_objdump(root());
    let report = resolve_addresses(&elf, BUILD_ID, &[START + 4], false, Some(find)).unwrap();
    // The test image has no line table.
    assert_eq!(
        report["results"][0],
        item("resolved", START + 4, START + 4, Some(("_start", 4)))
    );
    let pins = Scratch::new("symbolize-channel");
    pins.write(
        "rust-toolchain.toml",
        b"[toolchain]\nchannel = \"stable\"\n",
    );
    assert_eq!(
        message(resolve_objdump(pins.root())),
        "symbolization requires an exact Rust toolchain version"
    );
}

#[test]
fn the_command_prints_the_report_as_text_or_json() {
    let (_scratch, elf) = image("symbolize-command");
    let elf = elf.to_str().unwrap();
    let never: Objdump = &|| panic!("--no-lines needs no tool");
    let base = ["--elf", elf, "--build-id", BUILD_ID, "--no-lines"];
    let addresses = ["0x40200044", "0X40200048", "0x0"];
    let (code, out, err) = command(&[&base[..], &addresses[..]].concat(), never);
    assert_eq!((code, err), (0, Vec::<String>::new()));
    assert_eq!(
        out,
        [
            format!("BUILD_ID {BUILD_ID} ELF_SHA256 {IMAGE_SHA256}"),
            "0x0000000040200044 -> 0x0000000040200044 _start+0x44 ??:0".to_string(),
            "0x0000000040200048 -> 0x0000000040200048 ?? ??:0".to_string(),
            "0x0000000000000000 -> 0x0000000000000000 ?? ??:0".to_string(),
        ]
    );
    let (code, out, _) = command(
        &[&base[..], &["--json", "--return-address", "0x40200048"][..]].concat(),
        never,
    );
    assert_eq!(code, 0);
    let report: Value = serde_json::from_str(&out.join("\n")).unwrap();
    let mut sorted = report.clone();
    sorted.sort_all_objects();
    assert_eq!(out.join("\n"), format!("{sorted:#}"));
    assert_eq!(report["return_address_adjustment"], 4);
    assert_eq!(report["results"][0]["lookup_address"], "0x0000000040200044");
    // A location is rendered for a terminal.
    let lines = text_lines(&json!({"results": [{"location": "a\u{1b}b:1"}]}));
    assert_eq!(lines[1], " ->  ?? a\\u{1b}b:1");
}

#[test]
fn usage_errors_and_failures_exit_with_2() {
    let (_scratch, elf) = image("symbolize-usage");
    let elf = elf.to_str().unwrap();
    let never: Objdump = &|| panic!("no tool is needed");
    let (code, out, err) = command(&["--help"], never);
    assert_eq!((code, err.len()), (0, 0));
    assert!(
        out[0].starts_with("Resolve AArch64 instruction addresses"),
        "{out:?}"
    );
    for args in [
        &["--elf", elf, "0x0"][..],
        &["--elf", elf, "--build-id", BUILD_ID][..],
    ] {
        let (code, out, err) = command(args, never);
        assert_eq!((code, out.len()), (2, 0));
        assert!(err[0].contains("required"), "{err:?}");
    }
    let many = vec!["0x0"; 65];
    let wrong = "0".repeat(40);
    for (more, expected) in [
        (&many[..], "supply between 1 and 64 addresses".to_string()),
        (
            &["0x4", "0x2"][..],
            "AArch64 instruction address must be 4-byte aligned".to_string(),
        ),
        (
            &["0x4"][..],
            format!("build-id mismatch: record={wrong} ELF={BUILD_ID}"),
        ),
    ] {
        let args = [
            &["--elf", elf, "--build-id", wrong.as_str(), "--no-lines"][..],
            more,
        ]
        .concat();
        let (code, out, err) = command(&args, never);
        assert_eq!((code, out.len()), (2, 0));
        assert_eq!(err, [format!("SYMBOLIZE FAIL: {expected}")]);
    }
}
