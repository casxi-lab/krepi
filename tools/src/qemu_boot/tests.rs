//! The tests of the QEMU boot suite: the checks of the cases against
//! hand-written receipts and transcripts, the images of the build, the
//! command line, and runs of a case with a fake QEMU.
//!
//! Feature: krepi.platform.qemu-virt-boot

use super::*;
use crate::TEST_WAIT;
use crate::qemu_run::seams::DEADLINE_AT;
use crate::scratch::Scratch;

/// The time values of a run under test: those of QEMU virt, with bounds for
/// the final collection and the end of the process that a slow host never
/// reaches.
const TIMING: Timing = Timing {
    guest_finish: TEST_WAIT,
    stop_grace: TEST_WAIT,
    kill_grace: TEST_WAIT,
    ..Timing::QEMU_VIRT
};

/// The CPU identity record of the Cortex-A76 r4p1 that QEMU models, whose
/// `MIDR_EL1` is `0x414fd0b1` (Cortex-A76 Technical Reference Manual).
const CPU: &[u8] = b"CASXI_CPU model=cortex-a76 midr=0x00000000414fd0b1\r\n";
/// The boot and ready records of the contract of the boot component.
const BOOT: &[u8] = b"CASXI_BOOT kernel=krepi board=qemu-virt el=1\r\n";
const READY_LINE: &[u8] = b"CASXI_READY\r\n";
/// The echo of the challenge: its 16 bytes and a line feed.
const ECHO: &[u8] = b"casxi-sim-check\r\n";
/// A digest that stands for that of the built image.
const IMAGE_SHA256: &str = "1111111111111111111111111111111111111111111111111111111111111111";

/// The transcript of a good run.
fn good_transcript() -> Vec<u8> {
    [CPU, BOOT, READY_LINE, ECHO].concat()
}

/// The output offset just after the ready record of a good run.
fn ready_end() -> u64 {
    (CPU.len() + BOOT.len() + READY_LINE.len()) as u64
}

/// The receipt that the runner gives for a good run with `transcript`.
fn good_receipt(transcript: &[u8]) -> Value {
    json!({
        "schema_version": 1,
        "exit_reason": "deadline",
        "clock": "host",
        "image": {"path": "/x/krepi-qemu-virt", "bytes": 4, "sha256": IMAGE_SHA256},
        "qemu": {
            "executable": "/usr/bin/qemu-system-aarch64",
            "version": "QEMU emulator version 8.2.2",
            "command": [
                "/usr/bin/qemu-system-aarch64", "-accel", "tcg,thread=single",
                "-machine", MACHINE, "-cpu", "cortex-a76", "-smp", "1", "-m", "128M",
                "-nic", "none", "-display", "none", "-serial", "stdio", "-monitor", "none",
                "-kernel", "/x/krepi-qemu-virt",
            ],
        },
        "process": {"exit_code": null, "forced_kill": false, "intentional_shutdown": true, "signal": 15},
        "transcript": {"file": "transcript.bin", "bytes": transcript.len(), "sha256": sha256(transcript)},
        "input": [{"after": "CASXI_READY\\r\\n", "bytes": "casxi-sim-check\\r", "sent_at": ready_end()}],
    })
}

fn good_run() -> Run {
    let transcript = good_transcript();
    Run {
        receipt: good_receipt(&transcript),
        transcript,
    }
}

/// The names of the checks that failed.
fn failed(checks: &[Check]) -> Vec<&str> {
    checks
        .iter()
        .filter(|check| check.failure.is_some())
        .map(|check| check.name.as_str())
        .collect()
}

mod receipts {
    use super::*;

    /// A change of a good receipt.
    type Change = fn(&mut Value);

    /// Three runs that each show the records and the echo, of the same image
    /// and with the same transcript, pass every check.
    #[test]
    fn three_good_runs_pass() {
        let checks = judge(IMAGE_SHA256, &[good_run(), good_run(), good_run()]);
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "run 1 receipt",
                "run 1 transcript",
                "run 2 receipt",
                "run 2 transcript",
                "run 3 receipt",
                "run 3 transcript",
                "runs",
                "equal image digests",
                "identical transcripts",
            ]
        );
    }

    /// A transcript whose records are missing, reordered or changed fails.
    #[test]
    fn missing_reordered_or_changed_records_fail() {
        let el2 = b"CASXI_BOOT kernel=krepi board=qemu-virt el=2\r\n";
        let other_board = b"CASXI_BOOT kernel=krepi board=pi5 el=1\r\n";
        let a77 = b"CASXI_CPU model=cortex-a76 midr=0x00000000414fd0d1\r\n";
        for transcript in [
            [BOOT, READY_LINE, ECHO].concat(),
            [CPU, READY_LINE, ECHO].concat(),
            [CPU, BOOT, ECHO].concat(),
            [CPU, READY_LINE, BOOT, ECHO].concat(),
            [CPU, el2, READY_LINE, ECHO].concat(),
            [CPU, other_board, READY_LINE, ECHO].concat(),
            [a77, BOOT, READY_LINE, ECHO].concat(),
            [CPU, CPU, BOOT, READY_LINE, ECHO].concat(),
            [
                CPU,
                b"CASXI_BOOT kernel=krepi board=qemu-virt el=1\n",
                READY_LINE,
                ECHO,
            ]
            .concat(),
        ] {
            let sent_at = Some(ready_end());
            assert!(
                check_transcript(&transcript, sent_at).is_err(),
                "{}",
                transcript.escape_ascii()
            );
        }
    }

    /// A missing, partial or changed echo, an echo without the line feed and
    /// bytes beyond the echo fail.
    #[test]
    fn anything_but_the_exact_echo_fails() {
        for echo in [
            &b""[..],
            b"casxi-sim-check",
            b"casxi-sim-check\r",
            b"casxi-sim-chec\r\n",
            b"casxi-sim-check\n",
            b"casxi-sim-check\r\n\r\n",
            b"casxi-sim-check\r\nmore",
        ] {
            let transcript = [CPU, BOOT, READY_LINE, echo].concat();
            let result = check_transcript(&transcript, Some(ready_end()));
            assert!(result.is_err(), "{}", echo.escape_ascii());
        }
    }

    /// A fatal record anywhere in the transcript fails, also after the echo.
    #[test]
    fn a_fatal_record_fails() {
        for fatal in [
            &b"CASXI_PANIC BSS not initialized\r\n"[..],
            b"CASXI_HALTED\r\n",
            b"\r\nCASXI_UART_FAIL reason=stalled\r\n",
            b"CASXI_EXCEPTION vector=4\r\n",
        ] {
            let transcript = [CPU, BOOT, READY_LINE, ECHO, fatal].concat();
            let error = check_transcript(&transcript, Some(ready_end())).unwrap_err();
            assert!(error.0.contains("fatal record"), "{error}");
        }
    }

    /// The challenge must have been sent just after the ready record: one
    /// sent before or after it, or not at all, fails.
    #[test]
    fn a_challenge_sent_at_another_point_fails() {
        let transcript = good_transcript();
        for sent_at in [None, Some(0), Some(ready_end() - 1), Some(ready_end() + 1)] {
            assert!(
                check_transcript(&transcript, sent_at).is_err(),
                "{sent_at:?}"
            );
        }
        assert_eq!(check_transcript(&transcript, Some(ready_end())), Ok(()));
    }

    /// A receipt with errors, another exit reason, a run that the runner did
    /// not stop, another clock, machine or CPU, an instruction count, another
    /// image, a transcript that it does not describe or another input fails.
    #[test]
    fn weakened_or_misattributed_receipts_fail() {
        let transcript = good_transcript();
        let changes: [(&str, Change); 13] = [
            ("errors", |r| r["errors"] = json!(["send of input 1: x"])),
            ("guest_shutdown", |r| {
                r["exit_reason"] = json!("guest_shutdown")
            }),
            ("output_limit", |r| r["exit_reason"] = json!("output_limit")),
            ("not stopped", |r| {
                r["process"]["intentional_shutdown"] = json!(false)
            }),
            ("icount clock", |r| r["clock"] = json!("icount")),
            ("machine", |r| {
                r["qemu"]["command"][4] = json!("virt,secure=off,virtualization=on,gic-version=2")
            }),
            ("cpu", |r| r["qemu"]["command"][6] = json!("cortex-a72")),
            ("smp", |r| r["qemu"]["command"][8] = json!("2")),
            ("icount", |r| {
                let command = r["qemu"]["command"].as_array_mut().unwrap();
                command.insert(3, json!("-icount"));
                command.insert(4, json!("shift=3,align=off,sleep=off"));
            }),
            ("image", |r| r["image"]["sha256"] = json!("2".repeat(64))),
            ("transcript", |r| {
                r["transcript"]["sha256"] = json!("3".repeat(64))
            }),
            ("input bytes", |r| {
                r["input"][0]["bytes"] = json!("casxi-sim-check")
            }),
            ("not sent", |r| r["input"][0]["sent_at"] = Value::Null),
        ];
        assert_eq!(
            check_run_receipt(&good_receipt(&transcript), IMAGE_SHA256, &transcript),
            Ok(())
        );
        for (name, change) in changes {
            let mut receipt = good_receipt(&transcript);
            change(&mut receipt);
            assert!(
                check_run_receipt(&receipt, IMAGE_SHA256, &transcript).is_err(),
                "{name}"
            );
        }
        let mut receipt = good_receipt(&transcript);
        receipt.as_object_mut().unwrap().remove("input");
        assert!(check_run_receipt(&receipt, IMAGE_SHA256, &transcript).is_err());
    }

    /// Runs whose transcripts differ, whose images differ or that are too
    /// few fail the checks across the runs, even when each run passes alone.
    #[test]
    fn runs_that_differ_or_are_too_few_fail() {
        let mut other = good_run();
        other.transcript = [
            &b"CASXI_CPU model=cortex-a76 midr=0x00000000414fd0b2\r\n"[..],
            BOOT,
            READY_LINE,
            ECHO,
        ]
        .concat();
        other.receipt = good_receipt(&other.transcript);
        assert_eq!(
            check_transcript(&other.transcript, Some(ready_end())),
            Ok(())
        );
        let checks = judge(IMAGE_SHA256, &[good_run(), other, good_run()]);
        assert_eq!(failed(&checks), ["identical transcripts"]);

        let mut rebuilt = good_run();
        rebuilt.receipt["image"]["sha256"] = json!("4".repeat(64));
        let checks = judge(IMAGE_SHA256, &[good_run(), good_run(), rebuilt]);
        assert_eq!(failed(&checks), ["run 3 receipt", "equal image digests"]);

        let checks = judge(IMAGE_SHA256, &[good_run(), good_run()]);
        assert_eq!(failed(&checks), ["runs"]);
    }
}

/// The executable of an image is that of the last artifact message of its
/// target; other messages and lines are ignored.
#[test]
fn the_image_is_taken_from_the_artifact_message() {
    let messages = concat!(
        "{\"reason\":\"compiler-artifact\",\"target\":{\"name\":\"krepi_arch\"},\"executable\":null}\n",
        "not JSON\n",
        "{\"reason\":\"build-script-executed\",\"package_id\":\"x\"}\n",
        "{\"reason\":\"compiler-artifact\",\"target\":{\"name\":\"krepi-qemu-virt\"},\"executable\":\"/w/kernel/target/aarch64-unknown-none-softfloat/release/krepi-qemu-virt\"}\n",
        "{\"reason\":\"compiler-artifact\",\"target\":{\"name\":\"el1-brk\"},\"executable\":\"/w/kernel/target/aarch64-unknown-none-softfloat/release/examples/el1-brk\"}\n",
        "{\"reason\":\"build-finished\",\"success\":true}\n",
    );
    assert_eq!(
        executable_from_messages(messages, DEFAULT_IMAGE),
        Some(PathBuf::from(
            "/w/kernel/target/aarch64-unknown-none-softfloat/release/krepi-qemu-virt"
        ))
    );
    assert_eq!(
        executable_from_messages(messages, "el1-brk"),
        Some(PathBuf::from(
            "/w/kernel/target/aarch64-unknown-none-softfloat/release/examples/el1-brk"
        ))
    );
    assert_eq!(
        executable_from_messages("{\"reason\":\"build-finished\"}\n", DEFAULT_IMAGE),
        None
    );
}

/// The build command builds the default image and each test image of the
/// board crate once, from the lock and in release, for the bare-metal
/// target.
#[test]
fn the_build_command_names_the_images() {
    let command = build_command();
    assert_eq!(
        command[1..],
        [
            "build",
            "--locked",
            "--release",
            "--target",
            "aarch64-unknown-none-softfloat",
            "-p",
            "krepi-qemu-virt",
            "--bin",
            "krepi-qemu-virt",
            "--example",
            "el1-brk",
            "--example",
            "injected-serror",
            "--example",
            "el1-fp-trap",
            "--example",
            "timer-irq",
            "--example",
            "irq-registers",
            "--example",
            "sp-el0-brk",
            "--example",
            "unexpected-irq",
            "--example",
            "clean-code-to-pou",
            "--example",
            "invalidate-to-poc",
            "--example",
            "invalidate-tlb-page",
            "--example",
            "code-publication",
            "--example",
            "boot-memory",
            "--example",
            "kernel-memory",
            "--example",
            "object-table",
            "--example",
            "object-table-too-large",
            "--example",
            "root-boot",
            "--example",
            "dispatch",
            "--example",
            "creation",
            "--example",
            "vm",
            "--example",
            "el0-processes",
            "--example",
            "asid-reuse",
            "--example",
            "context-switch",
            "--example",
            "context-validate",
            "--example",
            "budget-schedule",
            "--example",
            "process-faults",
            "--example",
            "process-end",
            "--message-format=json-render-diagnostics",
        ]
    );
}

/// The command line takes `--qemu` and `--output-dir`; `--help` is the
/// help, and an unknown option or an argument is a usage error.
#[test]
fn the_command_line_takes_its_two_options() {
    let args = |args: &[&str]| args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>();
    assert_eq!(
        parse(&args(&["--qemu", "/q", "--output-dir=out"])).unwrap(),
        SuiteOptions {
            qemu: Some(PathBuf::from("/q")),
            output: Some(PathBuf::from("out")),
        }
    );
    assert_eq!(
        parse(&[]).unwrap(),
        SuiteOptions {
            qemu: None,
            output: None,
        }
    );
    let help = parse(&args(&["--help"])).unwrap_err();
    assert_eq!(help.kind(), clap::error::ErrorKind::DisplayHelp);
    assert!(help.to_string().contains("Usage: cargo xtask qemu-boot"));
    for wrong in [&["--timeout", "5"][..], &["image.elf"]] {
        assert_ne!(
            parse(&args(wrong)).unwrap_err().kind(),
            clap::error::ErrorKind::DisplayHelp
        );
    }
}

/// Restores the deadline of the runs of this thread.
struct DeadlineAt;

impl DeadlineAt {
    fn new(marker: &'static [u8]) -> Self {
        DEADLINE_AT.set(Some(marker));
        DeadlineAt
    }
}

impl Drop for DeadlineAt {
    fn drop(&mut self) {
        DEADLINE_AT.set(None);
    }
}

/// A fake QEMU that answers `--version` and otherwise writes the records
/// with `boot` in place of the boot record, then echoes the 16 bytes that
/// it reads and a line feed, and runs until it is stopped.
fn fake_qemu(scratch: &Scratch, boot: &str) -> PathBuf {
    scratch.script(
        "qemu",
        &format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then\n  echo 'QEMU emulator version 0.0.0'\n  exit 0\nfi\n\
             printf 'CASXI_CPU model=cortex-a76 midr=0x00000000414fd0b1\\r\\n'\n\
             printf '{boot}\\r\\n'\nprintf 'CASXI_READY\\r\\n'\n\
             input=$(dd bs=1 count=16 2>/dev/null)\nprintf '%s\\n' \"$input\"\nexec cat\n"
        ),
    )
}

/// The case runs the image three times through the runner, each run into
/// a directory of its own, and passes with a QEMU that behaves as the
/// default image should. The deadline of each run passes once the echo has
/// arrived, in place of the window.
#[test]
fn the_case_passes_with_a_guest_that_boots_and_echoes() {
    let scratch = Scratch::new("qemu-boot-pass");
    let qemu = fake_qemu(&scratch, "CASXI_BOOT kernel=krepi board=qemu-virt el=1");
    let image = scratch.write("image.elf", b"not an ELF image\n");
    let digest = sha256(b"not an ELF image\n");
    let output = scratch.path("suite");
    std::fs::create_dir(&output).unwrap();
    let _deadline = DeadlineAt::new(ECHO);
    let mut lines = Vec::new();
    let flag: &'static AtomicI32 = Box::leak(Box::new(AtomicI32::new(0)));
    let (entry, outcome) = run_case(
        &CASES[0],
        Subject {
            image: &image,
            sha256: &digest,
            symbols: &[],
            tree: None,
            disassembly: None,
        },
        Some(&qemu),
        &output,
        &TIMING,
        &mut || Ok(flag),
        &mut |line| lines.push(line.to_string()),
    );
    assert_eq!(outcome, Outcome::Pass, "{entry}");
    assert_eq!(entry["status"], "PASS");
    assert_eq!(entry["runs"].as_array().unwrap().len(), RUNS);
    for number in 1..=RUNS {
        let directory = output.join(format!("{CASE}-{number}"));
        assert_eq!(
            std::fs::read(directory.join(qemu_run::TRANSCRIPT_FILE)).unwrap(),
            good_transcript()
        );
        assert!(directory.join(qemu_run::SUMMARY_FILE).is_file());
    }
    assert_eq!(
        lines,
        (1..=RUNS)
            .map(|n| format!(
                "{CASE}-{n}: deadline, {} bytes of serial output",
                good_transcript().len()
            ))
            .collect::<Vec<_>>()
    );
}

/// A guest that reports another exception level fails the case, and the
/// failed check names the transcript of the first run.
#[test]
fn the_case_fails_with_a_guest_at_another_level() {
    let scratch = Scratch::new("qemu-boot-fail");
    let qemu = fake_qemu(&scratch, "CASXI_BOOT kernel=krepi board=qemu-virt el=2");
    let image = scratch.write("image.elf", b"image\n");
    let output = scratch.path("suite");
    std::fs::create_dir(&output).unwrap();
    let _deadline = DeadlineAt::new(ECHO);
    let flag: &'static AtomicI32 = Box::leak(Box::new(AtomicI32::new(0)));
    let (entry, outcome) = run_case(
        &CASES[0],
        Subject {
            image: &image,
            sha256: &sha256(b"image\n"),
            symbols: &[],
            tree: None,
            disassembly: None,
        },
        Some(&qemu),
        &output,
        &TIMING,
        &mut || Ok(flag),
        &mut |_| {},
    );
    assert_eq!(outcome, Outcome::Fail);
    let failed: Vec<&str> = entry["checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|check| check["status"] == "FAIL")
        .map(|check| check["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        failed,
        ["run 1 transcript", "run 2 transcript", "run 3 transcript"]
    );
}

/// A run that cannot start, here for a missing QEMU, ends the case as an
/// error without the runs after it.
#[test]
fn a_run_that_cannot_start_is_an_error() {
    let scratch = Scratch::new("qemu-boot-error");
    let image = scratch.write("image.elf", b"image\n");
    let output = scratch.path("suite");
    std::fs::create_dir(&output).unwrap();
    let flag: &'static AtomicI32 = Box::leak(Box::new(AtomicI32::new(0)));
    let (entry, outcome) = run_case(
        &CASES[0],
        Subject {
            image: &image,
            sha256: &sha256(b"image\n"),
            symbols: &[],
            tree: None,
            disassembly: None,
        },
        Some(&scratch.path("no-qemu")),
        &output,
        &TIMING,
        &mut || Ok(flag),
        &mut |_| {},
    );
    assert_eq!(outcome, Outcome::Error);
    assert_eq!(outcome.code(), 2);
    let runs = entry["runs"].as_array().unwrap();
    assert_eq!(runs.len(), 1);
    assert!(
        runs[0]["error"]
            .as_str()
            .unwrap()
            .starts_with("QEMU executable not found"),
        "{entry}"
    );
}

/// A fake QEMU that writes its arguments to its standard error and, when
/// one of them adds `dumpdtb=<file>` to the machine and `write` holds, a
/// device tree of 40 bytes, its header with that `totalsize`, into that
/// file, and exits with `status`.
fn dumping_qemu(scratch: &Scratch, name: &str, status: u8, write: bool) -> PathBuf {
    let dump = if write {
        "[ -n \"$file\" ] && printf '\\320\\015\\376\\355\\000\\000\\000\\050' > \"$file\" \
         && head -c 32 /dev/zero >> \"$file\"\n"
    } else {
        ""
    };
    scratch.script(
        name,
        &format!(
            "#!/bin/sh\necho \"$@\" >&2\nfile=\nfor arg do case $arg in *dumpdtb=*) file=${{arg#*dumpdtb=}} ;; esac; done\n\
             {dump}exit {status}\n"
        ),
    )
}

/// The case of the boot memory takes the size of the tree from the dump of a
/// QEMU run with the arguments of the case and `dumpdtb` after its machine;
/// a dump that fails or writes no tree fails.
#[test]
fn the_tree_size_comes_from_the_dump_of_the_machine() {
    let scratch = Scratch::new("qemu-boot-dump");
    let image = scratch.write("image.elf", b"image\n");
    let boot_memory = CASES
        .iter()
        .find(|case| case.name == "boot-memory")
        .unwrap();
    let output = scratch.path("suite");
    std::fs::create_dir(&output).unwrap();
    let qemu = dumping_qemu(&scratch, "qemu", 0, true);
    assert_eq!(
        machine_tree(boot_memory, &image, Some(&qemu), &output),
        Ok(40)
    );
    let log = std::fs::read_to_string(output.join("boot-memory-tree.log")).unwrap();
    let dump = output.join("boot-memory-tree.dtb");
    let machine = format!("-machine {MACHINE},dumpdtb={} -cpu", dump.display());
    let kernel = format!("-kernel {}", image.canonicalize().unwrap().display());
    assert!(log.contains(&machine) && log.contains(&kernel), "{log}");
    for (name, status, write) in [("failing", 1, true), ("silent", 0, false)] {
        let other = scratch.path(&format!("{name}-suite"));
        std::fs::create_dir(&other).unwrap();
        let qemu = dumping_qemu(&scratch, name, status, write);
        assert!(
            machine_tree(boot_memory, &image, Some(&qemu), &other).is_err(),
            "{name}"
        );
    }
}

/// The addresses that the test images of the tests have for the symbols of
/// the cases.
fn symbols() -> Vec<(String, u64)> {
    [
        ("krepi_test_brk_site", 0x4020_1288),
        ("krepi_test_serror", 0x4020_11a0),
        ("krepi_test_serror_end", 0x4020_11b0),
        ("krepi_test_fp_site", 0x4020_1160),
        ("krepi_test_wait", 0x4020_1160),
        ("krepi_test_wait_end", 0x4020_1188),
        ("krepi_test_irq_resume", 0x4020_1258),
        ("krepi_test_sp0_site", 0x4020_1178),
        ("krepi_test_load", 0x4020_1200),
        ("krepi_test_store", 0x4020_1208),
        ("krepi_test_execute_never", 0xffff_ff80_47ff_e000),
        (SENTINEL_SYMBOL, 0x4026_0000),
        ("__text_start", 0x4020_0000),
        ("__text_end", 0x4020_b000),
        ("__rodata_start", 0x4020_b000),
        ("__rodata_end", 0x4020_e000),
        ("__stack_guard", 0x4027_f000),
        ("__stack_bottom", 0x4028_0000),
        ("__image_end", 0x4029_0000),
        ("__boot_bundle_start", 0x4029_0000),
        ("__boot_bundle_end", 0x4029_6000),
    ]
    .map(|(name, address)| (name.to_string(), address))
    .to_vec()
}

/// The case `name` of the suite.
fn case(name: &str) -> &'static Case {
    CASES.iter().find(|case| case.name == name).unwrap()
}

/// The receipt that the runner gives for a good run of a test image on
/// `machine` with `transcript`.
fn image_receipt(transcript: &[u8], machine: Machine) -> Value {
    let mut receipt = good_receipt(transcript);
    receipt["qemu"]["command"][4] = json!(machine.option());
    receipt.as_object_mut().unwrap().remove("input");
    receipt
}

/// The transcript of `lines`, each followed by CR LF.
fn lines(lines: &[&[u8]]) -> Vec<u8> {
    lines
        .iter()
        .flat_map(|line| [*line, b"\r\n"].concat())
        .collect()
}

/// The exception record of a good run of `el1-brk`.
const BRK_RECORD: &[u8] = b"CASXI_EXCEPTION vector=4 ESR=0x00000000f20000c5 ELR=0x0000000040201288 FAR=0x0000000000000000 SPSR=0x00000000a0000285 class=brk";

/// The self-checks of `el1-brk` with no failure.
const BRK_CHECKS: [&[u8]; 5] = [
    b"CASXI_CHECK name=frame-records-interrupted-sp failures=0x0000000000000000",
    b"CASXI_CHECK name=entry-saves-general-registers failures=0x0000000000000000",
    b"CASXI_CHECK name=frame-records-system-registers failures=0x0000000000000000",
    b"CASXI_CHECK name=return-restores-elr-and-pstate failures=0x0000000000000000",
    b"CASXI_CHECK name=return-restores-sp failures=0x0000000000000000",
];

/// The transcript of a good run of `el1-brk` with the exception record
/// `record`.
fn brk_transcript(record: &[u8]) -> Vec<u8> {
    let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=el1-brk", b"", record];
    all.extend(BRK_CHECKS);
    all.push(b"CASXI_RESUMED");
    lines(&all)
}

/// The transcript of a good run of `injected-serror` with the exception
/// record `record`.
fn serror_transcript(record: &[u8]) -> Vec<u8> {
    lines(&[
        b"CASXI_TEST image=injected-serror",
        b"",
        record,
        b"CASXI_HALTED",
    ])
}

/// The exception record of a good run of `injected-serror`.
const SERROR_RECORD: &[u8] = b"CASXI_EXCEPTION vector=7 ESR=0x00000000be000000 ELR=0x00000000402011a4 FAR=0x0000000000000000 SPSR=0x00000000600002c5 class=serror";

/// The transcript of a good run of `el1-fp-trap`.
fn fp_transcript() -> Vec<u8> {
    lines(&[
        b"CASXI_TEST image=el1-fp-trap",
        b"",
        b"CASXI_EXCEPTION vector=4 ESR=0x000000001fe00000 ELR=0x0000000040201160 FAR=0x0000000000000000 SPSR=0x00000000600003c5 class=fp",
        b"CASXI_HALTED",
    ])
}

/// The exception record of an IRQ with the return address `elr`.
fn irq_record(elr: u64) -> String {
    format!(
        "CASXI_EXCEPTION vector=5 ESR=0x0000000000000000 ELR={elr:#018x} FAR=0x0000000000000000 SPSR=0x0000000000000345 class=irq"
    )
}

/// The transcript of a run of `timer-irq` whose interrupts returned to
/// `elrs`, with checks that report no failure.
fn timer_transcript(elrs: &[u64]) -> Vec<u8> {
    let records: Vec<String> = elrs.iter().map(|&elr| irq_record(elr)).collect();
    let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=timer-irq"];
    for record in &records {
        all.extend([&b""[..], record.as_bytes()]);
    }
    all.extend([
        &b"CASXI_CHECK name=timer-irq failures=0x0000000000000000"[..],
        b"CASXI_CHECK name=dispatch-masks-daif failures=0x0000000000000000",
        b"CASXI_RESUMED",
    ]);
    lines(&all)
}

/// The transcript of a good run of `irq-registers` whose interrupt returned
/// to `elr`.
fn registers_transcript(elr: u64) -> Vec<u8> {
    let record = irq_record(elr);
    lines(&[
        b"CASXI_TEST image=irq-registers",
        b"",
        record.as_bytes(),
        b"CASXI_CHECK name=irq-preserves-registers failures=0x0000000000000000",
        b"CASXI_RESUMED",
    ])
}

/// The exception record of a good run of `sp-el0-brk`.
const SP0_RECORD: &[u8] = b"CASXI_EXCEPTION vector=0 ESR=0x00000000f200005e ELR=0x0000000040201178 FAR=0x0000000000000000 SPSR=0x00000000600003c4 class=sync";

/// The transcript of a good run of `sp-el0-brk`, whose vectors halted after
/// its dispatch.
fn sp0_transcript() -> Vec<u8> {
    lines(&[
        b"CASXI_TEST image=sp-el0-brk",
        b"",
        SP0_RECORD,
        b"CASXI_CHECK name=sp-el0-frame-records-sp-el1 failures=0x0000000000000000",
    ])
}

/// The transcript of a good run of `unexpected-irq` whose interrupt
/// returned to `elr`.
fn unexpected_transcript(elr: u64) -> Vec<u8> {
    let record = irq_record(elr);
    lines(&[
        b"CASXI_TEST image=unexpected-irq",
        b"",
        record.as_bytes(),
        b"CASXI_CHECK name=unexpected-irq-disabled failures=0x0000000000000000",
        b"CASXI_RESUMED",
    ])
}

/// The cases of the cache and TLB maintenance, each with its self-check.
const MAINTENANCE: [(&str, &str); 4] = [
    ("clean-code-to-pou", "clean-keeps-data"),
    ("invalidate-to-poc", "invalidate-keeps-data"),
    ("invalidate-tlb-page", "remap-reads-new-frame"),
    ("code-publication", "published-code-runs"),
];

/// The transcript of a run of the test image `image` that takes no
/// exception and reports its self-check `check` with the mask `failures`.
fn maintenance_transcript(image: &str, check: &str, failures: u64) -> Vec<u8> {
    let start = format!("CASXI_TEST image={image}");
    let record = format!("CASXI_CHECK name={check} failures={failures:#018x}");
    lines(&[start.as_bytes(), record.as_bytes(), b"CASXI_RESUMED"])
}

/// The checks of one run of the case `name` with `transcript` on `machine`.
fn judge_one(name: &str, transcript: Vec<u8>, machine: Machine) -> Vec<Check> {
    let run = Run {
        receipt: image_receipt(&transcript, machine),
        transcript,
    };
    judge_records(case(name), IMAGE_SHA256, &symbols(), None, None, &[run])
}

mod records {
    use super::*;

    /// A good run of each test image passes every check, and each record
    /// and self-check is a check of its own.
    #[test]
    fn good_runs_of_the_test_images_pass() {
        let checks = judge_one("el1-brk", brk_transcript(BRK_RECORD), Machine::Virt);
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "run 1 receipt",
                "run 1 transcript",
                "run 1 exception 1",
                "run 1 frame-records-interrupted-sp",
                "run 1 entry-saves-general-registers",
                "run 1 frame-records-system-registers",
                "run 1 return-restores-elr-and-pstate",
                "run 1 return-restores-sp",
                "runs",
            ]
        );
        let checks = judge_one(
            "injected-serror",
            serror_transcript(SERROR_RECORD),
            Machine::VirtEl2,
        );
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let checks = judge_one("el1-fp-trap", fp_transcript(), Machine::Virt);
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let checks = judge_one(
            "timer-irq",
            timer_transcript(&[0x4020_1164, 0x4020_1170]),
            Machine::Virt,
        );
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "run 1 receipt",
                "run 1 transcript",
                "run 1 exception 1",
                "run 1 exception 2",
                "run 1 timer-irq",
                "run 1 dispatch-masks-daif",
                "runs",
            ]
        );
        let checks = judge_one(
            "irq-preserves-registers",
            registers_transcript(0x4020_1258),
            Machine::Virt,
        );
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let checks = judge_one("sp-el0-brk", sp0_transcript(), Machine::Virt);
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "run 1 receipt",
                "run 1 transcript",
                "run 1 exception 1",
                "run 1 sp-el0-frame-records-sp-el1",
                "runs",
            ]
        );
        let checks = judge_one(
            "unexpected-irq",
            unexpected_transcript(0x4020_1170),
            Machine::Virt,
        );
        assert_eq!(failed(&checks), Vec::<&str>::new());
        for (name, self_check) in MAINTENANCE {
            let checks = judge_one(
                name,
                maintenance_transcript(name, self_check, 0),
                Machine::Virt,
            );
            assert_eq!(failed(&checks), Vec::<&str>::new(), "{name}");
            let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
            let own = format!("run 1 {self_check}");
            assert_eq!(
                names,
                ["run 1 receipt", "run 1 transcript", own.as_str(), "runs"],
                "{name}"
            );
        }
    }

    /// A case of the cache and TLB maintenance expects no exception record:
    /// an exception record with its halt fails the transcript and the
    /// self-check, which the record displaces, and a self-check with a
    /// failure, a missing end or another image fails as well.
    #[test]
    fn a_case_without_exceptions_fails_with_an_exception_record() {
        let record = irq_record(0x4020_1170);
        let with_exception = lines(&[
            b"CASXI_TEST image=invalidate-tlb-page",
            b"",
            record.as_bytes(),
            b"CASXI_HALTED",
        ]);
        let checks = judge_one("invalidate-tlb-page", with_exception, Machine::Virt);
        assert_eq!(
            failed(&checks),
            ["run 1 transcript", "run 1 remap-reads-new-frame"]
        );
        let fatal = lines(&[
            b"CASXI_TEST image=code-publication",
            b"",
            b"CASXI_EXCEPTION vector=4 ESR=0x0000000086000010 ELR=0x0000000040203000 FAR=0x0000000040203000 SPSR=0x00000000000003c5 class=sync",
            b"CASXI_HALTED",
        ]);
        let checks = judge_one("code-publication", fatal, Machine::Virt);
        assert_eq!(
            failed(&checks),
            ["run 1 transcript", "run 1 published-code-runs"]
        );
        for (name, self_check) in MAINTENANCE {
            let failing = maintenance_transcript(name, self_check, 0b100);
            let checks = judge_one(name, failing, Machine::Virt);
            let own = format!("run 1 {self_check}");
            assert_eq!(failed(&checks), [own.as_str()], "{name}");
            let good = maintenance_transcript(name, self_check, 0);
            let without_end = good[..good.len() - b"CASXI_RESUMED\r\n".len()].to_vec();
            let checks = judge_one(name, without_end, Machine::Virt);
            assert_eq!(
                failed(&checks),
                ["run 1 transcript", own.as_str()],
                "{name}"
            );
        }
        let other = maintenance_transcript("clean-code-to-pou", "clean-keeps-data", 0);
        let checks = judge_one("invalidate-to-poc", other, Machine::Virt);
        assert_eq!(
            failed(&checks),
            ["run 1 transcript", "run 1 invalidate-keeps-data"]
        );
    }

    /// The timer interrupts must return into the waiting code, two of them,
    /// and the interrupt of the register check at the instruction after the
    /// unmask; a missing interrupt, a third one or another address fails.
    #[test]
    fn the_interrupts_must_return_where_the_cases_expect() {
        let one = |elrs: &[u64]| {
            failed(&judge_one(
                "timer-irq",
                timer_transcript(elrs),
                Machine::Virt,
            ))
            .len()
        };
        assert_eq!(one(&[0x4020_1160, 0x4020_1184]), 0);
        assert_eq!(one(&[0x4020_1164, 0x4020_1188]), 1);
        assert_eq!(one(&[0x4020_115c, 0x4020_1170]), 1);
        assert!(one(&[0x4020_1164]) > 0);
        assert!(one(&[0x4020_1164, 0x4020_1168, 0x4020_116c]) > 0);
        let at = |elr: u64| {
            failed(&judge_one(
                "irq-preserves-registers",
                registers_transcript(elr),
                Machine::Virt,
            ))
            .len()
        };
        assert_eq!(at(0x4020_1258), 0);
        assert_eq!(at(0x4020_125c), 1);
        assert_eq!(at(0x4020_1254), 1);
    }

    /// A record of another exception class, syndrome, return address, class
    /// name or vector fails the check of the record alone.
    #[test]
    fn a_record_with_other_fields_fails() {
        let good = std::str::from_utf8(BRK_RECORD).unwrap();
        for (what, from, to) in [
            (
                "exception class",
                "ESR=0x00000000f20000c5",
                "ESR=0x00000000f40000c5",
            ),
            (
                "immediate",
                "ESR=0x00000000f20000c5",
                "ESR=0x00000000f20000c6",
            ),
            (
                "address",
                "ELR=0x0000000040201288",
                "ELR=0x000000004020128c",
            ),
            ("class", "class=brk", "class=sync"),
            ("vector", "vector=4", "vector=5"),
        ] {
            let record = good.replace(from, to);
            let checks = judge_one("el1-brk", brk_transcript(record.as_bytes()), Machine::Virt);
            assert_eq!(failed(&checks), ["run 1 exception 1"], "{what}");
        }
        let fp = String::from_utf8(fp_transcript()).unwrap();
        let other = fp.replace("ESR=0x000000001fe00000", "ESR=0x0000000096000010");
        let checks = judge_one("el1-fp-trap", other.into_bytes(), Machine::Virt);
        assert_eq!(failed(&checks), ["run 1 exception 1"]);
    }

    /// The return address of the SError must lie in the code that unmasked
    /// it: its start is in, the end symbol is not.
    #[test]
    fn the_serror_must_return_into_the_unmasking_code() {
        let good = std::str::from_utf8(SERROR_RECORD).unwrap();
        let at = |elr: &str| {
            let record = good.replace("ELR=0x00000000402011a4", elr);
            failed(&judge_one(
                "injected-serror",
                serror_transcript(record.as_bytes()),
                Machine::VirtEl2,
            ))
            .len()
        };
        assert_eq!(at("ELR=0x00000000402011a0"), 0);
        assert_eq!(at("ELR=0x00000000402011b0"), 1);
        assert_eq!(at("ELR=0x000000004020119c"), 1);
    }

    /// A record whose fields are malformed, missing or extra is refused.
    #[test]
    fn malformed_records_are_refused() {
        let good = std::str::from_utf8(BRK_RECORD).unwrap();
        assert_eq!(
            parse_exception(BRK_RECORD),
            Ok(Record {
                vector: 4,
                esr: 0xf200_00c5,
                elr: 0x4020_1288,
                far: 0,
                spsr: 0xa000_0285,
                class: "brk".to_string(),
            })
        );
        for (from, to) in [
            ("ESR=0x00000000f20000c5", "ESR=0x00000000F20000C5"),
            ("ESR=0x00000000f20000c5", "ESR=0x0000000f20000c5"),
            ("ESR=0x00000000f20000c5", "ESR=00000000f20000c5"),
            ("vector=4", "vector=04"),
            ("vector=4", "vector="),
            ("class=brk", "class="),
            (" FAR=0x0000000000000000", ""),
            ("class=brk", "class=brk extra"),
            ("CASXI_EXCEPTION", "CASXI_EXCEPTIONS"),
            ("SPSR", "PSR"),
        ] {
            let line = good.replace(from, to);
            assert!(parse_exception(line.as_bytes()).is_err(), "{line}");
        }
    }

    /// A self-check that reports a failure fails that check alone.
    #[test]
    fn a_failed_self_check_fails() {
        let mut transcript = brk_transcript(BRK_RECORD);
        let text = String::from_utf8(transcript).unwrap().replace(
            "name=return-restores-sp failures=0x0000000000000000",
            "name=return-restores-sp failures=0x0000000000000001",
        );
        transcript = text.into_bytes();
        let checks = judge_one("el1-brk", transcript, Machine::Virt);
        assert_eq!(failed(&checks), ["run 1 return-restores-sp"]);
    }

    /// A halting case fails with any output after `CASXI_HALTED`, and a
    /// returning case fails without `CASXI_RESUMED` or with `CASXI_HALTED`;
    /// so do a missing, extra or reordered record and a line not ending in
    /// CR LF. Each makes every record check fail with the transcript.
    #[test]
    fn a_wrong_end_or_order_of_records_fails() {
        let halted = serror_transcript(SERROR_RECORD);
        for extra in [&b"CASXI_RESUMED\r\n"[..], b"x\r\n", b"\r\n"] {
            let transcript = [halted.as_slice(), extra].concat();
            let checks = judge_one("injected-serror", transcript, Machine::VirtEl2);
            assert_eq!(
                failed(&checks),
                ["run 1 transcript", "run 1 exception 1"],
                "{}",
                extra.escape_ascii()
            );
        }
        let resumed = brk_transcript(BRK_RECORD);
        let without_end = resumed[..resumed.len() - b"CASXI_RESUMED\r\n".len()].to_vec();
        let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=el1-brk", b"", BRK_RECORD];
        all.extend(BRK_CHECKS);
        all.push(b"CASXI_HALTED");
        let with_halt = lines(&all);
        let mut swapped: Vec<&[u8]> = vec![b"CASXI_TEST image=el1-brk", b"", BRK_RECORD];
        swapped.extend(BRK_CHECKS.iter().rev());
        swapped.push(b"CASXI_RESUMED");
        let reordered = lines(&swapped);
        let no_break = lines(&[
            b"CASXI_TEST image=el1-brk",
            BRK_RECORD,
            BRK_CHECKS[0],
            BRK_CHECKS[1],
            BRK_CHECKS[2],
            BRK_CHECKS[3],
            BRK_CHECKS[4],
            b"CASXI_RESUMED",
        ]);
        let other_image = String::from_utf8(resumed.clone())
            .unwrap()
            .replace("image=el1-brk", "image=el1-fp-trap")
            .into_bytes();
        let bare_lf = String::from_utf8(resumed.clone())
            .unwrap()
            .replacen("\r\n", "\n", 1)
            .into_bytes();
        let all_failed = [
            "run 1 transcript",
            "run 1 exception 1",
            "run 1 frame-records-interrupted-sp",
            "run 1 entry-saves-general-registers",
            "run 1 frame-records-system-registers",
            "run 1 return-restores-elr-and-pstate",
            "run 1 return-restores-sp",
        ];
        for (what, transcript) in [
            ("without the end", without_end),
            ("with a halt", with_halt),
            ("reordered", reordered),
            ("without the line break", no_break),
            ("another image", other_image),
            ("a bare LF", bare_lf),
        ] {
            let checks = judge_one("el1-brk", transcript, Machine::Virt);
            assert_eq!(failed(&checks), all_failed, "{what}");
        }
    }

    /// The case whose vectors halt after its dispatch fails with any record
    /// after its self-check, such as `CASXI_RESUMED` when the vectors
    /// returned, and without the self-check; a failed self-check or another
    /// vector fails that check alone. The unexpected interrupt fails when it
    /// came twice.
    #[test]
    fn a_case_that_halts_after_its_dispatch_fails_with_more_or_less() {
        let good = sp0_transcript();
        let all_failed = [
            "run 1 transcript",
            "run 1 exception 1",
            "run 1 sp-el0-frame-records-sp-el1",
        ];
        for extra in [&b"CASXI_RESUMED\r\n"[..], b"CASXI_HALTED\r\n", b"\r\n"] {
            let transcript = [good.as_slice(), extra].concat();
            let checks = judge_one("sp-el0-brk", transcript, Machine::Virt);
            assert_eq!(failed(&checks), all_failed, "{}", extra.escape_ascii());
        }
        let without_check = lines(&[b"CASXI_TEST image=sp-el0-brk", b"", SP0_RECORD]);
        let checks = judge_one("sp-el0-brk", without_check, Machine::Virt);
        assert_eq!(failed(&checks), all_failed);
        let text = String::from_utf8(good).unwrap();
        let failing = text.replace("failures=0x0000000000000000", "failures=0x0000000000000004");
        let checks = judge_one("sp-el0-brk", failing.into_bytes(), Machine::Virt);
        assert_eq!(failed(&checks), ["run 1 sp-el0-frame-records-sp-el1"]);
        let other_vector = text.replace("vector=0", "vector=4");
        let checks = judge_one("sp-el0-brk", other_vector.into_bytes(), Machine::Virt);
        assert_eq!(failed(&checks), ["run 1 exception 1"]);
        let record = irq_record(0x4020_1170);
        let twice = lines(&[
            b"CASXI_TEST image=unexpected-irq",
            b"",
            record.as_bytes(),
            b"",
            record.as_bytes(),
            b"CASXI_CHECK name=unexpected-irq-disabled failures=0x0000000000000000",
            b"CASXI_RESUMED",
        ]);
        let checks = judge_one("unexpected-irq", twice, Machine::Virt);
        assert_eq!(
            failed(&checks),
            [
                "run 1 transcript",
                "run 1 exception 1",
                "run 1 unexpected-irq-disabled"
            ]
        );
        let outside = unexpected_transcript(0x4020_1188);
        let checks = judge_one("unexpected-irq", outside, Machine::Virt);
        assert_eq!(failed(&checks), ["run 1 exception 1"]);
    }

    /// The receipt of a test image must name the machine of its case, so
    /// the SError case fails without EL2 and the breakpoint case with it;
    /// a run with input, an instruction count or another image fails too.
    #[test]
    fn a_receipt_of_another_machine_or_with_input_fails() {
        let checks = judge_one(
            "injected-serror",
            serror_transcript(SERROR_RECORD),
            Machine::Virt,
        );
        assert_eq!(failed(&checks), ["run 1 receipt"]);
        let checks = judge_one("el1-brk", brk_transcript(BRK_RECORD), Machine::VirtEl2);
        assert_eq!(failed(&checks), ["run 1 receipt"]);
        let transcript = brk_transcript(BRK_RECORD);
        let changes: [fn(&mut Value); 3] = [
            |r| r["input"] = good_receipt(b"")["input"].clone(),
            |r| {
                let command = r["qemu"]["command"].as_array_mut().unwrap();
                command.insert(3, json!("-icount"));
                command.insert(4, json!("shift=3"));
            },
            |r| r["image"]["sha256"] = json!("2".repeat(64)),
        ];
        for change in changes {
            let mut receipt = image_receipt(&transcript, Machine::Virt);
            change(&mut receipt);
            let run = Run {
                receipt,
                transcript: transcript.clone(),
            };
            let checks = judge_records(
                case("el1-brk"),
                IMAGE_SHA256,
                &symbols(),
                None,
                None,
                &[run],
            );
            assert_eq!(failed(&checks), ["run 1 receipt"]);
        }
    }

    /// A symbol that the image lacks fails the check of the record, and a
    /// case of one run fails with none.
    #[test]
    fn a_missing_symbol_or_run_fails() {
        let transcript = brk_transcript(BRK_RECORD);
        let run = Run {
            receipt: image_receipt(&transcript, Machine::Virt),
            transcript,
        };
        let checks = judge_records(case("el1-brk"), IMAGE_SHA256, &[], None, None, &[run]);
        assert_eq!(failed(&checks), ["run 1 exception 1"]);
        let checks = judge_records(case("el1-brk"), IMAGE_SHA256, &symbols(), None, None, &[]);
        assert_eq!(failed(&checks), ["runs"]);
    }
}

mod memory {
    use super::*;

    /// The exception records of a good run of `kernel-memory` with the
    /// addresses of [`symbols`], a tree of 1 MiB and the RAM of the runner,
    /// in the order of its probes: the last page of the tree and the first
    /// page of the image read through the direct map, a write to the start
    /// of the read-only data, a branch to the direct-map page below the last
    /// page of RAM, and a read of the guard page. The syndromes are those
    /// of the Arm Architecture Reference Manual: a data abort at EL1, EC
    /// `0x25`, with `IL` 1 and a translation fault at level 3, FSC `0x07`,
    /// or with `WnR` 1 and a permission fault at level 3, FSC `0x0f`; an
    /// instruction abort at EL1, EC `0x21`, with a permission fault at level
    /// 2, FSC `0x0e`.
    const FAULTS: [&str; 5] = [
        "CASXI_EXCEPTION vector=4 ESR=0x0000000096000007 ELR=0x0000000040201200 FAR=0xffffff80400ff000 SPSR=0x00000000600003c5 class=sync",
        "CASXI_EXCEPTION vector=4 ESR=0x0000000096000007 ELR=0x0000000040201200 FAR=0xffffff8040200000 SPSR=0x00000000600003c5 class=sync",
        "CASXI_EXCEPTION vector=4 ESR=0x000000009600004f ELR=0x0000000040201208 FAR=0x0000000040210000 SPSR=0x00000000600003c5 class=sync",
        "CASXI_EXCEPTION vector=4 ESR=0x000000008600000e ELR=0xffffff8047ffe000 FAR=0xffffff8047ffe000 SPSR=0x00000000600003c5 class=sync",
        "CASXI_EXCEPTION vector=4 ESR=0x0000000096000007 ELR=0x0000000040201200 FAR=0x000000004027f000 SPSR=0x00000000600003c5 class=sync",
    ];

    /// The self-checks of `kernel-memory`, in order.
    const CHECKS: [&str; 13] = [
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
    ];

    /// The transcript of a run of `kernel-memory` with the exception records
    /// `faults` and its self-checks with no failure.
    fn transcript(faults: &[String]) -> Vec<u8> {
        let checks: Vec<String> = CHECKS
            .iter()
            .map(|name| format!("CASXI_CHECK name={name} failures=0x0000000000000000"))
            .collect();
        let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=kernel-memory"];
        for fault in faults {
            all.extend([&b""[..], fault.as_bytes()]);
        }
        all.extend(checks.iter().map(String::as_bytes));
        all.push(b"CASXI_RESUMED");
        lines(&all)
    }

    /// The good exception records, with `from` replaced by `to` in record
    /// `index`.
    fn faults_with(index: usize, from: &str, to: &str) -> Vec<String> {
        let mut faults = FAULTS.map(str::to_string).to_vec();
        assert!(faults[index].contains(from), "{from}");
        faults[index] = faults[index].replace(from, to);
        faults
    }

    /// The checks of one run of `kernel-memory` with `transcript` and the
    /// symbols `symbols`.
    fn judge_kernel_memory(transcript: Vec<u8>, symbols: &[(String, u64)]) -> Vec<Check> {
        let run = Run {
            receipt: image_receipt(&transcript, Machine::Virt),
            transcript,
        };
        judge_records(
            case("kernel-memory"),
            IMAGE_SHA256,
            symbols,
            None,
            None,
            &[run],
        )
    }

    /// A good run passes: its receipt, its records, each fault, each
    /// self-check, the count of runs and the edge of the image are checks
    /// of their own. The case boots its image once, without input, and
    /// reads the symbols of its faults and of the edge.
    #[test]
    fn a_good_run_of_kernel_memory_passes() {
        let checks = judge_kernel_memory(transcript(&faults_with(0, "", "")), &symbols());
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let mut names = vec!["run 1 receipt".to_string(), "run 1 transcript".to_string()];
        names.extend((1..=5).map(|n| format!("run 1 exception {n}")));
        names.extend(CHECKS.iter().map(|name| format!("run 1 {name}")));
        names.extend(["runs".to_string(), "image edges".to_string()]);
        let got: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(got, names);
        let kernel_memory = case("kernel-memory");
        assert_eq!(
            (kernel_memory.runs, kernel_memory.machine),
            (1, Machine::Virt)
        );
        assert_eq!(case_inputs(kernel_memory), Vec::new());
        assert_eq!(case_inputs(case(CASE)).len(), 1);
        let Judgment::KernelMemory(exceptions, _) = kernel_memory.judgment else {
            panic!("the case of kernel memory");
        };
        assert_eq!(
            symbols_of(exceptions),
            [
                "krepi_test_load",
                "krepi_test_store",
                "krepi_test_execute_never"
            ]
        );
    }

    /// A fault of another class, level, kind or write bit, or with another
    /// return address, fails the check of its record alone; the other bits
    /// of the ISS, which QEMU may fill, do not matter.
    #[test]
    fn a_fault_of_another_kind_or_address_fails() {
        for (what, index, from, to) in [
            (
                "translation for permission",
                2,
                "ESR=0x000000009600004f",
                "ESR=0x0000000096000047",
            ),
            (
                "a read for the write",
                2,
                "ESR=0x000000009600004f",
                "ESR=0x000000009600000f",
            ),
            (
                "a write for a read",
                0,
                "ESR=0x0000000096000007",
                "ESR=0x0000000096000047",
            ),
            (
                "level 2",
                1,
                "ESR=0x0000000096000007",
                "ESR=0x0000000096000006",
            ),
            (
                "a lower level",
                4,
                "ESR=0x0000000096000007",
                "ESR=0x0000000092000007",
            ),
            (
                "a 16-bit instruction",
                4,
                "ESR=0x0000000096000007",
                "ESR=0x0000000094000007",
            ),
            (
                "level 3",
                3,
                "ESR=0x000000008600000e",
                "ESR=0x000000008600000f",
            ),
            (
                "a data abort",
                3,
                "ESR=0x000000008600000e",
                "ESR=0x000000009600000e",
            ),
            (
                "another page",
                3,
                "ELR=0xffffff8047ffe000",
                "ELR=0xffffff8047fff000",
            ),
            (
                "another probe",
                2,
                "ELR=0x0000000040201208",
                "ELR=0x0000000040201200",
            ),
            ("another class", 0, "class=sync", "class=brk"),
        ] {
            let checks = judge_kernel_memory(transcript(&faults_with(index, from, to)), &symbols());
            let own = format!("run 1 exception {}", index + 1);
            assert_eq!(failed(&checks), [own.as_str()], "{what}");
        }
        // ISV, SAS, SRT and SF of the data abort are not judged.
        let filled = faults_with(0, "ESR=0x0000000096000007", "ESR=0x00000000978f0007");
        let checks = judge_kernel_memory(transcript(&filled), &symbols());
        assert_eq!(failed(&checks), Vec::<&str>::new());
        // A missing fault fails the transcript and every record with it.
        let mut missing = FAULTS.map(str::to_string).to_vec();
        missing.remove(3);
        let checks = judge_kernel_memory(transcript(&missing), &symbols());
        assert!(failed(&checks).contains(&"run 1 transcript"));
        assert!(failed(&checks).contains(&"run 1 a4-device-console"));
        let text = String::from_utf8(transcript(&faults_with(0, "", ""))).unwrap();
        let failing = text.replace(
            "name=a2-execute-never failures=0x0000000000000000",
            "name=a2-execute-never failures=0x0000000000000001",
        );
        let checks = judge_kernel_memory(failing.into_bytes(), &symbols());
        assert_eq!(failed(&checks), ["run 1 a2-execute-never"]);
    }

    /// The image must start at `0x4020_0000` and end on a page boundary
    /// inside that 2 MiB block, or the edge check fails.
    #[test]
    fn the_image_must_lie_in_its_block() {
        let good = transcript(&faults_with(0, "", ""));
        let with = |name: &str, address: u64| {
            let mut symbols = symbols();
            symbols.retain(|(symbol, _)| symbol != name);
            symbols.push((name.to_string(), address));
            failed(&judge_kernel_memory(good.clone(), &symbols)).join(", ")
        };
        assert_eq!(with("__image_end", 0x403f_f000), "");
        assert_eq!(with("__text_start", 0x4020_1000), "image edges");
        assert_eq!(with("__image_end", 0x4040_0000), "image edges");
        assert_eq!(with("__image_end", 0x4029_0800), "image edges");
        assert_eq!(with("__image_end", 0x4020_0000), "image edges");
        let mut without = symbols();
        without.retain(|(symbol, _)| symbol != "__image_end");
        let checks = judge_kernel_memory(good, &without);
        assert_eq!(failed(&checks), ["image edges"]);
    }

    /// The count records of a good run of `boot-memory` for a tree of 1 MiB
    /// and the image of [`symbols`], written from the contracts: the lower
    /// kernel set uses the root, the level 2 tables of the RAM and of the
    /// devices and the level 3 tables of the block of the image, of the
    /// tree, of the PL011 and of the GICv2, 7, and maps the 11 pages of the
    /// text, 3 of the read-only data, 113 of the data up to the guard page,
    /// 16 of the stack, 256 of the tree and 1 + 32 of the devices, 432; the
    /// direct map uses the root, the level 2 table and the level 3 tables of
    /// the blocks at `0x4000_0000` and `0x4020_0000`, 4, and maps the 62
    /// blocks from `0x4040_0000` to the end of RAM and the 256 pages from
    /// the tree to the image and the 368 above the image, 624.
    const COUNTS: [&str; 2] = [
        "CASXI_MEMORY tree=1048576 ram=1 reserved=0 boot=2 managed=1 usable=2",
        "CASXI_TABLES lower=7,0,432 direct=4,62,624",
    ];

    /// The transcript of a run of `boot-memory` with the count records
    /// `counts` and its self-check with the mask `failures`.
    fn boot_transcript(counts: [&str; 2], failures: u64) -> Vec<u8> {
        let check = format!("CASXI_CHECK name=stack-depth failures={failures:#018x}");
        let [memory, tables] = counts.map(str::as_bytes);
        lines(&[
            b"CASXI_TEST image=boot-memory",
            memory,
            tables,
            check.as_bytes(),
            b"CASXI_RESUMED",
        ])
    }

    /// The checks of the runs of `boot-memory` with `transcripts` on a
    /// machine whose tree has `tree` bytes.
    fn judge_boot_memory(transcripts: &[&[u8]], tree: Option<u64>) -> Vec<Check> {
        let run = |transcript: &&[u8]| Run {
            receipt: image_receipt(transcript, Machine::Virt),
            transcript: transcript.to_vec(),
        };
        let runs: Vec<Run> = transcripts.iter().map(run).collect();
        judge_records(
            case("boot-memory"),
            IMAGE_SHA256,
            &symbols(),
            tree,
            None,
            &runs,
        )
    }

    /// The names of the failed checks of [`judge_boot_memory`], joined.
    fn boot_failures(transcripts: &[&[u8]], tree: Option<u64>) -> String {
        failed(&judge_boot_memory(transcripts, tree)).join(", ")
    }

    /// Three identical runs with the counts of the contracts pass; each run's
    /// receipt, records, counts and self-check are checks of their own,
    /// beside the count of runs and the identity of the transcripts.
    #[test]
    fn three_identical_runs_of_boot_memory_with_the_contract_counts_pass() {
        let good = boot_transcript(COUNTS, 0);
        let checks = judge_boot_memory(&[good.as_slice(); 3], Some(0x10_0000));
        assert_eq!(failed(&checks), Vec::<&str>::new());
        let mut names = Vec::new();
        for n in 1..=3 {
            for check in [
                "receipt",
                "transcript",
                "memory counts",
                "table counts",
                "stack-depth",
            ] {
                names.push(format!("run {n} {check}"));
            }
        }
        names.extend(["runs".to_string(), "identical transcripts".to_string()]);
        let got: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
        assert_eq!(got, names);
        let boot_memory = case("boot-memory");
        assert_eq!((boot_memory.runs, boot_memory.machine), (3, Machine::Virt));
        assert_eq!(case_inputs(boot_memory), Vec::new());
        // A tree of 1 MiB and 2 KiB has one page more in the lower kernel set
        // and leaves one less to the direct map.
        let longer = boot_transcript(
            [
                "CASXI_MEMORY tree=1050624 ram=1 reserved=0 boot=2 managed=1 usable=2",
                "CASXI_TABLES lower=7,0,433 direct=4,62,623",
            ],
            0,
        );
        assert_eq!(boot_failures(&[longer.as_slice(); 3], Some(0x10_0800)), "");
    }

    /// A count other than that of the contracts, a failed self-check, a
    /// swapped record or a run that differs fails, and so do the counts of
    /// a tree other than the machine's, of an unknown tree or of one that
    /// leaves no page below the image, and two runs.
    #[test]
    fn other_counts_a_failed_check_or_differing_runs_fail() {
        let good = boot_transcript(COUNTS, 0);
        let second =
            |transcript: &[u8]| boot_failures(&[&good, transcript, &good], Some(0x10_0000));
        for (from, to, check) in [
            ("tree=1048576", "tree=1048577", "memory counts"),
            ("reserved=0", "reserved=1", "memory counts"),
            ("usable=2", "usable=1", "memory counts"),
            ("lower=7,0,432", "lower=7,0,431", "table counts"),
            ("lower=7,0,432", "lower=6,0,432", "table counts"),
            ("direct=4,62,624", "direct=3,62,624", "table counts"),
            ("direct=4,62,624", "direct=4,63,624", "table counts"),
        ] {
            let text = String::from_utf8(good.clone()).unwrap().replace(from, to);
            assert_eq!(
                second(text.as_bytes()),
                format!("run 2 {check}, identical transcripts"),
                "{to}"
            );
        }
        let failing = boot_transcript(COUNTS, 1);
        assert_eq!(second(&failing), "run 2 stack-depth, identical transcripts");
        let swapped = lines(&[
            b"CASXI_TEST image=boot-memory",
            COUNTS[1].as_bytes(),
            COUNTS[0].as_bytes(),
            b"CASXI_CHECK name=stack-depth failures=0x0000000000000000",
            b"CASXI_RESUMED",
        ]);
        assert_eq!(
            second(&swapped),
            "run 2 transcript, run 2 memory counts, run 2 table counts, run 2 stack-depth, identical transcripts"
        );
        let counts: Vec<String> = (1..=3)
            .flat_map(|n| {
                [
                    format!("run {n} memory counts"),
                    format!("run {n} table counts"),
                ]
            })
            .collect();
        for tree in [Some(0x10_1000), None, Some(0x20_0000), Some(39)] {
            assert_eq!(
                boot_failures(&[good.as_slice(); 3], tree),
                counts.join(", "),
                "{tree:?}"
            );
        }
        assert_eq!(
            boot_failures(&[good.as_slice(); 2], Some(0x10_0000)),
            "runs"
        );
    }
}

/// The cases name each symbol once, the test images once each, and the
/// suite takes the worst outcome of its cases.
#[test]
fn the_cases_name_their_symbols_images_and_outcome() {
    let Judgment::Records(exceptions, _) = case("injected-serror").judgment else {
        panic!("a case of records");
    };
    assert_eq!(
        symbols_of(exceptions),
        ["krepi_test_serror", "krepi_test_serror_end"]
    );
    assert_eq!(
        test_images(),
        [
            "el1-brk",
            "injected-serror",
            "el1-fp-trap",
            "timer-irq",
            "irq-registers",
            "sp-el0-brk",
            "unexpected-irq",
            "clean-code-to-pou",
            "invalidate-to-poc",
            "invalidate-tlb-page",
            "code-publication",
            "boot-memory",
            "kernel-memory",
            "object-table",
            "object-table-too-large",
            "root-boot",
            "dispatch",
            "creation",
            "vm",
            "el0-processes",
            "asid-reuse",
            "context-switch",
            "context-validate",
            "budget-schedule",
            "process-faults",
            "process-end"
        ]
    );
    let all = |outcomes: &[Outcome]| suite_outcome(outcomes);
    assert_eq!(all(&[Outcome::Pass, Outcome::Pass]), Outcome::Pass);
    assert_eq!(all(&[Outcome::Pass, Outcome::Fail]), Outcome::Fail);
    assert_eq!(all(&[Outcome::Fail, Outcome::Error]), Outcome::Error);
    assert_eq!(
        all(&[Outcome::Error, Outcome::Interrupted]),
        Outcome::Interrupted
    );
    assert_eq!(all(&[]), Outcome::Pass);
}

mod objects {
    use super::*;

    /// The allocation records of the default record for a tree of 1 MiB and
    /// the image of [`symbols`], written from the objects contract: the
    /// allocations take 4, 4, 4, 4, 1, 2944, 64 and 12 pages, in their
    /// order; the capability tables go above the image, from its end at
    /// `0x4029_0000`, and the others take 93 of the 256 pages from the end
    /// of the tree at `0x4010_0000` to the image.
    const ALLOCATED: [&str; 8] = [
        "CASXI_ALLOCATION name=processes pages=4 start=0x0000000040100000 end=0x0000000040104000",
        "CASXI_ALLOCATION name=threads pages=4 start=0x0000000040104000 end=0x0000000040108000",
        "CASXI_ALLOCATION name=endpoints pages=4 start=0x0000000040108000 end=0x000000004010c000",
        "CASXI_ALLOCATION name=notifications pages=4 start=0x000000004010c000 end=0x0000000040110000",
        "CASXI_ALLOCATION name=device-grants pages=1 start=0x0000000040110000 end=0x0000000040111000",
        "CASXI_ALLOCATION name=capability-tables pages=2944 start=0x0000000040290000 end=0x0000000040e10000",
        "CASXI_ALLOCATION name=region-tables pages=64 start=0x0000000040111000 end=0x0000000040151000",
        "CASXI_ALLOCATION name=write-sets pages=12 start=0x0000000040151000 end=0x000000004015d000",
    ];

    /// The self-checks of `object-table`, in the order of their records.
    const CHECKS: [&str; 3] = ["capability-tables", "object-table", "stack-depth"];

    /// The transcript of a run of `object-table` with the allocation records
    /// `records` and its self-checks, of which `failing` has the mask 1.
    fn object_transcript(records: &[&str], failing: Option<&str>) -> Vec<u8> {
        let check = |name: &str| {
            let failures = u64::from(failing == Some(name));
            format!("CASXI_CHECK name={name} failures={failures:#018x}")
        };
        let checks = CHECKS.map(check);
        let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=object-table"];
        all.extend(records.iter().map(|record| record.as_bytes()));
        all.extend(checks.iter().map(|check| check.as_bytes()));
        all.push(b"CASXI_RESUMED");
        lines(&all)
    }

    /// The names of the failed checks of the runs of `case` with
    /// `transcripts` on a machine whose tree has `tree` bytes, joined.
    fn failures(case: &str, transcripts: &[&[u8]], tree: Option<u64>) -> String {
        let run = |transcript: &&[u8]| Run {
            receipt: image_receipt(transcript, Machine::Virt),
            transcript: transcript.to_vec(),
        };
        let runs: Vec<Run> = transcripts.iter().map(run).collect();
        let checks = judge_records(
            super::case(case),
            IMAGE_SHA256,
            &symbols(),
            tree,
            None,
            &runs,
        );
        failed(&checks).join(", ")
    }

    /// Three identical runs with the ranges of the contract pass, each
    /// record a check of its own; a tree of one more page moves every range
    /// up by a page.
    #[test]
    fn three_identical_runs_of_the_object_table_with_the_contract_ranges_pass() {
        let good = object_transcript(&ALLOCATED, None);
        assert_eq!(
            failures("object-table", &[good.as_slice(); 3], Some(0x10_0000)),
            ""
        );
        let run = Run {
            receipt: image_receipt(&good, Machine::Virt),
            transcript: good.clone(),
        };
        let checks = judge_records(
            case("object-table"),
            IMAGE_SHA256,
            &symbols(),
            Some(0x10_0000),
            None,
            &[run],
        );
        assert_eq!(checks.len(), 2 + 8 + 3 + 2);
        assert_eq!(checks[2].name, "run 1 allocation processes");
        assert_eq!(checks[9].name, "run 1 allocation write-sets");
        assert_eq!(checks[10].name, "run 1 capability-tables");
        assert_eq!(checks[12].name, "run 1 stack-depth");
        let object_table = case("object-table");
        assert_eq!(
            (object_table.runs, object_table.machine),
            (3, Machine::Virt)
        );
        assert_eq!(case_inputs(object_table), Vec::new());
        let moved = object_records(&symbols(), 0x10_0800).unwrap();
        assert_eq!(
            moved[0],
            ALLOCATED[0]
                .replace("40100000", "40101000")
                .replace("40104000", "40105000")
        );
    }

    /// Other pages or ranges, a failed self-check, a transcript of the object
    /// table alone or a run that differs fails, and so do the ranges of an
    /// unknown tree.
    #[test]
    fn other_ranges_a_failed_check_or_differing_runs_fail() {
        let good = object_transcript(&ALLOCATED, None);
        let second = |transcript: &[u8]| {
            failures(
                "object-table",
                &[good.as_slice(), transcript, good.as_slice()],
                Some(0x10_0000),
            )
        };
        for (index, from, to) in [
            (0, "pages=4", "pages=5"),
            (5, "start=0x0000000040290000", "start=0x0000000040291000"),
            (7, "end=0x000000004015d000", "end=0x000000004015e000"),
        ] {
            let mut records = ALLOCATED.map(str::to_string);
            records[index] = records[index].replace(from, to);
            let records: Vec<&str> = records.iter().map(String::as_str).collect();
            let name = ALLOCATIONS[index];
            assert_eq!(
                second(&object_transcript(&records, None)),
                format!("run 2 allocation {name}, identical transcripts")
            );
        }
        for name in CHECKS {
            assert_eq!(
                second(&object_transcript(&ALLOCATED, Some(name))),
                format!("run 2 {name}, identical transcripts")
            );
        }
        let mut alone: Vec<&[u8]> = vec![b"CASXI_TEST image=object-table"];
        alone.extend(ALLOCATED.iter().map(|record| record.as_bytes()));
        alone.push(b"CASXI_CHECK name=object-table failures=0x0000000000000000");
        alone.push(b"CASXI_RESUMED");
        let failed = second(&lines(&alone));
        assert!(failed.contains("run 2 transcript"), "{failed}");
        let all: Vec<String> = (1..=3)
            .flat_map(|n| ALLOCATIONS.map(|name| format!("run {n} allocation {name}")))
            .collect();
        assert_eq!(
            failures("object-table", &[good.as_slice(); 3], None),
            all.join(", ")
        );
    }

    /// An allocation that the rest of the pages below the image does not
    /// hold is carved above the image, and a later one that it holds below.
    #[test]
    fn allocations_that_do_not_fit_below_the_image_go_above_it() {
        let records = object_records(&symbols(), 0x1c_0000).unwrap();
        let range = |record: &str| record.split_once(" start=").unwrap().1.to_string();
        assert_eq!(
            range(&records[4]),
            "0x00000000401d0000 end=0x00000000401d1000"
        );
        assert_eq!(
            range(&records[5]),
            "0x0000000040290000 end=0x0000000040e10000"
        );
        assert_eq!(
            range(&records[6]),
            "0x0000000040e10000 end=0x0000000040e50000"
        );
        assert_eq!(
            range(&records[7]),
            "0x00000000401d1000 end=0x00000000401dd000"
        );
    }

    /// The image whose record does not fit passes with the panic record of
    /// the objects component, its location and `CASXI_HALTED`, and fails
    /// with another message, another end or an unknown tree.
    #[test]
    fn the_record_that_does_not_fit_stops_the_boot() {
        let panic = |message: &[u8], last: &[u8]| {
            lines(&[
                b"CASXI_TEST image=object-table-too-large",
                b"",
                message,
                b"CASXI_PANIC_LOCATION file=boards/qemu-virt/src/object_table.rs line=208 column=44",
                last,
            ])
        };
        let good = panic(b"CASXI_PANIC objects: InsufficientMemory", b"CASXI_HALTED");
        assert_eq!(
            failures(
                "object-table-too-large",
                &[good.as_slice()],
                Some(0x10_0000)
            ),
            ""
        );
        let other = panic(
            b"CASXI_PANIC objects: InvalidConfiguration",
            b"CASXI_HALTED",
        );
        let resumed = panic(b"CASXI_PANIC objects: InsufficientMemory", b"CASXI_RESUMED");
        for transcript in [other, resumed] {
            let failed = failures(
                "object-table-too-large",
                &[transcript.as_slice()],
                Some(0x10_0000),
            );
            assert_eq!(failed, "run 1 transcript");
        }
        assert_eq!(
            failures("object-table-too-large", &[good.as_slice()], None),
            "record exceeds the free pages"
        );
        assert_eq!(
            failures(
                "object-table-too-large",
                &[good.as_slice(); 2],
                Some(0x10_0000)
            ),
            "runs"
        );
    }

    /// The source of the module `objects` of the core, whose constants give
    /// the bytes of its items.
    const CORE_OBJECTS: &str = include_str!("../../../kernel/src/objects.rs");

    /// The source of the host tests of the module `objects` of the core,
    /// whose constant `QEMU_VIRT_DEFAULTS` holds the default record of QEMU
    /// virt.
    const CORE_OBJECT_TESTS: &str = include_str!("../../../kernel/src/objects/tests.rs");

    /// The text after `prefix` on the line of `source` that starts with it.
    fn after<'a>(source: &'a str, prefix: &str) -> &'a str {
        source
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .unwrap_or_else(|| panic!("no line starts with {prefix}"))
    }

    /// The default record and the bytes of the items of the suite are the
    /// core's, read from its sources rather than imported, so that the
    /// expectation stays apart from the code under test and a change of the
    /// core's constants fails here before it fails on QEMU.
    #[test]
    fn the_default_record_and_the_item_bytes_are_those_of_the_core() {
        let items = [
            "PROCESS_SLOT_BYTES",
            "THREAD_SLOT_BYTES",
            "ENDPOINT_SLOT_BYTES",
            "NOTIFICATION_SLOT_BYTES",
            "DEVICE_GRANT_SLOT_BYTES",
            "CAPABILITY_ENTRY_BYTES",
            "REGION_ROW_BYTES",
            "WRITE_SET_BYTES",
        ];
        let bytes = items.map(|name| {
            let value = after(CORE_OBJECTS, &format!("const {name}: u64 = "));
            value
                .trim_end_matches(';')
                .replace('_', "")
                .parse::<u64>()
                .unwrap()
        });
        assert_eq!(bytes, ITEM_BYTES);
        let record: Vec<u64> = after(CORE_OBJECT_TESTS, "const QEMU_VIRT_DEFAULTS: [u32; 12] = [")
            .trim_end_matches("];")
            .split(", ")
            .map(|field| field.parse().unwrap())
            .collect();
        assert_eq!(record, DEFAULT_RECORD);
    }

    /// The notes pass when `llvm-readobj` lists the build-id note, and fail
    /// on the warning that it gives for a note section of another alignment.
    #[test]
    fn the_notes_must_list_the_build_id_without_a_warning() {
        let note =
            "Notes [\n  {\n    Owner: GNU\n    Type: NT_GNU_BUILD_ID (unique build ID bitstring)\n";
        assert_eq!(notes_hold_the_build_id(note), Ok(()));
        let warning = "Notes [\nllvm-readobj: warning: 'image': unable to read notes from the SHT_NOTE section with index 2: alignment (4096) is not 4 or 8\n]";
        assert!(notes_hold_the_build_id(warning).is_err());
    }
}

mod budget;
mod context;
mod creation;
mod dispatch;
mod el0;
mod faults;
mod root;
mod vm;
