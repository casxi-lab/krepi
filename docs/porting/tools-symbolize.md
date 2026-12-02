---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - tools/src/symbolize.rs
  - tools/tests/kernel/foundations.rs
destination:
  - tools/src/symbolize.rs
  - tools/src/symbolize/tests.rs
treatment: ported
features: none
---

# Porting record: tools/src/symbolize.rs

## Summary

Fault symbolization on the host, the command `cargo xtask symbolize --elf
PATH --build-id ID [--return-address] [--no-lines] [--json] ADDRESS...`:
it reads an ELF with the bounded reader of [elf](tools-elf.md), refuses it
unless its GNU build-id equals the one of the fault record, and resolves
each address, such as the program counter, the link register or a return
address of a frame record, to the function symbol that contains it and,
through the `llvm-objdump` of the pinned toolchain, to the demangled name
and the `file:line` of its line table. The module is ported with the
bounds of the runs of the tool, its checks of the addresses, the build-id
and the image and their messages, the command line of the tool and the
reading of its output, the report and its text form; the tool is found in
the `llvm-tools` component of the toolchain that `rust-toolchain.toml`
pins, which `cargo xtask image` uses for `llvm-objcopy` as well, through
two runs of `rustc` that, unlike the legacy lookup, are not bounded and
whose sysroot is not checked, as the Changes say. The tests are the unit
tests of the legacy module and the symbolization parts of the legacy
integration tests of the kernel foundations, which
[elf](tools-elf.md#not-carried-over) leaves to this record, on the test
image of the crate in place of a synthetic image.

## Changes

- **Tool.** `resolve_objdump` requires an exact version in the `channel`
  of `rust-toolchain.toml`, three numbers, and takes `llvm_tool(root,
  "llvm-objdump")`: `rustc`, or the program that `RUSTC` names, run in the
  repository root, gives the sysroot and the `host:` of `-vV`, and the tool
  is `lib/rustlib/<host>/bin/llvm-objdump` below that sysroot. The legacy
  function also accepted `stable`, looked first below
  `work/rustup/toolchains/<channel>-*` of the root and then ran the `rustc`
  of the search path as `rustc +<channel> --print sysroot`, taking the only
  `llvm-objdump` below `lib/rustlib/*/bin`. `llvm_tool` was the lookup of
  `cargo xtask image` in `xtask/src/image.rs`, which now calls it here; it
  returns a `Failure`. The search path never gives the tool. The two runs
  of `rustc`, `--print sysroot` and `-vV`, are not bounded: they have no
  time limit and no output limit, they run without `RUSTUP_AUTO_INSTALL=0`
  and `LC_ALL=C`, and the sysroot is not checked to be one absolute path.
  The legacy `rustc +<channel> --print sysroot` was a bounded run of
  `bounded_command`, whose output had to be one absolute path, or the
  lookup failed with `invalid configured Rust sysroot`. A missing tool
  fails with a message that names the `llvm-tools` component of
  `rust-toolchain.toml`, where the legacy message said `install it or use
  --no-lines`.
- **Version.** The tool must name the pinned release in its version text:
  the bounded run of `llvm-objdump --version` must print a line `LLVM
  version` that holds `-rust-<channel>-`, as the LLVM of a Rust toolchain
  does, such as `LLVM version 23.1.1-rust-1.99.0-stable`. A tool of
  another toolchain, which `cargo +<toolchain>` or `RUSTUP_TOOLCHAIN`
  would select, is refused with `<path> is not the llvm-objdump of the Rust
  toolchain <channel>`. The legacy lookup did not read the version.
- **Command line.** `clap` reads it with the builder, as for the other
  commands of the crate ([serial_capture](tools-serial_capture.md#changes)):
  the help, the usage and the usage errors are clap's texts, the help exits
  with 0 and a usage error with 2, an option with a value takes it after
  `=` or as the next argument, and a repeated option keeps its last value.
  The legacy `main` read the arguments by hand, printed its own `USAGE`
  line with an error in the form of argparse and had no help.
- **Output.** The lines go through the streams of `tools/src/console.rs`
  ([serial_capture](tools-serial_capture.md#changes)), so a failed write
  gives status 120.
  Each address line, and the message of `SYMBOLIZE FAIL`, is rendered for a
  terminal by `render` of [serial_capture](tools-serial_capture.md#changes)
  in place of the legacy `unicode_escape`, Python's codec: a printable
  character that is not ASCII stays, and a control character is written as
  `\u{1b}`. `--json` prints the report with its keys sorted, in the pretty
  form of [report values](tools-report.md#changes) with an indent of two
  spaces and text that is not ASCII as UTF-8, in place of one line of
  `json.dumps(sort_keys=True)` with ASCII escapes.
- **Report.** The report is a `serde_json` value with the legacy keys,
  and `elf_sha256` is the SHA-256 of the `sha2` crate in place of the
  legacy `sha256` module ([report values](tools-report.md#changes)).
- **Verified copy.** With lines, the tool reads `verified.elf`, a copy of
  the bytes whose build-id was checked, in a new directory
  `krepi-symbolize-<process>-<counter>-<time>` below the temporary
  directory of the system, created exclusively with mode 0700, the file
  with `create_new`; the directory is removed when the resolution ends,
  also after a failed write. The legacy directory
  `casxi-symbolize-<process>-<time>` was created with `create_dir_all`, also
  without lines.
- **Runs of the tool.** `bounded_command` takes its arguments as `OsStr`,
  so a path is passed as it is, and a tool that a signal ends fails with
  `symbol tool ended by signal N` in place of an exit status of `-N`; the
  bounds, their order and the deadline, set before the spawn, are
  unchanged.
- **Resolution.** `resolve_addresses(elf, expected_id, addresses,
  return_address, lines)` takes `lines` as an optional function that finds
  the tool, in place of the repository root and a flag, so that the tests
  give it a tool of their own; it calls the function only after the
  build-id has been checked. A failure to read `rust-toolchain.toml` names
  the file.

## Tests carried over

| Legacy test | krepi test | Expected values |
| --- | --- | --- |
| `tools/src/symbolize.rs` `tests::objdump_lines_are_recognized` | `symbolize::tests::objdump_lines_are_recognized` | Unchanged, but for the assertion of `unicode_escape`, which is not carried over. Added: the label, the function line and an instruction line as the pinned `llvm-objdump` prints them, and the reading of its version |
| `tools/src/symbolize.rs` `tests::addresses_and_identities_are_validated` | `symbolize::tests::addresses_and_identities_are_validated` | Unchanged. Added: the highest aligned address and the messages of an unaligned address, of one without `0x` and of a build-id with a digit that is not hexadecimal |
| `tools/src/symbolize.rs` `tests::external_tool_output_time_and_exit_are_bounded` | `symbolize::tests::external_tool_output_time_and_exit_are_bounded` | Unchanged. Added: the standard error counts with the output, a signal fails, the tool runs with `LC_ALL=C` and empty `DEBUGINFOD_URLS` and `RUSTUP_AUTO_INSTALL=0`, and a missing executable fails |
| `tools/tests/kernel/foundations.rs` `examples::ex5_symbolization_resolves_functions_and_adjusts_saved_return_addresses`, its symbolization part | `symbolize::tests::addresses_resolve_to_functions_and_saved_return_addresses_to_their_calls` | Changed input: the test image of the crate, `tools/src/test_elf.rs`, in place of the synthetic image. The report is compared whole: `_start` at offsets 0 and `0x44`, `unknown` at `0x48`, in the object after it, and `outside_executable` at 0, with the build-id and the SHA-256 of the image; with `--return-address`, the adjustment 4 and the call at `0x44` for the address `0x48` |
| `tools/tests/kernel/foundations.rs` `examples::ex6_a_mismatched_identity_or_malformed_image_is_rejected`, its build-id part, and `boundaries::address_and_request_limits_are_enforced` | `symbolize::tests::requests_and_records_of_another_image_are_refused`; the parsed addresses in `symbolize::tests::addresses_and_identities_are_validated` | Unchanged messages, on the test image; the mismatch is compared whole. Added: the tool is not looked for after a mismatch, a failure to find it fails the resolution, and a missing file fails |
| `tools/tests/kernel/foundations.rs` `properties::real_image_resolves_kernel_main_to_its_source` | `symbolize::tests::the_pinned_objdump_resolves_the_test_image` | Changed input: the pinned `llvm-objdump` resolves `_start` of the test image, which has no line table, so its location is null; the legacy test resolved `kernel_main` of the built prototype image, when one was there, to `src/entry.rs`. The channel `stable` is refused |

New tests:
`symbolize::tests::the_tool_names_functions_and_locations_from_a_verified_copy`
runs a fake `llvm-objdump` that gives the name and the `file:line:column`,
holds its exact arguments and checks that it reads a copy, which is gone
afterwards, and that its failure fails the resolution;
`symbolize::tests::the_command_prints_the_report_as_text_or_json` and
`symbolize::tests::usage_errors_and_failures_exit_with_2` run the command.
The tests need the `llvm-tools` component of the pinned toolchain, `sh`,
`cmp` and `printf`.

## Behaviour changes

| Behaviour | Legacy | krepi | Test |
| --- | --- | --- | --- |
| `channel = "stable"` in `rust-toolchain.toml` | The tool of the stable toolchain | Refused: `symbolization requires an exact Rust toolchain version` | `symbolize::tests::the_pinned_objdump_resolves_the_test_image` |
| The tool | Below `work/rustup/toolchains` or the sysroot of `rustc +<channel>` from the search path | The host directory of the sysroot of the `rustc` that the repository root selects, whose version text names the pinned release | `symbolize::tests::the_pinned_objdump_resolves_the_test_image`, `symbolize::tests::objdump_lines_are_recognized` |
| `--help`, and a usage error | No help; the `USAGE` line and an argparse error, status 2 | clap's help, status 0; clap's usage error, status 2 | `symbolize::tests::usage_errors_and_failures_exit_with_2` |
| A control or non-ASCII character in an address line or a failure message | `unicode_escape` of the address line; the message as it is | `render` of both | `symbolize::tests::the_command_prints_the_report_as_text_or_json` |
| `--json` | One line, ASCII escapes | Sorted keys, two-space indent, UTF-8 | `symbolize::tests::the_command_prints_the_report_as_text_or_json` |
| A tool ended by a signal | `symbol tool failed with exit status -N` | `symbol tool ended by signal N` | `symbolize::tests::external_tool_output_time_and_exit_are_bounded` |

## Hardware evidence to re-obtain

None of its own: the command runs on the host and reads files. Its
resolution of the faults of a board run, with the ELF of the image of the
same CI run, belongs to the evidence of that image, which the
[pi5](pi5.md#hardware-evidence-to-re-obtain) record names.

## Not carried over

- `unicode_escape`, Python's `unicode_escape` codec for the text report,
  with its assertion: see [Changes](#changes).
- The lookup below `work/rustup/toolchains` with `entries_with_prefix` and
  `objdumps_below`, `which`, the `rustc +<channel>` of the search path and
  the channel `stable`, which the pinned toolchain replaces.
- `USAGE` and the reading of the arguments by hand, which `clap` replaces.
- The reference of the module documentation to `scripts/symbolize.py`, a
  Python script that is not ported.
- From `examples::ex5_...`: the comparison of two resolutions of one
  address, as the report is compared whole with its expected value.
- From `properties::real_image_...`: the source location of a function of
  a linker-built image through the real tool, as the tests of this crate
  build no kernel image. The fake tool holds the reading of a location;
  the test of `cargo xtask image` and `cargo xtask suite` in
  `xtask/tests/suite.rs` resolves `pi5_test_breakpoint` of the Raspberry
  Pi 5 test build to a line of its source with the pinned tool, and the
  board run of the test build resolves its faults to their lines.
- The test helpers of `tools/tests/kernel/foundations.rs` for the
  symbolization tests, `TempElf`, `root`, `resolve` and `item`, which the
  scratch directories and the helpers of the new tests replace.
