# Contributing

## Tooling

The Rust toolchain is pinned in `rust-toolchain.toml`; the exact versions of
rustc, Clang, lld and QEMU for each host are in `toolchains.toml`. Before
proposing a change, enable the commit-message hook once and check the diff
from the repository root:

```sh
git config --local core.hooksPath .githooks
git diff --check
git diff --cached --check
```

CI runs the required host checks (`cargo xtask check`) and the QEMU suites
on every pull request to `main` and on every push to `main`; there is no
need to run them on a development machine first. When a step fails and its
log does not show why, run that step alone to reproduce the failure: the
command of the step, such as
`cargo fmt --all --check --manifest-path kernel/Cargo.toml`, or its lane,
with `cargo xtask check --lanes <list>`.
[Testing](docs/conventions/testing.md#entry-points) describes the steps and
the lanes. The formal step runs `cargo xtask formal check` and then the test
vectors in the pinned proof-tool image, which runs executables built on the
host, so it needs a `linux-aarch64` host with Docker and that image; without
them it ends as a tool failure. `cargo xtask formal check` alone needs
neither. CI runs the formal step in a job of its own, which fails unless it
passed, the other lanes of the check in another and the QEMU boot suite in a
third. Beside
them, one job writes the images of the QEMU suites, another runs the suites of
`suites.toml` on those images, and a summary job requires the five jobs to
succeed; the slow tests run in the full line, which the label `full-check`
starts on a reviewed head, and every night. The same label runs the proof
gate on a head whose change affects it, which CI also runs on a manual run
of `main` and once a week; on a push to `main`, CI reviews the record of
the gate of the merged head
([formal verification](docs/formal-verification.md#ci-job)). The jobs
restore a cache of the Cargo registry and build directories and a cache of
the CI tools, which
only the workflow `cache` saves, from `main`. A change that updates a tool
version updates `toolchains.toml` in the same change. The proof tools are
pinned separately, in `verification/toolchain.json`: a change to them runs
`cargo xtask formal toolchain-check` and builds their image in CI, as
[formal verification](docs/formal-verification.md#tool-checks) describes.

`cargo xtask serial-capture` is a local diagnostic tool, not a check, and
what it records is not evidence: it records what a board sends over a
serial port into a new directory below `artifacts/`, with a receipt, and
does not evaluate the board's boot.
[Testing](docs/conventions/testing.md#entry-points) describes what it does.

`cargo xtask qemu <ELF>` is a tool as well, not a check: it runs an image on
QEMU virt until the guest powers the machine off or a limit ends the run,
and records the serial output, QEMU's standard error and a receipt in a new
directory below `artifacts/`, without evaluating the output. The tests of the
check run it on the test image of the host tooling crate.
[Testing](docs/conventions/testing.md#entry-points) describes it and its
receipt.

`cargo xtask image --output-dir <dir>` writes the images that the QEMU
suites boot, the test image and the kernel images of the QEMU boot suite,
and the Raspberry Pi 5 default image and test builds, each as its ELF and
as the flat image that the `llvm-objcopy` of the pinned toolchain writes,
which it builds in `kernel/`, into a new directory, with a record of the
size, SHA-256 digest and commit of each in `images.json`.
[Testing](docs/conventions/testing.md#entry-points) describes the record.

`cargo xtask suite` runs the QEMU suites of `suites.toml` on QEMU virt
through the QEMU runner and judges each case by the expected output of its
image, or a case of a kernel image by the records of the QEMU boot suite:
with `--base <rev>` the smoke cases and the suites that the changed
paths select, without it every suite, and with `--slow` also the slow
cases. CI runs it with `--base` on every pull request to `main`.
[Testing](docs/conventions/testing.md#entry-points) describes the manifest,
the selection and the report.

`cargo xtask run-record` writes the record of one workflow run, its line,
the runner class, minutes, limit and result of each job and its wall clock,
from data of the GitHub API; the workflow `run record` runs it after each
run of the other workflows.
[Testing](docs/conventions/testing.md#entry-points) describes the record.

`cargo xtask release-assets` checks one successful run of the workflow
`check` on a push to `main`, its images by their sizes and digests and its
check receipts, and writes them with `SHA256SUMS` into a new directory as
the assets of a draft release. The workflow `release`, which a person
starts by hand on `main`, runs it and creates the draft; it never
publishes a release.
[Testing](docs/conventions/testing.md#entry-points) describes both.

`cargo xtask usage` writes the usage summary of the CI of a month from data
of the GitHub API and the container registry: the minutes of each runner
class, the storage of the artifacts and the packages and the cache of each
repository, against their thresholds. The workflow `usage` runs it once a
month and on a manual run.
[Testing](docs/conventions/testing.md#entry-points) describes both.

`cargo xtask qemu-boot` is the QEMU boot suite of the kernel: it builds the
QEMU virt default image and the test images in `kernel/`, boots the default
image three times, the test images of the boot memory, of the object table
and of the boot of the root three times each and each other test image once
on QEMU virt through the QEMU
runner, sends the default image serial input and judges each transcript
against the fixed records of the boot contract, the counts of the memory
contracts and the allocations of the objects contract, and writes the receipts
of the runs and of the suite into a new directory below `artifacts/`. CI runs
it on every pull request to `main`.
[Testing](docs/conventions/testing.md#entry-points) describes it.

When a command lands, this page and [testing](docs/conventions/testing.md)
describe what it runs. Do not write a command into a document before it works.
A command that does not exist yet, such as `cargo xtask docs check` (planned)
or `cargo xtask docs index` (planned), carries the marker `(planned)` right
after its code span. The documentation check rejects any other mention
of a command that `cargo xtask` does not provide, a mention outside code, and
the marker once the command exists.

## Source and documentation

Use English for documentation, comments, diagnostic text and commit messages.
Feature documents and tests follow the
[documentation](docs/conventions/documentation.md) and
[testing](docs/conventions/testing.md) conventions. Document current
behaviour, interfaces, invariants, limitations and the commands needed to use
or test the software. Keep task tracking, dated work logs, internal
deliberations and implementation chronology out of technical documentation.

Planning identifiers, proposal records with their versions and reviews,
decision records, historical acceptance records and cross-repository
coordination belong in the project's coordination records outside this
repository. No document or code comment here uses
milestone, task, proposal or decision numbers, or capability and interface
codes. Requirement IDs such as `IPC-R01` label requirements within a
component and are not planning identifiers.

Explain the CPU state, address validity, alignment, ownership and exclusion
requirements of unsafe operations. Keep QEMU device constants within QEMU
board support. Application-facing interfaces must not expose internal Rust
layouts or unmanaged pointers.

Inspect the working tree before editing and preserve unrelated changes. Use a
topic branch for changes. Do not modify global Git configuration.

## Dependencies

The host tools (the repository tasks in `xtask/` and the host tooling crate
in `tools/`) do not hand-write general functionality that a mature crate
provides, such as hashes, JSON, compression and regular expressions. They
take it from the crate, pinned to an exact version (`version = "=x.y.z"`),
with only the features they use and under a license that permits its use in
an MIT-licensed project, such as MIT or Apache-2.0. Their tests cover how
krepi uses the crate, not the crate itself.
[Testing](docs/conventions/testing.md#dependencies) lists each dependency
with its purpose.

This rule covers the host tools only. Crates of the kernel workspace use no
external crate at all, whether from a registry, a Git repository or a path
outside `kernel/`: proof extraction and the image take their input from the
kernel workspace's own tracked files, and code from elsewhere would run in
EL1 without a specification or a proof. What the kernel needs, such as a
hash, is written inside the kernel workspace and follows the
[provable Rust subset](docs/conventions/provable-subset.md).

## One image

Each supported board has one system image that serves every product function.
A change must not introduce compile-time profiles that exclude each other,
such as an SMP image without a device driver that another image has. When two
functions cannot yet run together, add a narrow slice of both to the same
image. The default image contains no diagnostic operations or fault probes;
diagnostic operation numbers are separate from production ones, and an ELF
symbol check of the release image confirms that the diagnostics are absent
(planned).

## Formal verification

Develop kernel changes from independent requirements and explicit state,
ownership, error, frame, progress and environment contracts, written in the
component documents below [subject domains](docs/domains/README.md).
Executable specifications, proofs, production-entry mappings and regression
tools belong here; proposals and review policy are kept in the coordination
records. Lean 4 +
Charon/Aeneas is the implementation-refinement toolchain. Follow
[formal verification](docs/formal-verification.md). `cargo xtask formal check`
holds every production function against the proof targets and the open
obligations. The formal step of `cargo xtask check` runs it, so CI runs it on
every pull request; run it alone to reproduce a failure of that step.

Code of the modules that the
[provable Rust subset](docs/conventions/provable-subset.md) lists follows it
from the first change of the module: it avoids the constructs that the
pinned extraction tools reject, leave unproved or fail on in Lean, and it
follows the provable design rules. A helper proof does not close a feature,
and metadata inspection or a successful fixture test is not a proof.

Review specification and theorem changes for weakened requirements, smaller
input domains, missing calls and new trusted assumptions. Classify a failed
proof before changing code: a production defect needs a minimal fix toward the
intended behaviour, a Rust regression test and the affected proofs; a tool
defect needs a qualified tool repair, except that a construct that the
[provable Rust subset](docs/conventions/provable-subset.md) covers is
rewritten into its alternative and any other rejection is handled as that
convention states. Do not edit generated definitions, introduce unproved
wrappers or weaken contracts to hide failures.

The six checks of the proof gate are required checks of `main`
([CI job](docs/formal-verification.md#ci-job)): a change merges only when
they pass on its head, and a change that affects the gate needs the label
`full-check` added on that head after its other events. The gate passes
over a failure of a target only while a waiver committed in
`verification/waivers.json` holds for it
([waivers](docs/formal-verification.md#waivers)); no waiver covers the
guard, the qualification, the units `base` and `base/lane/<name>` with
their replays by `leanchecker`, the unit `premises`, or a unit
`comparator/lane/<name>`. A red gate is never merged over.

## Porting from the prototype tree

The prototype tree is a frozen earlier implementation of this system. It is
not public, is read-only and is the source for porting. Take one module at a time, carry its
tests over, and add a porting record in the same change; see
[porting](docs/conventions/porting.md). Results obtained with the prototype,
including proofs, QEMU runs and board runs, are not evidence for krepi.

## Evidence

Only receipts that CI or the hardware-in-the-loop (HIL) bench produced, and
that are stored where they can be retrieved, are acceptance evidence. A local
run helps development; it does not accept a change. The known-failures
ledger, `known-failures.json`, is written by `cargo xtask known-failures` from
the receipt of a check, never edited by hand
([known failures](docs/conventions/testing.md#known-failures)).

Every Pi 5 receipt names the firmware, EEPROM and BL31 versions and the bench
configuration from a row of the
[firmware and lab registry](hil/registry.toml). A change of the firmware,
the bench tool or the bench makes the affected receipts stale until they
are obtained again.

Tests do not depend on CPU speed, the wall clock or a fixed QEMU instruction
count; time slices, spin limits and timeouts are platform parameters. Host
tests, QEMU execution and board tests cover different environments, and each
is reported separately.

Tests and tools are written in Rust. Python tooling from the prototype is not
ported.

## Commit format

Use Conventional Commits with an English subject of at most 72 characters:

```text
<type>[(scope)][!]: <description>
```

Types: `feat`, `fix`, `docs`, `style`, `refactor`, `perf`, `test`, `build`,
`ci`, `chore` and `revert`. A scope uses lowercase letters, digits, dots,
underscores, slashes or hyphens. Explain relevant behaviour and testing in the
body when useful, after a blank line: Git reads the whole first paragraph as
the subject.

```text
feat(boot): enter EL1 on QEMU virt and echo the serial console
test(fdt): cover the Pi 5 memory banks and reserved ranges
docs(ipc): state the single-winner rule for reply completion
```

The `.githooks/commit-msg` hook checks the header and the blank line after
it. Enable it with `git config --local core.hooksPath .githooks` and do not
bypass it.

## License

krepi is released under the [MIT License](LICENSE). The copyright holders are
the casξ Authors, listed in [AUTHORS](AUTHORS). Contributions are accepted
under the same license. Creating a tag or a release is a separate authorized
action.
