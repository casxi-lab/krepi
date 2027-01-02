# Testing

Tests and test tooling are written in Rust. The kernel workspace, the
repository tasks in `xtask/` and the host tooling crate in `tools/`, which
holds the test tools, have host tests, and the QEMU boot suite runs the
kernel on QEMU virt; this page states the rules that every test follows,
the faults and loads to test and how performance is measured, and its command
sections are filled in when the commands work.

## Environments

krepi is tested in three environments, which establish different properties
and are reported separately:

| Environment | What it shows | What it does not show |
| --- | --- | --- |
| Host tests | Logic of kernel and service modules, codecs, tools, invariants over generated inputs | EL0 isolation, exceptions, MMU, caches, interrupts, real concurrency |
| QEMU virt / Cortex-A76 | Boot, exceptions, real EL0 execution, IPC and services on a generic ARM64 machine with one, two or four vCPUs | Pi 5 addresses, firmware, devices and timing; hardware races |
| Raspberry Pi 5 through the HIL bench | Board boot, devices, firmware interaction, four real CPUs | Anything about QEMU or about another firmware version |

A passing simulation is not a board result, and a fixed-instruction-count
QEMU run is a functional reproduction, not evidence about races or timing.
Races are tested with multi-threaded TCG and then on the board. While the
obligations about concurrency are open, a check on the host (planned) also
runs the shared structures that are designed for several CPUs through a
bounded set of interleavings. It supplements the tests and is not a proof.

## Entry points

`cargo xtask check` runs the required host checks from the repository root
as the steps listed below, in lanes of two segments. The first segment is the
lint lane, which runs `toolchain`, `manifests`, `fmt` and `clippy` one after
another. Once it has passed, the second segment starts its three lanes at
once, and each runs its steps one after another: the debug lane runs `test`,
`docs`, `lean`, `subset`, `abi` and `workflows`, the release lane runs
`test-release`, and the formal lane runs `formal`.
`cargo xtask check --sequential` runs every step in one lane instead, in
the order of the list, and stops at the first failure.

The steps `fmt`, `clippy`, `test` and `test-release` run commands, and so
does `formal`, which `xtask` implements and which runs its commands as those
steps do, except the removals of its containers, which run in the process
group of the check and write to no log. Each of their commands runs in a
process group of its own, with no input; the check kills the group when the
command has ended or the check stops, before it collects the command, and
then waits up to 60 s for the group to be empty, failing the step if
processes of the group outlive that. A passing command therefore leaves no
process of its group behind either. A command's output and error output go
to the log of its step,
`artifacts/check/<UTC time>Z-<process ID>/<NN>-<step>.log`, where `NN` is the
number of the step in the list, such as `05-test.log`, after a line with the
command; when the step ends, the check prints its log and a line with its
status and seconds in one piece, so the output of two lanes never
interleaves, and the output of such a step appears only when the step ends.
The other steps are checks that `xtask` implements itself. They run inside
the check process and print as they go, and the commands that they start,
such as `git ls-files`, the version queries of `toolchain`, the Cargo
resolutions of `manifests` and `subset` and the builds of the compile-fail
cases, run in the process group of the check and write to no step log.

Once a step fails or ends as a `tool failure`, which `formal` gives when
it cannot run its tools, no further step or command starts, and the
running commands of the command steps and of `formal` are killed with
their groups. The step of a killed command, and a step whose next command
no longer starts, is `cancelled`; a step that had not started is
`not run`. A check that `xtask` implements itself is not stopped: one that
runs when another step fails finishes and keeps its own result, and so do
the commands that it started.

The check ends with a summary table on its standard output: one row per step
in the order of the list, with its segment, lane, status, start and seconds
from the start of the check (`-` for a step that did not run), and a row for
a lane without steps. It then names the step that failed or ended as a tool
failure, with the reason, on its standard error and exits with 1, or prints
`check passed` and exits with 0, also when `--skip-formal` left the formal
step `not run`; a receipt that was asked for and cannot be written makes it
exit with 1.
From before its first step until it prints the summary, SIGINT and SIGTERM,
and SIGHUP unless it is ignored, as under `nohup`, stop the check as a
failure does: it kills the running commands of the command steps with their
groups, prints the summary and `check interrupted by` with the name of the
signal, writes the receipt and exits with 128 plus the number of the signal,
such as 143 for SIGTERM and 130 for SIGINT, whatever the steps did. A signal
that arrives later, while the check prints the summary or writes the
receipt, is ignored. As the commands of the command steps run in groups of
their own, a Ctrl-C in a terminal reaches them only through the check, but
it reaches the commands that the checks of `xtask` start directly, so that
such a check can fail.

`cargo xtask check --slow` also runs the slow tests, described after the
list. `cargo xtask check --skip-formal` records the formal step as
`not run`, with the detail `--skip-formal`, and runs none of it.
`cargo xtask check --lanes <list>` runs only the steps of the lanes of
`<list>`, names of `lint`, `debug`, `release` and `formal` separated by
commas, each at most once, in their segments and order, so that without
`lint` the second segment starts at once. It records the steps of the other
lanes as `not run`, with the detail `--lanes`, the formal step too when
`--skip-formal` is also given; with `formal`, `--skip-formal` keeps its own
detail. The pull request and main lines below run the lanes of the check in
two jobs; a receipt that leaves a lane out is no evidence by itself. The
options `--sequential`, `--slow`, `--skip-formal`, `--lanes <list>` and
`--receipt <path>` can be combined and given in any order, before `check`
as well as after it, as in `cargo xtask --slow check --sequential`.

The steps are:

1. `toolchain`: the installed rustc, Clang, lld and QEMU have the versions
   that `toolchains.toml` pins for the host (`darwin-arm64` or
   `linux-aarch64`), and every host pins the rustc of `rust-toolchain.toml`;
2. `manifests`: every crate is licensed MIT, both workspace root manifests
   build releases with `overflow-checks = true`, the dependency rules of
   the [source layout](../architecture.md#source-layout) hold and the
   contracts list the sources of the core, as far as the following checks
   reach:
   - Cargo resolves the kernel workspace with
     `cargo metadata --locked --offline --all-features`, so a dependency that
     it cannot resolve offline, or a `Cargo.lock` that the manifests no longer
     match, fails the step. In what Cargo reports, the workspace root must be
     `kernel/`; every package must be a member of the kernel workspace, which
     a package from a registry or a Git repository never is; and the
     manifest of every package and the source of every target must lie
     inside `kernel/`. Paths are compared with symbolic links resolved, and
     one that cannot be resolved fails. Every feature of every member is on,
     and every package is a member, so no choice of features adds a package.
   - In the same report, the crates of the kernel workspace keep to the
     dependency edges of the
     [kernel workspace crates](../architecture.md#kernel-workspace-crates).
     Each member whose manifest lies inside `kernel/` is, by its directory,
     the core `kernel/`, the ABI crate `kernel/abi`, the architecture crate
     `kernel/arch` or a board crate directly below `kernel/boards/`; a
     package in any other directory, such as `kernel/tools` or
     `kernel/boards/x/y`, fails. Each dependency that Cargo resolved for a
     member, normal, build or development and for any target, is one that
     the kind of the member allows: the core and the ABI crate have none,
     the architecture crate depends only on the core, and a board crate
     only on the architecture crate and the core. The proof gate checks the
     edges on its export too, but not in the calibration workspace, whose
     member lies outside these four directories.
   - Every `.rs` file below `kernel/src/`, a source of the core, is listed
     in the `paths` block of the `Extractability` section of some
     component's `contract.md`, as the `subset` step reads those blocks,
     unless the inventory of `cargo xtask formal check` reaches it from the
     roots of the kernel targets in the same report only as test code
     ([legacy inventory and admission](../formal-verification.md#legacy-inventory-and-admission));
     a file that no `mod` declaration reaches fails as well.
   - The root manifest `kernel/Cargo.toml` has the shape of the
     [source layout](../architecture.md#source-layout): without `[package]`
     it passes; with it, the package is `krepi-kernel`, the manifest holds
     only the tables and keys that the layout allows, sets
     `lints.rust.unsafe_code = "forbid"`, and the package has only the
     library and test targets that Cargo reports, so a binary, example,
     benchmark or build script that Cargo finds by itself fails as well;
     its library, parsed with `syn`, has an unconditional `#![no_std]`
     among its crate attributes. The proof gate runs the same check on its
     export.
   - In the tracked manifests, path dependencies of every kind keep to the
     rules. Below `kernel/`, tracked symbolic links stay inside `kernel/`,
     and so does a string literal that starts the argument of `include!(`,
     `include_bytes!(` or `include_str!(`, or follows `#[path =`, on the
     same line; a path written another way, such as on the next line,
     through `concat!` or in `cfg_attr`, is not seen.
   - Every tracked `.cargo/config.toml` or `.cargo/config` at the repository
     root or in a directory below `kernel/`, whatever the case of its name,
     is a regular file of TOML that holds only the table `[alias]` and the
     key `rustflags` of `[target.aarch64-unknown-none-softfloat]`, so a
     profile, `[build]`, another target, the environment, a source
     replacement or a patch fails; and no string in it, split at whitespace,
     has a word that starts with `--extern` or `-L`. A tracked `.cargo`
     entry in those places that is a symbolic link or a submodule fails.
     Cargo reads this configuration when it runs from the repository root,
     as `cargo xtask` does, or from a directory below `kernel/`.
   - These checks catch an external crate added by mistake, not one hidden
     on purpose. The step does not see the environment, such as `RUSTFLAGS`
     or `RUSTC_WRAPPER`, Cargo configuration that is outside the
     repository, untracked or in another directory, or the command line,
     including what an alias runs. Nor does it see other ways to hand rustc
     code from elsewhere: in Cargo configuration, argument files,
     `--sysroot`, a compiler wrapper, an included configuration file or a
     build-script override; in a build script, a library search path it
     prints; and in a procedural macro, files it reads;
3. `fmt` in the kernel workspace, the user-space workspace, `xtask` and the
   host tooling crate `tools`;
4. `clippy` with warnings as errors in the same four workspaces on all of
   their targets for the host, and then on every member of the kernel
   workspace for the bare-metal target `aarch64-unknown-none-softfloat`, on
   its library, binary and example targets, which are the ones that build
   for it; this ends the lint lane;
5. `test`, the first step of the debug lane: the tests of the same four
   workspaces, and with `--slow` then their slow tests, each with
   `--no-fail-fast --color never`, judged against the
   [known-failures ledger](#known-failures);
6. `test-release`, the release lane: the tests of the kernel and user-space
   workspaces, from which the kernel and user-space images are to be built,
   in the release profile, which keeps `overflow-checks = true`, judged in
   the same way;
7. `docs`: relative links and anchors in Markdown, the `cargo xtask`
   commands that documents mention, and that each feature document has readable
   metadata and no two list the same operation in `operations`;
8. `lean`: the source rules of the tracked `.lean` files below
   `verification/`, each a UTF-8 regular file, with the items of the
   `tcb.json` of its Lake project, which must be readable:
   `verification/tcb.json`, or that of the
   [calibration target](../formal-verification.md#calibration-target) for
   a file of its project. Each file lies below `Krepi/` of its project or
   below `verification/externals/` and is a module file;
   outside comments and strings, but for the `{}` parts of strings,
   `native_decide`, `bv_decide` and the name `native`, an option of
   `decide`, but for a constructor or a field that is read, appear only in
   a file that a `native-decision` item names, and `axiom` only below
   `verification/externals/`; no literal or comment stands where Lean could
   read another token; no word appears, in a comment or a string either, that
   is listed as running code while Lean builds a file, and only a proof
   declares a macro or a notation ([source
   rules](../formal-verification.md#source-rules)); no file of the statement
   side imports the root module `Krepi` or a module below `Krepi.Proofs`; and
   the `lakefile.toml` of the project has only the listed keys, none of which
   gives Lean options, arguments or plugins;
9. `subset`: the [mechanical checks](provable-subset.md#mechanical-checks)
   of the provable Rust subset. The files that the `paths` blocks of the
   contracts list, apart from test code, hold no `static mut`, no
   interior-mutability type, no `cfg` attribute outside the allowlist and
   no macro that holds one of their names or `static`; the roots of the
   test code come from `cargo metadata`, which the step runs only when a
   contract lists a file. When there are compile-fail cases below
   `kernel/`, the unchanged kernel workspace builds and each case fails its
   build with its error code; `cargo check` runs each build in a copy of
   the tracked kernel workspace below `artifacts/subset/` that the step
   removes. Its unit tests run in the `test` step, on trees of files in
   memory and, for the compile-fail cases and the step itself, on a
   workspace and a Git repository of their own that they build below the
   build directory of `xtask`;
10. `abi`: the places that repeat a part of the
    [system call ABI](../architecture.md#system-calls-and-the-abi) agree
    with its source. The inventory, `kernel/abi/inventory.toml`, is that of
    the function `syscall`, of the statuses, the status of each error and of
    each outcome of an operation that waits, the classes, what is fixed in a new
    process and the public constants of arguments and results in the core, of the
    version, the numbers, the statuses, the classes, what is fixed in a new
    process and the same constants of `krepi-abi`,
    and of the version in the test images and in the EL0 test harness; the
    core is that of the other constants of `krepi-abi`; and the test images
    are that of sixteen diagnostic numbers of the harness. The inventory by
    itself defines each thing once, gives every error a status and every outcome
    of its rows one, has at most
    40 operations, numbered from `0x0001` to `0x7FFF`, each since a version
    that the ABI has, and keeps those of the list `PUBLISHED` in
    `xtask/src/abi.rs`, to which the change that publishes an operation adds
    a row, and the unused values of the list `RESERVED` there. The step
    writes the tokens that each place must have, in the order of its source
    but for the errors, and reports the first that differs. So it also fails
    on a form that it does not know, and a change of the form or the order
    of these places changes `xtask/src/abi.rs` too. The step finds slips,
    not a change that is made to pass it: it reads names, and not what a
    `use`, an alias, a macro or a `cfg` makes of them, nor which file a
    module takes, and it does not read `accept` or the code that uses a
    constant. It misses a right of the core in another file than
    `kernel/src/capabilities.rs`, and one there that is outside
    `impl Rights` and whose type is not written `Rights`. The host tests of
    the module `dispatch` run `syscall`, `Status::code` and the status of
    every error. The results, the rights and the errors of an operation and
    the mark `internal` of an error are compared with no code: they are left
    to review;
11. `workflows`: every `.yml` or `.yaml` file below `.github/workflows/` is
    YAML without anchors, aliases, merge keys, repeated keys or characters
    that YAML parsers read differently, and never mentions
    `pull_request_target`, not even in a comment or through an escape; every
    job sets its own `permissions`; and in a workflow that runs on
    `pull_request`, no job requests write access and nothing outside `on`
    references `secrets`; and no job or step has `continue-on-error`, though
    a script with `|| true` or a step of a local action that hides a failure
    is not seen. Besides these rules of `xtask/src/workflows.rs`,
    which is written to be copied unchanged into another repository, the
    step checks with `xtask/src/formal/toolchain.rs` that a workflow that
    runs on `pull_request` names the proof-tool image of
    `verification/image-pin.json` by its pinned digest, and that every such
    workflow mentions the image's repository only in that form
    ([image pin](../formal-verification.md#image-pin)). In a workflow that
    runs on `pull_request`, or whose triggers cannot be read, it also
    rejects a step that uses `actions/cache` or `actions/cache/save` at any
    pin, both of which save a cache, and any mention of them with a pin in
    the text, comments included, in any letter case; a job of a pull request
    restores a cache with `actions/cache/restore`. As it does not read the
    steps of a reusable workflow or of a local action, it rejects there a
    job that calls a workflow and a step that uses a local action. It does
    not read other actions that can save a cache as a side effect, such as
    the setup actions of language toolchains with a cache input, which the
    workflows of pull requests do not use;
12. `formal`, the formal lane: `cargo xtask formal check` on the host,
    whose failure ends the step, and then, in containers of the proof-tool
    image that `verification/image-pin.json` pins, with the flags of the
    gate, as the owner of the repository root, which they mount at its
    path: Lake's version, the replay of the fixture of the test vectors by
    the test executable of xtask, which Cargo builds on the host, the host
    tests of the kernel and user-space workspaces, run on the host with
    `--no-fail-fast --color never` and `KREPI_VECTOR_RESULTS` set to an emptied
    `artifacts/formal/vectors` and judged against the
    [known-failures ledger](#known-failures),
    and `cargo xtask formal vectors`
    ([vectors in CI](../formal-verification.md#vectors-in-ci)). The image
    runs executables that the host built, so the step needs a
    `linux-aarch64` host with Docker and the pinned image: on another host,
    when Docker cannot be run, when the query of Lake's version fails, and
    when `docker run` exits with 125 to 127, as it does without the image
    or the command, the step ends as a `tool failure`. Each container is
    named `krepi-check-<process ID>-<part>` and removed before and after it
    runs, also when the check stops, which kills only the Docker client.
    The JSON messages of the build go to `<NN>-formal.json` beside the log
    of the step. Its facts are the image, Lake's version, the test
    executable, the seconds of the host tests, the count of the host tests
    and their failed and stale tests, and the counts of the comparison.
    `--skip-formal` runs none of the step, `cargo xtask formal check`
    included; no workflow passes it, and each
    job of CI that runs the formal step requires it to have passed in its
    receipt.

The checks that `xtask` implements itself read only files that Git tracks,
so a fresh clone and a working copy with build output give the same result;
Cargo, in the command steps and in the resolutions of `manifests` and
`subset`, reads the working copy, and in the builds of the compile-fail
cases a copy of its tracked files. The check does not run the proof gate,
`cargo xtask formal run`, which needs the pinned tools; CI runs the gate as
its parts and their merge in the jobs of `.github/workflows/formal.yml`,
described below. Nor does it run `cargo xtask formal guard` and
`cargo xtask formal impact`, which the jobs `formal guard` and
`formal fast` of that workflow run on a pull request.
The `fmt` step formats every module, and the `clippy` step lints the
kernel workspace for the bare-metal target `aarch64-unknown-none-softfloat`
as well as for the host, so it also lints the modules that are compiled only
for that target. The `test` and `test-release` steps build the kernel
workspace for the host only and do not test those modules; only
`cargo xtask qemu-boot` and `cargo xtask image`, which a test of the
`xtask` binary in the `test` step runs, build them into the images, and
only the QEMU suites run those.

A slow test is a Cargo test marked `#[ignore = "slow"]` whose function name
starts with `slow_`. `cargo xtask check --slow` runs the slow tests in the
`test` step, after the other tests of the four workspaces, with
`cargo test --workspace --locked --no-fail-fast --color never -- --ignored slow_`
in each. libtest then
runs the ignored tests whose path contains `slow_`, so the name of no other
ignored test, of no module and of no Rust file of the workspaces contains
`slow_`; the unit test `check::tests::slow_tests_follow_the_naming_rule`
checks this and the marking of the slow tests on every tracked Rust file of
the workspaces. There is no slow test yet. A test that is ignored for
another reason, such as the one that needs the pinned Lean, is no slow test,
and `--slow` does not run it. The release tests are the same with and
without `--slow`.

Unit tests of the check run the commit-message hook, `.githooks/commit-msg`,
with `/bin/sh` in the C locale and in the locale `C.UTF-8`, on messages
written for each of its rules: the Conventional Commits form of the header;
a header of at most 72 characters, which the hook counts in Unicode
characters (code points) of the UTF-8 header, not in bytes, whatever the
shell and the locale; a blank line after the header; the comment lines and
the scissors line of `git commit -v` with everything below it, which the
hook leaves out; and the messages that Git writes for merges, reverts,
fixups and squashes, which pass.

`cargo xtask check --receipt <path>` also writes a JSON receipt of the run to
`<path>`, whether the check passes, fails or is interrupted. Its `format` is
3. It records the mode, `parallel` or `sequential`, and whether the run
included the slow tests; the commit and whether the working tree was clean
before and after the run; the result, `passed`, `failed` or `interrupted`,
which a stop signal sets whatever the steps did, with the number of that
signal or `null`; each lane with its segment and the names of its steps, a
lane without steps with none; as `selected_lanes`, the lanes of `--lanes`,
or every lane without it; each step with its lane and status
(`passed`, `failed`, `tool failure`, `cancelled` or `not run`), the
milliseconds from the start of the check to its start, `null` for a step
that did not run, its duration, the reason of a failed, cancelled or
tool-failure step, or the option, `--skip-formal` or `--lanes`, that left
it `not run`, and the facts that it observed, such as the version output
of the tools that the toolchain step found, or for a step that runs
libtest the count of its tests and its failed tests; the runner
image (`ImageOS`, `ImageVersion`) and the GitHub Actions run
(`GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`, `GITHUB_EVENT_NAME`, `GITHUB_REF`,
`GITHUB_SHA`). A value the environment does not provide is `null`.

CI runs in lines, each a workflow of `.github/workflows/` on GitHub-hosted
`ubuntu-24.04-arm` runners:

- The pull request line, `check.yml` on the head commit of every pull
  request to `main`, and the main line, the same workflow on every push to
  `main`. Its job `cargo xtask check` installs `clang-18` and
  `qemu-system-arm` from the Ubuntu archive and the toolchain of
  `rust-toolchain.toml` with rustup, with its bare-metal target, runs the
  check with `--lanes lint,debug,release` and uploads the receipt as the
  artifact `check-receipt-<commit>-<attempt>`. Whatever the check gave,
  the job also writes the known-failures ledger of its receipt and uploads
  it as `known-failures-<commit>-<attempt>`. The job `formal step`
  installs the toolchain in the same way, pulls the proof-tool image that
  `verification/image-pin.json` pins, runs the check with `--lanes formal`,
  requires the formal step of the receipt to have passed, as
  `--skip-formal` would leave it `not run`, uploads the receipt and the
  ledger as `check-receipt-formal-<commit>-<attempt>` and
  `known-failures-formal-<commit>-<attempt>`, and last replays the corpus
  of the differential random tests of `objects` with
  `cargo xtask formal drt --image --replay verification/drt/objects/corpus.txt`
  ([DRT in CI](../formal-verification.md#drt-in-ci)). The job `qemu boot suite`
  installs `qemu-system-arm` and the toolchain in the same way, runs
  `cargo xtask qemu-boot --output-dir artifacts/qemu-boot`, described
  below, and uploads that directory as the artifact
  `qemu-boot-<commit>-<attempt>`, also when the suite fails. The job `image`
  runs `cargo xtask image`, uploads the images as
  `images-<commit>-<attempt>` and gives the SHA-256 of each in one output,
  `digests`, a JSON list of `<name>=<SHA-256>` from the record; the job
  `suite` downloads them and runs `cargo xtask suite --images` with an
  `--expect` for each, with `--base` and the base commit of the pull request
  on a pull request, so that a pull request runs the smoke cases and the
  suites that it selects and `main` every suite, both without the slow
  cases, and uploads its report as `suite-<commit>-<attempt>`. The job
  `check summary` runs after the other five whatever their outcome and
  succeeds only if each of them did. A push to a pull request cancels the
  run of its earlier head; runs on `main` are not cancelled.
- The full line, `full.yml`, runs only when the label `full-check` is added
  to a pull request to `main`, on its head, and never on a push to it: its
  first job fails unless the head contains the `main` of that moment, and
  then `cargo xtask check --slow`, with the pull of the image and the
  requirement on the formal step of the pull request line, the images and
  `cargo xtask suite --slow` run. The same label runs the proof gate of the
  workflow `formal` when the change of the pull request affects it; that
  workflow also runs the gate on a manual run of `main` and every Tuesday
  at 12:37 UTC
  ([CI job](../formal-verification.md#ci-job)).
- The nightly line, `nightly.yml`, every day at 10:43 UTC and on a manual
  run, on `main` only: `cargo xtask check --slow`, with the same pull and
  requirement, the images, `cargo xtask suite --slow`, and 10,500
  sequences of the differential random tests of `objects` from a seed of
  the run number, with their receipt
  ([DRT in CI](../formal-verification.md#drt-in-ci)).
- The weekly line, `weekly.yml`, on Sundays at 11:29 UTC and on a manual
  run, on `main` only: the images and `cargo xtask suite`.

Every job of these lines has a `timeout-minutes`. In the jobs that run
`cargo xtask check`, `cargo xtask image` or `cargo xtask suite`, that
command also ends at a deadline that `timeout` sets one or two minutes
before the limit of its job, counting for a check after a pull of the image
the 3-minute limit of that pull, so that the uploads still run when the
command takes too long: the check has 15 minutes of the 17 of the job
`cargo xtask check` and 12 of the 17 of the job `formal step` on the pull
request and main lines and 38 of 43 on the full and nightly lines. The
differential random tests have one as well, 1 minute of the 2
of their step in `formal step` and 38 minutes of the 43 of the nightly job.
`cargo xtask qemu-boot` has such a deadline too, 12 minutes of the 14 of its
job. The step starts the command as the last command of its
script with `exec bash .github/scripts/deadline.sh`, so that this script is
the process of the step and receives the signals with which the runner stops
a step: SIGINT when the run is cancelled, SIGTERM some seconds later and
then SIGKILL. `timeout` runs the command in a process group of its own,
which those signals do not reach, so the script passes SIGINT and SIGTERM on
to `timeout`, which passes them on to the command, and does not end before
the command has: a check that a newer push to its pull request cancels
writes its receipt with the result `interrupted`, and the upload after it
finds the receipt. The script exits with the status of the command, and with
124 when the deadline stopped it, also when `timeout` had to kill it then;
with `--status FILE`, it also writes that status into `FILE` once the
command has ended, as the toolchain canary needs for its verdict.
Along the longest chain of jobs that need each other the limits add up to 20
minutes on the pull request line and to 46 minutes on the full line, within
the 20 and 60 minutes that those lines allow. After each completed run of
another workflow of the directory, the workflow `run record`
(`run-record.yml`) writes its record with `cargo xtask run-record`,
described below, adds the summary to the run's summary page and uploads the
record as `run-record-<run>-<attempt>`, kept 90 days for a run on `main`
that a pull request did not trigger and 30 days for the others; it runs the
code of the default branch with read permissions only, and a manual run of
it on `main` records the run whose ID it takes. Unit tests of the check read
the committed workflows and hold them to these limits, to the label of the
full line as its only trigger, to `--slow` in the full and nightly lines
only, to the one job named `cargo xtask check` and the summary of the pull
request line, to the QEMU boot suite in a job of its own with a limit of 14
minutes, which the summary waits for, to the formal step in the job
`formal step` with a limit of 17 minutes, which the summary waits for too,
to each lane of the check in exactly one job of that line and to no pull of
the image in its other jobs, to the formal lane alone in `formal step` and
every lane in the other checks that run the formal step, to the pull of
the pinned image within 3
minutes before the check and the requirement on its formal step after it
in each job that runs the formal step, the job of the workflow `cache`
included, to the differential random tests as the last step of
`formal step`, replaying the corpus after that requirement with only steps
that always run between them and without a condition, and in the nightly
job `drt` after the pull, from the seed of the run number, with the
requirement on their receipt next, both without a condition, and its
upload, in no other job and under a deadline one or two minutes before the
limit of 2 minutes of their step or of 43 of the job, counting the pull, to no mention of
`--skip-formal` in any workflow, in any letter case and comments included,
to the flags of the containers of the formal step, which are the
`GATE_FLAGS` of the formal workflows, to the list of workflows that the
record workflow follows, to a retention by the rule below for every upload
step of every workflow, against a table of those steps, to downloads that
take the name of their artifact from an output of the job that uploaded it,
so that a rerun of the downloading job alone still finds the artifact, to
uploads of receipts, summaries, records of the run and the logs packed into
`logs.tar.gz` in the jobs of the gate of the two formal workflows, to a
download of the parts of their run by the pattern of their names in their
merge jobs, to the steps of those of `formal` in the lane, shard, merge and
mutants jobs of the calibration, and to main commands that run under that script as the last
command of their step, at a deadline that with the limit of the pull before
the check ends one or two minutes before the limit of their job. Other unit
tests hold the workflow `formal` to its six checks of the gate, jobs of
that workflow alone, named as written and without a matrix, which run
unless the run is cancelled and are skipped only on `main`, whose first
steps, which the tests run with bash for each event and decision, fail on
an event or a ref that they do not judge and, with a stand-in of `gh`, on a
re-run of a run of a pull request that is not the newest of its head, with
read access to the workflow runs, whose guard takes the labels of the pull
request from a stand-in of `gh` and everything else from the event, and
fails on another head, a failed request and labels that do not agree with
the event, and whose verdicts judge the
record by its schema, run, commit, trigger and conclusion or hard gate;
to its events, the gate on the
label `full-check` for a change that affects it and on a manual or weekly
run of `main`, with one concurrency group for each pull request; to a
condition that starts with `!cancelled()` for each of its jobs that needs
another; to the trigger that each event gives the parts; to the jobs of
the affected planned targets alone, whose decision step they run with jq;
and to the review of the receipt on a push to `main`. They also hold the
formal workflows to the comparator of each lane after its base run in a
container of its own, with its probe, its mounts and its settings, running
a copy of xtask made before the base run and mounted read-only, in
`formal` and in
the calibration, whose check of the two challenges that the comparator
must reject they run with jq on receipts and logs of their own; to a
notice of its limit in every job whose limit is an expression; to main
commands that run under `deadline.sh` at a deadline at least two minutes
before the limit of their step, the builds of the image in the canary and
the two image workflows included, and to every command of their steps under
that script at a deadline that with its kill-after ends before that limit,
whose failure no pipe to `tee` hides;
to workflow commands that are off in every step of those three workflows
that prints text of Aeneas, Charon, the image or the registry, which one
test runs with a stand-in of `git` that prints a workflow command, and to
one annotation of the verdict of the canary, whatever its detail; to the
retries of a failed push of the image, with stand-ins of `docker` and
`sleep`; and to the scripts of the measurement
steps, which run with the flags of the runner's shell. One more holds the
sentence of [CI job](../formal-verification.md#ci-job) that names the
required checks of `main` to the check and the summary of the pull request
line and the six checks of the gate. A test runs its
scripts with jq only where jq is on the path, as on the runners. Where GNU
`env` and GNU `timeout` are on the path, as on the runners, a unit test also
sends SIGINT to the script and requires that it ends only after its command
has, with the status of the command, and another that `--status` writes
that status.

Every upload step of every workflow of the directory sets `retention-days`,
which the repository setting of 90 days bounds. A job that runs on `main`
and elsewhere writes `${{ github.ref == 'refs/heads/main' && 90 || 30 }}`:
90 days for a run on `main` and 30 for the others, as in the lines and the
formal workflow. A job that runs on `main` only, such as the formal canary
and the publication of the proof-tool image, may write 90; a workflow that
runs on pull requests only, such as the build of that image, may write 30;
and the record workflow keeps a record as long as the run that it records.
The artifacts hold receipts, records, summaries and logs, which the zip of
the artifact compresses, and the images that the QEMU suites boot, with
the Raspberry Pi 5 default image and test builds and their ELFs. The
jobs of the gate of the two formal workflows pack the logs of a run into
`logs.tar.gz` and upload none uncompressed; the measurement jobs of the
workflow `formal measure` and the jobs of the parts of the formal canary
upload theirs as they are.

The lines use two caches, which only the workflow `cache` (`cache.yml`)
saves, from `main`. The cargo cache holds `~/.cargo/registry/index/`,
`~/.cargo/registry/cache/`, `xtask/target/` and `tools/target/` under the
key `cargo-<runner system>-<runner architecture>-<digest>` of
`rust-toolchain.toml` and the `Cargo.lock` of the four workspaces. The tools
cache holds the `.deb` packages of `clang-18`, `qemu-system-arm` and their
dependencies, which apt keeps in `~/.cache/krepi-ci/apt/`, and the Rust
toolchain of `rust-toolchain.toml` below `~/.rustup/`, under the key
`tools-<runner system>-<runner architecture>-<digest>` of
`rust-toolchain.toml` and `toolchains.toml`. apt, which runs as root, also
leaves a lock file and a directory `partial/` there that the runner user
cannot read, so each step that installs with apt then removes both and gives
the directory to the runner user: `du` and the save read the packages alone.
An entry is used only under its exact key. The line workflows set
`cache-mode: read`, restore both caches with `actions/cache/restore` in each
job that builds or installs, and save none. A restored cache is not trusted
for its versions: apt installs a cached package only when its digest matches
the index of the archive, and the `toolchain` step of the check still
compares the versions with `toolchains.toml`. The job `cargo xtask check` of
the pull request and main lines reports the size of each path of the two
caches in its summary and marks a size for which `du` failed, as the measure
of the workflow `cache` would.

The workflow `cache` runs on a push to `main` that changes it,
`rust-toolchain.toml`, `toolchains.toml` or the `Cargo.lock` of one of the
four workspaces, and on Mondays at 08:47 UTC, which brings back an entry
that GitHub removed after seven days without use. Its job `cache build`
looks up each entry; for a missing one it installs Clang, QEMU and the Rust
toolchain as the lines do, and for a missing cargo entry pulls the pinned
proof-tool image, runs `cargo xtask check`, which builds what the lines
build, and requires its formal step to have passed, as the lines do; it
measures the paths with `du` and saves the entry with
`actions/cache/save` when it is at most 2 GB for the cargo cache and 1 GB
for the tools cache, both decimal, and otherwise reports it over its limit
and saves nothing. The limits leave room above the sizes that the check job
measured when they were set, 0.68 GB and 0.65 GB, and above the 0.17 GB
that the `llvm-tools` component adds to the tools cache. Its job `cache prune`, the only job with `actions: write`,
runs no code of the repository and lives in a workflow that does not run on
pull requests: once the current entry of a kind is on `main` within its
limit, it deletes the older entries of that kind. The caches then hold at
most 3 GB, and at most 6 GB between a save and the deletion, within the
10 GB that GitHub keeps for a repository. A unit test holds the workflows to
these keys, paths, triggers, permissions and limits.

The workflow `release` (`release.yml`) drafts a release of the check
receipts and the images of one successful run of the workflow `check` on a
push to `main`, with their SHA-256 digests, and never publishes one. It runs
only by hand, on `main`, with the ID of that run, best a run of the commit
at the head of `main`: GitHub refuses the workflow token a release whose
commit has workflow files that differ from those of the default branch.
Its job `release assets`,
with read permissions only, reads the run through the API, finds its three
artifacts, `images-<commit>-<attempt>`, `check-receipt-<commit>-<attempt>`
and `check-receipt-formal-<commit>-<attempt>`, exactly one of each,
downloads them with `actions/download-artifact`, which checks the digest of
each artifact, runs
`cargo xtask release-assets`, described below, and uploads the assets as
`release-assets-<run>-<attempt>`. Its job `draft release`, the only job
with a write permission, `contents: write`, runs no code of the repository.
On the files of that artifact it checks `SHA256SUMS` with
`sha256sum --check`, requires that the tag `check-<commit>` does not exist,
creates the release as a draft and as a prerelease that is not the latest,
and requires that the tag still does not exist; a tag that exists fails the
run and is left as it is. It then uploads the assets to the draft and
requires that their names, sizes and digests, as GitHub reads them back, are
those of the files. GitHub lists a draft only to people with push access;
the workflow does not rely on it creating no tag for a draft but checks
that. Publishing a draft, which creates its tag, is a separate step that a
person takes. A unit test holds the workflow to its trigger, its condition
on `main`, its permissions, the draft and the checks of the tag around it.

The workflow `usage` (`usage.yml`) writes the usage summary of the CI of a
month for krepi and the public repositories kosmo and kalyx. It runs on the
second day of each month at 06:19 UTC for the month before, and on a manual
run of `main` for the month of its input, as `YYYY-MM`, the current month
ending at the time of the run, or, with no input, for the month before. Its
one job has read permissions only and uses no other credential: with the
workflow token it reads, for each repository, the runs created in the month,
one query for each day, among them the runs of dynamic workflows such as
code scanning, the jobs of every attempt of each run, the artifacts that
have not expired and the cache usage, and with an anonymous pull token of
the container registry the tags of the package `casxi-lab/krepi-formal` and
the config and layers of their manifests. A request to the API that fails
is tried again three times, after 10, 20 and 40 s; each try writes its
answer to a file first, since `gh` prints the pages read before a failure
and the body of an error answer, so that a try that fails adds nothing to
the data. curl tries a request to the registry again three times, after 1,
2 and 4 s, when it times out or the registry answers with a server error. A
request that still fails names what it reads and fails the run. The job has
120 minutes: the data of a month take one request for each run, at 0.4 to
0.8 s a request, and a busy month has several thousand runs. Text from the
API goes only through files and `jq`, and workflow commands are off while
the data is read.
`cargo xtask usage`, described below, writes the summary, which goes to the
summary page of the run, and the data and the summary are uploaded as
`usage-<month>-<run>-<attempt>`. A unit test holds the workflow to its
schedule and its manual run, its condition on `main`, its limit of 120
minutes, its read permissions, the commands that are off while it reads and
the retries of its requests.

`cargo xtask serial-capture --port <tty>` records what a board sends over a
serial port, such as the UART of a Pi 5 behind a USB serial adapter, without
evaluating its boot; it is a local diagnostic tool, is not part of the
check, and what it records is not evidence. It opens the port read-only,
holds it exclusively with `TIOCEXCL`,
sets raw 115200 8N1 attributes without flow control, sends nothing and
restores the attributes at its end. It receives for `--seconds` (default 30,
greater than 0 and at most 300) or until `--max-bytes` (default 262144, at
most 16777216) have arrived, never reading past that limit, or until the
device ends. It writes three files into the new directory `--output-dir`, by
default `artifacts/hardware-uart/<UTC time>Z-<12 hexadecimal digits>`:
`raw.bin`, the bytes received; `preview.txt`, the first 16 KiB decoded as
UTF-8 with control and other unprintable characters escaped; and
`summary.json`, a receipt with sorted keys. The receipt records the port and
its line settings, the limits, the count and SHA-256 digest of the bytes,
whether the port was held exclusively and its attributes restored, the start
and end times, and the status: `CAPTURED` or `NO_DATA` with the reason
`deadline`, `byte_limit` or `end_of_stream`, `INTERRUPTED`, or `FAIL` with
its `errors`; `boot_acceptance` is always `NOT_EVALUATED`. The command exits
with 0 for `CAPTURED` and `NO_DATA`, 130 for `INTERRUPTED`, 2 for `FAIL`, a
usage error or files that it cannot create or write, and 120 when it cannot
write its own output. From immediately before the port opens, SIGINT,
SIGTERM and SIGHUP end the capture as `INTERRUPTED`, with the port restored
and the receipt written; before that, they end the process by the
dispositions that it started with. `cargo xtask serial-capture --list` prints
the likely USB serial devices below `/dev` without opening them. `clap`
reads the command line: `--help` prints its help with the options and
their defaults on standard output, and a usage error is its error text on
standard error.

`cargo xtask qemu <ELF>` runs an image on QEMU virt and records what the
guest writes to its serial port, without evaluating it; it is a tool and is
not part of the check, whose tests run it on the test image described
below. It starts `qemu-system-aarch64` from the search path, or the
executable that `--qemu` names, with this command line, where `<image>` is
the canonical path of `<ELF>`:

```text
qemu-system-aarch64 -accel tcg,thread=single \
    -machine virt-8.2,secure=off,virtualization=off,gic-version=2 \
    -cpu cortex-a76 -smp 1 -m 128M -nic none -display none \
    -serial stdio -monitor none -kernel <image>
```

`virt-8.2` is a versioned machine type that QEMU 8.2 and its later versions
provide alike; the guest has no EL2, no EL3 and no network card, and its
PL011 is on QEMU's standard streams. The library entry `run_image_on` of
the runner can instead run an image on the same machine with EL2,
`virt-8.2,secure=off,virtualization=on,gic-version=2`, with the command line
otherwise unchanged and a receipt with the same keys, for a test image that
enters at EL2; the QEMU boot suite uses it, and `cargo xtask qemu` has no
option for it. The guest runs on the host clock;
`--clock icount` adds `-icount shift=3,align=off,sleep=off` after the
accelerator, a functional reproduction as described under
[environments](#environments). The run ends when QEMU ends by itself, when
it has run for `--timeout` seconds (default 60, greater than 0 and at most
600), when more than `--max-bytes` bytes of serial output have arrived
(default 262144, at most 16777216), or at SIGINT, SIGTERM or SIGHUP, which
the command catches from immediately before QEMU starts. The command stops a
QEMU that still runs with SIGTERM, and kills it if it has not ended within
the stop grace, then collects the rest of its output. It writes three files
into the new directory `--output-dir`, by default
`artifacts/qemu/<UTC time>Z-<12 hexadecimal digits>`: `transcript.bin`, the
serial output; `qemu-stderr.txt`, QEMU's standard error, which never joins
the serial output; and `summary.json`, the receipt below, with sorted keys.
It prints the exit reason, the count of serial bytes and the path of the
receipt. It exits with 0 for `guest_shutdown`, 1 for `qemu_exit`, `deadline`
and `output_limit`, 130 for `interrupted`, 2 for `error`, for a receipt with
`errors`, for a usage error and for a run that fails before QEMU starts,
such as for a missing image or QEMU or an existing output directory, which
writes no receipt, and 120 when it cannot write its own output. `clap`
reads the command line as for `cargo xtask serial-capture`.

The receipt of `cargo xtask qemu` has these keys:

| Key | Value |
| --- | --- |
| `schema_version` | `1` |
| `exit_reason` | Why the run ended. `guest_shutdown`: QEMU ended by itself with status 0 and reported no signal, as it does when the guest powers the machine off. `qemu_exit`: QEMU ended by itself with another status, by a signal that the command did not send, or with status 0 after it reported such a signal on its standard error as `<program>: terminating on signal <N>`, as it does when SIGINT, SIGTERM or SIGHUP from another process ends it. `deadline`: QEMU still ran at the timeout, and the command stopped it. `output_limit`: more than `max_bytes` bytes of serial output arrived, while QEMU ran or while the command collected the rest of the output, and the command stopped QEMU if it still ran. `interrupted`: SIGINT, SIGTERM or SIGHUP reached the command, which stopped QEMU if it still ran. `error`: QEMU did not start, as it or the interrupt handlers could not be started or installed. `interrupted` takes precedence over `output_limit`, and `output_limit` over the others. The reason follows from what the command did and from QEMU's report of a signal, as QEMU exits with status 0 when one of those signals ends it |
| `errors` | The text of each step that failed, such as the start of QEMU or a write of the transcript; present only when one failed |
| `started_at`, `finished_at` | UTC times in RFC 3339 form with six fraction digits, such as `2026-10-14T07:45:17.000123Z`: immediately before QEMU starts, and once the files are written |
| `elapsed_seconds` | Seconds from immediately before QEMU starts until it has ended or been stopped, on the monotonic clock |
| `timeout_seconds`, `max_bytes`, `clock` | The limits and the time source of the run: `--timeout` as a number, `--max-bytes` and `host` or `icount` |
| `image` | The image as the command read it before QEMU started: `path`, its canonical path, `bytes` and `sha256` |
| `qemu` | `executable`, the canonical path of the QEMU executable; `version`, the first line of its `--version` output; and `command`, the exact arguments of the run, the executable first |
| `process` | How QEMU ended: `exit_code`, the code it exited with, and `signal`, the number of the signal that ended it, of which one is null; both are null when it had not ended within the kill grace. `intentional_shutdown` tells whether the command signalled a QEMU that still ran, and `forced_kill` whether it killed it. `null` when QEMU did not start |
| `transcript` | `file`, `transcript.bin`, with the `bytes` and `sha256` of the file as it is on disk once the run has ended: every byte that the guest wrote to its UART, up to and including the read that passed the limit, which may hold up to 64 KiB more; `null`, with an entry in `errors`, if the file cannot be read |
| `stderr` | `file`, `qemu-stderr.txt`, with its `bytes` and `sha256` in the same way |

The receipt names the image and its digest, the QEMU version and command
line, and the inputs of the run; the command builds no image and records no
toolchain, which whatever builds an image records. The output is not read:
whether a guest booted or passed a check is for the suite that runs it to
decide.

The test image, which the function `test_elf::write` of the host tooling
crate writes to a given path, is an AArch64 executable for QEMU virt that
writes `krepi test image: PL011 output, then PSCI SYSTEM_OFF` and a carriage
return and line feed to the PL011 UART, then powers the machine off with
PSCI `SYSTEM_OFF` through `hvc #0`. Host code writes it: the program is a
fixed list of AArch64 instruction words, and the ELF writer of the `object`
crate lays out the executable around it, with one read and execute segment
for the program and its message at `0x4020_0000`, where it starts, one
read-only segment for the GNU build-id note, and the symbols `_start` and
`message`. It needs no bare-metal target, assembler, compiler or linker,
and the image is the same on every host. The test of the `xtask` binary
runs `cargo xtask qemu` on it with the QEMU of the host, which shows that
the image boots, that its output reaches the transcript and that its
power-off ends the run as `guest_shutdown`.

`cargo xtask image --output-dir <dir>` writes the images that the QEMU
suites boot and the Raspberry Pi 5 default image and test builds into the
new directory
`<dir>`, which must not exist, and then `images.json`, the record of their
digests. Its `format` is 1, and `images` lists each image with its `name`,
its `file` in the directory, its `bytes`, the SHA-256 of the file as
written (`sha256`) and the `commit` that `git rev-parse HEAD` names. The
first image is the test image, named `test-elf`, in the file
`test-elf.elf`; then come the kernel images that `cargo xtask qemu-boot`
boots, the default image `krepi-qemu-virt` and the 26 test images of its
cases, each named by its Cargo target and written to `<target>.elf`. The
command builds them once, after the boot bundles of the test images that
boot a root, with the build command of that suite in `kernel/`, both
described below, passing on the standard error of both builds, and
copies the executable that Cargo's artifact message gives for each target,
so that a later run of that suite in the same checkout finds them built.
Last come the two forms of the Raspberry Pi 5 default image, which the
command builds in `kernel/` with `cargo build --locked --release --target
aarch64-unknown-none-softfloat -p krepi-pi5 --bin krepi-pi5`: `krepi-pi5`,
the flat image that the firmware loads, in `krepi-pi5.img`, which the
`llvm-objcopy` of the `llvm-tools` component of the pinned toolchain writes
from the ELF with `-O binary`, and `krepi-pi5-elf`, the ELF, in
`krepi-pi5.elf`; then those of its test build, which the same command
builds with `--example pi5-test` in place of `--bin krepi-pi5`: `pi5-test`
in `pi5-test.img` and `pi5-test-elf` in `pi5-test.elf`; those of the
test build of the object table, with `--example pi5-object-table`:
`pi5-object-table` in `pi5-object-table.img` and `pi5-object-table-elf` in
`pi5-object-table.elf`; last those of the test build of an interrupt of RP1,
with `--example pi5-rp1`: `pi5-rp1` in `pi5-rp1.img` and `pi5-rp1-elf` in
`pi5-rp1.elf`. The command prints the size and
digest of each image and the path of the record, and exits with 0, or with
2 after a usage error or a failure, such as a build that fails. It is not
part of the check. Its unit tests run in the `test` step above and compare
the record with the file and with the digest of the test image computed
with `shasum -a 256`, on a list of sources without kernel images, and check
that a kernel image whose build fails or cannot start writes no record and
that the sources are the default image and the test images of the QEMU boot
suite in its order.

The QEMU suites are listed in `suites.toml` at the repository root. Each
`[[suite]]` has a `name`, the `image` that it boots, by its name in the
record of `cargo xtask image`, the `paths`, prefixes of repository paths
below `kernel/` or `user/` whose change selects it on a pull request, and its
cases. Each `[[suite.case]]` has a `name`, `smoke`, whether every pull
request runs it, `slow`, whether only the slow runs do, `runs`, the cold
boots of the case from 1 to 10, each in a new QEMU process, and `timeout`,
the limit of one run in seconds from 1 to 600, and optionally an `image`
that it boots in place of its suite's. No case is both smoke and slow, and
names are unique and made of lowercase letters, digits and hyphens. A case
of a kernel image is a case of the QEMU boot suite, with its name, image
and runs and the window of that suite, 13 s, as its `timeout`, and a suite
with such a case lists the cases of the QEMU boot suite in their order and
no other case. The suite `test-elf` boots the test image and lists no
paths; its case `boot` is a smoke case of one run, and `repeat`, a slow
case, makes three. The suite `qemu-boot` boots the default image, lists the
paths `kernel/` and `user/`, whose programs the test images that boot a
root carry, and holds the 27 cases of `cargo xtask qemu-boot`, none of
them smoke or slow, each but `cold-boot-echo` with the image of its case,
and of one run but `cold-boot-echo`, `boot-memory`, `object-table` and
`root-boot`, which make three.

`cargo xtask suite` runs the cases of `suites.toml` on QEMU virt through the
library entry of the QEMU runner, with the command line of
`cargo xtask qemu`, the host clock, the `timeout` of the case and a limit of
4,096 bytes of serial output. It is not part of the check. Which cases run
depends on its options:

- `--base <rev>`: the merge base of `<rev>` and `HEAD`, and the paths that
  `git diff --name-only --no-renames` gives between it and `HEAD`, both
  sides of a rename or a deletion included. Each path selects suites by
  prefix: one below `tools/` or `xtask/`, `rust-toolchain.toml`,
  `toolchains.toml`, a path below `.cargo/`, `suites.toml`, a path below
  `.github/scripts/` or one below `.github/workflows/` that does not start
  with `.github/workflows/formal` selects every suite; one below `kernel/`
  or `user/` selects the suites that
  list a prefix of it; any other path, such as one below `docs/` or
  `verification/`, selects none. The smoke cases run whatever the paths, and
  a selected suite runs its other cases that are not slow.
- Without `--base`, every suite runs its cases that are not slow.
- `--slow` adds the slow cases of the suites that run.

With `--images <dir>`, the images come from `<dir>/images.json`, the record
of `cargo xtask image`, and each image that a case to run boots needs
`--expect <name>=<SHA-256>`: the command computes the SHA-256 of the file,
and a digest that differs from the record's or the expected one, a missing
entry, file or `--expect` ends the command as `ERROR` before any QEMU starts.
Without `--images`, it writes the images that the cases to run boot into
`images/` of its output directory, as `cargo xtask image` does. A run of the
test image passes when its receipt has no `errors`, it ended as
`guest_shutdown`, it booted the image with the expected digest, its receipt
describes its transcript, and the transcript is its line; a case of more
than one run also needs equal exit reasons and identical transcripts. A
case of a kernel image runs as `cargo xtask qemu-boot` runs it, on the
machine of its case and with its input, each run ending at its window, and
is judged by the records of that suite, described below, with the symbols
of its image, for `boot-memory`, `object-table` and
`object-table-too-large` the device tree that QEMU dumps into `<suite>/`,
and for the cases whose root the core dispatches the disassembly
of the return to EL0 of its image, all taken before its runs, so that a failure
there ends the case as `ERROR` without a run. Each run writes the directory
`<suite>/<case>-<n>` of `cargo xtask qemu`. The command writes the report
`summary.json` into the new directory `--output-dir`, by default
`artifacts/suite/<UTC time>Z-<process ID>`: the status `PASS`, `FAIL`,
`ERROR` or `INTERRUPTED`, the start and end times, the commit, the GitHub
Actions run (`GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`, `GITHUB_EVENT_NAME`,
`GITHUB_REF`, `GITHUB_SHA`), the base, merge base and changed paths, the
images with their digests, and each suite with why it runs, the paths that
select it, and the cases that run, each with its image, why it runs, its
runs, their exit reasons and the digests of their receipts and transcripts,
and its checks.
A case that does not run is not listed. The command prints a line for each
suite, run and case, each failed check and the status with the path of the
report, with control characters escaped, and exits with 0 for `PASS`, 1 for
`FAIL`, 2 for `ERROR` and for a usage error, 130 for `INTERRUPTED` and 120
when it cannot write its own output; `--qemu` names the QEMU executable as
for `cargo xtask qemu`. SIGINT, SIGTERM and SIGHUP are caught from
immediately before the first QEMU run starts. Its unit tests run in the
`test` step above: one per row of the mapping and per line of CI, on
manifests written for them and on the committed manifest; the rules of the
cases of a kernel image; the changed paths of a Git repository that they
create; the digest check of the images; the judge over hand-written
receipts and transcripts and weakened forms of them; the command on a fake
QEMU, a shell script that prints a line and exits; and a case of a kernel
image on a fake QEMU that writes its records and runs until the runner
stops it at a shortened window. A test of the `xtask` binary runs
`cargo xtask image`, whose record must hold the 36 images, and then
`cargo xtask suite --base HEAD`, which runs only the smoke case, on the test
image by its digest, and with another digest, with the QEMU of the host, as
the image and suite jobs of CI do.

`cargo xtask run-record --input <run.json> --output <dir>` writes the record
of one run of a workflow from the data of the GitHub API; it is not part of
the check. The input is what the workflow `run record`, described above,
writes with `jq`: `run`, with the `id`, `attempt`, `workflow`, `path`,
`event`, `head_branch`, `head_sha` and `conclusion` of the run, and `jobs`,
each with its `id`, `name`, `conclusion`, `labels`, `runner_group_name`,
`runner_name`, `annotations` (`level`, `title` and `message`) and its
`started_at` and `completed_at`, as seconds since 1970 that `jq` converts
with `fromdateiso8601`, and no other field. `--workflow <file>` gives the
workflow file at the head of the run, from which each job's limit is read:
its `timeout-minutes`, 360 without one, and none when it is an expression.
A job takes the limit of the job of the file whose name is its own, also
followed by the values of a matrix in parentheses. Failing that, a name in
the file that holds expressions `${{ }}`, such as
`leanchecker ${{ matrix.mode }}`, fits a job's name when each expression
stands for some text, possibly empty, between the text around it, also once
the values of a matrix in parentheses are left out; the names that fit give
the limit when they all give the same one. Otherwise the job has no known
limit. A job whose limit in the file is an expression, or that has no
known limit there, takes the minutes of its first annotation of level
`notice` titled `timeout-minutes` whose message is a whole number, which a
job writes with `::notice title=timeout-minutes::<minutes>` for a limit that
it computes; without the workflow file no job has a known limit.
`--own <run.json> --now <seconds>` gives the run of
the record workflow itself. The command creates the new directory `<dir>`
and writes `record.json` and `summary.md` into it. The record, of `format`
2, holds the run with its line: `pull request` or `main` for the workflow
`check` on a pull request or a push, `full`, `nightly` and `weekly` for
those workflows, `none` for the others. Each job has its runner class:
`none` for a job that ran on no runner, to which the API gives no runner
name, or an empty one when it was cancelled before a runner took it;
`self-hosted` by its labels; `larger hosted` for a runner group other than
`GitHub Actions`; and `standard hosted` otherwise. It also has its seconds;
its minutes, the seconds rounded up to whole minutes and 0 for a job that
ran on no runner; its limit, its conclusion, its result and its
annotations. The result is the conclusion, or
`TIMEOUT` for a job that did not succeed and either ran at least as long as
its limit or has the failure annotation
`Process completed with exit code 124.`, which the runner writes when the
main command of a step exits with 124, as `timeout` does when it stops the
command at its deadline; the field `timeout` gives the reason, `limit` or
`deadline`, and is `null` otherwise. The first condition alone was the rule
of format 1, so the new rule finds every `TIMEOUT` that the old one found;
no command that the lines run exits with 124 by itself. The record also
holds the wall clock of the run, from the first start to the last end of the
jobs that ran on a runner, the sum of the minutes, the limit of the line,
1,200 s for the pull request line and 3,600 s for the full line, whether the
run or one of its jobs took more than 80% of it, which the summary states as
a run that "exceeds 80% of its limit", the days for which the record is
kept, 90 for a run on `main` that a pull request did not trigger and 30 for
the others, and with `--own` the record workflow's run until `--now`: its
wall clock and minutes, and each of its jobs with its runner class, seconds
and minutes. The summary, which the workflow adds to the run's summary page,
gives the same in Markdown with the text of the run escaped, and names each
job that was stopped at the deadline of its main command.
`cargo xtask run-record --id <text>` checks the run ID of a manual run of
the record workflow, digits without a leading zero, and prints it. The
command prints only the paths that it writes and exits with 0, or with 2
after a usage error or a failure. Its unit tests run in the `test` step
above, on the input of two runs of the repository read back from the API, on
the records of format 1 of two runs in which a job ran past its limit, which
stay `TIMEOUT` under the new rule, on a grid of jobs on which the new rule
contains the old one, and on runs written for each rule.

`cargo xtask release-assets --run <run.json> --images <dir> --receipt <file>
--formal-receipt <file> --output-dir <dir>` writes the assets of a draft
release; it is not part of
the check. `--run` is the run as the workflow `release` writes it with `jq`,
with the fields of the `run` of the input of `cargo xtask run-record`: it
must be a run of `.github/workflows/check.yml` on a push to `main` that
succeeded, with a commit of 40 lowercase hexadecimal digits. `--images` is
the directory of the artifact of its images: its `images.json` must be a
record of `cargo xtask image` that names that commit for every image and
gives each image a regular file of the directory by a plain name, with the
size and SHA-256 of that file, and the directory holds no other file.
`--receipt` is its check receipt, which must have `format` 3, that commit
and the result `passed`, and `--formal-receipt` the receipt of its job
`formal step`, which must be such a receipt too, with `selected_lanes`
`formal` alone and its formal step `passed`. The command creates the new
directory `<dir>`, copies the images, `images.json` and the receipts, as
`check-receipt.json` and `check-receipt-formal.json`, into it and writes
`SHA256SUMS`: a line `<SHA-256>  <name>` for each of
those files, in the order of their names, as `sha256sum --check` reads it.
It prints the path of each file that it writes and exits with 0, or with 2
after a usage error or a failure. Its unit tests run in the `test` step
above, on a run and files written for each check.

`cargo xtask usage --input <input.json> --output-dir <dir>` writes the usage
summary of a month from the data that the workflow `usage` collects; it is
not part of the check. The input holds the period, from its start up to but
not including its end, in seconds since 1970 and as text, the rate limit of
the API before and after the data was read, the runs of each repository with
the jobs of every attempt, its artifacts and its cache usage, and the tags
of each package with their blobs, and no other field. A run counts once, by
its ID, and only when it was created in the period; a job counts once. The
minutes of a job are its seconds on its runner rounded up to whole minutes,
job by job, as in the run record, which approximates the minutes that
GitHub bills; a job on no runner takes none, and one that has not ended is
listed and takes none. The command sums the minutes by runner class, as the
run record classes runners, for each repository and for all of them, and
lists them by workflow and by runner labels. It sets the bytes of the
artifacts that have not expired and of the blobs of the packages, each blob
counted once, against 50 GB, decimal, and the cache of each repository
against 10 GB, and compares each of five items with its threshold: larger
hosted minutes above 0, self-hosted minutes above 0, standard hosted
minutes above 40,000, the artifacts and the packages above 40 GB, and the
cache of a repository above 8 GB. The summary names each item above its
threshold in neutral words; a threshold never fails the command. It creates
the new directory `<dir>` and writes `usage.json` and `summary.md`, the
same in Markdown with the text of the data escaped, into it, prints only
those paths and exits with 0, or with 2 after a usage error or a failure.
Its unit tests run in the `test` step above, on data written for each rule.

`cargo xtask qemu-boot` is the QEMU boot suite of the kernel: it builds the
QEMU virt default image and the test images, boots them on QEMU virt
through the library entry of the QEMU runner and judges every run; it is
not part of the check, and CI runs it in a job of its own as stated above. It
builds the images with one command, `cargo build --locked --release
--target aarch64-unknown-none-softfloat -p krepi-qemu-virt --bin
krepi-qemu-virt --example el1-brk --example injected-serror --example
el1-fp-trap --example timer-irq --example irq-registers --example
sp-el0-brk --example unexpected-irq --example clean-code-to-pou --example
invalidate-to-poc --example invalidate-tlb-page --example code-publication
--example boot-memory --example kernel-memory --example object-table --example
object-table-too-large --example root-boot --example dispatch --example creation
--example vm --example el0-processes --example asid-reuse --example
context-switch --example context-validate --example budget-schedule --example
process-faults --example process-end
--message-format=json-render-diagnostics` in `kernel/`,
where the `.cargo/config.toml` of the repository root gives the target its
flags, takes each image from Cargo's artifact message and records
`rustc -vV`.
Before that command it builds the boot bundles of the test images that
boot a root, described below, and the command runs with `KREPI_BUNDLES`
naming their directory.
The test images are the examples of `kernel/boards/qemu-virt/examples`:
each links the production code of the default image and adds its own
`kernel_main`, exception dispatch and trigger sequence, and on the host it
is an empty program. The default image and the test images of `boot-memory`,
`kernel-memory`, `object-table`, `object-table-too-large`, `root-boot`,
`dispatch`, `creation`, `vm`, `el0-processes`, `asid-reuse`, `context-switch`,
`context-validate`, `budget-schedule`, `process-faults` and `process-end` run
the boot wiring of memory of the board, which
turns the MMU on with the caches off; the default image, the test images
of the object table and the images
that boot a root then run the boot wiring of the object table. Before the
runs, the `llvm-readobj` of the `llvm-tools` component of the pinned
toolchain reads the notes of the default image with `--notes`; the suite
fails unless it lists the GNU build-id note without a warning, which the
tool gives, still with status 0, for a note section aligned to more than 4
or 8 bytes. The cases run in order, each run in a new QEMU process with
the command line of `cargo xtask qemu` and the host clock, with a window
of 13 s and a limit of 4,096 bytes of serial output, the QEMU virt values
of the suite. No image stops by itself, so each run ends at its window.

The case `cold-boot-echo` runs the default image three times; once the
transcript holds `CASXI_READY` and CR LF, the runner sends the 16 bytes
`casxi-sim-check` and CR. It passes when every run ended at its window with
no errors, on the runner's machine with one Cortex-A76 and without an
instruction count, booted the image of the build and holds exactly the
records of the
[boot contract](../domains/boot-platform/boot/contract.md#records), a
Cortex-A76 identity record, `CASXI_BOOT kernel=krepi board=qemu-virt el=1`
and `CASXI_READY`, followed by the 16 bytes sent, a line feed and nothing
else; and when the three image digests are equal and the three transcripts
identical. The cases `el1-brk`, `injected-serror`, `el1-fp-trap`,
`timer-irq`, `irq-preserves-registers`, `sp-el0-brk` and `unexpected-irq`
run their test image once each, `irq-preserves-registers` the image
`irq-registers` and the others the image of their own name:
`injected-serror` on the machine with EL2, the others on the runner's
machine. Each passes when its run ended at its
window with no errors and no input, on the machine of the case with one
Cortex-A76, without an instruction count, booted the image of the build,
and its transcript holds exactly, each line ending in CR LF, the start
record `CASXI_TEST image=<image>`, for each expected exception an empty line
and the exception record of the contract, and then `CASXI_HALTED`, or one
record `CASXI_CHECK name=<check> failures=0x<16 hexadecimal digits>` for
each self-check of the image in order, each with no failure, and
`CASXI_RESUMED`, or, for `dispatch`, `process-faults` and `process-end`, the
records of the halt of the core, or, for `sp-el0-brk`, whose vectors halt after its
dispatch, its self-check records alone. Each exception record must have
the vector, class and syndrome of the case and a return address at a
symbol of the image's ELF file, among them an absolute symbol that names
an address outside the image, or between two of them. The cases
`clean-code-to-pou`, `invalidate-to-poc`, `invalidate-tlb-page` and
`code-publication` run the test image of their own name once each on the
runner's machine and are judged in the same way, with no exception record:
the transcript holds the start record, the self-check of the image with no
failure and `CASXI_RESUMED`. The case `kernel-memory` runs its test image
once on the runner's machine and is judged in the same way, with the five
faults of its probes and its thirteen self-checks, the last that of the copy
of bytes into a frame by a frame plan: the syndrome of each fault
must hold the exception class, `IL`, `WnR` and the fault status code of the
case, bits 0 to 6 and 25 to 31, whatever the other bits of its ISS, and the
return address of its instruction abort is the absolute symbol
`krepi_test_execute_never`; the link symbols of the ELF file must also put
the start of the image at `0x4020_0000` and its end on a page boundary
below `0x4040_0000`, as the addresses of its probes assume. The case
`boot-memory` runs its test image three times on the runner's machine and
passes when each run holds the start record, the count records
`CASXI_MEMORY tree=<bytes> ram=<n> reserved=<n> boot=<n> managed=<n>
usable=<n>` and `CASXI_TABLES lower=<tables>,<blocks>,<pages>
direct=<tables>,<blocks>,<pages>`, the self-check `stack-depth` with no
failure and `CASXI_RESUMED`, and when the three transcripts are identical.
The counts must be those that the suite computes from the boot memory map
of the fdt contract and the table pool and the direct map of the
page-tables contract, for the runner's RAM, the seven link symbols of the
ELF file and the `totalsize` of the device tree that QEMU builds for the
machine, which the suite has QEMU dump with the machine option `dumpdtb`
before the runs, so that the expectation does not rest on the parse under
test; a dump that fails ends the case as `ERROR`. The case `object-table`
runs its test image three times on the runner's machine and passes when
each run holds the start record, the eight allocation records
`CASXI_ALLOCATION name=<allocation> pages=<n> start=0x<16> end=0x<16>` in
their order, the three self-checks below with no failure and
`CASXI_RESUMED`, and when the three transcripts are identical. The pages
and ranges must be those that the suite computes from the
[objects contract](../domains/objects-capabilities/objects/contract.md#storage-carved-at-boot)
for the default capacity record of the board, one CPU, the runner's RAM,
the edge of the image in its ELF file and the dumped tree: the free pages
are the usable ranges below and above the image, the record must pass
check 5 on them, and each allocation takes, in its order, the first pages
of the lowest free range that holds it. The self-checks of the case
`object-table`, whose image has no process:

- `capability-tables`: the slice holds the 16,384 entries of 64 processes
  with 256 slots each, and `Tables::new` takes it;
- `object-table`: `ObjectTable::new` builds the object table on the slices
  of the five pools and of those entries;
- `stack-depth`: the boot stack held at most 48 KiB, on the path through
  the boot wiring.

The checks run at EL1 and show the tables on the storage that the boot
carves; the case `dispatch` derives, closes and revokes from EL0. What they do
not show is left to the host tests of the
[capabilities](../features/kernel/capabilities.md#verification).

The case `object-table-too-large` runs its test image once and passes when
the run holds the start record, an empty line, `CASXI_PANIC objects:
InsufficientMemory`, its `CASXI_PANIC_LOCATION` and `CASXI_HALTED`, and when
its record, the default record with 65,536 capability slots for each
process, fails check 5 by the same computation. The case `root-boot` runs
its test image three times on the runner's machine; the image boots the
root program `root-boot` of the EL0 test harness from its boot bundle through
the entries `boot_root` and `acknowledge` of the core, as
the [first process](../domains/memory/address-space/contract.md#first-process-and-boot-information)
of the address-space contract states; the dispatch of the core makes the returns
to it. The case passes when each run holds the
start record, the publication record `CASXI_PUBLISH start=0x<16>
pages=<n>` of the code of the root's RX segment, with the address and the
pages of that segment in the boot bundle, which starts at the link symbol
`__boot_bundle_start` of the ELF file and whose directory the suite reads
from it, the record `CASXI_EL0 entry=0x<16> stack=0x<16> asid=<n>`, with
the root entry of that directory, in the range of the root's segments of
the contract, the stack top `0x4000200000` and ASID 1, the self-checks
`root-handles`, that the root derives a capability with every right
of the kind from `0@1` (bit 0) and from `1@1` (bit 1) and creates
an endpoint by the first for the thread of the second (bit 2),
`first-registers`, `boot-information`, `bundle-directory`, `root-segments`
and `virtual-counter` of the root with no failure, the self-check
`stack-depth` of the image with no failure, that the boot stack held at most
48 KiB, and `CASXI_RESUMED`, when
the three transcripts are identical, and when the disassembly of
`__el0_return` of the image, which the `llvm-objdump` of the pinned
toolchain gives before the runs, writes `TTBR0_EL1`, ends in `ERET` and
holds no `TLBI`, no call and no branch out of the routine. The expected
records are written into the suite from the contract and the exception
classes of the Arm Architecture Reference Manual; each record and each
self-check is a check of its own.

The case `dispatch` runs its test image once. The image boots the root program
`dispatch` as `root-boot` does, with the same records before the self-checks of
the root and the same check of `__el0_return`. After
`root-handles` the program makes 54 calls with the numbers
and the statuses of `krepi-abi`: each of seven operations with
an argument, a register or a state that is refused, among them segments that are
writable and executable, outside the window and unaligned, and an `x6` of 1; two
unknown numbers, two other versions and the immediate 1; handles
of closed and of revoked capabilities, of an empty slot and of
slots beyond the table; and `copy`, `derive`, `close`, `yield`
and `revoke` accepted, the last for five derivations from one capability
and for a chain of ten. Bit $n$ of four self-checks is about the call $n$:
`call-status` its `x0`; `call-results` its `x1` to `x5`; `call-entries` that
it entered the kernel once, or three and four times for the two revocations;
and `call-state` that the root can then still derive with every right from `0@1`
and from `1@1`, and that the image finds the `TTBR0_EL1` of the first return.
The bits of `time` are a `sleep` that passed, that it did not end before its
deadline, that the root stopped at the end of its budget and went on, and a call
after that. The program ends with a user fault, `BRK #2`, before which the image
writes `stack-depth`; the run ends with an empty line, `CASXI_DISPATCH_HALT` and
`CASXI_HALTED`.

The case `creation` runs its test image once. The image boots the root program
`creation` as `root-boot` does, with the same records and check of
`__el0_return`, on a capacity record with which the root can have 5 endpoints
and 7 notifications. The self-checks `created`, `denied`, `quota`, `occupied`
and `rounds` are each about an endpoint from bit 0 on and about a notification
from bit 32 on, a bit for each step: a creation; one with a capability without
CREATE, one beyond the limit and one into a slot that is taken, each of which is
refused and passes once its cause is gone; and three rounds of the creation, the
copy and the closes, after which both handles are refused. The program checks
the counts of the four pools, which `COUNTS` gives, once an object is there,
after each refusal and at the end of each case. `staging` is that `spawn_begin`,
`spawn_grant` and `spawn_abort` are refused while nothing is staged. The boot
bundle holds two images for a child: the program `creation-child` and a copy
whose segments are all writable and executable. `child-denied` and
`child-quota` are a `spawn_begin` of the first
without CREATE and with a share of 63 child processes, the limit of the root:
each is refused, stages nothing and passes once its cause is gone.
`child-staging` stages the three segments of its program headers, the last page
of the first once more, which is refused, and a grant of an endpoint, and
discards them. In `child-refused` every segment of the copy is refused, and its
commit too. `child-created` and `child-occupied` stage a child each in the same
way, with every right to itself and to its thread, and commit it: the call
gives the two handles, the counts have one process and one thread more, and the
child runs. In the second a commit into a slot that has been taken is refused
and passes once the slot is empty, with the next handle of the slot. The child
checks its first registers, its segments and its zero stack in `child-image`,
its initial capabilities in `child-handles`, and in `child-memory` that it can
reserve a region, commit the one page that its share allows and not two, write
and read it and release the region. It then calls the endpoint of its grant for
its start information, two words of the root, closes the grant and exits with the
mask of its failed checks of these two steps. The root finds the exit and the code
0 by `query`, kills the child to its end and reaps it, after which the seven
numbers of `COUNTS` are those from before the child. The root ends the case. The run
ends with `stack-depth` and `CASXI_RESUMED`.

The case `vm` runs its test image once. The image boots the root program `vm` as
`root-boot` does, with the same records and check of `__el0_return`, on a
capacity record with 8 regions for a process, a cap of 256 committed pages for a
process and a limit of 288 for the root. Before it carves the page pool it
writes a pattern into the RAM from which the pool will come, so a page that
reads zero has been zeroed by the kernel. The self-checks of the program are
about these calls:

- the first call, a `reserve` without an address in a process that has no region
  yet, which gives the start of the window, and the regions after it, the lowest
  that fit;
- each of the five operations accepted: a commit whose pages read 0 and keep
  what is written, a decommit and a new commit after which the pages read 0
  again and their neighbours have kept their values, an `mprotect` to read-only
  and back, and a release after which the range can be reserved again;
- each operation refused, with 0 in `x1` to `x5` and no change: for an unused
  register that is not 0, for the form of an argument, for a range that
  overlaps, leaves the window or a region or lies in none, for a protection with
  the bit to execute, and for the table of the regions and the window when each
  is full;
- the two limits: a commit beyond the limit of the root and one within it beyond
  the cap, half of the cap written and read back in full, and a commit that
  crosses the limit with a region already committed, which is refused, leaves
  the usage and every value as they were, and passes with the same arguments
  once pages have been given back;
- a release of 256 pages, which enters the kernel four times and gives one
  result, with a timer interrupt between its first entry and its last, as a
  counter of the interrupts of the board shows: the image holds the first entry
  up until the budget of the thread is used up, so the interrupt is certain; the
  same range then takes 256 pages again, which read 0.

The program makes four kinds of user fault on purpose: a write to a page that it
may only read, the execution of a page of data, and an access to and a jump into
a page that is not mapped. A diagnostic call arms the image for one of them; the
image records its cause and address, moves the thread on and gives the record at
another call. Any other fault of this root halts the system as in `dispatch`.
The run ends with `stack-depth` and `CASXI_RESUMED`.

The case `el0-processes` runs its test image once. The image runs
processes of the program `el0-processes` of the harness in two slots, each
with lower tables, a private allocation and a context of the image, and
enters and leaves them as the
[entry and the return](../domains/memory/address-space/contract.md#entry-and-return)
of the address-space contract state. The supervisor, ASID 1, and its
partner, ASID 2, each write a value of their own at the same address of
their RW segment and make three calls whose registers the image checks
before it lets the other run; the supervisor makes `SVC #0` and `SVC #1`,
spins until the timer interrupt preempts it for its partner, blocks until
its partner completes the call through the saved context and ends, and then
runs thirteen faulting processes in turn in the second slot, each ended at
its user fault, its record returned to the supervisor. The case passes when
the run holds the start record; `CASXI_PAGE asid=<n> va=0x<16> pa=0x<16>`
for the supervisor and its partner, at the address of the RW segment of the
directory of the bundle and at pages of RAM outside the image and the
bundle that differ; `CASXI_ENTRY vector=<n> ESR=0x<16> ELR=0x<16>
FAR=0x<16> class=<class>` for the two SVCs and the timer interrupt; the
self-check `partner`; the entry records of the thirteen user faults, with
` cause=<n> ec=0x<2> address=0x<16>` or ` address=none` added, in the order
of the table below; the self-checks `own-value`, `return-registers`, `svc`,
`irq-loop`, `blocking` and `faults` of the supervisor and `kernel-stack`,
`entry-saved`, `entry-mask`, `return-ttbr0`, `entry-sites`, `preemption`,
`faults-ended` and `sentinel` of the image with no failure; and
`CASXI_RESUMED`. An entry record must give its vector, its class of the
contract and what the table gives of its syndrome, its return address and
its fault address; a user fault also its cause value and exception class,
and as its address the fault address for the causes 1 to 4 and an
alignment fault of class `0x24` or `0x22`, else `none`. The run writes
about 3.2 KB.

| Record | At EL0 | Class, cause | Syndrome | `ELR`; `FAR` |
| --- | --- | --- | --- | --- |
| `svc` | `SVC #0`, the call `RECORD` | `svc` | `0x56000000` | RX segment |
| `svc-immediate` | `SVC #1` | `svc` | `0x56000001` | RX segment |
| `timer-irq` | the spin of the supervisor | `irq`, vector 9 | - | RX segment |
| `guard-read` | a load from the guard page below the stack | `data-abort`, 1 | `0x24`, read, translation | RX segment; guard page |
| `sentinel-write` | a store to `krepi_test_sentinel` of the image | `data-abort`, 2 | `0x24`, write, permission | RX segment; the sentinel |
| `execute-data` | a branch into the stack | `instruction-abort`, 4 | `0x20`, permission | stack; `ELR` |
| `branch-unmapped` | a branch to `0x7ffffff000` | `instruction-abort`, 3 | `0x20`, translation | `0x7ffffff000`; `ELR` |
| `branch-misaligned` | a branch 2 past an instruction | `pc-alignment`, 5 | `0x8a000000` | RX segment, 2 past a multiple of 4; `ELR` |
| `physical-timer` | `MRS` of `CNTP_CTL_EL0` | `trapped-access`, 7 | `0x18` with the register | RX segment |
| `cycle-counter` | `MRS` of `PMCCNTR_EL0` | `trapped-access`, 7 | `0x18` with the register | RX segment |
| `breakpoint` | `BRK #0x76` | `breakpoint`, 8 | `0xf2000076` | RX segment |
| `undefined` | `UDF #0` | `unknown`, 6 | `0x02000000` | RX segment |
| `software-step` | none: a software step before the entry of the program, which the image arms with `MDSCR_EL1.SS` before the first return | `other`, 9 | `0xca000022` | RX segment |
| `physical-count` | `MRS` of `CNTPCT_EL0` | `trapped-access`, 7 | `0x18` with the register | RX segment |
| `monitor-control` | `MRS` of `PMCR_EL0` | `trapped-access`, 7 | `0x18` with the register | RX segment |
| `debug-channel` | `MRS` of `DBGDTRRX_EL0` | `trapped-access`, 7 | `0x18` with the register | RX segment |

A syndrome given as a number is exact; otherwise the record must have the
exception class, `IL`, and for an abort the write bit and the type of the
fault status code, and for a trapped access the register, `x0` and the
read. A return address in the RX segment is a multiple of 4. The debug
channel is read through `DBGDTRRX_EL0` because the QEMU of CI, before
10.0.3, does not implement the encoding of `DBGDTR_EL0`, whose read is an
undefined instruction there. QEMU under TCG does not check the alignment
of the stack pointer, so no case on QEMU virt takes `SpAlignment`: the
host tests of `classify` cover its class, and a case on the Raspberry Pi 5
is planned.

The self-checks of the supervisor hold that `MINE` lies in the first page
of its RW segment and keeps its value (`own-value`); that each call
`REGISTERS` returned every register, the stack pointer and `NZCV` that it
made the call with, while its partner ran in between (`return-registers`);
that `RECORD` returned 0 and `SVC #1` `UNSUPPORTED_OPERATION` (`svc`); that
the spin, preempted, ended at its deadline with its registers (`irq-loop`);
that the blocked call returned the two values of its partner (`blocking`);
and that each fault record that it got back has the cause, the class and
the address of its role (`faults`); its partner's `partner` holds the same
of its value, its calls and the completion. The checks of the image hold
that every entry found the stack pointer at the top of the kernel stack
(`kernel-stack`, which also tests `return-stack`); that the context of each
call and of the timer interrupt holds the registers, the stack pointer,
the return address and the `PSTATE` that the process left (`entry-saved`);
that `DAIF` masked every exception at each entry and before each return
(`entry-mask`); that `TTBR0_EL1` at each entry held the root and the ASID
of the current process, which the boot CPU joined (`return-ttbr0`); that
the return and the fault address of each entry that names them equal the
`x9` and `x10` that the process set before it (`entry-sites`); that the
timer interrupt came once, in the spin, the partner ran next and the
supervisor resumed at the address where it was interrupted
(`preemption`); that every entry came from a process that runs, each fault
from the process of its call `RUN` in turn, and each end released its
address space in the order of the contract (`faults-ended`); and that the
sentinel kept its value (`sentinel`).

The case `asid-reuse` runs its test image once. The image creates and ends
a process of the program `asid-reuse` of the harness 256 times, more than
the 255 ASIDs of the contract, with the same lower tables and its two
private allocations in turn; each process reads the value of the file at
its data, writes a value of its token and reads it back, reports `round`
and ends with `EXIT`, and the image releases its address space in the
[order of the contract](../domains/memory/address-space/contract.md#address-spaces-and-asids),
`load_kernel_tables`, `release_plan`, `invalidate_asid`, `release` and the
reset of the tables, before the next process takes the ASID again. The
image compares the rounds itself and writes only a summary: the case
passes when the run holds the start record, `CASXI_ROUNDS rounds=<n>
asid=<n>` with at least 256 rounds and ASID 1, the self-checks
`release-order`, `fresh-mapping`, `own-value` and `same-rounds` with no
failure and `CASXI_RESUMED`, 310 bytes. QEMU drops its cached translations
when the ASID of `TTBR0_EL1` changes, which the load of the kernel tables
does, so on QEMU virt `fresh-mapping` holds with or without the
invalidation; `release-order` checks the result of each step, which the
image takes in the order of the contract, and the reuse with a new token,
so the case tests the release, not the invalidation alone.

The case `context-switch` runs its test image once. The image runs two
processes of the program `context-switch` of the harness, each with lower
tables, a private allocation and a saved context of the image, both
created with `Context::new` and `x0` 0, and enters and leaves them as the
[entry and the return](../domains/memory/address-space/contract.md#entry-and-return)
of the address-space contract state, with the save and the restore of the
[FP/SIMD and TLS state](../domains/boot-platform/context/contract.md#fpsimd-and-tls-state)
of the context contract. Process 0 runs first, and process 1 first runs
when process 0 yields, with the registers of process 0 on the CPU. At its
first instruction each process stores its FP/SIMD and TLS registers, which
`_start` does not change, and checks that `x0` to `x30`, `q0` to `q31`,
`TPIDR_EL0` and `TPIDRRO_EL0` are 0 (`first-clear`) and that FPCR is
`DEFAULT_FPCR`, 0, FPSR is 0, the stack pointer is the stack top and
`NZCV` is 0 (`first-defaults`); the call `NUMBER`, `0x800c`, then gives it
its number, which the image writes with `set_return_registers`, with a
value of no round in `TPIDRRO_EL0` of the saved context, so that
`first-clear` of process 1 tells a restore that leaves the value of
process 0 in it. Each process runs 64 rounds. A round loads `x0` to `x30`,
`SP_EL0`, `NZCV`, `TPIDR_EL0`, all 128 bits of each of `q0` to `q31`, FPCR
and FPSR with values that the harness computes from the process and the
round, `round_record`, which set only the bits of FPCR and FPSR that the
Cortex-A76 has. An even round ends with the call `YIELD`, whose `x7` and
`x8` those values hold; an odd round calls `SPIN` first, with the address
of a branch to itself in `x0`, which arms the timer for one period of the
board's `TIMER_RATE`, then loads the registers and waits in that branch.
The timer interrupt ends the round only when the saved return address is
that of the branch, which the image then moves past it; an interrupt
elsewhere, before the loads ended, arms the timer again. At the end of
each round the image writes `TPIDRRO_EL0` of the saved context with the
value that the same formula gives and lets the other process run. When
the round resumes, its assembly stores every register, `TPIDRRO_EL0`
among them, and counts the words that differ from the values of the
round, so the expected values never come from the kernel:
`round-compare` holds when none differed, in the even rounds and in the
odd rounds. The image takes the self-checks of both
processes without a record and writes each once, with the failures of
process 0 in bits 0 to 7 and of process 1 in bits 8 to 15, and bit 7 of a
process set when it did not report the check. Its own checks hold that
each process ended 32 rounds with `YIELD` and 32 with the timer
interrupt, each round in the order of its parity, and ended (`rounds`),
and that no entry from EL0 was an FP/SIMD trap, exception class `0x07`,
and `CPACR_EL1.FPEN` was `0b00` at each, which the Rust code of the image
reads (`eager-fp`). After the second process ends, the image writes the
five self-checks and executes `FMOV D0, XZR` at `krepi_test_fp_site` in the
Rust code of that entry from EL0, which traps. The case passes when the
run holds the start record, the self-checks `first-clear`,
`first-defaults`, `round-compare`, `rounds` and `eager-fp` with no
failure, an empty line, the exception record of vector 4 with the class
`fp`, a syndrome of exception class `0x07` and the address of
`krepi_test_fp_site`, and `CASXI_HALTED`, 464 bytes; the exception record
is the check `exception 1` of the case.

The case `context-validate` runs its test image once and tests the
[validation](../domains/boot-platform/context/contract.md#validation) of
the context contract at the return to EL0. The image runs processes of the
program `context-validate` of the harness in two slots, each with lower
tables, a private allocation and a saved context of the image, and
composes each return as the composer of the
[return](../domains/memory/address-space/contract.md#entry-and-return) of
the address-space contract does: it calls `__el0_return` only when
`validate` passed for the saved context with the bounds of the EL0 window.
The supervisor, ASID 1 in the first slot, runs the roles 1 to 4 in turn in
the second with the call `RUN`, which blocks it until the process of the
role ends and returns its fault record. Each of these processes makes the
call `REFUSE`, `0x800d`, and then `EXIT`. At `REFUSE` the image checks that
the saved context passes `validate` and changes one field of it for the
roles 1 to 3: `elr` to `EL0_START - 4`, a multiple of 4 below the code
range (`refused-pc`); `sp` to 8 below its value, in the stack range but
not a multiple of 16 (`refused-sp`); or M[3:0] of `spsr` to EL1h
(`refused-pstate`). It then returns to the process, and `validate` refuses
the context with `ProgramCounter`, `StackPointer` or `Pstate`, so the
image restores none of them: it ends the process by a user fault of the
cause `Other`, as a
[refused context](../domains/memory/address-space/contract.md#user-faults)
does, releases its address space in the
[order of the contract](../domains/memory/address-space/contract.md#address-spaces-and-asids),
writes its fault record, the cause value 9 and `NONE`, `u64::MAX`, for the
exception class and the address, into `x0` to `x2` of the supervisor with
`set_return_registers` and lets the supervisor run on. Any entry from EL0
of a process after its `REFUSE`, which only a return that restored its
context can give, is a trace against its case, `EXIT` apart from any other
entry, and ends the process with no fault record, the cause value 0. The
fourth process, the control, keeps its context: its return passes, and it
reaches `EXIT`, the trace that the refused cases must not leave, through
the same path of the image. Were the context of the third case restored,
the process would run its code at EL1, where an instruction abort that the
exception dispatch of the image reports before it halts ends the run, so
the case fails by its transcript rather than by a trace. The checks of the
image hold, for each refused case, that its context passed `validate`
before the change (bit 0), that the return refused it with the error of
the case (bit 1), that the end released the address space with each step
(bit 2) and that no trace came, at `EXIT` (bit 3) or at another entry
(bit 4); for the control (`control-exit`), that its context passed (bit 0), was
not refused (bit 1) and reached `EXIT` (bit 2), that no other entry came
(bit 3) and that its end released the address space (bit 4). The check
`fault-records` of the supervisor holds that each of the three refused
cases returned the cause 9, no exception class and no address, three bits
for each case, and that the control returned no fault record (bit 9), so
every refused case also checks its fault record. The case passes when the
run holds the start record, the self-checks `fault-records`, `refused-pc`,
`refused-sp`, `refused-pstate` and `control-exit` with no failure and
`CASXI_RESUMED`, 344 bytes.

The case `budget-schedule` runs its test image once and tests the
[budget ledger](../domains/scheduling/budget-ledger/contract.md), the
[scheduler](../domains/scheduling/scheduler/contract.md),
[calls](../domains/ipc-waits/ipc/contract.md) and
[waits](../domains/ipc-waits/waits/contract.md) from EL0. The image boots the root
program `budget-schedule` as `root-boot` does, with the same records and check of
`__el0_return`. The root, of the class control, creates a child of the class
interactive and one of the class background, each with the cap of its class as its
budget. They run the program `roles`, which starts with a table of branches: the
first registers of a child are all 0, so its role is its entry, one place of the
table.

The function `serve` of the module `examples/el0/kernel.rs` gets each entry from
EL0 before the core does, an interrupt too, and records it by the replenishment
period in which its dispatch began, which the epoch of the ledger, the parameters
of the board and the deadline of the dispatch give. From this record the module
`examples/el0/periods.rs`, which has host tests, judges the schedule while the
three threads spin, never by how far two times lie apart: a stop of the host
makes an interrupt late, which only takes a period from the count. The judgement
ends at 100 periods, 10 s, and then fails for what it has not seen:

- `exhausted`: a timer interrupt before the end of a period is the last entry of
  each thread in it, each enters again in a later one, and no dispatch of a thread
  ends later than its budget after its first entry in the period, which comes at
  the end of a slice: a budget that is too large by less than a slice passes, and
  one of a child that is too small;
- `control-reserve`: no thread enters a period after one of a lower class, and
  in at least four periods the root uses its budget up and both children run.

The header of the program lists the bits of its own self-checks. Since a stop of
the host may use the budget of the root up, three checks of the order of two
threads need to hold at one of their places alone. Of two processes, the server,
which is the root, and the client:

- `ipc-round-trip`: a receive that blocks gets the reply capability, the badge and
  the two words of the client and no capability; the client gets the words of the
  reply; and a second reply gives `INVALID_HANDLE`;
- `ipc-transfer`: calls and receives with deadlines carry a copy and a move of a
  capability to a notification, which the server signals by the handle that it
  got; the client keeps its handle at the copy and loses it at the move;
- `ipc-loan`: the server runs beyond its own budget in a period, on a loan;
- `wait-sources`: a wait set with a notification and an endpoint reports the one
  after a signal, whose bits stay, and the other after a call, each alone; and a
  second `wait_set_remove` of the same position gives `INVALID_STATE`;
- `revoked`: the root revokes the capability that the other child waits through:
  the wait ends with `REVOKED`, and the handle then gives `INVALID_HANDLE`;
- `refused`: each of the eight operations gives `INVALID_ARGUMENT` once, with 0 in
  `x1` to `x5`, and the steps after it pass as if it had not been made;
- `wait-timeout`: a wait without bits ends with `TIMED_OUT` at the interrupt of its
  deadline, not before, while a thread that waits without one stays blocked;
- `wait-set` and `wait-signal`: a wait on a wait set and one on a notification
  block, and a signal of the other process ends each;
- `preemption`: the root runs first at the interrupt that ends its sleep, and after
  a signal of the client that ends its wait, before the client returns.

In every image whose root the core dispatches, `serve` checks at each entry that a
nested lend of the record of the CPU gives none and that `TTBR0_EL1` is that of
the current thread, and panics otherwise. Three facts need no check: a
transition without the record panics, the image enables the timer interrupt alone,
and a refused stop or choice is the halt of the core. No image sees a credit or a
wake time. That no thread without credit is chosen, nor one of a lower class while
a control thread has credit, and that a dispatch and an idle CPU end at the latest
with the period, is shown by the host test
`a_schedule_gives_the_cpu_by_class_and_credit` of
`kernel/src/scheduler/tests/rules.rs`; the amounts of a loan and its depth by
`the_time_of_a_server_is_charged_to_its_caller` of `kernel/src/ipc/tests/calls.rs`
and `a_chain_holds_eight_loans_and_withdraws_in_the_middle` of
`kernel/src/ledger/tests/lending.rs`.

The root ends the case, and the image then writes `stack-depth`: the boot stack
held at most 48 KiB. The cold entry clears the whole stack, so the lowest word of
it that is not zero marks the deepest point that a frame wrote since the boot; the
init stack, on which the record of the CPU is written, is another. The run ends
with `CASXI_RESUMED`.

The case `process-faults` runs its test image once and tests the
[end of a process](../domains/objects-capabilities/lifecycle/contract.md) from
EL0. The image boots the root program `process-faults` as `root-boot` does, with
the same records and check of `__el0_return`. The root creates thirteen children
of the program `roles` one after another, which end by ten of the eleven
[faults](../domains/objects-capabilities/lifecycle/contract.md#faults) of the
contract, by a `BRK` with another immediate, by a saved context that the core
refuses and by an `exit`; the stack pointer fault is left out, as in
`el0-processes`. One more child calls the root over and over and lives on. The
image writes the record `CASXI_ENTRY` of each user fault before the core gets it,
and the suite compares its syndrome, class, cause and addresses.

The header of the program lists the bits of its self-checks: seven with a bit for
each of the thirteen children, `alive` for the child that lives on, which a
`kill` ends, and `counts`, by which the numbers of `COUNTS` are in the end those
from before the children. The image adds `ended-threads`, that no thread enters
from EL0 after the end of its process, and `stack-depth`. At last a child writes
`root-kill` and kills the root, so the run ends with the records of the halt.

The case `process-end` runs its test image once and tests exits, kills and
[death
notifications](../domains/objects-capabilities/lifecycle/contract.md#death-notifications)
from EL0. The image boots the root program `process-end` as `root-boot` does, with
the same records and check of `__el0_return`. The children run the program `roles`.
A target, of the class interactive, checks that its memory is new, makes four
endpoints and four notifications, commits three pages and then does what the
replies to its calls to the root ask for. An ender, of the class background, kills
one process. After each round of creation, end and reap the seven numbers of
`COUNTS` are those from before it. The header of the program lists the bits of the
self-checks, most of them one for each child that ends:

- `kept`: a child that faults, whose record `CASXI_ENTRY` the suite compares as in
  `process-faults`, and one that exits; the root reads the state, the reason, the
  code and the fault record between every two steps of their kill and after it,
  and they stay;
- `exited`, `notified`, `late`, `closed`, `again` and `rounds`: a child exits with
  each of the codes 0, 1, 2, 255 and 3. A query gives the code before the kill and
  after it; the registered notification gets its bits once and makes a position of
  a wait set ready; a registration after the death gives its bits at once; a call
  to an endpoint of the child gives `PEER_CLOSED` and, after the kill,
  `OBJECT_GONE`; and a second kill changes nothing;
- `began`, `killed`, `sentinel`, `silent`, `outcome` and `returned`: an ender kills
  a target in a busy loop, in a receive, in a call that the root serves, in a wait,
  in a sleep, and in a wait with two levels of children below it. Two periods
  later, and for the sleep after its deadline too, the CPU time of the target is
  the same and no thread of it has entered the kernel. A late reply gives
  `INVALID_STATE`, a late signal leaves its bits, and a call to an endpoint of the
  root that the dead thread was to serve gives `PEER_CLOSED`;
- `reused`, `denied` and `baseline`: after each of the six the root creates a target
  with the same budget, which has the same slots and finds its memory new; a kill
  without CONTROL is refused and the target goes on; and the root kills it alive;
- `peers`: a server exits while a call is queued on its endpoint. The call stays
  there until the kill of the server, which ends it with `PEER_CLOSED`;
- `observer`: a process that has registered its notification for the death of
  another is destroyed. The death then gives no bit to the notification of the root
  that has the slot by now;
- `all-gone`: the numbers of `COUNTS` are in the end those of the start.

A target marks a word that it changes whenever it runs. The image reads it through
the direct map at each entry of a kill by an ender, before the core makes the step:
for `sentinel` it keeps the value of the first entry, in the busy loop that of the
second, until it is 0. The image also holds up the second step: the ender makes its
`SVC` again until a timer interrupt of another thread, such as a child that spins
all the time, and a new period have come. The ender is of the lowest class, so a
target that still could run would run first in that period. For `kept` it holds up
each step after the first until the root has read both the state and the fault.

For `expiry` every process slot is in use, and the sleeps of 62 children and of the
root end at one deadline, by one transition. The image then writes the record
`CASXI_SETTLE waits=<n> alone=<n> together=<n>`: the waits, 63, and the ticks from
the timer interrupt to the next instruction of the root, first when its sleep alone
ends there and then when all do. The suite requires 32 waits or more and two times
above 0. It has no limit for them, since a time on QEMU is not one of the board. At
last the image writes `ended-threads` and `stack-depth`, as for `process-faults`,
and the root writes `root-exit` and exits, so the run ends with the records of the
halt.

The EL0 test harness is the crate `krepi-harness` in `user/harness`, whose
binaries are the root programs of the test images and the programs of their
children, `creation-child` and `roles`, the second for every image but
`creation` that has children. Each is built for
`aarch64-unknown-none-softfloat`, so its Rust code holds no FP or SIMD
instruction, and only the assembly of `context-switch`, which enables the
extensions `fp` and `simd`, loads and stores the FP/SIMD registers; each is
linked by the link script of the crate at `0x4000001000`, the start of
the root's segments, or that of a child at `0x4020000000`, the start of the
image window, with its entry `_start` first; its code, its
read-only data and its writable data are three load segments, RX, RO and
RW, each from a page boundary. On the host it is an empty program, and the
pure functions of the library have host tests. The QEMU boot suite and
`cargo xtask image` build the programs first, with `cargo build --locked
--release --target aarch64-unknown-none-softfloat -p krepi-harness --bins
--message-format=json-render-diagnostics` in `user/`, and turn the ELF
file of each root program into its boot bundle,
`user/target/bundles/<program>.bundle`, which they leave as it is when its
bytes do not change: the directory of the contract with a root's segment
entry for each load segment, its access by the flags of the segment, and
the segments from page boundaries in their order, for a root program with
children followed by the image of their program, and for `creation` by its copy,
each an entry too, with no
capacity record, so that the image takes its own. The build script
of the board crate writes an empty `<image>.bundle` into the build for
each test image and copies over them the bundles of the directory that
`KREPI_BUNDLES` names, so that a test image finds the bundle of the
program of its own name; the image includes it and the link script places
it after `__image_end`. Without the variable, or without a program of its
name, the bundle is empty and the image stops at `Directory::parse`. A
bundle with a capacity record stops `root-boot` with
`capacity record of the bundle unused`.

A root program calls the kernel with `SVC #0`, the version 1 in `x7` and,
in `x8`, an operation of the
[diagnostic range](../domains/runtime-sdk/dispatch/contract.md#operation-numbers-and-versions)
`0x8000` to `0xFFFF`, which only test images serve: `0x8001`, a check, with
the mask of its failed checks in `x0` and the name of the self-check in
`x1` and `x2`, 16 ASCII bytes little-endian padded with zeros, which the
kernel writes as a `CASXI_CHECK` record before it returns to the
instruction after the `SVC` with the same context; and `0x8002`, the end of
the case, which the kernel writes as `CASXI_RESUMED` before it halts. Any
other operation, exception class or vector from EL0 the kernel reports as
an exception record from the saved context, with `CASXI_HALTED`; but the images
whose root the core dispatches, those of the module `examples/el0/kernel.rs`,
hand it to the dispatch of the core, which answers an
unknown number with `UNSUPPORTED_OPERATION` and ends the process at a user fault,
or halts for the root; the image
`vm` takes a fault for which its program has armed it before the core does. A
panic of a program executes `BRK #0`. For that, and for any fault of a root but
the last of `dispatch`, these images first write the failed self-check
`program-fault`. The program `root-boot` makes every
check before it reports the first. The images whose root the core dispatches also
serve `0x800e`, `STATE`, which gives the failed checks of
the kernel root in `x0` and the number of the entries of the calling thread by
an `SVC` in `x1`, and `0x800f`, `COUNTS`, which gives in
`x1` the numbers of the allocated
slots of the pools of processes, threads, endpoints and notifications,
16 bits each from bit 0 on, and in `x2` those of the pages in use, 32 bits, and
of the capabilities and the ASIDs, 16 bits each. The program `vm` calls
`0x8010`, `ARM`, for the next
user fault that the image takes, `0x8011`, `FAULT`, which gives its cause and
address, `0x8012`, `HOLD`, for the next release that the image holds up, and
`0x8013`, `HELD`, which gives the interrupts in it. The program
`budget-schedule` calls `0x8014`, `LAST`, for the entry from EL0 before its own or
the number of the calls of a child, and `0x8015`, `WATCH`, which judges the
schedule. The programs of `process-faults` call `0x8016`, `STEP`, for a software
step after the next call, which blocks, `0x8017`, `SPOIL`, which misaligns the
saved stack pointer of the caller, `0x8018`, `WORD`, which gives the address and
the value of the kernel sentinel, and `0x8019`, `DEPTH`, which writes the two
self-checks of the image. Those of `process-end` call `DEPTH` too, `0x801a`, `MARK`,
with the address of the word that the image reads at each step of a kill, and
`0x801b`, `SETTLED`, which writes `CASXI_SETTLE`; there `HOLD` starts the record of
the next kill by a child and chooses the steps that the image holds up, and `HELD`
gives that record. The test image
`el0-processes` serves
`0x8003` to `0x800b` besides, as its program and its case above use them:
`REGISTERS`, `YIELD`, `RECORD`, `SPIN`, `BLOCK`, `COMPLETE` of the blocked
call of the other process with `x0` and `x1`, `RUN` of a faulting process
of the role `x0`, `EXIT` and `SENTINEL`, the address of the kernel
sentinel; `asid-reuse` serves `EXIT`; `context-switch` serves `YIELD`,
`SPIN`, `EXIT` and `0x800c`, `NUMBER`, which writes the number of the
process into `x0` and 0 into `x1` to `x5`, and a value of no round into
`TPIDRRO_EL0` of its saved context; `context-validate` serves `RUN`, which
creates a process of the role `x0` in its second slot and returns its
fault record in `x0` to `x2` once the process has ended, and `0x800d`,
`REFUSE`, after which it changes the saved context of the calling process,
unless that is the control, and takes any later entry from that process,
`EXIT` among them, as a trace that ends it.
For an `SVC` that is not a call,
such as `SVC #1`, `el0-processes` returns
`0xFFFFFFFFFFFFFFFF` in `x0`, a constant of the test images and no status
of the ABI, and the process goes on.

A later case that boots a root adds the program
`user/harness/src/bin/<case>.rs` and the test image
`kernel/boards/qemu-virt/examples/<case>.rs` of the same name, registers
the case in `krepi_tools::qemu_boot` and `suites.toml`, and registers the
image in the image list of `xtask/src/image.rs` and the two counts of the
xtask tests of the suite; the build script and the variable need no change,
and the build of the bundles, `tools/src/bundle.rs`, only for a root whose
bundle holds images for a child. The image gives its capacity
record as `CAPACITIES` and takes from `root-boot` its include
of the bundle into `.boot_bundle` and the service of the check and end calls
in its `el0_dispatch`. `root-boot` boots its root through the core: its
kernel root, the tables that it borrows and the write-set buffer are
statics of the image, the module `root` of the board crate executes the plans,
and its module `transition` the results of the dispatch. The file
`examples/el0/kernel.rs` holds it for each such image. An image whose processes
the core does not create yet takes the lower tables and the context of each
process as statics; its boot from the wiring to the EL0 controls, the creation
of a process from the root plan and the decoding of the calls are the functions
of the module `examples/el0`, which the images that boot a root share, and the
image changes what its case needs.

Each run writes a directory `<case>-<n>` with the files and the receipt of
`cargo xtask qemu`, and the dumps of `boot-memory`, `object-table` and
`object-table-too-large` write `<case>-tree.dtb`, with QEMU's standard error
in `<case>-tree.log`; the receipt of a run of `cold-boot-echo` has one more
key, `input`: for each input, its trigger `after` and its `bytes`, in the
escapes of `<[u8]>::escape_ascii`, and `sent_at`, the count of serial bytes
that had arrived when the runner sent it, or null when it did not. A send
that fails adds its error to `errors`. The suite writes `build.log`, the
standard error of both builds, and the suite receipt `summary.json`, with
sorted keys, into the new directory `--output-dir`, by default
`artifacts/qemu-boot/<UTC time>Z-<12 hexadecimal digits>`: the status
`PASS`, `FAIL`, `ERROR` or `INTERRUPTED`, the worst of its cases, the start
and end times, the commit, the GitHub Actions run (`GITHUB_RUN_ID`,
`GITHUB_RUN_ATTEMPT`, `GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_SHA`, null
outside CI), the toolchain, the build with its command, the command of
the bundle and the exit code, the images by target with their path, size
and SHA-256 digest, the check of the notes of the default image as
`notes`, and each case with its
criterion, image, machine, each run's directory, exit reason and the
digests of its receipt and transcript, and each check with its status
and, when it failed, why. `--qemu` names the QEMU executable as for
`cargo xtask qemu`. The command prints a line for each run, each failed
check and the status with the path of the receipt, and exits with 0 for
`PASS`, 1 for `FAIL`, 130 for `INTERRUPTED`, 2 for `ERROR`, such as a failed
build or a run that could not start, and for a usage error or an output
directory that exists, and 120 when it cannot write its own output. SIGINT,
SIGTERM and SIGHUP are caught from immediately before the first QEMU
starts. Its unit tests run in the `test` step above: they hold hand-written
receipts and transcripts, and weakened and misattributed forms of them,
against the checks of the cases, and run a case with a fake QEMU, a shell
script that writes the records and echoes its input.

`cargo xtask formal toolchain-check --aeneas DIR --charon DIR` checks the
tool manifest `verification/toolchain.json` against checkouts of Aeneas and
Charon and the reviewed Aeneas patch: the Lean, Charon and Rust versions
that the sources name, the digests of the patch and of the Lake lock, the
Mathlib commit and the host columns
([tool checks](../formal-verification.md#tool-checks)). Its unit tests run
in the `test` step above. Two more workflows run it, each for a change of
the tool manifest, the patches, the image recipe or the image check below
`verification/image/` or the two workflows themselves, on a GitHub-hosted
`ubuntu-24.04-arm` runner, with the pins of `verification/image/candidate/`
in place of those in force where the commit has them: `formal image build`
(`.github/workflows/formal-image-build.yml`) on every pull request to
`main`, which then checks that a missing license notice fails the image
build, builds the image of the proof tools without publishing it and checks
it as a user other than root; and `formal image publish`
(`.github/workflows/formal-image-publish.yml`) on every push to `main`,
which does the same and publishes the image only after that check, with
three more tries of a push that fails
([changing a tool](../formal-verification.md#changing-a-tool)). Both upload
the build record, with the disk measurement and the output of the check, as
a workflow artifact. The toolchain canary below runs it too, on each run
that reaches it, on the manifest that it derives.

`cargo xtask formal canary STEP` runs a step of the toolchain canary
([toolchain canary](../formal-verification.md#toolchain-canary)), the
workflow `formal canary` (`.github/workflows/formal-canary.yml`): once a
week and on a manual run of `main`, on GitHub-hosted `ubuntu-24.04-arm`
runners, it derives the tool manifest of Aeneas main, builds the image with
it without publishing it and runs each part of the gate in that image in a
job of its own, which uploads its records, the build log and its receipts,
and a last job writes the verdict into the artifact
`formal-canary-<run>-<attempt>`. It is not part of the check and not a
required check. Its unit tests run in the `test` step above, on Aeneas and
Charon trees that they write as Git repositories, with stand-ins for the
downloads, hand-written build logs in the plain form of BuildKit, receipts
of the parts and registries of zero, one and four formal targets; one
reads the workflow, keeps its steps copied from the image workflows and
from the jobs `formal run` and `formal shard` of the gate equal to their
sources, but for the reference of the image, which the canary does not
pass, and the file into which `deadline.sh` writes the status of a part,
and holds the limit of each of its jobs to those of the steps that it runs.

`cargo xtask formal run` runs the proof gate on a snapshot of the gate
inputs and writes a receipt of the run below `artifacts/formal/runs/`
([gate run](../formal-verification.md#gate-run)): the qualification of the
tools, the extraction of the targets, the base round of krepi's own Lean
and the targets that it selects, each with its registered mutants, with
the guard on a pull request; with `--calibration`, the same phases on the
calibration target; with `--shard`, only the qualification job, the base
run of a lane, which leaves out the targets of the waivers that hold
([waivers](../formal-verification.md#waivers)), and with `--comparator`
its comparator on the stage that the base run kept
([comparator](../formal-verification.md#comparator)), or a part of one
formal target; and with `--target`, only the part of the named targets
([shards and merge](../formal-verification.md#shards-and-merge)). It is not
part of the check: CI runs it in the pinned proof-tool image with
`--shard qualification` as the job `formal run` of
`.github/workflows/formal.yml`, with `--shard lane/<name> --keep` and then
`--shard lane/<name> --comparator` as a job `formal lane <name>` for each
lane, and with `--shard target/<name>/<i>` as a job
`formal shard <name>/<i>` for each part of each formal target, on a
GitHub-hosted `ubuntu-24.04-arm` runner, when
the label `full-check` is added to a pull request to `main` whose change
affects the gate, on a manual run of `main` and once a week. The jobs are
not required checks; the verdicts that judge their merge are ([CI
job](../formal-verification.md#ci-job)). Each uploads its receipts, its
summary and its logs packed into `logs.tar.gz` as the artifact
`formal-part-qualification-<commit>-<attempt>`,
`formal-part-lane-<name>-<commit>-<attempt>` or
`formal-part-target-<name>-1-<commit>-<attempt>`, and the job `formal
parts` merges them. Beside them, a job `formal scoped <name>` runs the
command with `--target` on each planned target that the pull request
affects, and the job `formal limits` before them computes their limits,
the lanes and the parts from the registered budgets. The measurement jobs,
`leanchecker` in two modes and `lake comparator`, are in
`.github/workflows/formal-measure.yml` and run on a manual run of that
workflow on `main` and when the label `formal-measure` is added to a pull
request ([CI job](../formal-verification.md#ci-job)). Its unit tests run
in the `test` step above, on Git repositories that they create with the
gate inputs in a minimal form, and with fake tools: shell scripts that
hang, exit with a given status, end by a signal or print what a tool
prints. On the Linux runner of CI the tests run as `linux-aarch64`, so the
installation of each repository holds the `versions.json` of the pinned
image, which the run compares with the tool manifest, and the tests give
the run a user ID other than that of the owner of the installation. The
tests keep the work directory of a run, which they read, but for those of
its removal, and give the run readings of the free space of their own, so
that the disk guard and the receipt do not depend on the disk of the host;
each repository holds an empty shard plan and the directories of the
Aeneas Lean library and of Lean, which a run lists before its first phase
and after its last. The runs of the qualification job, of a lane and of
the part of a target are tested on the same repositories and fake tools,
with lanes that the tests write, the comparator run of a lane after its
base run and on base records that its tests edit; the waivers of their
tests expire on 2000-01-01 or 9999-12-31, so that whether one holds does
not depend on the date of the host. The texts that tests read in the forms
of Lean, Lake and `leanchecker` are output of the pinned Lean 4.35.0,
captured with absolute paths replaced; those stored below
`xtask/src/formal/fixtures/base/` and `xtask/src/formal/fixtures/mutants/`
name the command that printed them, and the default answers of the fake
tools follow the same forms; the fixtures of a rule of the logs or of the
declaration ranges are those outputs with the edits that the test names.
The log of a build in CI, `fixtures/mutants/generated-build.txt`, is kept
byte for byte instead, with the absolute paths of the runner and the image.
The repositories lie in the system's temporary directory, outside the
checkout, whose Cargo configuration the gate would otherwise find above
their exports. The tests therefore assume that no Cargo configuration lies
in the temporary directory or above it, such as `~/.cargo/config.toml`
when the temporary directory is below the home directory; with one there,
every run that reaches Cargo fails and names the file. The test of a stop
signal runs the gate in a child process, the test executable started again
for that test alone, with SIGHUP at its default action even when the tests
run under `nohup`; the test of an ignored SIGHUP starts the test
executable again in the same way, once with SIGHUP ignored.

`cargo xtask formal guard --event PATH` checks a pull request against the
rules for changes of statements, proofs, sources, registries and tool pins
([guard](../formal-verification.md#guard)). Its unit tests run in the
`test` step above, on Git repositories with a commit for each change and
with `pull_request` events in the form that GitHub writes; the test of its
own Git environment starts the test executable again with Git variables
that name another repository.

`cargo xtask formal impact --base REV` lists the merge base of `REV` and
`HEAD`, the paths changed since, whether they affect the gate inputs and
the registered targets that the change affects
([commands](../formal-verification.md#commands)). It runs no proof tool
and is not part of the check. On every event of a pull request to
`main`, the job `formal fast` of `.github/workflows/formal.yml` runs it
with the base of the pull request, whose decision starts the gate on the
label `full-check`, and the job `formal guard` runs
`cargo xtask formal guard` with the event of the run and the labels that the
pull request has at that time; both run on the
runner without the image, write the output of their command into the
summary of the run and are required checks of `main`
([CI job](../formal-verification.md#ci-job)). On a manual or scheduled run of
`main`, the job `formal merge` runs it on the commit itself, and on a push
to `main` the job `formal receipt review` with the first parent of the
merge as the base. Its unit tests run in the `test`
step above, on Git repositories with a commit for each change, one of them
on a base that has diverged from the head.

`cargo xtask formal check [--write] [--calibration]` holds the inventory of the production
functions of the kernel workspace against the `proves` and `unclosed`
lists of the proof targets and against `verification/open.json`, which it
compares with what the `Open obligations` tables of the contracts give,
applies the rules of the target registry, among them that a target name
is made of lowercase letters, digits and hyphens and starts with a letter
or a digit, of `verification/axioms.json`
([proof targets](../formal-verification.md#proof-targets)) and of the
waiver record `verification/waivers.json`
([waivers](../formal-verification.md#waivers)), and refuses
what the gate does not support yet
([legacy inventory and admission](../formal-verification.md#legacy-inventory-and-admission)),
and checks the lists of survivors of the source mutants
([source mutants and survivors](../formal-verification.md#source-mutants-and-survivors)),
the shard plan, its schema, that no part is listed twice and that each
part is the qualification or a registered target, and the registered
budget of each shard against the shard limit in both layouts
([shard plan and disk guard](../formal-verification.md#shard-plan-and-disk-guard)),
refuses a module without a planned statement that imports the module of one
([base round](../formal-verification.md#base-round)),
and lists the formal targets without an entry;
`--write` first writes `verification/open.json`, and `--calibration` checks
the calibration target, without contracts. It reads the tracked files
and the roots of the targets that `cargo metadata` reports, runs no proof
tool and exits with 1 when it finds a problem. The formal step of the
check runs it in the production layout, so every job of CI that runs that
step runs it, on every pull request to `main`; `--skip-formal` skips it with
the rest of the step. It is run alone to reproduce a failure. The job
`calibration run` of the workflow
`formal calibration` runs it in the layout of the calibration. Its unit
tests run in the `test` step above, on trees of files in memory and on
fixture contracts.

`cargo xtask formal mutants TARGET [--operator NAME]... [--part I/K] [--calibration] [--keep]`
reads the qualification receipt of its CI run, generates the source
mutants of a formal target with its operators, or an interval of those of
one operator, and runs each through a run of the gate on the target, with
a budget of 14,400 s, and, when the run is `SCOPED`, writes the list of
the survivors
([source mutants and survivors](../formal-verification.md#source-mutants-and-survivors)).
It is not part of the check: the job `calibration mutants calibration 1`
of the workflow `formal calibration` runs it on the calibration target,
and the jobs `formal mutants <target> <n>` of the workflow `formal` on
targets of production on a manual run of `main`, each after the
qualification job of its run. Its unit tests run in the `test` step
above: the generation on source texts in memory, the judgement of a build
on the captured outputs of `xtask/src/formal/fixtures/mutants/`, and the
runs on the Git repositories and fake tools of the tests of
`cargo xtask formal run`.

`cargo xtask formal merge [--calibration] RECEIPT...` merges the receipts
of the qualification job, of each lane and of the part of each formal
target of the commit checked out into the conclusion of the whole
gate, with the waivers that hold, and writes its record and summary below
`artifacts/formal/merge/`
([shards and merge](../formal-verification.md#shards-and-merge)). It runs
no proof tool and is not part of the check: the job `formal parts` of
`.github/workflows/formal.yml`, whose record the jobs `formal merge`,
`formal axioms`, `formal leanchecker` and `formal comparator` judge, and
the job `calibration merge` of the workflow `formal calibration` run it on
the runner with the receipts of the parts of their run. Its unit tests
run in the `test` step above, on the Git repositories of the tests of
`cargo xtask formal run` with
receipts that the tests write, one of the qualification job, which lists
the hand-written modules, and one of a lane beside it unless a test gives
its own, each with an audit and a replay of its base round that passed,
and on the receipts of runs of the qualification job, of lanes and of the
part of a target in those repositories; their waivers, too, expire on
2000-01-01 or 9999-12-31. Tests judge the three hard gates on the entries
of each, on a problem of the merge, on a rejected target with and without
its waiver, on a statement left out only through an import and on the
units of mutants; others judge the checks of the base rounds, the jobs,
their chain and the synthetic wall clock, and the axioms that the record
reports.

`cargo xtask formal receipt [--require-fresh] [RECORD]` judges the record
of a merge against the checkout: current, waived, or fresh as well
([current and fresh records](../formal-verification.md#current-and-fresh-records)).
It runs no proof tool and is not part of the check. In CI, the job
`formal merge` of `.github/workflows/formal.yml` reads the record of a
manual or scheduled run of `main` back with `--require-fresh`, and the job
`formal receipt review` judges the record of the head of a pull request
merged into `main`.
Its unit tests run in the `test` step above, on the Git repositories of the
tests of `cargo xtask formal merge` with an image pin that they commit and
the records of merges of receipts that the tests write, and on the record
of a merge of the receipt of a run of named targets; their waivers expire
on 9999-12-31, and a test edits the expiry recorded in a record to
2000-01-01. A test writes a current record as a merge of schema 2 wrote
it, which is not current.

The workflow `formal calibration`, `.github/workflows/formal-calibration.yml`,
runs the gate on the calibration target in the pinned proof-tool image
once a week, on a manual run and on a pull request with the label
`formal-calibration`: `cargo xtask formal check --calibration` and
`cargo xtask formal run --calibration --shard qualification` in the job
`calibration run`, the base run of each lane of the calibration with
`--shard lane/<name> --keep`, its comparator on the stage that it kept,
with `--shard lane/<name> --comparator`, and, in the lane `calibration` alone, a check that the comparator
rejected the two challenges that it must reject in a job
`calibration lane <name>`, each part of each formal target of the
calibration with `--shard target/<name>/<i>` in a job
`calibration shard <name>/<i>`, their merge
with `cargo xtask formal merge --calibration` in the job
`calibration merge`, the planned target of the calibration alone, and, on
a manual run that asks for it and on a pull request with the label,
`cargo xtask formal mutants calibration --calibration` after the job
`calibration run`
([calibration target](../formal-verification.md#calibration-target)).
It is not required. A unit test keeps its limits equal to the deadlines
of its gates and receipts, its lanes and its parts equal to the lanes and
the formal targets of the calibration, and the steps of its lane, shard,
merge and mutants jobs equal to those of `formal`.

`cargo xtask formal vectors [DOMAIN/COMPONENT]` replays the frozen test
vectors of a component through its specification with the pinned Lean and
compares the results line by line with those that its host tests wrote
([test vectors](../formal-verification.md#test-vectors)). The formal step
of the check runs the host tests with `KREPI_VECTOR_RESULTS` set and then
the command in the pinned image, for every component whose contract names a
replay ([vectors in CI](../formal-verification.md#vectors-in-ci)). Its unit
tests run in the `test` step above, on Git repositories with a fixture
component and a Lake stand-in, a shell script that records its calls and
environment and writes the expected outputs as the results of the replay; a
test that reads the output and the exit status of the command starts the
test executable again to run it. One test,
`formal::vectors::tests::the_fixture_replays_with_the_pinned_lean`, is
ignored because it needs the pinned Lean: the formal step runs it in the
image, and a local run needs the `darwin-arm64` installation at
`artifacts/formal/tools`.

`cargo xtask formal drt [--seed S] [--sequences N] [--replay FILE] [--repeat] [--receipt FILE] [--build-corpus FILE] [--image] [--kernel EXE --mutant EXE]`
runs the differential random tests of `objects`
([differential random tests](../formal-verification.md#differential-random-tests)):
it builds the test executable of the kernel library and that of the
implementation mutant on the host and, in a container of the pinned image
with `--image` as CI does, or with the local installation without it, the
driver of the specification and its mutant, makes `N` sequences from the
seed `S` with the driver, or takes the entries of the corpus `FILE` with
`--replay`, has the host side answer them and compares the two step by
step; `--receipt` writes the counts and the conclusion as JSON, and
`--build-corpus` writes a corpus of the sequences. A sequence that differs
prints `cargo xtask formal drt --seed <seed> --sequences 1 --repeat`, or
`--replay <file> --repeat` for an entry of a corpus, which repeats it and
exits with 1 when it differs again
([reproducing a difference](../formal-verification.md#reproducing-a-difference)).
Its unit tests run in the `test` step above with a stand-in of the
driver, shell scripts in place of the driver and the host side, and the
registry, the specification and the table that the two mutants change; the
whole command runs in CI and on a host with the tools. The host side,
`objects::tests::drt::answers_the_requests`, is ignored, as it reads its
requests from `KREPI_DRT_INPUT`; its self-tests run with the other tests
of the kernel library.

`cargo xtask qemu-boot` is the QEMU boot suite of the kernel, and
`cargo xtask suite` runs the QEMU suites of `suites.toml`. Each suite
writes its report and the raw serial bytes under `artifacts/`, together
with the identity of the image it ran. Board runs have no entry point
here: the kyto bench tool, at the commit that a row of the firmware and lab
registry records, runs the HIL regression list, as
[board runs](#board-runs) describes.

## Evidence and receipts

- Evidence comes from two sources only: a CI run on a GitHub-hosted runner,
  recorded by its run ID, its commit and the digests of its artifacts; and
  a run of the HIL bench, recorded by its receipt at a commit of the
  project's private bench instance repository and the entry of the firmware
  and lab registry that describes the bench. A run on a
  developer's machine is for iteration and diagnosis only and accepts
  nothing.
- The known-failures ledger is written by `cargo xtask known-failures` from
  the receipt of a check and is not edited by hand. A failure stays on it
  until a run shows the fixed behaviour.
- A receipt records the identity and digest of the image, the toolchain,
  the QEMU version or the board configuration, and the inputs. The toolchain
  is recorded by whatever builds the image; a run of an image that it did
  not build, such as `cargo xtask qemu`, records the image's digest, the
  QEMU version and command line and its inputs.
- A check that has not run is reported as not run, never as passed or as
  available. Where the checks of the proof gate pass because a change does not
  affect the gate, they say so, and that is no evidence of a run
  ([CI job](../formal-verification.md#ci-job)). Without a measurement on the
  Pi 5, performance is reported as not run, also where the function has been
  accepted on QEMU.

## Known failures

`known-failures.json` at the root of the repository, outside the gate
inputs, lists the tests that are known to fail. It has `schema` 1 and a
list `failures` of entries, each with `step`, the step of the check that
runs the test (`test`, `test-release` or `formal`, for the host tests of
the formal step); `test`, named `workspace/executable/test` by its
workspace, its test executable as Cargo names it without its hash, or
`doc-tests <crate>` for documentation tests, and the path or name that
libtest reports; `first_failed`, the commit in which the test first
failed; and `finding`, an opaque id such as `kd12` of the finding that
tracks it in the project's coordination records. The entries are sorted
by these keys, and the file is the pretty-printed JSON that
`cargo xtask known-failures` writes.

Each command of a step that runs libtest runs to its end with
`--no-fail-fast` and without colour, and the step reads the test lines and
the last result line of each executable in its output, by the `Running`
and `Doc-tests` lines of Cargo, leaving out the failures section, which
holds the captured output of the failed tests. The step fails when a test
that the ledger does not list for it failed; when a test that it lists
passed or did not run, a stale test whose entry is then to be deleted,
except that a check without `--slow` leaves out the listed tests whose name
contains `slow_`; when a command exited
with another status than 0 and 101, or failed without a failed test, or
the last result line of an executable counts other failures than its tests
or is missing, as after a build error; and when the ledger cannot be read,
has an entry without an opaque finding, or is not in the form that the
command writes. A failure on the ledger does not fail the step. The step
records the facts `tests`, as `<n> passed, <m> failed`, and, when there are
any, `failed tests` and `stale tests`, their names one per line, which
`cargo xtask known-failures` reads. The single test of the fixture replay
of the formal step does not read the ledger, and neither does the
comparison of `cargo xtask formal vectors`: a listed failure of a host test
that writes vector results still fails the formal step when its results are
missing or differ.

`cargo xtask known-failures --receipt PATH [--finding TEST=ID]...
[--output PATH]` writes the ledger that a receipt of the check gives with
the committed ledger: for each step that recorded its tests, its committed
entries but those of its stale tests, and an entry for each failed test
that it does not list, with the commit of the receipt and the finding given
for the test, or none; the entries of a step that did not record its tests
stay as committed. Without `--output` it writes the ledger to standard
output. A new failure is added by giving its finding to the command on
the receipt of a check that recorded it, and a fixed test leaves the
ledger when the command runs on a check in which it passed. The pull request
and main lines upload two ledgers: the job `cargo xtask check` that of its
receipt, which records the steps `test` and `test-release`, as
`known-failures-<commit>-<attempt>`, and the job `formal step` that of its
receipt, which records the step `formal`, as
`known-failures-formal-<commit>-<attempt>`; each keeps the committed
entries of the other steps.

## Board runs

Board runs use the HIL bench: a relay switches the board's supply and reports
only that it sent the command, so a reading of the supply that does not
depend on the relay confirms each power-on and each power-off; the image is
published over TFTP, and the run confirms that the
board booted that image over the network, because the firmware falls
back to the SD card without a message when the TFTP server does not answer.
The serial console is captured from power-on. A run never depends on watching
LEDs.

A change that touches hardware first passes what QEMU can cover. The board
then boots the images that the same CI run built, and the run identifies them
by their digests.

The [kyto](https://github.com/casxi-lab/kyto) bench tool runs the HIL
regression list, [`hil/regression.toml`](../../hil/regression.toml), at the
commit that a row of the firmware and lab registry,
[`hil/registry.toml`](../../hil/registry.toml), records; the private bench
instance binds the list, the row and the images of a CI run into the run
plan of the tool. A row describes one configuration of a bench: the board
and its identity, the earliest bootloader release that the board needs, the
EEPROM version and commit, a keyed digest of the EEPROM configuration, the
BL31 and other firmware versions, the source and SHA-256 of `config.txt`,
the device tree and its overlays, whether an SD card is in the board and a
keyed digest of the list of its files, the models of the relay, the serial
adapter and the meter that confirms the supply, the commit of the bench
tool, the bench hardware revision, and the commit and SHA-256 of the
instance configuration that the tool reads. The keyed digests are the
HMAC-SHA-256 of the UTF-8 bytes of the configuration and of the list, which
the private bench instance holds, with the salt of the row's instance
configuration as the key, so that the few values of the bench in them cannot
be found by trying candidates against a digest; a copy matches the row when
its HMAC-SHA-256 with that key equals the row's. Rows are appended and never
changed, and the comments of the file describe each key and the bytes of
each digest. Only a receipt that a bench of the registry produced and that
cites one of its rows is evidence for krepi; receipts are kept in the
private bench instance and cited by its commit and their SHA-256. Updating
the firmware, the bench tool or the bench makes earlier board receipts stale
for the affected features until they are obtained again.

## Layout

- Unit tests live in `#[cfg(test)]` modules next to the code they test.
- Integration tests are grouped by documentation area: one module per feature
  document, whose path mirrors the feature ID with hyphens written as
  underscores (`krepi.kernel.endpoint-ipc` maps to a module
  `endpoint_ipc` in the `kernel` area). In the user-space workspace, the
  crate layout is fixed with the first tests; the kernel workspace follows
  the next point.
- In the kernel workspace, the integration tests of the provable core in
  `kernel/tests/` (planned) see only its `pub` items
  ([provable core](../architecture.md#the-provable-core)). Differential
  random tests drive a host build of the core and the Lean specification
  of a component with the same random sequences of operations and compare
  the results. Tests across the modules of the core, which see its
  `pub(crate)` items, and the host interface of differential random tests,
  inside the module of its component, whose private fields it reads, such
  as `objects::tests::drt` for `objects`, are in `#[cfg(test)]` modules
  inside `kernel/src/` and are test code in the inventory
  ([legacy inventory and admission](../formal-verification.md#legacy-inventory-and-admission)).
  The tests of the core through its `pub(crate)` entries are `#[cfg(test)]`
  modules in `kernel/src/`, grouped by the module of their component, such
  as `kernel/src/fdt/tests.rs`.
  No test crate with a library is built. The top-level modules of the
  kernel crates have names that differ from each other: the core has
  `context`, so the save and restore module of the architecture crate is
  `fpsimd`. The core has no dependencies, development
  dependencies included, so differential random tests read and write their
  JSON in `xtask`; the test modules of the core offer one interface per
  operation and exchange data with `xtask` across processes only in a line
  format that `std` reads and writes.
- Frozen data lives in a data directory per area; each file starts with a
  comment that names its source (hand calculation, manual, construction or
  the legacy tree with commit and path).
- Test vector files are frozen data in the form of
  [vector files](../formal-verification.md#vector-and-result-files). When
  `KREPI_VECTOR_RESULTS` names a directory, the host tests of a component
  whose contract names its vector file write their outputs to
  `<domain>/<component>.results` below it, and still assert each output.
- Tests carried over from the legacy tree keep their expected values; a
  changed expectation is a behaviour change and is recorded in the porting
  record.

## Categories

Within a feature module, tests are grouped into submodules by category:

| Category | Content |
| --- | --- |
| `examples` | The numbered examples of the feature document, named `exN_...` |
| `properties` | Invariants that hold over generated or enumerated inputs |
| `boundaries` | Empty, degenerate and invalid inputs, limits, stale handles and rejected authority |
| `resources` | Budgets, deadlines, cancellation, teardown and reclamation |
| `receipts` | Expected fields of a receipt parsed from serial output; incomplete, replayed, weakened or misattributed receipts are rejected |
| `regressions` | Minimal reproductions of fixed defects, named after the defect |

A module may omit categories that do not apply.

## Independent evidence

A test establishes a property through a path independent of the code under
test: receipts parsed from serial output against fixed expected fields,
hand-written fixtures, values from hardware manuals and specifications,
negative mutations of valid inputs, test vectors taken from the legacy tree,
and formal proofs. A test never accepts an output because the code under test
produced it before. Metadata checks are not source checks, source checks are
not execution, and execution on QEMU is not execution on the board.

## Determinism and time

- Tests do not access the network and do not depend on the wall clock.
- Tests do not depend on CPU speed. Time slices, spin limits, timeouts and
  sampling windows are platform parameters with documented values for QEMU
  and for the Pi 5, never constants tuned on one machine.
- A test whose outcome depends on an interleaving drives that interleaving
  explicitly or runs in an environment that produces it; a fixed instruction
  count does not cover interleavings of preemption with system calls.
- Generated inputs use fixed seeds and a fixed number of cases; a failing case
  reports its seed and position, and a case that exposed a defect is added to
  `regressions` as a fixed input. The differential random tests draw their
  numbers from SplitMix64, a few lines in `xtask` with a test of its
  reference outputs, since a seed must give the same sequence for as long as
  it is kept and the generators of crates do not promise that across their
  versions. Their corpus in `verification/drt/` takes the place of
  `regressions`: short sequences cut from seeds, which every pull
  request replays ([corpus](../formal-verification.md#corpus)).
- Deadlines use generous bounds or an injected clock.

The host tools take their time slices, polling intervals and timeouts from a
`Timing` value of `tools/src/timing.rs`, which a caller chooses for the
platform it talks to; `cargo xtask serial-capture` takes the Pi 5 set, and
`cargo xtask qemu` and `cargo xtask qemu-boot` the QEMU virt set. The values
of both sets are those of the legacy tooling crate, which used the same
values on QEMU and on the board; the values for the Pi 5 have not yet been
measured against a board run of krepi.

| Field | Use | QEMU virt | Pi 5 |
| --- | --- | ---: | ---: |
| `reader_poll` | Longest wait of a serial port's reader thread for input before it looks at its stop flag | 100 ms | 100 ms |
| `request_transmit` | Longest transmission of one request of 1 to 128 bytes to a serial port, within the deadline of its session | 2 s | 2 s |
| `capture_slice` | Longest wait of a serial capture for input before it looks at its interrupt flag | 100 ms | 100 ms |
| `link_slice` | Longest wait of a serial link for output in one look: after its output ended, for the ready line and while it drains | 20 ms | 20 ms |
| `link_drain` | How long a serial link collects the output that follows a failure | 250 ms | 250 ms |
| `link_finish` | Longest final read of a finished serial link, until its output ends | 1 s | 1 s |
| `link_finish_slice` | Longest wait in one look of that final read | 50 ms | 50 ms |
| `guest_slice` | Longest wait of a guest's serial capture for output in one look: while it waits for an expected response, while it collects the diagnostics that follow a failure, and while `cargo xtask qemu` supervises QEMU | 100 ms | 100 ms |
| `guest_idle` | How long a guest's serial capture may keep receiving output at a phase boundary before the guest counts as not idle | 250 ms | 250 ms |
| `guest_finish` | Longest final collection of a guest's serial output once the guest has stopped, until its output ends, such as the collection of the rest of QEMU's output by `cargo xtask qemu` | 1 s | 1 s |
| `guest_finish_slice` | Longest wait in one look of that final collection | 50 ms | 50 ms |
| `stop_grace` | How long a stopped process may take to end after SIGTERM before it is killed | 1 s | 1 s |
| `kill_grace` | How long a killed process may take to end before its status is given up | 1 s | 1 s |
| `reap_poll` | Interval between two looks at whether a process has ended | 10 ms | 10 ms |

The unit tests of these tools wait at most 60 s for an event that they
expect, which only a failing test reaches, and pass sets of their own whose
bounds for an expected event are as long; a capture or a QEMU run that a
test ends by its byte limit, the end of its stream or of the process, or an
interrupt has a deadline of 120 s. No test bounds the time that a step
takes.

In the tests of `cargo xtask formal run`, a fake tool that hangs gets a
limit of 1 s, which only decides that it is stopped, and any other fake
tool a limit of 3,600 s. A fake tool that hangs sleeps for 30 s, and so does
a process that a test leaves behind in the group of a command that ends.
A test that waits for another command waits at most 60 s, and a fake tool
that waits for one looks 6,000 times, 10 ms apart, which takes a minute or
more; only a failing test reaches either bound.
The test of a stop signal waits at most 120 s for the gate that it starts
to reach its two commands, which only a failing test reaches, and 60 s for
the group of each to be gone; those commands sleep for 240 s. The test of
the reading of the free space reads every 10 ms and waits at most 60 s for
its third reading, which only a failing test reaches. In the tests of
`cargo xtask formal vectors`, a Lake stand-in that hangs gets a budget of
1 s, or 5 s when it hangs in a replay after its build, which only
decides that it is stopped, and sleeps for 30 s, and any
other a budget of 1,800 s or 3,600 s; the ignored replay with the pinned
Lean has 300 s. Each sleep is a small multiple of the bound of its test, so
that it outlasts every wait that a passing test makes.

In the tests of `cargo xtask check`, a step that the check is to cancel runs
a shell that starts a sleep of 240 s, writes the number of its process group
to a file and waits; the failing step of the test waits for these files
before it fails, so the test drives the interleaving. The check must
end within 10 s after the failing step, which only a check that waited for
such a sleep exceeds, and a step of these tests that waits for a file or for
the check to stop gives up after 60 s, which only a failing test reaches.
The test of a stop signal runs the check in a child process, the test
executable started again for that test alone with SIGHUP at its default
action, and waits at most 120 s for both of its lanes to run, which only a
failing test reaches. No other test bounds how long a step takes.

The process group of the `test` step holds Cargo and the test executables,
not the processes that tests start in process groups of their own. When the
check kills the step, as it does when the release lane fails or a stop
signal arrives, such processes outlive it: a sleep of the tests of the
check, `cargo xtask formal run` or `cargo xtask formal vectors` for up to
240 s.

## Fault cases

Faults and load are to be tested in four groups. The cases of a single
mechanism are the required counterexamples of its
[domain page](../domains/README.md) and the criteria in the requirements of
its components; the groups add what only the running system shows. No group is
complete yet: the stress tests, the restart of a service and every case of
devices and storage still have to be written.

### Domains and resources

The group covers illegal accesses and faults of processes, forged and stale
handles, revocation and exit, the clearing of pages and the exhaustion of
pages, quotas and object slots, with the control reserve of each object pool
left. Its cases are those of the pages [objects and
capabilities](../domains/objects-capabilities/README.md) and [memory and
address spaces](../domains/memory/README.md) and of their components. The group
is accepted on QEMU first, with processes that really execute at EL0, and then
again on the Pi 5.

### IPC and waits

Besides the cases of the page [IPC and waits](../domains/ipc-waits/README.md)
and of its components, such as races between timeout, cancellation and death,
cycles of calls and shared input that changes, stress tests keep many threads
calling, waiting and cancelling for a long time. Races between CPUs are tested
in the [environments](#environments) that show them.

### Scheduling and recovery

- Besides the cases of the page
  [scheduling and budgets](../domains/scheduling/README.md), a service dies,
  the root restarts it, and its clients connect to the new instance.
- One run reports the progress of the control paths, the single terminal state
  of each operation and the counts of the resources. A log that shows only the
  restart is no result.

### Devices and storage

The group covers these cases:

- a device raises interrupts without pause;
- the process of a driver dies while it holds grants of its device;
- a grant is revoked while DMA is in flight;
- a service crashes after it has written, before and after its commit;
- a client that does not know the result of its request connects again and asks
  for it.

A result with the devices of QEMU says nothing about those of the Pi 5.
Recovery from a loss of power is accepted separately, on the real medium.

## Performance measurements

krepi has no performance result yet, and none of the measurements below has
run. Performance is measured on the Pi 5; QEMU only shows that the measured
paths work.

Each result fixes and records:

- the board, its memory size, the firmware and the build;
- the frequency and the temperature of the CPU;
- the configuration of the caches and of the ASIDs;
- the counters and the method of sampling;
- the sizes of messages and queues, whether the receiver runs or sleeps, how
  the threads are placed on the CPUs, the permission checks on the path, and
  the cases that were measured;
- the calibration and the frequency of the cycle counter and of the monotonic
  clock. A tick of the timer is not a CPU cycle.

Target values are written into a versioned performance budget after the first
baseline measured on the board and before any optimization. A number without a
source is no target, and a threshold is not changed afterwards to hide a
regression.

### Communication

The baseline of communication measures, on one CPU, a call, a reply and the
round trip; several message sizes; putting data into a shared buffer, its
delivery, the wake-up and the completion; each with cold and with warm
caches. A comparison of copying with sharing gives both the same permission
checks and the same work.

### Interactive load

While computer algebra, plotting, Python and the compilation of proofs run in
the background, three times are measured: from an input to its presentation,
from a stop request to the terminal state, and that of saving a file. The
result gives the median, the 95th and 99th percentiles and the maximum, with
the throughput, the use of CPU and memory, the temperature or throttling and
the power conditions.

Each of these has a measurement point of its own: an input and its
presentation, the acknowledgement of a cancellation, the end of the
computation, the end of the reclamation, and the energy used under a sustained
load.

### Parallel speedup

Independent jobs, and a job that splits its own work, run on one, two and four
CPUs. The result gives the time and the throughput, the computed values with
their numerical errors, the total CPU time and the cost of synchronization.
The speedup is accepted for the services and the runtime together, and the
required checks of each component still have to pass. The measurement on the
Pi 5 uses the same load for each number of CPUs, and under full load it also
meets the target values of the [interactive load](#interactive-load).

## Dependencies

The test tooling takes general functionality from crates, as
[contributing](../../CONTRIBUTING.md#dependencies) requires. Each is pinned
to an exact version in the manifest of the crate that uses it:

| Manifest | Dependency | License | Purpose |
| --- | --- | --- | --- |
| `tools/Cargo.toml` | `clap` without default features, with `std`, `help`, `usage` and `error-context` | MIT OR Apache-2.0 | The command lines of `cargo xtask serial-capture`, `cargo xtask qemu`, `cargo xtask qemu-boot` and `cargo xtask symbolize`, defined with the builder, with their help, usage and error texts, which have no colour and are not wrapped to the terminal |
| `tools/Cargo.toml` | `libc` without default features | MIT OR Apache-2.0 | The terminal, lock and signal calls of the serial port transport, the signal that the process helpers send, and the pseudo-terminals, signals, file-size limits and child processes of the tests of the transport, the serial capture, the QEMU capture and runner and the process helpers |
| `tools/Cargo.toml` | `object` without default features, with `write_core` and `elf` | MIT OR Apache-2.0 | The ELF writer that lays out and encodes the test image around its instruction words: the ELF header, the program and section headers, the symbol table and the string tables |
| `tools/Cargo.toml` | `serde_json` without default features, with `preserve_order` | MIT OR Apache-2.0 | Report values, whose objects keep the order of their keys, and their JSON text, and the messages of Cargo from which `cargo xtask qemu-boot` takes the image |
| `tools/Cargo.toml` | `sha2` without default features | MIT OR Apache-2.0 | The SHA-256 digests in the report of the ELF fixture patching, in the report of `cargo xtask symbolize` and in the receipts of the serial capture, of `cargo xtask qemu` and of `cargo xtask qemu-boot`, the suffix of their run directories, and the build-id of the test image |
| `xtask/Cargo.toml` | `clap` without default features, with `std`, `help`, `usage` and `error-context` | MIT OR Apache-2.0 | The command lines of `cargo xtask check`, `cargo xtask image`, `cargo xtask suite`, `cargo xtask run-record`, `cargo xtask release-assets`, `cargo xtask usage`, `cargo xtask formal run`, `cargo xtask formal guard`, `cargo xtask formal toolchain-check`, `cargo xtask formal check`, `cargo xtask formal mutants`, `cargo xtask formal vectors`, `cargo xtask formal drt`, `cargo xtask formal canary`, `cargo xtask formal impact`, `cargo xtask formal merge`, `cargo xtask formal receipt` and `cargo xtask known-failures`, defined with the builder, with their help, usage and error texts, which have no colour and are not wrapped to the terminal |
| `xtask/Cargo.toml` | `libc` without default features | MIT OR Apache-2.0 | The process groups of the commands of `cargo xtask check`, `cargo xtask formal run`, `cargo xtask formal mutants`, `cargo xtask formal vectors` and `cargo xtask formal drt`: killing a command's group, finding whether any of its processes remain, seeing that a command has ended without collecting it, and the default disposition of `SIGCHLD` that this needs; finding whether SIGHUP is ignored when the run starts; and the effective user of the run, the bytes available on the file system of its run directory, at its start and every second during it, and the largest resident set of a process that it collected, which its receipt records |
| `xtask/Cargo.toml` | `serde` without default features, with `alloc` and `derive` | MIT OR Apache-2.0 | The types into which `cargo xtask formal toolchain-check` reads `verification/toolchain.json`, `cargo xtask formal check` reads `verification/targets.json`, `verification/axioms.json`, `verification/waivers.json`, the shard plan and the lanes, `cargo xtask formal run` reads `verification/targets.json`, `verification/qualification/cases.json`, `verification/extraction.toml`, `verification/statements.json`, `verification/axioms.json`, `verification/tcb.json`, `verification/waivers.json`, the shard plan and the `translation.json` that Aeneas writes, `cargo xtask formal guard` reads `verification/targets.json` and `verification/tcb.json` at two commits, `cargo xtask formal impact` reads `verification/targets.json` at two commits, the lists of survivors that `cargo xtask formal mutants` writes and `cargo xtask formal check` reads, the type into which the `subset` step of `cargo xtask check` reads its compile-fail cases, the types into which its `abi` step reads the inventory of the operations, the type into which `cargo xtask formal vectors` reads the `vectors` block of a contract, the record `images.json` that `cargo xtask image` writes and `cargo xtask suite` reads, the suites of `suites.toml`, the run and jobs that `cargo xtask run-record` reads, the run that `cargo xtask release-assets` reads, the data of a month that `cargo xtask usage` reads, the record of a step of `cargo xtask formal canary`, and the types of the receipt of `cargo xtask formal run`, which the canary and `cargo xtask formal merge` also read, and of the record of a merge, which `cargo xtask formal receipt` reads, and the entries of `known-failures.json`, which the test, release and formal steps of `cargo xtask check` read and `cargo xtask known-failures` writes |
| `xtask/Cargo.toml` | `serde_json` without default features, with `preserve_order` | MIT OR Apache-2.0 | The JSON text of the receipts of `cargo xtask check` and `cargo xtask formal run`, of the record of `cargo xtask formal merge`, which `cargo xtask formal receipt` reads, of `verification/open.json`, of the lists of survivors of `cargo xtask formal mutants`, of the record `images.json` of `cargo xtask image`, of the report of `cargo xtask suite` and of the record of `cargo xtask run-record`, reading `images.json` and the run and jobs of a record, reading the run, `images.json` and the check receipts that `cargo xtask release-assets` checks, the summary of `cargo xtask usage`, reading the output of `cargo metadata` in the `manifests` and `subset` steps, in `cargo xtask formal run` and in `cargo xtask formal check`, the messages of Cargo's build of the test executable of xtask in the `formal` step of `cargo xtask check` and of those of the kernel library in `cargo xtask formal drt`, the requests and responses of `cargo xtask formal drt` with the driver of the specification, and reading `verification/toolchain.json`, `verification/targets.json`, `verification/models.json`, `verification/qualification/cases.json`, `verification/statements.json`, `verification/axioms.json`, `verification/tcb.json`, `verification/waivers.json`, the shard plans `verification/shards.json` and that of the calibration target, the lanes `verification/lanes.json` and those of the calibration target, `verification/image-pin.json`, the `versions.json` of the proof-tool image, the Lake locks of the Aeneas Lean library and of `verification/`, the `translation.json` that Aeneas writes, the receipts that `cargo xtask formal merge` merges and the base records of the lanes that their comparator reads, the configurations of `lake comparator` that it writes, the messages that `lean --json` prints, the event of a pull request that `cargo xtask formal guard` reads, and the tool manifest, the Lake locks, the statement registry, the records of its steps and the receipts of its parts that `cargo xtask formal canary` reads and writes, the JSON text of `known-failures.json`, and the receipt of the check that `cargo xtask known-failures` reads |
| `xtask/Cargo.toml` | `syn` without default features, with `full`, `parsing` and `visit` | MIT OR Apache-2.0 | Parsing the source files of the kernel workspace for the inventory of `cargo xtask formal check` and for the `subset` step of `cargo xtask check`, walking their items and reading their attributes, paths and tokens, walking the bodies of the functions of a target for the source mutants of `cargo xtask formal mutants`, the crate attributes of the library of the root package of the kernel workspace for the `manifests` step and `cargo xtask formal run`, and in a unit test of the check the Rust files of every workspace for the names of the slow tests |
| `xtask/Cargo.toml` | `proc-macro2` without default features, with `span-locations` | MIT OR Apache-2.0 | The token type under `syn`, whose span locations give the line of each problem that the `subset` step reports and the point of each source mutant of `cargo xtask formal mutants`, the tokens with their lines that the `abi` step of `cargo xtask check` compares, and the tokens in which a unit test of `xtask` finds the references between its parts |
| `xtask/Cargo.toml` | `signal-hook` without default features | MIT OR Apache-2.0 | The handler that lets SIGINT and SIGTERM, and SIGHUP unless it is ignored, stop `cargo xtask check`, `cargo xtask formal run`, `cargo xtask formal mutants`, `cargo xtask formal vectors` and `cargo xtask formal drt`; the emulation of their default action with which the formal commands then end, whereas the check exits with 128 plus the signal number; and the names of the signals in the output of the check |
| `xtask/Cargo.toml` | `sha2` without default features | MIT OR Apache-2.0 | The SHA-256 digests of the images that `cargo xtask image` writes into `images.json` and that `cargo xtask suite` checks before it boots them and `cargo xtask release-assets` before it writes them into `SHA256SUMS`, and of the receipts and transcripts of its runs, of the Aeneas patch and the Lake lock that `cargo xtask formal toolchain-check` compares with `verification/toolchain.json`, and of the output files of the commands of `cargo xtask formal run`, `cargo xtask formal mutants` and `cargo xtask formal vectors`, of the requests of `cargo xtask formal drt`, of the receipt that a list of survivors names, the Lean files that Aeneas writes in the former and the `versions.json` of the proof-tool image, of each receipt that `cargo xtask formal merge` is given, and of the Lean archives, the channel manifest and the Lake lock of Aeneas main, which `cargo xtask formal canary` writes into the derived tool manifest |
| `xtask/Cargo.toml` | `tar` without default features | MIT OR Apache-2.0 | Unpacking the tar archive of the gate inputs that `git archive` writes for `cargo xtask formal run` and `cargo xtask formal mutants` |
| `xtask/Cargo.toml` | `time` without default features | MIT OR Apache-2.0 | The calendar dates that `cargo xtask formal check` requires of the expiry of each waiver of `verification/waivers.json`, and the UTC date of the Unix time of the host's clock on which the qualification job of `cargo xtask formal run` and `cargo xtask formal merge` judge whether a waiver holds, and `cargo xtask formal receipt` whether the waivers that a record used still hold |
| `xtask/Cargo.toml` | `toml` without default features, with `parse` and `serde` | MIT OR Apache-2.0 | Reading the Cargo manifests and configuration files, `suites.toml`, `toolchains.toml`, `rust-toolchain.toml`, Charon's `rust-toolchain`, `verification/extraction.toml`, the compile-fail cases of the `subset` step, the inventory of the operations, `kernel/abi/inventory.toml`, in the `abi` step, the `vectors` blocks of the contracts, the `lakefile.toml` of each Lake project, whose keys the `lean` step checks, and Charon's `charon/Cargo.toml` and the channel manifest of a nightly that `cargo xtask formal canary` reads |
| `xtask/Cargo.toml` | `walkdir` | MIT OR Unlicense | The listing of the tool installation that `cargo xtask formal run` takes at the start and at the end of a phase and of the run, without following symbolic links, the listing of the build of a target before its first mutant and after its last, and the copies of the package and of that build for each of its mutants, and of the kernel workspace and of the build of the driver for `cargo xtask formal drt`, the copy of the built modules of a lane into the stage in which its comparator run prints the premises, the hand-written Lean files whose imports `cargo xtask formal run` reads, and the listing of the sources of `xtask` in which a unit test finds the references between its parts |
| `xtask/Cargo.toml` | `yaml-rust2` without default features | MIT OR Apache-2.0 | The YAML event parser of the `workflows` step, and the YAML loader with which that step reads the actions that the steps of a workflow use, `cargo xtask run-record` reads the limits of the jobs of a workflow and the unit tests of the check read the committed workflows, and the YAML emitter with which a unit test of the check compares the steps of the lane, shard, merge and mutants jobs of the two formal workflows |

No test has a development dependency yet. Development dependencies are added
only when a test category needs them, are pinned to an exact version and are
listed here with their purpose.
