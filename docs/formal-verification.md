# Formal verification

Selected kernel functions are to be proved correct in Lean 4. Charon extracts
the actual Rust source of the kernel, Aeneas translates the extraction into
Lean definitions, and handwritten Lean proofs show that those generated
definitions satisfy independently written specifications. The organization
follows the one used for the CAS project, adapted to an operating-system
kernel.

A proof covers exactly the functions and statements registered for it. Code
outside a registered target is unverified, and a theorem says nothing beyond
its statement: the items under [trusted boundary](#trusted-boundary) remain
assumptions, and a refinement proof of Rust code says nothing about timing,
the compiled binary or concurrent execution unless a separate layer proves it.

## Status

The registries `verification/targets.json`, `verification/models.json` and
`verification/legacy.json` exist, and so do the open obligations
`verification/open.json`, the statement registry
`verification/statements.json`, the registry of library axioms
`verification/axioms.json`, the registry of the trusted base
`verification/tcb.json` and the waiver record `verification/waivers.json`
([waivers](#waivers)). Twelve specifications are registered: those of the
device-tree, page-tables, objects, context, budget-ledger, capabilities,
ipc, waits, dispatch, creation, vm and lifecycle components, with their
statements, all proved.
The dispatch component has two planned targets, `dispatch` and `loader`,
whose three roots exist; the creation component one, `creation`, whose nine
roots exist; and the lifecycle component one, `lifecycle`, whose ten roots
exist ([specifications](#specifications)). The planned target
`address-space` extracts the code of the address-space component, which has no
specification yet. Nine formal targets, `fdt`, `page-tables`, `objects`,
`context`, `budget-ledger`, `capabilities`, `ipc`, `waits` and `vm`, refine the
code of the first eight components and of the vm component against theirs
([proof targets](#proof-targets)); no model, library axiom, trusted item or
waiver is registered. The pinned tools
exist: the tool manifest `verification/toolchain.json`, the reviewed Aeneas
patch, the recipe of the image that holds the tools, the workflows that build
and publish it, the pin of the published image,
`verification/image-pin.json`, and `cargo xtask formal toolchain-check`,
which checks the manifest against the Aeneas and Charon sources
([tools](#tools)). `cargo xtask formal run` exists as the proof gate ([gate
run](#gate-run)): it takes a snapshot of the gate inputs, exports them,
applies their rules, runs its phases and writes a receipt. Its phases are the
[qualification](#qualification) of the tools on the code shapes of the
qualification crate, with the three proofs about them; the extraction of the
[proof targets](#proof-targets), the nine formal targets of the kernel; the
[base round](#base-round), which builds, audits and replays krepi's own Lean,
divided between the qualification job and the [lanes](#lanes): the
qualification proofs and the definitions that they use, the specifications of
the device tree, of the page tables, of the object table, of the context, of
the budget ledger, of the capability tables, of the IPC component, of the
waits component and of the vm component with their properties, their tests, the
theorems that witness them and the refinement proofs of the nine targets, and
the specifications of the dispatch component, of the creation component and of
the lifecycle component with their properties, their tests, their witnesses and
the proofs of their statements; and the targets, which build and
audit the proofs of each target in a stage of its own and then build each of
its registered [mutants](#mutants) in a stage of its own, which its proofs must
reject. On a pull request, a first phase records the [guard](#guard), which
`cargo xtask formal guard` runs on its own. With `--shard`, `cargo xtask formal run` runs one part of the gate,
the qualification job, a lane, whose base run `--comparator` follows with
its [comparator](#comparator), or the part of one formal target, and
`cargo xtask formal merge` combines the receipts of the parts of a commit
into the conclusion of the whole gate and of its three hard gates, the
axiom audits, the replay of `leanchecker` and the comparator, with the
[waivers](#waivers) that hold ([shards and merge](#shards-and-merge)); CI
runs the gate as these parts and merges them ([CI job](#ci-job)). `cargo
xtask formal receipt` says whether the record of a merge is current for
the checkout, and whether it is fresh ([current and fresh
records](#current-and-fresh-records)). The [calibration
target](#calibration-target), a crate with the shapes of the first kernel
targets and its proofs, runs through the same phases with `cargo xtask
formal run --calibration`, in the workflow `formal calibration` too.
`cargo xtask formal mutants` generates the source mutants of a target and
writes the list of those that survive ([source mutants and
survivors](#source-mutants-and-survivors)). `cargo xtask formal check`
holds the inventory of the production functions of the kernel workspace
against the targets and the open obligations ([legacy inventory and
admission](#legacy-inventory-and-admission)), and `cargo xtask formal
vectors` compares a component's frozen test vectors through its
specification with the results of its host tests ([test
vectors](#test-vectors)); the formal step of `cargo xtask check` runs
both, the second in the pinned image ([vectors in CI](#vectors-in-ci)).
`cargo xtask formal impact` lists the targets that a change affects
([commands](#commands)). A weekly toolchain canary runs the gate with the
tools of Aeneas main through the steps of `cargo xtask formal canary` and
records what they would break ([toolchain canary](#toolchain-canary)). The
nine targets prove that the code of the device-tree, page-tables, objects,
context, budget-ledger, capabilities, ipc, waits and vm components refines
their specifications, under the premises of their proof paths. For seven of
the ten roots of ipc that is also under
[assumptions](domains/ipc-waits/ipc/proof.md#assumptions) on the functions
of the waits and scheduler components that they call: five that the target
takes as [premises](#premises) from the target `waits`, and three that no
theorem proves. The cases taken from the CAS project expect what the
pinned tools give; for 27 of them this differs from the expectation recorded
with the earlier Charon and Aeneas, and each such change is explained
([qualification](#qualification)). CI runs the gate in the pinned image
when the label `full-check` is added to a pull request to `main` whose
change affects it, on a manual run of `main` and once a week, as the
qualification job, a job for each lane, a part for each formal target and
their merge; four jobs judge the conclusion and each hard gate in the
record of the merge, and with `formal fast` and `formal guard` they are
the six checks of the gate, which the rules of `main` require. On a push
to `main`, a job reviews the record of the merged head ([CI
job](#ci-job)). Everything else on this page is planned: further
specifications and targets, the concurrent proofs and release declarations.
The specifications and targets are set up by porting the tooling of the CAS
project and the prototype tree, and this page changes with them. Of the
kernel, only the code of those nine components is proved; the rest is open
obligations ([legacy inventory and
admission](#legacy-inventory-and-admission)).

Proofs of the prototype are proofs about that code.
They do not carry over: a module taken into krepi is proved again against the
contract of its component here.

## Proof layers

The final goal is a reproducible argument of functional correctness and
security for a declared configuration of the privileged kernel. The argument
is built in layers, and each layer connects to real objects of the next.

| Layer | What it proves | What it must connect to | What it does not give |
| --- | --- | --- | --- |
| Requirements and security specification | Subjects, rights, objects, observations, budgets, failure and termination | The ABI and service requirements, the threat model and the supported configurations | Adequacy of the specification, which review decides |
| Abstract state machine | Transitions of processes and threads, capabilities, IPC, waits, resources and scheduling | Independently defined state, invariants, permitted actions and environment assumptions | A finite enumeration of states is not a proof over every trace |
| Sequential implementation refinement | The Charon/Aeneas translation of the production Rust refines the state machine | The same production source, machine integers, error paths and failure behaviour | The compiler, unextracted wrappers and concurrent execution |
| Composition | Construction, identity lookup, snapshot and write-back, transaction commit, system-call paths | Real call relations, frame properties, counts and references, global invariants | One module's proof does not order or make atomic a path across modules |
| Concurrency | Per-CPU state, shared transactions, publication, cancellation, invalidation and reclamation | The actual locks, atomics and IRQ paths with their linearization points | A sequential model with exclusive `&mut` access says nothing about weak memory |
| Architecture and binary | `unsafe` boundaries, assembly, context, page tables, caches and TLBs, the delivered image | The fixed CPU, ISA, compiler flags, link layout and the exact binary | QEMU or board runs are not a proof of machine semantics |

The sequential value semantics of Aeneas does not cover atomics, `unsafe`
code or assembly. Those layers need a method chosen for the real primitives,
and every connection that is not proved stays an open obligation. An item is
never moved into the trusted boundary to close a gap.

### Composition conditions

A proof about one function does not yet prove the path that calls it. A
composition proves a path only when both of these conditions hold as well,
and otherwise the path keeps its open obligation:

- For every call, the conditions under which the callee returns and does not
  panic, for example at an `unwrap`, an `expect` or a `debug_assert!`, are
  stated, and the proof of the caller establishes them.
- The invariants on which the path relies are preserved by every action that
  its environment may take meanwhile: other components, other CPUs, devices
  and the firmware. An action that can break an invariant is excluded by an
  argument, not by leaving it out.

### From sequential to concurrent proofs

The sequential proofs are written so that the proofs for several CPUs only add
the connection to locks and publication and rewrite no sequential conclusion. A
specification therefore states a change of shared state as a transaction that
only the holder of the token of that state executes
([multicore by design](architecture.md#multicore-by-design)). On one CPU the
only executor holds every token; on several CPUs it remains to prove that the
real locks provide it. The protocols of ownership, of budget accounts and of
reclamation keep apart what has not been requested, what is in flight and
what is complete.

The concurrent proofs (planned) then show, for the code that runs:

- the guards of the real locks give the exclusive access that a token stands
  for;
- the real atomics and barriers give the publication that the protocols
  assume
  ([synchronization and memory order](conventions/smp.md#s2-synchronization-and-memory-order));
- no IRQ path takes a lock that provides a token which the code it interrupted
  may hold;
- scheduling, cancellation, budget lending, TLB invalidation and the reuse of
  pages and objects, as the kernel performs them, are steps of the protocols.

Each lock primitive is also checked by itself under weak memory (planned).
Before a proof reaches into atomics, `unsafe` code or assembly, the real
primitives are tried with the candidate tools, both their extraction and
their semantics, and the model of the architecture and its memory and the
method of proof are chosen so that their results can be checked. A layer may
be proved with another tool; its result still has to come with an explicit
correspondence to the contract of the layer above.

## Layout

| Path | Content | Status |
| --- | --- | --- |
| `verification/toolchain.json` | The tool manifest: Lean, the Aeneas source commit with its reviewed patch and the Lake lock of its Lean library, Charon, the Rust nightly used by Charon, opam and GMP, with the downloads of each host ([tools](#tool-manifest)) | Present |
| `verification/tooling/` | Reviewed tool patches, named by the manifest, and their license texts | Present |
| `verification/image/` | The recipe of the image that holds the pinned tools, the list of its third-party notices, and the check of the built image as a user other than root ([image](#image)) | Present |
| `verification/image-pin.json` | The published image that the CI jobs of the gate and the formal step of `cargo xtask check` run, by its digest ([image pin](#image-pin)) | Present |
| `verification/lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The Lake project of the hand-written Lean and of the generated definitions, with the Lean toolchain and the packages of the Lake lock of the Aeneas Lean library ([qualification](#qualification)), the library `KrepiRoot` of the root module that the [base round](#base-round) writes, and the executable `krepiDrtObjects` of the [driver](#driver) of the differential random tests of `objects` | Present |
| `verification/extraction.toml` | How Charon compiles each extracted crate ([extraction](#extraction)) | Present |
| `verification/Krepi/Spec/` | Specifications written from requirements, registered in `targets.json`; a component with a directory below [subject domains](domains/README.md) describes its own in the `specification.md` there, where it has one | Present |
| `verification/Krepi/SpecProperties/` | The invariants and the cross-cutting properties of the specifications, stated on them as statements ([specifications](#specifications)) | Present |
| `verification/Krepi/SpecTests/` | The specification tests, stated as statements, the builders of their inputs and the replay of the frozen test vectors of each component ([test vectors](#test-vectors)), and the driver of the [differential random tests](#differential-random-tests) of `objects` with its self-tests | Present |
| `verification/Krepi/Statements/` | Statements: the propositions that registered theorems prove, and for the IPC, waits and vm components theorems that witness that the premises of their refinement hold together ([statements and proofs](#statements-and-proofs)) | Present |
| `verification/Krepi/Proofs/` | Proofs of statements and refinement proofs of production targets; the only directory of the Lake project outside the statement side ([statements and proofs](#statements-and-proofs)) | Present |
| `verification/Krepi/Models/` | Lean models of items that proofs reach without extracting them, and their differential check | Planned |
| `verification/Krepi/Qualification/` | Proofs about the qualification shapes | Present |
| `verification/Krepi/Qualification/Models/` | Definitions that the reviewed external declarations of three qualification cases use; they are not models ([qualification](#qualification)) | Present |
| `verification/externals/<Module>/` | Reviewed external declarations of a target or a qualification case (`FunsExternal.lean`, `TypesExternal.lean`), named by its `models` field | Present for qualification cases |
| `verification/targets.json` | The proof target registry | Present |
| `verification/shards.json` | The shard plan: for the qualification, for each lane and for each part of a target, the disk peak, the seconds and the cgroup memory peak that a run of CI measured, with the run and its commit; the disk guard of a run reads it ([shard plan and disk guard](#shard-plan-and-disk-guard)) | Present |
| `verification/lanes.json` | The lanes: the components and the shared hand-written modules of each lane of the base round, with its registered budget ([lanes](#lanes)) | Present |
| `verification/models.json` | The model registry ([models](#models)); `cargo xtask formal check` refuses a registered model | Present, empty |
| `verification/statements.json` | The statement hash, and each statement with its theorem and state ([statements and proofs](#statements-and-proofs)) | Present |
| `verification/axioms.json` | The axioms of the Aeneas Lean library that target theorems may use, each with its source and reason ([base round](#base-round)) | Present, empty |
| `verification/tcb.json` | Items of the trusted base: native decisions and patterns of generated axioms, whose classification comes later ([base round](#base-round)) | Present, empty |
| `verification/waivers.json` | The waiver record: each waiver of registered targets with its reason, scope, expiry and author ([waivers](#waivers)) | Present, empty |
| `verification/legacy.json` | Kept empty: production functions without a proof are listed in `open.json` ([legacy inventory and admission](#legacy-inventory-and-admission)) | Present, empty by design |
| `verification/open.json` | The open obligations of the production code, generated from the `Open obligations` tables of the contracts of the components ([legacy inventory and admission](#legacy-inventory-and-admission)) | Present |
| `verification/qualification/` | A small crate of code shapes and their expected tool outcomes (`cases.json`) | Present |
| `verification/qualification/calibration/` | The [calibration target](#calibration-target): a workspace with a root package and a member, its Lake project with its statements and proofs, its registries, shard plan and lanes, and the lists of survivors of its source mutants in `mutants/` | Present |
| `verification/mutants/` | The list of survivors of the source mutants of each target that has one, `<target>.json` ([source mutants and survivors](#source-mutants-and-survivors)) | Present for `fdt`, `page-tables`, `objects`, `context`, `budget-ledger`, `capabilities`, `ipc`, `waits` and `vm` |
| `verification/vectors/` | The frozen test vectors of the components whose contracts name them, one file for each component ([test vectors](#test-vectors)) | Present |
| `verification/drt/` | The corpus of the differential random tests of each component that has them, `<component>/corpus.txt`: short sequences cut from seeds, each of which keeps an answer, a negative, a difference or a mutant that it shows ([corpus](#corpus)) | Present for `objects` |
| `xtask/src/common/` | What the gate and the other commands of `xtask` share, such as the scan of the kernel sources and the handling of the stop signal and of process groups ([source layout](architecture.md#source-layout)) | Present |
| `xtask/src/formal/` | The commands of `cargo xtask formal` but `drt` | `toolchain-check`, `run`, `guard`, `check`, `mutants`, `vectors`, `canary`, `impact`, `merge` and `receipt` present |
| `xtask/src/krepi/` | What is of this repository alone: the layouts and edge rules that the gate takes, the names of the qualification cases, and the command `drt` | Present |

The registries `targets.json`, `shards.json`, `lanes.json`, `models.json`,
`statements.json`, `axioms.json`, `tcb.json` and `waivers.json` have a
`schema` and the fields that this page gives. One that has another schema, a
field that is not among them or a field given twice, of which a reader of
JSON may keep the last alone, is refused wherever it is read; of
`models.json` this holds down to its list, which is empty for now.

Generated Lean, extraction outputs, logs and receipts go to the ignored
`artifacts/formal/` directory, and the Lake build directory
`verification/.lake/` is ignored as well. Each run of the gate has a
directory `artifacts/formal/runs/<id>/`, where `<id>` is the Unix time of
its start, its process number and a count: `receipt.json`, or
`base.json` for the base run of a lane
([shards and merge](#shards-and-merge)), `logs/` with
the two output files of each command, and `work/` with the export of the
gate inputs, the home and temporary directories of the tools; in
`cases/`, the extraction and the Lake stage of each qualification case; in
`targets/<name>/`, the extraction of each target that the run extracts
in `extract/` and its stage in `stage/`, with the root module, the audit
file and the range printer `Ranges.lean` of a selected formal target, and
the copied package, the extraction, the stage and the home and temporary
directories of each registered mutant in `mutants/<mutant>/`, removed once
it is concluded unless the run keeps its work directory; in
`mutants/<target>/`, those of each source
mutant of a run of `formal mutants`, removed once it is judged; in `base/`, the stage of the base
round with the root module `Krepi.lean` that the run writes, its audit
file `Audit.lean` and its heartbeat copies in `.heartbeats/`, and
`mktree`, the input of
`git mktree` for the statement hash of the round; and `mktree`, the same
input for the guard phase. The
root module is written only there, never in the checkout. Generated
definitions are never edited.

At its end, after the second snapshot, a run of `cargo xtask formal run` or
`cargo xtask formal mutants` removes `work/`, so that its directory keeps
its receipt and `logs/`; with `--keep` it keeps `work/`, as
[editing proofs](#editing-proofs) needs. A work directory that cannot be
removed, or whose removal ends after the deadline of the closing steps, is
a tool failure of the run. A stop signal ends a run without a receipt and
with its work directory, unless the signal arrives once the run has
started to remove it. During a run, the Cargo target directory of each
extraction is removed when the extraction ends, and the LLBC file and the
output of Aeneas of a qualification case, also those of each of its
parts, once the case is concluded, unless the run keeps its work
directory.

A comparison of `cargo xtask formal vectors` has a run directory too,
without a receipt, and keeps all of it: `logs/`, and in `work/` the
home and temporary directories, its stage, and the vector file and the
result file of each replay; the host tests write their result
files below `artifacts/formal/vectors/` ([test vectors](#test-vectors)).
A run of `cargo xtask formal drt` has one as well and keeps all of it:
`logs/`, and in `work/` the copy `kernel/` of the kernel workspace with
the implementation mutant and its target directory `kernel-target/`, the
stages of the two drivers, `stage/` and `stage-spec/`, the requests
`requests` and the responses `kernel.responses` and `mutant.responses` of
the host side, and with `--build-corpus` the last candidate of the corpus,
`candidate`, and its responses `candidate.responses`; with `--image` the
container has its own for the stages, the requests and the responses
([comparison and negatives](#comparison-and-negatives)).
The jobs of the toolchain canary keep their trees, downloads and records
below `artifacts/canary/`, the parts that its verdict reads below
`artifacts/canary/parts/`, and their image builds, as the image workflows
do, below `artifacts/image/` ([toolchain canary](#toolchain-canary)).
`cargo xtask formal merge` writes its record and summary to
`artifacts/formal/merge/` ([shards and merge](#shards-and-merge)), where
`cargo xtask formal receipt` reads the record by default
([current and fresh records](#current-and-fresh-records)). In CI,
the jobs of the gate pack the `logs/` of their runs into
`artifacts/formal/logs.tar.gz`, and the merge job downloads the artifacts
of the parts below `artifacts/formal/parts/`: a single artifact into that
directory itself, several each into a directory of its own.

## Tools

The proof tools have one set of pinned versions for two hosts:
`linux-aarch64`, where CI runs them in a container image on a GitHub-hosted
`ubuntu-24.04-arm` runner, and `darwin-arm64`, where a local installation
serves development. Only runs in the image produce evidence. Aeneas and
Charon are built from source; their released binaries are not used.

| Tool | Pin |
| --- | --- |
| Lean | A release archive for each host, by SHA-256; it provides `lean`, `lake` and `leanchecker` |
| Aeneas | A source commit, built with the reviewed patch in `verification/tooling/`; its Lean library is built with the Mathlib commit of its Lake lock |
| Charon | The commit that Aeneas names in its `charon-pin` |
| Rust | The nightly that Charon names in its `rust-toolchain`, installed with rustup, with the standard library for `aarch64-unknown-none` beside the host's |
| opam and OCaml | An opam binary for each host, by SHA-256, a commit of the opam package repository and an OCaml compiler package; they build Aeneas |
| GMP | A source archive, by SHA-256, built on each host |

The patch keeps its Apache-2.0 notice; the license text is
`verification/tooling/LICENSE-Apache-2.0`. Any change of a tool version,
patch or pin requires a new image ([changing a tool](#changing-a-tool)) and a
passing qualification.

### Tool manifest

`verification/toolchain.json` has schema version 1. Its sections pin what
both hosts share; `hosts` holds what differs between them.

| Field | Content |
| --- | --- |
| `schema` | `1` |
| `lean` | `toolchain` as `lean-toolchain` files name it, and `version` and `commit` as `lean --version` prints them |
| `aeneas` | `source_url` and `commit`; `patch`, the repository path of the reviewed patch, and its `patch_sha256`; `patch_origin`, the source, SHA-256 and changes of the version the patch was ported from; `lake_manifest_sha256`, the SHA-256 of `backends/lean/lake-manifest.json` at the commit, and `mathlib_commit`, the Mathlib commit that this lock pins |
| `charon` | `source_url`, `commit`, and `version` as `charon version` prints it |
| `rust` | `toolchain`, the rustup name of the nightly; `rustc_commit`; `manifest_url` and `manifest_sha256` of the dated channel manifest; the rustup `components` and the further `targets` to install; `rustup`, the version of rustup, and `rustup_source_url` and `rustup_commit`, the source of that version, from which the image takes rustup's license texts |
| `opam` | `version`; `repository_url` and `repository_commit` of the opam package repository; `compiler`, the compiler package of the switch |
| `gmp` | `version`, and `url` and `sha256` of the source archive |
| `hosts` | One column each for `linux-aarch64` and `darwin-arm64`, described below |

A host column holds:

- `locale`, the locale of the tools;
- `prefix`, the directory of the installation, laid out as the image lays out
  `/opt/krepi-formal`: that path itself on `linux-aarch64`, and on
  `darwin-arm64` `artifacts/formal/tools`, relative to the repository root,
  where a symbolic link may point to an installation outside the checkout;
- `url` and `sha256` of the Lean archive (`lean`), the opam binary (`opam`)
  and `rustup-init` (`rustup_init`);
- on `darwin-arm64` only, `version`, `url` and `sha256` of the pkgconf
  source archive (`pkgconf`), built on that host because its OCaml switch
  needs a `pkg-config`; the image build takes `pkg-config` from the Ubuntu
  archive;
- `switch_export_sha256`, the SHA-256 of what `opam switch export --full`
  writes for the switch built on that host, or `null` until a build on that
  host has produced it.

### Tool checks

`cargo xtask formal toolchain-check --aeneas DIR --charon DIR` checks the
manifest against a checkout of Aeneas, a checkout of Charon and the patch in
the repository, prints one line per check and fails when any check fails:

- each checkout is at its pinned commit;
- the pinned Lean toolchain is the one that Aeneas names in
  `backends/lean/lean-toolchain`, the pinned Charon commit the one in
  Aeneas's `charon-pin`, and the pinned nightly the channel of Charon's
  `charon/rust-toolchain`;
- the pinned Lean toolchain is that of the pinned Lean `version`, and the
  Lean archive of each host belongs to that release, so that the Lean the
  image installs is the Lean that Aeneas names;
- the patch has the pinned SHA-256;
- Aeneas's `backends/lean/lake-manifest.json` has the pinned SHA-256 and
  pins the pinned Mathlib commit;
- the Rust targets include `aarch64-unknown-none`, the extraction triple of
  the kernel, which is not the target of the kernel images
  ([extraction](#extraction));
- the manifest has exactly the two host columns, each with a UTF-8 locale, a
  prefix without `.` or `..` components, `/opt/krepi-formal` on
  `linux-aarch64`, and a `switch_export_sha256` that is `null` or a SHA-256
  in lowercase hexadecimal.

The image build runs it before its first expensive step. Its unit tests run
in `cargo xtask check`, together with a test that the committed manifest
passes the checks that need no checkout and that the committed patch has the
pinned SHA-256.

### Image

`verification/image/Dockerfile` builds the image in stages from an Ubuntu
base image pinned by digest; `verification/image/recipe.sh` holds the shell
functions of its steps. Its default build context is `verification/`, and
the named contexts `aeneas-src` and `charon-src` are the checkouts that the
tool checks have accepted, Charon's with its submodules. The steps

- download the Lean archive, `rustup-init`, the channel manifest, the opam
  binary and the GMP source archive over HTTPS and check each against its
  pinned SHA-256, and fetch the opam package repository and rustup's source
  at their pinned commits;
- install the nightly with a rustup whose self-update is turned off, check
  the version and commit that rustup reports, check the SHA-256 of the dated
  channel manifest, and check that the manifest and the installed `rustc -vV`
  name the pinned rustc commit;
- check the SHA-256 of the patch and of the Lake lock of the Aeneas Lean
  library and the Mathlib commit of the lock again, apply the patch, and
  build the library with Mathlib from the Mathlib cache;
- build GMP, the OCaml switch, Aeneas and Charon from source, check that
  Charon's submodules are at the commits that Charon records, check the
  versions that Lean and opam report against the manifest, and, once the
  `linux-aarch64` column pins it, check the SHA-256 of the switch export.

Two kinds of download have no pin of their own. Cargo fetches the crates that
Charon uses from crates.io and Git and checks them against the checksums and
commits of Charon's `Cargo.lock`. `lake exe cache get` takes Mathlib's build
cache from Mathlib's cache service for the Mathlib commit of the pinned Lake
lock, and Lake clones the packages of the lock at the commits that it names.

The `leantar` of the Lean toolchain unpacks the cache. It writes a hash whose
16 digits are all decimal without its leading zeros. Lake accepts a hash of
16 digits only: it computes any other again and writes the file, so a build
that needs such a module fails for a user who cannot write the installation.
After the build of the library, `pad_hashes` of the recipe restores the
zeros. It fails the image build when any other hash file holds anything but
16 hexadecimal digits, and when there is no hash file.

The final stage holds the tools only, below `/opt/krepi-formal`:

| Path | Content |
| --- | --- |
| `lean/` | The Lean toolchain |
| `bin/` | `aeneas`, `charon` and `charon-driver` |
| `backend/` | The patched Aeneas Lean library, built, with Mathlib and its other Lake packages in `.lake/packages` |
| `rustup/`, `cargo/` | The rustup and Cargo homes with the nightly |
| `versions.json` | What the build observed: `lean` (`version`, `commit`, `sha256`), `aeneas` (`commit`, `patch_sha256`, `version`, `lake_manifest_sha256`, `mathlib_commit`), `charon` (`commit`, `version`, and the commit of each path in `submodules`), `rust` (`toolchain`, `rustc_commit`, `manifest_sha256`, `rustup`, `rustup_commit`, `rustup_init_sha256`, `components`, `targets`), `opam` (`version`, `sha256`, `repository_commit`, `ocaml`, `switch_export_sha256`), `gmp` (`version`, `sha256`), the Ubuntu versions of bubblewrap and Git (`apt`) and the base image (`base_image`) |
| `opam-switch.export` | The switch that built Aeneas, as `opam switch export --full` writes it |
| `notices/` | The third-party license texts that its `README` lists, and the GMP source archive |

GMP's shared library is in `/usr/local/lib`; bubblewrap, Git and `time` come
from the Ubuntu archive. The source trees, the opam switch and the build
directories stay in the build stages. Everything below `/opt/krepi-formal`
belongs to root; every user can read it and search its directories, and no
user but root can write it. The stage that installs a tree or a file makes
it readable by all and writable by none (`chmod -R a+rX,a-w`, or
`install -m 0555` for the programs in `bin/`); this also covers the build
outputs of Mathlib and of the packages it depends on, which
`lake exe cache get` unpacks readable by their owner only. The directories
that hold the trees can be written by root alone. So the tools run as any
other user, and that user cannot change the installation. The image sets no
user: whoever runs it chooses one. CI runs every container of the gate as
the runner's own user, which is not root, without capabilities, new
privileges or a network, with an init process, on a read-only root file
system with a temporary `/tmp`, and with the checkout mounted at its path
on the runner ([CI job](#ci-job)).

The build fails when a component that `notices/README` lists has no license
text, and also when one of the packages below has none:

- each crate that Charon links for the host, that is the crates from
  registries and Git repositories that its normal and build dependencies
  reach: the license files of the crate, or for a crate from Git without
  any, of its repository. A crate that ships no license file gets the
  standard texts of the licenses that it declares, which the Rust toolchain
  ships, and a note that says so;
- each submodule of Charon, such as MiniRust;
- each package of the opam switch that has a source: the license files that
  it installs, or else those of its source as `opam source` fetches it. A
  package without a source, such as a `base-` or `conf-` package, holds no
  code;
- each package of the Lake lock of the Aeneas Lean library.

### Image pin

`verification/image-pin.json` names the published image that the CI jobs of
the gate ([CI job](#ci-job)) and the formal step of `cargo xtask check` run.
It has schema 1:

| Field | Content |
| --- | --- |
| `schema` | `1` |
| `repository` | The repository of the image in the registry, without a tag or a digest |
| `digest` | The digest of the image: `sha256:` and 64 lowercase hexadecimal digits |
| `revision` | The commit of `main` from which `formal image publish` built and published the image, for readers; nothing checks it. Where that commit has a candidate, the image has the pins of the candidate and not those of its `verification/toolchain.json` ([changing a tool](#changing-a-tool)) |

The file lies outside `verification/image/` and the other paths that start
the image workflows, so changing it builds and publishes no image, and the
image does not contain it. It has these readers:

- `.github/workflows/formal.yml`, `formal-measure.yml` and
  `formal-calibration.yml` name the image as `<repository>@<digest>` in
  their variable `IMAGE`, which every container of these workflows runs,
  after a pull that takes the image by that digest.
- The formal step of `cargo xtask check` reads the pin of the checkout,
  fails unless it has schema 1, a repository without a tag or a digest, a
  digest and a revision, and runs its containers on
  `<repository>@<digest>` with `--pull never`
  ([vectors in CI](#vectors-in-ci)). Each job that runs the formal step,
  the job `formal step` of `check.yml` and the check jobs of `full.yml`,
  `nightly.yml` and `cache.yml`, first pulls that reference, which it
  reads from the pin with `jq`.
- The `workflows` step of `cargo xtask check` reads the pin from the tracked
  files and fails unless a workflow that runs on `pull_request` names that
  reference and every mention of the repository in such a workflow,
  comments included, is the reference itself. A tag, another digest and the
  bare repository each fail with their line. A workflow that does not run
  on `pull_request`, such as `formal image publish`, which tags what it
  publishes, is not checked. The check is in `toolchain.rs`;
  `workflows.rs` only tells which workflows run on `pull_request`, as its
  third rule does.
- `cargo xtask formal run` on `linux-aarch64` checks the image that it runs
  in, after the export of the snapshot and before Cargo or any phase runs.
  It stops the run as a tool failure, with one failure that starts with
  `image:` and names each problem, when the job names an image in
  `KREPI_FORMAL_IMAGE` that is not the reference of the export's pin; when
  `versions.json` of the installation cannot be read; when an item that
  both it and the tool manifest pin differs; or when the user of the run is
  root, owns the directory of the installation, or could write it through
  the write permission of its group or of others, whatever groups the user
  is in. Such a user could change the modes of the installation, so the
  gate does not run as one. Without `KREPI_FORMAL_IMAGE` the receipt
  records no reference.

The compared items, each as a JSON value: `schema`, the schema of the
image's own file, which must be 1; of `lean`, `version`, `commit` and
`sha256`, the digest of the Lean archive of the `linux-aarch64` column; of
`aeneas`, `commit`, `patch_sha256`,
`lake_manifest_sha256`, `mathlib_commit`, and `version`, which must be
`aeneas <the first 7 digits of the commit>+patch-<the first 8 of
patch_sha256>`; of `charon`, `commit`, and `version`, which must be the
manifest's `version` followed by the commit in parentheses; of `rust`,
`toolchain`, `rustc_commit`, `manifest_sha256`, `rustup`, `rustup_commit`
and `rustup_init_sha256`, the digest of the column's `rustup-init`; of
`opam`, `version`, `repository_commit`, `sha256` and
`switch_export_sha256`, the last two from the column, and `ocaml`, the
version of the manifest's compiler package; and of `gmp`, `version` and
`sha256`. The image's Rust `targets` and `components` must hold those of
the manifest, where a component counts bare or with the suffix
`-aarch64-unknown-linux-gnu`. What the manifest does not pin, such as the
Ubuntu versions of bubblewrap and Git and the base image, is only recorded,
with the whole file, in the receipt. A unit test runs the check on the
`versions.json` of the pinned image, which `xtask/src/formal/fixtures/image/`
keeps, against the committed manifest.

### Environment of tool commands

`cargo xtask formal run` runs each command that it starts, Git and
`cargo metadata` among them, with an empty environment and only the
variables that `xtask/src/formal/toolchain.rs` gives it:

| Variable | Value | Commands |
| --- | --- | --- |
| `LAKE_ARTIFACT_CACHE` | `false` | All |
| `CARGO_NET_OFFLINE` | `true` | All |
| `CARGO_HOME` | `cargo/` of the installation | All |
| `RUSTUP_HOME` | `rustup/` of the installation | All |
| `RUSTUP_TOOLCHAIN` | The pinned nightly | All |
| `LANG`, `LC_ALL` | The `locale` of the host's column | All |
| `GIT_CONFIG_NOSYSTEM` | `1` | All |
| `GIT_CONFIG_GLOBAL` | `/dev/null` | All |
| `GIT_CONFIG_COUNT` | `1` | All |
| `GIT_CONFIG_KEY_0` | `safe.directory` | All |
| `GIT_CONFIG_VALUE_0` | `*` | All |
| `PATH` | `lean/bin`, `bin` and `cargo/bin` of the installation, then `/usr/bin:/bin:/usr/sbin:/sbin` | All |
| `HOME` | A new, empty directory of the run, or of the mutant whose command it is | All |
| `TMPDIR` | A directory of the run, or of the mutant whose command it is | All |
| `CARGO_INCREMENTAL` | `0` | Charon and Aeneas, the extraction |
| `CARGO_TARGET_DIR` | A directory of the run for this extraction alone, removed when the extraction ends | Charon and Aeneas, the extraction |

The installation is the `prefix` of the host's column: `/opt/krepi-formal`
in the image, and a directory with the same layout on `darwin-arm64`. The
Lean toolchain comes first in `PATH` because `leanchecker` takes the
toolchain of the `lean` it finds there as its system root. Charon runs Cargo
through `rustup run`, which needs `RUSTUP_HOME` to find the nightly instead
of installing it from the network. The two Cargo build variables go to both
extraction commands; Aeneas runs no Cargo and ignores them.
`LEAN_NUM_THREADS` is not set, so Lean uses every CPU of the host. Because
`cargo` too comes from the installation, a local run needs the
`darwin-arm64` installation at `artifacts/formal/tools`.

Lake runs Git in each package of the Lake lock whenever it loads the
workspace, for every build and every `lake env`. In the image those
packages belong to root, and Git works in a repository of another user only
when `safe.directory` allows it in the system, global or command
configuration. The first two are turned off, so `GIT_CONFIG_COUNT`,
`GIT_CONFIG_KEY_0` and `GIT_CONFIG_VALUE_0` set `safe.directory` to `*` for
the command, which makes every repository safe: the repositories that the
tools meet are the packages of the installation, which they cannot write,
and the checkout and the directories of the run, which belong to the user
that runs the gate. On `darwin-arm64` that user owns the installation too,
and the variables change nothing.
`verification/image/non-root-check.sh` runs its tools with the same
variables; a test keeps the two lists equal.

### Changing a tool

A change of a tool version, of the patch or of the image recipe takes two
pull requests. Where it keeps the Rust nightly, Lean and the Lake lock:

1. The first adds the new pins beside those in force as a candidate, the
   directory `verification/image/candidate/`: a whole tool manifest,
   `toolchain.json`, and the patch that the manifest names, both at the
   paths that they have below `verification/`. The first also changes the
   recipe in `verification/image/` where needed; a change of the recipe
   alone needs no candidate. The workflow `formal image build` builds the
   image on the pull request without publishing it. Where the change alters
   the opam switch, the `linux-aarch64` column's `switch_export_sha256` is
   `null` for the first build and takes `opam.switch_export_sha256` from the
   `versions.json` that the build uploads; the build that follows checks it.
   After the merge, the workflow `formal image publish` builds the image
   again from `main`, publishes it as
   `ghcr.io/casxi-lab/krepi-formal:<commit>` and prints its digest. It
   refuses to run while `switch_export_sha256` of `linux-aarch64` is `null`.
2. The second moves the files of the candidate to
   `verification/toolchain.json` and `verification/tooling/`, which leaves
   no candidate and needs the label `spec` with the fields of the
   [guard](#guard), and pins the image: it sets `digest` and `revision` of
   `verification/image-pin.json` and the reference in `IMAGE` of
   `formal.yml`, `formal-measure.yml` and `formal-calibration.yml`, as the
   `workflows` step requires ([image pin](#image-pin)), and replaces
   `versions.json` in `xtask/src/formal/fixtures/image/`. The formal step of
   `cargo xtask check` on its pull request is the first run of the new
   image, and with the label `formal-calibration` the calibration runs it
   too; the gate, which the label `full-check` starts, follows
   ([CI job](#ci-job)). Moving a candidate runs
   the image workflows again; no pin names the image that is then published.

Both image workflows copy a candidate over the pins in force before they
read any pin. A unit test holds the candidate of a commit against the
SHA-256 of its patch and the [tool checks](#tool-checks) that need no
checkout. It also fails when the manifest in force is the same but for
`patch_origin`, as it is where the second pull request leaves the candidate
behind. Until the second is merged, the manifest, the patch and the pin in
force describe the image that the gate runs, so the gate works on `main` and
on every pull request, the first one included.

A change of the Rust nightly, of Lean or of the Lake lock has no candidate:
the image workflows check the built image with
`verification/image/non-root-check.sh`, whose nightly a test ties to the
manifest in force, and with the Lake project files of `verification/`, which
name the Lean and the packages in force. Its first pull request changes
`verification/toolchain.json` and, where needed, `verification/tooling/`,
that check and the Lake project files themselves, so it needs the label
`spec` with the fields of the [guard](#guard), and the second, which only
pins the image, does not. The CI job of the gate
still runs the image of the old pin and compares it with the new manifest
([image pin](#image-pin)), so the gate stops as a tool failure on that pull
request and on every run of `main` until the second is merged.

Once the second pull request of a change, with or without a candidate, is
merged, a pull request runs the workflow of its merge with `main`, and so
the new image, while the gate compares that image with the pin of the pull
request's head: on every open pull request that does not yet contain the
second, the gate stops as a tool failure, `image: the snapshot pins no
image or another than the job's`, until the pull request is updated from
`main`. The same failure names a pin that is missing or cannot be read.

The two image workflows run only for changes to
`verification/toolchain.json`, `verification/tooling/`,
`verification/image/`, a candidate included, or the two workflows.
The publish workflow runs only on pushes to `main`, and its job alone may
write packages; a pull request never publishes an image. Both run every
step with `bash -eo pipefail`, and their steps that print text of Aeneas,
Charon, the image or the registry turn workflow commands off while they
run, so that no line of that text acts as one. Both build the image under
`.github/scripts/deadline.sh`, which ends the build at 52 minutes, within
the 55 of its step, and passes a cancellation on to it. Before the image
build, both run the tool checks and a check that `check_notices` of the
recipe fails when any component that `notices.txt` lists has a missing or
empty notice. After the build, both run
`verification/image/non-root-check.sh` in the image as the runner's user,
without network and capabilities, with the variables that
tool commands get. It fails when an entry below `/opt/krepi-formal` cannot
be read or can be written, or is a directory that cannot be searched, when a
Mathlib build output cannot be read, when `lake env lean` cannot check a
file that imports Aeneas in a Lake project laid out as the gate lays out its
stages, when `git status` fails in the Mathlib package, when Cargo and rustc
through the rustup proxies, Charon or Aeneas cannot print their versions, or
when Charon and Aeneas cannot translate a crate of one function. It also
records Git's refusal without the `safe.directory` variables, the time of
`git status` there with and without `core.checkStat=minimal`, and whether
Lake finds the installed library up to date. The publish workflow publishes
only an image that passed the check, and tries a push that fails again up
to three times, after 10, 20 and 40 s. A test keeps the check's variables
equal to those of tool commands, so a change of those variables also
changes the check: its pull request builds the image, and its merge
publishes one. Both record the available disk before and after removing
preinstalled software from the runner, sample it together with the size of
the Docker data directory every 15 seconds during the build, record Docker's
disk use at the end and then free its build cache, and upload the samples,
the build log, the notice check, the layer sizes, `versions.json`, the
switch export and the output of the image check as a workflow artifact.

A change of the tools belongs to a formal upgrade, a separate task with
the requalification and the repair of the proofs that the new tools break;
[formal upgrade](formal-upgrade.md) is its manual. The [toolchain
canary](#toolchain-canary) shows each week what an upgrade to the tools of
Aeneas main would break.

### Toolchain canary

The workflow `formal canary`, `.github/workflows/formal-canary.yml`, runs
the gate once a week, on Saturdays at 09:17 UTC, and on a manual run of
`main`; a manual run of another branch skips its jobs. It runs the gate with
the tools that the pins follow upstream: the head of Aeneas's `main`, the
Lean release that its `backends/lean/lean-toolchain` names, the Charon
commit of its `charon-pin` and the Rust nightly of that Charon's
`charon/rust-toolchain`, each resolved when the run starts. It records what
an upgrade to them would break, and changes nothing: it is not a required
check, runs on no pull request and blocks no merge. It runs the gate in
the parts of the [CI job](#ci-job) ([shards and merge](#shards-and-merge)),
in jobs on GitHub-hosted `ubuntu-24.04-arm` runners, which may only read
the repository's contents, log in to no registry, publish no image and
push nothing:

- `canary limits` resolves the head of Aeneas's `main` once, with
  `git ls-remote`, and `cargo xtask formal canary limits` gives the rows of
  the run from `verification/targets.json` and `verification/lanes.json`:
  the qualification row, the row of each lane, with its registered budget,
  and the row of the part of each formal target, by its part, with the
  budget of the part; planned targets have none. The steps of a lane and
  of a part have the limits that the job `formal limits` of the CI job
  gives them, and every job the limits of the steps that it runs and 5
  minutes, so a step's limit, never the job's, ends a long step, and the
  steps that record a part always run. A row whose job would need more
  than the 360 minutes of a hosted runner fails the step.
- `toolchain canary <part>`, one job for each row, builds the image and
  runs its part in the steps below, and uploads what it leaves as the
  artifact `formal-canary-part-<part>-<run>-<attempt>`, with `-` for `/`.
- `toolchain canary verdict` concludes the run from those artifacts after
  the rows, also when one of them failed.

The steps of a row end its job at the first that fails, each by its id;
those that print text of Aeneas, Charon or the image turn workflow commands
off while they run, as does the step of `canary limits` that resolves the
head:

1. `runner`, `disk`, `sampler`, `xtask` and `copy`: record the runner and
   refuse a root user or a checkout of another owner, record the disk,
   remove preinstalled software and sample the disk every 15 seconds as the
   image workflows do, here until the end of the part, build xtask and copy
   it for the comparator of a lane as the job `formal lane` does;
2. `resolve`: fetch the head of Aeneas's `main` that `canary limits`
   resolved into `artifacts/canary/aeneas/`, and, when its `charon-pin` has
   one line that is not a comment, that Charon commit, without submodules,
   into `artifacts/canary/charon/`;
   `cargo xtask formal canary resolve` reads the trees and names the
   downloads, and the step downloads both Lean archives of the release and
   the channel manifest of the nightly into `artifacts/canary/`, unpacks
   the `linux-aarch64` archive and keeps what its `lean --version` prints
   in `lean-version.txt`;
3. `derive`: `cargo xtask formal canary derive` writes the manifest of the
   build into `verification/toolchain.json`, and the Lake project files
   that Aeneas main changes, below, and prints each derived field with its
   committed and its derived value;
4. `fetch` and `toolchain-check`: fetch the derived Aeneas and Charon
   commits into `artifacts/image/`, Charon with its submodules, and run
   `cargo xtask formal toolchain-check` on them, as the image workflows do;
5. `patch`: `cargo xtask formal canary patch` runs `git apply --check`
   with the reviewed patch on that Aeneas tree; a patch that does not apply
   is one breakage, and the job ends there;
6. `build` and `record`: build the image with the committed recipe and the
   derived manifest, as the first build of [changing a
   tool](#changing-a-tool) does, under `.github/scripts/deadline.sh` with
   a deadline of 52 minutes, which writes its exit status for the verdict,
   tag it locally, and record it as the image workflows do;
7. `fill`: commit the derived files in the job's checkout;
   `cargo xtask formal canary fill` sets the switch export of
   `linux-aarch64` to the `opam.switch_export_sha256` of the image and
   writes the statement hash of that commit into
   `verification/statements.json` where it differs, and a second commit
   holds both. Both commits have the identity of the canary and the commit
   time of `main`, so rows whose images give the same switch export make
   the same commits. The commits are local and never pushed;
8. `probe` and the part: probe a container of the image and run the part
   in it with the flags, variables and deadlines of the CI job, but
   without `KREPI_FORMAL_IMAGE` and without a trigger, under `deadline.sh`,
   which writes its exit status for the verdict as well. The qualification
   row runs `gate`, the qualification job, `cargo xtask formal run --shard
   qualification`, as the job `formal run` does; the row of a lane runs
   `lane`, its base run, `cargo xtask formal run --shard lane/<name>
   --keep`, and then `comparator`, its [comparator](#comparator), on the
   stage that the base run kept, in a container of its own, as the job
   `formal lane <name>` does, also when the base run failed; and the row of
   a part of a formal target runs `shard`, its part, as the job
   `formal shard <name>/<i>` does. The comparator runs `lake comparator` only
   on the units whose statements the base round verified and audited, and
   records each other unit as `NOT_RUN` ([formal
   upgrade](formal-upgrade.md#canary-verdicts)).

The derived fields, each of the manifest of the build:

| Field | From | When it cannot be read |
| --- | --- | --- |
| `aeneas.commit` | The commit of the Aeneas tree | A failure of the run |
| `aeneas.lake_manifest_sha256`, `aeneas.mathlib_commit` | The SHA-256 of its `backends/lean/lake-manifest.json`, and the revision of its one package `mathlib` | For a missing lock, a failure of the run; for a lock without one package `mathlib`, a breakage |
| `lean.toolchain`, `lean.version` | Its `backends/lean/lean-toolchain`, which must name a release, `leanprover/lean4:v<version>` | A breakage |
| `lean.commit` | The commit that `lean --version` of the `linux-aarch64` archive reports for that version | A defect |
| `url` and `sha256` of `lean` in both host columns | The committed URL with its release replaced, and the SHA-256 of the download | For a URL that does not hold the committed release once, a defect; for a missing download, a failure of the run |
| `charon.commit` | The one line of `charon-pin` that is not a comment, the commit at which the Charon tree must be | For a `charon-pin` with more or fewer such lines, a breakage; for a missing one, or a line that Git cannot fetch, a failure of the run; for a tree at another commit than that line, a defect |
| `charon.version` | `package.version` of the Charon tree's `charon/Cargo.toml` | A defect |
| `rust.toolchain` | The channel of its `charon/rust-toolchain`, which must be a dated nightly, `nightly-YYYY-MM-DD` | A breakage |
| `rust.manifest_url`, `rust.manifest_sha256`, `rust.rustc_commit` | The committed URL with its date replaced, the SHA-256 of the download and its `pkg.rustc.git_commit_hash`; the manifest's `date` must be the nightly's | A defect |

`switch_export_sha256` of `linux-aarch64` is `null` for the build, as for
a first build, and `fill` sets it for the gate. Every other field keeps
its committed value: the patch and its origin, opam, OCaml and GMP,
rustup, the Rust components and targets, the prefixes and the switch
export of `darwin-arm64`. The written manifest has the layout of
`serde_json`. When Aeneas's Lake lock or Lean toolchain differs from the
committed ones, `derive` also writes `verification/lake-manifest.json`,
the committed lock with its path package `aeneas` followed by each package
of Aeneas's lock, inherited, and copies Aeneas's `lean-toolchain` to
`verification/lean-toolchain`. These files are on the statement side,
which is why `fill` computes the statement hash. A lock of another Lake
manifest version than the committed one is a defect: the canary does not
guess a layout of the lock that Lake may refuse.

Each step of `cargo xtask formal canary` writes
`artifacts/canary/<step>.json`, with `verdict`, `detail` and `data`, and
exits with 0 only when its verdict is `PASSED`. A row writes the outcome
of each of its steps into `artifacts/canary/part.json`. The step `verdict`
reads what the rows of the attempt uploaded itself, not through
`cargo xtask formal merge`, as the receipts of the canary name no image:
the qualification job, each lane and the part of each formal target of
the registry are its parts, and each row must have left one record and
each part one receipt, which for a lane its comparator writes; the step
`lane` is judged by the base record that the base run of the lane left.
Receipts of more than one commit, tree, run or attempt are a defect of the
canary. Otherwise the run gets the finding of the first part that did not
pass, in that order with the lanes and the parts each by name, at the
first step of its row that did not pass, or else that of the part, with
the step, after the part for a lane and the part of a target, and the
commit of `main` in its detail. The detail starts instead with `limits` when the job `canary
limits` did not succeed, with `parts` when the registry cannot be read,
the receipts disagree or the run passed, and with the part of the row,
without a step, when a row left no record or more than one. The job passes
only on `PASSED`. A run is repeated whole, never by its failed jobs alone,
so that its parts are of one attempt:

| Finding | When |
| --- | --- |
| `PASSED` | Every step of every row passed, and each part exited with 0 and left one complete `VERIFIED` receipt |
| `BROKEN` | The patch does not apply; Aeneas main has a form that the committed checks refuse too; the build failed in a stage of the tools, `aeneas-source`, `lean`, `rust-toolchain`, `charon-build`, `aeneas-build` or `backend`; or a part exited with 1 and left one receipt that is `REJECTED`, `TOOL_FAILURE`, `BUDGET` or `STALE`; each without a text of the two rows below |
| `DEFECT` | The receipts of the parts are not of one commit, tree, run and attempt; the tool checks fail on the derived manifest; a field cannot be derived; or the error or the output of the step that the failure block of the build log shows, or a failure or the reason of a unit that is not `VERIFIED` in a receipt, holds a check of what was installed against a pin, such as `lean reports` or `the switch export has SHA-256` of the recipe, a failure of the gate that starts with `image:`, or a statement hash that the snapshot does not have |
| `FAILED` | The job `canary limits` did not succeed, or a row left no record or more than one; a step was cancelled or skipped, has no outcome, or succeeded without a record that passed; any other step failed; the build reached its limit, or the runner ended it, or it failed in another stage or without a BuildKit failure block after its first error; the text holds a full disk, a network error or a cancelled build, or a check of the gate's own inputs; or a part wrote no exit status, left no single receipt that can be read, exited with 1 and left a receipt that is `NOT_RUN`, which the [disk guard](#shard-plan-and-disk-guard) refused, or exited with another status, which is an error of the run and not a verdict |

A text of an unknown shape is never a breakage: a breakage needs a failed
stage of the tools without the text of a defect or a failure, or a verdict
of the gate on a receipt that can be read. A text of a defect counts before
one of a failure. Of the build log, the error line and the output lines of
the failure block are read; only the script that the error line of a failed
process quotes, which the first line of the block also names, is left out,
since it holds the recipe's own texts. The summary of the workflow run and
one annotation, which holds the first line of the detail, escaped, give the
finding, and the artifact `formal-canary-<run>-<attempt>` holds
`verdict.json`. The artifact of each part holds, from `artifacts/canary/`,
the records, the outputs of `resolve`, `derive` and `toolchain-check`, the
manifest of the build and
that of the gate, the diff of the derived files, the two commits and the
exit statuses of the build and of its parts; from `artifacts/image/`, the
build log, `versions.json`, the switch export, the layers and the disk
measurement, whose least available space and largest Docker root, which its
summary calls those of the build, cover the probe and the parts too; and
the record of the job, the event, the receipts and the logs of its parts.

The canary leaves out the step of the image workflows that copies a
candidate, since it derives its manifest from the pins in force. It also
leaves out the notice check of the two image workflows, which does
not depend on the tools, and `verification/image/non-root-check.sh`,
which is written for the committed nightly; the probe and the gate's check
of the image cover what the gate needs. The build takes Mathlib's build
cache for the Mathlib commit of the new lock; without one, it builds
Mathlib from source and reaches its limit, which fails the run. Each row
builds the image itself, as the image is not passed between jobs. The
receipts of the canary have the mode `MANUAL` and no image reference, and
the gate compares the image with the derived manifest. They are no
evidence about krepi, which only the gate in the pinned image gives. [Formal
upgrade](formal-upgrade.md#canary-verdicts) says what follows each
finding.

## Commands

The commands of `cargo xtask formal` follow the design of the gate.
`cargo xtask formal toolchain-check`, `cargo xtask formal run`,
`cargo xtask formal guard`, `cargo xtask formal check`,
`cargo xtask formal mutants`, `cargo xtask formal vectors`,
`cargo xtask formal drt`,
`cargo xtask formal canary`, `cargo xtask formal impact`,
`cargo xtask formal merge` and `cargo xtask formal receipt` exist.

| Command | Purpose |
| --- | --- |
| `cargo xtask formal toolchain-check --aeneas DIR --charon DIR` | Checks Aeneas and Charon checkouts and the Aeneas patch against the tool manifest ([tool checks](#tool-checks)) |
| `cargo xtask formal run [--target NAME]... [--shard NAME [--comparator]] [--calibration] [--keep]` | The proof gate on a snapshot of the gate inputs, with its receipt ([gate run](#gate-run)); `--target` runs only the part of the named targets, their extraction and the phase `targets`, `--shard` only the qualification job, the base run of a lane, whose [comparator](#comparator) `--comparator` runs after it, or the part of a formal target ([shards and merge](#shards-and-merge)), `--calibration` runs in the layout of the [calibration target](#calibration-target), and `--keep` keeps the work directory of the run ([layout](#layout)). Its phases are, on a pull request, the [guard](#guard), which records its rules; then the [qualification](#qualification), the extraction of the selected and the formal targets, the [base round](#base-round) and the selected [targets](#proof-targets) with their [mutants](#mutants), which every run of the whole gate has |
| `cargo xtask formal guard --event PATH` | Checks a pull request, given by the JSON of its `pull_request` event, against the rules for changes of statements, proofs, sources, registries and tool pins ([guard](#guard)) |
| `cargo xtask formal check [--write] [--calibration]` | The inventory of the production functions against the `proves` and `unclosed` lists of the targets and against `open.json`, which it compares with what the contracts give, the rules of the registry ([proof targets](#proof-targets)) and of the waiver record ([waivers](#waivers)), the lists of survivors ([source mutants and survivors](#source-mutants-and-survivors)), the shard plan and the budget of each shard ([shard plan and disk guard](#shard-plan-and-disk-guard)), the lanes ([lanes](#lanes)), the imports of the modules of planned statements ([base round](#base-round)) and the refusal of what the gate does not support yet ([legacy inventory and admission](#legacy-inventory-and-admission)); `--write` first writes `open.json`, and `--calibration` checks the calibration target, which no contract describes. It runs no tool and proves nothing |
| `cargo xtask formal vectors [DOMAIN/COMPONENT]` | Replays the test vectors of a component's contract, or of each component whose contract names a replay, through its specification with the pinned Lean and compares the results line by line with those that its Rust host tests wrote ([test vectors](#test-vectors)). It writes no receipt and proves nothing |
| `cargo xtask formal drt [--seed S] [--sequences N] [--replay FILE] [--repeat] [--receipt FILE] [--build-corpus FILE] [--image] [--kernel EXE --mutant EXE]` | Runs the [differential random tests](#differential-random-tests) of `objects`: `N` sequences from the seed `S`, 200 from 0 by default, made with the driver of the specification, or with `--replay` the entries of the corpus `FILE`, answered by the host side and compared step by step, with the two negatives; `--repeat` judges only whether a sequence differs ([reproducing a difference](#reproducing-a-difference)), `--receipt` writes the counts, the conclusion and the seconds to a JSON file, and `--build-corpus`, here only, then writes a [corpus](#corpus) of the sequences; `--image` runs them in a container of the pinned image on the test executables built on the host, as CI does, and `--kernel` and `--mutant` take the two test executables built. It proves nothing |
| `cargo xtask formal canary STEP [--outcomes TEXT]` | Runs one step of the toolchain canary on what its jobs fetched and built: give the rows of the run and their `limits` from the registry, `resolve` and `derive` the tool manifest of Aeneas main, check that the `patch` applies, `fill` the switch export and the statement hash, or conclude the run with its `verdict` from what its parts left and, with `--outcomes`, the result of the job `canary limits` ([toolchain canary](#toolchain-canary)). It fetches nothing and proves nothing |
| `cargo xtask formal mutants TARGET [--operator NAME]... [--part I/K] [--calibration] [--keep]` | Reads the qualification receipt of its CI run, then generates the source mutants of a formal target with every operator, or those named, with `--part` only an interval of those of one operator, runs each through a run of the gate on the target and writes the list of its survivors ([source mutants and survivors](#source-mutants-and-survivors)); `--calibration` takes a target of the calibration, and `--keep` keeps the work directory of the run, as for `run` |
| `cargo xtask formal impact --base REV` | Lists, one item per line, the merge base of `REV` and `HEAD`, each path changed since with its Git status, without rename detection, the decision, `unaffected` when no changed path lies within a [gate input](#gate-inputs-and-snapshot) and `affected` otherwise, and the registered targets that the change affects, with their states: every target when an input of extraction changed, and otherwise each whose entry in `verification/targets.json` changed and each with a changed file of its `proof_modules`. A registry that cannot be read at the merge base, as after a change of its schema, counts as one without targets, so that every target is listed, after a line `unreadable verification/targets.json at the merge base: <why>`. Paths, names and that reason are printed escaped, so that none splits a line. It decides nothing, and exits with 1 only on a base that is not a revision or when Git or the registry at the head cannot be read |
| `cargo xtask formal merge [--calibration] RECEIPT...` | Combines the receipts of the qualification job, of each lane and of the part of each formal target of the commit checked out into the conclusion of the whole gate, which passes when every unit and part outside the [waivers](#waivers) that hold is `VERIFIED`, and of its three hard gates, the axiom audits, the replays of `leanchecker` and the comparator, with its record and summary ([shards and merge](#shards-and-merge)); `--calibration` merges those of the calibration target |
| `cargo xtask formal receipt [--require-fresh] [RECORD]` | Judges the record of a merge, by default `artifacts/formal/merge/record.json`, against the checkout ([current and fresh records](#current-and-fresh-records)): `CURRENT` when it has the gate inputs of the clean checkout, the pinned image and one conclusion for each registered unit and is complete, `VERIFIED` and passing, and `WAIVED` when it passes only within waivers that still hold; `--require-fresh` also requires the trigger of a run of CI, no planned statement and no waiver. It exits with 0 when the record is current, and fresh when asked, 3 when it is waived, 1 otherwise and 2 on a usage error. It runs no tool and proves nothing |

`cargo xtask check` does not run the gate, which needs the pinned tools;
its formal step runs `cargo xtask formal check` and
`cargo xtask formal vectors` ([vectors in CI](#vectors-in-ci)).
Lake, not a command of `cargo xtask formal`, builds the driver of the
differential random tests of `objects`: `lake build --wfail krepiDrtObjects`
in `verification/` with the pinned tools, and
`.lake/build/bin/krepiDrtObjects` answers the requests on its standard input
([driver](#driver)).
CI runs the gate as its parts and their merge when the label `full-check`
is added to a pull request to `main` whose change affects it, on a manual
run of `main` and once a week, and four jobs judge the record of the merge
([CI job](#ci-job)): `formal merge` its conclusion, which passes a failure
that a committed [waiver](#waivers) covers, and `formal axioms`,
`formal leanchecker` and `formal comparator` its hard gates. On a pull
request, the jobs `formal fast` and `formal guard` run
`cargo xtask formal impact` and `cargo xtask formal guard`. The rules of
`main` require these six jobs, so a pull request merges only when they
pass on its head ([CI job](#ci-job)). On a push to `main`, the job
`formal receipt review` judges the record of the merged head with
`cargo xtask formal receipt`.

## Gate run

`cargo xtask formal run` runs the gate on the commit checked out, the
snapshot commit, and writes a receipt of the run, whether it passes, fails
or stops on an internal error. Its code is in `xtask/src/formal/`: the gate
inputs, the change since a merge base and the targets that it affects in
`paths.rs`, the commands in `process.rs`, their classes and the
statuses in `outcome.rs`, the receipt in `receipt.rs`, the extraction in
`extract.rs`, the Lake stages, the source rules and the allowlist in
`lean.rs`, the qualification in `qualify.rs`, the base round in `base.rs`,
the statement side and the guard in `guard.rs`, the registry and its rules
in `registry.rs`, the check of a target's registration against its
extraction in `classify.rs`, the [comparator](#comparator) in
`comparator.rs`, the installation of its generated files and
reviewed external declarations in `externals.rs`, the shard plan, the
disk guard and the removals in `storage.rs`, the lanes and their rules in
`lanes.rs`, the shard limit, the parts
of the gate and their merge in `merge.rs`, and the run, with the phases of
the targets, in `run.rs`. The scan of the kernel sources that the inventory
reads is in `xtask/src/common/sources.rs`. The layouts, which hold the
paths and names that the gate takes from this repository, and the rules of
the dependency edges between the crates of the kernel workspace reach the
gate from `xtask/src/krepi/`.

### Gate inputs and snapshot

The gate inputs are defined once, in `paths.rs`: the inputs of extraction,
which are the kernel workspace `kernel/`, the qualification crate
`verification/qualification/` and `.cargo/config.toml`, which Cargo reads
in the repository; and `verification/`, `xtask/`, the host tooling crate
`tools/`, which is compiled into `xtask`, `.github/workflows/`,
`.github/scripts/`, whose scripts run the commands of the workflows,
`rust-toolchain.toml` and `toolchains.toml`. A run

1. takes the snapshot: the commit checked out, its root tree, and the Git
   object of each gate input at that commit (`git ls-tree`), or none for a
   gate input that the commit does not have;
2. stops unless the gate inputs are clean: `git status` lists no staged or
   unstaged change and no untracked file below them. Ignored files, such as
   Lake's build directory, are allowed;
3. exports the gate inputs of the snapshot commit with `git archive`, whose
   output is kept in `logs/` as that of any command, into `work/source` of
   the run directory, and checks that the export holds every file of the
   commit, with the same mode (a file, an executable file, a symbolic link)
   and the same object name, which Git computes from the export without
   filters. Attributes such as `export-ignore` or `export-subst`, or
   line-ending conversions, therefore cannot change what the run reads; any
   difference is a tool failure. The tool manifest of the export must also
   be the file that the run read from the checkout at its start, for the
   environment of its commands. On `linux-aarch64` the run then checks the
   image that it runs in against the tool manifest and the export's image
   pin, and the user it runs as ([image pin](#image-pin)). The target
   registry of the export, `verification/targets.json`, must register every
   name given with `--target`, and the target of the part of a target as a
   formal target, and the lanes of the export the lane of a run of a lane
   ([shards and merge](#shards-and-merge));
4. rejects the run when a gate input is a Python source, a file whose name
   ends in `.py` in any case, a Lean file below `verification/KrepiGen/`,
   the directory of the generated definitions, which only stages of the run
   hold, or a Cargo configuration below the root, a `.cargo/config.toml` or
   `.cargo/config` in any directory but the root
   ([Cargo configuration](#cargo-configuration));
5. fails when Cargo would read a Cargo configuration in the export that is
   not the snapshot's ([Cargo configuration](#cargo-configuration)), and
   rejects the run when a manifest of the exported kernel workspace, or in
   the layout of the [calibration target](#calibration-target) of its
   workspace, has a path dependency outside that workspace, whether or not
   the export holds the path; either way Cargo then does not run. The
   `manifests` step of `cargo xtask check` applies the rule to `kernel/` in
   the checkout;
6. resolves the exported kernel workspace with
   `cargo metadata --format-version 1 --locked --offline --all-features --manifest-path kernel/Cargo.toml`
   and rejects the run unless the workspace root is `kernel/` and every
   package is a member of it, with its manifest and the sources of its
   targets inside `kernel/` once symbolic links are resolved, the root
   manifest `kernel/Cargo.toml` has the shape of the
   [source layout](architecture.md#source-layout) and the crates keep to the
   dependency edges of the
   [kernel workspace crates](architecture.md#kernel-workspace-crates), as
   the `manifests` step requires of the checkout. A failure of Cargo itself
   is a tool failure.
   The run is also rejected when it is to extract kernel targets and
   `kernel/Cargo.toml` has no `[package]` named `krepi-kernel`, the root
   package that kernel targets are extracted from. The targets that a run
   selects are every formal target of the registry for a whole run, and
   those that `--target` names, planned ones included, for a run with
   `--target`; a whole run extracts these and, for the base
   round, the formal targets that it does not select and the planned
   targets whose generated modules a hand-written module imports
   ([proof targets](#proof-targets)), so a whole run extracts no other
   planned target, and a run of
   `cargo xtask formal run --target` extracts the named targets alone.
   The qualification job selects and extracts no target; the base run of
   a lane selects none and extracts the targets of the lane for its base
   round but the formal ones of the waivers that hold
   ([waivers](#waivers), [base round](#base-round)); the part of a
   target selects its target and extracts no other. A whole run whose
   registry has no formal target and no such planned target selects and
   extracts none, and the workspace may then have no root package.
   When the run selects targets, it takes the inventory of
   the exported workspace for their registration checks
   ([legacy inventory and admission](#legacy-inventory-and-admission));
7. when no earlier step has failed or rejected the run, refuses it unless
   its file system had 1.5 times the disk peak of its parts free at its
   start ([shard plan and disk guard](#shard-plan-and-disk-guard)), and
   then lists the Aeneas Lean library of the installation and Lean as the
   [base round](#base-round) does, before the first phase.

A tool failure in one of these steps ends them: the later steps do not run.
A rule that rejects the run in step 4 does not. Every later step reads the
gate inputs from the export, never from the checkout. After a clean start,
the run takes the objects of the gate inputs again at the end, at the
commit checked out then, and runs `git status` again: when an object
differs, or the gate inputs are not clean at the end, the run is `STALE`,
with one failure that names the gate inputs whose objects differ and the
records of `git status`. Before that, after the last phase, also when a
phase stopped, the run lists the installation again; a difference is a
tool failure of the run that names up to 20 paths, so that a command of
the extraction, of a target or of a mutant that writes the installation
fails the run as one of the qualification or the base round does, and so
is a listing that cannot be taken then.

`paths.rs` also gives the change between two commits, which the
[guard](#guard) and `cargo xtask formal impact` share: their merge base and
the paths changed from it to the second commit, each with its Git status,
from `git diff --name-status --no-renames` with `--` after the two commits,
so that a moved file counts as the deletion of its old path and the addition
of its new one, and a file named as a revision, such as `HEAD`, is a path. A
change leaves the gate unaffected when none of its paths is a gate input or
lies below one, compared by whole path components, so that `kernelx/a.rs`
does not lie below `kernel/`; otherwise it affects the gate.

### Cargo configuration

Cargo reads the `.cargo/config.toml` or `.cargo/config` of the directory
where it runs and of each directory above it, up to the root of the file
system, and the configuration of its Cargo home. The gate runs Cargo in the
export and in directories below it, such as the qualification crate, so a
gate input that holds either file in a directory other than the root
rejects the run. Before the run starts Cargo in the export, it looks for
both files in the export and in every directory above it, with symbolic
links resolved. Only the snapshot's own
are allowed: `.cargo/config.toml` of the export when the snapshot holds it
as a file, not as a symbolic link, and that of the checkout root when it
has the bytes of the snapshot's. Any other, such as a file below the
ignored `artifacts/`, a `.cargo/config` in the checkout root or a Cargo
configuration above the repository, fails the run as a tool failure that
names the file, without a conclusion about the code; Cargo then does not
run. When the checkout root's file is allowed, Cargo reads the snapshot's
configuration twice: values that Cargo joins across files, such as
arrays, appear twice, and a relative path in the root's copy resolves in
the checkout, not in the export.

The Cargo home is `cargo/` of the tool installation. Its configuration is
part of the installation, trusted as the tools are, and the run does not
look for it: in the image it is what the recipe installs, and on
`darwin-arm64` what the developer installed.

### Deadlines and processes

Each command runs in a process group of its own, with the environment
above, its input from a file or from nothing, and its standard output and
standard error each written to a file of `logs/`, so that what a killed
command wrote is kept. Its limit is the smallest of:

- the cap of its call site: 1,800 s for Charon, 3,600 s for Aeneas, 7,200 s
  for each `lake build` and 1,800 s for each `lake env lean`; `leanchecker`,
  the comparator, Git and `cargo metadata` have none;
- the rest of the budget of its phase;
- the rest of the budget of the gate, 7,200 s from the start of the run
  and the budget of each target that the run selects; 7,200 s for the
  qualification job; 300 s, the registered budget of the lane and 600 s
  for the runs of a lane, whose comparator run ends by the deadline of its
  base run; and 300 s and the budgets of its targets for the part of a
  target and for a run of `cargo xtask formal run --target`
  ([shards and merge](#shards-and-merge));
- for a command of the unit of a target, the rest of the budget of the
  target: the budget less the time during which a command of the unit or
  of a unit of its mutants has run so far, whichever phase ran it
  ([proof targets](#proof-targets)).

The steps after the phases, the second snapshot, the removal of the work
directory and the receipt, have 300 s beyond the gate's budget. A command
whose limit is used up, 0 s as the receipt writes it, does not start and is
`NOT_RUN`. When a command reaches its limit, or ends by itself, the run
kills its process group, collects the command and waits up to 60 s, beyond
the command's limit, until no process of the group is left; a process that
is still there makes the command a tool failure. The run restores the
default disposition of `SIGCHLD` when it starts, without which the system
could collect an ended command before the kill. Each command is printed
when it ends.

A signal from the terminal does not reach a running tool, whose group is
its own. SIGINT and SIGTERM stop the run instead, also when they were
ignored when it started, and so does SIGHUP unless it was ignored then, as
`nohup` leaves it: the run kills the group of each command that is
running and ends by the same signal, without a receipt. A thread of the run
that watches a command then first collects it and waits up to 60 s until no
process of its group is left; one that is about to start a command ends the
run at once, so that processes of the killed groups may still be ending when
the run has ended. A signal that comes between two commands takes effect
before the next command starts or before the receipt is written.

### Shard plan and disk guard

The shard plan is `verification/shards.json`, and
`verification/qualification/calibration/shards.json` for the
[calibration target](#calibration-target). It has schema 1 and `parts`, an
array with one entry for each part of the gate that a run of CI has
measured: `qualification`, `lane/<name>` for a lane of the [lanes](#lanes),
or `target/<name>/<i>` for a part of a registered target, each named as its
receipt names its part. It is written by hand from the receipts of runs on a
standard `ubuntu-24.04-arm` runner, never by a run. The entries are those of
the runs that measured the parts. In `verification/shards.json` those for
`qualification`, the lane `vm` and the two parts of `vm` come from three manual
runs of the gate at the one commit of a measuring branch that gave each part of
`vm` a budget of 3,300 s and let the gate run by hand on a branch other than
`main`, `qualification` from the second, whose source mutants read its receipt,
and each other one from the run in which it took the most seconds. Those for
the other ten lanes, the four parts of `ipc` and the two parts of `waits` come
from four earlier manual runs of the gate at two commits of a measuring branch
that let the gate run by hand on a branch other than `main`, each from the run
in which it took the most seconds: the parts of `ipc` from the three at the
second commit, which divides their mutants as they are registered, and the
others from all four, since the commits do not differ in what these parts do.
The part of `capabilities` comes from the second of three earlier such runs, at
the commit of a measuring branch that gave that part a budget of 3,300 s, the
shard limit. The parts of `budget-ledger`, `context` and `objects` each come
from an earlier manual run of the gate in three attempts, at the one commit of
a measuring branch that gave that part a budget of 3,300 s and let the gate run
by hand on a branch other than `main`, from the attempt in which it took the
most seconds, the second for `context` and the third for `budget-ledger` and
`objects`. The two parts of each of the targets `fdt` and `page-tables` come
from three earlier whole runs of the gate by hand at the one commit of a
measuring branch that gave each of those parts a budget of 3,300 s, each from
the run in which it took the most seconds. The plan of the calibration target
has `qualification`, the lanes `lane/calibration` and `lane/lease`, the three
parts of `calibration`, `target/calibration/1` to `target/calibration/3`, and
the part of `lease`, `target/lease/1`, all of one run; a unit test holds it to
these parts and to one run. Each entry has these fields:

| Field | Content |
| --- | --- |
| `part` | `qualification`, `lane/<name>` or `target/<name>/<i>` |
| `disk_peak` | The disk peak of the part in bytes: `disk_available_at_start` less `disk_least_available` of the measuring receipt ([receipt](#receipt)) |
| `seconds` | The `seconds` of the measuring receipt |
| `cgroup_memory_peak` | The `cgroup_memory_peak` of the measuring receipt, in bytes |
| `run_id` | The identifier of the workflow run that measured it |
| `commit` | The commit that it ran on |

For example, with values that are only an illustration:

```json
{
  "schema": 1,
  "parts": [
    {
      "part": "qualification",
      "disk_peak": 600000000,
      "seconds": 1100.0,
      "cgroup_memory_peak": 10000000000,
      "run_id": "1234567890",
      "commit": "0123456789abcdef0123456789abcdef01234567"
    }
  ]
}
```

`cargo xtask formal check` refuses a plan that does not parse, of another
schema or with a field that it does not know, a part listed twice, and a
part that is neither `qualification`, a lane of the lanes nor a part of a
registered target; it lists the parts of the formal targets that the plan
has no entry for, which is not a problem, as a part is measured once it
runs.

Every formal target has its parts, `target/<name>/<i>` from 1: those that
the registry gives it, at most 4, or else one
([proof targets](#proof-targets)); a planned target has none. The shard
limit is 3,300 s: the wall-clock limit of the gate, 3,600 s, less the time
of the merge, 300 s. `cargo xtask formal check` refuses a part of a target
whose registered budget is more than the shard limit, whatever the workers
of the part, in either layout ([proof targets](#proof-targets)): the
budget counts the time during which a command of its target runs,
whichever worker runs it, and the run of the part has a deadline of 300 s
and that budget from its start. Two workers build the mutants of a part
side by side, each in a stage of its own that starts from the build of its
target, and extract the next ones meanwhile, within a limit on what runs at
once ([registered mutants](#registered-mutants)). On a standard
`ubuntu-24.04-arm` runner each of the three parts of the `calibration`
target, with ten of its 30 mutants, took 89 to 100 s and the part of
`lease`, with its three mutants, 61 s, each against its registered budget
of 1,000 s, and the parts of the gate stayed well within the wall-clock
limit, the memory and the disk of the runner.

The disk guard of a run, after the steps of the gate inputs and before the
first phase, reads the plan of the export. A run of a part counts that
part alone: the qualification job `qualification`, both runs of a lane
`lane/<name>` and a part of a target `target/<name>/<i>`. Any other run
counts `qualification` and the parts of each target that it selects: a
whole run sums the qualification and every part of every formal target,
and a run with `--target` or of `formal mutants` the qualification and the
parts of the named targets. A part
without an entry counts 8 GiB, 8,589,934,592 bytes, and a part listed
twice its largest peak. When the bytes available on the file system of the
run directory at the start are less than 1.5 times the sum of the disk
peaks of its parts, the guard refuses the run: no phase runs, the run has
one failure `NOT_RUN` that gives both numbers, every registered unit is
`NOT_RUN`, and the run is `NOT_RUN` and not complete, and exits with 1. A
reading of the free space at the start that cannot be taken, or a plan
that cannot be read, is a tool failure of the run before its phases.

From its start until its phases and its second snapshot have ended, a
thread of the run reads the bytes available on the file system of the run
directory every second and skips a reading that cannot be taken;
`disk_least_available` of the receipt is the least of these readings and
the one at the start. A thread that cannot be started, or whose reading
panics, is a tool failure of the run.

### Lanes

The lanes are `verification/lanes.json`, and
`verification/qualification/calibration/lanes.json` for the
[calibration target](#calibration-target). They divide the hand-written
modules of the Lake project, its Lean files below `Krepi/`, between the
qualification job and the lanes of the base round, each with a registered
budget, and the gate runs each lane as a part of its own
([shards and merge](#shards-and-merge), [base round](#base-round));
`cargo xtask formal check` and the job `formal limits` of the
[CI job](#ci-job) check them. They have
schema 1 and `lanes`, an array with one entry for each lane, with these
fields; a field that the table does not list is refused:

| Field | Content |
| --- | --- |
| `name` | The name of the lane, of lowercase letters, digits and hyphens, starting with a letter or a digit |
| `components` | The components of the lane, each the name of its directories `Krepi/<layer>/<component>/` in the layers `Spec`, `SpecProperties`, `SpecTests`, `Statements` and `Proofs`, which is the `module` of its targets ([proof targets](#proof-targets)) |
| `modules` | The shared modules of the lane, by name, none when the field is left out |
| `budget` | The registered budget of the lane in seconds, 2,400 when the field is left out |

Each hand-written module belongs by its file to the qualification job when
it lies below `Krepi/Qualification/`, to the lane of its component when it
lies in the directory of a component, and otherwise it is a shared module,
which belongs to the lane that lists it. The shared modules count as one
component, so one lane lists them all.
`verification/lanes.json` has the lane `fdt`, with the component `Fdt` and
the shared module `Krepi.Statements.Basic`, the lane `page-tables`, with
the component `PageTables`, the lane `objects`, with the component
`Objects`, the lane `context`, with the component `Context`, the lane
`budget-ledger`, with the component `BudgetLedger`, the lane
`capabilities`, with the component `Capabilities`, the lane `ipc`,
with the component `Ipc`, the lane `waits`, with the component `Waits`,
the lane `dispatch`, with the components `Dispatch` and `Loader`, the lane
`creation`, with the component `Creation`, the lane `vm`, with the
component `Vm`, and the lane `lifecycle`, with the component `Lifecycle`.
The Lake project of the calibration target has
the lane `calibration`, with
the component `Calibration` of its formal target and the shared modules
`Krepi.Calibration.Statements` and `Krepi.Proofs.Calibration`, and the lane
`lease`, with the component `Lease`. Each lane has
the budget 2,400 s.

`cargo xtask formal check` refuses, in either layout, lanes that do not
parse, of another schema or with a field that it does not know, and:

- a lane name that is not of lowercase letters, digits and hyphens starting
  with a letter or a digit, or that another lane has;
- a component, or a listed module, in two lanes or twice in one, and a
  listed module that is no shared module;
- a lane whose registered budget and the 600 s for the extraction of its
  targets, the extraction margin, are more than the shard limit of 3,300 s
  ([shard plan and disk guard](#shard-plan-and-disk-guard)), so that a lane
  has at most 2,700 s;
- a component of a hand-written module that no lane holds, a shared module
  that no lane lists, and shared modules in two lanes;
- a formal target whose `module` is no component of a lane; a planned
  target needs no lane, and a component of a lane needs no hand-written
  module.

The lanes are neither a registry nor on the statement side, so the
[guard](#guard) requires no label for a change of them. The job
`formal limits` fails on a lane name that is not of these characters or
that another lane has, on a component in two lanes, and on a lane whose
budget and the extraction margin are more than the shard limit, as the
check does ([CI job](#ci-job)); the other rules are the check's alone. The
merge checks that the base rounds of the qualification job and of the
lanes held the modules that the lanes give them
([shards and merge](#shards-and-merge)).

### Shards and merge

The gate runs as parts of one commit: the qualification job,
`cargo xtask formal run --shard qualification`; each lane of the
[lanes](#lanes), in two runs, its base run,
`cargo xtask formal run --shard lane/<name> --keep`, and then its
comparator run, `cargo xtask formal run --shard lane/<name> --comparator`;
and each part of each formal target of the registry,
`cargo xtask formal run --shard target/<name>/<i>`
([proof targets](#proof-targets)). `cargo xtask formal merge` combines
their receipts into the
conclusion of the whole gate. A run without `--shard` and `--target` has
every phase in one process, with one base round over every hand-written
module; local runs and the measurement jobs of the workflow `formal measure`
such as `leanchecker fresh` ([CI job](#ci-job)) use it, and its receipt is
no part of a merge. `--shard` cannot be given with
`--target`, and `--comparator` only with `--shard lane/<name>`: otherwise
the command exits with 2 before a run starts.
In CI the jobs `formal run`, `formal lane <name>`, which runs the
comparator run of its lane after its base run, `formal shard <name>/<i>` and
`formal parts` of the workflow `formal` run these parts and their merge,
and the workflow `formal calibration` runs those of the calibration
([CI job](#ci-job), [calibration target](#calibration-target)); the
[toolchain canary](#toolchain-canary) runs the parts without a merge. These parts
and their merge are the default way of running the gate in CI, and the
jobs `formal merge`, `formal axioms`, `formal leanchecker` and
`formal comparator` of the workflow `formal`, which judge the record of
the merge, are among the required checks of `main`.

- **The qualification job** has the [guard](#guard) on a pull request, the
  [qualification](#qualification) and its [base round](#base-round): that
  of the modules below `Krepi/Qualification/`, with the generated modules
  of the proof cases of the qualification, and the checks of every
  hand-written module, the statement hash, the file and source rules, the
  text of the premises, the list of the modules with the part that holds each, and what
  the [waivers](#waivers) that hold leave out of them. It extracts no target
  and runs none. Its budget is the gate's 7,200 s, and its disk guard
  counts `qualification` alone.
- **The base run of a lane** has the extraction of the targets of the
  lane, whose commands are those of the unit `base/lane/<name>` of its
  round, and the base round of the lane: its own hand-written modules,
  with the generated modules of its targets, built, audited and replayed
  from a root module of their own. Its deadline is 300 s for its start and
  its closing steps, the registered budget of the lane and 600 s, the
  extraction margin, which the phase `extraction` has: at most the shard
  limit of 3,300 s ([lanes](#lanes)). It writes its receipt in its run
  directory as the base record of the lane, `base.json` with schema 1, in
  place of `receipt.json`, and keeps its stage with `--keep` for the
  comparator run. Its disk guard counts the lane.
- **The comparator run of a lane** has the phase `comparator` alone
  ([comparator](#comparator)): it takes the one base record of the lane of
  the same commit, tree, image and run of CI below the runs directory,
  continues the deadline of that base run, checks the proved statements of
  the lane in the stage that the base run kept, prints the terms of the
  [premises](#premises) of its targets, and writes the receipt of the lane,
  below. Its phase has at most 1,800 s, and its disk guard counts the lane.
- **A part of a target**, `target/<name>/<i>` of the `k` parts of its
  target, has the extraction of that formal target, whose commands are
  those of its unit, and the phase `targets` for it: its build, the seed,
  type check, audit, terms of [premises](#premises), declaration ranges and
  the registered [mutants](#mutants) of the part. Only the first part judges
  the target, its build, type check, audit, terms and declaration range, and
  concludes its unit; each other part builds the seed alone, without judging it, and
  runs its mutants on it ([proof targets](#proof-targets)). It has no
  guard, qualification or base round, and lists the hand-written Lean
  modules of the snapshot as the base round does, without building or
  auditing them, which the lanes do. Its budget is 300 s for its start and
  its closing steps and the registered budget of the part, which its
  extraction shares. Its disk guard counts its part alone. A part of a
  planned or unknown target, or one that its target does not have, is a
  tool failure before the phases. Its receipt records the part and its
  seed in `part` ([receipt](#receipt)).
- **A run of `cargo xtask formal run --target NAME...`** runs the named
  targets in the same way, each whole, its unit and every mutant of its
  parts: their extraction, planned targets included, and the phase
  `targets` for the formal ones, without the guard, the qualification and
  the base round, as a run of `cargo xtask formal mutants` does
  ([source mutants and survivors](#source-mutants-and-survivors)). Its
  budget is 300 s and the registered budgets of its targets, each the sum
  of those of its parts. Its receipt is `SCOPED` and no part of a merge.
- **The receipt of a part** names its part in `shard` and has the mode
  that `KREPI_FORMAL_TRIGGER` gives ([receipt](#receipt)), `MANUAL`
  without it, never `SCOPED`; it is complete by the rule of a run of the
  whole gate over its own units ([results](#results)).

The receipt of a lane is that of its comparator run, which reads the base
record again as it ends: a record whose SHA-256 is not the one that the
run took at its start is a tool failure of the run. Otherwise the receipt
holds the phases, units, failures, extracted targets, base round and lane
record of the base run with its own; the commands of the base run, with
the paths of their logs from the run directory of the comparator run,
`../<run>/logs/...`, and then its own, numbered after them and timed from
the start of the base run; the start and the budgets of the base run, the
sum of the seconds of both runs, the larger memory peaks and the least
free disk of both and the free disk at the start of the base run; and
`base_record`, the SHA-256 of the base record, the run, start and seconds
of the base run, the start and seconds of the comparator run, and what this
printed of the premises ([receipt](#receipt)). When the comparator run finds
no base record of the lane, or more than one, its receipt has its own units
alone, `NOT_RUN`, and is a tool failure ([comparator](#comparator)).

`cargo xtask formal merge [--calibration] RECEIPT...` runs on the host in a
checkout of the commit of the receipts; it pulls no image and runs no proof
tool. It reads the registry, `statements.json`, the qualification cases,
the lanes and the waiver record of the checkout, those of the calibration
target, which has no waiver record, with `--calibration`, and judges the
[waivers](#waivers) on the UTC date of the clock of its host.
Where it is given the receipts of several attempts of one part, only that
of the latest attempt counts and the others are listed as superseded; a
receipt without a numeric attempt counts as the earliest, and two receipts
of one part and one attempt are two receipts of the part. It gives the
conclusion of the whole gate only when:

1. every receipt can be read and parses, has schema 7 and a part, and its
   commit and tree are those of the checkout, whose gate inputs are clean,
   whose registry, `statements.json`, qualification cases and lanes can be
   read and keep their rules and whose waiver record, where it can be read,
   keeps its rules (a missing or unreadable record has no
   [waivers](#waivers)), and the clock of the host gives a date from
   1970-01-01 to 9999-12-31;
2. each receipt of the commit started from the gate inputs of the
   checkout, its `inputs.before` ([receipt](#receipt)), which its commit
   and tree imply, so that this only guards against a receipt without them;
3. every receipt names one and the same image;
4. every receipt has one and the same trigger: the mode, `ref` and
   `run_id` of its `trigger`, whatever its event and attempt;
5. one receipt is of the qualification job, one of each lane of the
   checkout and one of each part of each formal target, and none is of
   another part;
6. each unit that the checkout registers, of the qualification and of the
   base round of the qualification job, of the base round and of the
   comparator of each lane, and of each formal target with its registered
   mutants, has exactly one conclusion among the receipts, which the
   receipt of the part that holds the unit gives: the unit of a target its
   first part, and the unit of a registered mutant the part that the
   registry gives it; and no receipt concludes another unit;
7. the receipt of the qualification job lists the hand-written modules,
   and the checks below find nothing.

The first four checks judge what the base rounds of the qualification job
and of the lanes held, from `handwritten`, `left_out` and `lane` of their
receipts, the fifth the seeds of the parts of the targets, from their
`part`, and the last what the targets printed of the premises, from
`proof_targets` and, in the receipts of the lanes, `base_record`
([receipt](#receipt)). Each is `true` in `checks` of the
record when it finds nothing, and each finding is a problem:

- **`coverage`**: each hand-written module that the qualification job
  lists is held by exactly one of the job and the lanes, and each module
  that they hold is in that list;
- **`names`**: no public constant that the audit of a base round reports
  for the modules of its root, below, is declared by two parts, but a
  theorem that each part declares with the same fingerprint, the hash of
  its type and its universe parameters, as Lean declares the `congr_eq`
  equations that it generates for a `match` in each module that uses
  them. The check lets through only such a theorem and reports every other
  pair of constants of one name: a theorem and a definition, two theorems
  of different types or universe parameters, and also a theorem and an
  axiom of one type, which Lean 4.35.0 imports together. Lean also
  requires two theorems of one name to have the same `all`, the names of
  their mutual block, which the check does not compare;
- **`waivers`**: each lane leaves out of its round exactly those of its
  modules that the qualification job lists in `left_out`, the closure of
  what the waivers that held for it leave out;
- **`extraction`**: the lane of each formal target outside the waivers
  that hold on the date of the merge, the lane of its `module`, extracted
  it;
- **`seeds`**: the receipt of each part of a formal target records its
  part, and the parts of one target took the same seed: the same tree of
  the extracted workspace, image and SHA-256 of each file that Aeneas
  wrote, and each built it, or none did, as where the proofs of the target
  do not build and its first part rejects it. The build products are not
  compared, since the build of a seed is not shown to be reproducible to
  the byte;
- **`premises`**: for each [premise](#premises) of the registry, the target
  that takes it and the one that proves it each printed its side once, with
  as many lines as Lean counted, each whole and in its place, which describe
  each constant that they name and no other; both sides are the same; and no
  target printed another side. Each target also printed its side once in the
  comparator run of its lane, with the same lines as in its part, so the
  terms that are compared are those of the proofs that the comparator
  judged. A finding names the premise and where its sides, or the two prints
  of a side, begin to differ. A premise is not compared, which is no finding,
  where a waiver that holds covers the target that takes it, or where the
  unit of one of the two targets, or its `comparator/<target>`, is not
  `VERIFIED`, which the merge judges by the unit; but a waiver of the target
  that proves it alone is a finding, since what the other target assumes then
  rests on nothing: a waiver must cover both. A target that no waiver covers
  and whose two units are `VERIFIED` has a finding without its side in its
  lane, as has one without a unit `comparator/<target>`. The check is `null`
  where it finds nothing and a premise was not compared, or the registry has
  none; `premises` of the record says why each was not.

Without the receipt of the qualification job, which is a problem already,
the first four checks are `false`.

When a condition fails, the merge gives no conclusion: it is `TOOL_FAILURE`
and not complete, with each problem. Otherwise its status is that of a run
of the whole gate with the failures of the receipts and the merged units,
`SCOPED` in place of `VERIFIED` when a unit is `SCOPED`, and it is complete
when every receipt is: a target that the proofs reject, whose mutants did
not run, makes it `REJECTED` and not complete, and a part that the disk
guard refused makes it `TOOL_FAILURE` and not complete, where that run
itself is `NOT_RUN`. With no formal target in the registry, the receipts of
the qualification job and of the lanes alone are merged. Each run
whose job names its image compares that reference with the pin of its
snapshot, so the merge records the image that the receipts name and does
not compare it with the pin.

The units of the targets of the waivers that hold on the date of the merge,
with their registered mutants and the `base/<theorem>` of each statement
in a proof module of these targets that the base round leaves out, and the
parts of these targets are recorded and not required. A
statement in a module that the base round leaves out only because the
module imports what a waiver leaves out stays required: its `SCOPED`
`base/<theorem>` fails the merge ([waivers](#waivers)). The merge passes
when it has no problem, every other unit is `VERIFIED` and no other part
has a failure. A waiver is used when a unit of its targets is not
`VERIFIED`, a part of them has a failure or a premise that they take was
not compared, and a merge that passes with a
used waiver is `REJECTED`: a waiver only lets the merge pass. A merge
whose units are all `VERIFIED`, whose parts have no failure and whose
waivers cover no target with a premise is
`VERIFIED`, with its waivers unused. A merge without a waiver that holds
passes only when every unit is `VERIFIED` and no part has a failure. A
waiver that expires after the base run of a lane and before the merge
leaves a target out of the lane that no waiver covers at the merge: the
check `extraction` fails and the merge gives no conclusion; running the
merge again does not help, the gate must run again.

The merge also judges three hard gates, each from its own entries among the
kept receipts and over the same waivers: an entry holds when it passed or
is `VERIFIED`, or when it is of a target of a waiver that holds, as above.
Every gate fails when the merge has a problem.

- **`axioms`** passes when each receipt with a base round, of the
  qualification job and of each lane, has an audit, a command of its round
  that checks `Audit.lean` (the runs that count heartbeats are no audit),
  each audit of the receipts, those of the parts of the targets included,
  holds, and each unit `base`, `base/lane/<name>`, `base/<theorem>` and
  `target/<name>`, without the units of mutants, holds.
- **`leanchecker`** passes when each receipt with a base round has exactly
  one replay with `leanchecker`, that of its round with `--fresh` of its
  root module `Krepi`, and it passed; no waiver covers it.
- **`comparator`** passes when each unit `comparator/lane/<name>`,
  `comparator/<target>` and `comparator` holds, and so without such a unit.

A gate that passes says only that its own entries hold: a merge whose
other units or parts fail does not pass, whatever its gates.

Each part runs in a job of its own: the qualification job in `formal run`,
the two runs of a lane in `formal lane <name>`, and each part of a target
in `formal shard <name>/<i>`, so that the job of a lane takes the `seconds` of
both its runs, which its receipt sums. The synthetic wall clock is the
longest chain of these jobs that their `needs` in the workflow `formal`
give, each job after those that it needs, by the sum of their `seconds`,
and the seconds of the merge, from the start of its job, which the job
gives in `KREPI_FORMAL_MERGE_STARTED` as Unix seconds (the merge jobs of CI
take the start of the runner's worker process, else that of their first
step), to the end of the command; it is the command's own seconds without
that variable or with one that is not a Unix time before the command. The
jobs of the parts need only `formal limits`, so the chain is the slowest
job; the merge keeps their `needs` in a table that a test holds equal to
the workflow. The `seconds` of a part do not count the pull of the image
and the build of xtask in its job. The gate's wall-clock limit is 3,600 s,
300 s of which are the merge's, so the registered budget of a part of a
target, and that of a lane with the extraction margin, is at most 3,300 s
([shard plan and disk guard](#shard-plan-and-disk-guard), [lanes](#lanes)).
A synthetic wall clock above 2,880 s, 80% of the limit, is flagged in the
record and the summary, and so is each job whose `seconds` are above
2,880 s, and each part whose cgroup memory peak is above
13,372,738,764 B, 80% of the 16,715,923,456 B of memory of the runner of
CI. The flags change no conclusion.

The merge writes `artifacts/formal/merge/record.json` and its summary
`summary.md`, prints the summary, and exits with 0 when it passes and 1
otherwise, with 2 on a usage error, or with 120 when it cannot write them,
the record then on standard error. The summary has the conclusion and the
synthetic wall clock, the trigger, a line
`- checks: axioms pass, leanchecker pass, comparator pass` with `fail` for
each hard gate that fails, that the merge passes when it is not
`VERIFIED`, each waiver that holds, each premise that was not compared,
each flag and each problem; the trigger, the jobs, the parts, the waivers,
the premises and the problems are escaped, so that none splits a line. The record has schema 4 and the form of a receipt
([receipt](#receipt)):

| Field | Content |
| --- | --- |
| `schema` | `4` |
| `status`, `complete` | The conclusion, as above |
| `passes` | Whether the merge passes, as above |
| `gates` | Whether each hard gate passes: `axioms`, `leanchecker` and `comparator`, as above |
| `commit`, `tree` | Those of the checkout, or `null` when they cannot be read |
| `inputs` | The object of each gate input of the checkout, as `inputs.before` of a receipt, or `null` when it cannot be read |
| `image` | The one image that the receipts name, or `null` |
| `trigger`, `ref`, `run_id` | The one mode, `ref` and `run_id` of the triggers of the receipts, or `null` |
| `planned_statements` | The number of planned statements of `statements.json`, or `null` when it cannot be read |
| `waiver_date` | The UTC date on which the merge judged the waivers, or `null` when the clock gives none |
| `waivers` | Each waiver that holds on that date: `waiver`, its entry of the waiver record, and `used`, whether the merge used it |
| `parts` | Each receipt given, in order: `receipt`, its path; `sha256`, of its bytes, or `null`; and when it parses, `shard`, `job`, the job that runs its part, `run_id`, `attempt`, `superseded`, `status`, `complete`, `seconds` and the `cgroup_memory_peak` of its `resources`; `over_seconds`, whether the `seconds` of its job are above 2,880 s, as above; and `over_memory`, whether its peak is above 13,372,738,764 B, or `null` without a peak |
| `units` | Each registered unit with its phase, status and reason |
| `axioms` | Each theorem that the base rounds of the qualification job and of the lanes audited, with the axioms that the audit reported for it, the report of the gate `axioms` |
| `checks` | Whether each check found nothing: `coverage`, `names`, `waivers`, `extraction`, `seeds` and `premises`, which may be `null`, as above |
| `premises` | Why each premise that was not compared was not, by its definition |
| `jobs` | Each job of the parts that the merge kept, by its name: `seconds`, the sum of the `seconds` of its receipts; `over_seconds`, whether these are above 2,880 s; and `cgroup_memory_peak`, the largest of its receipts, with `over_memory`, as for a part |
| `chain`, `chain_seconds`, `merge_seconds`, `merge_from`, `wall_clock_seconds`, `over_80_percent` | The synthetic wall clock: the longest chain of jobs, the first first, and the sum of their seconds, the merge from its `job` or its `command`, the sum of both and whether it is above 2,880 s |
| `problems` | Each condition that fails |

For example, with values that are only an illustration:

```json
{
  "schema": 4,
  "status": "VERIFIED",
  "complete": true,
  "passes": true,
  "gates": {
    "axioms": true,
    "leanchecker": true,
    "comparator": true
  },
  "commit": "cccccccccccccccccccccccccccccccccccccccc",
  "tree": "dddddddddddddddddddddddddddddddddddddddd",
  "inputs": {
    "kernel": {
      "mode": "040000",
      "type": "tree",
      "oid": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    },
    "xtask": null
  },
  "image": "ghcr.io/o/r@sha256:9999999999999999999999999999999999999999999999999999999999999999",
  "trigger": "REQUIRED",
  "ref": "refs/pull/7/merge",
  "run_id": "123",
  "planned_statements": 0,
  "waiver_date": "2026-11-13",
  "waivers": [
    {
      "waiver": {
        "reason": "The proofs wait for a fix of the tool.",
        "scope": [
          "t"
        ],
        "expires": "2026-12-01",
        "author": "someone"
      },
      "used": false
    }
  ],
  "parts": [
    {
      "receipt": "artifacts/parts/qualification/receipt.json",
      "sha256": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
      "shard": "qualification",
      "job": "formal run",
      "run_id": "123",
      "attempt": "1",
      "superseded": false,
      "status": "VERIFIED",
      "complete": true,
      "seconds": 1095.7,
      "cgroup_memory_peak": 10429386752,
      "over_seconds": false,
      "over_memory": false
    }
  ],
  "units": {
    "base": {
      "phase": "base",
      "status": "VERIFIED",
      "reason": null
    }
  },
  "axioms": {
    "Krepi.Proofs.Counter.t": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "checks": {
    "coverage": true,
    "names": true,
    "waivers": true,
    "extraction": true,
    "seeds": true,
    "premises": null
  },
  "premises": {},
  "jobs": {
    "formal run": {
      "seconds": 1095.7,
      "over_seconds": false,
      "cgroup_memory_peak": 10429386752,
      "over_memory": false
    }
  },
  "chain": [
    "formal run"
  ],
  "chain_seconds": 1095.7,
  "merge_seconds": 62.0,
  "merge_from": "job",
  "wall_clock_seconds": 1157.7,
  "over_80_percent": false,
  "problems": []
}
```

`cargo xtask formal receipt` judges a record against a checkout
([current and fresh records](#current-and-fresh-records)).

### Waivers

`verification/waivers.json`, the waiver record, is a gate input with
schema 1 and a list `waivers`, and is committed empty. Each waiver has

- `reason`, why the targets that it covers may stay unverified;
- `scope`, the names of the registered targets that it covers;
- `expires`, the last UTC date on which it holds, as `YYYY-MM-DD`;
- `author`, the author of the pull request that adds it.

A waiver holds on each date up to its expiry, that date included; dates
in this form sort as text in the order of the calendar.
`cargo xtask formal check` refuses a record of another schema or with an
unknown field, and a waiver with a blank reason or author, an empty scope,
a name in it that `verification/targets.json` does not register, or an
expiry that is not a date of the calendar in that form. A planned target
may be named, and a name may repeat. A record that is missing or cannot
be read has no waivers, and the layout of the
[calibration target](#calibration-target) has no record.

The qualification job reads the record of its export when its
[base round](#base-round) starts, and the base run of a lane when its
extraction starts, each with the UTC date of the clock of its host; a
lane leaves the formal targets of the waivers that hold then out of its
extraction, and both leave what these waivers leave out out of their base
round. A record that breaks its rules, or a clock that reads before
1970-01-01 or after 9999-12-31, stops the phase as a tool failure. The
base round leaves out the proof modules of those targets that no other
formal target lists, and every hand-written module that imports a module
left out, or a generated module of such a target,
`KrepiGen.<module>.<file>`, unless a formal target outside the waivers
lists it: such a module of a target fails the build, as the import of any
missing module does. The qualification job records what is left out of
all the hand-written modules, with the target of each, in `left_out` of
its receipt, and each lane, in its lane record, what it left out of its
own modules; the merge requires the two to agree
([shards and merge](#shards-and-merge)). The round neither builds nor
checks a statement whose module is left out: its `base/<theorem>` is
`SCOPED`, with the reason that the waiver of the target leaves the module
out of the base round, and is a unit of that target when the module is one
of its proof modules. A waiver of a target that proves a registered
statement in one of its proof modules that the round leaves out is
therefore always used: the round leaves the statement unchecked, so a
merge that passes is `REJECTED`, never `VERIFIED`, and `cargo xtask formal
receipt` calls its record `WAIVED` at best, not `CURRENT`, even when the
part of the target is `VERIFIED`; once the waiver has expired, the record
is not current ([current and fresh records](#current-and-fresh-records)).
The [source rules](#source-rules) still apply to every tracked Lean file,
those left out included, in the qualification job. The part of a waived
target runs as any other. A run without `--shard`, the part of a target
and the comparator run of a lane do not read the record, and the layout of
the calibration target has none.

`cargo xtask formal merge` reads the record of the checkout and judges it
on the UTC date of the clock of its host; a record that breaks its rules,
or a clock that gives no date, leaves the merge without a conclusion
([shards and merge](#shards-and-merge)). The units of the targets of the
waivers that hold then, the `comparator/<target>` of each among them,
their parts and the `base/<theorem>` of each statement in a proof module
of theirs that the base round leaves out are recorded and not required:
the merge passes over their failures, records
each waiver that holds and whether it used it, and stays `REJECTED` when
it used one. A premise is not compared where a waiver covers the target
that takes it, which uses the waiver; where one covers the target that
proves it, one must cover the target that takes it too. A waiver covers no
unit of the qualification, not the units `base` and `premises`, and no
`base/<theorem>` of a module that the base round leaves out only because
the module imports what a waiver leaves out:
that unit is `SCOPED` and fails the merge. Nor does a waiver cover the unit
`comparator/lane/<name>` of a lane, which holds the statements of its
modules that no formal target or two formal targets list: a waiver of one
of two such targets leaves such a module in the base round, where it is
checked, and waivers of all of them leave it out, which makes the unit
`SCOPED` and fails the merge. The hard gates of the merge pass over the
commands and units of the same targets in the same way, so the merge and
its three gates can pass while the record is `REJECTED`; the replays of
`leanchecker`, commands of the units of the base rounds, are never covered
([shards and merge](#shards-and-merge)).

`cargo xtask formal receipt` calls a record that passes with a used waiver
`WAIVED`, not `CURRENT`, and only while each waiver that it used holds on
the UTC date of the clock of its host; with `--require-fresh` it refuses
every record that holds a waiver, used or not, even one that has expired
since ([current and fresh records](#current-and-fresh-records)).

### Current and fresh records

`cargo xtask formal receipt [--require-fresh] [RECORD]` judges the record
of a merge, by default `artifacts/formal/merge/record.json`, against the
checkout, in the production layout. It runs no tool and proves nothing. A
record that cannot be read, that does not parse or whose `schema` is not 4
([shards and merge](#shards-and-merge)), such as a record of schema 3,
which has no `checks`, is not current. A record is
`CURRENT` when

1. its `inputs` are the objects of the gate inputs of the commit checked
   out ([gate inputs and snapshot](#gate-inputs-and-snapshot)), and the
   gate inputs of the checkout are clean. The commit and the tree are not
   compared, so the record of a head is current for every commit with the
   same gate inputs, such as the merge of its pull request into `main`; a
   change outside the gate inputs, such as below `docs/` or `user/`, leaves
   the record current;
2. its `image` is the reference that the image pin of the checkout names
   ([image pin](#image-pin));
3. each unit that the checkout registers, of the qualification, of the
   base round, of the comparator and of each formal target with its
   registered mutants, has
   exactly one conclusion among its `units`, and it concludes no other
   unit;
4. it has no problem, is `VERIFIED` and complete, and passes.

A record that fails only the last condition, because it is not `VERIFIED`
or not complete, and passes with a waiver that it used, passed the merge
only through its waivers ([waivers](#waivers)). It is `WAIVED` when each
waiver that it used still holds on the UTC date of the clock of the host,
and not current otherwise, or when the clock gives no date.

With `--require-fresh`, a current record must also be fresh: its trigger
is `REQUIRED`, `FORCED_FULL` or `WEEKLY` with a `run_id`, the mode of a run
of CI, so that neither a run of named targets, which is `SCOPED`, nor a run
without `KREPI_FORMAL_TRIGGER`, which is `MANUAL`, is fresh; its
`planned_statements` are 0; and it holds no waiver. A run of the gate
starts only from clean gate inputs ([gate run](#gate-run)), so a
`VERIFIED` record is of a run from a clean checkout. With
`--require-fresh` no record is `WAIVED`.

The command prints `formal receipt:` and the verdict, `CURRENT`,
`CURRENT and fresh`, `WAIVED`, `CURRENT, not fresh` or `not CURRENT`; a
line `commit` with the commit of the record; a line `trigger` with its
mode, `ref` and `run_id`, `none` for each that it lacks; a line for each
waiver that the record holds, as the summary of the merge writes it; and a
line for each reason against the record, each condition that fails. The
values of the record and the reasons are escaped, so that none splits a
line. It exits with 0 when the record is current, and fresh when
`--require-fresh` is given, with 3 when it is waived, with 1 otherwise and
with 2 on a usage error. In CI, the job `formal merge` reads the record
of a manual or scheduled run of `main` back with `--require-fresh`, which
changes no verdict, and the job `formal receipt review` judges the record
of the head of a pull request merged into `main` whose change affects the
gate ([CI job](#ci-job)).

### Extraction

An extraction, in `extract.rs`, translates the Rust items that it starts
from into Lean. It needs at least one root, and a work directory that no
extraction has used: a request without a root, or a work directory that
already holds `extract.llbc`, `aeneas/` or `target/`, is an internal error,
and nothing runs. It runs two commands of its unit:

- Charon, in the package that it extracts:
  `charon cargo --preset=aeneas --sysroot default --start-from <roots separated by commas> [--opaque <pattern>]... --dest-file <work>/extract.llbc -- --lib --locked`,
  followed by `--target aarch64-unknown-none` for a kernel target;
- Aeneas, in the work directory:
  `aeneas -backend lean -namespace KrepiGen.<module> -split-files -subdir KrepiGen/<module path> -emit-json -no-progress-bar -sequential -dest <work>/aeneas <work>/extract.llbc`.

Aeneas starts only when Charon passed and wrote `extract.llbc`; otherwise
it is `NOT_RUN` (see [results](#results)). Aeneas runs on one thread,
because its pool of threads takes a time that varies with the load of the
machine and, after an internal exception, can go on to report errors in
other functions. Both commands have `<work>/target` as their Cargo target
directory, which is removed when they have ended; one that cannot be
removed is an internal error. Before Aeneas is classified, the gate reads
`translation.json` and the Lean files in
`<work>/aeneas/KrepiGen/<module path>`, and takes the SHA-256 of each; a
file that cannot be read, a `translation.json` that is not one, and a
missing `translation.json` after Aeneas exited with 0 make Aeneas a tool
failure. Aeneas writes `translation.json` at the end of every run; after
any other exit, a missing one is no translation. Of `translation.json` the
gate reads `rust_name`, `lean_name`, `lean_file`, `is_local`, `is_opaque`,
`source.file` and `loop.is_body` of each function, and `rust_name`,
`lean_name`, `lean_file` and `is_local` of each type, global, trait
declaration and trait implementation; every one of them but `loop` must be
there, and other fields are not read.

What the extraction gives:

| Item | Content |
| --- | --- |
| Complete | Aeneas exited with 0, reported no `[Error]` and wrote at least one Lean file |
| Diagnostics | The `[Error]` and `[Warn ]` messages of Aeneas and the lines of Charon that start with `error:` or `error[`, with terminal escapes removed |
| External functions | The Rust names of the functions translated without a body whose Lean file is `FunsExternal_Template.lean`, local ones among them |
| External types | The Rust names of the types whose Lean file is `TypesExternal_Template.lean` |
| Loops | Each local function with a body whose `loop` record is not a body, as its Lean name below the namespace of the extraction and its source file |
| Local functions | The Rust name, source file and Lean name of each function of the crate, with a body or without one |

`verification/extraction.toml`, schema 1, states how Charon compiles each
crate that the gate extracts. Its section `qualification` gives the triple of
each host of the tool manifest, `aarch64-unknown-linux-gnu` and
`aarch64-apple-darwin`, and empty `features` and `cfg`: Charon is given no
`--target` and adds the host's triple itself, and the gate passes no
features and no `cfg` settings. Its section `kernel` gives the extraction
triple, `aarch64-unknown-none`, for which the gate has Cargo compile the
root package of the kernel workspace, from which every kernel target is
extracted without `-p`, and empty `features` and `cfg`, since the gate
passes neither. The qualification stops when the file of the export does
not have exactly these hosts, names features or `cfg` settings, or gives
the kernel another triple.

Charon builds the package that it extracts with `cargo build` without
`--release`, in the dev profile. The root manifest of the kernel workspace
may not have a `[profile.dev]` ([source layout](architecture.md#source-layout)),
and the Cargo configuration of the repository sets none, so the extraction
sees Cargo's dev profile, with `debug-assertions` and `overflow-checks` on,
while the images are built in the release profile, with `overflow-checks`
on and `debug-assertions` off. A `debug_assert!` is therefore checked only
in what the gate extracts, and `cfg!(debug_assertions)` has another value
in the extraction than in the images; only review keeps such code out of
what is proved
([rule 7](conventions/provable-subset.md#7-no-shape-changing-cfg)). The triples of the qualification crate record what Charon chooses
on each host; nothing passes them to Charon, and the gate does not check
their values.

The extraction triple is a pin of the gate, whose standard library the
image that holds the tools installs ([tool checks](#tool-checks)). It is
not the target of the kernel images, `aarch64-unknown-none-softfloat`,
whose soft-float ABI keeps compiled kernel code off the FP/SIMD registers
at EL1, where FP/SIMD instructions trap
([floating-point state](architecture.md#floating-point-state)). The two
triples have the same architecture, OS and data layout and differ in the
floating-point ABI, the target feature `neon` and linker arguments. The
kernel crates use no floating point and no `cfg` condition on the ABI or
on a target feature, so Charon translates the same source for both
triples.

### Qualification

The qualification phase, in `qualify.rs`, checks the pinned tools against
the code shapes of the qualification crate before anything relies on them.
The qualification job and a run without `--shard` and `--target` have
it, with a budget of 3,600 s; the runs of a lane, the part of a target and
a run of `cargo xtask formal run --target` do not.

The crate `verification/qualification/` holds one module per shape. It is a
workspace of its own with its own `Cargo.lock` and depends on no crate, so
that Charon compiles it alone, offline and `--locked`. Its manifest may hold
only `[package]` with `name`, `version`, `edition`, `license`, `publish` and
`description`, an empty `[workspace]`, `[lib]` with `path`, and
`[lints]` with `rust`, and the package has no `build.rs`: dependencies,
features, a build script, profiles and patches would change what Cargo
compiles, and Charon reads `[package.metadata.charon]` in addition to its
arguments. The phase stops when the crate in the export is otherwise. The
cases are in `verification/qualification/cases.json`, schema 1, in the
order in which they run:

| Field | Meaning |
| --- | --- |
| `name` | The case, a word of ASCII letters, digits, `-` and `_`, given once |
| `module` | The module path of its translation below `KrepiGen`, such as `Qual.Arithmetic` |
| `start_from` | The roots of its extraction; empty for a case with `parts` |
| `parts` | Optional. Modules below the case's, each with its own `start_from`, which are extracted one by one and imported together |
| `opaque` | Optional. Patterns of items that the extraction translates without their bodies |
| `expect` | `translated`, `ill-typed` or `rejected` |
| `type_errors_in` | For an ill-typed case alone: the file of the case's directory of generated modules in which every type error lies, such as `Funs.lean` |
| `models` | Optional. A directory below `verification/externals/` with the reviewed external declarations that replace the templates of the case |
| `diagnostics`, `external_functions`, `external_types` | The exact [diagnostics and external items](#extraction) of the extraction |
| `loop_sources` | Optional. The exact loops of the extraction with their source files |
| `proof` | Optional, for a translated case: `module`, a module below `Krepi.Qualification`, and `theorems`, the theorems below that module that it proves about the translation |

A field that is not in this table, and a case that does not follow it,
stop the phase. The phase reads `cases.json` from the checkout at the start
of the run, to register its units, and stops when the export's file is not
the same. Its units are each case, `qualification/<case>`, and each theorem
of a case, `qualification/<case>/<theorem>`. The unit tests in
`xtask/src/krepi/cases.rs` hold the names of the committed cases, in their
order, to the list there, and the numbers of the cases and of their units to
the counts there, so a change that adds a case, or adds or removes a theorem
of a case, updates that file too.

Each case runs in a new directory of the run, `work/cases/<case>/`:

1. The [extraction](#extraction) of the case in that directory, or of each
   of its parts in `parts/<n>/`, from the crate of the export. Each
   extraction's Cargo target directory is removed when it ends; its LLBC
   file and the output of Aeneas, also those of each part, are removed
   once the case is concluded, which for a case with a stage is after its
   generated files are installed there, unless the run keeps its work
   directory ([layout](#layout)).
2. The comparison of the extraction with the case: whether it is complete,
   with a complete translation expected for `translated` and `ill-typed`
   and a rejection for `rejected`, and the sets of diagnostics, external
   functions, external types and, when the case records them, loops. Each
   item that is missing or extra is a difference, so a shape that starts to
   translate after a tool change is one too.
3. For a case that expects a translation and whose extraction is complete,
   the stage `stage/`: the project files of `verification/` of the export,
   the Lean files that Aeneas wrote, with the templates of external items
   renamed to `FunsExternal.lean` and `TypesExternal.lean`, and two links
   below `artifacts/formal/lake` to the Aeneas Lean library of the
   installation and to its packages, which are read in place and never
   copied. A case with `models` gets its reviewed declarations in place of
   the templates, and the definitions of
   `verification/Krepi/Qualification/Models/`. A reviewed file may declare
   with `axiom`, after any attributes and modifiers such as `public`, only
   what its template declares, and may not use `sorry`; otherwise it is not
   installed, which is a difference. A case with parts
   gets the module `KrepiGen.<module>.Check`, written by the gate, which
   imports the `Funs` module of each part.
4. The build of the stage with
   `lake build --no-cache --wfail KrepiGen.<module>.Funs`, or the `Check`
   module of a case with parts, at the call site of the qualification
   builds, or of the ill-typed builds for an ill-typed case. A translated
   case must build. An ill-typed case must exit with 1 with at least one
   error in the files directly in its directory of generated modules, every
   one of them in the file that it records, and every `error:` and
   `warning:` line of the log must name that file, apart from Lake's closing
   lines; a build that passes, or an error elsewhere, is a difference.
   Nothing of a case that expects a rejection is built, and when the
   extraction of a case that expects a translation is not complete, the
   build is `NOT_RUN`.
5. For a case with `proof`, when its generated code built: the build of the
   proof module, copied from the export, with
   `lake build --no-cache --wfail`, and its audit, a file `Audit.lean` that
   is not a module, imports the proof module and has one `#print axioms`
   line for each theorem, checked with `lake env lean Audit.lean` at the
   call site of the case audits. Otherwise both are `NOT_RUN`.

A case is `VERIFIED` without a difference and `REJECTED` with its
differences. A theorem is `REJECTED` when its case is not as expected, its
case did not build its generated code, its proof does not build, the audit
does not report it, reports a theorem that was not requested or exits with a
status other than 0, or the theorem depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound` and the axioms that the
templates of its own case declare; each extraction owns its external
declarations, so a case's theorems are audited in its own Lean environment.
Otherwise it is `VERIFIED`. The build and the audit of a proof are commands
of its case, so a tool failure among the commands of a case decides the
case and each of its theorems. A stage or a file of the run that cannot be
created or written is an internal error, which stops the phase; the cases
after it are then `NOT_RUN`.

The proofs `Krepi.Qualification.Arithmetic`, `Checked` and `SingleLoop` are
module files that import the generated definitions of their case. The
reviewed external declarations of the cases `str_from`, `match-machine-arc`
and `term-layout-cut` in `verification/externals/Qual/` use definitions in
`verification/Krepi/Qualification/Models/`, namespace
`Krepi.Qualification.Models`: the structure `alloc.sync.Arc` with `clone`
and `deref`, and the decoding of a `&str` into a `String`. They are written
from the types that those declarations need and from the documentation of
the Rust standard library, declare no axiom, and serve only the type
checking of these cases: they are not [models](#models), are not
registered in `models.json`, are not compared with the standard library,
and enter neither a proof target nor the [trusted boundary](#trusted-boundary).

An expectation records what the pinned tools give. When a tool change
changes the conclusion of a case, its new expectation is explained case by
case, with an independent review of the explanations, before the case is
changed. The cases taken from the CAS project were recorded with its
earlier Charon and Aeneas; the 27 whose conclusion the pinned tools change
record what the pinned tools give, and the
[porting record](porting/verification-qualification.md#revised-expectations)
explains each with its evidence.

### Base round

The base round, in `base.rs`, builds, audits and replays hand-written
Lean of the snapshot with the generated modules of the proof cases of the
qualification and of the targets that the run extracted, with a budget of
3,600 s. It runs over a part of the hand-written modules, as the
[lanes](#lanes) divide them: in the qualification job, after the
qualification, over the modules below `Krepi/Qualification/`, with the
proof cases; in the base run of a lane, after the
extraction of its targets, over its own modules, those of its components
and the shared modules that it lists, with the generated modules of its
targets; and in a run without `--shard` and `--target`, after the
qualification and the extraction, over all of them. A module of no lane is
in no part, so that the merge finds it held by none. The qualification job
of the [calibration target](#calibration-target) has no module and no
proof case, so its root imports no module; its round builds, audits and
replays that root all the same, as the hard gates of the merge require of
each base round. The part of a target,
the comparator run of a lane and a run of
`cargo xtask formal run --target` have no base round. Its units are
`base`, or `base/lane/<name>` in a lane, and `base/<theorem>` for each
statement that `statements.json` registers as proved in a module of its
part; the phase reads that file and the lanes from the checkout at the
start of the run, to register its units, and stops when one cannot be
read or the export's `statements.json` is not the same. A planned
statement has no unit. Other theorems that the audit lists, such as the
qualification theorems and unregistered ones, are judged within the unit
of the round, which the rest of this section calls `base`. The
qualification job and a run without a part also have the unit `premises`,
the rules and the text check of the premises of the snapshot
([proof targets](#proof-targets)): it is `REJECTED` with their problems and
`VERIFIED` without one, as where no target registers a premise.

A lane extracts the formal targets of its components, as the `module` of a
target names its component, the planned targets of its components whose
generated modules its own modules import, and every other target whose
generated modules the hand-written modules that its own modules reach
import, which it extracts for the stage alone; the lane record of its
receipt gives each with its role, `formal`, `planned` or `cone`
([receipt](#receipt)). The qualification job extracts no target.

The round reads `statements.json`, `axioms.json` and `tcb.json` of the
export; a file that cannot be read, or does not follow its schema, stops
the phase. Then it

1. computes the statement hash of the snapshot commit
   ([statements and proofs](#statements-and-proofs)) and rejects the round
   when `statements.json` records another;
2. lists the `.lean` files below `verification/` of the snapshot commit with
   `git ls-tree`, but those of the calibration project, which are in its
   own layout, and rejects the round for a symbolic link, for a file
   below neither `verification/Krepi/` nor `verification/externals/`, such
   as `verification/Krepi.lean`, for a file whose path does not name a
   Lean module, and for a file that breaks a
   [source rule](#source-rules). A lane leaves step 1 and these rules to the
   qualification job: it lists the files in the same way and rejects its
   round only for a file below neither directory, and its
   `statement_hash` holds two empty strings;
3. creates the stage `work/base/stage/` as the qualification creates the
   stage of a case: the project files of the export, its module files below
   `verification/Krepi/` whose paths name modules but those that the
   [waivers](#waivers) leave out, so that no file that
   step 2 rejects for its form reaches the root, the two links to the
   installation, and, for each
   qualification case with a proof whose generated code built, the
   generated modules as the case installed them, the reviewed external
   declarations of a case with `models` among them, in the qualification
   job and a run without a part, and, for each target that the run
   extracted, its generated modules as its stage holds them.
   When the generated code of such a case did not build, or the generated
   definitions of a target do not type-check, nothing is built, audited or
   replayed: `base` and each of its theorems are concluded from the
   commands of the case or of the target, so that a tool failure there
   forces them, and they are `REJECTED` otherwise. In the layout of the
   [calibration target](#calibration-target), the qualification proofs are
   in another Lake project, and the round has no proof case;
4. writes the root module `Krepi`, a module file with a `public import` of
   each module of its part in the stage, sorted: the hand-written modules
   of the part and the generated modules of the proof cases and of the
   targets that the run extracted, in a lane but those of the targets that
   it extracted for the stage alone, so that a module of the part that
   nothing imports is built, audited and replayed as well; in a run without
   a part these are all the modules below `Krepi` and `KrepiGen` in the
   stage. The other modules of the stage are built only as far as the root
   imports them. The library `KrepiRoot` of `lakefile.toml` builds it as
   `+Krepi`; the library `Krepi` takes only the modules below the root, so
   that a stage without the root, such as that of a qualification case,
   still builds by default; the [comparator](#comparator) of a lane gives
   it the root alone. In the qualification job and a run without a
   part, the round rejects a planned statement whose module has no file.

No problem of these steps stops the commands, so that the audit and
`leanchecker` judge what they find themselves. The commands run in the
stage's `verification/`, in this order:

| Command | Call site | Cap |
| --- | --- | --- |
| `lake build --no-cache --wfail +Krepi`; with planned statements, `+M` for each module that the root imports that is not the module of a planned statement | Base build | 7,200 s |
| With planned statements, `lake build --no-cache +Krepi` | Base build | 7,200 s |
| `lake env lean Audit.lean` | Axiom audit | 1,800 s |
| `lake env leanchecker --fresh Krepi` | `leanchecker` | None |
| `lean --version` | `leanchecker` | None |
| `lake env lean --json .heartbeats/<file>`, for each own file with theorems | Axiom audit | 1,800 s |

After a command that was a tool failure or met a budget, no later command
starts. The audit and `leanchecker` start only after the builds passed; a
proof failure of the audit does not stop `leanchecker`, whose result does
not depend on it.

**Builds.** The statement side and the proof files without planned
theorems build with `--wfail`, so that any warning fails the build,
``declaration uses `sorry` `` included, also when Lake replays it from a
dependency: a proved file that imports a planned file fails. The second
build, of the root without `--wfail`, adds the planned modules, and each
line of its log that starts with `warning: ` or `error: ` must be the
warning ``declaration uses `sorry` `` in the file of a planned module; any
other rejects the round. krepi's own modules are every module below `Krepi` in
the stage but the root, and the reviewed external declarations installed for
qualification cases, `KrepiGen.<module>.FunsExternal` and
`TypesExternal`. A failed build is a proof failure when its log has an
error or a warning whose line names the file of an own module, and a tool
failure otherwise ([results](#results)).

`cargo xtask formal check` refuses the import of a planned file before any
build: it reports each hand-written module that is not the module of a
planned statement and reaches one through the imports of the file headers,
with the path. For this it takes neither the proofs nor the waivers into
account, so it differs from the builds in three cases:

- a module whose proof is finished while its statement is still registered
  as `planned` may not be imported either; with the statement registered as
  `proved` it may;
- a module that a [waiver](#waivers) leaves out of the round is reported as
  any other, though neither the qualification job nor a lane builds it;
- a planned module that imports a planned module of another lane is not
  reported, and the round of its lane rejects it, since the second build
  accepts the warnings of the planned modules of the part alone.

**Audit.** `Audit.lean` is not a module. It imports `Lean`, whose
elaborator its programs use also when the root imports no module, and the
root, sets `pp.privateNames`, states `example : S := t` for the theorem
`t` of each proved statement `S` of a module of the part in the stage, and
runs a program that, for each own module that the root imports, prints a
marker, runs `#print axioms` on each theorem constant of the module that
is not private, not an internal detail and not the theorem of a planned
statement, prints the module that declares each of its native-decision
axioms, and prints the line at which each theorem's declaration range
starts; it then prints, for each proved statement, the module that defines
`S` and whether the type of `t` in the environment is the constant `S`
itself. The `example` alone would not show that: elaborating `t` against
`S` may insert a coercion, apply an instance or fill an argument that the
proofs declare. A second program prints
`krepi-name <constant> <kind> <fingerprint>` for each constant of each
module that the root imports that is neither private nor an internal
detail, as that module declares it: its kind, `theorem` or `other`, and
the fingerprint `<hash>[<parameters>]`: the hash of its type, which Lean
computes from the structure of the type alone, so that it is the same in
every environment for the same type, and its universe parameters,
separated by commas. These are the public constants of the round, which
its lane record lists for the check `names` of the merge ([shards
and merge](#shards-and-merge)). The hash is Lean's 32-bit structural hash
of the type (`Expr.hash`), not a cryptographic one, and the fingerprint
leaves out `all`, the names of the mutual block of a theorem: two theorems
of one name whose types have the same hash, or that differ in `all` alone,
pass the check `names`. That weakens only the check that stands in for
importing every hand-written module together; no conclusion rests on it,
since each part builds, audits, replays and compares its own theorems.
The list of theorems is Lean's, so it
holds the theorems that Lean generates, such as `injEq` and `congr_eq`
lemmas, and theorems that a metaprogram adds; Lean generates the
`congr_eq` equations of a `match` in each module that uses them, so two
parts may declare the same theorem, which the check admits. A constant
that is an internal detail is not in the list, so the check does not see
two such constants of one name, which Lean would not import together. The
round rejects

- an axiom of a theorem that the allowlist does not allow for its kind;
- a registered proved theorem that the audit does not report in its
  registered module, or whose type is not the statement constant itself,
  without arguments, whether or not its `example` checks;
- a statement that is not defined in an own module outside `Krepi.Proofs`;
- an own module that the root imports without its marker, and an error
  at another line of the audit file.

The allowlist is one table of data in `lean.rs`, by the kind of the
theorem's module. Besides `propext`, `Classical.choice` and `Quot.sound`,
it allows:

| Kind | Modules | Also allowed |
| --- | --- | --- |
| Specification | Own modules below `Krepi` outside `Krepi.Proofs` that are not the proof module of a qualification case | Nothing |
| Qualification | The proof module of a qualification case, and the reviewed external declarations installed for the case | The axioms that the case's generated files declare |
| Target | Modules below `Krepi.Proofs` | The names in `axioms.json`; the axioms of the native decisions of a declaration that a `native-decision` item of `tcb.json` names, declared in the hand-written module of the item's `file`; the axioms of the native decisions of a lemma of the Aeneas Lean library that a `library-native-decision` item names, `_private.<source>.0.<declaration>._native.<tactic>.ax_<i>_<j>` declared in the item's `source`; and an axiom that a generated or reviewed external file of the stage declares and whose name starts with the `prefix` of an `axiom-pattern` item, in whole components |

`sorryAx` is in no row. The case audits of the qualification use the same
table with the qualification kind. A theorem of a proof module of a target
may also use the declarations that the templates of the target keep, its
unconstrained and cut items, and the `trusted_axioms` of the target, in
the audit of the base round as in that of the
[target](#proof-targets). In the base round, a module below
`Krepi.Proofs` that no formal target lists belongs to a planned target
that the run extracted when its imports, directly or through hand-written
modules, reach the generated modules of that target and of no other, and
its theorems may then use the same; a module that reaches those of two
or more targets, such as a composition proof, belongs to none.
Lean 4.35.0 gives each native
decision an axiom of its own, `<declaration>._native.<tactic>.ax_<i>_<j>`,
where the tactic is `native_decide`, `decide` or `bv_decide`, with
`_private.<module>.0.` before it in a module file. A name with a component
`_native` is such an axiom: only a `native-decision` or a
`library-native-decision` item allows it, for a target theorem, and
`axioms.json` refuses such names. Any module could declare an axiom of
such a name without the kernel, so the item allows it only when the audit
finds it declared in the module of the item's `file`, or, for a
`library-native-decision` item, in its `source`; such an item allows
the axioms of its lemma alone, not those of another lemma of the module.
A pull request that adds an item to `tcb.json` or changes the reason of
one needs the label `spec`, by the registry rules of the [guard](#guard).

`verification/axioms.json` has schema 1 and a list `axioms`, each with
`name`, `source`, the module of the Aeneas Lean library that declares the
axiom, and `reason`. `verification/tcb.json` has schema 1 and a list
`items`, each with the `kind` `native-decision`, with `file`, a tracked
hand-written file, `declaration` and `reason`, or `axiom-pattern`, with
`prefix` and `reason`, or `library-native-decision`, with `source`, the
module of the Aeneas Lean library that declares a lemma proved by a
native decision, `declaration`, the lemma, and `reason`; a `source` that
does not start with `Aeneas.` is refused. Other kinds are refused until
the trusted base is classified, and unknown fields are refused in both
files.

**Replay.** `leanchecker --fresh Krepi` imports the root module and checks
again in the kernel, starting from an empty environment, every declaration
that the import brings in but unsafe and partial ones: those of every
module of the stage that the root imports, directly or through others,
krepi's own and the generated ones, and those of Lean, the Aeneas Lean
library and its packages that they import. A declaration of a module of
another lane that no module of the part imports is replayed in that lane
alone. The stage's
build directory is new in every run, so that no earlier output is
replayed. An exit with 0 passes. Another exit is a proof failure, which
rejects the round with the output, whose lines name the declaration but
not its module, when the output has a kernel message about something other
than a deterministic timeout, excessive memory, deep recursion or an
interruption; otherwise, such as when `leanchecker` finds no built root
module, it is a tool failure.
`leanchecker` has no version option. The receipt records the output of
`lean --version`, which must exit with 0 and print a line that starts with
`Lean (version `, else it is a tool failure, and the SHA-256 of the
`leanchecker` of the installation, which `lake env` finds first on `PATH`.
That program loads the kernel from the Lean shared library, so the
checker is identified by the download digest of the Lean archive in the
tool manifest and, in CI, by the digest of the image. The receipt also
records the module of the replay, its seconds, and the largest maximum
resident set of a process that the run had collected when it ended, with
whether that grew during the replay, so that it is then the replay's own
and otherwise bounds it from above.

**Heartbeats.** Only theorems with a declaration range are counted. For
each own file with such theorems, the round writes a copy below
`.heartbeats/` with Mathlib's `#count_heartbeats in` inserted before each
of them, at the line at which its declaration range starts when a
declaration command starts there, and reads the counts that
`lake env lean --json` prints for the copy. A declaration command starts
at a line whose first token is a doc comment, an attribute, one of the
modifiers `public`, `private`, `protected` and `nonrec`, `theorem` or
`lemma`, unless the line lies in the header of a command before which a
count is inserted on an earlier line, up to the line of its keyword, the
first name outside the brackets of its attributes that is no modifier. A theorem whose range
starts inside another command, such as a `where` clause, or the theorem
`<name>.mvcgen_spec` that `@[step]` adds at its attribute after the doc
comment of a theorem on an earlier line, has no count, nor have
the theorems of a file whose command ends by itself with a status other
than 0; the receipt records why. A theorem that an attribute adds in the
header of a declaration of another kind, such as `@[ext]` after the doc
comment of a structure, gets a line inserted there, so the copy does not
parse and the theorems of its file have no counts. A theorem without a declaration range,
such as one that Lean generates for a structure or a `match`, has no count
and no such record. `#count_heartbeats` is Mathlib's, so a file that
imports neither Mathlib nor the Aeneas Lean library, which imports it,
gets no counts either. A count is that of elaborating the declaration
synchronously without a limit. In every measurement it was above the
smallest `maxHeartbeats` with which the declaration elaborates with
`Elab.async` off: on the qualification proofs by at most 2 % of that limit
plus 50, and on a small `ring` proof of the test fixtures by 59 over a
limit of 313. Counts decide nothing, but a heartbeat command that is a
tool failure or meets a budget forces `base` as any command of a unit
does.

**Installation.** The qualification and the base round list the Aeneas
Lean library of the installation, with its packages, and the Lean
toolchain, at their start and at their end, without following symbolic
links below them: the path, mode, size, modification and change times and
link target of each entry. Any difference stops the phase as a tool
failure that names up to 20 paths, so that a tool that writes to the
installation is a tool failure of the run. The run lists them as well
before its first phase and after its last, also when a phase stopped, so
that a command of the extraction, of a target or of a mutant that writes
them is a tool failure of the run too. In the image, the installation
belongs to root, every user can read it and none but root can write it. CI
runs the gate there as the runner's user, on a read-only root file system
([CI job](#ci-job)), and the gate refuses to run as root or as the owner of
the installation ([image pin](#image-pin)).

**Conclusions.** `base`, or `base/lane/<name>`, is `VERIFIED` when the
round has no problem and no command forced it, and `REJECTED` with its
problems otherwise: the statement hash, the file and source rules, the
modules of planned statements, a build that failed with messages in own
modules, messages of the planned build other than the `sorry` warning, the
axioms of unregistered theorems, missing markers, errors in the audit file
and the kernel reports of `leanchecker`. Each `base/<theorem>` is
`REJECTED` with its own problems, and when the build failed or
`leanchecker` reported a declaration that the kernel rejects, and
`VERIFIED` otherwise; the other audited theorems get their status in the
receipt the same way. A tool failure among the round's commands forces
`base` and each of its theorems. A `base/<theorem>` whose module a waiver
leaves out is `SCOPED` ([waivers](#waivers)).

### Source rules

The `lean` step of `cargo xtask check` reads each tracked `.lean` file
below `verification/`, which must be a UTF-8 regular file, with the
`tcb.json` of its Lake project: `verification/tcb.json`, or for a file of
the Lake project of the [calibration target](#calibration-target), that
project's own. The base round reads each such file of the snapshot in the
Lake project of its layout, with the same rules. They read Lean's tokens:
comments, string literals, raw string literals and character literals are
skipped, but the `{}` parts of a string are read as code, as an
interpolated string reads them:

- the file lies below `Krepi/` of its Lake project, `verification/Krepi/`
  or that of the calibration target, or below `verification/externals/`,
  and is a module file: its header starts with `module`;
- `native_decide`, `bv_decide`, and the name `native`, which `decide`
  takes as an option, such as in `decide +native` or in a configuration
  `{ native := true }` defined elsewhere, appear only in a file that a
  `native-decision` item of the `tcb.json` of its project names. The name
  is allowed right after `|` on its line, where it is a constructor, and
  right after `.` on its line unless `:` follows, where it is a constructor
  or a field that is read. A dotted name is one name, so
  `{ w with cfg.native := true }` passes, and only the audit and the
  comparator reject an axiom that it leads to;
- `axiom` appears only below `verification/externals/`;
- no word of the lists from `EFFECTS` to `ACTIONS` in `lean.rs` appears,
  which with the pinned versions run code of the project while Lean builds
  a file or put other code in the place of a definition; each list says
  which library its words come from. They are commands, terms and tactics
  such as `elab`, `initialize`, `run_cmd`, `include_str`, `run_tac` and any
  simproc, `unsafe` and `export`, attributes such as `extern`,
  `implemented_by` and `csimp`, `#eval` in any form and the commands `#…`
  that run code, start a program or ask a server, the options of
  `linarith` whose values Lean runs, options of Lean that start a program,
  write a file or, as `doc.verso`, elaborate what documentation holds, the
  names with which a macro builds syntax without a quotation, such as
  `mkNode`, `Syntax` or `Lean.Parser`, `aesop` and the tactics of Mathlib
  that take its rules, which can be functions of a file, and `ShareCommon`,
  `prevState` and `preState`, by which a pure term takes a value for one of
  another type;
- a word counts in guillemets too, and where Lean ends a number, a field or
  a symbol before it, as in `2elab`, `x.1.elab`, `0#u8elab` and `[MODelab`.
  A few are ordinary names but in one place: `init`, `tactic` and `macro`
  count in a list of attributes, where no `$` may stand either, since a
  macro could give it one of them; `config` and `graphviz` as an option,
  in `(config := …)` and `+graphviz`; and `node`, `atom` and `ident` right
  after a dot;
- `meta` appears only as `meta import` in the header of a file below
  `Krepi/SpecTests/`. A module of `Lean`, `Lake` or `Qq` is imported, and
  `IO`, `Lean` or `Aesop` named, whose functions a `#guard` could run, only
  where the layout names the module, the driver of the
  [differential random tests](#differential-random-tests);
- `macro`, `macro_rules`, `syntax`, `notation` and their relatives, which
  change how Lean reads what follows, appear only below `Krepi/Proofs/`;
- the words that run code count in strings, comments and guillemets too: after
  an error, Lean may read on within these, as after the `}` of a part of a
  string that is no term, or within the string or the comment that stands in
  the place of the name of a declaration. So the text is read a second time as
  if it had none of them. There a word counts wherever it is in a name, as in
  `xrun_cmd`, but `elab`, `initialize`, `extern`, `meta` and `macro`, with
  which ordinary words begin, only at its end. Not counted there are `export`,
  `IO` and `Lean`, which run nothing alone, `notation`, `syntax` and their
  relatives, which expand to text of the file, and in a proof `macro`, which it
  may have. The words that count in one place alone are looked for there across
  comments and quotes, so no comment stands in a list of attributes or between
  `attribute` and its list, where it could hide the end of the list or its
  beginning; that Lean reads on so is taken from its sources, not from a run. A
  quote in a list of attributes could hide its end too, so after one, as in
  `@[rust_fun "…"]`, the rest of the file counts as in the list: write `foldl f
  0` for the argument `(init := 0)` and `<|` for `$` there. A comment that has
  to name a word of the lists describes it instead;
- what the rules skip has to be what Lean skips. A comment, a string, a
  character and a name in guillemets begin after white space, an open bracket
  or a comma, or as in `s!"…"`: after another character, Lean may read a longer
  token, as in `x//-1`, `xs[0]'a'` and `x...'"'`. Each but a comment has its
  end and only the escapes of a plain literal: after the error in one that it
  refuses, Lean reads on within it, and a command hidden there runs. It can end
  the process with status 0, so that status does not say that a file had no
  error. No string is in the `{}` of another, and right after `/--` or `/-!`
  comes neither a comment, which Lean skips before it reads the text, nor a
  tab, at which it stops;
- a string of a proof, which could be a token of a notation there, holds no
  quote, guillemet, backslash, `--` or `/-`, and does not end as `(-`, `(/`
  or `(r`, with which such a token could hide what follows it;
- a file of the statement side imports neither the root module `Krepi` nor
  a module below `Krepi.Proofs`
  ([statements and proofs](#statements-and-proofs)).

A file that is refused is written otherwise: with a space before the literal
or the comment, a string within a string bound to a name before, the options
of `linarith` given one by one, other words in a comment, and another name for
a constant called `node` or `oracle`. No harmless use of a word is excepted,
such as the attribute `@[elab_as_elim]`, `simp -simprocs`, `aesop` without a
rule of the file, or `export`: a proof does without it.

The `lean` step also reads the `lakefile.toml` of each project, which must
be a tracked UTF-8 regular file and has only the keys of `LAKE_KEYS` in
`lean.rs`, which name packages, libraries and modules. Others give Lean
options or arguments, which hold for every file, or load a plugin or a
library.

Code that runs while Lean builds a file could give a file other terms in
each stage, or write into the outputs of a module built before it. Each
target is built in more than one stage, and the proofs that are judged and
the terms of its premises that are compared come from different ones
([premises](#premises)), so these rules look for what could make the builds
of one commit differ. What they do not see is among the
[limitations](#limitations).

The rules are a lexical check, made before any build. They do not read
generated files, which exist only in stages, and do not expand tactics or
the metaprograms of the libraries: a tactic that wraps a native decision,
such as Aeneas's `bv_tac`, passes them. The audit is the check of the
axioms: it rejects the axiom of such a decision and any other axiom that
no row allows. The
[comparator](#comparator) never permits an axiom private to a proof
module, so it rejects a theorem whose proof makes a native decision in a
proof module, even when a `native-decision` item admits the axiom in the
audit. The Aeneas Lean
library itself declares the native-decision axioms of some of its lemmas,
among them the `bv_mod_size` lemmas that `bv_tac` uses; a target theorem
that depends on one of them fails the audit unless an item of `tcb.json`
admits the axiom, which for such a lemma is its `library-native-decision`
item, and the comparator then permits it. A `native-decision` item admits
the axiom only when the module that declares it is a hand-written one,
below `Krepi`, and the `file` of the item is the path of that module in
the Lake project of the layout; the review that the label `spec` requires
checks that the item belongs in the trusted base.

### Comparator

The comparator of a lane, in `comparator.rs`, checks the theorem of each
proved statement of the lane once more, apart from the audit: Lake's
`lake comparator` builds a challenge, which declares the theorem with the
type of its statement and `sorry` for its proof, and the root module
`Krepi` of the stage of the [base round](#base-round) of the lane, exports
both and requires the theorem of the solution to have exactly the type
that the challenge gives it and to depend on no axiom outside the
permitted list, which it checks on the export of the solution.
`cargo xtask formal run --shard lane/<name> --comparator`, the comparator
run of the lane, runs it after the base run of the lane of the same
commit, on the stage of the base round that the base run kept with
`--keep`, and writes the receipt of the lane
([shards and merge](#shards-and-merge)).

A proved statement belongs to the lane that holds its module
([lanes](#lanes)). The units of a lane are `comparator/<target>` for each
formal target that alone lists the module of a proved statement of the
lane in its `proof_modules`, with those statements, and
`comparator/lane/<name>` with its other proved statements, among them
those of a module that two formal targets list or none; a planned
statement has none. A proved statement of a module that no lane holds is
in the unit `comparator`, which no part concludes, so that the merge gives
no conclusion. A unit of a target thus holds only statements whose
modules a [waiver](#waivers) of the target leaves out of the base round,
and the waiver covers no result of the comparator on a statement that the
round checked. The phase reads them from `statements.json`, the registry
and the lanes of the checkout when the run starts, and stops when it
cannot read them. It

1. reads the base records below the runs directory,
   `artifacts/formal/runs/`, or the directory that `KREPI_FORMAL_RUNS`
   names, and takes the one base record of the same lane, commit, tree,
   image and `run_id` of the trigger; when there is none or more than one,
   as when a build below that directory wrote another, the phase stops, so
   that the units are `NOT_RUN` and the run is a tool failure. The run then
   takes the deadline of the base run, from its start and its budget; the
   commands of the run before its phase, such as those of its export, have
   the deadline that its own start and the same budget give.
   Without a unit, it runs no command, and the
   receipt of the lane has the units of the base run alone; with one, a
   base record without a base round stops the phase as well;
2. adds the Lean library `KrepiChallenge` to the `lakefile.toml` of the
   stage of that round, once however often the comparator runs on it, and
   gives the library `Krepi` of that file the root alone,
   `globs = ["Krepi"]` for `globs = ["Krepi.+"]`. Lake takes the name of
   the solution, `Krepi`, for that library before the root module, and the
   stage of a lane holds the hand-written modules of every part but only
   the generated modules of the targets that the lane extracted, so that a
   build of every module below `Krepi` fails on those of the other parts.
   The build of the solution is thus that of the root and of what it
   imports, which the base round built, and no other module of the stage is
   built;
3. concludes each unit:
   - `SCOPED` when the base round left the statement of one of its
     theorems out under a [waiver](#waivers), which makes
     `comparator/<target>` a unit of the waived target, while no waiver
     covers `comparator`;
   - `NOT_RUN` when the base round did not verify one of its theorems with
     the axioms that the audit reported: the record of the round has no
     entry for it, an entry that is not `VERIFIED`, as after a failed base
     build, an axiom that the allowlist refused or a tool failure, or one
     without axioms. The reason names the theorem and its status there.
     `NOT_RUN` ranks below `REJECTED` ([results](#results)), so that the
     merge keeps the `REJECTED` of the base round;
   - otherwise by `lake comparator --config KrepiChallenge.C<i>.json`,
     run in the stage, where `i` counts the units in the order of their
     names from 0. The challenge `KrepiChallenge.C<i>` imports every
     module that the root of the round imports but the proof modules,
     `Krepi.Proofs`, the modules below it and the proof modules of the
     targets that the base run extracted, and declares each theorem of the
     unit as `public theorem <theorem> : <statement> := sorry`. The
     configuration names the challenge, the solution module `Krepi`, the
     theorems and the permitted axioms. Exit 0 is `VERIFIED`, and exit 1
     `REJECTED`, with the lines of the comparator that hold `error:` or
     `error(<name>):`, unless a line starts with
     `error: Child exited with `: a build or an export in its sandbox did
     not finish, as for a name that the challenge lacks, which is a
     `TOOL_FAILURE`, as is any other status
     ([results](#results));
4. before it concludes a `comparator/<target>` that passed, whose target
   takes or proves a [premise](#premises), prints the terms of its premises
   as the part of the target does, as a command of the unit: so these come
   from the proofs that `leanchecker` and the comparator judged. The program
   runs in a stage of its own, made as each stage is, into which the run
   copies from the stage of the round only `Krepi` and `KrepiGen` of
   `.lake/build/lib/lean`, with every file of each: Lean also reads the
   `.olean.server` and `.olean.private` beside an `.olean`. Each must be a
   regular file. It takes neither the changed `lakefile.toml` nor a
   challenge. The run keeps the terms in the `base_record` of the receipt of
   the lane, and the merge compares them with those that the part of the
   target printed ([shards and merge](#shards-and-merge)). A stage that
   cannot be made, or terms that Lean does not print whole, make the unit a
   `TOOL_FAILURE`, and a premise that Lean cannot be asked for `REJECTED`.

The permitted axioms of a unit are the axioms that the audit of the base
round reported for its theorems, which the round verified, so that the
allowlist admitted each with the sources of its theorem, and `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx` and without a name
`_private.<module>.0.<name>` of a proof module, sorted. They are part of
what the allowlist admits for the target. No registry and no declaration
of the stage adds to them: an axiom that no theorem of the unit uses is not
permitted, whether `axioms.json`, a trusted axiom of the target or a
template declaration names it, and neither is `sorryAx`, even when a
trusted axiom admits it. The standard axioms are always permitted, since
the walk of the comparator over the axioms of a theorem also follows the
constructors and the recursor rules of the inductive types that it uses,
which `#print axioms` does not. So:

- a native decision in a proof module, which `native_decide`,
  `decide +native` and `bv_decide` make, and Aeneas's `bv_tac` when its
  goal reaches the stage of its SAT solver, adds an axiom private to that
  module, which is never permitted: the comparator reports
  `Illegal axiom detected` and the unit is `REJECTED`, even when a
  `native-decision` item admits the axiom in the audit;
- an axiom of a native decision that is not private, and an axiom of
  `axioms.json` or a trusted axiom that a theorem uses and that only
  modules outside the imports of the challenge declare, are permitted but
  missing from the challenge: the comparator cannot export them, and the
  unit is a `TOOL_FAILURE`, with the name in the comparator's standard
  error;
- a native decision of a library that the challenge imports, such as those
  of the Aeneas Lean library behind `bv_tac`, is permitted when the audit
  admitted it.

`lake comparator` builds and exports in a sandbox of bubblewrap, which
clears the environment, sees the file system read-only and lays empty
directories over `/home`, `/root`, `/run/user` and `/tmp`, into which it
binds back only the Lake project, Lean and Lake's home, with the build
directory `.lake` writable. The stage reaches the Aeneas Lean library and
its packages through links outside its Lake project, so the runs
directory must lie outside those directories: in CI, the comparator run
reads it through a second mount at `/krepi-runs`, which
`KREPI_FORMAL_RUNS` names.
Git in the sandbox reads only the system's configuration, `/etc/gitconfig`,
which CI provides to mark every directory as safe, since the packages of
the installation belong to root
([environment of tool commands](#environment-of-tool-commands),
[CI job](#ci-job)). In CI the comparator run runs a copy of xtask that its
job made outside the checkout before the base run, mounted read-only at
`/krepi-xtask`, so that what the base build writes in the checkout does
not change the program that concludes the lane; the stage that it checks
is still the output of that build ([limitations](#limitations)).

In the layout of the [calibration target](#calibration-target), the
comparator runs two more challenges after its first unit when that unit has two
statements A and B, which conclude no unit: `KrepiChallenge.Statement`,
the command of `comparator-negative/statement`, declares the theorem of A
with the statement of B, with the permitted axioms of the unit, and
`KrepiChallenge.Axiom`, that of `comparator-negative/axiom`, declares the
theorem of A with its own statement, with the permitted axioms of the unit
but `propext`. The comparator must reject both: the first because the
statements differ, the second because of `propext`, which every theorem of
the calibration uses. Their classes and logs in the receipt show whether
it did. A first unit that is not checked, or has fewer than two
statements, runs neither.

### Guard

`cargo xtask formal guard --event PATH`, in `guard.rs`, checks a pull
request against the rules for changes of statements, proofs, sources,
registries and tool pins.
`PATH` is the JSON of a `pull_request` event as GitHub writes it, the file
of `GITHUB_EVENT_PATH`, in CI with the labels that the pull request has when
the job reads them ([CI job](#ci-job)); the guard reads
`pull_request.base.sha`, `pull_request.head.sha`, the names of
`pull_request.labels`, and `pull_request.body`, which may be absent or
`null`, and fails on an event without the two commits and the labels. It
runs Git itself in the repository root, with literal pathspecs and without
optional locks, in an
environment of the caller's `PATH` alone with `GIT_CONFIG_NOSYSTEM=1` and
`GIT_CONFIG_GLOBAL=/dev/null`, so that variables such as `GIT_DIR` and
`GIT_INDEX_FILE` and the caller's configuration cannot change what it
reads. The repository must hold both commits and their history. The
command prints `PASSED <rule>` or `FAILED <rule>: <why>` for each rule,
the labels and the statement hash of the head, and exits with 0 when every
rule holds and with 1 when a rule fails or an input cannot be read.
Computing the statement hash writes tree objects into the repository,
through a directory below `artifacts/formal/guard/` that the command
removes.

From Git alone, the guard finds

- the merge base of the two commits, and the paths that changed from it to
  the head, with `git diff --name-status --no-renames`, so that a renamed
  file counts at its old and at its new path
  ([gate inputs and snapshot](#gate-inputs-and-snapshot));
- among those paths, the statement side, the proof files, which are the
  `.lean` files below `verification/Krepi/Proofs/`, and the sources, which
  are the `.rs` files below `kernel/` and `user/`, `build.rs` included;
- among them also the tool pins, `verification/toolchain.json`,
  `verification/extraction.toml` and every path below
  `verification/tooling/`, by their paths alone, so that a change of a
  comment counts too;
- the statements no longer proved: each `name` that `statements.json`
  registers as proved at the merge base and not at the head, because the
  statement became planned, was removed or was renamed;
- the statements restated: each `name` that `statements.json` registers at
  only one of the merge base and the head, that is, a statement added,
  removed or renamed. A registered statement may change its `theorem`, its
  `module` or its `state` without being restated. A pull request that does
  not change `statements.json` restates none;
- the new raised heartbeat limits: in each changed file of the statement
  side or proof file, each text `maxHeartbeats` with the value after it,
  across white space, line breaks, quotes, `»` and `=`, unless the value is
  a number from 1 to Lean's default of 200000, or of 20000 when a namespace
  such as `synthInstance.` comes before the name. Lean takes the option's
  name in `«»` and its value after a line break or a comment, and a value
  of 0 or of another base removes or hides the limit, so any other value,
  a comment before it, or a mention without a value, counts as a raise.
  Each is keyed by its lines, with white space collapsed, and the next line
  that is not blank, and is new when the file at the merge base does not
  have its key. Moving a raise to another declaration is therefore a new
  raise, and lowering a limit is none. A new file of reviewed external
  declarations that keeps the line `set_option maxHeartbeats 1000000` of
  the Aeneas templates raises the limit: its reviewer gives a
  `Heartbeats-Review` or removes the line. A limit that a metaprogram sets
  without the text `maxHeartbeats` is outside this rule;
- what the registry rules below find in `verification/targets.json`,
  `verification/models.json` and `verification/tcb.json`, when the pull
  request changes them: each is read at the merge base and at the head as
  the gate reads it, a side without the file as an empty registry, and
  their targets, mutants and items are compared as values, so that another
  order of the entries, of the theorems of an obligation or of the fields,
  other white space and a default written out change nothing. A registry
  that cannot be read on one side is compared on neither side;
- the statement hash of the head.

The description of the pull request gives these fields, each on a line of
its own as `Name: value`, with spaces around the value allowed. A field
given twice, or with a value of another form, counts as missing. The ids
are opaque; the records that they name are kept outside this repository.
The pull request template, `.github/pull_request_template.md`, ends with
the six fields, empty, and explains them and the label `ai-proof` in a
comment, where no line starts with the name of a field.

| Field | Value |
| --- | --- |
| `Review` | The id of the review of a statement change: 1 to 64 ASCII letters and digits |
| `Approval` | The id of the owner's approval of the change, in the same form |
| `Approved-Statement-Hash` | The statement hash that was approved, 40 lowercase hexadecimal digits |
| `Heartbeats-Review` | The id of the review of a raised heartbeat limit, in the same form as `Review` |
| `Phase` | The phase of the proof work that the pull request belongs to: `statement`, `proof` or `rewrite` |
| `Author` | The opaque id of the author of the pull request, in the same form as `Review` |

The labels are `spec` for a change of statements, for one of the tool pins
and for the registry changes below, `proof` for a change of proofs, and
`ai-proof` for a pull request with proofs that an AI system wrote, which
the guard records and never judges. Other labels are recorded and ignored.
The rules are rows of one table, to which later checks add theirs; each
rule from `registry-target-removed` on fails when it finds something and
the label `spec` is missing:

| Rule | Fails when |
| --- | --- |
| `statement-change-needs-spec` | A path of the statement side changed, or a statement is no longer proved, and the label `spec` is missing |
| `spec-approval` | The label `spec` is present and `Review`, `Approval` or `Approved-Statement-Hash` is missing, or the approved hash is not the statement hash of the head |
| `no-sources-with-proofs-or-statements` | A source changed together with the label `proof`, a changed proof file or a changed path of the statement side |
| `heartbeats-need-review` | A heartbeat limit is newly raised and `Heartbeats-Review` is missing |
| `phase-and-author` | The label `spec` or `proof` is present and `Phase` or `Author` is missing, or `Phase` is not `statement`, `proof` or `rewrite` |
| `proof-of-registered-statements` | A statement is restated and the label `spec` is missing: a proof may only prove a statement that the merge base registers |
| `tool-pins-need-spec` | `verification/toolchain.json`, `verification/extraction.toml` or a path below `verification/tooling/` changed and the label `spec` is missing; a candidate, the image pin and the image recipe are no tool pins |
| `registry-target-removed` | A target of the merge base is not registered at the head |
| `registry-theorem-removed` | A theorem of an obligation of a target of the merge base is not one of that target at the head |
| `registry-mutant-removed` | A mutant of a target of the merge base is not one of that target at the head |
| `registry-proves-narrowed` | A key of `proves` of a target of the merge base is not in that of the target at the head |
| `registry-formal-made-planned` | A formal target of the merge base is planned at the head |
| `registry-unconstrained-added` | A target of the head lists a function in `unconstrained` that it does not list at the merge base |
| `registry-opaque-added` | A target of the head has a cut point, by its pattern, that it does not have at the merge base |
| `registry-trusted-axiom-added` | A target of the head has a trusted axiom, by its name, that it does not have at the merge base, or `tcb.json` has an item, by its kind and its file and declaration, its source and declaration or its prefix, that it does not have there |
| `registry-model-added` | `models.json` has a model, by its name, an item of a model or a target in the `used_by` of a model that it does not have at the merge base, or a target of the head names a `models` directory that it does not name there |
| `registry-obligation-changed` | A target of both commits has other obligations, compared by `id`, `statement` and the set of their theorems |
| `registry-start-from-changed` | A target of both commits has another set of roots in `start_from` |
| `registry-mutant-file-changed` | A mutant of a target of both commits, by its name, has another `file` |
| `registry-mutant-find-changed` | A mutant of a target of both commits, by its name, has another `find` |
| `registry-mutant-replace-changed` | A mutant of a target of both commits, by its name, has another `replace` |
| `registry-mutant-renamed` | A mutant of a target of both commits is missing at the head, where the target has a new mutant with the same `file`, `find` and `replace` |
| `registry-mutant-fails-grown` | A mutant of a target of both commits lists a theorem in `fails` that it does not list at the merge base |
| `registry-trusted-reason-changed` | A trusted axiom or a cut point of a target, or an item of `tcb.json`, that both commits have, has another reason |
| `registry-premise-changed` | A premise of a target, by its `definition`, is registered at only one of the merge base and the head, or has another `restates`, `function`, set of `copies` or list of `parameters` |
| `registry-unreadable` | A changed registry cannot be read at the merge base or at the head |

`proof-of-registered-statements` judges every pull request, whatever its
labels: adding, removing or renaming a statement needs the label `spec`,
and with it the fields that `spec-approval` checks.

The rules of removals compare the targets of the merge base, so a target new
at the head removes nothing; the rules of additions, which widen the trusted
base or the models, compare the head, so a target new at the head adds all
that it has; and the rules of changes compare only the targets and mutants
that both commits have, where a target that gains its first obligation or
root in `start_from` changes them. The rule of the premises compares them
on both sides, those of a target that only one side has included.
Removing a theorem of an obligation also
changes the obligation, and renaming a mutant also removes its old name, so
both rules fail. Tightening a registry, such as making a planned target
formal, removing a trusted axiom, an unconstrained function, a cut point or
an item of the trusted base, or adding a key to `proves`, fails no rule. The
reason of a registry rule starts with what it found, such as
`it removes the targets slots in targets.json`, with each item as
`<value> in <target>` or `<target>/<mutant>`, an item of a model as
`<item> in <model> in models.json` and a target that a model is for as
`<model> for <target> in models.json`, and ends with
`without the label spec`; with the label, `spec-approval` requires the
review and the approval as for a statement change. The approved hash is the
statement hash, which does not cover `targets.json`, `models.json`,
`tcb.json` or the tool pins: one of them changed after the approval leaves
the approval valid, so the reviewer checks those of the head that carries
the label.
Each item of a reason, a path or a value of a registry, is printed escaped,
as `cargo xtask formal impact` prints paths, so that none splits a line.
`cargo xtask formal guard` compares the registries of the production layout,
so a change of those of the [calibration target](#calibration-target) fails
no registry rule.

On a pull request, when `GITHUB_EVENT_NAME` is `pull_request` and
`GITHUB_EVENT_PATH` names the event, `cargo xtask formal run` runs the same
check through the gate's Git in a first phase, `guard`, with a budget of
300 s, and records what it found in the receipt. The phase has no unit: a
failing rule does not change the status of the run, which is about the
proofs, and the standalone command decides. An event that cannot be read,
or a failed Git command, stops the run as an internal error; a registry
that cannot be read does not, as `registry-unreadable` names it. Without a
pull request event, in the runs of a lane, in the part of a target and in
a run of `cargo xtask formal run --target`, the run has no guard phase.

### Results

Every command gets one class from one function, `outcome::classify`, which
every call site uses: `PASSED`, `PROOF_FAILURE`, `TOOL_FAILURE` or
`NOT_RUN`, and `BUDGET`, a tool failure at the limit of a phase, of the
gate or of a target rather than at the cap of the call site. A tool failure is never a
statement about the code. The conventions:

| Result of the command | Call sites | Class |
| --- | --- | --- |
| Ran until its cap | All | `TOOL_FAILURE` |
| Ran until the rest of a budget | All | `BUDGET` |
| Ended by a signal | All | `TOOL_FAILURE` |
| Exited with a status above 128 | All | `TOOL_FAILURE` |
| `lake build` prints `error: Lean exited with code N` with `N` above 128 | The four builds | `TOOL_FAILURE` |
| Exited with 255 | Charon, the `cargo build` of a source mutant | `TOOL_FAILURE` |
| Cargo reports a process ended by a signal, as in `(signal: 9, SIGKILL: kill)` | Charon, the `cargo build` of a source mutant | `TOOL_FAILURE` |
| Exits with an error, and no error names a place in the code | The `cargo build` of a source mutant | `TOOL_FAILURE` |
| Could not start or could not keep its output | All | `TOOL_FAILURE` |
| Ended by itself, and an output file that the gate reads, `translation.json` or a generated Lean file, cannot be read or is not what the tool writes, or `translation.json` is missing after an exit with 0 | Aeneas | `TOOL_FAILURE` |
| The base build fails with errors in krepi's own modules | The base build | `PROOF_FAILURE` |
| The base build fails with warnings only in krepi's own modules | The base build | `PROOF_FAILURE` |
| The base build fails without an error or a warning in krepi's own modules | The base build | `TOOL_FAILURE` |
| The comparator exits with 1 and prints a line that starts with `error: Child exited with ` | The comparator | `TOOL_FAILURE` |
| The comparator exits with 1 otherwise | The comparator | `PROOF_FAILURE` |
| The printer exits with another status than 0 | Declaration ranges, terms of premises | `TOOL_FAILURE` |
| Exited with 0, and the terms of a premise are missing or not as many as Lean counted | Terms of premises | `TOOL_FAILURE` |

A process of the group that survives the kill is a tool failure as well, and
so is any failure of Git or `cargo metadata`, which the gate runs itself,
and any status of the comparator but 0 and 1. Any other non-zero status of
a tool is a `PROOF_FAILURE`, which its call site compares with what it
expects. The call sites are Charon and Aeneas, the qualification builds,
the ill-typed builds and the case audits of the qualification, the base
build, the axiom audit and `leanchecker` of the [base round](#base-round),
the target builds of the [targets](#proof-targets) and their
[mutants](#mutants), whose audits are axiom audits, the declaration ranges
of a target, `lake env lean Ranges.lean` with a cap of 1,800 s, the terms
of its [premises](#premises), `lake env lean --run PremiseTerms.lean` with the
same cap, there and in the comparator part, the `cargo build` of a source
mutant, with a cap of 1,800 s, and the comparator of the
[comparator](#comparator) part.

krepi's own modules, in the rows of the base build, are every module below
`Krepi` but the root module, and the reviewed external declarations
installed for qualification cases. A message counts for them when its
`error:` or `warning:` line names the file of one of them; a message in a
generated file, Lake's own `error: build failed`, a `trace:` line and a
message without a position do not. The base round also reads what
`leanchecker` and `lean --version` print before they are classified: a
`leanchecker` that exits with a status other than 0 without reporting a
kernel problem, and a `lean --version` that does not exit with
0 and print the version, are tool failures, never proof failures. A
heartbeat command that ends by itself with another status is a proof
failure by these conventions, but it decides nothing about the round.

A command that does not start because the command before it did not write
what it needs, such as Aeneas after a Charon that failed, is `NOT_RUN`
with the reason `not started:` and the limit that it would have had. It
decides nothing: the command before it does. When the limit is used up as
well, it is `NOT_RUN` for the budget, as any command whose limit is used
up.

A unit is a registered piece of work that gets exactly one conclusion: a
qualification case, an audited theorem, the base round, a target, a
registered mutant of a target, the source mutants of a run of
`formal mutants`. A phase is a part
of the pipeline with a budget of its own, such as the qualification. A unit
with a command that was a tool failure is concluded `TOOL_FAILURE`, and one
with a command that met a budget, or did not start because its limit was
used up, `BUDGET`, whatever its phase concludes.

The status of a run that the [disk guard](#shard-plan-and-disk-guard)
refused is `NOT_RUN`; otherwise it is the first of these that applies:
`TOOL_FAILURE`, `BUDGET`, `STALE`, `REJECTED`, from its failures and the
conclusions of its units; `TOOL_FAILURE` when a unit was `NOT_RUN`
without another failure; `SCOPED` for a run of named targets; and
`VERIFIED`. The run is a tool failure, and not complete, after an
internal error, such as a host other than `linux-aarch64` or
`darwin-arm64`, a tool manifest or a target registry that cannot be read,
a tool manifest that is not the snapshot's, a failed Git command, a failed
export, a shard plan or a reading of the free space at the start that
cannot be read, a reading of the free space during the run that cannot be
started or panics, a listing of the installation that cannot be taken
before the first phase or after the last or that differs after the last, a
phase that returns an error or panics, a work directory that cannot be
removed or whose removal ends after the deadline of the closing steps, or
a panic of the run itself. After an error of the export or of
its checks, or of a phase, the closing steps still run; an error of the
start ends the run without the second snapshot, and a panic of the run
outside a phase ends it without any later command. The receipt is written in every case. It
is a tool failure as well when the gate inputs are not clean at the start,
when `KREPI_FORMAL_TRIGGER` names no mode of a job of CI
([receipt](#receipt)), when a name given with `--target` is not in
`verification/targets.json` or the target of a shard is not a formal
target of it, and when a registered unit has no conclusion or more than
one, or a conclusion is given for a unit that is not registered. After any
failure before the phases, the refusal of the disk guard included, no phase
runs, and after a phase stops no later phase runs; every registered unit
without a conclusion is then `NOT_RUN`. A run of named targets is
`SCOPED` and is never complete. A run of the whole gate, or of a part
([shards and merge](#shards-and-merge)), is complete when its only failures
are `STALE` and none of its units is `NOT_RUN` or `BUDGET`, so a run that
the disk guard refused is not complete.

The command exits with 0 for `VERIFIED` and `SCOPED` and 1 for any other
status, `NOT_RUN` included, and prints each failure on standard error. It
exits with 2 on a usage error, and by the signal after a stop signal,
without a receipt in both cases; a run that a stop signal ends keeps its
work directory unless the signal arrives once the run has started to
remove it. When the run directory or the receipt cannot be written, it
writes the receipt to standard error and exits with 120.

### Receipt

`receipt.json` has schema 7. It is the pretty form of `serde_json`, with
the fields in the order of the tables below and every map sorted by its
keys; times are seconds, rounded to milliseconds. The base record of a
lane, `base.json`, which its base run writes in place of `receipt.json`,
has the same fields with schema 1, and `base_record` `null`
([shards and merge](#shards-and-merge)).

| Field | Content |
| --- | --- |
| `schema` | `7` |
| `command` | `cargo xtask formal run` |
| `status` | `VERIFIED`, `REJECTED`, `STALE`, `TOOL_FAILURE`, `BUDGET`, `NOT_RUN` or `SCOPED` |
| `complete` | Whether the run is complete, as defined above |
| `trigger` | `mode`: `SCOPED` for a run of named targets; for a run of the whole gate or of a part, the mode that `KREPI_FORMAL_TRIGGER`, the variable through which a job of CI gives the trigger of its run, names, `REQUIRED`, `FORCED_FULL` or `WEEKLY`, and `MANUAL` when it is unset or empty, or when it holds any other value, `SCOPED` and `MANUAL` included, which is a tool failure before the phases ([results](#results)); `event`, `ref`, `run_id` and `attempt`, from `GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_RUN_ID` and `GITHUB_RUN_ATTEMPT`, or `null` |
| `targets` | The names given with `--target`, sorted, or the target of a part of a target; empty for a run of the whole gate, for the qualification job and for the runs of a lane |
| `shard` | The part of a run with `--shard`, `qualification`, `lane/<name>` or `target/<name>/<i>`, or `null` |
| `host` | `linux-aarch64` or `darwin-arm64`, or `null` on another host |
| `image` | The image of a run on `linux-aarch64`, below, or `null` on another host |
| `run`, `directory` | The identifier of the run, and its directory relative to the repository root |
| `started`, `seconds` | The Unix time in seconds at which the run started, and how long it took |
| `commit`, `tree` | The snapshot commit and its root tree, or `null` |
| `inputs` | `before` and `after`, the object of each gate input (`mode`, `type`, `oid`, or `null` when the commit does not have it) at the start and at the end, or `null` when they were not taken; `clean_after`, whether the gate inputs were clean at the end, or `null` |
| `budgets` | `gate_seconds`, 7200 and the budget of each target that the run selects, 7,200 for the qualification job, 300, the registered budget of the lane and 600 for a lane, the budget of its base run, 300 and the budget of the part for a part of a target, 300 and the budgets of its targets for a run of `cargo xtask formal run --target`, or 14,400 for a run of `cargo xtask formal mutants`, whatever the budgets of its targets ([source mutants and survivors](#source-mutants-and-survivors)), and `receipt_margin_seconds`, 300 |
| `resources` | What the run used of the host, below |
| `phases` | For each phase, `budget_seconds`, `seconds` and `ran` |
| `units` | For each unit, its `phase`, its `status` and the `reason` for it, with its paths written as in `failures`, or `null` |
| `qualification` | What the qualification found, below, or `null` when it did not start |
| `base` | What the base round found, below, or `null` when the round stopped before it recorded it |
| `base_record` | For the receipt of a lane, the base record that its comparator run read: `sha256`, of its bytes; `run`, `started` and `seconds`, of the base run; `comparator_started` and `comparator_seconds`, of the comparator run; and `premises`, by target, what the lane printed of the [premises](#premises), in the form of `premises` of a target; or `null` |
| `lane` | For the qualification job and a lane, what its base round held, below, or `null` |
| `handwritten` | For the qualification job, each hand-written module of the Lake project by name, with where its file lies by the [lanes](#lanes): its component, `qualification` or `shared`; or `null` |
| `left_out` | For the qualification job, each hand-written module that the [waivers](#waivers) that hold leave out of the base round, with the target of the waiver; or `null` |
| `part` | For a part of a target, the part and its seed, below, or `null` |
| `source_mutants` | For a run of `cargo xtask formal mutants`, the qualification receipt that it read, its part and its untranslated mutants, below, or `null` |
| `proof_targets` | What the run found for each target that the phase `extraction` took, below, by its name: those that it selects and the formal ones, or in the part of a target and in a run of `cargo xtask formal run --target` those that it selects alone, in a lane the targets of the lane, also one that it did not extract since it registers more than 30 mutants or its module is not a Lean module path |
| `guard` | What the guard found on a pull request, below, or `null` without a pull request event or when its phase did not finish |
| `commands` | Every command, in the order of its `sequence` |
| `failures` | Every failure that is not the conclusion of a unit, with its `status` and `message`. A path in the checkout is written relative to the repository root, and a path outside it, such as that of an installation at `/opt/krepi-formal`, as it is |

The `image` record has these fields:

| Field | Content |
| --- | --- |
| `reference` | The image that the job named in `KREPI_FORMAL_IMAGE`, `<repository>@<digest>`, or `null` without the variable |
| `uid` | The effective user ID of the run |
| `writable` | Whether that user could write the directory of the installation, as the [image pin](#image-pin) describes, or `null` when the run stopped before the check |
| `versions_sha256` | The SHA-256 of `versions.json` of the installation, or `null` when it could not be read |
| `versions` | The whole text of that file, or `null` |
| `os_release` | The whole text of `/etc/os-release`, or `null` |

The manifest and `/etc/os-release` are kept as text, as the image wrote
them, so that the receipt holds the image's own record without a parser
and without a map in the order of a JSON object.

The `resources` record has these fields, each `null` when the host does not
report it:

| Field | Content |
| --- | --- |
| `disk_available_at_start` | The bytes available to users other than root on the file system of the run directory when the run started |
| `disk_least_available` | The least of those bytes during the run: the run reads them at its start and then every second until its phases and its second snapshot have ended; `disk_available_at_start` less this is the disk peak of the run ([shard plan and disk guard](#shard-plan-and-disk-guard)) |
| `largest_process_max_rss` | The largest maximum resident set of a single process that the run collected, or that such a process collected, in bytes: the largest one process, not the sum of processes that ran side by side |
| `cgroup_memory_peak` | `memory.peak` of the run's cgroup under cgroup version 2, in bytes: in CI the container's. It counts the page cache too, such as the build outputs of Mathlib that Lean maps, so it bounds from above what the container held and does not say what the processes needed |

Each command has these fields:

| Field | Content |
| --- | --- |
| `sequence` | The number of the command in the run, from 1, in the order in which the commands started |
| `started` | When the command started, or was found not to start, in seconds from the start of the run |
| `phase`, `unit` | The phase and the unit of the command, or `null` for the commands of the gate itself |
| `site` | `charon`, `aeneas`, `qualification-build`, `ill-typed-build`, `case-audit`, `base-build`, `target-build`, `axiom-audit`, `premise-terms`, `declaration-ranges`, `cargo-check`, `leanchecker`, `comparator`, `git` or `cargo-metadata` |
| `argv` | The program and its arguments |
| `cwd` | The working directory, relative to the repository root |
| `class`, `reason` | The class of the result, and the reason for any class but `PASSED`, with its paths written as in `failures`, or `null`; `argv` keeps the paths that the command was given |
| `exit_code`, `signal`, `timed_out` | The exit status or the signal that ended the command, each `null` otherwise, and whether it ran until its limit |
| `limit_seconds`, `limit` | The limit of the command, and what set it: `cap`, `phase`, `gate` or `target` |
| `seconds` | How long the command ran |
| `group_survived` | Whether processes of its group were still there after the kill |
| `stdout`, `stderr` | `path` relative to the run directory, `bytes` and `sha256` of each output file, or `null` for a command that did not start |

The `qualification` record has `cases_sha256` and `extraction_sha256`, the
SHA-256 of `verification/qualification/cases.json` and
`verification/extraction.toml` of the export, and these maps, which hold
what the phase reached before it ended or stopped:

| Field | Content |
| --- | --- |
| `cases` | For each case: `unit`, `module`, `parts`, `expect` and `models` as `cases.json` gives them; `observed`, what the extraction gave (`complete`, `diagnostics`, `external_functions`, `external_types`, `loop_sources`); `type_errors`, for an ill-typed case whose generated code was built, the recorded `file` and the number of type errors in the case's files (`errors`) and in that file (`in_file`), or `null`; `differences`; `generated`, the SHA-256 of each Lean file that Aeneas wrote, by its path below the output of Aeneas; and `declarations`, the axioms of the templates of a case with a proof |
| `theorems` | For each theorem: its `case`, its `unit`, and the `axioms` that the audit reported for it, or `null` |

The `base` record has these fields:

| Field | Content |
| --- | --- |
| `statements_sha256`, `axioms_sha256`, `tcb_sha256` | The SHA-256 of `verification/statements.json`, `verification/axioms.json` and `verification/tcb.json` of the export |
| `statement_hash` | `recorded`, the hash that `statements.json` records, and `computed`, the statement hash of the snapshot commit; two empty strings in a lane |
| `modules` | The modules that the root module imports |
| `own` | krepi's own modules in the stage, whose messages decide a failed build |
| `planned` | The modules of planned statements, built without `--wfail` |
| `theorems` | For each theorem that the audit reported or `statements.json` registers: its `module`; its `kind`, `specification`, `qualification` or `target`; its `state` in `statements.json`, `proved` or `planned`, or `null` for a theorem that is not registered; the `axioms` that the audit reported, or `null`; its `status`; and its `problems`. The status of a registered proved theorem is that of its unit, that of a planned one `NOT_RUN`, and that of any other `VERIFIED` without problems, `REJECTED` with them, or the status that forced `base` |
| `leanchecker` | `version`, the version line of `lean --version`, or `null`; `sha256`, of the `leanchecker` program; `mode`, `fresh`; `prefixes`, the module that it replays, `Krepi`; `module`, the root module that it imports, `Krepi`; `seconds`, of the replay; `max_rss`, the largest maximum resident set of a process that the run had collected when the replay ended, in bytes, or `null`, an upper bound of the largest resident set of the replay; and `max_rss_own`, whether that grew during the replay, so that it is the replay's own, while otherwise it is that of an earlier process |
| `heartbeats` | `method`, `count_heartbeats`; `counts`, the heartbeats of each theorem with a declaration range; and `missing`, why such a theorem, by its name, or a file, by its path, has none |
| `problems` | The problems that reject `base` |

The `lane` record has these fields:

| Field | Content |
| --- | --- |
| `name` | The name of the lane, or `qualification` |
| `components` | The components of the lane, as the lanes give them |
| `modules` | The hand-written modules of the part, those left out included |
| `left_out` | Those of them that the waivers leave out, with the target of the waiver |
| `constants` | The public constants of the modules that the root imports, as the audit printed them, each `<name> <kind> <fingerprint>`, sorted ([base round](#base-round)); one theorem may be in two parts ([shards and merge](#shards-and-merge)) |
| `targets` | Each target that a lane extracted, with its role: `formal`, a formal target of its components; `planned`, a planned one of them that its own modules import; or `cone`, one that the modules that they reach import, for the stage alone |

The `part` record has these fields:

| Field | Content |
| --- | --- |
| `target`, `i`, `k` | The target, the number of the part, from 1, and the number of the parts of the target |
| `budget_seconds` | The registered budget of the part |
| `judges` | Whether the part judges the target and concludes its unit: the first part alone |
| `source_tree` | The object ID of the tree of the workspace that the target is extracted from, as `inputs.before` gives it, or `null` |
| `image` | The reference of the image, as `image`, or `null` |
| `generated` | The SHA-256 of each Lean file that Aeneas wrote for the target, by its path below the output of Aeneas |
| `seed_built` | Whether the build of the proofs of the target, which seeds its mutants, passed |

The `source_mutants` record has these fields
([source mutants and survivors](#source-mutants-and-survivors)):

| Field | Content |
| --- | --- |
| `qualification` | The qualification receipt that the run read: its `sha256`, of its bytes; the `run_id` of its CI run, its `commit`, `tree` and the reference of its `image`, each `null` when it has none; its `status`; and whether it is `complete`; or `null` when the run did not find exactly one |
| `part` | The part of the run, `<i>/<k>`, or `null` for every mutant of its operators |
| `untranslated` | Each untranslated mutant of the run, by its point, as in the list of survivors without `receipt_sha256`, also when the unit is not `VERIFIED` |

Each record of `proof_targets` has these fields:

| Field | Content |
| --- | --- |
| `unit` | The unit of the target, `target/<name>`, or `null` for a target that the run did not select and extracted for the base round alone |
| `state` | `formal` or `planned`, as the registry gives it |
| `budget_seconds`, `seconds` | The budget of the target, in a part of a target that of the part, and the seconds during which a command of its unit or of the units of its registered mutants ran, the length of the union of their intervals, each from its `started` for its `seconds`, or 0 without a unit |
| `observed` | What the extraction gave, as for a qualification case |
| `generated` | The SHA-256 of each Lean file that Aeneas wrote, by its path below the output of Aeneas |
| `declarations` | The declarations of its templates that stay axioms once its reviewed external declarations are installed |
| `proof_modules` | Its proof modules, as the registry gives them |
| `typed` | Whether its generated definitions type-check with warnings as errors |
| `premises` | What the target printed of the [premises](#premises) that it takes or proves, once its audit passed: for each, its `side`, `consumer` or `provider`, the `definition` of the premise, the `count` of lines that Lean gave and the `lines`, without the tag that Lean printed before each; empty for a target that is not judged or has none, and in a run of `cargo xtask formal mutants` |
| `mutants` | The seconds of the commands of each registered mutant that the run ran, by its name, which run one after another; their intervals count in `seconds`, so these may add up to more than it |
| `problems` | The problems that reject the target |

The `guard` record has these fields:

| Field | Content |
| --- | --- |
| `base`, `head` | The base and head commits of the pull request |
| `merge_base` | Their merge base |
| `labels` | The labels of the event of the run, sorted; the job `formal guard` judges those that the pull request has instead |
| `ai_proof` | Whether it has the label `ai-proof` |
| `statement_hash` | The statement hash of the head |
| `statement_side`, `proofs`, `sources` | The paths of the statement side, the proof files and the sources that changed since the merge base |
| `demoted` | The statements proved at the merge base and not at the head |
| `restated` | The statements registered at only one of the merge base and the head: added, removed or renamed |
| `raised` | The files with a new raised heartbeat limit |
| `rules` | Each rule, with why it fails, or `null` when it holds |

CI keeps the receipts of its runs, so any change of a field takes a new
schema, except that schema 7 is extended in place, with `part`, with
`source_mutants` and with its `untranslated` and with the `premises` of a
target and of a `base_record`, and schema 4 of a merge record with its
`premises` and that of its `checks`, so a receipt or a record written before
a field was added has no such field and reads it as `null`, or as no
untranslated mutant or premise, and a merge reads the receipts of one run
only. Receipts come from two hosts. CI runs the gate on `linux-aarch64` in
the pinned image, as the runner's user, which cannot write the image's
installation, and records the image ([CI job](#ci-job)). Local runs on
`darwin-arm64`, with the installation at `artifacts/formal/tools`, serve
development; there the user owns the installation, the receipt records no
image, and the gate only detects writes to the installation. Only receipts of
CI runs are evidence.

### CI job

The workflow `formal`, `.github/workflows/formal.yml`, runs the gate in CI
as its parts ([shards and merge](#shards-and-merge)) and judges the record
of their merge. It runs on every pull request to `main` when it is opened,
reopened or updated, when a label is added or removed, and when its
description is edited, since the guard reads the labels and the
description; on every push to `main`; on a manual run, whose input `mode`
is `full` or `weekly`, and whose input `mutants` may ask for source
mutants of formal targets; and once a week, on Tuesdays at
12:37 UTC. The runs
of one pull request share a concurrency group, and a newer run cancels an
older one with all its jobs, also those that wait for others, so that no
older run concludes after a newer event; any other run has a group of its
own. A re-run of a run of a pull request keeps the event of that run, so
the first step of each of the six checks below fails on an attempt after
the first unless the run is the newest run of `formal` on a pull request
with the same head, which it asks the API of the workflow runs with the
token of the run: a re-run of an older run fails, though it still joins
the group and cancels a newer run that is in progress, which must then be
re-run by hand. The variable `KREPI_FORMAL_TRIGGER` of the workflow gives the parts
the mode of their trigger ([receipt](#receipt)): `REQUIRED` on a pull
request, `FORCED_FULL` on a manual run `full`, `WEEKLY` on a manual run
`weekly` and on the schedule, and none on a push. The jobs run on a
GitHub-hosted `ubuntu-24.04-arm` runner, may only read the repository's
contents, the six checks and the review below also its workflow runs and
`formal guard` its pull requests, use no stored credentials, and run
actions pinned to full commit SHAs.

The gate runs when the label `full-check` is added to a pull request whose
change affects it, by the decision of the job `formal fast` below, and on
a manual or scheduled run of `main`, whatever the decision; on no other
event. Then the job `formal limits` computes the lanes and the limits of
the parts; the job `formal run` runs the qualification job; beside it, the
job `formal lane <name>` runs each lane of `verification/lanes.json`, its
base run and then its comparator run, the job `formal shard <name>/<i>`
each part of each formal target of the head's registry, and the job
`formal scoped <name>` each planned target that the pull request affects,
alone; and the job `formal parts` merges the receipts of the parts. On a
manual run whose input `mutants` asks for them, the jobs
`formal mutants <target> <n>` run source mutants after the job
`formal run`.
Every
job of the workflow that needs another has a condition that starts with
`!cancelled()`, so that it runs unless the run was cancelled, also when a
job that it needs failed or was skipped, as `formal fast` is on a run of
`main`, and its condition decides the rest.

Six jobs are the checks of the gate: `formal fast` and `formal guard`, and
the four verdicts, `formal merge`, `formal axioms`, `formal leanchecker`
and `formal comparator`, which judge the record of `formal parts`. They
are jobs of the workflow `formal` alone, named as written, without a
matrix, and no other job of the formal workflows has a name that starts
as one of theirs. They are skipped only on `main`: `formal fast` and
`formal guard` on every run of `main` that is not of a pull request, and
the verdicts on a push to `main`, where the job `formal receipt review`
judges the merged head instead. On any other event or ref that they do
not judge, such as a manual run of another branch, each fails, so that no
such run leaves them passed or skipped.

The rules of `main`, a ruleset of the repository, require checks of the
app GitHub Actions to pass on the head of a pull request before it merges.
The required checks are `cargo xtask check`, `check summary`,
`formal fast`, `formal guard`, `formal merge`, `formal axioms`,
`formal leanchecker` and `formal comparator`. Each counts with its newest
run on the head, so an event after the gate ran that fails the verdicts,
such as an edit of the description, blocks the merge until the label
`full-check` is added again. `check summary` waits for the job
`formal step` of the workflow `check`, which runs the formal step of
`cargo xtask check` alone ([vectors in CI](#vectors-in-ci)), so a run of
that workflow passes only when that step passed in the receipt of that job
and the summary succeeded. The head must contain `main`, so after `main`
moves a pull request is updated before it merges, and one whose change
affects the gate runs the gate again. Merging with GitHub and pushing a
merge made locally to `main` are both refused until the checks pass. The
ruleset has no bypass list, so the rules bind administrators too, though
an administrator can change them; deleting `main` or pushing to it other
than as a fast-forward is refused. A merge of a head that contains `main` has
the tree of that head, so `main` then has the tree that the checks judged.
The rules require no approving review, and the checks run the workflows
and the xtask of the head: a pull request that changes them is judged by
its own version, so only review catches a change that weakens them
([limitations](#limitations)).

The steps of the job `formal run`, the qualification job:

1. check out the head of the pull request, or the commit of the run, with
   its whole history, which the guard phase of the gate needs for the
   merge base;
2. record the runner (its user, processors, memory, disk, kernel, and
   Docker's cgroup version and security options), and fail when the
   runner's user is root or does not own the checkout; pull the image by
   the digest of `IMAGE` ([image pin](#image-pin)) and record its digests
   and size; copy the event to `artifacts/formal/event.json`, inside the
   checkout;
3. build xtask on the runner with the Rust toolchain of
   `rust-toolchain.toml`;
4. probe a container of the image with the flags of the gate: the step
   fails unless the user is not root, the root file system is read-only, no
   capability is left in the bounding set, new privileges are off, `lo` is
   the only network interface, every attempt to create a file in or change
   the mode of `lean/`, `backend/`, `bin/`, `rustup/` and `cargo/` of the
   installation fails, and xtask starts in the image;
5. run `cargo xtask formal run --shard qualification`, as the binary of
   step 3, in a container of the image, as the runner's user and group, with
   `--pull never --init --read-only --tmpfs /tmp --cap-drop ALL --security-opt no-new-privileges --network none`,
   the checkout mounted at its own path as the working directory, and the
   variables `GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_RUN_ID`,
   `GITHUB_RUN_ATTEMPT` and `KREPI_FORMAL_TRIGGER` of the run,
   `GITHUB_EVENT_PATH` naming the copied event, and `KREPI_FORMAL_IMAGE`
   naming the image of `IMAGE`, under
   `.github/scripts/deadline.sh --stop-commands`;
6. always, remove the container of the gate if a cancelled step left it;
7. always, with workflow commands turned off, write a summary of the
   receipt to the summary of the workflow run: the status, whether the run
   is complete, its time and that of each phase, the number of units of
   each status, the image, the resources, the rules of the guard, every
   unit that is not `VERIFIED` and every failure. The step fails when the
   gate's step ran and the job left no receipt;
8. always, write `summary.md` (the status, phases, units, resources and
   failures of the receipt, with its SHA-256), and pack the `logs/` of
   the run into `logs.tar.gz`;
9. always, upload the summary, the archive, `job.txt`, the record of
   steps 2 to 4 and of the start of the gate, the event and the receipt
   as the artifact `formal-part-qualification-<commit>-<attempt>`. The
   logs of the run are uploaded only in the archive.

xtask finds the repository through the path at which it was compiled, so
the checkout is mounted at that path; the runner and the image are the same
Ubuntu release, so xtask, built on the runner, runs in the image, as the
probe checks. The runner's user owns the checkout, so
the run directory is its own and Git works in the checkout, while Lake's
Git works in the packages of the installation through `safe.directory`
([environment of tool commands](#environment-of-tool-commands)). The init
process collects processes that leave their group, which the gate as
process 1 would not, and `--pull never` makes a missing image an error
instead of a pull.

The job `formal run` has 145 minutes, whatever the registry and the
lanes: 15 for the steps before the gate's step, whose own limits add up to
14 (2 to check out, 8 to record the runner and pull, 3 to build xtask and 1
for the probe), 127 for the gate's step and 3 for the steps after it.
`deadline.sh` stops the gate at the deadline of the qualification job, its
7,200 s, and the 300 s of its receipt, 125 minutes, and kills it a minute
later, a minute before the limit of its step. So its receipt is written
before its step ends. When the steps use all their time, the limit of the job may
cut the upload; the receipts are still written in the checkout. When the
step of a part is cancelled or reaches its limit, the step after it removes
the container, and the part writes no receipt.

The gate's step fails whenever the gate does not exit with 0, `REJECTED`
included, and so does each step that runs a part in the jobs of the lanes
and of the parts of the targets; nothing marks a failure as expected.

The job `formal limits`, before the parts, checks out the head and
computes from the head's `verification/lanes.json` the jobs of the lanes,
one for each lane, and from its `verification/targets.json` the parts of
the targets, one for each part of each formal target with the budget of
the part, and the jobs of `formal scoped`, one for each planned target
that `formal fast` lists, with the budgets of its parts added; the parts
that the registry gives a target, or one with the budget of the target,
1,800 s unless the registry gives another ([proof
targets](#proof-targets)). The deadline of a part of a target and of a job
of `formal scoped` is 300 s and that budget, and each has the 300 s of its
receipt; the step that runs one has the minutes of its deadline and
receipt, rounded up, and two more, as `deadline.sh` kills its command a
minute after its deadline, and its job 15 minutes before that step, the
step and 3 minutes after it. The deadline of a lane is 300 s, its
registered budget, 2,400 s unless the lanes give another, and the
extraction margin of 600 s; its base step has the minutes of that deadline
and the 300 s of its receipt, rounded up, and two more, 62 for the default
budget, and its job 15 minutes before that step, the step, the 37 minutes
of its comparator's step and 3 minutes after them, 117 for the default
budget. So the receipt of each part is written before its step ends,
however many lanes and formal targets there are. A part of a target whose
registered budget is more than the shard limit of 3,300 s fails the job,
as does a target of more than 4 parts or whose parts have budgets of more
than 7,200 s in all, as `cargo xtask formal check` refuses them ([shards
and merge](#shards-and-merge)), so the job of a part has at most 85
minutes and a job of `formal scoped` at most 150. A job of a hosted runner
ends after 360 minutes; when the budget of a planned target needs a longer
job, or a target name is not of lowercase letters, digits and hyphens, the
job `formal limits` fails, the jobs of the parts and of `formal scoped` do
not run, and the verdicts fail. So it does when the name of a lane is not
of these characters or another lane has it, when a component is in two
lanes, or when the registered budget of a lane and the extraction margin
are more than the shard limit, as `cargo xtask formal check` refuses them
([lanes](#lanes)), so the job of a lane has at most 122 minutes. On a
manual run, the job also expands the input `mutants`, items separated by
spaces, into the jobs `formal mutants <target> <n>`, one for each item,
with `n` its number from 1 among the items of its target in the order of
the input: `<target>` for every operator,
`<target>:<operator>+<operator>` for one or more operators, or
`<target>:<operator>@<i>/<k>` for the `i`-th of `k` intervals of the
mutants of one operator, with `1 <= i <= k <= 4`
([source mutants and survivors](#source-mutants-and-survivors)). It fails
on an item of another form, a target that is not a formal target of the
registry, a word that is not an operator of
`cargo xtask formal mutants`, an interval of more than one operator or
with `i` more than `k`, and a thirteenth item of one target; then the
qualification job, the lanes, the parts and the jobs of `formal mutants`
do not run, and the verdicts fail. On every other event the jobs of
`formal mutants` do not run. The
limits of the jobs of the lanes, of the parts and of `formal scoped` are
expressions of their matrix, so each such job writes its limit as
`::notice title=timeout-minutes::<minutes>`, from which the record of the
run takes it ([testing](conventions/testing.md#entry-points)); every other
job of the workflow has a limit written in it.

Each job `formal lane <name>`, beside `formal run`, runs one lane. It is
prepared as `formal run` is, with the shorter probe of `formal scoped` and
without the event, and in a step of its own after the build copies xtask
to `$RUNNER_TEMP/xtask`, outside the checkout, and records its SHA-256.
Its steps then

1. run the base run of the lane, `cargo xtask formal run --shard
   lane/<name> --keep`, which keeps the stage of its base round for the
   comparator, in a container of the image with the flags of the gate and
   the variables `GITHUB_REF`, `GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`,
   `KREPI_FORMAL_TRIGGER` and `KREPI_FORMAL_IMAGE`, under
   `.github/scripts/deadline.sh --stop-commands` with the minutes of its
   deadline and receipt and a minute for its kill;
2. always, remove the container of the base run if a cancelled step left
   it;
3. unless the run was cancelled or the probe failed, also when the base
   run failed, run the comparator run of the lane, `cargo xtask formal run
   --shard lane/<name> --comparator`, in a container of its own
   ([comparator](#comparator)). Its sandbox needs unprivileged user
   namespaces, so the step allows them on the runner, setting
   `kernel.apparmor_restrict_unprivileged_userns` to 0, and the container
   has, besides the flags and the user of the gate, seccomp and AppArmor
   unconfined, an empty `/run/user` and Docker's masked and read-only
   system paths unconfined. A probe of that container first fails the step
   unless the user is not root, the root file system is read-only, no
   capability is left in the bounding set, new privileges are off and `lo`
   is the only network interface. The run then has the checkout mounted as
   for the base run, the runs directory of the checkout mounted a second
   time at `/krepi-runs`, which `KREPI_FORMAL_RUNS` names, a file that sets
   `safe.directory` to `*` mounted read-only at `/etc/gitconfig`, and the
   variables of the base run, under `deadline.sh --stop-commands` with the
   1,800 s of its phase and the 300 s of its receipt, 35 minutes, and a
   minute for its kill, in a step of 37 minutes; it runs the copy of
   xtask, mounted read-only at `/krepi-xtask`, which the container of the
   base run does not mount, and ends by the deadline of the base run;
4. always, remove the container of the comparator if a cancelled step left
   it, within a minute;
5. always, with workflow commands turned off, write a summary of the base
   record and of the receipt of the lane, with the outcome of both steps,
   the seconds of the replay, the upper bound `max_rss` of its largest
   resident set with `max_rss_own`, whether it is the replay's own
   ([receipt](#receipt)), and the resources, to
   the summary of the workflow run and `summary.md`, and pack the `logs/`
   of both runs into `logs.tar.gz`. The step fails when the comparator's
   step ran and the job left no receipt;
6. always, upload the summary, the archive, `job.txt`, the base record and
   the receipt as `formal-part-lane-<name>-<commit>-<attempt>`.

The failure of one lane cancels no other, and without a lane the job does
not run.

Each job `formal shard <name>/<i>`, beside `formal run`, runs a part of one
formal target. It is prepared as `formal run` is, with the shorter probe of
`formal scoped`, and without the event. Its main command,
`cargo xtask formal run --shard target/<name>/<i>` in a container of the image
with the flags of the gate and the variables `GITHUB_REF`, `GITHUB_RUN_ID`,
`GITHUB_RUN_ATTEMPT`, `KREPI_FORMAL_TRIGGER` and `KREPI_FORMAL_IMAGE`, runs
under `.github/scripts/deadline.sh --stop-commands` with the minutes of its
deadline and receipt and a minute for its kill. The job summarizes the
receipt with workflow commands turned off, writes `summary.md` and
`logs.tar.gz`, and uploads them with `job.txt` and the receipt as
`formal-part-target-<name>-1-<commit>-<attempt>`. The failure of one part
cancels no other, and without a formal target in the registry the job does
not run.

Each job `formal scoped <name>`, beside `formal run`, runs alone a planned
target that the pull request affects, which a whole run does not select:
`cargo xtask formal run --target <name>`, which runs only the part of the
target and concludes it as `SCOPED`, or as `REJECTED` with a problem, one of
its registration included when it has entries in `proves`
([shards and merge](#shards-and-merge)),
with the steps of the shard job and without a trigger. Its main command
runs under `.github/scripts/deadline.sh --stop-commands` in the same way.
The job summarizes the receipt, with workflow commands turned off, and
uploads the receipt, the summary, `job.txt` and the logs packed into
`logs.tar.gz` as `formal-scoped-<name>-<commit>-<attempt>`. Its receipt is
no part of the merge, and the job is no check of the gate. On a run of
`main`, and without an affected planned target, it does not run.

The job `formal parts` runs after `formal run`, the lanes and the parts of
the targets unless the run was cancelled or `formal run` was skipped, also
when a part failed or did not run. It runs on the runner without the
image, and its steps:

1. record the start of the job, that of the runner's worker process or
   else that of the step, in `KREPI_FORMAL_MERGE_STARTED`;
2. check out the head;
3. build xtask on the runner, and record the disk and memory in `job.txt`;
4. download every artifact `formal-part-*-<commit>-*` of the run, of any
   attempt, below `artifacts/formal/parts/`: a single artifact into that
   directory itself, several each into a directory of its own;
5. run `cargo xtask formal merge` with every receipt found there, at any
   depth, under `.github/scripts/deadline.sh --stop-commands` with 2
   minutes and 30 s for its kill and, where the runner has
   `/usr/bin/time`, under `/usr/bin/time -v`, whose record goes to
   `job.txt`, else a line there says that it has none. With `time` in
   front, a SIGTERM, at the deadline or from the runner on a cancellation,
   can end the step before the command has ended, and no SIGKILL follows,
   since `time` ends on it and `timeout` waits for `time` alone;
6. always, record the disk and memory again, and write the summary of the
   merge with workflow commands turned off;
7. always, upload `record.json`, `summary.md` and `job.txt` as
   `formal-merge-<commit>-<attempt>`, the name that the job gives the
   verdicts as its output.

A part without a receipt (cancelled, stopped, or whose upload failed)
makes the merge `TOOL_FAILURE`; a part's own conclusion carries into the
merge as in a run of the whole gate ([shards and merge](#shards-and-merge)).
With no receipt at all, the step fails before the command.

On every event of a pull request, two jobs of the workflow run on the
runner without the image. `formal fast` runs
`cargo xtask formal impact --base` with the base of the pull request, which
lists the merge base, the paths changed since, whether they affect the gate
inputs and the registered targets that they affect, and fails only when it
cannot list them; from the list it gives the decision, `affected` or
`unaffected`, and the planned targets that it lists, by names that the
rule of the registry allows, as its outputs, and it uploads the list as
`formal-impact-<commit>-<attempt>`. `formal guard` runs
`cargo xtask formal guard` with the event of the run ([guard](#guard)), and
its failure fails the job. A step before it replaces the labels of the event
by those that the API gives the pull request at that time, since the run
that is left of those that opening a pull request with labels starts may be
one whose event lacks them; the description, the base and the head stay
those of the event. That step fails when the request fails, when the pull
request has another head than the event, and when its labels lack the one
that the event added or hold the one that it removed. Each first fails on
any event but a pull request and on a re-run of an older run, as above,
then checks out the head with its history, builds xtask, runs its command
under `.github/scripts/deadline.sh --stop-commands` with 1 minute and 30 s
for its kill, and writes what the command printed into the summary of the
workflow run, with each carriage return escaped and indented as code; each
has 10 minutes.

The four verdicts run after `formal fast` and `formal parts`, on the
runner without the image, with 15 minutes for `formal merge` and 6 for the
others. Their first step, the same in all four, judges the event:

- on a pull request, it fails unless `formal fast` succeeded; a change
  that does not affect the gate passes without a record, and one that
  affects it needs the event that runs the gate, the label `full-check`
  added, and fails on any other with `the change affects the gate, which
  did not run on this event`; without a decision the step fails;
- on a manual or scheduled run, the gate ran when the run is of `main`,
  and the step fails otherwise;
- on any other event the step fails;
- on a re-run of an older run of a pull request, as above, it fails
  first;
- when the gate ran, the step fails unless `formal parts` succeeded or
  failed, so that it ran to its end.

A later event of a pull request whose change affects the gate, such as a
push or an edit of its description, therefore makes the verdicts fail
until the label `full-check` is added again on that head. When the gate
ran, each verdict downloads the record from the artifact that
`formal parts` names and requires its `schema` to be 4, its `run_id` that
of the run, its `commit` the head and its `trigger` the mode of the run,
and then `passes` for `formal merge`, and `gates.axioms`,
`gates.leanchecker` or `gates.comparator` for the other three
([shards and merge](#shards-and-merge)). With workflow commands turned off
where they print text of the head, `formal merge` then writes the summary
of the merge into the summary of the workflow run, or the paths of a
change that does not affect the gate; `formal axioms` whether its gate
passes, the axioms of each audited theorem of the record, or that there is
no audited theorem, and each target of a waiver of the record, whose proof
modules that no other formal target lists the base audits leave out and
whose part audits them when its proofs build, each name of the record as
a JSON string in code, with `\u0060` for each backtick; `formal
leanchecker` whether its gate passes; and `formal comparator` whether its
gate passes and the status of each unit of the comparator, or that there
is no proved statement. For a change that does not affect the gate, the
three verdicts of the hard gates write
`unaffected: the change does not affect the gate`.

On a manual or scheduled run of `main`, which has no `formal fast`,
`formal merge` also checks out the commit, builds xtask, runs
`cargo xtask formal impact` on the commit itself under `deadline.sh` and
writes its decision into the summary, which changes nothing: such a run
runs the gate whatever the decision. After a record that passes, it reads
the record back with `cargo xtask formal receipt --require-fresh` under
`deadline.sh --stop-commands`, whatever the command concludes, so that its
log holds `formal receipt: CURRENT and fresh` for a fresh record of `main`
([current and fresh records](#current-and-fresh-records)); the readback
changes no verdict.

The job `formal receipt review` runs on a push to `main` alone, the merge
of a pull request, with 15 minutes, read access to the contents and the
workflow runs of the repository and the token of the run. It checks out
the merge with its history, builds xtask, and fails unless the merge has a
second parent, the merged head, whose tree the merge keeps. It runs
`cargo xtask formal impact --base HEAD^1` under `deadline.sh`, which with
the same trees decides on the head against the first parent. A change that
does not affect the gate passes, with `unaffected: not evidence of
CURRENT`. Otherwise the job takes the newest run of `formal` on a pull
request with that head whose latest jobs `formal run` succeeded or failed
and `formal merge` succeeded, downloads its merge record of the highest
attempt that has not expired with `gh run download`, and judges it with
`cargo xtask formal receipt` under `deadline.sh --stop-commands`: `CURRENT`
passes, and so does `WAIVED`, whose waivers hold on the UTC date of the
review; anything else fails, and so does a missing run or record
([current and fresh records](#current-and-fresh-records)).

Each job `formal mutants <target> <n>` runs the source mutants of the
`n`-th item of `<target>` in the input `mutants` of a manual run of
`main`, which the job `formal limits` expanded. It needs `formal limits`
and `formal run`, and runs once `formal run` has ended, also when it
failed. It checks out the
commit, pulls the image, builds xtask, downloads the artifact of the
qualification job of the run, of every attempt, into
`artifacts/formal/qualification`, and then runs, in the pinned image with
the flags of the gate and the variable `KREPI_FORMAL_QUALIFICATION` that
names that directory, `cargo xtask formal mutants <target>` with an
`--operator` for each operator of the item, none for every operator, and
`--part <i>/<k>` for an interval, under `deadline.sh --stop-commands`
with the 14,400 s of the command and the 300 s of its receipt, 245
minutes; its step has two minutes more, and the job 20 more than its
step, 267. The run reads the qualification receipt of the run there and
runs no mutant unless it holds
([source mutants and survivors](#source-mutants-and-survivors)), so a
qualification job that failed, or left no receipt, makes it a tool
failure with a receipt. The job summarizes the receipt, with the
qualification receipt that it read, with workflow commands turned off and
uploads the receipt, the summary, the record of the runner and the logs in
`logs.tar.gz`, and the list of survivors of a run that passed, as the job
of the mutants of the [calibration target](#calibration-target) does, as
`formal-mutants-<target>-<n>-<commit>-<attempt>`, with `n` the number of
the item among those of its target; the jobs of one run have artifacts of
their own.

The measurement jobs `leanchecker fresh`, `leanchecker prefix` and
`lake comparator` are in the workflow `formal measure`,
`.github/workflows/formal-measure.yml`, which has the variables `IMAGE` and
`GATE_FLAGS` of the workflow `formal`. They run on a manual run of that
workflow on `main` (`workflow_dispatch`) and when the label `formal-measure`
is added to a pull request to `main`, and on no other event. Each waits for
an earlier run of itself on the same pull request or commit instead of
cancelling it. The main command of each of their long steps runs under
`.github/scripts/deadline.sh --stop-commands` with a deadline two minutes
before the step's limit and a minute for its kill; a body of shell code
runs there as a script with the flags of the runner's shell,
`-eo pipefail`, so that a failed command in it fails the step.

- `leanchecker fresh` and `leanchecker prefix`, 120 minutes each, prepare
  as the job `formal run` does and run the whole gate, without `--shard`,
  without the probe and with `--keep`, which keeps the stage of the base
  round; a gate that exits with 1 passes there, and any other status but 0
  fails. The gate's step has 75 minutes there, which hold a qualification
  that uses its whole budget and a base round, with its replay, of the
  expected length. Then they drop the page cache of the runner and run, in
  the stage of the base round, in a container with the flags of the gate,
  `lake env /usr/bin/time -v leanchecker --fresh Krepi`, or
  `leanchecker Krepi` and then `leanchecker KrepiGen` in the same way, each
  with the variables of tool commands, which a test keeps equal to those of
  the gate but for the home and temporary directories. This step has 30
  minutes, and fails when the base round did not build its stage or
  `leanchecker` does not exit with 0.
  The summary gives the time from the start of the job, which the runner's
  worker process gives, to the end of the build of xtask; the time of the
  extraction of the three qualification cases with proofs and that of the
  base round without its audits and `leanchecker`, both from the receipt;
  the wall time of the measured `leanchecker` calls; and their sum, an
  estimate of the time of a job that does only what `leanchecker --fresh`
  needs, composed of these parts. The extraction and the base round run
  after the qualification, so on a warm page cache, and `/usr/bin/time`
  inside `lake env` leaves out Lake's loading of the workspace. As context,
  the summary also gives how long the container of each call ran, until it
  was removed when the deadline cut the call, and the time from the start
  of the job to the end of the last call and to the summary. The output and
  the `/usr/bin/time` record of each call, the times and the receipt with
  its logs are uploaded as `formal-leanchecker-<mode>-<commit>-<attempt>`.
- `lake comparator`, 45 minutes, writes a Lake project from the counter
  fixtures of `xtask/src/formal/fixtures/base/counter/`, with two
  handwritten challenges, and three configurations: a challenge that the
  solution proves, the statement module as the challenge, and a challenge
  that the solution proves only in a weaker form. It records the kernel, the
  settings of user namespaces, Docker's security options, and the version of
  bubblewrap and the executables of the toolchain in the image, and fails
  when the image has no `leanexport`, the exporter that the comparator runs.
  In a copy of the project, in a container with the flags of the gate whose
  home and temporary directory are its `/tmp`, Lake builds the solution, and
  for each configuration `leanexport` exports from the module `Krepi` what
  the comparator exports of a solution: `Quot`, `Quot.mk`, `Quot.lift` and
  `Quot.ind` when `Quot.sound` is permitted, the theorems, the permitted
  axioms and the constants that the kernel builds in; an export that fails
  is removed; that step has 5 minutes. In a step of 25 minutes, it then
  runs `lake comparator` on each configuration, in a new copy of the
  project, in two modes, `plain`, where the comparator builds
  and exports the solution itself, and `export`, where it judges the export
  with `--solution-from-export`, and in four container settings in turn:
  `gate`, the container of the gate; and, after
  `kernel.apparmor_restrict_unprivileged_userns` is set to 0 on the runner,
  `gate-userns`, the container of the gate again, `relaxed`, that container
  with seccomp and AppArmor unconfined and an empty `/run/user`, which
  bubblewrap needs as a mount point, and `relaxed-systempaths`, that with
  Docker's masked and read-only system paths unconfined as well. It records
  the exit status and output of each export and each run, which it prints
  with workflow commands turned off, summarizes them by setting, mode and
  configuration, and uploads them with the project as
  `formal-comparator-<commit>-<attempt>`. A result of an export or of the
  comparator never fails the job; an error of Docker, exit status 125 to
  127, a failed sysctl or an image without `leanexport` does.

## Proof targets

`targets.json` has schema 3. Each entry under `targets` describes one
extraction and its obligations. The fields are those of the CAS project,
with the state, the budget and the parts of a target added and a cut point
written as an object; a field that the table does not list is refused:

| Field | Meaning |
| --- | --- |
| `name`, `module`, `feature` | Target name, generated Lean namespace, feature ID (`krepi.<area>.<feature>`) |
| `state` | `formal`, the default, for a target that the gate verifies, or `planned` for one that it only extracts and type-checks, and checks against its whole registration when `proves` has an entry; a run of the whole gate selects the formal targets, a planned one runs when `--target` names it, and a run with a base round extracts, for that round, each planned one whose generated modules a hand-written module imports |
| `budget` | The seconds that the unit of the target and its mutants may take, 1,800 when the field is left out, of a target without `parts` |
| `parts` | The parts of the target, from 1 to at most 4, each a job of the gate of its own ([shards and merge](#shards-and-merge)): each an object with its `budget`, 1,800 when the field is left out, and its `mutants`, the names of the registered mutants that it runs. Left out or empty, the target is one part with its `budget` and every mutant |
| `description` | What the target proves, in one paragraph |
| `start_from`, `exclude` | Charon roots and cut points by exclusion; `cargo xtask formal check` refuses `exclude`, which the gate does not support |
| `opaque` | The cut points: items translated without their bodies, each an object with the Charon `pattern`, the `source` where the items are and the `reason`. A cut item is modelled as a deterministic function of its arguments, so the reason states that no statement depends on two calls with the same arguments agreeing, as a function that reads hardware or global state would not |
| `proves` | Inventory keys (`file#Owner::name`) of local functions whose every path the obligations cover |
| `unclosed` | Inventory keys of local functions the extraction reaches, translated or cut, that are not proved |
| `derived` | Reached methods that a `#[derive(..)]` attribute defines; they have no source text and stay unverified |
| `unconstrained` | Rust names of the external functions and types the extraction reaches |
| `models` | Optional directory of reviewed external declarations installed in place of the generated templates; `cargo xtask formal check` refuses it in every target for now ([legacy inventory and admission](#legacy-inventory-and-admission)) |
| `trusted_axioms` | Further axioms the theorems may use, each with a reviewed reason |
| `premises` | Hypotheses that restate, over this target's generated types, a registered theorem of another target about a function that this target leaves in `unclosed` ([premises](#premises)); each an object with its `definition`, the theorem that it `restates`, the `function`, the `copies`, the full names of the definitions of the other target that the statement reaches and the module of the premise repeats, and the `parameters`, those that the premise binds instead |
| `proof_modules`, `obligations` | Lean modules, and the statements, each with its `id`, `statement` and the `theorems` that establish it |
| `mutants` | Source edits, each with its `name`, the `file`, the text `find`, which occurs once in the file, its `replace` and the theorems `fails`, one of which the edit must make fail |

`cargo xtask formal check` applies the rules of the registry without running
a tool, and each broken rule is a problem:

- no two targets have the same name or module, and no theorem is registered
  twice, by the obligations of one target or of two, or by a target and a
  specification;
- the name of a target or of a mutant is made of lowercase letters, digits
  and hyphens and starts with a letter or a digit, and no two mutants of a
  target have one name;
- a target with a `module` has at least one root in `start_from`;
- a formal target has at least one obligation and at least one mutant, and
  every obligation has at least one theorem; a planned target needs neither
  an obligation nor a mutant;
- every mutant names at least one theorem in `fails`, each a theorem of an
  obligation of its own target, and no target registers more than 30
  mutants, however many parts hold them;
- a target with `parts` has no `budget` of its own and at most 4 parts,
  whose budgets add up to at most 7,200 s; each of its registered mutants
  is in exactly one part, and a part names only mutants of the target;
- no key is in two of `proves`, `unclosed` and `derived`;
- a premise is registered once, by a formal target that lists its
  `function` in `unclosed`, and restates a theorem of an obligation of
  another formal target, which lists the function in `proves`; neither
  target has a directory `models`;
- every cut point and every axiom of `verification/axioms.json` has a
  `source` and a `reason` that are not blank;
- every key of `proves` and `unclosed` is a production function of the
  [inventory](#legacy-inventory-and-admission), and every entry of
  `derived` is a key `file#Type::method` of a method that a
  `#[derive(..)]` of a production type in the file defines, not a
  production function;
- the registered budget of each part of each formal target, whatever its
  workers, is at most the shard limit of 3,300 s
  ([shard plan and disk guard](#shard-plan-and-disk-guard)).

`cargo xtask formal check` also checks the shard plan
([shard plan and disk guard](#shard-plan-and-disk-guard)) and the lanes,
which hold the module of every formal target as a component
([lanes](#lanes)), and compares the text of each premise with that of the
statement that it restates, and its copies with their originals, in the
hand-written modules (`premises.rs`). The module of a premise reaches the
generated modules of its own target alone. Of the hand-written modules, it
should import those that the statement reaches outside the other target, no
fewer and no more: a name of the text that a module of only one side declares
may mean something else there, and the check refuses it. Since the check
finds a declaration by its full name, no two hand-written declarations have
one full name, other than private declarations of two modules. It refuses a
module whose names or scopes it may misread, such as one with a scope that
ends within a line. A unit test holds the committed modules to both.

The job `formal limits` of the workflow `formal` ([CI job](#ci-job)) also
fails on another target name before the names reach a gate, on a target of
more than 4 parts or whose parts have budgets of more than 7,200 s in all,
on a part of a target whose registered budget is more than the shard
limit, and on
a lane whose name is not of lowercase letters, digits and hyphens or that
another lane has, a component in two lanes, and a lane whose budget and
the extraction margin are more than the shard limit.

The targets of the registry run in two phases of the gate. The phase
`extraction`, before the base round, extracts the targets that the run
selects and, in a whole run, every formal target, since the base round
builds every proof and so needs the generated definitions of each formal
target; in a whole run, it also extracts each planned target whose generated
modules, `KrepiGen.<module>.<file>`, the header of a Lean file below
`verification/Krepi/` imports, read as the
[import rule](#statements-and-proofs) reads it, so that the round builds,
audits and replays the statements and the proofs that use them. The
selected targets have a unit of their own, `target/<name>`, and the
others are extracted as commands of the unit of the base round. Such a
planned target is neither checked against its registration nor
concluded, runs no mutant and has no unit and no part of its own; its
record in the receipt has no unit. A planned target that the run does not
select and no hand-written module imports is not extracted. The phase
reads the imports from the checkout when the run starts and stops when
those of the export are other ones. A part of a target extracts its
target alone, the qualification job none, and the base run of a lane the
targets of the lane but the formal ones of the [waivers](#waivers) that
hold, which leave out no planned target, as commands of
`base/lane/<name>` ([base round](#base-round),
[shards and merge](#shards-and-merge)). The phase has the budgets of the
targets that it extracts, a part of a target that of the part, or the
extraction margin of 600 s in a lane, and the gate's budget grows by those
of the selected targets alone. For
each target, in `work/targets/<name>/`, it

1. extracts the target from the root package of the exported workspace,
   for the extraction triple, with its `start_from` roots and the patterns
   of its cut points ([extraction](#extraction));
2. creates its stage from the Lake project and installs what Aeneas
   generated, with the reviewed external declarations of its `models`
   directory in place of the templates: a reviewed file may not add an
   axiom or use `sorry`, and each declaration of its template that it does
   not keep as an axiom is of a Rust item that a model of `models.json`
   lists among its `items` with the target among its users. A further
   definition, an instance or a macro in it is not refused here. A reviewed
   file that is missing or does not fit rejects the target, and a file
   that cannot be read or written is a tool failure;
3. type-checks the generated definitions with
   `lake build --no-cache --wfail KrepiGen.<module>.Funs`, at the call site
   of the target builds, with a cap of 7,200 s; the declarations of the
   templates stay declarations, also those of external functions without a
   model;
4. for a selected formal target, and for a selected planned one that has
   entries in `proves` and whose extraction is complete, checks its
   registration against the translation and the inventory of the export.

A selected planned target is then concluded: `SCOPED` without a problem,
and `REJECTED` with one, unless a command forces its conclusion. A target
that registers more than 30 mutants in all its parts is not extracted,
also in the run of one of its parts, and a selected one is `BUDGET`.
The base round builds the generated modules of each target
whose definitions type-check; for one whose definitions do not, nothing is
built and the round is rejected, as for a qualification case whose code
does not build. The phase `targets`, after the base round, takes each
selected formal target in its stage: it copies the hand-written module
files that the base round found, or in the part of a target those that
the same listing of the snapshot finds without the base round, writes the
root module `Krepi` that imports the target's proof modules, builds it with
`lake build --no-cache --wfail +Krepi`, the seed of its mutants, runs the
audit of the base round
on the proof modules with `lake env lean Audit.lean`, and rejects the
target unless the audit reports each theorem of its obligations in one of
its proof modules with only the axioms that the target row of the
allowlist admits, its `trusted_axioms` and the declarations that its
templates keep, and its proved statement of `statements.json`, if any, as
its type, and unless its registration, its installation and its
type check had no problem. It then prints the terms of the
[premises](#premises) that the target takes or proves; where Lean cannot,
that is a tool failure of the target. A formal target whose obligations name no
theorem is rejected. A build of the proofs that fails without an error or a
warning in a proof module is a tool failure of the target, generated or
model code that did not build. Once the target is verified, each of its
registered [mutants](#mutants) runs in a unit of its own. A target has
its unit in its first part alone: each other part extracts the target,
installs and type-checks it and builds its proofs, the seed, in the same
way, but does not audit or conclude it, and runs its own mutants on that
seed once it built, whether or not the first part verifies the target;
without a seed, its mutants are `NOT_RUN`, unless a command of the target's
unit forces them, as a budget used up forces `BUDGET`
([registered mutants](#registered-mutants)). A run of the whole target,
with `--target`, has its unit and every mutant in one run.

The commands of the unit of a target and of the units of its registered
mutants share its budget, the sum of the budgets of its parts, in a part
the budget of the part, which counts the time during which at least one
of them runs, in either phase: the length of the union of their
intervals. Commands that run one
after another count their seconds, commands that run side by side count
the time that they share once, and the base round between them, or any
other time when none of them runs, does not count. A command that starts
when these units have used `c` seconds runs for at most the budget less
`c`, so commands that run side by side reach that limit together. A
command that meets it concludes its own unit `BUDGET`: the unit of the
target while the target is extracted, built and checked, or that of a
mutant, which leaves the target as it was concluded. A command that would
start once the budget is used up does not start, is `NOT_RUN` and
concludes its unit `BUDGET` too; the run is `BUDGET` either way. In a part
that does not conclude the unit of the target, a command of the seed that
meets the budget makes the mutants of the part `BUDGET`. The calibration
target registers four parts of 1,000 s, each within the shard limit
([calibration target](#calibration-target)); each target of the kernel
registers the parts and the budgets that its proof path gives, which the
measurement of its parts on the standard runner sets.

The checks of the registration: every reached local function is
in `proves`, `unclosed` or `derived`, every cut local item in `unclosed`,
where a cut derived method may be in `derived` instead, and the reached
external items are exactly those of `unconstrained`; every entry of these
lists is still reached, and a `derived` entry is reached as a method of a
derived implementation of a standard trait, under one Rust name. A Rust name
maps to the inventory key of its function: the path below the module of its
source file, `krepi_kernel::m::inner::f` in the file of `m` for `inner::f`,
gives the inline modules; the self type of an implementation,
`{impl Trait for krepi_kernel::m::Type}`, the owner; and the loops of a
function, whose Rust name is that of the function, map to its key, as the
default method of a trait and its loops map to `Trait::method`. A reached
function that maps to no function of the inventory is not registered, so the
run fails: the body of a closure, which has a function of its own (rule R4 of
the [provable subset](conventions/provable-subset.md)), a loop that the tools
place in a file outside the package, such as that of a macro, a function in
the body of another, and a method whose key is both that of a function of
the inventory and that of a derived method, as the `eq` of a type that
derives `PartialEq` and also implements `PartialEq<u32>` by hand, which the
key cannot tell apart. A key that the inventory numbers, as `#2` and `#3`
for the second and third method of trait implementations with one key in a
file, is ambiguous too: a Rust name does not say which number is its own,
so every reached method of that key fails as not registered, even where
only one of them is reached.

The generated files write names without the namespace of the target, and in
the body of `a.b.f` Lean looks a name up below `a.b` and `a`, then below the
namespace of the target and last in the libraries. So a local item, a type,
a global or a trait as much as a function, fails where the first segment of
its Lean name is one by which generated code refers to the libraries, such
as `core` in `core.f` or `Array`, except an implementation of a trait, whose
name begins with that of its type, and where its name ends with the whole
name of another item of the extraction, as `a.b.f` with `b.f`, or with a name
of the libraries, as `a.ok` with `ok` and `ipc.core.mem.replace` with
`core.mem.replace`: what the shorter name means in a body would depend on
whether the target reaches the item. Of two such local items, the private
function or type is renamed, and the item or its module where the shorter
name is one of the libraries. `LIBRARY` and `SPACES` in `classify.rs` list
these.

A target extracts the production code itself. A hand-written mirror of the
implementation, an unmatched extraction root, an unreviewed rewrite of
execution semantics or an edited generated file is rejected.

### Premises

A premise of a target restates, over the generated types of the target, the
statement of a theorem that another formal target proves about a function
that this one leaves in `unclosed`, and the theorems of the target may assume
it. An invariant on which two targets rely is no such premise: it is part of
the specification that both import, or a hypothesis of their own statements.
The two targets need not be in one lane or job. The gate checks twice that a
premise says what the other target proves:

- **The text**, in `cargo xtask formal check` and in the unit `premises` of
  the qualification job: the body of the premise is that of the statement,
  and each definition of the other target that the statement reaches is a
  copy with the text of its original or a parameter of the premise
  (`premises.rs`). A copy has below the namespace of the premise the path
  that its original has below the namespace of the statement: for the
  statement `Krepi.Statements.Ipc.Call` and a premise in the namespace
  `Krepi.Statements.Reader`, the copy of
  `Krepi.Statements.Ipc.Caps.StateRepr` is
  `Krepi.Statements.Reader.Caps.StateRepr`. An original outside the
  namespace of the statement keeps the name that it is written with. So two
  copies may end with one name in two namespaces; a parameter, which the
  premise binds by the name that its original is written with, shares that
  name with no copy and no other parameter.
  No other formal target lists the proof module of the restated theorem, or
  one of the target that imports the premise, so the
  [comparator](#comparator) judges both sides in units of their own targets.
- **The terms.** Where each of the two targets is judged, once its audit
  passed and before its mutants, `PremiseTerms.lean` in its stage prints what
  Lean made of its side: the body of the premise or of the statement; the
  definitions of the copies or of the originals, with what is declared below
  their names; the type of each generated declaration that these reach, with
  the definition of each generated type and reviewed external declaration;
  the type and the definition of each constant of another hand-written
  module, which each stage builds itself; and of any other constant the
  module, which is enough, since both stages read one installation, which no
  command may write, and the merge requires one image of both. The program is
  one for every target. It imports Lean alone and reads the names, from
  `PremiseTerms.json`, and the modules of the propositions, none of which
  imports a proof, as data, so nothing that they declare, such as a macro or
  an initializer, takes part in the printing. Terms that differ print
  differently: names and strings print by their bytes, and a line with two
  universe parameters that print alike is refused. A copy, a parameter and a
  generated declaration print as what they are to both sides; a matcher and
  any other
  definition with an internal name, such as a private one, as its value, and
  a proof with such a name as its type, since a definition may take those of
  an earlier one of its file. The merge of the parts requires the same lines
  of both sides, or its status is `TOOL_FAILURE` ([shards and
  merge](#shards-and-merge)); a run without `--shard` that judges both
  targets compares them itself and is `REJECTED` where they differ, whatever
  its units conclude; a run that judges one of them compares nothing.

The terms are printed in both places where a target is built: in its part,
as above, and in the comparator run of its lane, from the build whose proofs
`leanchecker` and the [comparator](#comparator) judged. The merge requires
the same lines of both prints of a target, so it finds a module that states
one thing where its proof is judged and another where its terms are compared.
A run without `--shard` has no comparator, and prints in the stage of the
target alone.

The text of a copy is that of its original from its documentation comment to
the next command, which asks this of the module of a premise:

- it has a namespace of its own: two modules in one namespace could declare
  a copy of one name twice, which the check and Lean refuse;
- a copy is written as its original is: within `namespace Objects` and
  `end Objects` where the original is, not as `def Objects.refOf`;
- an `open` line stands right after a `namespace`, a `section` or an `end`:
  after a declaration it counts to the text of that declaration, which then
  differs from its original;
- an original that names a definition of its target in full, from
  `Krepi.Statements` or `KrepiGen` on, cannot be copied, since that name
  means the same in every namespace.

Generated functions are compared by their types alone: both targets are
extracted from one commit with the same tools, which the merge requires.
Neither may have a directory `models`, whose files the generated functions
import: an instance or a macro in one could change what a function means and
not its type. [Limitations](#limitations) says what neither check shows. One
target of the kernel takes premises: `ipc`, the five that `waits` proves of
its functions ([assumptions](domains/ipc-waits/ipc/proof.md#assumptions)).

## Mutants

A mutant is an edit of the source of a target that its proofs are to
reject: the proof of a theorem of the target fails on the mutant. A formal
target registers its mutants in `targets.json`, each in one of its parts
([proof targets](#proof-targets)), and
`cargo xtask formal mutants` generates more
([source mutants and survivors](#source-mutants-and-survivors)); both are
built and judged the same way.

### Registered mutants

Once the phase `targets` has verified a formal target, the run prints the
declaration ranges of its proof modules in its stage, as a command of the
target's unit, and takes each of its registered mutants in a unit of its
own, `target/<name>/mutant/<mutant>`, whose commands share the budget of
the target. A part of a target takes the mutants of the part alone, with
the budget of the part; a part other than the first does so once the
build of its proofs, its seed, passed, without judging the target, and
the merge requires the parts of a target to have taken one seed
([shards and merge](#shards-and-merge)). Two workers take them in turn,
the first the first, the
third and so on, and the second the second, the fourth and so on, each in
the order of the registry. Each worker prepares its next mutant, steps 1
to 5, while it builds the one before, step 6, and a mutant that a step
before the build concludes is not built. The two workers together run at
most two preparations at once, with no build beside them, or one
preparation beside at most two builds. A preparation waits while it would
exceed this limit, and while a prepared mutant could be built, so that
builds go first and the processors stay busy. The limit bounds the memory:
near its end the extraction of a large target holds several times the
memory of a build, and two extractions beside two builds of `ipc` held
more than the memory that the merge flags
([shards and merge](#shards-and-merge)).

Each mutant has its own work directory, with its own home and temporary
directories, stage and Cargo target directory. It is removed once the
mutant is concluded, unless the run keeps its work directory, so that the
copies of the build of the target do not add up on the disk and in the
page cache, which the memory of the container counts too. A work directory
that cannot be removed is an error. A worker that stops at an error, or
panics, stops the other before its next mutant, and the phase stops, a
tool failure of the run: the mutants concluded so far keep their
conclusions, and the others are `NOT_RUN`. For each mutant:

1. a mutant whose `fails` names a theorem that the ranges do not give as a
   top-level theorem of the proof modules is rejected, without a command;
2. its `find` must occur exactly once in its `file`, which is relative to
   the package of the target, in the export; otherwise it is rejected;
3. the package is copied from the export, with the Cargo configuration of
   the export, into `source/` of its work directory and edited there,
   `find` replaced with `replace`;
4. the copy is extracted as the target is, with the extraction triple, its
   roots and its cut points, and what the tools generated is installed in a
   new stage of its own; an extraction that is not complete, unless one of
   its commands failed as a tool or met the budget, and generated files
   that cannot be installed leave the mutant untranslated
   ([judging the build of a mutant](#judging-the-build-of-a-mutant)), as
   does Rust that does not compile, since Cargo does not build the copy
   first;
5. the build directory of the stage of the target, `.lake/build` below its
   Lake project, is copied into the new stage: Lake replays a module whose
   source and imported modules are those of the build of the target, such
   as a module of the specification or a generated module that the edit
   leaves as it was, and builds again every other one, since it reads
   each source to decide;
6. the proofs are built there as those of the target, with the hand-written
   Lean of the export, the root module of its proof modules and
   `lake build --no-cache --wfail +Krepi`, at the call site of the target
   builds, and the build is judged.

The mutant is `VERIFIED` when its build is rejected, `REJECTED` when it is
accepted, with the reason `the mutant was not rejected by` and its `fails`,
when it is untranslated, with the reason `untranslated, ` and that of its
case, such as `untranslated, generated build: ` and the errors, when it is
inconclusive, with a reason that starts with `inconclusive`, and in the
two cases before its build; a build that Lake or a Lean process it ran
did not finish makes it `TOOL_FAILURE`. Each of them but `VERIFIED`
fails the run. In a run that judges a target, its mutants are `NOT_RUN`
when it is not verified; a part that does not judge it runs its mutants
once its seed built, whatever the first part concludes, and leaves them
`NOT_RUN` when the seed did not build, unless a command of the target's
unit forces them.
When the ranges make no table, the target is a tool failure and its mutants
are inconclusive. The run lists the build directory of the stage of the
target, as it lists the installation, before the first mutant and after
the last; a change of it makes the target a tool failure, which fails the
run whatever its mutants concluded.

### Judging the build of a mutant

A build that passes is accepted. A build whose Lake or a Lean process that
it ran was killed or ran out of time tells nothing. Otherwise the log of
the failed build is read; it is confined to the proof modules when all of
these rules hold, and otherwise the mutant is untranslated when the rules
of the generated modules below hold, and inconclusive, with the rules of
this list that do not hold, when they do not either:

1. Lake exits with 1;
2. no line is `error: Lean exited with code <n>`, which Lean 4.35.0 prints
   only when Lean ends otherwise than with 1 after an error;
3. no line is `info: stdout:`, `info: stderr:` or `info: stdout/stderr:`,
   output of a process besides its messages, such as a panic;
4. every `error:` and `warning:` message with a position is in the source
   file of a proof module;
5. no job line of another module is marked `⚠` or `✖`;
6. each `✖` job of a proof module has an error in its own file after its
   job line and before the next one;
7. no other `error:` or `warning:` line appears than the last
   `error: build failed`;
8. the log has the failure summary `Some required targets logged
   failures:`;
9. the summary lists proof modules alone;
10. each module that it lists has a `⚠` job, or a `✖` job with an error in
    its file.

A job line is `<mark> [<i>/<n>] <verb> <module> (<time>)`; `trace:` lines,
other `info:` lines and the continuation lines of a message do not count.

The generated modules of a target are those whose names start with
`KrepiGen.<module>.`, where `<module>` is the `module` of the target, and
whose files lie in the stage below `KrepiGen/<module path>/`, the module
with its dots as slashes, such as `KrepiGen/Fdt/` for `Fdt`, with the
reviewed external declarations installed there. The failure lies in them
alone when all of these rules hold, which are read as those above:

1. Lake exits with 1;
2. no line is `error: Lean exited with code <n>`;
3. no line is `info: stdout:`, `info: stderr:` or `info: stdout/stderr:`;
4. every `error:` and `warning:` message with a position is in the file of
   a generated module, and one of them is an error;
5. every job line marked `⚠` or `✖` is of a generated module, and one is
   marked `✖`;
6. each `✖` job has an error in its own file after its job line and before
   the next one;
7. no other `error:` or `warning:` line appears than the last
   `error: build failed`;
8. the log has the failure summary;
9. the summary lists generated modules alone, each with a `✖` job and an
   error in its file.

The first list asks the failure to lie in the proof modules alone and this
one in the generated modules alone, so they never both hold; a log with
failures in both, or in another module, keeps neither.

A mutant whose translation fails is untranslated, which tells nothing
about the proofs, in three cases of two kinds, `extraction` and
`generated build`, each with its reason: an extraction that is not
complete, `extraction: not complete: ` and its diagnostics joined by
`; `; generated files that cannot be installed,
`extraction: generated files cannot be installed: ` and why; and a build
whose failure lies in the generated modules alone, `generated build: ` and
each error in their files as `<file>:<line>:<column>: <message>`, in the
order of the log and joined by `; `, the first three and `…` when there
are more.

The errors of a confined log are placed by the declaration ranges of the
build of the target. Its stage prints them with
`lake env lean Ranges.lean`, at the call site `declaration-ranges`: for
each proof module, the range that Lean stored for each of its
declarations, a private one by its name without the private prefix, and
their count. The file of the printer is not a module file, so its imports
bring the private declarations of the proof modules, which are module
files. By the ranges:

1. an error counts against the top-level declaration whose range holds its
   position, both ends included; the range of a declaration command runs
   from its documentation comment, attributes and modifiers to its last
   token, so a failed attribute, which Lean reports at the start of the
   command, counts against the declaration;
2. a nested declaration, such as a constructor, a field of a structure, a
   `where` function or a derived instance in its structure, and a range
   that starts where the one around it starts, count with the declaration
   around them;
3. the names of one range count together, such as a derived instance and
   its method, whose range is the name of the class;
4. an error in no top-level range, as in the prefix `omit … in`, a
   `variable`, an `example`, the module documentation, a namespace or its
   `end`, counts against no declaration and is listed by its position;
5. only a top-level `theorem` is a theorem: errors in a `def`, an
   `abbrev`, an instance or a structure alone reject no mutant.

The build is rejected when an error counts against a theorem of `fails`,
and accepted otherwise. The ranges make no table when

6. a proof module is not counted exactly once, or its count differs from
   the ranges read for it;
7. the printer reports a module that it does not import;
8. a line is malformed or names a module that was not asked for;
9. two ranges overlap without one holding the other;
10. the printer did not exit with 0 by itself; its output is then not read.

### Source mutants and survivors

`cargo xtask formal mutants TARGET [--operator NAME]... [--part I/K] [--calibration] [--keep]`
is a run of the gate on `TARGET` alone, as a run with `--target TARGET` is
([shards and merge](#shards-and-merge)), `SCOPED` and never complete as
any run of named targets, with a budget of 14,400 s in place of the gate's
7,200 s and those of its targets. It runs no guard, no qualification and
no base round: those are the qualification job's, whose receipt of the
same CI run it reads instead. After the steps of the gate inputs and the
disk guard, and before its first phase, it takes the receipts of the
qualification job, of `shard` `qualification`, among the files
`receipt.json` at most three levels below the directory that
`KREPI_FORMAL_QUALIFICATION` names, or below `artifacts/formal/runs/`
without it, and of those of one CI run the latest attempt alone. There
must be one, and it must be of the CI run, the commit, the tree and the
image of the run, `VERIFIED` and complete; otherwise no phase runs, the
run is a tool failure that gives the reason, every unit is `NOT_RUN`, and
no mutant runs. Its receipt records what it read in `source_mutants`
([receipt](#receipt)). The run then extracts the target alone and, in the
phase `targets`, builds its proofs in their stage, the build that each
mutant starts from, and audits them; once the target is verified, it
generates its source mutants from the export instead of running its
registered ones, and runs each in the unit `mutants/<target>`, with the
theorems of all the obligations of the target as its `fails`.

The points of the mutants are in the bodies of the functions of `proves`.
No theorem of the target is about a function of `unclosed`, so a survivor in
one tells nothing about the proofs: none is generated, and
`cargo xtask formal check` names those functions instead
([legacy inventory and admission](#legacy-inventory-and-admission)), while a
registered mutant may still edit one. `derived` methods have no source, and
test code is not edited. The parser of the inventory finds the bodies, and
the positions of their tokens give the points. Nothing is edited in a
pattern, such as that of an arm of a `match` before its guard or that of an
`if let`, a type, an attribute, a macro call, a nested item such as a
`const`, the length of an array or a generic argument. The operators are
all of these, or those that `--operator` names:

| Operator | Change |
| --- | --- |
| `ordering` | `<` to `<=`, `<=` to `<`, `>` to `>=`, `>=` to `>` |
| `equality` | `==` to `!=`, `!=` to `==` |
| `arithmetic` | `+` to `-`, `-` to `+`, `*` to `+`, `/` to `*`, `%` to `/`, and the same for compound assignments |
| `bitwise` | `&` to `\|`, `\|` to `&`, `^` to `\|`, `<<` to `>>`, `>>` to `<<`, and the same for compound assignments |
| `logical` | `&&` to `\|\|`, `\|\|` to `&&` |
| `negation` | A unary `!` removed |
| `literal` | An integer literal `0` to `1`, `1` to `0` and any other `n` to `n + 1`, with its suffix |
| `condition` | The condition of an `if` or of the guard of an arm of a `match`, not one that is a single `let`, to `true` and to `false`, two mutants; conditions of `while` stay, since a loop may then not end |
| `method` | `checked_add` and `checked_sub`, `wrapping_add` and `wrapping_sub`, `saturating_add` and `saturating_sub`, `min` and `max`, each to the other |

Each keeps the types of the code. The `find` of a mutant is the shortest
text of its file that holds its point, lies within its lines, cuts no word
and occurs once in the file, or, where none does, those lines with the
fewest more, at most 8, that occur once, and its `replace` is that text
edited; a point without such a text is not generated and is counted. Each
mutant is copied, edited and checked with
`cargo build --lib --locked --quiet --target aarch64-unknown-none` at the
call site `cargo-check`, in the environment of Charon, which runs the same
build itself: `cargo check` would pass code that the compiler refuses only
when it generates code, such as a constant index past the end of an array.
The mutant is then extracted, staged, built and judged as a registered
one, on two workers and within the limit of those, the check being a part
of its preparation, in the order of their points. With `--part I/K`, which
takes exactly one `--operator` and `1 <= I <= K <= 4`,
the run takes the mutants of that
operator, numbered from 1 in the order in which they are generated, by the
path of their file and then by the line and column of their point in it,
however their expressions nest, and runs those from
`floor((I - 1) * n / K) + 1` to `floor(I * n / K)` of the `n`, so the `K`
parts of an operator run each of its mutants once; the points without a
text that occurs once count in the first part alone. A command line with
`--part` and another number of operators, or an interval of another form,
exits with 2 before a run starts. A mutant that
Cargo refuses with an error in the code is not run and is counted. A mutant whose
build is rejected is killed, and one whose build is accepted survives. An
untranslated mutant is neither: it is counted and listed with its reason,
and the unit stays `VERIFIED` while a run of `g` mutants has at most
`max(1, floor(g / 20))` of them, 1 of 16 mutants and 5 of 103. With more,
the unit is `REJECTED` with the reason
`<n> untranslated mutants, more than the <a> that <g> generated mutants allow: `
and the point and reason of each, joined by `; `, before that of the
inconclusive mutants, if any, and its receipt lists them as well. An
inconclusive mutant, and one with a command that fails as a tool or meets
the budget, conclude the unit otherwise than `VERIFIED`, and the command
then writes no list and exits with 1. So does a run that is not `SCOPED`
for another reason, such as a qualification receipt that does not hold or
a target that is not verified. A theorem of the obligations that is not a
top-level theorem of the proof modules, against which no error could
count, concludes the unit `REJECTED` before any mutant is generated.

The run writes the list of survivors of the target,
`verification/mutants/<target>.json`, or that of the calibration below
`verification/qualification/calibration/mutants/`, with itself as its one
run, and prints its counts. The runs of one CI run that split the
operators of a target, each in a job of its own, each write the list of
their own run; the list of the target holds them all, with their counts
added up, their survivors and their untranslated mutants. No command
merges them: the list of the
target is put together by hand from the lists of the jobs of one CI run,
each of their runs an item of `runs`, and `cargo xtask formal check`
checks it as below. Its fields:

| Field | Meaning |
| --- | --- |
| `schema` | 3 |
| `target` | The target |
| `commit` | The commit of its runs |
| `operators` | The operators of its runs |
| `functions` | The inventory keys of the functions of `proves` whose bodies its runs took their points from, the same in every run of one commit; a list written before the field has none |
| `runs` | Each run of the list: its `run` directory, the `run_id` of its CI run, if any, its `operators`, its `part`, `<i>/<k>`, or `null`, the number of mutants that it `generated`, and the SHA-256 of its receipt, `receipt_sha256`, and of the qualification receipt that it read, `qualification_sha256`, or `null` for a run that read none |
| `generated`, `killed`, `unbuildable`, `not_unique` | The numbers of mutants generated, killed and not built by Cargo, and of points without a text that occurs once, of its runs |
| `survivors` | Each survivor: its `point`, `<file>:<line>:<column>`, its `operator`, `find` and `replace`, the inventory key of the `function` that it edits, the `receipt_sha256` of the run in which it survived, which names that run even where the run directories of two jobs have the same name, and the `class` and the `reason` that a reviewer gives it |
| `untranslated` | Each untranslated mutant, by its run and point: its `point`, `operator`, `find` and `replace`, the `receipt_sha256` of its run and its `reason` |

The number of mutants generated is the sum of those killed, survived, not
built and untranslated; the numbers of survivors and untranslated mutants
are the lengths of their lists.

A reviewer gives every survivor a class, `missing-lemma` for a property
that the proofs lack, `no-theorem` for a function that no theorem covers,
or `equivalent` for a mutant with the meaning of the source, and a reason
that is not blank. A survivor in a function that is now in `unclosed`,
which no theorem of the target is about, as a list may have that was
written when such functions were edited too, has the class `no-theorem`.
`cargo xtask formal check` fails on a survivor without a class or a
reason, on one in a function of `unclosed` of another class, on one of no
run of its list, on a list that does not parse, is not of schema 3 or is
not that of a registered target at its path, on a list whose `operators`
are not those of its runs or whose number of mutants generated is not the
sum of theirs or that of the mutants killed, survived, not built and
untranslated, on an untranslated mutant whose
reason starts with neither `extraction` nor `generated build`, of no run
of its list or of an operator that its run did not take, on a run with
more untranslated mutants than it allows, and on the runs of a list that
are not of one CI run, two
of which have the same receipt, or in which an operator is neither in one
run without a part nor alone in the `k` runs of its parts `1/k` to `k/k`,
as when two runs take the same mutants of an operator or none takes some
of them; it names the functions of the survivors of
class `no-theorem`, the functions of `proves` that a list did not try and
the lists that do not record which they tried in its report, none of which
fails
([legacy inventory and admission](#legacy-inventory-and-admission)). A
refinement task names the operators that it uses; an operator is added to
this command, not by the task that uses it. In CI, the jobs
`formal mutants <target> <n>` run the command on targets of production
on a manual run of `main`, after the qualification job of the run
([CI job](#ci-job)).

## Calibration target

The calibration target is krepi's own target of the gate, on which the
checks of a target are tried before the kernel registers one. It lies in
`verification/qualification/calibration/`, which no part of krepi uses and
no image holds:

- a Cargo workspace with its own `Cargo.lock`, in the shape of the kernel
  workspace ([source layout](architecture.md#source-layout)): the root
  package `formal-calibration`, `no_std`, with unsafe code forbidden and
  no dependency, whose modules `handle`, `arith` and `table` have the
  shapes of the first kernel targets, a handle in bit fields, checked
  arithmetic, a table of slots whose capacity is fixed when it is made,
  with a generation for each slot, writes after a check and a bounded
  loop, and whose module `lease` calls functions of two of them; and one member, `formal-calibration-member`, which the root
  package does not depend on;
- its Lake project, with the libraries of that of `verification/`: its
  `lakefile.toml`, the statements in `Krepi/Calibration/Statements.lean`
  and their proofs in `Krepi/Proofs/Calibration.lean`, and those of `lease`
  below `Krepi/Statements/Lease/` and `Krepi/Proofs/Lease/`. It has no
  `lean-toolchain` and no `lake-manifest.json`: the gate writes those of
  `verification/` into each of its stages, the lock with the name of this
  project, so the two projects pin the same Lean and the same packages,
  and a change of the tools changes the files of `verification/` alone;
- its registries: `targets.json`, `statements.json`, and `models.json`,
  `axioms.json` and `tcb.json`, which are empty; its shard plan
  `shards.json`, with the entries `qualification`, `lane/calibration`,
  `lane/lease`, `target/calibration/1` to `target/calibration/3` and
  `target/lease/1`
  ([shard plan and disk guard](#shard-plan-and-disk-guard)); and its lanes
  `lanes.json`, with the lanes `calibration` and `lease` ([lanes](#lanes)).

`targets.json` registers three targets. `calibration` is formal: twelve
roots in `start_from`, one obligation with one theorem for each, thirty
mutants, each of which fails the proof of the theorem that it names alone,
and three parts of 1,000 s, each with ten of the mutants in the order of
the registry, so that the first part concludes the target and its ten
mutants, eleven units, and each other part builds the seed and runs its
ten; the three add up to 3,000 s, more than the default for one target,
since each mutant is built again in a stage of its own.
`calibration-planned` is planned: it reaches
`core::num::{u32}::count_ones`, which the pinned Aeneas does not model, and
whose generated declaration stays a declaration.

`lease` is formal too, with one theorem, three mutants and one part of
1,000 s. It takes three [premises](#premises) on functions that `calibration`
proves, one of them cut, so a calibration prints the terms of both sides, each
in its part and in its lane, and compares them, as a run of the whole gate does
for the premises of `ipc`.

`cargo xtask formal run --calibration` runs the gate in the layout of the
calibration target: the gate inputs and the qualification of the tools,
whose cases build in the Lake project of `verification/`, are those of
every run, and the extraction, the base round and the targets take the
workspace, the Lake project and the registries of the calibration. With
`--target calibration-planned` it extracts and concludes the planned target
alone, without the qualification and the base round. With
`--shard qualification`, `--shard lane/<name>`, with `--keep` and then
`--comparator`, and `--shard target/<name>/<i>`
it runs the parts of the calibration, and
`cargo xtask formal merge --calibration` merges
their receipts ([shards and merge](#shards-and-merge)). No such
target is in `verification/targets.json` or among the declared targets: a
run in the production layout cannot name them and records none, and
`cargo xtask formal check` reads the registry of production alone. Its
Lean is on neither the statement side nor the source rules of the
production project ([statements and proofs](#statements-and-proofs)).
`cargo xtask formal check --calibration` checks it as the production
layout is checked, without contracts and open obligations, which describe
the kernel alone, and `cargo xtask formal mutants calibration --calibration`
writes the list of survivors of its source mutants in
`verification/qualification/calibration/mutants/`.

The workflow `formal calibration`, `.github/workflows/formal-calibration.yml`,
runs it in the pinned image: once a week, on Wednesdays at 13:23 UTC, on a
manual run, and on a pull request to `main` that carries the label
`formal-calibration`, when it is opened, reopened or updated and when that
label is added. It is not a required check, and it is not on the path of
the required gate. Its jobs run on GitHub-hosted `ubuntu-24.04-arm`
runners, may only read the repository's contents, use no stored
credentials and run actions pinned to full commit SHAs:

- `calibration run`, the qualification job of the calibration, checks out
  the head, pulls the image, builds xtask, probes a container of the
  gate, runs `cargo xtask formal check --calibration` on the runner, and
  records the bytes available before it and, where the runner has
  `/usr/bin/time`, its record, else a line that it has none, in `job.txt`;
  then it runs
  `cargo xtask formal run --calibration --shard qualification` in
  a container of the image, with the flags, the user and the mounted
  checkout of the job `formal run` ([CI job](#ci-job)), and the variables
  `GITHUB_REF`, `GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`,
  `KREPI_FORMAL_TRIGGER` and `KREPI_FORMAL_IMAGE`, but no event, so that
  the guard does not run;
- `calibration lane <name>`, beside it, one for each lane of the
  calibration, which the workflow writes out and a unit test keeps equal to
  its lanes, runs the steps of the lane job of `formal`, which a unit test
  keeps equal but for `--calibration` and the prefix of the artifact: the
  base run, `cargo xtask formal run --calibration --shard lane/<name>
  --keep`, and then its comparator run, `cargo xtask formal run
  --calibration --shard lane/<name> --comparator`, in a container of its
  own on the stage that the base run kept, with the copy of xtask.
  In the lane `calibration`, a step after it, of one minute, fails unless the comparator left one
  receipt of the lane in which the unit `comparator/calibration` is
  `VERIFIED` and the
  commands of the two challenges that the comparator must reject
  ([comparator](#comparator)) are those of the units
  `comparator-negative/statement` and `comparator-negative/axiom` alone,
  each a `PROOF_FAILURE` whose error log holds Lake's message for it,
  `Challenge and solution theorem statement do not match` and
  `Illegal axiom detected: 'propext'`; it writes each class and the line
  that it found to the log and the summary of the run;
- `planned example`, beside it, runs
  `cargo xtask formal run --calibration --target calibration-planned` in
  the same way;
- `calibration shard <name>/<i>`, beside them, one for each part of each
  formal target of the calibration registry, which the workflow writes out
  and a unit test keeps equal to that registry, runs the steps of the shard
  job of `formal` with `cargo xtask formal run --calibration --shard
  target/<name>/<i>`;
- `calibration merge` runs the steps of the merge job of `formal` with
  `cargo xtask formal merge --calibration` on the downloaded
  `calibration-formal-part-*` artifacts. It runs when the jobs above ran,
  unless the run was cancelled, and it waits for the planned example as
  well, since both run in one matrix job;
- `calibration mutants calibration 1`, on a manual run whose input
  `mutants` asks for it and on a pull request with the label, after
  `calibration run`, which it waits for with the planned example, since
  both run in one matrix job, runs the steps of the job `formal mutants` of
  `formal` ([CI job](#ci-job)), which a unit test keeps equal but for
  `--calibration`, the prefixes of the artifacts and the directory of the
  lists of survivors, on one item that the workflow writes out,
  `calibration` with every operator: it downloads the
  `calibration-formal-part-qualification-*` artifacts of the run and runs
  `cargo xtask formal mutants calibration --calibration`, which reads the
  qualification receipt of the run from them.

The parts of the calibration have the trigger `WEEKLY` on the schedule
and none, so `MANUAL`, on the other events ([receipt](#receipt)). Each
main command runs under `.github/scripts/deadline.sh --stop-commands`,
which passes a cancellation on to it and turns workflow commands off while
it prints. With `/usr/bin/time` in front, as for the check and the merge,
a SIGTERM, at the deadline or from the runner on a cancellation, can end
the step before the command has ended, and no SIGKILL follows. The
deadline of the qualification job of the calibration is
the gate's 7,200 s, that of the base run of a lane 300 s, the 2,400 s of
the lane and 600 s for its extraction, that of its comparator the 1,800 s
of its phase, that of the planned example, which runs the part of its
target alone, 300 s and the 1,800 s of its planned target, that of each
part of a target 300 s and its 1,000 s, and that of the mutants the
14,400 s of `formal mutants`; with the 300 s of the receipt, 125, 60, 35,
40, 27 and 245 minutes. Each step has two minutes more than its deadline.
The jobs of the qualification and of the planned example have 23 minutes
more than their step, 150 and 65; that of a lane has 15 minutes before
its base step, the 37 of its comparator's step and 3 after them, 117; that
of a part has 15 minutes before its step and 3 after it, 47, and that of
the mutants 20 more than its step, 267; the merge has 15. The limits of
the jobs `calibration run` and `planned example` and those of the lane
and shard jobs are an expression of their matrix, so each such job writes
its limit in a notice, from which the record of the run takes it, as the
jobs `formal lane`, `formal shard` and `formal scoped` do. A newer event
of the same pull request cancels a job of the parts, of the planned
example or of the mutants that has not ended; the merge of an older run
whose parts it cancelled still runs and fails, and only the latest run of
a pull request counts. Each job summarizes its receipt, and the merge its
record, with workflow commands turned off, since the receipt holds text of
Lean and Lake: the run and shard jobs list the budget and the seconds of
each target, and every summary gives the SHA-256 of the receipts. The jobs
`calibration run` and `planned example` upload the receipt, the summary,
and the record of the runner and the logs of the gate compressed into
`logs.tar.gz`, which for `calibration run` also holds the output of the
check; a lane job uploads `job.txt` and the base record beside them, a
shard job `job.txt`, and the merge its record, its summary and `job.txt`.
The artifacts are
`calibration-formal-part-qualification-<commit>-<attempt>` of the job
`calibration run`,
`calibration-formal-part-lane-<name>-<commit>-<attempt>`,
`calibration-formal-part-target-<name>-<i>-<commit>-<attempt>`,
`formal-calibration-planned-<commit>-<attempt>`,
`formal-calibration-merge-<commit>-<attempt>` and
`formal-calibration-mutants-calibration-1-<commit>-<attempt>`. The job of
the mutants uploads the list of survivors as well, from
`artifacts/formal/mutants/` and only when its run passed: a run that fails writes no list, and the
checkout may hold the list of an earlier run.

## Specifications

A specification is the Lean statement of what a component must do. It is
written from the `requirements.md` and `contract.md` of the component below
[subject domains](domains/README.md) and from its feature documents, before
the implementation is extracted, and never from the implementation. The
component's `specification.md` describes the model and relates each contract
clause and requirement to Lean; its `proof.md` lists the targets, obligations
and trusted items. Specifications live below `verification/Krepi/Spec/` and
are registered in `targets.json` under `specifications`:

| Field | Meaning |
| --- | --- |
| `module`, `feature` | Lean module below `Krepi.Spec`, feature ID |
| `theorems` | Theorems of the module that establish its properties and witness that it is not vacuous |

A specification is pure Lean, so only `propext`, `Classical.choice` and
`Quot.sound` may appear in its audit. It quantifies over every input of the
stated widths and over every sequence of external observations, and states
the results and the error order of each operation, the fields it may change
and the invariants that constructors establish and operations preserve.
Witnesses of success and of every failure are registered as theorems, so an
unsatisfiable specification is caught. Changing a registered specification
changes the meaning of the obligations that refine it and is reviewed as
such. The frozen test vectors of a component are also replayed through its
specification and compared with its host tests
([test vectors](#test-vectors)).

For kernel state, the specification states identity (pool, slot, generation
and rights together), lifetime (which states are terminal and which
transitions they allow), the frame of each operation for success and for
failure, budget accounting including overshoot that preemption causes, and
reclamation conditions, each tied to a real acknowledgement. How many
processes or threads are allocated, how many have not finished their
termination, the living ones included, and how many still admit work are three
quantities, each with a definition of its own. Discarding a write set leaves
its items as they were and undoes nothing else: an effect outside the write
set is never taken as undone, and the specification states what becomes of it.

## Test vectors

`cargo xtask formal vectors [DOMAIN/COMPONENT]` replays the frozen test
vectors of a component through its specification with the pinned Lean and
compares the results, line by line, with those that the component's Rust
host tests wrote. The two sides are independent: the host tests run the
code, the replay runs the specification, and both answer the vectors that
the legacy tree froze
([independent evidence](conventions/testing.md#independent-evidence)). The
contracts of the device-tree, page-tables, objects, context, budget-ledger,
capabilities, ipc, waits and vm components name their vector files and their
replay modules, and those of the address-space, dispatch, creation and
lifecycle components name their vector files and no replay yet.

### Contract block

The `Legacy test vectors` section of a component's `contract.md` names its
files in one fenced block that opens with the line ```` ```vectors ```` and
ends at the line ```` ``` ````, with white space allowed around either. It
is the only fenced block of the section: any other line of the section that
starts with three backticks or tildes, such as another info string, a tilde
or longer fence, a second block, or a block that is not closed, fails the
command, so that a misspelt block is not passed over. A block in another
section is not read, and a section without a block names no vectors. The
body is TOML with these keys and no others:

| Key | Value |
| --- | --- |
| `vectors` | Required: the repository path of the vector file, a tracked UTF-8 file at any path, such as a data directory of the component's workspace |
| `replay` | The Lean module of the replay; named once the module exists and the host tests write their results |

A contract that is not tracked, a body that is not TOML and a missing or
unknown key fail as well.

### Vector and result files

A vector file is UTF-8 with LF line ends. Its first line is a `#` comment
that names its source, as for all frozen data
([layout](conventions/testing.md#layout)), and lines that start with `#`
are comments. Every other line is one vector: an id, the input and the
expected output, separated by tabs. An id is not empty and is not given
twice, no field holds a tab, and a blank line is malformed. The file holds
at least one vector, so that a comparison cannot pass on nothing.
`cargo xtask formal vectors` reads only the ids and the number of fields,
and the replay gets only the input.

Inputs and outputs use the notation that the contract states, and an
expected output is in its canonical form, since outputs are compared as
text. Bytes are written as lowercase hexadecimal digits, two for each byte
and nothing between them; a structured value is written as `key=value`
fields separated by single spaces, in the order that the contract gives;
no field holds a tab or a line break. Whether these forms hold every
vector of the legacy tree is checked with the first contracts that name
vectors.

The replay and the host tests write result files of one form: UTF-8 with
LF line ends, where lines that start with `#` are comments; every other line
is the id of a vector, a tab and the output, in the order of the vector
file.

### Host results

When `KREPI_VECTOR_RESULTS` names a directory, the host tests of a component
write `$KREPI_VECTOR_RESULTS/<domain>/<component>.results` and create the
directories that they need. They still assert each output against the
expected output of its vector; the result file only carries the outputs to
the comparison. Kernel tests write the lines with the standard library
alone. The command reads `artifacts/formal/vectors/<domain>/<component>.results`
below the repository root, so a local comparison runs the host tests first
with the variable set to `artifacts/formal/vectors` of the checkout; a
result file left by an earlier run may be stale. Result files are not
committed.

### Replay module

The replay of a component is a module below `verification/Krepi/` and
outside `verification/Krepi/Proofs/`, by convention `Krepi.SpecTests.<...>`.
It defines `public def replay (input : String) : String` in the namespace of
its module name, with Lean core and the statement side only. It is a test,
not a theorem: `#guard` is allowed, it builds with `--wfail`, and the
[source rules](#source-rules) apply to it, so `native_decide` is refused. It
defines no `main`, which would clash with others in the root module, and
writes nothing to standard error; the [driver](#driver) of the differential
random tests defines the only one, for its executable. It lies on the
statement side, so a pull request that changes it carries the `spec` label
([guard](#guard)).

### Run

The command compares the named component or, without one, every component
whose block names `replay`; then a block that cannot be read in any contract
fails the command. For each component it first reads the inputs: the block;
the replay module, which must be a module name below `Krepi` and outside
`Krepi.Proofs`, on the statement side, whose file is tracked; the vector
file; and the host results. A problem with any of them fails the component
before a tool runs; the comparison, after the replay, checks the form of the
vector file's lines. It then takes the installation of the host's column of
the tool manifest and creates one run directory, where it lays out a stage of
the Lake project as the gate does, with every tracked file below
`verification/Krepi/`, and for each component writes the driver into the
project of the stage as `Vectors.lean` and the vector file as `work/vectors`;
when it builds several components, their numbers in the order of the output
end these names and `work/results`, as in `Vectors2.lean`. The driver,
`xtask/src/formal/vectors/Driver.lean`, is a plain Lean file with the name
of the replay module in place of `KrepiVectorsReplay`: for each vector it
writes the id, a tab and the output of `replay` for the input to
`work/results`, and for a line that is not an id, an input and an output an
empty line, so that the comparison names that vector. Parts of 64 lines run
at once, since no vector depends on another. It is not a module,
since `lean --run` of a module file fails with
`Could not find native implementation`.

One build and then a replay for each component run as the gate runs its commands
([deadlines and processes](#deadlines-and-processes)), each in a process
group of its own, with the [environment](#environment-of-tool-commands) of
`lake env lean` and its output in `logs/0001-build.*`,
`logs/0002-replay.*` and so on:

1. `lake build --no-cache --wfail +<module>...`, which names every replay
   module, with the cap of 7,200 s of a `lake build`;
2. `lake env lean --run Vectors.lean <work/vectors> <work/results>`, with
   the cap of 1,800 s of a `lake env lean`.

When Lake itself ends the build of several modules as failed, each is built
alone before its replay: a component whose build fails is not compared, the
others are. When each builds alone, the command still fails, with the line
`FAILED the replays build one by one and not together: <reason>`. A build of
several that could not start, was stopped or was ended by a signal, also in a
Lean process, is not repeated and fails every component that it builds.

The commands of one `cargo xtask formal vectors` share a budget of 1,800 s.
The limit of a command is the smaller of its cap and what is left of the
budget, and a command that is left no time does not start: the component
fails with `the budget was used up`. A command that reaches the end of the
budget is reported, in the words of the gate, as stopped at the rest of the
budget of the gate. A command fails the component as it fails the gate:
when it could not start or was stopped, when a signal ended it or a Lean
process that it ran, when processes of its group outlived it, and when it
did not exit with 0. The replay also fails it when it wrote anything to
standard error, since a Lean `panic!` prints `PANIC` there and goes on with
a default value. The reason names the log directory.

### Comparison and output

Comment lines are dropped, and the lines of the vector file and of the two
result files are then compared position by position, up to the longest:

- a vector line that is not an id, an input and an output gives
  `vector N: not an id, input and output`, and one whose id an earlier
  vector has gives `vector N: an id given twice`;
- a result after the last vector gives `result N: of no vector`;
- otherwise the line of the replay must be the id of the vector and an
  output, with the same bytes as the line of the host tests, or the
  problem is `<id>: the replay gives "<line>", the host tests "<line>"`,
  with `nothing` for a missing line.

A vector file without a vector, or whose first line names no source, gives
one problem more. Outputs are never parsed, so `1` and `1.0` differ and a
number above `u64::MAX` keeps its digits. Every vector of the file is
compared: a vector that the specification or the host tests cannot run
stays out of the file, the contract lists it with its reason, and review
checks that the vectors of the file and those listed make up the frozen
count.

The command prints the host and the prefix of the installation, a line
`compared <component>` for each component that it compares, a line
`FAILED <component>: <problem>` for each problem, a line
`not compared <component>: it names no replay` for each component whose
block names no replay, and `<n> components, <m> problems`. For several
components it also prints the whole seconds of each command, as
`build of the replays: <s> s`, `build of <component>: <s> s` for a build
alone and `replay of <component>: <s> s`. A problem before
any comparison, such as a block that cannot be read, is then the only line
before the counts, a `FAILED` line without a component, and the host line
is not printed. It exits with 1 when there is a problem and with 2 for a
usage error. It writes no receipt and does not check the image: the formal
step of `cargo xtask check` runs it in the image that the pin names by its
digest ([vectors in CI](#vectors-in-ci)).

### Vectors in CI

The formal step of `cargo xtask check`
([testing](conventions/testing.md#entry-points)) compares the vectors on
every run of the check that runs the step, after
`cargo xtask formal check`. In containers of
the pinned image ([image pin](#image-pin)), with the flags of the gate, as
the owner of the checkout, which they mount at its path, it replays the
[fixture](#fixture) with `--exact --ignored --nocapture` and requires a line
that starts with `test result: ok. 1 passed; 0 failed`, since an exact
filter that matches no test passes as well. It then empties
`artifacts/formal/vectors`, runs the host tests of the kernel and
user-space workspaces with `KREPI_VECTOR_RESULTS` set to that directory, and
runs `cargo xtask formal vectors` without a component in a container. Each
container is named after the process of the check and its part and is
removed before and after it runs, also when the check stops, which kills
only the Docker client. The image runs executables built on the host, so the
step needs a linux-aarch64 host with Docker and the pinned image: without
one of them, or without Lake in the image, it ends as a tool failure, which
fails the check like a failed step. `--skip-formal` records the step as not
run; no workflow passes it, and the jobs that run the step pull the pinned
image before the check and require the step to have passed in its receipt.
In the pull request and main lines that is the job `formal step` of the
workflow `check`, which runs the check with `--lanes formal`, while the job
`cargo xtask check` runs its other lanes without the image.
Since `check summary` is required and waits for the job `formal step`, a
failed comparison blocks a merge. Selecting the components one by one and
a receipt of the comparison are planned.

### Fixture

The fixture component of the tests lies in
`xtask/src/formal/fixtures/vectors/`: `sum.vectors`, three vectors of the
sum of two natural numbers as `a=<m> b=<n>`, one of them above `u64::MAX`;
`Sum.lean`, its replay, with Lean core only; and `sum.results`, its host
results. The unit tests write it into Git repositories, with a Lake
stand-in in place of the pinned Lean. The ignored test
`formal::vectors::tests::the_fixture_replays_with_the_pinned_lean` replays
it with the pinned Lean in a stage of the Lake project of the repository,
which links the Aeneas library and Mathlib but builds neither, and checks
that equal results pass, that results with one item that differs or a line
that is no vector give exactly that problem, and that a replay that panics or
that Lean stops fails, within 300 s. The formal step of `cargo xtask check`
runs it in the image ([vectors in CI](#vectors-in-ci)), and a local run
needs the `darwin-arm64` installation at
`artifacts/formal/tools`:

```sh
cargo test --manifest-path xtask/Cargo.toml --bin xtask -- --ignored --exact \
  formal::vectors::tests::the_fixture_replays_with_the_pinned_lean
```

## Differential random tests

Differential random tests drive a host build of a component of the core and
its Lean specification with the same random sequences of operations and
compare them after each step
([layout](conventions/testing.md#layout)). For the `objects` component the
Lean side is a driver on the statement side,
[`Krepi.SpecTests.Objects.Drt`](../verification/Krepi/SpecTests/Objects/Drt.lean),
with its self-tests in `Krepi.SpecTests.Objects.DrtTests`. The host side is
a test of the kernel library ([host side](#host-side)), and
`cargo xtask formal drt` makes the sequences ([generator](#generator)),
compares the two sides ([comparison and negatives](#comparison-and-negatives)),
builds and replays the [corpus](#corpus) in `verification/drt/`, and runs
in CI, on the corpus and each night on new seeds ([DRT in CI](#drt-in-ci)).
A difference repeats alone
([reproducing a difference](#reproducing-a-difference)) and is classified
before anything changes ([disagreements](#disagreements)).

### Driver

The driver imports the hand-written specification of the component and the
JSON parser and printer of Lean core, `Lean.Data.Json.Parser` and
`Lean.Data.Json.Printer`, and nothing generated. Its world is the object
table, none until `ObjectTable::new` succeeds; the write-set buffer and the
audit counters of one CPU; and the values of its handles, the references
that `occupy` returned and the free quota records, which the operation
`record` makes with every limit and usage 0 and the operation
`start_record` in the starting state of the record of a process,
`QuotaRecord.start` of the specification. A later `ObjectTable::new` that
would succeed is not run (`table`), since
[a boot builds its table once](domains/objects-capabilities/objects/contract.md#object-kinds-and-pools);
one that the contract refuses answers its error. Each of the 19 entries of
the
[entry table](domains/objects-capabilities/objects/contract.md#entry-points)
runs the definition of the specification that states it. `seq`, `record`
and `start_record` are operations of the driver, not entries; the starting
state of the code is private to its table, so the host side answers
`start_record` with a record of the same value that its test code writes.
The quota entries take free records, never the records of the copies of a
buffer. The specification takes the sizes of the items of the eight
allocations and their owner identities as parameters, and the request gives
them; the storage of `ObjectTable::new` is the number of slots of each
carved pool.

The executable `krepiDrtObjects` of `verification/lakefile.toml` has the
driver as its root module. Without arguments it answers each line of
standard input with one line on standard output, flushed after each, from
the empty world, until the end of the input, and exits with 0; with
`--bench <n>` it answers `n` requests of a fixed cycle that starts from the
empty world and prints `steps <n> ns <total> ns/step <mean> bytes <bytes>`;
other arguments exit with 2. A request that is not run is a response, so a
bad line ends nothing and the driver writes no standard error while it
answers. Unlike a [replay module](#replay-module) the driver defines a
top-level `main`, which a Lake executable needs; it is the only `main`
below `verification/Krepi/`, since the root module of the
[base round](#base-round) imports every module. It is not a default target:
the gate builds the driver and its self-tests as modules of the library
`Krepi` and does not link the executable.

`lake build --wfail krepiDrtObjects` in `verification/`, with the
[environment](#environment-of-tool-commands) of the tool commands and
`artifacts/formal/lake` linked to the Aeneas library of the installation
and its packages as in a stage, builds the executable at
`.lake/build/bin/krepiDrtObjects`; `.lake/build/bin/krepiDrtObjects < IN`
runs it. Locally that is the `darwin-arm64` installation at
`artifacts/formal/tools`; in the [pinned image](#image-pin) it is
`/opt/krepi-formal`, in a container with the flags of the gate. The image
has no C compiler of the system: Lake compiles the C of the modules with the
`clang` of the Lean toolchain and links with its `ld.lld`. In the same way
`lake build --wfail Krepi.SpecTests.Objects.DrtTests` builds the driver and
runs its self-tests.

### Requests and responses

A request is one line, a JSON object of exactly two keys: `op`, the name of
an operation, and `args`, an object of exactly its arguments; a key given
twice counts once, with its last value. The response is one line, a JSON
object of `state`, the [canonical text](#canonical-text) of the world after
the request, and one of `ok`, an object of the fields of the result, `err`,
the name of the error of the entry as the contract writes it, such as
`StaleReference`, or `bad`, why the request was not run. A refused entry
changes nothing but `commit`, which empties the buffer in both outcomes; a
request that is not run changes nothing.

| `op` | `args` | `ok` |
| --- | --- | --- |
| `objects::validate_capacities` | `bytes`, `free`, `table_pool`, `cpus`, `others`, `sizes` | `capacities` |
| `Capacities::allocations` | `capacities`, `sizes`, `owners` | `allocations` |
| `Capacities::root_limits` | `capacities`, `committed`, `loaded` | `limits` |
| `ObjectTable::new` | `capacities`, `first`, `storage` | None; the world takes the table |
| `ObjectTable::resolve` | `reference`, `kind` | `slot` |
| `ObjectTable::choose` | `pool`, a pool number, `class` | `slot`, a slot number |
| `ObjectTable::occupy` | `pool`, a pool number, `slot`, a slot number, `owner` | `handle`, `reference` |
| `ObjectTable::release` | `reference`, `kind` | None |
| `QuotaRecord::check` | `record`, `item`, `n` | None |
| `QuotaRecord::charge`, `QuotaRecord::credit` | `record`, `item`, `n`, `class` | None |
| `QuotaRecord::split` | `parent`, `child`, `item`, a split item, `share` | None |
| `QuotaRecord::merge` | `parent`, `child` | None |
| `QuotaRecord::start_root` | `record`, `limits` | None |
| `WriteSet::stage` | `key` | None |
| `WriteSet::commit` | `point` | None |
| `WriteSet::discard` | None | None |
| `ObjectTable::counts` | `pool`, a pool name | `counts` |
| `QuotaRecord::usage` | `record`, `item` | `usage` |
| `seq` | `seed`, a number | None; the world is empty |
| `record` | None | `handle`, of a new free record of 0 |
| `start_record` | `capability_slots`, `table_pool` | `handle`, of a new free record in the starting state of a process |

The names of the entries are those of the entry table and the keys the
parameter names of their functions, with `sizes` and `owners`, the
parameters of the specification that the code fixes; `seq`, `record` and
`start_record` are operations of the driver, and the keys of
`start_record` are the parameters of `QuotaRecord.start`. The values of
`free`, `table_pool`, `cpus`, `others`, `committed`, `loaded`, `first`,
`n`, `share`, `seed` and `capability_slots`, of `pool` in `choose` and
`occupy`, of `slot` in `occupy` and of `slot` in the result of `choose` are
JSON numbers; every other value is a JSON string, with no white space and
no `=`:

| Value | Form |
| --- | --- |
| Number | Decimal digits, below $2^{64}$, and a slot number and each of the twelve fields of the capacity record below $2^{32}$; a number beyond its bound is `args`. The numbers in strings, joined by `/` in `capacities`, `storage`, `limits`, `sizes` and `owners` or in a reference or a key, are the same |
| `bytes` | Two lowercase hexadecimal digits for each byte |
| `reference` | `r<pool number>:<slot number>:<generation>`; as an argument also `h<n>`, the handle of a reference |
| `owner` | `kernel`, or a reference |
| `record`, `parent`, `child`, `handle` | `h<n>`, the handle of a free record or of a reference, numbered from 0 in the order of their making |
| `pool` of `counts`, `kind`, `class`, `item` | A pool name, in the order of the pool numbers `process`, `thread`, `endpoint`, `notification`, `device_directory` or `device_grant`; a kind, one of these six, `reply` or `vm_region`; a class, `ordinary` or `control`; an item, in the order of a record `child_processes`, `endpoints`, `notifications`, `capability_slots`, `committed_pages`, `loaded_pages` or `page_table_pages`, and for `QuotaRecord::split` one of these five other than `capability_slots` and `page_table_pages`. They are the names of the [replay](../verification/Krepi/SpecTests/Objects/Replay.lean) of the test vectors |
| `key` | `slot:<pool name>:<slot number>`, `counts:<pool name>`, `kernel` or `other:<n>` |
| `point` | `none`, or `armed` |
| `capacities` | The twelve fields of the capacity record in their order, the pages of a table pool and the CPUs, joined by `/` |
| `storage`, `limits` | The five carved pools, or the five split items, in their order, joined by `/` |
| `sizes` | The nine sizes of `Sizes` joined by `/`: the bytes of a slot of the process, thread, endpoint, notification and device grant pools, of an entry of a capability table, of a row of a VM region table and of the buffer of one CPU, and of a page |
| `owners` | The eight identities of `OwnerIds` joined by `/`: those of the allocations of the process, thread, endpoint, notification and device grant pools, of the capability tables, of the VM region tables and of the write-set buffers |
| `allocations` | `<pages>/<owner>` of the eight allocations, joined by `,` |
| `slot` of `resolve` | `<state>/<generation>/<record>`, the state `free`, `retired` or the owner of an allocated slot |
| `counts` | `<free>/<allocated>/<retired>` |
| `usage` | `<limit>.<ordinary>.<control>` |

A record is its seven items in their order, `<limit>.<ordinary>.<control>`
each, joined by `,`. The reasons of `bad` are `line`, a line that is not
such an object or that writes a number other than in decimal digits; `op`,
an unknown operation; `args`, keys that are not those of the operation or a
value that is not of its form; `table`, `WriteSet::stage`,
`WriteSet::commit` or an entry of `ObjectTable` other than
`ObjectTable::new` before there is a table, or an `ObjectTable::new` that
would succeed while there is a table; and `handle`, a handle of no value or
of another value, or one record as both parent and child.
`WriteSet::discard` takes no table and runs before one.

**Sequences.** The sequences of the tests start from the empty world and
build one table. `Capacities::allocations` and `Capacities::root_limits`
take only capacities that `objects::validate_capacities` gave with the same
`sizes`, for `allocations` a
[premise](domains/objects-capabilities/objects/proof.md#premises) of its
proof; `sizes` are the constants of the core, and `owners` distinct owner
identities.

### Canonical text

The canonical text of a world is one line of segments separated by single
spaces, each a fixed prefix, `=` and its content, in this order:

1. with a table, for each pool in the order of the pool numbers,
   `pool=<pool number>:` and its slots by slot number,
   `<state>/<generation>/<record>` joined by `;`;
2. with a table, `counts=` and the counts of the six pools in that order,
   joined by `;`;
3. with a table, `kernel=` and the record of the kernel domain;
4. `ws=` and the entries of the buffer in the order of staging,
   `<key>><copy>` joined by `;`, where a copy is a slot, counts, a record or
   `none`;
5. `audit=` and the counters of the six pools,
   `<occupied>/<released>` joined by `;`;
6. `records=` and the free records by handle number, `h<n>:<record>`
   joined by `;`.

The values have the forms of the table above, and a list without items
leaves its content empty. The slots and the kernel domain have their
records, as the copies of the buffer do, so a record that `commit` writes
back differs at that step. The text leaves out the capacities of the table,
which later responses show, such as the slot that `choose` gives, so a
difference in them shows at a later step. After `ObjectTable::new` of a
record of every capacity 1 and every reserve 0 from the first pool number
1 it is:

```text
pool=1:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 pool=2:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 pool=3:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 pool=4:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 pool=5:kernel/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 pool=6:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 counts=1/0/0;1/0/0;1/0/0;1/0/0;0/1/0;1/0/0 kernel=0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 ws= audit=0/0;0/0;0/0;0/0;0/0;0/0 records=
```

### Host side

The ignored test `objects::tests::drt::answers_the_requests` of the kernel
library answers the requests of the file that `KREPI_DRT_INPUT` names, one
per line, and writes the responses to the file that `KREPI_DRT_OUTPUT`
names; `cargo test` alone lists it as ignored. A request is `seq <seed>` or
`op <operation>` followed by ` <key>=<value>` for each argument, the values
in the forms of the table above; a response is two lines: `ok` followed by
` <key>=<value>` for each field of the result, `err <name>` or
`bad <reason>`, then `state ` and the canonical text. The host side starts
a new sequence from the empty world at each `seq` line, even one whose
seed is bad, builds one table and numbers the references and free records
as the driver does, answers `bad` to an `op` request with the same reasons
and changes nothing then, a repeated key being `args`, and flushes each
response before it answers the next, so that a panic leaves the responses
up to the step before. It answers `start_record` with the starting record
that `occupy` writes into the copy of a process slot, written out in the
test code, which a self-test compares with that copy. `sizes` and `owners`
other than the constants of the core and a storage of 65,536 slots or more
are `args`. Its self-tests in `objects::tests::drt::cases` run each entry
and operation, the reasons of `bad` and the line format with the other
tests of the library.

### Generator

`cargo xtask formal drt` makes the sequences with the driver as its
oracle: after each request it reads the handles of the result and, from
the canonical text, the state and generation of each slot, the keys of
the buffer and the free records, and chooses the next request from them,
so it models no entry itself. Sequence `i` of a run from the seed `S` has
the seed `S + i`, which seeds the generator SplitMix64 of xtask
([determinism](conventions/testing.md#determinism-and-time)); no clock is
read, so a seed gives the same requests on every host.

A random sequence has a uniform number of 1 to 64 steps after `seq`. At
each step the generator aims, with probability 10 %, at a call that the
contract refuses, of an entry that can be refused in the world, and makes
a legal step otherwise: a table of small capacities, one to three slots
in most pools, reserves of 0 or 1 and once in eight the most capability
slots, 65,536; occupations planned as `choose`, the slot and the counts
staged, `occupy` and sometimes the slot staged again and `commit`;
releases planned in the same way; stages of new and of held keys,
resolves, counts, quota entries on free records, `commit` and `discard`.
`Capacities::allocations` and `Capacities::root_limits` take only
capacities that `objects::validate_capacities` gave in the sequence, and a
sequence builds one table, as the [sequences](#requests-and-responses) of
the driver require.

Values reach the bounds of the checks: one `validate_capacities` in four
has 0 to 63 free pages, around the pages that small capacities need, and
one in sixteen $2^{64} - 1$ other pages; one control charge and one limit
of `start_root` in eight is at least $2^{64} - 4$. The steps that aim at a
refusal include invalid capacities also in `ObjectTable::new`, a release
of a slot beyond its pool and a split beyond the room of its parent but
within its limit. Some refusals need
legal steps first, which the generator plans and then makes: when the
slot of a released reference is allocated again, half the steps that aim
stage that slot and its counts and release the reference, which
`StaleReference` refuses; a release of the device directory stages its
slot and counts first, since the contract checks the copies before it
refuses the directory; and a split beyond the room of an item that its
parent has not used charges the parent first. The share of the steps that aimed counts the
step at which the generator chose to aim, which may be such a legal first
step, so it is not the share of the refused calls.

Some branches the generator does not reach, so that neither its runs nor
the corpus can show a defect in them: the quota entries take only free
records, so the usage of a process record beyond its page tables, a
change of the record of the kernel domain and the write-back of a record
with a usage never occur, and neither do a retired slot, a generation or
a counter of the audit that wraps, nor a child limit of `split` that
reaches $2^{64}$, or a held key staged into a full buffer and a `commit` or
`discard` of a full buffer, since a random sequence has at most 64 steps
and a fill sequence ends at its refused key.

`WriteSet::stage` refuses a new key only in a full buffer of $W = 64$
keys: the table and 65 distinct keys, 66 steps after `seq`, more than a
random sequence has. So one sequence in 32, chosen by its seed, is a fill
sequence instead: `ObjectTable::new`, 64 distinct keys and a 65th, which
`WriteSetFull` refuses. The summary counts the fill sequences apart, and
both shares, of the steps that aimed at a refusal and of the answers that
are errors, count only the random sequences.

### Comparison and negatives

The command builds the test executable of the kernel library twice on the
host, as it is and with the registered mutant `resolve-ignores-generation`
of the target `objects` in a copy of `kernel/`, and the driver twice, as it
is and with the specification mutant `stage-frame`, under which
`WriteSet.stage` takes the copy of the table again for a key that the
buffer holds
([specification mutations](domains/objects-capabilities/objects/proof.md#specification-mutations)).
It makes the sequences with the first driver, writes their requests in the
line format to `work/requests`, and both executables and the second driver
answer them. For each sequence it compares the answers and the canonical
texts step by step and reports the first step at which they differ, with
the command that repeats it
([reproducing a difference](#reproducing-a-difference)). Only the first
difference of a sequence is compared, since
the later requests follow the world of the specification. A `bad` of the
driver is a harness error and stops the run; a `bad` of the host side is a
difference marked as a suspected harness error. A side that ends early, as
after a crash, gives no response to the later sequences, which then each
differ at `seq`; only the first of these is a difference to repeat.

The run passes when the host side agrees with the specification at every
step, every entry was called, each of the 14 entries that the contract can
refuse answered both `ok` and an error, and both negatives are detected:
the implementation mutant first differs from the specification in some
sequence at `ObjectTable::resolve`, where the specification answers
`err StaleReference` and the mutant `ok`, and the specification mutant
from the host side at `WriteSet::stage`, where both answer `ok` with other
buffers; a first difference elsewhere fails the run. The command prints
the seed or the corpus, the sequences, fill and random, the most steps of
a random sequence, the steps and entry calls, for a seed the share of the
steps that aimed at a refusal, the share of the answers that are errors,
with their denominators, the SHA-256 of `work/requests`, the calls
of each entry with their `ok` and `err`, a line for each negative with the
side that is the mutant and each difference, the counts that decide, and
the seconds of the Lean builds, of the run and of the drivers of the
specification in it with their requests; it exits with 1 unless the run
passed, as after `FAILED`, a run that could not compare, which names the
seed when the driver stops at a sequence of a seed. `--receipt FILE`
writes the counts of the summary, the conclusion of the run and the
seconds to `FILE` as JSON, with the keys `source`, `sequences`, `random`, `fill`,
`most_steps`, `steps`, `entry_calls`, `aimed`, `answered_err`,
`random_steps` and `random_entry_calls`, the denominators of `aimed` and
`answered_err`, `requests_sha256`, `called`, `rejecting`, `negatives`,
`differences`, `passed` and `seconds`.

### Corpus

The corpus of a component, `verification/drt/<component>/corpus.txt`, is
a text of entries. A line that starts with `#` is a comment, a blank line
ends the comments before it, and an entry is a line `seq <seed>`, the seed
of the sequence that it was cut from, then for each step `op` and a
request in the line format of the [host side](#host-side), with the
handles numbered as in a sequence. `--replay FILE` has the driver of the
specification answer the entries in their order, each from the empty
world, and compares them as it compares the sequences of a seed; an entry
of more than 64 steps counts as a fill sequence. The corpus holds no
answers: the driver gives them again on every replay. A `Capacities::*`
step of capacities that no earlier `validate_capacities` of its entry gave
stops the replay as a harness error, as does an entry without the answer
of `ok` or of an error that its last comment names.

`cargo xtask formal drt --build-corpus FILE --seed S --sequences N` runs
the sequences of the seed and then writes the corpus of what they showed.
Its 41 features are `ok` and each error of the 19 entries, as the entry
table of the contract gives them, and the two negatives, and each first
difference of the host side at an entry is one more. For each, in that
order, it takes the first sequence that has the feature on its own,
compared alone, so that a difference that only follows a crash of the host
side in an earlier sequence is not kept; a feature that no sequence has is
printed as missing, and the command then exits with 1. It cuts the
sequence by deletion: from the last step to the first it leaves one step
out and keeps the cut if the feature still holds, and it passes again
until a pass cuts nothing. A cut leaves out the steps that name a handle
that no kept step gave and numbers the handles again as the driver gives
them; it is no candidate when the driver answers a step `bad` or a
`Capacities::*` step takes capacities that no
`objects::validate_capacities` before it gave, which the
[sequences](#requests-and-responses) of the driver require and the driver
does not check. A feature holds on the answers of the specification, or,
for a negative or a difference, on the first difference between its two
sides, which answer each candidate again.

The result has no step that can go alone. Delta debugging, which leaves
out halves and then smaller parts, finds such a result in fewer runs on
long inputs, but a sequence has at most 64 steps here, and leaving out one
step at a time is short to state and to check. Each entry has a comment
`# <feature>: seed <seed>, <kept> of <steps> steps`; that of `WriteSetFull`
is cut from a fill sequence and keeps its 66 steps. Entries follow them
for the mutants that random sequences show and the entries before miss,
registered ones or changes of one statement of the kernel library, each
under a comment `# kills <mutant>` that gives the file and the change of a
mutant that is not registered: the first difference of the mutant from
the specification, built in the same way with `--kernel` the test
executable of the kernel library with that mutant. `--build-corpus` writes
only the entries of the features, so the command with `--kernel` writes
these to another file, and their `difference` entries are added to the
corpus again, with their comments, after each rebuild. The file is named
in the first comment as the command line gives it, so a corpus is built
with a path relative to the root. A unit test holds the corpus of `objects` to at most 200
entries of at most 64 steps, but for at most two fill entries, with an
entry for each feature and an entry of a difference.

### Reproducing a difference

A difference prints the command that repeats it,
`cargo xtask formal drt --seed <seed> --sequences 1 --repeat` for a
sequence of a seed and `cargo xtask formal drt --replay <file> --repeat`
for an entry of a corpus. With `--repeat` the command compares as a run
does but judges only the differences: it prints the summary without the
lines of the negatives, passes when no sequence differs and exits with 1
when one does, so a difference that reproduces exits with 1. A difference
of executables built elsewhere, such as those of a mutant, repeats with
the same `--kernel` and `--mutant`. A seed gives the same requests in a
run and in its repeat, whose SHA-256 the summaries print. The line of a
negative prints the command of its sequence too, but `--repeat` judges no
negative: an implementation mutant repeats with its test executable as
`--kernel`, and the specification mutant only in a run.

### Disagreements

A difference, or a `bad` of the driver, is classified before anything
changes, in one of three classes:

- an implementation defect, where the code does not do what the contract
  and the specification say: a finding against the code, which the code
  fixes in its own change, with an entry of the corpus that shows it;
- a specification error, where the specification does not say what the
  contract says: a finding against the statement side, which a change of
  the statements fixes under their rules
  ([statements and proofs](#statements-and-proofs));
- a harness error, where the generator, the driver or the host side is
  wrong: the change that found it fixes the host side or xtask, and a
  change of the statements fixes the driver.

Some limits bound what a difference shows. Only the first difference of
a sequence is compared, so a second defect in the same sequence shows only
once the first is fixed. The canonical text has no capacity of the table
and no count of the capability slots of a slot, so a difference in them
shows only at a later response that reads them. The driver does not check
that `Capacities::*` takes validated capacities, which the generator, the
cuts of the corpus and the replay keep. And a check that the specification of
`ObjectTable::new` misses may show as `bad table` at a later step, a
harness error that stops the run, rather than as a difference.

### DRT in CI

The job `formal step` of the pull request and main lines replays the
corpus as its last step,
`cargo xtask formal drt --image --replay verification/drt/objects/corpus.txt`,
after the step that requires the formal step to have passed and the
uploads of the receipt and the ledger, which always run, so that they are
uploaded before it starts. It has a deadline of 1 minute with 30 seconds
to stop, in a step with a limit of 2 minutes. The host builds the two test
executables, and the rest runs in a container of the pinned image with the
flags of the gate, as the owner of the checkout, which it mounts at its
path, named after the process and removed before and after it runs, as in
the formal step ([vectors in CI](#vectors-in-ci)); `--image` needs a
linux-aarch64 host. With `--image` the files of `--replay` and `--receipt`
must lie below the root, which is all that the container shares with the
host. The step uploads nothing: its log holds the summary,
with the SHA-256 of the requests that a local replay prints too. Since
`check summary` waits for the job, a failed comparison blocks a merge.

The nightly line has the job `nightly differential random tests`, on
`main` only, with a limit of 43 minutes. It pulls the pinned image within
3 minutes and runs 10,500 sequences from the seed of its run number times
$2^{20}$, `--seed "$((RUN << 20))"` with `RUN` the run number, so that the
seeds of two runs never overlap and a rerun repeats them, under a deadline
of 38 minutes with 90 seconds to stop, with the receipt in
`artifacts/drt-receipt.json`. The next step requires at least 10,000
random sequences of at most 64 steps in the receipt, and a step that
always runs uploads it as
`nightly-drt-receipt-<commit>-<run id>-<attempt>`.
A unit test of the check holds both jobs to these steps, their order and
commands and their deadlines within the limits, and no other job runs the
tests.

## Statements and proofs

A statement is a proposition on the statement side, and a theorem in a
proof file proves it. The statement side is the hand-written part of the
Lake project that decides what the statements mean:

- every tracked hand-written `.lean` file below `verification/` outside
  `verification/Krepi/Proofs/` and the calibration project: the
  specifications below `Krepi/Spec`, their properties and tests below
  `Krepi/SpecProperties` and `Krepi/SpecTests`, the statements below
  `Krepi/Statements`, the models, the qualification proofs with their
  definitions, and the reviewed external declarations below `externals/`;
- the registry of library axioms, `verification/axioms.json`;
- the Lake project files `verification/lakefile.*`, `lean-toolchain` and
  `lake-manifest.json`.

The [calibration target](#calibration-target) has a Lake project of its
own, `verification/qualification/calibration/`, which is on neither the
statement side nor the source rules of this project. Its statement side,
in its own layout, is the same rule applied to that project: its
hand-written `.lean` files outside its `Krepi/Proofs/`, its `axioms.json`
and its `lakefile.toml`, with the hash in its own `statements.json`. It is
not a declared target, so a change of it is not a change of a statement
and needs no label `spec`; its paths are gate inputs, so a change of them
runs the gate.

Generated modules and the root module exist only in the stages of a run.
`verification/tcb.json` is not on the statement side; the registry rules
of the [guard](#guard) review its changes.
Nor are the pins of the tools: `verification/toolchain.json` and the patch
of the Aeneas Lean library in `verification/tooling/` also decide what the
definitions of that library mean. A change of them changes no statement
hash, but the guard requires the label `spec` for it, and
`cargo xtask formal toolchain-check` and the image build check it ([tool
checks](#tool-checks)). The same holds in the guard for
`verification/extraction.toml`, which every change of the target triple of
the extraction must also change.

Statements, and the definitions that they use, are exposed and public:
their module opens `@[expose] public section` after its imports, and a
registered statement in it is a line that begins with `def S : Prop := ...`,
without parameters and with no attribute or modifier before `def` on that
line. The text check of the [premises](#premises) reads this form alone, and a
unit test holds every registered statement to it. The theorem that proves a
statement is `public theorem t : S` in a module below `Krepi.Proofs`, whose
proof body is private to the module. Every hand-written file is a module file. A
minimal example on Lean 4.35.0 showed that

- the statement and the theorem build with `lake build --wfail`, and the
  audit reports the axioms of the proof;
- the Git tree of the statement side stays the same when only a proof
  changes, and changes with a definition that a statement uses, also when
  the file of the statement itself does not change;
- Lean rejects only cyclic imports, so a statement-side file that imports a
  proof builds, and the import rule below is needed to reject it.

A statement file is not itself the challenge that the comparator checks:
the comparator needs each of its theorem names to be a theorem of the
challenge, and the statement file has only the definition `S`. The
[comparator](#comparator) part generates the challenge from
`statements.json`: a module that imports the stage of the base round but
its proof modules and states `public theorem t : S := sorry` for each
proved statement of a unit.

**Statement hash.** The statement hash of a commit is the Git tree object
that holds exactly the commit's paths of the statement side, at their
repository paths. `verification/statements.json` records it, and it is not
on the statement side itself. With Git alone, in a checkout of the commit,
these commands print it, through an index of their own in a subshell, so
that later Git commands of the shell use the repository's index again:

```sh
(
  export GIT_INDEX_FILE="$(mktemp -d)/index"
  git read-tree HEAD
  git rm -r --cached --quiet -- . \
    ':(exclude,glob)verification/**/*.lean' \
    ':(exclude)verification/axioms.json' \
    ':(exclude,glob)verification/lakefile.*' \
    ':(exclude)verification/lean-toolchain' \
    ':(exclude)verification/lake-manifest.json'
  git rm -r --cached --quiet --ignore-unmatch -- verification/Krepi/Proofs \
    verification/qualification/calibration
  git write-tree
)
```

The gate writes the same tree with `git ls-tree` and one `git mktree` for
each directory with files of the statement side, from the deepest up. Like
`git write-tree`, this writes tree objects into the repository, and no
reference or index. A change of the statement side therefore changes the
hash: the base round rejects a snapshot whose `statements.json` records
another, and the guard requires the label `spec` and an approval of the new
hash.

**Import rule.** A file of the statement side imports neither the root
module `Krepi` nor a module equal to or below `Krepi.Proofs`. Its header
is read as Lean 4.35.0 reads it: after white space, line comments and
nested block comments, an optional `module`, an optional `prelude`, and
then imports of the form `[public] [meta] import [all] <name>`, each of
one name, whose components may be written as `«...»`. A doc comment or any
other token ends the header, so an import in a comment is no import.

**`statements.json`**, schema 1:

| Field | Content |
| --- | --- |
| `schema` | `1` |
| `hash` | The statement hash, 40 lowercase hexadecimal digits |
| `statements` | Each statement: `name`, the proposition on the statement side, which identifies the statement; `theorem`, the theorem that proves it; `module`, the module below `Krepi.Proofs` that holds the theorem; and `state`, `planned` or `proved` |

Names are Lean names of ASCII components. Each `name` and each `theorem`
appears once, and `name` lies outside `Krepi.Proofs`; unknown fields are
refused. A planned statement is merged with its proof pending: its module
builds without `--wfail` and may warn only ``declaration uses `sorry` ``,
its theorem is not audited, and the comparator gets no challenge for it.
A proof pull request, with the label `proof`, proves statements that
the merge base registers: it may take a statement from planned to proved
or move its proof to another theorem or module. Adding, removing or
renaming a statement restates it and needs the label `spec`
([guard](#guard)). A statement that becomes planned again, is removed or
is renamed is also a statement change.

## Models

`verification/Krepi/Models/` states, as executable Lean definitions, the
behaviour of items that proofs reach without extracting them. Each model is
registered in `models.json` with these fields:

| Field | Meaning |
| --- | --- |
| `name`, `lean` | Model name and Lean module |
| `provider` | The library or source that the model describes, with its version |
| `items` | The modelled Rust items |
| `cases` | The case kinds that the qualification is to compare with the real implementation |
| `axioms` | Model axioms, each reviewed |
| `used_by` | For each target that installs the model, the registered theorems that reach it |

The comparison of a model with the real implementation is evidence for the
model, not a proof; the modelled source remains an assumption. Until the
gate compares models with their implementations, `cargo xtask formal check`
refuses a registered model. The
definitions in `verification/Krepi/Qualification/Models/` are not models:
they serve only the type checking of three qualification cases
([qualification](#qualification)).

## Trusted boundary

| Item | Role | How it is checked |
| --- | --- | --- |
| Lean kernel and the three standard axioms | Checks every proof | Axiom audit of every registered theorem |
| Mathlib and the Aeneas Lean library | Mathematical definitions and models of integers, slices, `Option`, `Result` and other core items | Pinned Lake lock; library axioms appear in the audit and must be registered in `verification/axioms.json`, but for the native decisions of library lemmas, which `library-native-decision` items of `verification/tcb.json` admit |
| Charon, the Rust nightly and Aeneas with reviewed patches | Translation of the production source into Lean | Pinned sources and binaries; qualification regression; mutants |
| Unconstrained declarations | External functions and types without a model | Theorems hold for every interpretation; listed per target |
| Cut points (`opaque`) | Items translated without their bodies, modelled as deterministic functions of their arguments | Each cut point has a source and a reason, which states that no statement depends on two calls with the same arguments agreeing; review checks this for a function that reads hardware or global state |
| Trusted axioms | Reviewed exceptions, among them the native decisions of lemmas of the Aeneas Lean library | Items of `verification/tcb.json`, each with a reason; an item of a library lemma admits the axioms of that lemma alone, private to the library module that declares it |
| Library models (`models.json`) | Behaviour of items that are not extracted | None is registered: until the gate compares models with their implementations, `cargo xtask formal check` refuses one ([models](#models)) |
| Compiler, linker and the production toolchain | The binary that runs | Not proved; the architecture and binary layer narrows this item |
| Assembly, `unsafe` code, atomics and IRQ paths | Entry, context switch, page-table and cache maintenance, synchronization | Not covered by the sequential refinement; separate obligations |
| Hardware: CPU, MMU, GIC, timers, memory | Behaviour of the machine | Architecture assumptions checked against manuals and tested on boards; the hardware model stays an assumption |
| Firmware entry and the firmware coherence convention | State at kernel entry, and the convention on which the entry code that turns the caches on relies: before it enters the kernel, the firmware writes the image, with its boot package, the device tree and the other files that it loads for the kernel to the point of coherency and leaves no dirty line of them in a cache; after the entry, no bus master writes memory but the CPU, the DMA of the drivers of the trusted base, the firmware writing back the property buffer of a mailbox request and the firmware within its reserved regions, and a scan in progress at the hand-over reads only the reserved memory of the firmware. The entry code invalidates only the lines of its own image range, `krepi_arch::cache::invalidate_handoff_image`, and depends on the convention for the rest | Listed in the release declaration; board tests: the cache-on checks of the Raspberry Pi 5 images on the bench, obtained again for each firmware of the [firmware and lab registry](../hil/registry.toml) |
| DMA drivers without an IOMMU constraint | Device access to memory | Listed in the release declaration; such drivers are part of the trusted base |
| Firmware mailbox services | Services that the firmware provides at run time | Listed in the release declaration |

Each release declaration names its configuration, the privileged entry
points it covers, its open obligations and these trusted items. A result
obtained on a host, on QEMU or on a board, and a proof of an earlier
configuration, is never upgraded by a later theorem.

## Release declaration

No release has been declared yet. A declaration (planned) is about one commit
of `main`, the merge of the pull request that adds it. Besides naming what the
[trusted boundary](#trusted-boundary) and the section on
[devices](architecture.md#devices-and-dma) ask for, it requires:

- a manual run `full` of the gate on that commit, whose trigger is
  `FORCED_FULL` and which leaves out no part because of the paths that a
  change touched ([CI job](#ci-job)). Its record, which then has no planned
  statement, is one that `cargo xtask formal receipt --require-fresh` accepts
  ([current and fresh records](#current-and-fresh-records));
- the host tests, the builds of the images and the QEMU runs that concern it,
  besides the proof gate;
- a comparison, item by item, of the configuration of the
  [extraction](#extraction) with the release profile that builds the image,
  which lists each difference with the reason why the proofs still speak
  about the code in the image. A difference that the comparison does not list
  voids the declaration;
- before that merge, on the head that is about to be merged, one more check of
  the declared set of targets by the comparator and by an external checker
  (planned), a proof checker from outside the Lean toolchain, in the newest
  version of that checker that supports the pinned Lean, and on the same day
  a review of the security advisories of Lean, Aeneas and Charon.

## Code shapes and the provable subset

`verification/qualification/` holds a small crate of the code shapes that
targets use, with the expected outcome of the tools for each in
`cases.json`. A run of the whole gate extracts them again, in its
qualification job when it runs in parts ([qualification](#qualification)),
so a tool change that alters a translation fails before it reaches a
target. Besides the shapes taken from
the CAS project, cases record a body chosen by `cfg` (`cfg-shape`), a const
generic parameter (`const-generic`) and each construct R1 to R9 of the
provable subset (`r1-function-item-value` to `r7-private-enum` and
`r8-variant-named-bool` to `r9-lean-keyword-binding`), with what the pinned
tools give them, and the shapes of the code of the device-tree and
page-tables components: views and iterators of their own
(`borrowed-view-by-value`, `own-iterator-next`, `slice-range-generic`,
`iterator-in-iterator`, `iterator-driven-loop`, `plan-iterator-from-mut`),
byte strings, slices and arrays (`byte-string-slice`, `byte-string-return`,
`const-array-repeat`, `option-slice-join`, `option-slice-arms`,
`option-slice-call-in-value`, `option-slice-literal-check`,
`option-slice-literal`, `option-slice-helper`,
`slice-is-empty`, `nested-array-index`, `nested-index-call`,
`repr-c-array-field`, `capacity-at-new`), conditions and flags
(`const-bool-parameter`, `or-chain-let`, `or-chain-helper`,
`negation-flag`, `negation-in-condition`, `negation-return`), enumerations
in arrays (`element-enum-match`, `element-enum-by-value`), constants whose
initializers can fail (`fallible-constant`) and an `Option` of a structure
reached by value (`option-array-by-value`), and those of the object table:
a structure that holds a mutable slice for each pool
(`table-of-mut-slices`) and the forms of it that the tools reject
(`shared-table-read`, `shared-table-join`, `shared-storage-lengths`), and
a buffer of enumerations with data in the C layout
(`repr-c-enum-buffer`), with a handle of a pool, a slot and a generation
checked through a view (`generation-handle`), a state whose variant
carries an enumeration with data (`nested-enum-payload`) and a loop
that writes through a table held by `&mut`
(`loop-through-mut-table`), and those of the saved user context: an array
of `u128` elements in a structure (`u128-array-element`), a structure
aligned to 16 bytes (`align-attribute`), the frame of a saved context in
the C layout, built, read and written by constant index
(`saved-context-frame`), and a check by `?` before writes by constant
index (`try-then-indexed-writes`), and those of the budget ledger: a count
scaled by a rate in `u128` and narrowed after a comparison
(`u128-scaled-conversion`), copies of the items of a table found by a sparse
array of indices (`sparse-copy-table`), a write of a field three structures
deep chosen by an enumeration (`nested-class-field`) and a structure update
that writes an `Option` of a structure (`source-in-record-update`), and
those of the capability tables: the walk of links between the entries of
several tables on their shared slice (`link-walk-through-tables`), a loop
that holds the table itself by `&`, which the tools reject
(`shared-table-loop`), a plan and the results of its
staged keys in the place of branches (`staged-plan-results`), a record
packed into the words of its storage (`record-in-words`), the calls of a
method for the places of a plan, written out in place of a loop, with the
result of each passed to the next (`chained-plan-steps`), the results of
several calls given by value in one array to the loop that returns the one
that answers (`result-array-by-value`) and a loop over the places of a plan
whose state is the plan and the place of a descent, and which looks up the
items so far before it writes the next one (`plan-loop-descent`), and those
of the waits and IPC components: a table that a function holds by `&mut` and
lends by `&` in its branches and its loop (`mut-table-lent-shared`), a
walk of links that lends such a table in each turn
(`link-walk-with-mut-table`), entries of three components called in one
write set, with a loop that ends the write set of each turn
(`components-in-one-write-set`), a thread put into a queue and taken out of
it on the copies of its neighbours (`queue-neighbours-in-copies`), an array
of optional registrations (`optional-registrations`), links that the kind of
a wait chooses (`links-by-wait-kind`), the fields of elements in an array
of records and in their copies (`fields-of-nested-elements`), a record made
from a constant by a structure update (`record-from-constant`), an element
of a mutable slice lent to a method (`slice-element-by-mut`), a `match` on a
pair with a `Result` in it (`match-on-pairs`), a record made from the result
of a call by a structure update (`update-from-call`), a queue whose links,
ends and keys an enumeration with a reference in it chooses
(`queue-by-payload`) and a loop that writes two arrays of flags and lends a
table by `&mut` in each turn (`flags-with-lent-table`), and those of the
kernel root and the creation of processes: a structure with a field that
borrows another structure by `&mut` (`borrowed-structure-in-field`), a
structure with three fields that borrow for one lifetime, whose parts an entry
lends apart once (`root-lent-in-parts`), a plan that borrows from an
element of a mutable slice (`plan-from-slice-element`) and a constant whose
initializer calls a `const fn`, written whole into an element of an array
(`constant-from-const-fn`), and that of the dispatch table: a `match` on two
integers with one arm for each row (`match-on-two-integers`). One
records a form to avoid: a field with the name of a module before a
field whose type comes from that module (`field-named-as-module`). Five are of
the vm component: a set of numbers in an array of words, whose bit for a number
is read and written with a shift by that number (`shift-by-element`), a write
whose place, a head or a row, a number chooses (`write-by-link`), a loop that
goes back over a range and carries the last element with work that it found
(`last-kept-option`), a generic function that empties a write set for an error
alone (`kept-on-error`) and an arm that overwrites a whole structure behind a
`&mut` (`overwrite-in-arm`). Two are of the storage that a call lends: a
method that lends an element of a slice on, which the tools reject with the
structure of the slice by `&mut` (`borrow-lent-through-borrow`) and translate
with it by value (`borrow-lent-by-value`). Two are of the destruction of a
process: a `match` on a phase that lends many parts to the function of each
phase (`phase-of-many-parts`), and a form to avoid, a structure with a field
that borrows by `&mut` another one that borrows itself
(`borrower-lent-in-field`). One more
case records two extractions of one enumeration, as two targets make them, whose
definitions one Lean module imports together (`enum-in-two-parts`). Some
constructs that the prototype used, such as `Iterator::any` and `flatten`, do
not translate into code that a proof can rely on; the
[provable Rust subset](conventions/provable-subset.md) lists them with the
other constructs that stop extraction or proofs, and the forms to write
instead, for the modules that proofs are to cover.

## Legacy inventory and admission

`verification/legacy.json` is empty by design and stays so: no production
function is admitted without a proof as a legacy function. Every production
function of the kernel workspace is instead in the `proves` or `unclosed`
list of a target or covered by an open obligation that the contract of its
component lists, and `cargo xtask formal check` holds the inventory of
these functions against both. It runs no tool and proves nothing. Admitting a
function to `proves` also takes a review of its contract, of what the change
affects and of the closure of what the function depends on; proving its
theorems again does not replace that review.

The inventory reads every tracked `.rs` file below `kernel/`, build
scripts included, and parses it with `syn`. Its roots are the sources of
the targets that `cargo metadata` reports for the kernel workspace, with
the command of the `manifests` step: those of library, binary and
procedural-macro targets are production roots; those of tests, examples,
benchmarks and build scripts are not. From the roots it follows `mod`
declarations by the rules of rustc, `#[path]` and inline modules included,
only to find the files that production code reaches; a file that two
declarations load is followed from both:

- A test module file, the file of `#[cfg(test)] mod x;` or of a `mod`
  declared in an inline `#[cfg(test)]` module, is test code, and so is
  every file that only test code, a root that is not a production root or
  a build script reaches. A file that production code reaches as well is
  production code. Only `#[cfg(test)]` in exactly this form marks test
  code; `#[cfg(all(test, unix))]` and other forms do not.
- A file fails the check when it is not a regular file of UTF-8 text, when
  it does not parse, when the identifier `include`, raw or not, appears in
  it at any depth of its tokens, or when it is no root and no `mod`
  declaration reaches it. Every way to call `include!`, through a path, an
  import that renames it or a macro that is given its name, writes that
  identifier, so no other use of the name is allowed either; `include_str!`
  and `include_bytes!` do not count. A `mod` declaration that names no
  tracked file, or both `x.rs` and `x/mod.rs`, fails as well.
- The production functions are the functions with a body in production
  files, outside items marked `#[cfg(test)]` and outside function bodies,
  including those in the initializers of constants and statics. Functions
  that a macro generates cannot be seen before expansion, so a production
  `macro_rules!` macro whose body holds the keyword `fn` fails the check.
  The key of a function is
  `<path>#[<inline module>::]...[<Owner>::]<name>`: the owner of a method is
  the last path segment of the self type of its implementation, under `&`,
  `*` and parentheses, or the name of its trait for a default method. When
  methods of trait implementations in one file share a key, the second
  takes `#2`, the third `#3` and so on, in source order; any other repeated
  key fails the check, and so does a method whose self type has no path,
  such as a tuple.
- The methods that a `#[derive(..)]` of a production type defines, `clone`,
  `fmt`, `eq`, `assert_fields_are_eq`, `partial_cmp`, `cmp`, `hash` and
  `default`, are recorded with the same keys for the `derived` list of a
  target. They have no source text, and the check does not count them.

`verification/open.json` is generated from the `Open obligations` tables of
the `contract.md` of the components below `docs/domains/`, whose columns the
[component documents](conventions/documentation.md#component-documents) fix.
Each entry has the `item`: a function key; the path of a file or directory
below `kernel/`, which covers every function in it; or the path of a file,
`#` and a label, such as `kernel/arch/src/el0.S#entry-mask`, which covers no
other function; the `kind`; the `verified_state`, one of `reads`, `writes`,
`reads and writes` and `neither`, or `null` when the row does not say; the
`carrier`, a neutral description of the planned target and obligation that
close the entry or of the condition that lifts it; the `stage`, the release
by which it is to be closed or lifted; and the `contract`. The entries are
sorted by item. `cargo xtask formal check --write` writes the file first,
unless a table is malformed, and the check compares the committed file byte
for byte with what the contracts give.

`cargo xtask formal check` reports every problem and exits with 1 when
there is any:

- a problem of the inventory;
- a production function that is in no `proves` or `unclosed` list, is not
  the item of an entry of `open.json` and is not inside one whose item is a
  path;
- a malformed table, a row whose cells are more or fewer than those of the
  header, an item that two rows list, an entry whose stage is later than
  `0.2`, compared as numbers, so that `0.10` is later, and an `unsafe`
  entry that does not say whether it reads or writes verified state. The
  latest stage is the release after the one in work, and it rises by one
  release when work on the next release begins;
- a committed `open.json` that differs from what the contracts give;
- a broken rule of the registry ([proof targets](#proof-targets)), such as
  a key of a target that is no production function of the inventory;
- a list of survivors that does not parse, is not that of a registered
  target at its path, or has a survivor without a class or a reason
  ([source mutants and survivors](#source-mutants-and-survivors));
- a `statements.json` that is not tracked or does not parse, a hand-written
  module that is not a UTF-8 regular file, and one without a planned
  statement that reaches the module of one through its imports
  ([base round](#base-round));
- what the gate does not support yet: an `exclude` cut point, a model in
  `verification/models.json` and, in either layout, a target with `models`,
  planned or formal. The last refusal is temporary: the installation does
  not check that a reviewed file holds only the declarations of its template
  ([proof targets](#proof-targets)). The change that registers the first
  such target removes the refusal and settles how the gate checks the files
  against the templates. The `models` of a qualification case are read from
  `cases.json` and are not refused.

Its last line counts the files, functions, derived methods and open
obligations of the inventory and, after them, names the function of each
survivor of class `no-theorem`, which no theorem covers yet, and, for each
target with a list of survivors, the functions of `proves` that the list did
not try or that it does not record them. The lines before it name, for each
formal target with functions in `unclosed`, those that the target
translates and those that a cut point of `opaque` leaves without a body,
with the functions of a cut point that names a trait or an implementation,
`{impl ..}`, among the translated: the target has no theorem about them,
though another may. The formal
step of `cargo xtask check` runs it in the production layout first, in
every job of CI that runs that step; `--skip-formal` skips it with the rest of
the step. Run it alone to reproduce a failure.
The job `calibration run` of the workflow `formal calibration` runs it in
the layout of the calibration.
The removal of a target, a theorem or a proved function, and any widening
of the trusted base, are reviewed through the registry rules of the
[guard](#guard), and `cargo xtask formal impact --base REV` lists the
targets that a change affects. A function without a
proof is never trusted by a proof and appears in a target's `unclosed` list
when reached.

## Editing proofs

A run removes its work directory at its end, so a proof is edited after a
run with `--keep`, a whole run or the base run of a lane: in the stage of
the base round of the run,
`artifacts/formal/runs/<id>/work/base/stage/verification`, or in the
stage of a qualification case, with the Lean 4 extension: a stage holds
the generated modules and the links to the installation that a checkout
lacks, and a change is then copied back to the checkout. Builds there and
in a checkout are not evidence; only a run of the gate produces receipts.

## Limitations

- Nine formal targets are registered, those of the device-tree,
  page-tables, objects, context, budget-ledger, capabilities, ipc, waits and vm
  components; the rest of the kernel, its boot and board code, its assembly
  and its `unsafe` sites among it, is unverified and listed as open
  obligations. The theorems of seven of the ten roots of ipc, and the three
  of a transaction, hold if the
  [assumptions](domains/ipc-waits/ipc/proof.md#assumptions) that they take
  do, eight in all, on functions of the waits and scheduler components. Five
  are [premises](#premises) that the target `waits` proves of its own generated
  definitions: the gate checks that both targets state the same, and that the
  definitions are the same no theorem says. No theorem proves the three on the
  scheduler. The theorems of page-tables assume of a boot memory map what the
  fdt entries establish, and no check connects the two.
- Proofs cover only registered targets. Code outside them, including code
  ported from the legacy tree, is unverified until a target proves it.
- The check of the [premises](#premises) says that a registered premise and
  the statement of the other target are the same proposition, and no more.
  No check reads what a theorem assumes: the review of the statements must
  settle whether a theorem of the target assumes what should be a registered
  premise and is none, another proposition than the registered one, such as
  one with its name in another namespace, or a parameter of it for another
  value than the definition of the other target, and whether `function` is
  the function that the statement is about. The comparison of the terms does
  not show whether a parameter is explicit, nor attributes such as
  `@[reducible]`, none of which changes the proposition, nor compiled code,
  on which only a native decision would rest. It takes generated declarations
  of one name and type for one Rust item, and one name in two bodies for one
  declaration, which rests on the names that the check of the registration
  refuses ([proof targets](#proof-targets)). It refuses a faithful premise
  where the statement reaches a definition of the other target that its text
  does not name, such as an instance, a theorem of that target, a private
  constructor of a copy, a generated function whose name begins with `_` or a
  type that only one target cuts, where the statement declares a helper by
  `where`, whose name begins with that of the statement, and where a copy
  uses `panic!`, `unreachable!` or `assert!`, whose terms hold their line. It
  also refuses one that names two generated declarations whose names differ
  by the namespace of the target alone, which print as constants under those
  names, and one with a parameter that Lean writes in guillemets, such as
  `«0p»`, which the registered name does not have. A generated type prints by
  its own type alone where that is another name of a sort, as after
  `abbrev MySort := Type`, which only an edited generated file has. A build
  without a sandbox writes what the terms are read from, so a metaprogram
  could tamper with it, as with the outputs of a lane below; no second tool
  checks the printed lines. They do not show what Lean keeps beside a term in
  memory, such as the hash of a name, which `unsafe` code can forge: the
  comparator of the lane judges the proof on terms that it reads from an
  export.
- The check of the names of local items ([proof targets](#proof-targets))
  reads `translation.json`, which lists no constructors of enumerations, so
  it cannot see that the name of a constructor shadows one of the libraries:
  with a constructor `U32` of a local enumeration `S`, `U32` in a definition
  below `S` means `S.U32`.
- The proof of a statement and the terms of a premise that are compared come
  from two builds of one text, that of the lane, which `leanchecker` and the
  comparator judge, and that of the part of the target. Two things keep them
  alike. The [source rules](#source-rules) are the main one, with the limits
  that the next item gives.
  The other is the comparison of what the target prints in both places, which
  finds only a difference: code that ran in both builds alike could replace
  the `.olean` files of the generated modules, before a statement loads them,
  by ones of the same types and other bodies, and the terms show generated
  functions by their types alone. The terms may also fail to show such a
  change of bodies in one of the builds alone, and what the code of a
  hand-written module writes to the `.olean` file of its own module, from
  which they are printed. A run without `--shard` or with `--target`
  has no comparator, so it compares the terms of the stages of the targets
  alone; no such run is evidence.
- The [source rules](#source-rules) read the words of their lists, not what
  Lean makes of a file, so a file can run code that they do not see. A macro or
  a notation of a proof may read what follows in another way or build what the
  lists name out of parts. A command, tactic, attribute or parser of the
  libraries that is on no list may run what a file gives it, or read its text
  as no tokens. And Lean evaluates pure terms, as by `#guard`, which act as
  `IO` does, without its name, where a value of one type is taken for one of
  another. The lists have the two known ways to that in the libraries, not
  every one, and none sees a cast by a false equation. A theorem with an error
  or `sorry` gives such an equation to the rest of its file, and Lean goes on
  to the `#guard` below it: only the failed build tells, which code that runs
  in it could hide, and with `sorry` the build of a planned proof module does
  not fail. So no list of words keeps a file from running code, and the review
  of a hand-written file, above all of the terms of a `#guard`, must look for
  these.
- The gate checks that each theorem of an obligation exists in a proof module
  of the target with admitted axioms, and that it is registered once, but
  neither that the obligations list every theorem that they should nor that a
  theorem is in the obligation of the right root. The proof pages use two
  rules: the first root that reaches the generated definitions that the
  theorem names, for capabilities, ipc, waits and vm, and the first root whose
  proof uses the theorem, for the other targets. The counts on these pages
  rest on their review.
- Sequential refinement does not cover concurrency, weak memory, `unsafe`
  code, assembly, the compiler or the hardware.
- A proof says nothing about time, memory use or the compiled binary unless a
  registered obligation states it.
- The audit program runs in the Lean environment of the code that it
  audits, so a krepi module could in principle change what `#print axioms`
  or the program reports; `leanchecker` replays the declarations, and the
  comparator checks the axioms of a new export of the solution against
  the list that the audit admitted, so it rejects an axiom that the audit
  missed or that a proof module hid from it, within the limit below. The
  list itself comes from the audit's report, and a name added to it must
  pass the allowlist, or the unit is not run ([comparator](#comparator)).
- The comparator of a lane is not isolated from the base build of its
  lane. In CI it runs a copy of xtask that the base run cannot write and
  requires exactly one base record of its lane, commit, tree, image and
  run, which it reads again before it writes the receipt of the lane, but
  the stage's build outputs and the copied sources that its challenges
  import are written by the base build of the lane, which has no sandbox,
  so a metaprogram of a proof module could tamper with them. The
  [guard](#guard), the review of the specifications and the replay with
  `leanchecker` remain; isolating the comparator further is future work.
- The gate runs the workflows and the xtask of the head that it judges,
  and the rules of `main` require no approving review: a pull request that
  changes the gate or its workflows is judged by its own version, and only
  review catches a change that weakens them. An administrator of the
  repository can also change the rules themselves ([CI job](#ci-job)).
