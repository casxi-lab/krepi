# Documentation

Every mechanism, service or runtime adaptation that krepi provides is
described by exactly one feature document. Feature documents are the entry
point for its interface, semantics, tested examples, design, implementation
and verification. The complete target scope of the system is described by the
domain documents below `docs/domains/`: one page per subject domain, and for
each component that has a component directory its requirements and its
contract, with its specification and proof path once specification work on
the component starts. Porting records below `docs/porting/` describe where
ported code came from; their form is in [porting](porting.md).

Architecture notes (`docs/architecture.md`), the
[security model](../security.md), the
[formal verification](../formal-verification.md) page, the
[formal upgrade](../formal-upgrade.md) manual, the board notes and these
conventions are neither feature documents nor domain documents. A board
note, `docs/boards/<board>.md`, such as that of the
[Raspberry Pi 5](../boards/pi5.md), records the board on which krepi
obtains its board results: its firmware, its boot configuration, the
supply, cooling and devices of the bench, the recovery of its bootloader,
the commands of the bench tool that switch it off and serve an earlier
image, the CPU identity and PCIe link read on it and the errata review of its
CPU. The formal upgrade manual is also an agent skill file: in place of
the metadata of a feature document, it starts with a block between two
`---` lines that holds the `name` and the one-line `description` of the
skill.

A feature document is written with the first change that provides the
feature; a domain page when the first work in its domain starts; a component
directory, with its `requirements.md` and `contract.md`, when the first work
on that component starts; and its `specification.md` and `proof.md` when
specification work on the component starts.

## Location and identity

A feature document lives at `docs/features/<area>/<feature>.md`. Its feature
ID is `krepi.<area>.<feature>`, written in lowercase with hyphens between
words, for example `krepi.kernel.endpoint-ipc`. The file path and the ID must
agree. An ID is never reused or renamed after it is published; when a feature
is split or merged, the old ID stays listed in the `aliases` field of its
successor.

| Area | Scope |
| --- | --- |
| `kernel` | EL1 mechanisms: objects and capabilities, memory and address spaces, interrupts, scheduling and budgets, IPC, notifications and waits, SMP |
| `platform` | Boot and firmware images, QEMU virt and Pi 5 board support, device trees, PCIe and RP1, device authority |
| `services` | The EL0 root, process creation, file, block, stream, UART and job services, storage, recovery |
| `runtime` | The application ABI and SDK, CRT and TLS, sysroots, Rust, C, C++ and Go standard-library adaptation |

New areas, for example for compatibility layers or language runtimes, are
added to this table with their first feature document.

## Metadata

A document starts with a metadata block between two `---` lines. Scalars use
`key: value`; lists use `key:` followed by lines of the form `  - value`. A
list field that does not apply holds the single scalar `none` where the table
allows it.

| Field | Required | Content |
| --- | --- | --- |
| `id` | yes | The feature ID |
| `title` | yes | Short English title |
| `status` | yes | `implemented`, `partial` or `planned` |
| `modules` | yes | Source files or directories that implement the feature, relative to the repository root |
| `operations` | no | ABI operation names the feature defines, as the operation inventory writes them; an operation is in one document only, that of the component whose contract states it, and in that of the dispatch when no component has one |
| `tests` | yes | Host test files that verify it, including unit-test files below `src/` |
| `suites` | yes | QEMU and board suites, or `none` |
| `theorems` | yes | Fully qualified Lean theorem names below `verification/Krepi/`, or `none` |
| `related` | no | Other feature IDs |
| `aliases` | no | Former feature IDs |

Planning identifiers and acceptance records are not part of the metadata, nor
of any other document in this repository (see
[planning references](#planning-references)).

## Sections

The body uses these level-two sections in this order. A section that does not
apply keeps its heading and states why.

1. `Summary`: what the feature does, which protection domain owns it and what
   it does not do.
2. `Interface`: ABI operations with their arguments, results and errors,
   service protocols, SDK functions, and command or fixture entry points.
3. `Semantics`: authority and ownership, admission and rejection, failure and
   recovery, bounds and limits, cancellation, and what is undefined.
4. `Examples`: numbered examples, each a level-three heading `### exN: title`.
   Every example has a test whose name starts with `exN_` in one of the listed
   test files. At least one example covers a rejected or degenerate input.
5. `Design`: the mechanisms chosen, the invariants they keep, their
   behaviour on several CPUs, and the alternatives they exclude.
6. `References`: hardware manuals, specifications and literature by author,
   title and year, or the URL of a normative document.
7. `Implementation`: responsibilities of the listed modules and key functions.
8. `Verification`: host tests, QEMU and board suites with the configuration
   each runs under, Lean theorems and their scope, trusted assumptions, and
   what remains unverified.
9. `Limitations`: explicit limits and unsupported cases.

Each suite that the Verification section relies on is listed under `suites`;
the section states what evidence it produces and what it does not establish.
A QEMU result is not a board result, and a host test is not a QEMU result.

## Reverse annotations

Lookup works in both directions:

- Every source file listed in `modules` contains a module-level documentation
  line `//! Feature: <id>`; a file serving several features lists one line per
  ID. A directory listed in `modules` carries the line in its `mod.rs`.
- Every source file below `src/` carries at least one such line, except crate
  roots and files that only declare submodules and re-export items.
- Every integration-test module is listed under `tests` by at least one
  feature document, and every suite under `suites`.
- Example tests use the `exN_` prefix of the document they illustrate.
- Every theorem listed in `theorems` names the ID of the feature document in
  its documentation comment.

## Domain documents

A subject domain is an area of the target scope of the system, such as memory
and address spaces or IPC and waits. A component is a part of the system that
features build on and that has its own contract, such as the object table or
the capability table. The domain documents describe the complete feature set
of every subject domain, whether krepi provides a feature or not, and state
for each component with a component directory its requirements, the rules its
code follows and, where it has them, the design of its Lean specification
and the proof path of its code. Feature documents remain the description of
what the system provides.

### Directory tree

```text
docs/domains/
  README.md                 the subject-domain index
  <domain>/
    README.md               the domain page
    <component>/
      requirements.md       from the first work on the component
      contract.md           from the first work on the component
      specification.md      from the start of its specification work
      proof.md              from the start of its specification work
```

- **Index.** `docs/domains/README.md` lists every domain with its scope,
  states the conventions that every domain shares and what lies outside every
  domain, and links each domain page once it exists.
- **Domains.** Each subject domain has one directory, named in lowercase with
  hyphens, as the index lists it; `cross-cutting` comes last.
- **Contents.** A domain directory holds its `README.md` and the directories of
  its components, nothing else. A component directory holds its
  `requirements.md` and `contract.md`, and from the start of specification
  work on the component also its `specification.md` and `proof.md`, nothing
  else.
- **Placement.** A component that several domains use lives below
  `cross-cutting/`; a component that serves one domain lives in the directory
  of that domain. A component directory takes the name of its contract.

### Domain pages

A domain page describes the complete feature set of its domain. Its level-two
sections are, in this order:

1. `Overview`: the scope of the domain, its theoretical and hardware limits,
   and the division of work with other domains and components, by link.
2. `Conventions`: the rules of this domain only, such as authority rules,
   error and result conventions, bounds, ordering and progress guarantees.
3. `Feature index`: a table with the columns Feature, Scope, Feature documents
   and Components. The first cell of each row holds one link to a sub-feature
   section and nothing else, and every sub-feature section is linked exactly
   once.
4. One section per sub-feature, in the order of the Feature index. Other pages
   and the coordination repository link these sections by anchor, so a title
   changes only together with every link to it.
5. `Dependencies`: a table with the columns Feature, Depends on and Reason.
6. `Exclusions`: what the domain leaves out, and where it belongs instead.
7. `References`: hardware manuals, specifications and literature.

A sub-feature section has seven parts, in this order:

| Part | Content |
| --- | --- |
| Description | Objects, operations, authority, state and its transitions, failure behaviour, and what the feature does not do |
| Design background | Mechanisms, the results from systems research and hardware manuals they rely on, and their limits |
| Consumers | The services, runtimes and applications that build on it, in this and other domains |
| Interface | Operations, results and errors, which failures are errors and which are states |
| Prerequisites | Links to sections of the page, other domain pages, components and feature documents |
| Engineering notes | Pitfalls, bounds and budgets, cancellation points and expected sizes; for per-CPU and shared state, a link to the `State fields` of the contract of the component, which alone classifies that state and states how it is protected |
| Verification | Independent evidence: invariants, required counterexamples, environments, and links to the specification and proof path of a component where one exists |

Each part starts a paragraph with its label in bold, as in **Consumers.**, and
is never a heading.

### Writing rules for domain pages

- **Normative present tense.** A domain page states what each feature does, as
  a rule, in the present tense. It avoids words that date the text, such as
  "currently", "already", "not yet", "today", "will" and "planned". What krepi
  provides shows only through the Feature documents column and the `status`
  of the linked documents.
- **Decided rules in place.** A decided rule is stated in the section it
  governs, without a reference to the decision.
- **Names.** A code span names only an item that exists or that a contract
  fixes. Any other item, including a name a plan proposes, is described by its
  role.
- **Independent evidence.** Verification relies on invariants, constructions
  and environments that are independent of the code under test, as
  [testing](testing.md#independent-evidence) requires.
- **Headings and lines.** Headings are ASCII, unique on the page and free of
  math, and lines wrap at about 80 columns.

### Component documents

Each kind of content has one home, and the other documents link it.

| Content | Home | Not repeated in |
| --- | --- | --- |
| Observable behaviour of a component: criteria, examples, entry points, evidence and deliberate limits | `requirements.md` | Feature documents |
| Rules that code and tests follow: terms, the entry-point table, extractability, rule sections, check and execute, work bounds, determinism, state fields, testing obligations, open obligations, legacy test vectors and current deviations | `contract.md` | Domain pages and the other component documents |
| Model, design rationale, and the correspondence of contract clauses and requirements to Lean | `specification.md` | The contract |
| Targets, obligations, premises, trusted items, mutants and what is not proved | `proof.md` | The Verification sections of feature documents |
| Gate mechanics, receipts, the trusted-boundary table and library models | [Formal verification](../formal-verification.md) | `proof.md`, which names the rows it relies on |
| The threat model, the rules for internal choices, the observable outputs and the register of permitted nondeterminism | [Security model](../security.md) | Contracts, which cite its entries, and domain pages |
| Interface, tested examples and status of a provided capability | Its feature document | Domain pages, which link it |
| Proposal records, decisions, task mapping | The coordination repository | Any document in this repository |

- **Requirements.** `requirements.md` starts with a metadata block whose only
  field, `features`, lists the IDs of the feature documents the requirements
  constrain. Its level-two sections are `Sources`, `Configurations`,
  `Requirements`, `Liveness, time and performance`, `Scope` and
  `Contract sections without a requirement`. Each requirement is a
  level-three heading that holds only its ID, followed by its title in bold,
  the observable behaviour and the criterion that decides it, and the fields
  Examples, Entry points, Contract, Specification, Proof path and Evidence.
  `Configurations` names the boards, CPU counts and image configurations a
  requirement holds for.
- **Contract.** `contract.md` has no metadata. Its introduction says what the
  page governs and links the other documents of the component that exist.
  `Terms` comes first.
  `Entry points` follows with a table of every entry point of the component,
  including the operations that it adds to the ABI inventory; the Entry
  points field of a requirement names rows of this table. `Extractability`
  states which of the component's code follows the
  [provable Rust subset](provable-subset.md) and lists the source paths of
  that code, one on each line of a fenced block whose info string is
  `paths`; the `subset` step of `cargo xtask check` reads these blocks, and
  only those of this section
  ([mechanical checks](provable-subset.md#mechanical-checks)). A block
  opens with a line of three or more backticks or tildes followed by
  `paths`, with white space allowed around it, and runs to the next line
  of three or more backticks or tildes and nothing else, with white space
  allowed around them, or to the end of the file. The step ignores white
  space at the end of each line, and at the start of fence and `## `
  heading lines; a line of a block keeps its leading white space. Each line
  of a block, taken as written otherwise, is the repository path of a
  tracked `.rs` file, or of a directory, which covers every tracked `.rs`
  file below it; a line that names no tracked `.rs` file, such as an empty
  line, one that starts with white space, a path that ends in `/`, one with
  a `..` component or a heading after a block that is not closed, fails
  the step. The change that adds or moves a module of the provable subset
  writes its paths in the same change; a contract written before its code
  has no such block. The rule sections of the component come next, among
  them four that every contract has:
  `Check and execute` states, for each operation, that its checks complete
  before its first write and which failures its write phase allows
  ([rule 1](provable-subset.md#1-check-then-execute)); `Work bounds` states
  the loop bound of every entry point and where long operations stop and
  resume, with their progress stored in the object
  ([rule 4](provable-subset.md#4-bounded-work-per-entry)); `Determinism`
  states how each internal choice is made, such as the choice of a slot, the
  order of wake-ups, the outcome of deadlines that expire together and the
  outcome of a deadline that coincides with an event, by a fixed rule or by
  the caller, and, for every choice that the specification leaves open,
  cites, by its registered label and with a link, the entry that allows it
  in the register of
  [permitted nondeterminism](../security.md#permitted-nondeterminism) of the
  security model; `State fields` holds the state
  field table of the [SMP design rules](smp.md#s5-state-field-tables). A
  section of testing obligations follows. `Open obligations` holds one
  table that lists, one row each, the obligations of the component's code
  that no target closes, such as entry points outside the targets,
  assembly, `unsafe` code, MMIO and each save, restore and clear rule of
  exception entry, exception return and context switch, whose row also
  names the test that covers it. `cargo xtask formal check` generates
  `verification/open.json` from these tables
  ([legacy inventory and admission](../formal-verification.md#legacy-inventory-and-admission)),
  so each table starts with five columns, which further columns, such as
  `Test`, may follow, and every row has the cells of the header, none of
  which holds `|`: `Obligation` starts with a code span that holds the
  key of a function, the path of a file or directory below `kernel/`,
  which covers every function in it, or the path of a file, `#` and a
  label, such as `kernel/arch/src/el0.S#entry-mask`, which gives each
  obligation of one file a row of its own and covers no other function:
  the label of a save, restore or clear rule in the contract, or the name
  of an assembly symbol or of a constant; `Kind` starts with a code span
  that holds `code`, `unsafe`, `assembly`, `mmio` or `register-state`;
  `Verified state` starts with `Reads and writes`, `Reads`, `Writes` or
  `Neither`, followed by a space or the end of the cell, or is empty or `-`
  when the row does not say, and the row of an `unsafe` site says
  ([rule 9](provable-subset.md#9-unsafe-sites)); `Carrier` names, in
  neutral words, the planned target and obligation that close the row, or
  the condition that lifts it; and `Stage` holds the release by which the
  row is to be closed or lifted, such as `0.2`. `Legacy test vectors` lists
  the frozen test vectors taken from the legacy tree, each file by its path
  at `prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e` with the number of
  vectors it holds, every vector with its expected output. Once the vectors
  are in a file of the repository, the section holds one fenced block whose
  info string is `vectors` and whose body is TOML: `vectors`, the path of
  the vector file, and `replay`, the Lean module that replays the vectors
  through the specification, which the block names once that module exists
  and the host tests write their results. `cargo xtask formal vectors`
  reads the block and fails on any other fenced block of the section
  ([test vectors](../formal-verification.md#test-vectors)).
  `Current deviations` follows while any deviation remains, and `References`
  when the page cites sources.
- **Specification.** `specification.md` starts with a metadata block whose only
  field, `specifications`, lists the Lean modules it describes, each
  registered under `specifications` in `verification/targets.json`. Its
  level-two sections are `Widths and quantifiers`; `Model`, with one
  subsection per section of the Lean module; `Design decisions`;
  `Contract correspondence`; `Requirement correspondence`, with one
  level-three section per requirement ID; and `Dependencies`.
- **Proof path.** `proof.md` starts with a metadata block of two lists:
  `targets`, the registered targets of the component, and `planned`, the
  kebab-case names of its targets that are not registered. Its level-two
  sections are `Targets`, `Trusted boundary`, `Unclosed dependencies`,
  `Mutants`, `Qualification` and `Not proved`. `Unclosed dependencies` refers
  to the `Open obligations` section of the contract for the obligations that
  the targets leave open instead of repeating them, and `Not proved` names
  the properties that no registered theorem states. A planned target uses
  the name it will carry in `verification/targets.json`.

### Requirement IDs

A requirement ID, such as `IPC-R03`, is a prefix of two to five uppercase
letters, `-R` and two digits. Each component has its own prefix, and its IDs
run from R01 in steps of one. An ID is never renumbered or reused: a withdrawn
requirement keeps its headings with **Withdrawn.** and the reason in place of
its text. Requirement IDs label requirements within their component; they are
not planning identifiers.

## Planning references

Plans and their records belong to the project's coordination records, kept
outside this repository:
milestone and task numbers, proposal IDs and versions, decision numbers,
capability and interface codes, codes of discovered requirements and open
decisions, the order in which work closes, and the mapping of tasks to
requirements and targets. No document or code comment in this repository uses
them, in prose or in code spans. The forms to avoid include `krepi/` followed
by a stage number and a slash and F, V or P with two digits; a task suffix of
`/T` and two digits; `system/` followed by M or V and two digits; and `CAP-`,
`IF-` or `ADR-` followed by digits. A release version, such as `0.1` or
`0.2`, is not among them: it is the `Stage` of a row of `Open obligations`
and of an entry of `verification/open.json`, the release by which that
obligation is to be closed or lifted. A document states the technical
content instead:

- an item that does not exist is named by the module or file its contract
  fixes and marked (planned);
- a proof that is to be written is named by its target and obligation names in
  `proof.md`;
- a limit that waits for other work states the condition that lifts it;
- a decision is stated as the rule it made, where the rule applies.

## Language and notation

Every document is written in English and contains no Han characters. Dated
work logs, decisions attributed to people and the history of how a design was
reached stay out of this repository. Mathematics, where a document needs it,
is written in LaTeX: `$...$` inline and `math` fenced blocks for display.
Register names, addresses, operation names, commands and file paths are code
spans.

## Tooling

`cargo xtask check` checks relative links and anchors in every tracked
Markdown file ([testing](testing.md#entry-points)).
It also refuses an operation that two feature documents list in `operations`, and
a feature document without readable metadata.
`cargo xtask docs check` (planned) is to validate metadata, referenced paths,
items, the names of the operations against the inventory, tests, suites and
examples, section order, the generated
index, the reverse annotations, the domain tree, planning references and Han
characters in every Markdown file at the root and below `docs/`, as part of
`cargo xtask check`. `cargo xtask docs index` (planned)
regenerates `docs/features/README.md`, and `cargo xtask docs find` (planned)
prints the documents that list or annotate a source path, item, test, suite
or theorem. Until these commands exist, review checks these rules but for the
repeated operation above.
