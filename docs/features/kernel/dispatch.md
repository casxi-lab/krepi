---
id: krepi.kernel.dispatch
title: System-call dispatch and load validation
status: partial
modules:
  - kernel/src/loader.rs
  - kernel/src/loader/commit.rs
  - kernel/src/loader/limits.rs
  - kernel/src/loader/segment.rs
  - kernel/src/creation/segments.rs
tests:
  - kernel/boards/pi5/src/object_wiring/tests.rs
  - kernel/boards/qemu-virt/src/object_table/tests.rs
  - kernel/boards/qemu-virt/src/root/tests.rs
  - kernel/src/creation/tests/spawn.rs
  - kernel/src/loader/tests.rs
  - kernel/src/loader/tests/model.rs
  - kernel/src/loader/tests/order.rs
  - kernel/src/loader/tests/results.rs
suites:
  - qemu-boot
theorems: none
related:
  - krepi.kernel.object-table
  - krepi.kernel.root
---

# System-call dispatch and load validation

## Summary

A process creates a child by naming an image of the boot bundle and the
segments at which the child is to map it. The kernel parses no ELF file, but it
checks every such request itself, whatever a loader at EL0 has checked. The part
of the feature that exists is this validation: the checks of one segment, of the
commit of an image and of the limits of loading, and the operation
`spawn_segment`, which adds a checked segment to the plan of its caller.

The dispatch of system calls, the other part, does not exist yet (planned): no
table takes an operation number to its operation, so no program reaches
`spawn_segment`, and in the kernel images nothing calls it. No operation begins
the creation of a child either (planned), so a call would find nothing staged
and every well-formed request would be refused with `NotStaged`. No image maps a
segment for a child, and the kernel creates none.

What runs in an image is the check of the limits of loading: the boot of QEMU
virt makes it once. The boot of the Raspberry Pi 5 does not make it yet
(planned).

The plan of an image and the limits are kernel state in EL1: the kernel root
holds the limits, and the staging record of each process its plan.

## Interface

The feature has no ABI operation yet. The module `loader` of the core crate
`krepi-kernel` has one entry, a row of the [entry
table](../../domains/runtime-sdk/dispatch/contract.md#entry-points):

- `validate(plan, step, limits)`: makes the checks of one step and gives what it
  accepts, or the error of the first check that fails. The step
  `Segment(segment)` gives the plan with the segment, `Commit(entry)` the number
  of private pages of the image, and `Limits(boot)` the limits.
- `Plan::new(image, offset, file_bytes)`: the plan of an image without a
  segment. It is `pub(crate)`, and only tests and the empty staging record call
  it.

`validate` is `pub`, with its value types `Plan`, `Segment`, `Step`, `Limits`,
`Boot`, `Accepted` and `Error`, since the boot wiring calls it. A `Segment`
holds the five arguments of the operation: the offset of its bytes in the image,
their number, the virtual address, the size in memory, and the flags, 4 for R, 5
for RX and 6 for RW.

The module `creation` has the operation, a row of the [creation
contract](../../domains/objects-capabilities/creation/contract.md#entry-points):

- `spawn_segment(root, buffers, caller, offset, file_bytes, address,
  memory_bytes, flags)`: adds the segment to the plan that the process `caller`
  has staged. It is `pub(crate)`, for the dispatch (planned).

An `Error` of the loading component reaches the caller of `spawn_segment` as it
is, in `CreationError::Loader`. On QEMU virt a refused limit stops the boot with
the text `loader: ` and the name of the error.

## Semantics

- **The image window.** A child maps its segments and its initial stack from
  `0x4020000000` up. The limits give the size of this window. The stack takes
  its highest pages, and the page below the stack stays unmapped.
- **A segment.** Its checks come in this order: it is not empty and has no more
  bytes in the image than in memory (`Bounds`); address, offset and size are
  multiples of 4 KiB (`Alignment`); its ends fit 64 bits (`Overflow`); it is R,
  RX or RW (`Permissions`); an R or RX segment has as many bytes in the image as
  in memory, and the segment lies below the unmapped page (`Bounds`); a creation
  is staged (`NotStaged`); its bytes lie in the pages of the image
  (`Truncated`); it shares no page with a segment of the plan (`Overlap`); the
  plan has room for it (`Capacity`); and the RW segments stay within the private
  pages of an image (`PrivatePages`). So no page of a plan is both writable and
  executable.
- **A commit.** The entry is a multiple of 4 (`Entry`); a creation is staged
  (`NotStaged`) and its plan holds a segment (`Capacity`); the entry lies in an
  RX segment (`Entry`); and the RW segments and the stack stay within the
  private pages (`PrivatePages`). Only tests make this step until the commit of
  a child exists (planned).
- **The limits.** They are the seven fields of the loading part of the capacity
  record. The step checks the length of the record, the range of each field and
  the place of the stack (`InvalidConfiguration`), the page tables that the
  window needs (`WindowTables`), the private pages of the root
  (`RootPrivatePages`), and the pages and entries of the boot bundle
  (`BundleLimits`).
- **When the boot checks them.** The boot of QEMU virt makes the step after the
  checks of the object part of the record and before it carves any storage. The
  default image and the images of the object table have no boot bundle and check
  the limits with 0 for the facts of a bundle; the images that run a process at
  EL0 check them with their bundle.
- **A refused call changes nothing.** `validate` writes nothing. `spawn_segment`
  writes the new plan after its write set has been written back, so a refused
  segment and a write set that fails both leave the plan as it was.
- **A creation in progress.** A process whose staging record holds the cursor of
  a creation has nothing staged for `spawn_segment`, which gives `NotStaged`.
- **Bounds.** A step of a segment or of a commit walks at most the eight
  segments of a plan, a fixed number of times. The step of the limits has no
  loop.

The default record of each board holds these values. They are provisional until
tests measure them (planned):

| Field | Default | Where the value comes from |
| --- | ---: | --- |
| `image_window_pages` | 512 | The limits of the [test vectors](../../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) |
| `image_segments` | 8 | The same limits; also the hard limit |
| `image_private_pages` | 64 | The same limits |
| `image_stack_pages` | 4 | The same limits; the larger stack of the prototype, 16 KiB |
| `root_private_pages` | 510 | The most that a plan of the root charges: 494 pages of segments and 16 of stack |
| `bundle_pages` | 256 | The 1 MiB of the prototype |
| `bundle_entries` | 64 | No source: it stands in for a measured value |

## Examples

The examples have the default window: 512 pages, a stack of 4 pages, 8 segments
and 64 private pages. The image has `0x1800` bytes, so its bytes lie in two
pages.

### ex1: Two segments join a plan

A page of instructions from the start of the image, RX at `0x4020000000`, and
then `0x800` bytes from offset `0x1000`, RW with one page of memory at
`0x4020001000`, are both accepted. After each call the plan holds the segment
after those before it, and no other field of the kernel state has changed.

### ex2: Refused segments leave the plan

With the plan of ex1, a segment of size 0 is refused with `Bounds`, one with the
offset 1 with `Alignment`, one with the flags 7, writable and executable, with
`Permissions`, one from the third page of the image with `Truncated`, the first
segment of ex1 again with `Overlap`, and an RW segment of 64 pages with
`PrivatePages`, since the plan has one private page already. With a limit of two
segments a third one is refused with `Capacity`. Each call leaves the plan as it
was. These are the rejected inputs of the feature.

### ex3: Nothing is staged

The first segment of ex1 is refused with `NotStaged` before the boot of the
root, while the staging record of the root holds the cursor of its boot, and
after the end of the boot, which empties the record.

## Design

- **Checked where the authority is.** The runtime of a creator parses the ELF
  file at EL0. The kernel sees five numbers for each segment and checks them
  again, so an error of a parser at EL0 cannot make a page writable and
  executable or map bytes of another entry of the bundle.
- **One segment at a time.** Each segment is checked against those accepted
  before it. The fields of a plan are private to its module, so every plan has
  passed these checks, and a commit checks only what needs the whole plan.
- **A fixed order of errors.** The form of the arguments comes first, then the
  state of the kernel, then the quota of the caller. A call that breaks two
  rules gets the error of the earlier one.
- **Limits in the kernel root.** A segment, a commit and the boot of the root
  need the same limits. The boot puts what the step accepted into
  `KernelRoot`, which keeps it as one value that no entry writes, so no
  operation can run with other limits than those that were checked, and the boot
  of the root takes the limit of its private pages from there.
- **Values, not constants.** The limits are data of the capacity record, and the
  loops are bounded by hard limits of the module. Another value of a record
  changes neither the code nor its bounds.
- **Several CPUs.** `validate` works on values and keeps no state. A staging
  record is per-process state under the token of the process slot, and the
  limits are read-only after boot.

## References

- TIS Committee, *Tool Interface Standard (TIS) Executable and Linking Format
  (ELF) Specification*, version 1.2, 1995: the flags of a program header, whose
  values the flags of a segment are.
- The [requirements](../../domains/runtime-sdk/dispatch/requirements.md) and the
  [contract](../../domains/runtime-sdk/dispatch/contract.md) of the dispatch
  component, and the
  [contract](../../domains/objects-capabilities/creation/contract.md) of the
  creation component.
- The [porting record](../../porting/loader.md) of the module `loader`.

## Implementation

- `kernel/src/loader.rs`: the constants of the image window and the hard limits,
  the value types, `Plan::new` and `validate`.
- `kernel/src/loader/segment.rs`, `commit.rs` and `limits.rs`: the checks of the
  three steps.
- `kernel/src/creation/segments.rs`: the body of `spawn_segment`, its check, its
  write set of one item and the new plan. The entry is in
  `kernel/src/creation.rs`, and the staging record in
  `kernel/src/creation/staging.rs` ([kernel root](root.md)).
- The boot wiring of the object table of QEMU virt,
  `kernel/boards/qemu-virt/src/object_table.rs`, reads the limits from the
  record, counts the facts of the boot and makes the step
  ([object table](object-table.md)).

## Verification

- **Host.** The tests of the module `loader` try each check at its edges, each
  pair of consecutive checks with a request that breaks both, and random plans
  against a model written from the contract, in which no page is writable and
  executable. They also replay the 8,222 lines of the [vector
  file](../../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) that
  belong to it. The tests of `spawn_segment` stage a plan themselves and compare
  the whole state of the kernel before and after a call. Tests of the board
  crates run the step on the default record of each board, and those of QEMU
  virt show that a refused limit stops the boot before any storage is carved.
- **Compile-time guards.** Two cases below `kernel/compile-fail/` must fail:
  `loader-plan-private-fields` builds a plan in another module, and
  `loader-plan-private-count` reads the number of its segments there.
- **QEMU.** An image of `cargo xtask qemu-boot` that builds the object table
  boots only when the step accepts the limits of its record. The transcript has
  no line for the step, and no image has a limit that it refuses.
- **Board.** None: the boot of the Raspberry Pi 5 does not make the step.
- **Proofs.** The statements of the
  [specification](../../domains/runtime-sdk/dispatch/specification.md) of the
  component are proved. That the code refines it is not: the target `loader` of
  `verification/targets.json` is planned, and so is `creation`, which has
  `spawn_segment` as a root.

## Limitations

- There is no dispatch of system calls (planned). No program reaches the
  feature, and `spawn_segment` has no caller.
- No operation begins, commits or aborts the creation of a child (planned), so
  outside tests nothing is ever staged.
- Only the boot of QEMU virt checks the limits of loading. That of the Raspberry
  Pi 5, which has no boot bundle yet, does not (planned); a host test checks the
  default record of that board.
- The default limits are provisional, and `bundle_entries` has no source.
- A boot bundle cannot bring limits of its own yet: an image stops on a bundle
  that holds a capacity record.
