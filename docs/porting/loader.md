---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/loader/segments.rs
  - src/loader/plan.rs
  - src/loader/tests.rs
destination:
  - kernel/src/loader.rs
  - kernel/src/loader
treatment: redesigned
features:
  - krepi.kernel.dispatch
---

# Porting record: kernel/src/loader.rs

## Summary

The module `loader` of the provable core `krepi-kernel` checks each request to
load an image: a segment, the commit of an image, and the limits of loading at
boot. It is written from the
[dispatch contract](../domains/runtime-sdk/dispatch/contract.md#load-validation)
in the [provable Rust subset](../conventions/provable-subset.md). The prototype
gives it two things:

- **Checks.** `Segment::validate`, `validate` and `image_window` in the first
  path above and `Plan` in the second are the sources of the checks of a segment
  and of a commit. Their code is rewritten, not carried, so the treatment is
  redesigned: the order of the checks, the window and the limits differ, and the
  closures and iterators of the prototype have no form in the subset
  ([extractability](../domains/runtime-sdk/dispatch/contract.md#extractability)).
- **Tests.** The 9 tests of the third path are frozen as
  [vectors](../domains/runtime-sdk/dispatch/contract.md#legacy-test-vectors) of
  the contract.

The legacy area `src/loader` is classified as ported by
[porting](../conventions/porting.md#classification-of-the-legacy-areas), but
this part of it is redesigned, for the reasons above. The rest of the area, the
parser of ELF files, the thread-local storage and the start-up code, is not
carried over by this record.

The operation that calls the checks, `spawn_segment`, is in the module
`creation` ([porting record](creation.md)).

## Changes

- **One window.** The prototype chose one of two windows by the entry of the
  image, each with a fixed address for its private data and a stack of a fixed
  size. Here every child has one window from `0x4020000000`, and a segment may
  lie anywhere in it below the unmapped page under the stack.
- **Limits from the boot.** The prototype fixed at most 4 segments, 64 KiB of
  private data and a stack of 4 or 16 KiB in its code. Here these are fields of
  the capacity record, which the step `Limits`, new code, checks at boot.
- **Checked once.** The prototype checked each segment when it was staged and
  all of them again at the commit. Here a plan has private fields and takes only
  segments that have passed their checks, and a commit checks the entry, that
  there is a segment, and the private pages.
- **No format.** The error `Format` does not exist, since the kernel reads no
  field of an ELF file. `NotStaged` and `PrivatePages` are new, and so are the
  four errors of the limits.

## Tests carried over

`the_vectors_of_the_loader_give_their_expected_outputs` of
`kernel/src/loader/tests/results.rs` replays the 8,222 cases of the vectors in
`verification/vectors/runtime-sdk/dispatch.vectors`, with their expected
outputs:

| Vectors | Cases | What they cover |
| --- | ---: | --- |
| `loader-1` | 8,192 | A segment of an image with each length from 1 byte to two pages |
| `loader-2` to `loader-7` | 24 | Overflow, alignment, access, overlap, the entry, zero tails and the ends of the window |
| `loader-9` | 6 | The private pages of a commit, those of the stack among them, and entries outside the segment |

`loader-8` has no case: it chose between the two windows. The contract states
for each vector which parts of the test have no case, such as the headers of the
ELF file.

## Behaviour changes

The tests named here are in `kernel/src/loader/tests.rs`, and those of the order
in `kernel/src/loader/tests/order.rs`.

- **The range of the file.** The prototype admitted bytes anywhere in the boot
  bundle; here they lie in the pages of the image
  (`a_segment_reaches_the_end_of_the_last_page_of_its_image`).
- **The order of the checks.** The prototype checked the bytes of the file
  before the access and the window, and the number of segments before the
  overlap. Here the form of the arguments comes first, then the state, then the
  quota (`each_check_of_a_segment_gives_its_error_and_of_two_the_first` and
  `each_check_of_a_commit_gives_its_error_and_of_two_the_first`).
- **The place of private data.** An RW segment has no fixed address
  (`a_segment_lies_between_the_base_and_the_guard`).
- **More segments.** A plan holds up to 8 segments, or fewer by the limits
  (`the_quota_refuses_a_ninth_segment_and_a_page_too_many`).
- **The result of a commit.** A commit gives the private pages, those of the
  stack among them (`a_commit_gives_the_private_pages`).

## Hardware evidence to re-obtain

The bootstrap diagnostic of the prototype loaded the children of its root on
QEMU virt. Nothing of it is shown here yet: a child that is loaded and runs, on
QEMU virt and on the 8 GB Raspberry Pi 5, waits for the operations that begin
and commit a creation (planned).

## Not carried over

- The parser of ELF files, the thread-local storage, the start-up code and the
  catalogue of images in `src/loader`, with their 13 tests: they are code of
  EL0.
- The two profiles of windows and the tests of the parts that depend on them.
