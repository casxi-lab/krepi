---
specifications:
  - Krepi.Spec.Creation.Basic
  - Krepi.Spec.Creation.FirstCaps
  - Krepi.Spec.Creation.Core
  - Krepi.Spec.Creation.Checks
  - Krepi.Spec.Creation.Create
  - Krepi.Spec.Creation.Staging
  - Krepi.Spec.Creation.Plans
  - Krepi.Spec.Creation.Commit
  - Krepi.Spec.Creation.Boot
  - Krepi.Spec.Creation.Tokens
  - Krepi.Spec.Creation.Witnesses.Fixture
  - Krepi.Spec.Creation.Witnesses.Create
  - Krepi.Spec.Creation.Witnesses.Staging
  - Krepi.Spec.Creation.Witnesses.Commit
  - Krepi.Spec.Creation.Witnesses.Boot
---

# Creation specification

The Lean specification of the `creation` component, written from its
[requirements](requirements.md) and [contract](contract.md) and never from
an implementation.

## Design decisions

### Vector notation

The vector file holds the cases of
[legacy test vectors](contract.md#legacy-test-vectors) and those of `as-12`,
`as-16` and `cx-12` of the
[vectors of other pages](contract.md#vectors-of-other-pages): one line for
each step of a test and each value that its row asserts, with the output
that it asserts, in the order of the test. An input holds the whole test up
to the case, fields separated by single spaces:

| Field | Meaning |
| --- | --- |
| `fixture=` | A fixture of the builder, below |
| `do=` | The earlier steps of the test and what the test itself writes, `-` for none, joined by `;`, run in order, their outputs dropped; the reads of a test, which change nothing, are not among them |
| `call=` | The step of the case |

| Fixture | State |
| --- | --- |
| `child` | The fixture of the contract, after the boot of the root R and the creation of its child P with the thread S |
| `start` | The state before the boot, of the same capacity record |

The entries make the fixture; what the contract leaves to this notation is
fixed here. The number of the first pool is 1. The ledger has the epoch
1000, a period of 100 microseconds at 1,000,000 Hz, the caps 20, 50 and 20
of control, interactive and background and a margin of 10; every call is
made at the time 1000. The page pool has 32 free frames before the boot, and
`root_vm_pages` is 128. The window of an image has 512 pages, an image at
most 4 segments, 8 private pages and 1 page of stack, and the root at most
64 private pages; the boot bundle has 9 pages with 4 entries: the segments
of the root, 8192 bytes from byte 4096 on; the image of the children, entry
1, 16384 bytes from byte 12288 on; the capacity record; and the service
manifest. The root maps the page of the boot information at
`0x4000000000`, a page of instructions from the bundle at `0x4000001000`,
its entry, 3 pages for writing after it, 16 pages of stack below
`0x4000200000` and the bundle from there on. P is staged with these calls,
and committed at the entry `0x4020000000` with the class and the ceiling
interactive (`0x101`) and the amounts 0, 20 and 10:

| Call | Arguments |
| --- | --- |
| `spawn_begin` | `create` `0@1`; `slots_and_masks` `0x1ff00030002`, the slots 2 and 3 with the masks 31 and 15; `page_shares` `0x200000010`, 16 committed pages and 2 private pages of loaded images; `object_shares` 0, no child process, endpoint or notification; `image` 1 |
| `spawn_segment` | The page of the instructions: offset 0, 4096 bytes, address `0x4020000000`, 4096 bytes of memory, the flags 5 |
| `spawn_segment` | A page for writing: offset 4096, 100 bytes, address `0x4020001000`, 4096 bytes of memory, the flags 6 |

P thus takes 2 of the free frames, one for its page for writing and one for
its stack, which ends at `0x4020200000`.

A step is `<name>(<arguments>)`, the arguments joined by `,`. A reference is
one of the names R, P, S, E, the endpoint `3:0:1`, and N, the notification
`4:0:1`, or `<pool>:<slot>:<generation>`, with the pool numbers 1 to 4 of
the process, thread, endpoint and notification pools; a handle is
`<slot>@<generation>`; the rights of a kind are their names joined by `+`,
from the lowest bit on; a kind is `process`, `thread`, `endpoint` or
`notification`; and every other argument is a number, in decimal or in
hexadecimal after `0x`. Every entry is called by R with its thread:

| Step | Entry or composition |
| --- | --- |
| `create_endpoint(<handle>,<handle>,<slot>)`, `create_notification(<handle>,<slot>)` | `create_endpoint`, `create_notification` |
| `spawn_begin(<handle>,<slots_and_masks>,<page_shares>,<object_shares>,<image>)`, `spawn_segment(<offset>,<file_bytes>,<address>,<memory_bytes>,<flags>)` | `spawn_begin`, `spawn_segment` |
| `spawn_commit(<handle>,<entry>,<class_and_ceiling>,<control>,<interactive>,<background>)` | `spawn_commit`, and `acknowledge` until it gives the result |
| `boot_root()` | `boot_root` with the plan and the limits of the fixture, and `acknowledge` until it gives the result |
| `derive(<handle>,<rights>,<slot>)`, `close(<handle>)`, `lookup(<handle>,<kind>,<rights>)` | The entries of the capabilities component, `derive` without a badge |
| `call(R,<handle>)` | `ipc::call` with the words 0, no deadline and no transfer, `served` when the process of the bound thread is alive |
| `drain(<endpoint>)` | `ipc::drain_step` until it gives `drained` |
| `leave_alive(<process>)`, `set_generations(<kind>,<generation>)`, `set_free(<n>)` | What a test writes: that a process is not alive, the generation of every slot of one pool and the number of the free frames |

The reads of a test are `object(<kind>,<slot>)`, the state of a slot of the
object table; `endpoint(<slot>)`, `notification(<slot>)` and
`slot(R,<slot>)`; `count(<reference>)`; `usage(R,<item>)`, of `endpoints` or
`notifications`; `counts(<kind>)`, of a pool; `context(<thread>)`;
`unchanged()`, whether the whole state is that before the last of the
earlier steps; and `unchanged(<thread>)`, whether the slot of the thread is
as in the fixture.

The output of a step is `ok`, followed by its result, or `err=<error>`: a
handle for a creation and a derivation; the handles of the child and of its
thread for `spawn_commit`; and none for the others. `call` gives
`PeerClosed` when it ends at once with that outcome, and `drain`
`drained bound=<thread>`. The reads give `state=<state> generation=<n>`,
with `owner=<owner>` for an allocated slot;
`bound=<thread> queue=empty receiver=none`;
`word=<n> waiters=empty direct=empty`; `object=<reference> rights=<rights>`;
`count=<n>`; `usage=<n>`; `free=<n> allocated=<n> retired=<n>`;
`Context::new(<entry>,<sp>)`, for a context that is that of these arguments;
and `unchanged` or `changed`. An input that names an unknown fixture, step,
reference, handle, kind or right gives `malformed`.

The state of the specification holds the bound thread of an endpoint and no
other field of an endpoint or of a notification. The replay builds the state
of the IPC component from it by `init_endpoint`, for `endpoint`, `call` and
`drain`, and takes the word and the queues of a notification from the value
`cleared` of the [waits specification](../../ipc-waits/waits/specification.md),
the fields of a new notification whatever its slot held before, since no step
of the file signals or waits.

Three readings of the rows. The kill of P is a write of the test, with no
case. A refused step gives no state, so an `unchanged()` after it compares
the state that the caller keeps. And `cx-12` boots the root before it
creates the child, since no child exists before the boot.

### Vector disposition

Of the 21 vectors of [legacy test vectors](contract.md#legacy-test-vectors),
the vector file holds 14, in 139 cases, and names the 7 that have no case
with their reasons; it also holds the part of this page of 3 vectors of other
pages, in 16 cases, which the count of 21 leaves out: 155 cases in all.

| Disposition | Vectors | Reason |
| --- | --- | --- |
| Replayed, 11 | `endpoints-admission-1` to `-4`; `endpoints-lifetime-1`; `notifications-admission-1` to `-4` and `-6`; `notifications-lifetime-1` | Every case is a line |
| Replayed in part, 3 | `endpoints-admission-6`; `endpoints-lifetime-2`; `notifications-lifetime-2` | Of the first, 2 cases, `init_endpoint` with the thread of another table, are lines of the vector file of the IPC component, as `ipc-admission-7`. Of the two others, 7 and 8 cases need the reaping of P, which the specification of the [lifecycle](../lifecycle/contract.md#reaping) component is to state. These cases keep their numbers |
| No case, 7 | `endpoints-admission-5`; `endpoints-lifetime-3` and `-4`; `notifications-admission-5` and `-7`; `notifications-lifetime-3` and `-4` | No count of references and no recipient of a notification exists, and the notification of an interrupt belongs to the device-authority rules |
| Of other pages, 3 | `as-12`, 4 cases; `as-16`, 8 cases; `cx-12`, 4 cases | Their rules of a creation are on this page. `as-14` has no case, and the cases of `ipc-admission-7` are in the vector file of the IPC component |

The comments of the vector file name the source of each vector and its number
of cases. The replay module checks one case of each of the 17 vectors in a
guard, and in one more that a commit reaches the 31 items of its largest
[write set](contract.md#check-and-execute); the whole file is replayed
through the same `replay` by the driver of `cargo xtask formal vectors`. The
file has no `replay` key yet: it names the replay once the host tests write
their results
([host results](../../../formal-verification.md#host-results)).
