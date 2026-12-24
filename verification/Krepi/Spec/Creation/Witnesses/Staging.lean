module

public import Krepi.Spec.Creation.Staging
public import Krepi.Spec.Creation.Witnesses.Create

/-!
# Creation: witnesses of the four staging operations

Theorems that witness, on concrete states, that each of `spawn_begin`,
`spawn_segment`, `spawn_grant` and `spawn_abort` succeeds, with the whole state
that it leaves, that it gives each error of its row of the error table, and which
of two errors decides when a call breaks two rules
(`docs/domains/objects-capabilities/creation/contract.md`, `Child processes`,
`Initial capabilities` and `Errors`). Every expected value is a literal worked
out from the contract, never computed by the specification; each is proved by
evaluation.

The boot bundle has 8 pages: its page 0, the image of the root in the pages 1
and 2, an image of 8292 bytes from byte 12288 on, the capacity record and the
service manifest, which are the entries 0, 1, 2 and 3 of its directory. The
window of an image has 16 pages, of which the stack takes the last, so that the
guard is the page at `0x402000E000`; an image has at most 3 segments and 4
private pages.

The states are those of the witnesses of the endpoints, with the staging record
of R. The slots 4 and 7 of the table of R are empty: the staged creation names
them, and so do the calls of `spawn_begin` that do not say otherwise.
-/

@[expose] public section

namespace Krepi.Spec.Creation.Witnesses

open Krepi.Spec.Loader (Segment)

/-! ## The states -/

/-- The entries of the directory of the boot bundle, and the limits of the loading part. -/
def DIRECTORY : List DirectoryEntry :=
  [⟨.rootSegment, 4096, 8192⟩, ⟨.image, 12288, 8292⟩, ⟨.capacityRecord, 24576, 92⟩,
    ⟨.serviceManifest, 28672, 100⟩]
@[inherit_doc DIRECTORY] def LIMITS : Loader.Limits := ⟨16, 3, 4, 1, 64, 8, 4⟩

/-- The state with the staging record `r` of R; the record of no other process slot holds
anything. -/
def world (c : Core) (r : Record) : State := ⟨c, [.empty, .empty, .empty, r], DIRECTORY, LIMITS⟩

/-- The three segments of the image in the order in which the witnesses stage them: a page for
reading alone, the page of the instructions, which lies before it, and two pages for writing, of
which the file has 100 bytes. -/
def SEGMENT_R : Segment := ⟨4096, 4096, 0x4020001000, 4096, 4⟩
@[inherit_doc SEGMENT_R] def SEGMENT_RX : Segment := ⟨0, 4096, 0x4020000000, 4096, 5⟩
@[inherit_doc SEGMENT_R] def SEGMENT_RW : Segment := ⟨8192, 100, 0x4020002000, 8192, 6⟩

/-- Four grants: two of one source, `0@1`, with different rights, the first into the last slot of
the table, and one of each of `2@1` and `3@1`. -/
def GRANTS : List Grant := [⟨65536, 5, 7⟩, ⟨65536, 1, 2⟩, ⟨65538, 31, 3⟩, ⟨65539, 2, 4⟩]

/-- What is staged: the slots 4 and 7, the masks 31 and 15 and the shares 0 child processes, 1
endpoint, 2 notifications, 100 committed pages and 8 private pages of loaded images; the image of
entry 1 with segments; and grants. -/
def held (segments : List Segment) (grants : List Grant) : Staged :=
  ⟨⟨4, 7, 31, 15, ⟨0, 1, 2, 100, 8⟩⟩, ⟨1, 12288, 8292, segments⟩, grants⟩

/-- The states without a staged creation, with one that has segments and grants, with one on
`parent` that has neither, and with one whose commit has a plan in flight. -/
def idle (c : Core) : State := world c .empty
@[inherit_doc idle] def begun (c : Core) (segments : List Segment) (grants : List Grant) : State :=
  world c ⟨some (held segments grants), none⟩
@[inherit_doc idle] def fresh : State := begun parent [] []
@[inherit_doc idle] def committing (c : Core) : State :=
  world c ⟨some (held [SEGMENT_RX] []), some ⟨⟨1, 1, 1⟩, 0x4020000000, 0, none⟩⟩

/-- `slots_and_masks`, `page_shares` and `object_shares` of the staged creation. -/
def SLOTS : UInt64 := 0x1FF_0007_0004
@[inherit_doc SLOTS] def PAGES : UInt64 := 0x8_0000_0064
@[inherit_doc SLOTS] def OBJECTS : UInt64 := 0x800_0020_0000

/-- The call of R, in the state `s`, of an operation gives the error `e`; an argument that a
witness does not name is one with which the call succeeds. -/
abbrev BeginRefused (e : Error) (s : State) (create : UInt64 := 65536) (slots : UInt64 := SLOTS)
    (pages : UInt64 := PAGES) (objects : UInt64 := OBJECTS) (image : UInt64 := 1) : Prop :=
  s.spawnBegin R create slots pages objects image false = .error e
@[inherit_doc BeginRefused] abbrev SegmentRefused (e : Error) (s : State)
    (offset fileBytes address memoryBytes flags : UInt64) : Prop :=
  s.spawnSegment R ⟨offset, fileBytes, address, memoryBytes, flags⟩ false = .error e
@[inherit_doc BeginRefused] abbrev GrantRefused (e : Error) (s : State)
    (source : UInt64 := 65536) (rights : UInt64 := 1) (slot : UInt64 := 6) : Prop :=
  s.spawnGrant R source rights slot false = .error e

/-! ## Success -/

/-- `spawn_begin` stages the nine fields of its packed registers, each with a value of its own,
and the plan of the image without a segment, with no grant and no cursor, and changes nothing
else; so it does without a fixed slot and with every share that R has left, 1 child process beside
the child itself, 2 endpoints, 2 notifications, 124 committed pages and 38 private pages. -/
theorem spawnBeginOk :
    (idle parent).spawnBegin R 65536 0x1FF_0007_0004 0x8_0000_0064 0x800_0020_0000 1 false =
        .ok (world parent
          ⟨some ⟨⟨4, 7, 31, 15, ⟨0, 1, 2, 100, 8⟩⟩, ⟨1, 12288, 8292, []⟩, []⟩, none⟩) ∧
      (idle parent).spawnBegin R 65536 0x7_0004 0x26_0000_007C 0x800_0040_0001 1 false =
        .ok (world parent
          ⟨some ⟨⟨4, 7, 0, 0, ⟨1, 2, 2, 124, 38⟩⟩, ⟨1, 12288, 8292, []⟩, []⟩, none⟩) := by
  decide +kernel

/-- `spawn_segment` puts each segment after those that the plan holds, in the order of the calls
and not of the addresses, and changes nothing else. The segment for writing has fewer bytes of the
file than of memory. -/
theorem spawnSegmentOk :
    (begun parent [] GRANTS).spawnSegment R SEGMENT_R false =
        .ok (begun parent [SEGMENT_R] GRANTS) ∧
      (begun parent [SEGMENT_R] GRANTS).spawnSegment R SEGMENT_RX false =
        .ok (begun parent [SEGMENT_R, SEGMENT_RX] GRANTS) ∧
      (begun parent [SEGMENT_R, SEGMENT_RX] GRANTS).spawnSegment R SEGMENT_RW false =
        .ok (begun parent [SEGMENT_R, SEGMENT_RX, SEGMENT_RW] GRANTS) := by decide +kernel

/-- `spawn_grant` puts the handle of the source, the rights and the slot after the grants that are
staged, up to 4, and changes nothing else. -/
theorem spawnGrantOk :
    (begun parent [SEGMENT_RX] []).spawnGrant R 65536 5 7 false =
        .ok (begun parent [SEGMENT_RX] [⟨65536, 5, 7⟩]) ∧
      (begun parent [SEGMENT_RX] [⟨65536, 5, 7⟩]).spawnGrant R 65536 1 2 false =
        .ok (begun parent [SEGMENT_RX] [⟨65536, 5, 7⟩, ⟨65536, 1, 2⟩]) ∧
      (begun parent [SEGMENT_RX] [⟨65536, 5, 7⟩, ⟨65536, 1, 2⟩]).spawnGrant R 65538 31 3 false =
        .ok (begun parent [SEGMENT_RX] [⟨65536, 5, 7⟩, ⟨65536, 1, 2⟩, ⟨65538, 31, 3⟩]) ∧
      (begun parent [SEGMENT_RX] (GRANTS.take 3)).spawnGrant R 65539 2 4 false =
        .ok (begun parent [SEGMENT_RX] GRANTS) := by decide +kernel

/-- `spawn_abort` empties the record, with its segments and its grants, and changes nothing else;
so it does when R no longer holds a capability with CREATE. -/
theorem spawnAbortOk :
    (begun parent [SEGMENT_RX, SEGMENT_RW] GRANTS).spawnAbort R false =
        .ok (world parent ⟨none, none⟩) ∧
      (begun (after [close 65536]) [SEGMENT_RX, SEGMENT_RW] GRANTS).spawnAbort R false =
        .ok (world (after [close 65536]) ⟨none, none⟩) := by decide +kernel

/-! ## The errors of `spawn_begin` -/

/-- A bit outside the fields: bit 42 and bit 63 of `slots_and_masks`, and bit 63 of
`object_shares`. -/
theorem spawnBeginReservedBits :
    BeginRefused .reservedBits (idle parent) (slots := 0x5FF_0007_0004) ∧
      BeginRefused .reservedBits (idle parent) (slots := 0x8000_01FF_0007_0004) ∧
      BeginRefused .reservedBits (idle parent) (objects := 0x8000_0800_0020_0000) := by
  decide +kernel

/-- The slot for the child is 8, and the slot for its thread. -/
theorem spawnBeginInvalidSlot :
    BeginRefused .invalidSlot (idle parent) (slots := 0x1FF_0007_0008) ∧
      BeginRefused .invalidSlot (idle parent) (slots := 0x1FF_0008_0004) := by decide +kernel

/-- Both slots are 4. -/
theorem spawnBeginSameSlot : BeginRefused .sameSlot (idle parent) (slots := 0x1FF_0004_0004) := by
  decide +kernel

/-- The mask of the thread is `0x10`, and `0x1F`. -/
theorem spawnBeginInvalidRights :
    BeginRefused .invalidRights (idle parent) (slots := 0x21F_0007_0004) ∧
      BeginRefused .invalidRights (idle parent) (slots := 0x3FF_0007_0004) := by decide +kernel

/-- `create` is a handle of a slot beyond the table, `8@1`; of a slot that has never been filled;
of an earlier generation of a slot that holds a capability to a process again; and of a capability
to a thread. -/
theorem spawnBeginHandles :
    BeginRefused .invalidHandle (idle parent) (create := 65544) ∧
      BeginRefused .noCapability (idle parent) (create := 65541) ∧
      BeginRefused .staleHandle (idle (refilled 65536 65536)) (create := 65541) ∧
      BeginRefused .wrongType (idle parent) (create := 65537) := by decide +kernel

/-- `create` names P, which has been reaped. -/
theorem spawnBeginStaleReference :
    BeginRefused .staleReference (idle (reaped [])) (create := 65538) := by decide +kernel

/-- The index of the image is the number of the entries, 4, and $2^{64} - 1$; and it names each
entry of another kind. -/
theorem spawnBeginNoImage :
    BeginRefused .noImage (idle parent) (image := 4) ∧
      BeginRefused .noImage (idle parent) (image := 18446744073709551615) ∧
      BeginRefused .noImage (idle parent) (image := 0) ∧
      BeginRefused .noImage (idle parent) (image := 2) ∧
      BeginRefused .noImage (idle parent) (image := 3) := by decide +kernel

/-- `create` has every right but CREATE. -/
theorem spawnBeginPermissionDenied :
    BeginRefused .permissionDenied (idle (after [derive 65536 15 5])) (create := 65541) := by
  decide +kernel

/-- `create` is the target of a pending revocation, or a capability of its subtree; and the source
of a pending move. -/
theorem spawnBeginPending :
    BeginRefused .revocationPending (idle (revoking 65536 31)) ∧
      BeginRefused .revocationPending (idle (revoking 65536 31)) (create := 65541) ∧
      BeginRefused .transferPending (idle (moving 65536)) (create := 65541) := by decide +kernel

/-- `create` has CREATE and names the child P. -/
theorem spawnBeginNotOwnProcess :
    BeginRefused .notOwnProcess (idle parent) (create := 65538) := by decide +kernel

/-- R has a staged creation, and one whose commit has a plan in flight. -/
theorem spawnBeginStaged :
    BeginRefused .staged fresh ∧ BeginRefused .staged (committing parent) := by decide +kernel

/-- The slot for the child holds a capability, and the slot for its thread; and each of them has
retired. -/
theorem spawnBeginTargetSlots :
    BeginRefused .slotOccupied (idle parent) (slots := 0x1FF_0007_0002) ∧
      BeginRefused .slotOccupied (idle parent) (slots := 0x1FF_0003_0004) ∧
      BeginRefused .slotGenerationExhausted (idle (retiredSlot parent)) (slots := 0x1FF_0007_0006) ∧
      BeginRefused .slotGenerationExhausted (idle (retiredSlot parent))
        (slots := 0x1FF_0006_0004) := by decide +kernel

/-- One share beyond what R has left, the others within it: 2 child processes, which with the
child itself are one more than R has left; 3 endpoints; 3 notifications; 125 committed pages; and
39 private pages of loaded images. -/
theorem spawnBeginQuotaExceeded :
    BeginRefused .quotaExceeded (idle parent) (objects := 0x800_0020_0002) ∧
      BeginRefused .quotaExceeded (idle parent) (objects := 0x800_0060_0000) ∧
      BeginRefused .quotaExceeded (idle parent) (objects := 0xC00_0020_0000) ∧
      BeginRefused .quotaExceeded (idle parent) (pages := 0x8_0000_007D) ∧
      BeginRefused .quotaExceeded (idle parent) (pages := 0x27_0000_0064) := by decide +kernel

/-! ## The errors of `spawn_segment` -/

/-- No byte of memory; more bytes of the file than of memory; fewer, in a segment for reading and
in one of instructions; a segment that starts one page below the window, and one that ends one
page into the guard. -/
theorem spawnSegmentBounds :
    SegmentRefused .bounds fresh 0 0 0x4020000000 0 6 ∧
      SegmentRefused .bounds fresh 0 4097 0x4020000000 4096 6 ∧
      SegmentRefused .bounds fresh 0 4095 0x4020000000 4096 4 ∧
      SegmentRefused .bounds fresh 0 4095 0x4020000000 4096 5 ∧
      SegmentRefused .bounds fresh 0 4096 0x401FFFF000 4096 5 ∧
      SegmentRefused .bounds fresh 0 8192 0x402000D000 8192 5 := by decide +kernel

/-- The address, the offset and the bytes of memory are each no multiple of 4096. -/
theorem spawnSegmentAlignment :
    SegmentRefused .alignment fresh 0 4096 0x4020000004 4096 5 ∧
      SegmentRefused .alignment fresh 4 4096 0x4020000000 4096 5 ∧
      SegmentRefused .alignment fresh 0 4096 0x4020000000 4100 6 := by decide +kernel

/-- The end of the memory, and that of the bytes of the file, is $2^{64}$. -/
theorem spawnSegmentOverflow :
    SegmentRefused .overflow fresh 0 4096 0xFFFF_FFFF_FFFF_F000 4096 5 ∧
      SegmentRefused .overflow fresh 0xFFFF_FFFF_FFFF_F000 4096 0x4020000000 4096 5 := by
  decide +kernel

/-- The flags 0, 2, 3 and 7. -/
theorem spawnSegmentPermissions :
    SegmentRefused .permissions fresh 0 4096 0x4020000000 4096 0 ∧
      SegmentRefused .permissions fresh 0 4096 0x4020000000 4096 2 ∧
      SegmentRefused .permissions fresh 0 4096 0x4020000000 4096 3 ∧
      SegmentRefused .permissions fresh 0 4096 0x4020000000 4096 7 := by decide +kernel

/-- R has no staged creation, and one whose commit has a plan in flight. -/
theorem spawnSegmentNotStaged :
    SegmentRefused .notStaged (idle parent) 0 4096 0x4020000000 4096 5 ∧
      SegmentRefused .notStaged (committing parent) 4096 4096 0x4020001000 4096 4 := by
  decide +kernel

/-- The image has 8292 bytes, in 3 pages: a segment whose bytes end one byte, and one page, beyond
them. -/
theorem spawnSegmentTruncated :
    SegmentRefused .truncated fresh 8192 4097 0x4020002000 8192 6 ∧
      SegmentRefused .truncated fresh 8192 8192 0x4020001000 8192 4 := by decide +kernel

/-- The first page of the segment is the last page of a staged one, and its last page the first
page of a staged one. -/
theorem spawnSegmentOverlap :
    SegmentRefused .overlap (begun parent [SEGMENT_RX, SEGMENT_RW] []) 0 8192 0x4020003000 8192 5 ∧
      SegmentRefused .overlap (begun parent [SEGMENT_RX, SEGMENT_RW] [])
        0 8192 0x4020001000 8192 5 := by decide +kernel

/-- Three segments are staged, as many as an image has at most. -/
theorem spawnSegmentCapacity :
    SegmentRefused .segmentsFull (begun parent [SEGMENT_R, SEGMENT_RX, SEGMENT_RW] [])
      0 4096 0x4020004000 4096 5 := by decide +kernel

/-- Two pages for writing are staged, and the segment has three more: one more than the private
pages of an image. -/
theorem spawnSegmentPrivatePages :
    SegmentRefused .privatePages (begun parent [SEGMENT_RX, SEGMENT_RW] [])
      8192 100 0x4020004000 12288 6 := by decide +kernel

/-! ## The errors of `spawn_grant` -/

/-- The rights 0, `0x20` and `0x100`. -/
theorem spawnGrantInvalidRights :
    GrantRefused .invalidRights fresh (rights := 0) ∧
      GrantRefused .invalidRights fresh (rights := 0x20) ∧
      GrantRefused .invalidRights fresh (rights := 0x100) := by decide +kernel

/-- The slots 8 and $2^{16}$. -/
theorem spawnGrantInvalidSlot :
    GrantRefused .invalidSlot fresh (slot := 8) ∧
      GrantRefused .invalidSlot fresh (slot := 65536) := by decide +kernel

/-- `source` is a handle of a slot beyond the table, `8@1`; of a slot that has never been filled;
and of an earlier generation of a slot that holds a capability again. -/
theorem spawnGrantHandles :
    GrantRefused .invalidHandle fresh (source := 65544) ∧
      GrantRefused .noCapability fresh (source := 65541) ∧
      GrantRefused .staleHandle (begun (refilled 65536 65536) [] []) (source := 65541) := by
  decide +kernel

/-- `parent` when R has created an endpoint into slot 5, after transitions of the capabilities
component and the release of the endpoint, which its last lifetime would make. -/
def releasedEndpoint (as : List Capabilities.Action) : Core :=
  run (endpoints parent [5])
    (as ++ [.kernel (.releaseObject ⟨3, 0, 1⟩ .endpoint .ordinary none false)])

/-- `source` names an endpoint that has been released. -/
theorem spawnGrantStaleReference :
    GrantRefused .staleReference (begun (releasedEndpoint []) [] []) (source := 65541) := by
  decide +kernel

/-- `source` has every right but GRANT; and it has GRANT and not CREATE, which the grant names. -/
theorem spawnGrantPermissionDenied :
    GrantRefused .permissionDenied (begun (after [derive 65536 27 5]) [] []) (source := 65541) ∧
      GrantRefused .permissionDenied (begun (after [derive 65536 15 5]) [] []) (source := 65541)
        (rights := 17) := by decide +kernel

/-- `source` is the target of a pending revocation, or a capability of its subtree; and the source
of a pending move. -/
theorem spawnGrantPending :
    GrantRefused .revocationPending (begun (revoking 65536 31) [] []) ∧
      GrantRefused .revocationPending (begun (revoking 65536 31) [] []) (source := 65541) ∧
      GrantRefused .transferPending (begun (moving 65536) [] []) (source := 65541) := by
  decide +kernel

/-- R has no staged creation, and one whose commit has a plan in flight. -/
theorem spawnGrantNotStaged :
    GrantRefused .notStaged (idle parent) ∧ GrantRefused .notStaged (committing parent) := by
  decide +kernel

/-- The state in which R has staged a creation with both masks 0. -/
def withoutFixed : State :=
  world parent ⟨some ⟨⟨4, 7, 0, 0, ⟨0, 0, 0, 0, 8⟩⟩, ⟨1, 12288, 8292, []⟩, []⟩, none⟩

/-- The slot is that of a fixed capability, 0 and 1, also when both masks are 0; and it is the
slot of a staged grant. -/
theorem spawnGrantSlotTaken :
    GrantRefused .slotTaken fresh (slot := 0) ∧
      GrantRefused .slotTaken fresh (slot := 1) ∧
      GrantRefused .slotTaken withoutFixed (slot := 0) ∧
      GrantRefused .slotTaken withoutFixed (slot := 1) ∧
      GrantRefused .slotTaken (begun parent [] [⟨65536, 5, 6⟩]) := by decide +kernel

/-- Four grants are staged; the source and the slot of a fifth are good. -/
theorem spawnGrantGrantsFull : GrantRefused .grantsFull (begun parent [] GRANTS) := by
  decide +kernel

/-- `parent` when slot 5 of the table of R holds a capability whose path has 16 live references,
as many as a path has at most; no such chain is built here. -/
def deep : Core := editEntry parent 3 5 fun _ =>
  ⟨.usable, 1, 1, .process, 31, .clear, P, 0, .none, List.replicate 16 ⟨3, 1, 2, 1⟩, .none, .none,
    .none, .none⟩

/-- `source` has 16 live ancestors. -/
theorem spawnGrantDepthExceeded :
    GrantRefused .depthExceeded (begun deep [] []) (source := 65541) := by decide +kernel

/-! ## The error of `spawn_abort` -/

/-- R has no staged creation, and one whose commit has a plan in flight. -/
theorem spawnAbortNotStaged :
    (idle parent).spawnAbort R false = .error .notStaged ∧
      (committing parent).spawnAbort R false = .error .notStaged := by decide +kernel

/-! ## The order of the errors

Each part of the three theorems is a call that breaks the two rules that are named,
with the error that decides; each is proved on its own. -/

/-- **The order of `spawn_begin`.** In turn, the error that decides and the other: `ReservedBits`,
`InvalidSlot`, `SameSlot`, `InvalidRights` and `InvalidHandle`, each with the next;
`NoCapability`, `StaleHandle`, `WrongType`, `StaleReference` and `NoImage`, each with the next;
`NoImage` and `PermissionDenied`, with an index beyond the directory and with an entry of another
kind; `PermissionDenied`, `RevocationPending`, `NotOwnProcess`, `Staged`, `SlotOccupied` and
`QuotaExceeded`, each with the next, the slot that is occupied being that for the child and then
that for its thread; `RevocationPending`, `TransferPending` and `NotOwnProcess`, each with the
next; `SlotOccupied` of the slot for the child and `GenerationExhausted` of that for its thread,
and the reverse; and `GenerationExhausted` and `QuotaExceeded`. -/
theorem spawnBeginOrder :
    BeginRefused .reservedBits (idle parent) (slots := 0x5FF_0007_0008) ∧
      BeginRefused .invalidSlot (idle parent) (slots := 0x1FF_0008_0008) ∧
      BeginRefused .sameSlot (idle parent) (slots := 0x3FF_0004_0004) ∧
      BeginRefused .invalidRights (idle parent) (create := 65544) (slots := 0x21F_0007_0004) ∧
      BeginRefused .noCapability (idle (shut 65536)) (create := 65541) ∧
      BeginRefused .staleHandle (idle (refilled 65536 65537)) (create := 65541) ∧
      BeginRefused .wrongType (idle (reaped [])) (create := 65539) ∧
      BeginRefused .staleReference (idle (reaped [])) (create := 65538) (image := 4) ∧
      BeginRefused .noImage (idle (after [derive 65536 15 5])) (create := 65541) (image := 4) ∧
      BeginRefused .noImage (idle (after [derive 65536 15 5])) (create := 65541) (image := 0) ∧
      BeginRefused .permissionDenied (idle (revoking 65536 15)) (create := 65541) ∧
      BeginRefused .revocationPending (idle (revoking 65538 31)) (create := 65541) ∧
      BeginRefused .notOwnProcess fresh (create := 65538) ∧
      BeginRefused .staged fresh (slots := 0x1FF_0007_0002) ∧
      BeginRefused .slotOccupied (idle parent) (slots := 0x1FF_0003_0004)
        (objects := 0x800_0020_0002) ∧
      BeginRefused .revocationPending (idle (after [copy 65536 5, MOVE, revoke 65536]))
        (create := 65541) ∧
      BeginRefused .transferPending (idle (moving 65538)) (create := 65541) ∧
      BeginRefused .slotOccupied (idle (retiredSlot parent)) (slots := 0x1FF_0006_0002) ∧
      BeginRefused .slotGenerationExhausted (idle (retiredSlot parent)) (slots := 0x1FF_0002_0006) ∧
      BeginRefused .slotGenerationExhausted (idle (retiredSlot parent)) (slots := 0x1FF_0006_0004)
        (objects := 0x800_0020_0002) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- **The order of `spawn_segment`.** `Bounds` and `NotStaged`, for a segment without a byte and
for one that ends in the guard; and with 3 segments staged, `Overlap` and `Capacity`, and
`Truncated` and `Capacity`. The order of the checks of the loading component among themselves is
witnessed there. -/
theorem spawnSegmentOrder :
    SegmentRefused .bounds (idle parent) 0 0 0x4020000000 0 6 ∧
      SegmentRefused .bounds (idle parent) 0 8192 0x402000D000 8192 5 ∧
      SegmentRefused .overlap (begun parent [SEGMENT_R, SEGMENT_RX, SEGMENT_RW] [])
        0 4096 0x4020001000 4096 5 ∧
      SegmentRefused .truncated (begun parent [SEGMENT_R, SEGMENT_RX, SEGMENT_RW] [])
        8192 8192 0x4020004000 8192 5 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- **The order of `spawn_grant`.** In turn, the error that decides and the other: `InvalidRights`
and `InvalidSlot`, for the rights `0x20` and 0; `InvalidSlot` and `InvalidHandle`; `NoCapability`,
`StaleHandle`, `StaleReference`, `PermissionDenied`, `RevocationPending`, `NotStaged` and
`SlotTaken`, each with the next; `SlotTaken` and `GrantsFull`, for the slot of a staged grant and
for slot 1; `GrantsFull` and `DepthExceeded`; and `RevocationPending`, `TransferPending` and
`NotStaged`, each with the next. -/
theorem spawnGrantOrder :
    GrantRefused .invalidRights fresh (rights := 0x20) (slot := 8) ∧
      GrantRefused .invalidRights fresh (rights := 0) (slot := 8) ∧
      GrantRefused .invalidSlot fresh (source := 65544) (slot := 8) ∧
      GrantRefused .noCapability (begun (shut 65536) [] []) (source := 65541) ∧
      GrantRefused .staleHandle
        (begun (releasedEndpoint [copy 65536 6, close 65542, copy 65541 6]) [] [])
        (source := 65542) (slot := 4) ∧
      GrantRefused .staleReference (begun (releasedEndpoint [derive 65541 3 6]) [] [])
        (source := 65542) (slot := 4) ∧
      GrantRefused .permissionDenied (begun (revoking 65536 15) [] []) (source := 65541)
        (rights := 16) ∧
      GrantRefused .revocationPending (idle (revoking 65536 31)) (source := 65541) ∧
      GrantRefused .notStaged (idle parent) (slot := 0) ∧
      GrantRefused .slotTaken (begun parent [] GRANTS) (slot := 3) ∧
      GrantRefused .slotTaken (begun parent [] GRANTS) (slot := 1) ∧
      GrantRefused .grantsFull (begun deep [] GRANTS) (source := 65541) ∧
      GrantRefused .revocationPending (begun (after [copy 65536 5, MOVE, revoke 65536]) [] [])
        (source := 65541) ∧
      GrantRefused .transferPending (idle (moving 65536)) (source := 65541) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## The masks in short tables -/

/-- The state `c` with tables of `n` slots, whose quota records keep their limits; the boot of the
root refuses fewer than 2 slots, and with 2 the root itself fills both. -/
def short (c : Core) (n : Nat) : Core :=
  { c with
    caps.kernel.table.caps.record.capabilitySlots := UInt32.ofNat n
    caps.tables := c.caps.tables.map (·.take n) }

/-- **No mask decides in a short table.** With no fixed slot, with that of the process alone, with
that of the thread alone and with both: in a table of 1 slot the two slots for the child are the
same, or one of them is not below 1; in a table of 2 slots R itself fills both. No call reaches
the check of a fixed slot. -/
theorem masksInShortTables :
    ∀ masks ∈ ([0, 0x1F_0000_0000, 0x1E0_0000_0000, 0x1FF_0000_0000] : List UInt64),
      BeginRefused .sameSlot (idle (short parent 1)) (slots := masks) ∧
        BeginRefused .invalidSlot (idle (short parent 1)) (slots := masks + 0x1_0000) ∧
        BeginRefused .invalidSlot (idle (short parent 1)) (slots := masks + 1) ∧
        BeginRefused .slotOccupied (idle (short parent 2)) (slots := masks + 0x1_0000) ∧
        BeginRefused .slotOccupied (idle (short parent 2)) (slots := masks + 1) := by decide +kernel

end Krepi.Spec.Creation.Witnesses
