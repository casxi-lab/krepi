module

public import Krepi.Spec.Creation.Create
public import Krepi.Spec.Loader.Validate

/-!
# Creation: the staging records

The state of the component with the staging record of each process, and the four
operations that change only the record of their caller, `spawn_begin`,
`spawn_segment`, `spawn_grant` and `spawn_abort`
(`docs/domains/objects-capabilities/creation/contract.md`, `Terms`, `Child
processes` and `Initial capabilities`).

A record holds what is staged and, beside it, the cursor of the commit or of
the boot of the root whose plans are in flight. `spawn_begin` stages a creation
and the last `acknowledge` empties the whole record; from the write-back of a
commit to its result the record keeps what was staged, whose slots, image and
segments the plans that follow and the result take. No cursor exists between two
transitions, so no call of a process meets one; the entries are total all the
same: while a record holds a cursor, `spawn_begin` finds a creation (`Staged`),
and the other operations of a child none (`NotStaged`).

The checks of a segment are those of the step `Segment` of `loader::validate`
(`Krepi.Spec.Loader.segmentStep`), which takes the plan of the record, or none
when the record gives none: so the form of a segment comes before `NotStaged`,
and the rules of its plan after it.

The directory of the boot bundle and the limits of the loading part are inputs,
read-only after the boot; an entry of the directory is here its kind and the
range of its bytes. The entries take the reference of their caller from the
dispatch and make no check of it. `armed` is whether a fault-injection point of
the write phase is armed in a test build: the call then fails exactly where it
would have succeeded, and changes nothing.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef)

/-! ## The errors of the loading component -/

/-- An error of the step `Segment` of `loader::validate` as `spawn_segment`
returns it. `Capacity` is that of a segment beyond the limit; the step gives none
of the last five. -/
def Error.ofSegment : Loader.Error → Error
  | .bounds => .bounds
  | .alignment => .alignment
  | .overflow => .overflow
  | .permissions => .permissions
  | .notStaged => .notStaged
  | .truncated => .truncated
  | .overlap => .overlap
  | .capacity => .segmentsFull
  | .privatePages => .privatePages
  | .entry | .invalidConfiguration | .windowTables | .rootPrivatePages | .bundleLimits =>
    .invalidState

/-! ## The directory -/

/-- The kind of an entry of the boot-bundle directory. -/
inductive EntryKind where
  | rootSegment
  | capacityRecord
  | serviceManifest
  | image
  deriving DecidableEq, Repr, Inhabited

/-- An entry of the boot-bundle directory: its kind, and the offset of its bytes
in the bundle with their number. -/
structure DirectoryEntry where
  kind : EntryKind
  offset : UInt64
  fileBytes : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The plan, without a segment, of the image that the index `image` names in the
directory; `NoImage` when the index names no entry, or one of another kind
(`Child processes`, Staging, Checks, 2). -/
def imagePlan (directory : List DirectoryEntry) (image : UInt64) : Except Error Loader.Plan :=
  match directory[image.toNat]? with
  | some e =>
    if e.kind = .image then .ok (Loader.Plan.new image e.offset e.fileBytes) else .error .noImage
  | none => .error .noImage

/-! ## The plan of the root -/

/-- The access with which a plan maps a page: `UserReadOnly`, `UserReadExecute` or
`UserReadWrite`. -/
inductive Access where
  | readOnly
  | readExecute
  | readWrite
  deriving DecidableEq, Repr, Inhabited

/-- Where a page that a plan maps comes from: the page at a byte offset of the
boot bundle, or a private page by its number, from 0, in the order in which the
plans of a child map them, and in its private allocation for the root. The frame
of a private page of a child is `Pool::next` of that of the page before it, and
that of the root the base of the allocation with its offset there; no physical
address is in the specification. -/
inductive PageSource where
  | bundle (offset : Nat)
  | privatePage (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `address_space::RootMapping`: `pages` pages from the virtual address
`address`, each the page of the source at the same distance, with one access. -/
structure RootMapping where
  address : UInt64
  pages : UInt64
  source : PageSource
  access : Access
  deriving DecidableEq, Repr, Inhabited

/-- `address_space::RootPlan`, what `Directory::root_plan` gives: the mappings of
the root in the order in which the boot maps them, the page of the boot
information, the segments of the root, its stack and the pages of the boot
bundle; and the entry of the root. -/
structure RootPlan where
  mappings : List RootMapping
  entry : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## The staging records -/

/-- What is staged of a child (`The staging record`): the slots of the creator's
table, the masks of the fixed slots and the shares; the plan of the image, which
names the image and holds its segments; and the grants in the order in which they
were staged. -/
structure Staged where
  request : Request
  plan : Loader.Plan
  grants : List Grant
  deriving DecidableEq, Repr, Inhabited

/-- The cursor of a commit, or of the boot of the root with its plan (`Terms`,
Cursor): the child or the root, the entry of its thread, and the step, the number
from 0 of the plan that has been given and not yet acknowledged. The private page
whose plans are in flight or come next follows from the step. -/
structure Cursor where
  process : ObjectRef
  entry : UInt64
  step : Nat
  root : Option RootPlan
  deriving DecidableEq, Repr, Inhabited

/-- `creation::Staging`, the staging record of a process: what is staged, and the
cursor. -/
structure Record where
  staged : Option Staged
  cursor : Option Cursor
  deriving DecidableEq, Repr, Inhabited

/-- The empty record, which a new process finds. -/
def Record.empty : Record := ⟨none, none⟩

/-- The staged creation that the operations of a child find in a record: none
when the record is empty, or while it holds a cursor. -/
def Record.staging (r : Record) : Option Staged :=
  match r.cursor with
  | none => r.staged
  | some _ => none

/-! ## The state -/

/-- The state of the component: the state that every creation acts on; the
staging record of each process slot; and the two inputs, the directory of the
boot bundle and the limits of the loading part. -/
structure State where
  core : Core
  records : List Record
  directory : List DirectoryEntry
  limits : Loader.Limits
  deriving DecidableEq, Repr, Inhabited

/-- The staging record in the slot of the process `p`. -/
def State.recordAt (s : State) (p : ObjectRef) : Record := s.records.getD p.slot.toNat .empty

/-- The state with the staging record in the slot of the process `p` replaced. -/
def State.setRecord (s : State) (p : ObjectRef) (r : Record) : State :=
  { s with records := s.records.set p.slot.toNat r }

/-- `create_endpoint` and `create_notification` on the state: they read and write
no staging record. -/
def State.createEndpoint (s : State) (caller : ObjectRef) (create thread slot : UInt64)
    (armed : Bool) : Except Error (State × UInt64) :=
  (s.core.createEndpoint caller create thread slot armed).map fun (core, h) => ({ s with core }, h)
@[inherit_doc State.createEndpoint] def State.createNotification (s : State) (caller : ObjectRef)
    (create slot : UInt64) (armed : Bool) : Except Error (State × UInt64) :=
  (s.core.createNotification caller create slot armed).map fun (core, h) => ({ s with core }, h)

/-! ## `spawn_begin` -/

/-- The checks of the form of the arguments of `spawn_begin` after that of its
reserved bits: both slots of the creator's table below `capability_slots`
(`InvalidSlot`) and different (`SameSlot`); no bit 4 in the mask of the thread
(`InvalidRights`); and each fixed slot whose mask is not 0 below
`capability_slots` (`InvalidSlot`). No call fails at the last: in a table of one
slot an earlier check refuses the two slots, and a larger one holds both fixed
slots. -/
def Core.checkRequest (c : Core) (r : Request) : Except Error Unit := do
  c.checkSlot r.processSlot
  c.checkSlot r.threadSlot
  if r.processSlot = r.threadSlot then throw .sameSlot
  if 16 ≤ r.threadMask.toNat then throw .invalidRights
  if r.processMask ≠ 0 then c.checkSlot PROCESS_SLOT
  if r.threadMask ≠ 0 then c.checkSlot THREAD_SLOT

/-- The checks of `spawn_begin` in their order: the form of the arguments; the
lookup of `create` with the entry of the image, whose `NoImage` stands in handle
resolution, after the errors of the lookup there and before the others; the
process of `create`, the staging record of the caller and the two slots of its
table; and the five shares. They give what is staged. -/
def State.spawnBeginChecks (s : State) (caller : ObjectRef)
    (create slotsAndMasks pageShares objectShares image : UInt64) : Except Error Staged := do
  let c := s.core
  if !fieldsOnly slotsAndMasks objectShares then throw .reservedBits
  let r := Request.ofRegisters slotsAndMasks pageShares objectShares
  c.checkRequest r
  let (own, plan) ← both (c.lookupCreate caller create) (imagePlan s.directory image)
  checkOwn caller own
  if s.recordAt caller ≠ .empty then throw .staged
  c.checkTargets caller r.processSlot r.threadSlot
  c.checkShares caller r.shares
  pure ⟨r, plan, []⟩

/-- `creation::spawn_begin(create, slots_and_masks, page_shares, object_shares,
image)`: the record of the caller holds the slots, the masks, the shares and the
plan of the image with no segment, without a grant and without a cursor. -/
def State.spawnBegin (s : State) (caller : ObjectRef)
    (create slotsAndMasks pageShares objectShares image : UInt64) (armed : Bool) :
    Except Error State := do
  let staged ← s.spawnBeginChecks caller create slotsAndMasks pageShares objectShares image
  if armed then throw .injectedFault
  pure (s.setRecord caller ⟨some staged, none⟩)

/-! ## `spawn_segment` -/

/-- `creation::spawn_segment(offset, file_bytes, address, memory_bytes, flags)`:
the plan of the record of the caller gains the segment, when the loading
component accepts it for that plan. -/
def State.spawnSegment (s : State) (caller : ObjectRef) (segment : Loader.Segment)
    (armed : Bool) : Except Error State := do
  let staged := (s.recordAt caller).staging
  let plan ← (Loader.segmentStep (staged.map (·.plan)) segment s.limits).mapError .ofSegment
  if armed then throw .injectedFault
  pure (s.setRecord caller ⟨staged.map ({ · with plan }), none⟩)

/-! ## `spawn_grant` -/

/-- The checks of `spawn_grant` in their order (`Initial capabilities`, Grants):
a well-formed mask of rights (`InvalidRights`) and a slot below
`capability_slots` (`InvalidSlot`); the lookup of the source; a staged creation
(`NotStaged`), and a slot that is neither fixed nor that of a staged grant
(`SlotTaken`); fewer than `SPAWN_GRANTS` grants (`GrantsFull`); and the depth of
the copy (`DepthExceeded`). They give what is staged with the grant after the
others. -/
def State.spawnGrantChecks (s : State) (caller : ObjectRef) (source rights slot : UInt64) :
    Except Error Staged := do
  let c := s.core
  if !Capabilities.Rights.wellFormed rights.toNat then throw .invalidRights
  c.checkSlot slot
  let found ← c.lookupSource caller source rights
  let some staged := (s.recordAt caller).staging | throw .notStaged
  if slot = PROCESS_SLOT ∨ slot = THREAD_SLOT ∨ staged.grants.any (·.slot == slot) then
    throw .slotTaken
  if SPAWN_GRANTS ≤ staged.grants.length then throw .grantsFull
  c.checkDepth caller found
  pure { staged with grants := staged.grants ++ [⟨source, rights, slot⟩] }

/-- `creation::spawn_grant(source, rights, slot)`: the record of the caller gains
the grant. -/
def State.spawnGrant (s : State) (caller : ObjectRef) (source rights slot : UInt64)
    (armed : Bool) : Except Error State := do
  let staged ← s.spawnGrantChecks caller source rights slot
  if armed then throw .injectedFault
  pure (s.setRecord caller ⟨some staged, none⟩)

/-! ## `spawn_abort` -/

/-- `creation::spawn_abort()`: the record of the caller, which holds a staged
creation (`NotStaged`), empty. It takes no handle, so a creator without its
creation right still discards its staging. -/
def State.spawnAbort (s : State) (caller : ObjectRef) (armed : Bool) : Except Error State := do
  if (s.recordAt caller).staging.isNone then throw .notStaged
  if armed then throw .injectedFault
  pure (s.setRecord caller .empty)

end Krepi.Spec.Creation
