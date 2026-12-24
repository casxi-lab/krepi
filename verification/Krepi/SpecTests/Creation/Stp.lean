module

public import Krepi.SpecTests.Creation.Builder

/-!
# Creation: specification tests

The specification tests of the `creation` component: for each requirement of
`docs/domains/objects-capabilities/creation/requirements.md`, CREA-R01 to
CREA-R10, one input that the specification must accept, with the result that
it must give, and one that it must reject, with the errors that it must give.
Each test is a proposition on concrete states and calls, and a theorem below
`Krepi.Proofs.Creation.Stp` proves it. Each instantiates the criterion of its
requirement, the sentence of the requirement that begins "The criterion:",
and its docstring quotes the words of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: handles, entries of the tables, items of the quota records,
generations and owners of slots, plans, contexts and the errors of `Errors`.
None is computed by the specification. A handle is written with its
generation above the 16 bits of its slot: `0x1_0004` is `4@1`. A case runs its
steps on the fixture `F` of the builder, whose root R has the thread RT, the
child P with the thread S and the capabilities `0@1` to `3@1` to R, RT, P and
S. A second child of a case is Q with the thread QT, in the slots 1 of their
pools and the slots 4 and 5 of the table of R.

A refused call gives an error and no state, so its caller keeps the state
before it: `tried` goes on from there, and the later steps of a rejected test
show that the same call, or one without its fault, still succeeds. A case
whose step fails gives the error of that step. Where only a long run of steps
gives a state, or none does, the test writes it, as its docstring says.
-/

@[expose] public section

namespace Krepi.SpecTests.Creation

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef ItemQuota)
open Krepi.Spec.BudgetLedger (Class PerClass)
open Krepi.Spec.Loader (Segment)
open Krepi.Spec.Creation

/-! ## Cases -/

/-- The second child of a case and its thread. -/
def Q : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc Q] def QT : ObjectRef := ⟨2, 1, 1⟩

/-- A step of a case. -/
abbrev Run := State → Except Error State

/-- What `f` gives after the steps of a case on `s`, or the error of a step. -/
def obs (s : State) (steps : List Run) (f : State → Except Error α) : Except Error α := do
  f (← steps.foldlM (fun s g => g s) s)

/-- A read of the state as a result. -/
def get (f : State → α) : State → Except Error α := fun s => .ok (f s)

/-- A step that the caller goes on after when it is refused. -/
def tried (f : Run) : Run := fun s =>
  match f s with
  | .ok s' => .ok s'
  | .error _ => .ok s

/-- `create_endpoint` by R into slot `i`, and `create_notification`. -/
def endpoint (create thread i : UInt64) (s : State) : Except Error (State × UInt64) :=
  s.createEndpoint R create thread i false
@[inherit_doc endpoint] def notification (create i : UInt64) (s : State) :
    Except Error (State × UInt64) :=
  s.createNotification R create i false

/-- The same through `0@1`, the endpoint for S, as steps. -/
def ep (i : UInt64) : Run := fun s => (endpoint 0x1_0000 0x1_0003 i s).map (·.1)
@[inherit_doc ep] def nt (i : UInt64) : Run := fun s => (notification 0x1_0000 i s).map (·.1)

/-- Transitions of the capabilities component by R: a derivation from `h` with
the rights `m` into slot `i`, with the badge `b`; a close; one call of `revoke`;
and four calls, with which every revocation of a case is complete. -/
def der (h m i : UInt64) (b : UInt64 := 0) : Run := fun s => onCaps s (.derive R h m i b)
@[inherit_doc der] def cl (h : UInt64) : Run := fun s => onCaps s (.close R h)
@[inherit_doc der] def rv (h : UInt64) : Run := fun s => onCaps s (.revoke R h)
@[inherit_doc der] def rvk (h : UInt64) : Run := fun s =>
  (List.replicate 4 (rv h)).foldlM (fun s g => g s) s

/-- The staging of the child `x` by R; `spawn_commit` of what is staged, up to
its result; both; and `spawn_abort`. -/
def st (x : Child) : Run := fun s => stage s R x
@[inherit_doc st] def cm (x : Child) : Run := fun s => (commit s R RT x).map (·.1)
@[inherit_doc st] def mk (x : Child) : Run := fun s => (spawn s R RT x).map (·.1)
@[inherit_doc st] def ab : Run := fun s => s.spawnAbort R false

/-- The result of `spawn_commit` of the child `x` by R. -/
def result (x : Child) (s : State) : Except Error Step := (commit s R RT x).map (·.2.2)

/-- The error of a call, none when it succeeds. -/
def refusal : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e

/-- The steps of a case on `F` succeed, and the call `f` after them gives the
error `e`. -/
abbrev Refused (e : Error) (steps : List Run) (f : State → Except Error α) : Prop :=
  obs F steps (get fun s => refusal (f s)) = .ok (some e)

/-- The entry of a table that holds a capability of the kind `k` to `r` with the
rights `m`, at generation 1 and without a badge. -/
def held (k : Objects.Kind) (r : ObjectRef) (m : UInt8) : Held := ⟨1, k, r, m, 0⟩

/-- A page of instructions, a page for writing with 100 bytes of the file, and a
page for reading alone, at the pages 0, 1 and 3 of the window. -/
def RX : Segment := ⟨0, 4096, 0x4020000000, 4096, 5⟩
@[inherit_doc RX] def RW : Segment := ⟨4096, 100, 0x4020001000, 4096, 6⟩
@[inherit_doc RX] def RO : Segment := ⟨12288, 4096, 0x4020003000, 4096, 4⟩

/-- The child Q: the slots 4 and 5 of the table of R, the masks 31 and 15, the
shares 1 child process, 1 endpoint, 1 notification, 16 committed pages and 8
private pages of loaded images, the image of the fixture, and the amounts 0, 10
and 5 in the class interactive. -/
def CHILD : Child :=
  { slotsAndMasks := 0x1FF_0005_0004, pageShares := 0x8_0000_0010
    objectShares := 0x400_0020_0001, amounts := ⟨0, 10, 5⟩ }

/-! ## CREA-R01: the creation right -/

/-- **CREA-R01, accepted.** Criterion: "a creation through a capability to the
caller's process with CREATE succeeds and records the caller as the owner" and
"a child with it creates within its shares": through `0@1`, R creates an
endpoint and a notification into slot 4, `4@1`, each in slot 0 of its pool,
owned by R and charged to it, 1 of 8; and a child, in the slots 1 of the pools
of processes and threads, both owned by R, its second of 3. Q, whose mask holds
CREATE, creates an endpoint through its own `0@1` for its own thread into its
slot 2, `2@1`, owned by Q and charged to Q, 1 of 1, and not to R. Feature:
`krepi.kernel.creation`. -/
def CreationRightsAccepted : Prop :=
  (endpoint 0x1_0000 0x1_0003 4 F).map
      (fun (s, h) => (h, slotOf s .endpoint 0, itemOf s R .endpoints)) =
    .ok (0x1_0004, some ⟨1, some (.process R)⟩, some ⟨8, 1, 0⟩) ∧
  (notification 0x1_0000 4 F).map
      (fun (s, h) => (h, slotOf s .notification 0, itemOf s R .notifications)) =
    .ok (0x1_0004, some ⟨1, some (.process R)⟩, some ⟨8, 1, 0⟩) ∧
  obs F [mk CHILD] (get fun s =>
      (slotOf s .process 1, slotOf s .thread 1, itemOf s R .childProcesses)) =
    .ok (some ⟨1, some (.process R)⟩, some ⟨1, some (.process R)⟩, some ⟨2, 2, 0⟩) ∧
  obs F [mk CHILD] (fun s => (s.createEndpoint Q 0x1_0000 0x1_0001 2 false).map
      fun (s, h) => (h, slotOf s .endpoint 0, itemOf s Q .endpoints, itemOf s R .endpoints)) =
    .ok (0x1_0002, some ⟨1, some (.process Q)⟩, some ⟨1, 1, 0⟩, some ⟨7, 0, 0⟩)

/-- **CREA-R01, rejected.** Criterion: "one through a capability to another
process with CREATE and one through a capability without CREATE are refused with
their errors and change nothing; a child without CREATE cannot create, and a
child with it creates within its shares until its creator revokes the capability
from which that of the child was derived": for each of the four operations,
`2@1` to P is `NotOwnProcess`, and a derivation with OBSERVE alone from `0@1`,
or from `2@1`, `PermissionDenied`; after the refusals of the staging and of the
commit the commit through `0@1` succeeds. A child whose mask is 15, without
CREATE, gets `PermissionDenied`, one whose mask is 0 `NoCapability`, and Q
`NoCapability` once R has revoked `4@1`. Feature: `krepi.kernel.creation`. -/
def CreationRightsRejected : Prop :=
  let weak : List Run := [der 0x1_0000 1 6, der 0x1_0002 1 7]
  let creates (s : State) := s.createEndpoint Q 0x1_0000 0x1_0001 2 false
  (∀ x ∈ [((0x1_0002 : UInt64), Error.notOwnProcess), (0x1_0006, .permissionDenied),
      (0x1_0007, .permissionDenied)],
    Refused x.2 weak (endpoint x.1 0x1_0003 4) ∧
    Refused x.2 weak (notification x.1 4) ∧
    Refused x.2 weak (st { CHILD with create := x.1 }) ∧
    Refused x.2 (weak ++ [st CHILD]) (cm { CHILD with create := x.1 })) ∧
  obs F (weak ++ [tried (st { CHILD with create := 0x1_0002 }), st CHILD,
      tried (cm { CHILD with create := 0x1_0006 })]) (result CHILD) =
    .ok (.child 0x1_0004 0x1_0005) ∧
  Refused .permissionDenied [mk { CHILD with slotsAndMasks := 0x1EF_0005_0004 }] creates ∧
  Refused .noCapability [mk { CHILD with slotsAndMasks := 0x1E0_0005_0004 }] creates ∧
  Refused .noCapability [mk CHILD, rvk 0x1_0004] creates

/-! ## CREA-R02: endpoints -/

/-- **CREA-R02, accepted.** Criterion: "a creation with a thread capability with
CONTROL alone succeeds" and "the bound thread and its process are reaped while
the endpoint lives": the endpoint that R creates through `3@1` is bound to S,
the thread of another process; `4@1` holds it with SEND, RECEIVE, GRANT and
REVOKE alone; and no thread slot and nothing of the slot of P has changed. A
derivation of `3@1` with CONTROL alone does as well. P is then reaped with S,
their slots free at generation 2, and the endpoint stays. Feature:
`krepi.kernel.creation`. -/
def EndpointsAccepted : Prop :=
  obs F [ep 4] (get fun s =>
      (heldAt s R 4, s.core.bound, s.core.table.pools.thread, s.core.table.slot? .process 0)) =
    .ok (some (held .endpoint E 15), some S :: List.replicate 7 none, F.core.table.pools.thread,
      F.core.table.slot? .process 0) ∧
  obs F [der 0x1_0003 2 6] (fun s => (endpoint 0x1_0000 0x1_0006 4 s).map
      fun (s, h) => (h, s.core.bound)) =
    .ok (0x1_0004, some S :: List.replicate 7 none) ∧
  obs F [ep 4, fun s => reap s P S 2] (get fun s =>
      (slotOf s .process 0, slotOf s .thread 0, slotOf s .endpoint 0)) =
    .ok (some ⟨2, none⟩, some ⟨2, none⟩, some ⟨1, some (.process R)⟩)

/-- **CREA-R02, rejected.** Criterion: "one with OBSERVE alone and one after the
process of the thread has left Alive are refused and change nothing": a
derivation of `3@1` with OBSERVE alone is `PermissionDenied`; slot 16,
`capability_slots`, `InvalidSlot`; slot 0, which holds `0@1`, `SlotOccupied`;
the thread of P, no longer alive, `ProcessNotAlive`, and once P has been reaped
`StaleReference`; and of a `create` of an empty slot and a `thread` beyond the
table the first decides, `NoCapability`. After the refusals the creation
succeeds. Feature: `krepi.kernel.creation`. -/
def EndpointsRejected : Prop :=
  Refused .permissionDenied [der 0x1_0003 1 6] (endpoint 0x1_0000 0x1_0006 4) ∧
  Refused .invalidSlot [] (endpoint 0x1_0000 0x1_0003 16) ∧
  Refused .slotOccupied [] (endpoint 0x1_0000 0x1_0003 0) ∧
  refusal (endpoint 0x1_0000 0x1_0003 4 (leaveAlive F 0)) = some .processNotAlive ∧
  Refused .staleReference [fun s => reap s P S 2] (endpoint 0x1_0000 0x1_0003 4) ∧
  Refused .noCapability [] (endpoint 0x1_0009 0x1_0010 4) ∧
  obs F [tried (ep 16), tried (ep 0)] (fun s => (endpoint 0x1_0000 0x1_0003 4 s).map (·.2)) =
    .ok 0x1_0004

/-! ## CREA-R03: notifications -/

/-- **CREA-R03, accepted.** Criterion: "a creation after another process has
left Alive succeeds, and the frozen vectors of notifications hold": the
notification that R creates is in slot 0 of its pool at generation 1, owned by
R; `4@1` holds it with SIGNAL, WAIT, GRANT and REVOKE and nothing else, its only
capability; and 1 of the 8 notifications of R is used; and all the same when P
is no longer alive. Its word and its queues are not of this component. Feature:
`krepi.kernel.creation`. -/
def NotificationsAccepted : Prop :=
  ∀ s ∈ [F, leaveAlive F 0],
    (notification 0x1_0000 4 s).map (fun (s, h) =>
        (h, heldAt s R 4, slotOf s .notification 0)) =
      .ok (0x1_0004, some (held .notification N 15), some ⟨1, some (.process R)⟩) ∧
    (notification 0x1_0000 4 s).map (fun (s, _) =>
        (s.core.caps.counts.notification, itemOf s R .notifications)) =
      .ok ([1, 0, 0, 0, 0, 0, 0, 0], some ⟨8, 1, 0⟩)

/-- **CREA-R03, rejected.** Criterion: "the frozen vectors of notifications
hold": the ninth notification of R, whose limit is 8, is `QuotaExceeded`, and
succeeds once one of the eight has been released; a capability without CREATE is
`PermissionDenied`; slot 16 is `InvalidSlot` and slot 3, which holds `3@1`,
`SlotOccupied`. Feature: `krepi.kernel.creation`. -/
def NotificationsRejected : Prop :=
  let eight : List Run := [nt 4, nt 5, nt 6, nt 7, nt 8, nt 9, nt 10, nt 11]
  Refused .quotaExceeded eight (notification 0x1_0000 12) ∧
  obs F (eight ++ [tried (nt 12), cl 0x1_0004])
      (fun s => (notification 0x1_0000 12 s).map (·.2)) = .ok 0x1_000C ∧
  Refused .permissionDenied [der 0x1_0000 1 6] (notification 0x1_0006 4) ∧
  Refused .invalidSlot [] (notification 0x1_0000 16) ∧
  Refused .slotOccupied [] (notification 0x1_0000 3)

/-! ## CREA-R04: the staged creation of a child -/

/-- A child with four grants, one of each capability of R, with OBSERVE. -/
def FOUR : Child :=
  { CHILD with
    segments := [RX], grants := [⟨0x1_0000, 1, 2⟩, ⟨0x1_0001, 1, 3⟩, ⟨0x1_0002, 1, 4⟩,
      ⟨0x1_0003, 1, 5⟩] }

/-- **CREA-R04, accepted.** Criterion: "a commit of the same staging succeeds
once the cause is gone, through another capability with CREATE on the creator's
own process when the creation right has been deleted": the staging of one
segment and four grants commits to `4@1` and `5@1` and leaves no staging. A
discarded staging gives way to another. The commit is `SlotOccupied` while the
slot of the child holds an endpoint that R has created since the staging, and
succeeds, at `4@2`, once it is closed; it is `RevocationPending` while a
revocation of the source of its grant is pending, and succeeds once that is
complete; and a creation begun through `6@1`, which R has closed since, is
committed through `0@1`. Feature: `krepi.kernel.creation`. -/
def StagingsAccepted : Prop :=
  obs F [st FOUR] (result FOUR) = .ok (.child 0x1_0004 0x1_0005) ∧
  obs F [mk FOUR] (get (·.records)) = .ok (List.replicate 4 .empty) ∧
  obs F [st FOUR, ab, st CHILD] (result CHILD) = .ok (.child 0x1_0004 0x1_0005) ∧
  Refused .slotOccupied [st CHILD, ep 4] (cm CHILD) ∧
  obs F [st CHILD, ep 4, tried (cm CHILD), cl 0x1_0004] (result CHILD) =
    .ok (.child 0x2_0004 0x1_0005) ∧
  (let x := { CHILD with grants := [⟨0x1_0006, 1, 2⟩] }
   let pending : List Run := [der 0x1_0000 13 6, der 0x1_0006 1 7, st x, rv 0x1_0006]
   Refused .revocationPending pending (cm x) ∧
   obs F (pending ++ [tried (cm x), rvk 0x1_0006]) (result x) =
     .ok (.child 0x1_0004 0x1_0005)) ∧
  (let x := { CHILD with create := 0x1_0006 }
   Refused .noCapability [der 0x1_0000 16 6, st x, cl 0x1_0006] (cm x) ∧
   obs F [der 0x1_0000 16 6, st x, cl 0x1_0006, tried (cm x)] (result CHILD) =
     .ok (.child 0x1_0004 0x1_0005))

/-- **CREA-R04, rejected.** Criterion: "a second `spawn_begin` with a creation
staged is refused with `Staged`, and every other call of a child without one
with `NotStaged`" and "except for a grant whose source has been deleted ..., for
which the creator discards the staging and begins again": without a segment the
commit is `Capacity`; the fifth grant is `GrantsFull`; and when the revocation
of `2@1` has deleted `6@1`, derived from it and the source of a staged grant,
every commit is `NoCapability`, until R discards the staging and grants from
`2@1` itself. The refusals leave what is staged as it was. Feature:
`krepi.kernel.creation`. -/
def StagingsRejected : Prop :=
  Refused .staged [st CHILD] (st CHILD) ∧
  Refused .notStaged [] (·.spawnSegment R RX false) ∧
  Refused .notStaged [] (·.spawnGrant R 0x1_0000 1 2 false) ∧
  Refused .notStaged [] (cm CHILD) ∧
  Refused .notStaged [] ab ∧
  Refused .noSegment [st { CHILD with segments := [] }] (cm CHILD) ∧
  Refused .grantsFull [st FOUR] (·.spawnGrant R 0x1_0000 1 6 false) ∧
  obs F [st FOUR, tried (st CHILD), tried fun s => s.spawnGrant R 0x1_0000 1 6 false,
      tried fun s => s.spawnSegment R RX false, tried (cm { FOUR with entry := 2 })]
      (get fun s => s.recordAt R) =
    .ok ⟨some ⟨⟨4, 5, 31, 15, ⟨1, 1, 1, 16, 8⟩⟩, ⟨1, 12288, 16384, [RX]⟩,
      [⟨0x1_0000, 1, 2⟩, ⟨0x1_0001, 1, 3⟩, ⟨0x1_0002, 1, 4⟩, ⟨0x1_0003, 1, 5⟩]⟩, none⟩ ∧
  (let x := { CHILD with grants := [⟨0x1_0006, 1, 2⟩] }
   let y := { CHILD with grants := [⟨0x1_0002, 1, 2⟩] }
   let deleted : List Run := [der 0x1_0002 5 6, st x, rvk 0x1_0002]
   Refused .noCapability deleted (cm x) ∧
   Refused .noCapability (deleted ++ [tried (cm x)]) (cm x) ∧
   obs F (deleted ++ [tried (cm x), ab, st y]) (result y) = .ok (.child 0x1_0004 0x1_0005))

/-! ## CREA-R05: the image of a child -/

/-- **CREA-R05, accepted.** Criterion: "a refused segment is no part of the
plan" and "after the commit of an image that is accepted, every page holds the
bytes and the kind of the rules": for a page of instructions and two pages for
writing with 5000 bytes of the file, the plans are the copy of the lower kernel
set; the mapping of the page of the bundle at `12288`; for each page for writing
the copy of its bytes, 4096 and 904, into its private page and then its mapping;
and the mapping of the page of the stack, the third private page, the last of
the window, with none for the guard below it. The thread starts at the entry
with the top of the window as its stack pointer. A segment with the flags 7
between a page of instructions and a page for reading alone is refused, and the
child is created with the two others. Feature: `krepi.kernel.creation`. -/
def ImagesAccepted : Prop :=
  let x := { CHILD with segments := [RX, ⟨4096, 5000, 0x4020001000, 8192, 6⟩] }
  (spawn F R RT x).map (·.2.1) =
    .ok [.cloneKernel, .map 0x4020000000 (.bundle 12288) .readExecute, .copy 16384 0 4096,
      .map 0x4020001000 (.privatePage 0) .readWrite, .copy 20480 1 904,
      .map 0x4020002000 (.privatePage 1) .readWrite,
      .map 0x40201FF000 (.privatePage 2) .readWrite] ∧
  obs F [mk x] (get fun s => (s.core.contexts.getD 1 none, s.core.freeFrames)) =
    .ok (some (Context.Context.new 0x4020000000 0x4020200000), 27) ∧
  (let y := { CHILD with segments := [] }
   let staged : List Run := [st y, fun s => s.spawnSegment R RX false,
     tried fun s => s.spawnSegment R { RW with flags := 7 } false,
     fun s => s.spawnSegment R RO false]
   obs F staged (fun s => (commit s R RT y).map fun (_, plans, r) => (plans, r)) =
     .ok ([.cloneKernel, .map 0x4020000000 (.bundle 12288) .readExecute,
       .map 0x4020003000 (.bundle 24576) .readOnly,
       .map 0x40201FF000 (.privatePage 0) .readWrite], .child 0x1_0004 0x1_0005))

/-- **CREA-R05, rejected.** Criterion: "a refused segment is no part of the
plan, and an image of which no segment is accepted creates no child": the index
4, the number of the entries of the directory, and those of a segment of the
root, of the capacity record and of the service manifest are `NoImage`; an entry
in the page for writing, one past the page of instructions and one that is no
multiple of 4 are `Entry`; the flags 7 are `Permissions`, a page for writing on
that of the instructions `Overlap`, and after the refusal of the only segment
the commit is `Capacity`; and a commit that finds 1 free frame for its page for
writing and its stack is `OutOfPages`, and succeeds with 2. Feature:
`krepi.kernel.creation`. -/
def ImagesRejected : Prop :=
  let empty := { CHILD with segments := [] }
  let seg (t : Segment) : Run := fun s => s.spawnSegment R t false
  (∀ i ∈ [(4 : UInt64), 0, 2, 3], Refused .noImage [] (st { CHILD with image := i })) ∧
  Refused .entrySegment [st CHILD] (cm { CHILD with entry := 0x4020001000 }) ∧
  Refused .entrySegment [st CHILD] (cm { CHILD with entry := 0x4020002000 }) ∧
  Refused .entryAlignment [st CHILD] (cm { CHILD with entry := 0x4020000002 }) ∧
  Refused .permissions [st empty] (seg { RX with flags := 7 }) ∧
  Refused .overlap [st empty, seg RX] (seg { RW with address := 0x4020000000 }) ∧
  Refused .noSegment [st empty, tried (seg { RX with flags := 7 })] (cm empty) ∧
  refusal (obs (setFree F 1) [st CHILD] (cm CHILD)) = some .outOfPages ∧
  obs (setFree F 1) [st CHILD, tried (cm CHILD), fun s => .ok (setFree s 2)] (result CHILD) =
    .ok (.child 0x1_0004 0x1_0005)

/-! ## CREA-R06: the initial capabilities -/

/-- **CREA-R06, accepted.** Criterion: "for each mask, the fixed slots hold
exactly the requested rights or are empty; four grants arrive with their rights
and badges" and "a revocation of each source removes the child's capability":
with the masks 31 and 15 and four grants, from `0@1` with OBSERVE and CONTROL,
from `1@1` with OBSERVE, from `2@1` with every right and from the endpoint `6@1`
of the badge 7 with SEND, the table of Q holds these six entries and no other;
for each of the 32 masks of the slot of the process, with the 16 masks of that
of the thread twice, it holds the masks themselves and nothing for 0. One source
granted twice arrives twice, and the revocation of `6@1` leaves the others.
Feature: `krepi.kernel.creation`. -/
def InitialCapabilitiesAccepted : Prop :=
  let x := { CHILD with grants := [⟨0x1_0000, 3, 2⟩, ⟨0x1_0001, 1, 3⟩, ⟨0x1_0002, 31, 4⟩,
    ⟨0x1_0006, 1, 5⟩] }
  let badged : List Run := [ep 7, der 0x1_0007 13 6 7]
  let fixed := [(0, held .process Q 31), (1, held .thread QT 15)]
  let granted := [(2, held .process R 3), (3, held .thread RT 1), (4, held .process P 31)]
  obs F (badged ++ [mk x]) (get (tableOf · Q)) =
    .ok (fixed ++ granted ++ [(5, ⟨1, .endpoint, E, 1, 7⟩)]) ∧
  (∀ m ∈ List.range 32,
    let y := { CHILD with slotsAndMasks := UInt64.ofNat (0x5_0004 + 2 ^ 32 * (m + 32 * (m % 16))) }
    obs F [st y] (fun s => (commitOnly s R RT y).map (tableOf ·.1 Q)) =
      .ok ((if m = 0 then [] else [(0, held .process Q (UInt8.ofNat m))]) ++
        if m % 16 = 0 then [] else [(1, held .thread QT (UInt8.ofNat (m % 16)))])) ∧
  obs F [mk { CHILD with grants := [⟨0x1_0000, 1, 2⟩, ⟨0x1_0000, 5, 3⟩] }] (get (tableOf · Q)) =
    .ok (fixed ++ [(2, held .process R 1), (3, held .process R 5)]) ∧
  obs F (badged ++ [mk x, rvk 0x1_0006]) (get (tableOf · Q)) =
    .ok (fixed ++ granted)

/-- **CREA-R06, rejected.** Criterion: "a fifth is refused with `GrantsFull`":
the mask 16 of the slot of the thread is `InvalidRights`; a grant into slot 1,
or into slot 0 with the mask 0, both fixed, or into slot 2, which a staged grant
names, `SlotTaken`; from a source without GRANT, or with RECEIVE from one that
has SEND and GRANT alone, `PermissionDenied`; and into slot 16 `InvalidSlot`.
After the refusals the child has the one grant that was staged; with the masks 0
and no grant its table is empty. Feature: `krepi.kernel.creation`. -/
def InitialCapabilitiesRejected : Prop :=
  let grant (h m i : UInt64) : Run := fun s => s.spawnGrant R h m i false
  let staged : List Run := [ep 7, der 0x1_0007 1 6, der 0x1_0007 5 8, st CHILD, grant 0x1_0007 1 2]
  Refused .invalidRights [] (st { CHILD with slotsAndMasks := 0x21F_0005_0004 }) ∧
  Refused .slotTaken [st { CHILD with slotsAndMasks := 0x5_0004 }] (grant 0x1_0000 1 0) ∧
  Refused .slotTaken staged (grant 0x1_0007 1 1) ∧
  Refused .slotTaken staged (grant 0x1_0007 1 2) ∧
  Refused .permissionDenied staged (grant 0x1_0006 1 3) ∧
  Refused .permissionDenied staged (grant 0x1_0008 2 3) ∧
  Refused .invalidSlot staged (grant 0x1_0007 1 16) ∧
  Refused .grantsFull (staged ++ [grant 0x1_0007 1 3, grant 0x1_0007 1 4, grant 0x1_0007 1 5])
      (grant 0x1_0007 1 6) ∧
  obs F (staged ++ [tried (grant 0x1_0006 1 3), tried (grant 0x1_0008 2 3), cm CHILD])
      (get (tableOf · Q)) =
    .ok [(0, held .process Q 31), (1, held .thread QT 15), (2, held .endpoint E 1)] ∧
  obs F [mk { CHILD with slotsAndMasks := 0x5_0004 }] (get (tableOf · Q)) = .ok []

/-! ## CREA-R07: quotas and admission -/

/-- The items of the quota record of `p`: child processes, endpoints,
notifications, capability slots, committed pages and loaded pages. -/
def items (p : ObjectRef) (s : State) : List (Option ItemQuota) :=
  [itemOf s p .childProcesses, itemOf s p .endpoints, itemOf s p .notifications,
    itemOf s p .capabilitySlots, itemOf s p .committedPages, itemOf s p .loadedPages]

/-- The class, the ceiling and the holdings of the budget record of a thread. -/
def budget (t : ObjectRef) (s : State) : Class × Class × PerClass UInt64 :=
  let r := s.core.ledger.state.recordAt t.slot.toNat
  (r.cls, r.ceiling, r.holdings)

/-- A child with the shares 1 child process, 2 endpoints, 2 notifications, 16
committed pages and 8 private pages, an image of 4 pages for writing, and a
thread of the class interactive with the ceiling control. -/
def SHARED : Child :=
  { CHILD with
    objectShares := 0x800_0040_0001, segments := [RX, { RW with memoryBytes := 16384 }]
    classAndCeiling := 0x0201 }

/-- **CREA-R07, accepted.** Criterion: "creations at each limit succeed", and
"the limits and usages hold": the shares 1, 2, 2, 16 and 8 leave the limits of
R, 3, 8, 8, 112 and 62 before, by as much, its usage of child processes one more
and that of its capability slots two; the child has the shares as its limits and
uses 5 private pages, 4 for writing and 1 of stack; and its thread has the class
and the ceiling of the commit and the amounts 0, 10 and 5, out of the 20, 30 and
10 of the thread of R. At their limits succeed the shares 1, one less than R has
left, 8, 8, 112 and 43 with the amounts 30 and 10; and the eighth endpoint.
Feature: `krepi.kernel.creation`. -/
def QuotasAccepted : Prop :=
  obs F [mk SHARED] (get fun s => (items R s, items Q s)) =
    .ok ([some ⟨2, 2, 0⟩, some ⟨6, 0, 0⟩, some ⟨6, 0, 0⟩, some ⟨16, 6, 0⟩, some ⟨96, 0, 0⟩,
        some ⟨54, 19, 0⟩],
      [some ⟨1, 0, 0⟩, some ⟨2, 0, 0⟩, some ⟨2, 0, 0⟩, some ⟨16, 2, 0⟩, some ⟨16, 0, 0⟩,
        some ⟨8, 5, 0⟩]) ∧
  obs F [mk SHARED] (get fun s => (budget RT s, budget QT s)) =
    .ok ((.control, .control, ⟨20, 20, 5⟩), (.interactive, .control, ⟨0, 10, 5⟩)) ∧
  obs F [mk { CHILD with
      objectShares := 0x2000_0100_0001, pageShares := 0x2B_0000_0070, amounts := ⟨0, 30, 10⟩ }]
      (get fun s => (items R s, budget RT s)) =
    .ok ([some ⟨2, 2, 0⟩, some ⟨0, 0, 0⟩, some ⟨0, 0, 0⟩, some ⟨16, 6, 0⟩, some ⟨0, 0, 0⟩,
        some ⟨19, 19, 0⟩], (.control, .control, ⟨20, 0, 0⟩)) ∧
  obs F [ep 4, ep 5, ep 6, ep 7, ep 8, ep 9, ep 10] (fun s =>
      (endpoint 0x1_0000 0x1_0003 11 s).map fun (s, h) => (h, itemOf s R .endpoints)) =
    .ok (0x1_000B, some ⟨8, 8, 0⟩)

/-- **CREA-R07, rejected.** Criterion: "one beyond each is refused; a creation
that breaks two limits gets the error of the earlier": the ninth endpoint, which
finds neither a limit nor a free slot, is `QuotaExceeded`; a share of 2 child
processes, of 9 endpoints, of 113 committed pages or of 44 private pages, one
more than R can give, `QuotaExceeded`; 5 private pages in a share of 4
`ImageShare`; an amount of control for a thread of interactive
`InvalidConfiguration`; a class or a ceiling of control for a child of Q, whose
thread has interactive, `AdmissionRejected` of the scheduler; and the amount 31
of interactive, of the 30 of R, `AdmissionRejected` of the ledger. A commit that
breaks the share of endpoints, of which R has used one since the staging, and
that of private pages is `QuotaExceeded`; and one that finds every ASID held, as
the test writes, `Exhausted`. Feature: `krepi.kernel.creation`. -/
def QuotasRejected : Prop :=
  let small := { SHARED with pageShares := 0x4_0000_0010 }
  let all := { small with objectShares := 0x100_0001 }
  let child := { CHILD with slotsAndMasks := 0x1FF_0003_0002, pageShares := 0x2_0000_0000
                            objectShares := 0, amounts := ⟨0, 5, 0⟩ }
  let ofQ (k : UInt64) (amounts : PerClass UInt64) (s : State) :=
    commitOnly s Q QT { child with classAndCeiling := k, amounts }
  Refused .quotaExceeded [ep 4, ep 5, ep 6, ep 7, ep 8, ep 9, ep 10, ep 11] (ep 12) ∧
  (∀ x ∈ [((2 : UInt64), (0x2_0000_0010 : UInt64)), (0x120_0000, 0x2_0000_0010),
      (0, 0x2_0000_0071), (0, 0x2C_0000_0010)],
    Refused .quotaExceeded [] (st { CHILD with objectShares := x.1, pageShares := x.2 })) ∧
  Refused .imageShare [st small] (cm small) ∧
  Refused .invalidConfiguration [st CHILD] (cm { CHILD with amounts := ⟨1, 10, 5⟩ }) ∧
  Refused .classRejected [mk CHILD, fun s => stage s Q child] (ofQ 0x0202 ⟨5, 0, 0⟩) ∧
  Refused .classRejected [mk CHILD, fun s => stage s Q child] (ofQ 0x0201 ⟨0, 5, 0⟩) ∧
  (obs F [mk CHILD, fun s => stage s Q child] (ofQ 0x0101 ⟨0, 5, 0⟩)).map (·.2) =
    .ok (.plan .cloneKernel) ∧
  Refused .amountRejected [st CHILD] (cm { CHILD with amounts := ⟨0, 31, 5⟩ }) ∧
  Refused .quotaExceeded [st all, ep 6] (cm all) ∧
  refusal (obs (setAsids F (List.replicate 4 ⟨true, 1⟩)) [st CHILD] (cm CHILD)) =
    some .asidsExhausted

/-! ## CREA-R08: no change on failure -/

/-- **CREA-R08, accepted.** Criterion: "a creation of each kind that meets each
fault-injection point leaves the state from before it": without a point, a
creation of each kind succeeds and changes only what its rules name. An endpoint
changes the record of R, slot 0 of the endpoints with the counts of their pool,
`R[4]`, the bound thread and the counters of what exists; a notification the
same but the bound thread; and a child, beside the slots of Q and its thread, an
ASID, 2 frames and `R[4]` and `R[5]`, of P only the link to its next sibling and
nothing of the pools of endpoints and notifications. Feature:
`krepi.kernel.creation`. -/
def NoChangeAccepted : Prop :=
  let entry (k : Objects.Kind) (r : ObjectRef) : Capabilities.Entry :=
    ⟨.usable, 1, 1, k, 15, .clear, r, 0, .none, [], .none, .none, .none, .none⟩
  let tables (e : Capabilities.Entry) := F.core.caps.tables.modify 3 (·.set 4 e)
  let record (i : Objects.Item) (s : Objects.Slot) : Objects.Slot :=
    { s with record := (s.record.set i ⟨8, 1, 0⟩).set .capabilitySlots ⟨16, 5, 0⟩ }
  let one : Objects.PoolState :=
    ⟨⟨.allocated (.process R), 1, .zero⟩ :: List.replicate 7 ⟨.free, 1, .zero⟩, ⟨7, 1, 0⟩⟩
  let f := F.core.caps
  let pools := f.kernel.table.pools
  let holds := f.kernel.held.modify 3 fun h => { h with capabilitySlots := 5 }
  (F.createEndpoint R 0x1_0000 0x1_0003 4 false).map (·.1) =
    .ok { F with
      core.bound := some S :: List.replicate 7 none
      core.caps.tables := tables (entry .endpoint E), core.caps.kernel.held := holds
      core.caps.counts.endpoint := [1, 0, 0, 0, 0, 0, 0, 0]
      core.caps.kernel.audit.endpoint := ⟨1, 0⟩
      core.caps.kernel.table.pools.endpoint := one
      core.caps.kernel.table.pools.process :=
        { pools.process with slots := pools.process.slots.modify 3 (record .endpoints) } } ∧
  (F.createNotification R 0x1_0000 4 false).map (·.1) =
    .ok { F with
      core.caps.tables := tables (entry .notification N), core.caps.kernel.held := holds
      core.caps.counts.notification := [1, 0, 0, 0, 0, 0, 0, 0]
      core.caps.kernel.audit.notification := ⟨1, 0⟩
      core.caps.kernel.table.pools.notification := one
      core.caps.kernel.table.pools.process :=
        { pools.process with slots := pools.process.slots.modify 3 (record .notifications) } } ∧
  obs F [mk CHILD] (get fun s =>
      { s with core.caps := F.core.caps, core.ledger := F.core.ledger }) =
    .ok { F with
      core.links := [⟨none, none, none, some 1⟩, ⟨none, none, some 0, none⟩, .none,
        ⟨some 0, some 1, none, none⟩]
      core.alive := [true, true, false, true]
      core.processOf := [some P, some Q, none, none, none, none, none, some R]
      core.ready := [true, true, false, false, false, false, false, true]
      core.asids := [⟨true, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩]
      core.spaces := [some ⟨2, 1⟩, some ⟨3, 1⟩, none, some ⟨1, 1⟩]
      core.freeFrames := 28
      core.contexts := F.core.contexts.set 1
        (some (Context.Context.new 0x4020000000 0x4020200000)) } ∧
  obs F [mk CHILD] (get fun s =>
      let p := s.core.table.pools
      ([p.endpoint, p.notification, ⟨p.process.slots.take 1, p.process.counts⟩,
        ⟨p.thread.slots.take 1, p.thread.counts⟩], (s.core.caps.tables.getD 3 []).drop 6)) =
    .ok ([pools.endpoint, pools.notification, ⟨pools.process.slots.take 1, ⟨1, 3, 0⟩⟩,
      ⟨pools.thread.slots.take 1, ⟨5, 3, 0⟩⟩], (f.tables.getD 3 []).drop 6)

/-- A derivation `6@1` of `0@1` by R with every right, and `7@1` of that. -/
def derived : List Run := [der 0x1_0000 31 6, der 0x1_0006 1 7]

/-- The states that the test writes: slot 6 of the table of R at its last
generation, 2^48 - 1, whose close retires it; the path of `6@1` with 16
references, `MAX_DEPTH`; and a move of `6@1` to P that is pending. -/
def lastEntry : Run := fun s =>
  .ok { s with core.caps.tables :=
    (Capabilities.setGeneration s.core.caps.state R 6 0xFFFF_FFFF_FFFF).tables }
@[inherit_doc lastEntry] def deepen : Run := fun s =>
  .ok { s with core.caps.tables := s.core.caps.tables.modify 3 (·.modify 6 fun e =>
    { e with path := List.replicate 16 ⟨3, 1, 0, 1⟩ }) }
@[inherit_doc lastEntry] def moving : Run := fun s =>
  onCaps s (.reserve R 0x1_0006 1 .move P 2)

/-- For each error of the error table, and of a segment and an entry, the steps
of a case, a call by R or by the boot and its error. -/
def refusedCalls : List (List Run × Run × Error) :=
  let seg (offset file address memory flags : UInt64) : Run := fun s =>
    s.spawnSegment R ⟨offset, file, address, memory, flags⟩ false
  let grant (h m i : UInt64) : Run := fun s => s.spawnGrant R h m i false
  let ntOf (h i : UInt64) : Run := fun s => (notification h i s).map (·.1)
  let page (n : UInt64) : Segment := ⟨0, 4096, 0x4020000000 + 4096 * n, 4096, 5⟩
  let free : List Run := (List.range 8).flatMap fun i =>
    [ep 4, cl (0x1_0004 + 0x1_0000 * UInt64.ofNat i)]
  [([], st { CHILD with slotsAndMasks := 0x400_0005_0004 }, .reservedBits),
    ([], st { CHILD with slotsAndMasks := 0x1FF_0004_0004 }, .sameSlot),
    ([], st { CHILD with image := 4 }, .noImage), ([], st { CHILD with objectShares := 2 },
      .quotaExceeded), ([], ab, .notStaged), ([], ntOf 0x1_0000 16, .invalidSlot),
    ([], ntOf 0x1_0010 4, .invalidHandle), ([], ntOf 0x1_0004 4, .noCapability),
    ([], ntOf 0x2_0000 4, .staleHandle), ([], ntOf 0x1_0001 4, .wrongType),
    ([], ntOf 0x1_0002 4, .notOwnProcess), ([], ntOf 0x1_0000 2, .slotOccupied),
    ([], fun s => (s.acknowledge R).map (·.1), .invalidState),
    ([], fun s => (s.bootRoot 128 ROOT_PLAN 1000 false).map (·.1), .amountRejected),
    ([fun s => .ok (leaveAlive s 0)], ep 4, .processNotAlive),
    ([fun s => reap s P S 2], ntOf 0x1_0002 4, .staleReference),
    (derived, ntOf 0x1_0007 4, .permissionDenied),
    (derived ++ [rv 0x1_0006], ntOf 0x1_0006 4, .revocationPending),
    (derived ++ [moving], ntOf 0x1_0006 4, .transferPending),
    ([lastEntry, der 0x1_0000 1 6, cl 0xFFFF_FFFF_FFFF_0006], nt 6, .slotGenerationExhausted),
    ([fun s => .ok (setGenerations s .endpoint 18446744073709551615)] ++ free, ep 4,
      .poolExhausted), ([st CHILD], st CHILD, .staged),
    ([st CHILD], grant 0x1_0000 0 2, .invalidRights), ([st CHILD], grant 0x1_0000 1 0, .slotTaken),
    ([st FOUR], grant 0x1_0000 1 6, .grantsFull),
    ([der 0x1_0000 31 6, deepen, st CHILD], grant 0x1_0006 1 2, .depthExceeded),
    ([st CHILD], cm { CHILD with classAndCeiling := 0x0103 }, .invalidClass),
    ([st CHILD], cm { CHILD with amounts := ⟨0, 0, 5⟩ }, .invalidConfiguration),
    ([st CHILD], cm { CHILD with amounts := ⟨0, 31, 5⟩ }, .amountRejected),
    ([st CHILD], cm { CHILD with entry := 0x4020000001 }, .entryAlignment),
    ([st CHILD], cm { CHILD with entry := 0x4020001000 }, .entrySegment),
    ([st { CHILD with segments := [] }], cm CHILD, .noSegment),
    ([st { CHILD with pageShares := 0x1_0000_0010 }], cm CHILD, .imageShare),
    ([st CHILD, fun s => .ok (setAsids s (List.replicate 4 ⟨true, 1⟩))], cm CHILD,
      .asidsExhausted),
    ([st CHILD, fun s => .ok (setAsids s (List.replicate 4 ⟨false, 18446744073709551615⟩))],
      cm CHILD, .asidGenerationExhausted),
    ([st CHILD, fun s => .ok (setFree s 1)], cm CHILD, .outOfPages),
    ([st CHILD], seg 0 0 0x4020004000 0 6, .bounds),
    ([st CHILD], seg 1 100 0x4020004000 4096 6, .alignment),
    ([st CHILD], seg 0 100 0x4020004000 0xFFFF_FFFF_FFFF_F000 6, .overflow),
    ([st CHILD], seg 0 4096 0x4020004000 4096 7, .permissions),
    ([st CHILD], seg 16384 4096 0x4020004000 4096 5, .truncated),
    ([st CHILD], seg 0 4096 0x4020000000 4096 5, .overlap),
    ([st CHILD], seg 0 100 0x4020004000 0x8000 6, .privatePages),
    ([st { CHILD with segments := [page 0, page 1, page 2, page 3] }],
      seg 0 4096 0x4020004000 4096 5, .segmentsFull)]

/-- **CREA-R08, rejected.** Criterion: "for each error of the contract, a call
that gives it leaves every field compared before and after unchanged" and "a
creation of each kind that meets each fault-injection point leaves the state
from before it": a creation of each kind with an armed point is `InjectedFault`,
the caller keeps the state and the staging, and the same calls then succeed
without the point; and one call for each error of the error table but the two
that the tests of CREA-R07 and CREA-R10 give, and for each error of a segment
and of an entry, gives that error and leaves the state of before. The states
that no step gives here are written by the test. Feature:
`krepi.kernel.creation`. -/
def NoChangeRejected : Prop :=
  Refused .injectedFault [] (·.createEndpoint R 0x1_0000 0x1_0003 4 true) ∧
  Refused .injectedFault [] (·.createNotification R 0x1_0000 4 true) ∧
  Refused .injectedFault [st CHILD] (commitOnly · R RT CHILD true) ∧
  obs F [tried fun s => (s.createEndpoint R 0x1_0000 0x1_0003 4 true).map (·.1),
      tried fun s => (s.createNotification R 0x1_0000 4 true).map (·.1), st CHILD,
      tried fun s => (commitOnly s R RT CHILD true).map (·.1)] (result CHILD) =
    .ok (.child 0x1_0004 0x1_0005) ∧
  (∀ x ∈ refusedCalls,
    Refused x.2.2 x.1 x.2.1 ∧ obs F (x.1 ++ [tried x.2.1]) .ok = obs F x.1 .ok)

/-! ## CREA-R09: new objects and their identities -/

/-- The creation of 8 endpoints and the close of their only capabilities, those
of the slots 4 to 11 at the generation `g`, and then the same of 8 notifications
at the next generation. -/
def round (g : UInt64) : List Run :=
  let slots : List UInt64 := [4, 5, 6, 7, 8, 9, 10, 11]
  slots.map ep ++ slots.map (fun i => cl (0x1_0000 * g + i)) ++ slots.map nt ++
    slots.map fun i => cl (0x1_0000 * (g + 1) + i)

/-- **CREA-R09, accepted.** Criterion: "the frozen vectors of slot reuse and of
exhausted generations hold" and "three rounds of creating endpoints and
notifications and deleting their last capabilities leave the counts of the pools
and the usages as at the start": when the endpoints of the slots 0 and 2 of the
pool have been released, the next takes slot 0, the lowest, at generation 2, by
the handle `4@2`; an endpoint at the last generation, $2^{64} - 1$, retires its
slot, and the next takes slot 1; and after three rounds of 8 endpoints and 8
notifications both pools have 8 free slots and R uses none. Feature:
`krepi.kernel.creation`. -/
def IdentitiesAccepted : Prop :=
  obs F [ep 4, ep 5, ep 6, cl 0x1_0006, cl 0x1_0004] (fun s =>
      (endpoint 0x1_0000 0x1_0003 4 s).map fun (s, h) =>
        (h, slotOf s .endpoint 0, slotOf s .endpoint 2)) =
    .ok (0x2_0004, some ⟨2, some (.process R)⟩, some ⟨2, none⟩) ∧
  obs (setGenerations F .endpoint 18446744073709551615) [ep 4, cl 0x1_0004] (fun s =>
      (endpoint 0x1_0000 0x1_0003 4 s).map fun (s, h) =>
        (h, slotOf s .endpoint 1, s.core.table.counts .endpoint)) =
    .ok (0x2_0004, some ⟨18446744073709551615, some (.process R)⟩, ⟨6, 1, 1⟩) ∧
  obs F (round 1 ++ round 3 ++ round 5) (get fun s =>
      ([s.core.table.counts .endpoint, s.core.table.counts .notification],
        [itemOf s R .endpoints, itemOf s R .notifications, itemOf s R .capabilitySlots])) =
    .ok ([⟨8, 0, 0⟩, ⟨8, 0, 0⟩], [some ⟨8, 0, 0⟩, some ⟨8, 0, 0⟩, some ⟨16, 4, 0⟩])

/-- **CREA-R09, rejected.** Criterion: "a handle of a released object goes
stale": after the close of `4@1` it is `NoCapability`, and once slot 4 holds
another endpoint `StaleHandle`; when every slot of the pool of endpoints has
retired, while R uses none of its 8, a creation is `PoolExhausted`; and after a
round whose endpoints are not closed the ninth is `QuotaExceeded`. Feature:
`krepi.kernel.creation`. -/
def IdentitiesRejected : Prop :=
  Refused .noCapability [ep 4, cl 0x1_0004] (cl 0x1_0004) ∧
  Refused .staleHandle [ep 4, cl 0x1_0004, ep 4] (cl 0x1_0004) ∧
  (let retired : List Run := (List.range 8).flatMap fun i =>
     [ep 4, cl (UInt64.ofNat (0x1_0000 * (i + 1) + 4))]
   refusal (obs (setGenerations F .endpoint 18446744073709551615) retired (ep 4)) =
     some .poolExhausted ∧
   obs (setGenerations F .endpoint 18446744073709551615) retired (get fun s =>
       (s.core.table.counts .endpoint, itemOf s R .endpoints)) =
     .ok (⟨0, 0, 8⟩, some ⟨8, 0, 0⟩)) ∧
  Refused .quotaExceeded (round 1 ++ (round 3).take 8) (ep 12)

/-! ## CREA-R10: the boot of the root -/

/-- **CREA-R10, accepted.** Criterion: "after the boot, the record of the kernel
domain counts the root's pair, the root's limits and usages are those of the
rules for records of several values, its first capabilities are `0@1` and `1@1`
with their rights": the root is the process of the reserved slot 3 with the
thread of slot 7, both of the kernel domain, whose control usage of child
processes is 1; its limits are the 3 ordinary processes, the 8 endpoints and
notifications, the 16 slots, 128 committed pages and 64 private pages, of which
it uses the 3 of its segment for writing and the 16 of its stack; `0@1` holds it
and `1@1` its thread, with every right; and its thread has the class control and
every holding. The plans map its 30 pages after the copy of the lower kernel
set, and its context is that of its entry and of the end of its stack. With
`capability_slots` 2 it boots too. Feature: `krepi.kernel.creation`. -/
def RootBootsAccepted : Prop :=
  let first := [(0, held .process R 31), (1, held .thread RT 15)]
  (∃ s ∈ booted,
    slotOf s .process 3 = some ⟨1, some .kernel⟩ ∧ slotOf s .thread 7 = some ⟨1, some .kernel⟩ ∧
    s.core.table.kernel.get .childProcesses = ⟨0, 0, 1⟩ ∧
    items R s = [some ⟨3, 0, 0⟩, some ⟨8, 0, 0⟩, some ⟨8, 0, 0⟩, some ⟨16, 2, 0⟩,
      some ⟨128, 0, 0⟩, some ⟨64, 19, 0⟩] ∧
    tableOf s R = first ∧ budget RT s = (.control, .control, ⟨20, 50, 20⟩) ∧
    s.core.ledger.state.ledger.rootAdmitted = true ∧
    s.core.alive = [false, false, false, true] ∧
    s.core.contexts.getD 7 none = some (Context.Context.new 0x4000001000 0x4000200000)) ∧
  ((start 16).map fun s => (boot s).map fun (_, plans, r) =>
      (plans.length, plans.take 6 ++ plans.drop 30, r)) =
    some (.ok (31, [.cloneKernel, .map 0x4000000000 (.privatePage 0) .readOnly,
      .map 0x4000001000 (.bundle 4096) .readExecute,
      .map 0x4000002000 (.privatePage 1) .readWrite,
      .map 0x4000003000 (.privatePage 2) .readWrite,
      .map 0x4000004000 (.privatePage 3) .readWrite,
      .map 0x4000208000 (.bundle 32768) .readOnly], .root)) ∧
  ((start 2).map fun s => (boot s).map (tableOf ·.1 R)) = some (.ok first)

/-- **CREA-R10, rejected.** Criterion: "a record with one slot stops the boot
with `RootSlots`": with `capability_slots` 1 the boot is `RootSlots`; a second
boot is `AdmissionRejected` of the ledger and leaves the root as it is; and
after the boot a creation through `1@1`, the capability to its thread, is
`WrongType`, and through `0@1` it succeeds. Feature: `krepi.kernel.creation`. -/
def RootBootsRejected : Prop :=
  (start 1).map (refusal <| boot ·) = some (some .rootSlots) ∧
  booted.map (refusal <| boot ·) = some (some .amountRejected) ∧
  (booted.map fun s => refusal (notification 0x1_0001 4 s)) = some (some .wrongType) ∧
  (booted.map fun s => obs s [tried fun s => (boot s).map (·.1)] fun s =>
      (notification 0x1_0000 4 s).map (·.2)) = some (.ok 0x1_0004)

end Krepi.SpecTests.Creation
