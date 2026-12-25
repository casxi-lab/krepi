module

public import Krepi.Spec.Creation.Commit
public import Krepi.Spec.Creation.Witnesses.Staging

/-!
# Creation: witnesses of `spawn_commit`

Theorems that witness, on concrete states, that `spawn_commit` succeeds, with the
whole state that it leaves, that it gives each error of its row of the error table,
which of two errors decides when a call breaks two rules, that it makes again the
checks whose outcome can have changed since the staging, and the masks, the usage
and the plans of a child (`docs/domains/objects-capabilities/creation/contract.md`,
`Child processes`, `Initial capabilities`, `Quotas and admission` and `Errors`).
Every expected value is a literal worked out from the contract, never computed by
the specification; each is proved by evaluation.

The states are those of the witnesses of the staging. A commit takes three private
pages, two for writing and one for the stack. The slots 4 and 7 of the table of R
are for the child and its thread. A grant that no staging accepts is written
straight into the record.
-/

@[expose] public section

namespace Krepi.Spec.Creation.Witnesses

open Krepi.Spec.Objects (ObjectRef PoolState QuotaRecord)
open Krepi.Spec.Capabilities (Entry EntryRef)
open Krepi.Spec.BudgetLedger (PerClass)
open Krepi.Spec.Loader (Segment)

/-! ## The calls -/

/-- The decoding of the classes of the witnesses: 0 is background, 1 interactive and 2 control. -/
def DECODE : ClassDecoding := fun n =>
  if n = 0 then some .background else if n = 1 then some .interactive
  else if n = 2 then some .control else none

/-- The states in which R has staged the segments for reading the instructions and for writing,
with the shares of `held`, with grants, and with other shares. -/
def prepared (c : Core) (grants : List Grant := []) : State :=
  begun c [SEGMENT_RX, SEGMENT_RW] grants
@[inherit_doc prepared] def sharing (c : Core) (shares : Objects.Limits)
    (segments : List Segment := [SEGMENT_RX, SEGMENT_RW]) : State :=
  world c ⟨some { held segments [] with request.shares := shares }, none⟩

/-- The call of the thread `thread` of `creator`, in the state `s`, of `spawn_commit`; an argument
that a witness does not name is one with which the call succeeds: the class interactive with the
ceiling control, and the amounts 0, 12 and 3. -/
abbrev commit (s : State) (create : UInt64 := 65536) (entry : UInt64 := 0x4020000010)
    (classes : UInt64 := 0x0201) (amounts : PerClass UInt64 := ⟨0, 12, 3⟩)
    (creator : ObjectRef := R) (thread : ObjectRef := RT) : Except Error (State × Step) :=
  s.spawnCommit DECODE creator thread ⟨create, entry, classes, amounts⟩ 1000 false

/-- What a successful commit leaves in the fields that `f` reads. -/
abbrev leaves (r : Except Error (State × Step)) (f : Core → α) : Option α :=
  r.toOption.map fun x => f x.1.core

/-! ## Success -/

/-- The new child of the witnesses and its thread, in the lowest free slots. -/
def Q : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc Q] def T : ObjectRef := ⟨2, 1, 1⟩

/-- The process slots with P, Q and R, whose quota records are `r` for R and `q` for Q. -/
def withQ (r q : QuotaRecord) : PoolState :=
  ⟨[ROOTS (quota ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨8, 2, 0⟩ ⟨4, 0, 0⟩ ⟨8, 3, 0⟩ ⟨1, 1, 0⟩), ROOTS q,
    FREE, KERNELS r], ⟨1, 3, 0⟩⟩

/-- A capability at generation 1, with a path and without a child or a sibling. -/
def made (kind : Objects.Kind) (rights : UInt8) (object : ObjectRef) (path : List EntryRef) :
    Entry :=
  ⟨.usable, 1, 1, kind, rights, .clear, object, 0, .none, path, .none, .none, .none, .none⟩

/-- The state after the commit of Q: the table of Q has its two fixed slots, the grant of slot 7, a
child of R[0], and that of slot 2, the child of R[2] after P[0]; the thread of R has paid 115 ticks
of its dispatch, from 1210 to 1325, over the boundary at 1300, before it gave its amounts away; and
Q is the last child of R, after P. -/
def twoChildren : Core :=
  { parent with
    caps.kernel.table.pools.process :=
      withQ (quota ⟨3, 2, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 0⟩ ⟨8, 6, 0⟩ ⟨24, 0, 0⟩ ⟨48, 18, 0⟩ ⟨1, 1, 0⟩)
        (quota ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 4, 0⟩ ⟨100, 0, 0⟩ ⟨8, 3, 0⟩ ⟨1, 1, 0⟩)
    caps.kernel.table.pools.thread :=
      ⟨[ROOTS .zero, ROOTS .zero, FREE, FREE, FREE, FREE, FREE, KERNELS .zero], ⟨5, 3, 0⟩⟩
    caps.kernel.audit := ⟨⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨2, 0, 3⟩, ⟨4, 0, 3⟩, ⟨0, 0, 0⟩, ⟨6, 0, 18⟩]
    caps.tables :=
      [[{ ENTRY_P0 with next := ⟨1, 1, 2, 1⟩ }, ENTRY_P1] ++ List.replicate 6 EMPTY,
        [made .process 31 Q [⟨3, 1, 4, 1⟩], made .thread 15 T [⟨3, 1, 7, 1⟩],
          { made .process 3 P [⟨3, 1, 2, 1⟩] with previous := ⟨0, 1, 0, 1⟩ },
          EMPTY, EMPTY, EMPTY, EMPTY, made .process 5 R [⟨3, 1, 0, 1⟩]],
        UNUSED,
        [{ ENTRY_R0 with firstChild := ⟨1, 1, 7, 1⟩, lastChild := ⟨1, 1, 7, 1⟩ }, ENTRY_R1,
          { ENTRY_R2 with lastChild := ⟨1, 1, 2, 1⟩ }, ENTRY_R3,
          { made .process 31 Q [] with firstChild := ⟨1, 1, 0, 1⟩, lastChild := ⟨1, 1, 0, 1⟩ },
          EMPTY, EMPTY,
          { made .thread 15 T [] with firstChild := ⟨1, 1, 1, 1⟩, lastChild := ⟨1, 1, 1, 1⟩ }]]
    caps.counts := ⟨[3, 2, 0, 2], [2, 2, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [0], [0]⟩
    ledger.state.ledger.classes := ⟨⟨95, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    ledger.state.records :=
      [⟨.interactive, .control, ⟨0, 30, 10⟩, 0, 0, 0, none, .interactive, 0⟩,
        ⟨.control, .control, ⟨5, 12, 3⟩, 0, 3, 0, none, .control, 0⟩] ++
        List.replicate 5 .cleared ++
        [⟨.control, .control, ⟨15, 8, 7⟩, 95, 3, 115, none, .control, 0⟩]
    ledger.state.table.pools.thread :=
      ⟨[ROOTS .zero, ROOTS .zero, FREE, FREE, FREE, FREE, FREE, KERNELS .zero], ⟨5, 3, 0⟩⟩
    ledger.creator := [some 7, some 7, none, none, none, none, none, none]
    links := [⟨none, none, none, some 1⟩, ⟨none, none, some 0, none⟩, ⟨none, none, none, none⟩,
      ⟨some 0, some 1, none, none⟩]
    alive := [true, true, false, true]
    processOf := [some P, some Q, none, none, none, none, none, some R]
    ready := [true, true, false, false, false, false, false, true]
    dispatch := some ⟨RT, RT, 1325⟩
    asids := [⟨true, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩]
    spaces := [some ⟨2, 1⟩, some ⟨3, 1⟩, none, some ⟨1, 1⟩]
    freeFrames := 26 }

/-- `spawn_commit` gives the plan of the copy of the lower kernel set and the state with the child,
whose record keeps what was staged and has the cursor, and changes nothing else: for a creator with
one child, with both fixed slots and two grants, for the class control. A third child comes after
the last one, with the class, the ceiling and the amounts of its own call. And a creator that runs
on the context of another thread pays nothing. -/
theorem spawnCommitOk :
    (prepared { parent with dispatch := some ⟨RT, RT, 1210⟩ }
        [⟨65536, 5, 7⟩, ⟨65538, 3, 2⟩]).spawnCommit DECODE R RT
          ⟨65536, 0x4020000010, 0x0202, ⟨5, 12, 3⟩⟩ 1325 false =
        .ok (world twoChildren
          ⟨some (held [SEGMENT_RX, SEGMENT_RW] [⟨65536, 5, 7⟩, ⟨65538, 3, 2⟩]),
            some ⟨Q, 0x4020000010, 0, none⟩⟩, .plan .cloneKernel) ∧
      leaves ((world twoChildren ⟨some ⟨⟨5, 6, 0, 0, ⟨0, 0, 0, 0, 3⟩⟩,
            ⟨1, 12288, 8292, [SEGMENT_RX, SEGMENT_RW]⟩, []⟩, none⟩).spawnCommit DECODE R RT
          ⟨65536, 0x4020000000, 0x0100, ⟨0, 0, 5⟩⟩ 1400 false)
          (fun c => (c.links, c.ledger.state.recordAt 2)) =
        some ([⟨none, none, none, some 1⟩, ⟨none, none, some 0, some 2⟩, ⟨none, none, some 1, none⟩,
            ⟨some 0, some 2, none, none⟩],
          ⟨.background, .interactive, ⟨0, 0, 5⟩, 0, 4, 0, none, .background, 0⟩) ∧
      leaves ((prepared { parent with dispatch := some ⟨RT, S, 1010⟩ }).spawnCommit DECODE R RT
          ⟨65536, 0x4020000000, 0x0201, ⟨0, 12, 3⟩⟩ 1050 false)
          (fun c => (c.dispatch, c.ledger.state.ledger.classes)) =
        some (some ⟨RT, S, 1010⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩) := by decide +kernel

/-! ## The errors of the form of the arguments -/

/-- The commit whose result is `r` gives the error `e`. -/
abbrev CommitRefused (e : Error) (r : Except Error (State × Step)) : Prop := r = .error e

/-- Bit 16 and bit 63 of the packed class and ceiling; the class 3; the ceiling 3. -/
theorem spawnCommitInvalidClass :
    ∀ classes ∈ ([0x1_0201, 0x8000_0000_0000_0201, 0x0203, 0x0301] : List UInt64),
      CommitRefused .invalidClass (commit (prepared parent) (classes := classes)) := by
  decide +kernel

/-- The amount of the class is 0; an amount of control for the class interactive; and one of
interactive for the class background. -/
theorem spawnCommitInvalidConfiguration :
    CommitRefused .invalidConfiguration (commit (prepared parent) (amounts := ⟨0, 0, 3⟩)) ∧
      CommitRefused .invalidConfiguration (commit (prepared parent) (amounts := ⟨1, 12, 3⟩)) ∧
      CommitRefused .invalidConfiguration
        (commit (prepared parent) (classes := 0x0200) (amounts := ⟨0, 1, 3⟩)) := by decide +kernel

/-- An address of the segment of the instructions and 1, 2 and 3. -/
theorem spawnCommitEntryForm :
    ∀ entry ∈ ([0x4020000011, 0x4020000012, 0x4020000013] : List UInt64),
      CommitRefused .entryAlignment (commit (prepared parent) (entry := entry)) := by decide +kernel

/-! ## The errors of the lookups -/

/-- For `create` and for the source of a grant: a handle of a slot beyond the table, `8@1`; of a
slot that is empty, the source closed after its staging; of an earlier generation of a slot that
holds a capability again. And `create` is a capability to a thread. -/
theorem spawnCommitHandles :
    CommitRefused .invalidHandle (commit (prepared parent) (create := 65544)) ∧
      CommitRefused .invalidHandle (commit (prepared parent [⟨65544, 1, 2⟩])) ∧
      CommitRefused .noCapability (commit (prepared parent) (create := 65541)) ∧
      CommitRefused .noCapability (commit (prepared (shut 65538) [⟨65541, 1, 2⟩])) ∧
      CommitRefused .staleHandle (commit (prepared (refilled 65536 65536)) (create := 65541)) ∧
      CommitRefused .staleHandle (commit (prepared (refilled 65538 65536) [⟨65541, 1, 2⟩])) ∧
      CommitRefused .wrongType (commit (prepared parent) (create := 65537)) := by decide +kernel

/-- `create` names P, which has been reaped; the source of a grant names an endpoint that has been
released since its staging. -/
theorem spawnCommitStaleReference :
    CommitRefused .staleReference (commit (prepared (reaped [])) (create := 65538)) ∧
      CommitRefused .staleReference (commit (prepared (releasedEndpoint []) [⟨65541, 1, 2⟩])) := by
  decide +kernel

/-- `create` has every right but CREATE; the source of a grant has every right but GRANT, and has
GRANT and not CREATE, which the grant names. -/
theorem spawnCommitPermissionDenied :
    CommitRefused .permissionDenied
        (commit (prepared (after [derive 65536 15 5])) (create := 65541)) ∧
      CommitRefused .permissionDenied
        (commit (prepared (after [derive 65538 27 5]) [⟨65541, 1, 2⟩])) ∧
      CommitRefused .permissionDenied
        (commit (prepared (after [derive 65538 15 5]) [⟨65541, 16, 2⟩])) := by decide +kernel

/-- `create`, and the source of the second grant, is a capability of the subtree of a pending
revocation; and each is the source of a pending move. With `unmoved` no move is pending, and the
commit succeeds. -/
theorem spawnCommitPending :
    CommitRefused .revocationPending (commit (prepared (revoking 65536 31)) (create := 65541)) ∧
      CommitRefused .revocationPending
        (commit (prepared (revoking 65538 31) [⟨65536, 1, 2⟩, ⟨65541, 1, 3⟩])) ∧
      CommitRefused .transferPending (commit (prepared (moving 65536)) (create := 65541)) ∧
      CommitRefused .transferPending (commit (prepared (moving 65538) [⟨65541, 1, 2⟩])) ∧
      (commit (prepared (unmoved [0, 2]) [⟨65538, 1, 2⟩])).toOption.isSome = true := by
  decide +kernel

/-! ## The errors of the object state -/

/-- `create` has CREATE and names the child P. -/
theorem spawnCommitNotOwnProcess :
    CommitRefused .notOwnProcess (commit (prepared parent) (create := 65538)) := by decide +kernel

/-- R has no staged creation, and one whose commit has a plan in flight. -/
theorem spawnCommitNotStaged :
    CommitRefused .notStaged (commit (idle parent)) ∧
      CommitRefused .notStaged (commit (committing parent)) := by decide +kernel

/-- The plan has no segment. -/
theorem spawnCommitCapacity : CommitRefused .noSegment (commit fresh) := by decide +kernel

/-- The entry lies in the segment for reading, in that for writing, in none, and at the end of the
segment of the instructions, which holds the bytes before it. -/
theorem spawnCommitEntryState :
    CommitRefused .entrySegment
        (commit (begun parent [SEGMENT_R, SEGMENT_RX, SEGMENT_RW] []) (entry := 0x4020001000)) ∧
      CommitRefused .entrySegment (commit (prepared parent) (entry := 0x4020002000)) ∧
      CommitRefused .entrySegment (commit (prepared parent) (entry := 0)) ∧
      CommitRefused .entrySegment (commit (prepared parent) (entry := 0x4020001000)) := by
  decide +kernel

/-- `c` with slot `i` of the table of R retired, at the last generation. -/
def retiredAt (c : Core) (i : Nat) : Core := editEntry c 3 i fun _ =>
  { EMPTY with state := .retired, generation := 281474976710655, epoch := 1 }

/-- The slot for the child, and that for its thread, has been filled since the staging; and each of
them has retired. -/
theorem spawnCommitTargetSlots :
    CommitRefused .slotOccupied (commit (prepared (after [copy 65536 4]))) ∧
      CommitRefused .slotOccupied (commit (prepared (after [copy 65536 7]))) ∧
      CommitRefused .slotGenerationExhausted (commit (prepared (retiredAt parent 4))) ∧
      CommitRefused .slotGenerationExhausted (commit (prepared (retiredAt parent 7))) := by
  decide +kernel

/-! ## The errors of the quota and of the admission -/

/-- `parent` with another quota record of R. -/
def withQuota (r : QuotaRecord) : Core :=
  { parent with caps.kernel.table.pools.process := processes r }

/-- Since the staging, R has made two endpoints, a notification, or one committed page more than
its share leaves; and, as no step takes them away, R has no child process left, and one private
page fewer than the share. -/
theorem spawnCommitQuotaExceeded :
    CommitRefused .quotaExceeded (commit (prepared (endpoints parent [5, 6]))) ∧
      CommitRefused .quotaExceeded (commit (prepared (notifications parent [5]))) ∧
      CommitRefused .quotaExceeded
        (commit (prepared (after [.kernel (.count R .committedPages 25 .charge false)]))) ∧
      CommitRefused .quotaExceeded (commit (prepared (withQuota
        (quota ⟨3, 3, 0⟩ ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 4, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩ ⟨1, 1, 0⟩)))) ∧
      CommitRefused .quotaExceeded (commit (prepared (withQuota
        (quota ⟨3, 1, 0⟩ ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 4, 0⟩ ⟨124, 0, 0⟩ ⟨56, 49, 0⟩ ⟨1, 1, 0⟩)))) := by
  decide +kernel

/-- A segment of four pages for writing, as many as an image has private pages. -/
def FOUR_PAGES : Segment := ⟨8192, 100, 0x4020002000, 16384, 6⟩

/-- Four pages for writing and one of the stack: one more than the private pages of an image. -/
theorem spawnCommitPrivatePages :
    CommitRefused .privatePages (commit (begun parent [SEGMENT_RX, FOUR_PAGES] [])) := by
  decide +kernel

/-- The share of private pages is 0, and one page less than the three of the image. -/
theorem spawnCommitImageShare :
    CommitRefused .imageShare (commit (sharing parent ⟨0, 1, 2, 100, 0⟩)) ∧
      CommitRefused .imageShare (commit (sharing parent ⟨0, 1, 2, 100, 2⟩)) := by decide +kernel

/-- The state in which P, whose thread has the class interactive, has staged a creation with a
share of `loaded` private pages, with a quota that has room for it. -/
def byChild (loaded : UInt64) : State :=
  { sharing parent ⟨0, 1, 2, 100, loaded⟩ with
    core.caps.kernel.table.pools.process :=
      ⟨[ROOTS (quota ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 2, 0⟩ ⟨100, 0, 0⟩ ⟨16, 3, 0⟩ ⟨1, 1, 0⟩),
        FREE, FREE, KERNELS QUOTA_R], ⟨2, 2, 0⟩⟩
    records := (sharing parent ⟨0, 1, 2, 100, loaded⟩).records.reverse }

/-- The creator has the class interactive, and the child the class control, or the class
interactive with the ceiling control. -/
theorem spawnCommitClassAboveCreator :
    CommitRefused .classRejected (commit (byChild 8) (classes := 0x0202) (amounts := ⟨1, 12, 3⟩)
        (creator := P) (thread := S)) ∧
      CommitRefused .classRejected (commit (byChild 8) (creator := P) (thread := S)) := by
  decide +kernel

/-- The thread of R holds 20, 20 and 10: an amount of each class is one more, the others within. -/
theorem spawnCommitAmountBeyondHolding :
    CommitRefused .amountRejected
        (commit (prepared parent) (classes := 0x0202) (amounts := ⟨21, 12, 3⟩)) ∧
      CommitRefused .amountRejected (commit (prepared parent) (amounts := ⟨0, 21, 3⟩)) ∧
      CommitRefused .amountRejected (commit (prepared parent) (amounts := ⟨0, 12, 11⟩)) := by
  decide +kernel

/-! ## The errors of the shared capacity -/

/-- `c` when every free slot of the processes, or of the threads, has retired. -/
def fullProcesses (c : Core) : Core := { c with
  caps.kernel.table.pools.process.slots := c.caps.kernel.table.pools.process.slots.map fun s =>
    if s = FREE then ⟨.retired, 18446744073709551615, .zero⟩ else s }
@[inherit_doc fullProcesses] def fullThreads (c : Core) : Core := { c with
  caps.kernel.table.pools.thread.slots := c.caps.kernel.table.pools.thread.slots.map fun s =>
    if s = FREE then ⟨.retired, 18446744073709551615, .zero⟩ else s }

/-- `c` when every ASID is held, and when the free ones have reached the last generation. -/
def heldAsids (c : Core) : Core := { c with asids := List.replicate 4 ⟨true, 1⟩ }
@[inherit_doc heldAsids] def lastAsids (c : Core) : Core := { c with asids :=
  [⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 18446744073709551615⟩, ⟨false, 18446744073709551615⟩] }

/-- No free slot of a process, while R has two child processes left; and no free slot of a thread,
while a process has one. -/
theorem spawnCommitPoolExhausted :
    CommitRefused .poolExhausted (commit (prepared (fullProcesses parent))) ∧
      CommitRefused .poolExhausted (commit (prepared (fullThreads parent))) := by decide +kernel

/-- Every ASID is held; and the free ones have reached the last generation. -/
theorem spawnCommitAsids :
    CommitRefused .asidsExhausted (commit (prepared (heldAsids parent))) ∧
      CommitRefused .asidGenerationExhausted (commit (prepared (lastAsids parent))) := by
  decide +kernel

/-- One frame less than the three private pages, and none. -/
theorem spawnCommitOutOfPages :
    CommitRefused .outOfPages (commit (prepared { parent with freeFrames := 2 })) ∧
      CommitRefused .outOfPages (commit (prepared { parent with freeFrames := 0 })) := by
  decide +kernel

/-- The source of a grant has 16 live ancestors. -/
theorem spawnCommitDepthExceeded :
    CommitRefused .depthExceeded (commit (prepared deep [⟨65541, 1, 2⟩])) := by decide +kernel

/-! ## The order of the errors

Each part is a call that breaks the two rules that are named, with the error that decides. -/

/-- **The order of the form and of the lookups.** In turn, the error that decides and the other:
`InvalidClass`, `InvalidConfiguration`, `Entry` by its form and `InvalidHandle` of `create`, each
with the next; for `create`, `NoCapability`, `StaleHandle`, `WrongType` and `StaleReference`, each
with the next; `StaleReference` of `create` and `NoCapability` of a source, at the same place;
`NoCapability`, `StaleHandle` and `StaleReference` of a source, each with the next;
`StaleReference` of a source and `PermissionDenied` of `create`, by their places;
`PermissionDenied` and `RevocationPending` of `create`; `RevocationPending` of a source and
`NotOwnProcess`. Then `StaleReference` of `create` and `InvalidHandle` of a source, at the same
place; `PermissionDenied` of a source and `RevocationPending` of `create`; `RevocationPending` and
`TransferPending` of `create`; `TransferPending` of `create` and `RevocationPending` of a source,
at the same place; `RevocationPending` and `TransferPending` of a source; and `TransferPending` of
a source and `NotOwnProcess`. -/
theorem spawnCommitOrderToRights :
    CommitRefused .invalidClass
        (commit (prepared parent) (classes := 0x0301) (amounts := ⟨0, 0, 3⟩)) ∧
      CommitRefused .invalidConfiguration
        (commit (prepared parent) (entry := 2) (amounts := ⟨1, 12, 3⟩)) ∧
      CommitRefused .entryAlignment (commit (prepared parent) (create := 65544) (entry := 2)) ∧
      CommitRefused .noCapability (commit (prepared (shut 65536)) (create := 65541)) ∧
      CommitRefused .staleHandle (commit (prepared (refilled 65536 65537)) (create := 65541)) ∧
      CommitRefused .wrongType (commit (prepared (reaped [])) (create := 65539)) ∧
      CommitRefused .staleReference
        (commit (prepared (reaped []) [⟨65541, 1, 2⟩]) (create := 65538)) ∧
      CommitRefused .noCapability (commit (prepared (shut 65538) [⟨65541, 1, 2⟩])) ∧
      CommitRefused .staleHandle (commit (prepared
        (releasedEndpoint [copy 65536 6, close 65542, copy 65541 6]) [⟨65542, 1, 2⟩])) ∧
      CommitRefused .staleReference (commit
        (prepared (releasedEndpoint [derive 65536 15 6]) [⟨65541, 1, 2⟩]) (create := 65542)) ∧
      CommitRefused .permissionDenied (commit (prepared (revoking 65536 15)) (create := 65541)) ∧
      CommitRefused .revocationPending
        (commit (prepared (revoking 65536 31) [⟨65541, 1, 2⟩]) (create := 65538)) ∧
      CommitRefused .staleReference
        (commit (prepared (reaped []) [⟨65544, 1, 2⟩]) (create := 65538)) ∧
      CommitRefused .permissionDenied (commit (prepared
        (after [derive 65538 15 5, copy 65536 6, revoke 65536]) [⟨65541, 16, 2⟩])
          (create := 65542)) ∧
      CommitRefused .revocationPending
        (commit (prepared (after [copy 65536 5, MOVE, revoke 65536])) (create := 65541)) ∧
      CommitRefused .transferPending (commit (prepared
        (after [copy 65536 5, MOVE, copy 65538 6, revoke 65538]) [⟨65542, 1, 2⟩])
          (create := 65541)) ∧
      CommitRefused .revocationPending
        (commit (prepared (after [copy 65538 5, MOVE, revoke 65538]) [⟨65541, 1, 2⟩])) ∧
      CommitRefused .transferPending
        (commit (prepared (moving 65538) [⟨65541, 1, 2⟩]) (create := 65538)) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- **The order from the object state on.** In turn, the error that decides and the other:
`NotOwnProcess` and `NotStaged`; `NotOwnProcess`, `Capacity` and `Entry` by the segments, each with
the next; `Entry`, `SlotOccupied`, `QuotaExceeded`, `PrivatePages`, `ImageShare`,
`AdmissionRejected` of the scheduler and that of the ledger, `PoolExhausted` and `OutOfPages`, each
with the next. Then `SlotOccupied` of the slot for the child and `GenerationExhausted` of that for
its thread, and the reverse; `GenerationExhausted` and `QuotaExceeded`; `PoolExhausted` of the
threads and each error of the ASIDs; each of these and `OutOfPages`; and `OutOfPages` and
`DepthExceeded`. -/
theorem spawnCommitOrderFromState :
    CommitRefused .notOwnProcess (commit (idle parent) (create := 65538)) ∧
      CommitRefused .notOwnProcess (commit fresh (create := 65538)) ∧
      CommitRefused .noSegment (commit fresh (entry := 0x4020002000)) ∧
      CommitRefused .entrySegment
        (commit (prepared (after [copy 65536 4])) (entry := 0x4020002000)) ∧
      CommitRefused .slotOccupied (commit (prepared (endpoints parent [5, 7]))) ∧
      CommitRefused .quotaExceeded
        (commit (begun (endpoints parent [5, 6]) [SEGMENT_RX, FOUR_PAGES] [])) ∧
      CommitRefused .privatePages
        (commit (sharing parent ⟨0, 1, 2, 100, 3⟩ [SEGMENT_RX, FOUR_PAGES])) ∧
      CommitRefused .imageShare (commit (byChild 0) (classes := 0x0202) (amounts := ⟨1, 12, 3⟩)
        (creator := P) (thread := S)) ∧
      CommitRefused .classRejected
        (commit (byChild 8) (amounts := ⟨0, 31, 3⟩) (creator := P) (thread := S)) ∧
      CommitRefused .amountRejected
        (commit (prepared (fullProcesses parent)) (amounts := ⟨0, 21, 3⟩)) ∧
      CommitRefused .poolExhausted
        (commit (prepared (fullProcesses { parent with freeFrames := 0 }))) ∧
      CommitRefused .slotOccupied (commit (prepared (retiredAt (after [copy 65536 4]) 7))) ∧
      CommitRefused .slotGenerationExhausted
        (commit (prepared (retiredAt (after [copy 65536 7]) 4))) ∧
      CommitRefused .slotGenerationExhausted
        (commit (prepared (retiredAt (endpoints parent [5, 6]) 7))) ∧
      CommitRefused .poolExhausted (commit (prepared (heldAsids (fullThreads parent)))) ∧
      CommitRefused .poolExhausted (commit (prepared (lastAsids (fullThreads parent)))) ∧
      CommitRefused .asidsExhausted
        (commit (prepared (heldAsids { parent with freeFrames := 0 }))) ∧
      CommitRefused .asidGenerationExhausted
        (commit (prepared (lastAsids { parent with freeFrames := 0 }))) ∧
      CommitRefused .outOfPages
        (commit (prepared { deep with freeFrames := 0 } [⟨65541, 1, 2⟩])) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## The checks that the commit makes again -/

/-- A commit succeeds: the handles of the two new capabilities of the table of R. -/
abbrev handles (r : Except Error (State × Step)) : Option (UInt64 × UInt64) :=
  leaves r fun c => (c.handleAt R 4, c.handleAt R 7)

/-- `parent` when R has made a chain of two copies of the capability `h`, `5@1` and `6@1`, and has
called `revoke` on `5@1` as often as `n` says: once, and the revocation is pending; twice, and it
is complete and has deleted `6@1`. -/
def chain (h : UInt64) (n : Nat) : Core :=
  after ([copy h 5, copy 65541 6] ++ List.replicate n (revoke 65541))

/-- **`create`.** While an ancestor of the creation right that the commit names is being revoked,
the commit is refused; after that the capability is gone, and the same staging commits with another
one. When the capability is itself the target of the revocation, the same staging commits with it
as soon as the revocation is complete. -/
theorem commitRecheckCreate :
    CommitRefused .revocationPending (commit (prepared (chain 65536 1)) (create := 65542)) ∧
      CommitRefused .noCapability (commit (prepared (chain 65536 2)) (create := 65542)) ∧
      handles (commit (prepared (chain 65536 2))) = some (65540, 65543) ∧
      CommitRefused .revocationPending (commit (prepared (chain 65536 1)) (create := 65541)) ∧
      handles (commit (prepared (chain 65536 2)) (create := 65541)) = some (65540, 65543) := by
  decide +kernel

/-- **The two slots.** One of them is filled after the staging, and the commit is refused; it is
closed, and the same staging commits, with the second generation of that slot. -/
theorem commitRecheckSlots :
    CommitRefused .slotOccupied (commit (prepared (after [copy 65536 4]))) ∧
      handles (commit (prepared (after [copy 65536 4, close 65540]))) = some (131076, 65543) ∧
      CommitRefused .slotOccupied (commit (prepared (after [copy 65536 7]))) ∧
      handles (commit (prepared (after [copy 65536 7, close 65543]))) = some (65540, 131079) := by
  decide +kernel

/-- **The shares.** The share of endpoints is all that R has left; R makes an endpoint, and the
commit is refused; it closes the last capability to it, which releases it, and the same staging
commits, with which the limit of endpoints of R is 0. -/
theorem commitRecheckShares :
    CommitRefused .quotaExceeded (commit (sharing (endpoints parent [5]) ⟨0, 2, 2, 100, 8⟩)) ∧
      leaves (commit (sharing (run (endpoints parent [5]) [close 65541]) ⟨0, 2, 2, 100, 8⟩))
          (·.caps.kernel.table.pools.process) =
        some (withQ
          (quota ⟨3, 2, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨8, 6, 0⟩ ⟨24, 0, 0⟩ ⟨48, 18, 0⟩ ⟨1, 1, 0⟩)
          (quota ⟨0, 0, 0⟩ ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 2, 0⟩ ⟨100, 0, 0⟩ ⟨8, 3, 0⟩ ⟨1, 1, 0⟩)) := by
  decide +kernel

/-- **The source of a grant.** While an ancestor of the source is being revoked, the commit is
refused; after that the source is gone, for this commit and for every other of the same staging; R
discards the staging, stages the grant from another source and commits. When the source is itself
the target of the revocation, the same staging commits as soon as the revocation is complete. -/
theorem commitRecheckGrantSource :
    CommitRefused .revocationPending (commit (prepared (chain 65538 1) [⟨65542, 1, 2⟩])) ∧
      CommitRefused .noCapability (commit (prepared (chain 65538 2) [⟨65542, 1, 2⟩])) ∧
      (prepared (chain 65538 2) [⟨65542, 1, 2⟩]).spawnAbort R false = .ok (idle (chain 65538 2)) ∧
      handles (commit (prepared (chain 65538 2) [⟨65538, 1, 2⟩])) = some (65540, 65543) ∧
      CommitRefused .revocationPending (commit (prepared (chain 65538 1) [⟨65541, 1, 2⟩])) ∧
      handles (commit (prepared (chain 65538 2) [⟨65541, 1, 2⟩])) = some (65540, 65543) := by
  decide +kernel

/-! ## The masks, the usage and the plans -/

/-- What the commit of R, the root after its boot, with tables of 3 slots of which it has closed
one, leaves of the child for the masks `process` and `thread`: the table of the child, and the
numbers of the capabilities to the child and to its thread. -/
def fixedSlots (process thread : UInt64) : Option (List Entry × Nat × Nat) :=
  let request : Request := ⟨1, 2, process, thread, ⟨0, 0, 0, 0, 3⟩⟩
  leaves (commit (world (run (short booted 3) [close 65537])
      ⟨some { held [SEGMENT_RX, SEGMENT_RW] [] with request }, none⟩)) fun c =>
    (c.caps.tables.getD 0 [], c.caps.counts.process.getD 0 0, c.caps.counts.thread.getD 0 0)

/-- **The masks.** The table of the child has exactly the fixed slots whose mask is not 0, each
with the rights of its mask and without a badge, a child of the capability of the creator; so the
child has CREATE on its own process with the mask 31 and not with 15. The child, and its thread,
has one capability more when its own mask is not 0. A table of 3 slots is the shortest in which a
commit succeeds. -/
theorem masksFilled :
    fixedSlots 0 0 = some ([EMPTY, EMPTY, EMPTY], 1, 1) ∧
      fixedSlots 31 0 = some ([made .process 31 P [⟨3, 1, 1, 2⟩], EMPTY, EMPTY], 2, 1) ∧
      fixedSlots 0 15 = some ([EMPTY, made .thread 15 S [⟨3, 1, 2, 1⟩], EMPTY], 1, 2) ∧
      fixedSlots 15 3 = some ([made .process 15 P [⟨3, 1, 1, 2⟩], made .thread 3 S [⟨3, 1, 2, 1⟩],
        EMPTY], 2, 2) := by decide +kernel

/-- **The usage.** After a commit with the shares 1 child process, which with the child is all that
R has left, 1 endpoint, 2 notifications, 100 committed pages and 8 private pages: the limits of R
are less by the shares, and those of the child are the shares, its table and its page tables; R
uses one child process and two capability slots more, the child its three private pages and two
slots, as many as their filled entries, and nothing is used by the control class. The free frames
are less by three, and the thread of R holds less by what that of the child holds. -/
theorem commitUsageFields :
    leaves (commit (sharing parent ⟨1, 1, 2, 100, 8⟩)) (·.caps.kernel.table.pools.process) =
        some (withQ (quota ⟨2, 2, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 0⟩ ⟨8, 6, 0⟩ ⟨24, 0, 0⟩ ⟨48, 18, 0⟩ ⟨1, 1, 0⟩)
          (quota ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 2, 0⟩ ⟨100, 0, 0⟩ ⟨8, 3, 0⟩ ⟨1, 1, 0⟩)) ∧
      leaves (commit (sharing parent ⟨1, 1, 2, 100, 8⟩)) (fun c =>
          ([3, 1].map c.caps.state.filledIn, c.freeFrames,
            [7, 1].map fun t => (c.ledger.state.recordAt t).holdings)) =
        some ([6, 2], 26, [⟨20, 8, 7⟩, ⟨0, 12, 3⟩]) := by
  decide +kernel

/-- What the first `n` calls of `acknowledge` for `p` give, as far as they succeed. -/
def acknowledged (s : State) (p : ObjectRef) : Nat → List Step
  | 0 => []
  | n + 1 => match s.acknowledge p with
    | .ok (s', step) => step :: acknowledged s' p n
    | .error _ => []

/-- **The plans of a commit.** With the segment of the instructions, that for reading and that for
writing, whose bytes of the file end in its first page: the copy of the lower kernel set, the pages
of the segments in their order, the bytes of the first page for writing before its mapping, and the
page of the stack; then the seventh `acknowledge` gives the handles of the two capabilities, and
another one is refused. -/
theorem commitPlansInOrder :
    (commit (begun parent [SEGMENT_RX, SEGMENT_R, SEGMENT_RW] [])).toOption.map
        (fun (s, step) => step :: acknowledged s R 8) =
      some [.plan .cloneKernel, .plan (.map 0x4020000000 (.bundle 12288) .readExecute),
        .plan (.map 0x4020001000 (.bundle 16384) .readOnly), .plan (.copy 20480 0 100),
        .plan (.map 0x4020002000 (.privatePage 0) .readWrite),
        .plan (.map 0x4020003000 (.privatePage 1) .readWrite),
        .plan (.map 0x402000F000 (.privatePage 2) .readWrite), .child 65540 65543] := by
  decide +kernel

end Krepi.Spec.Creation.Witnesses
