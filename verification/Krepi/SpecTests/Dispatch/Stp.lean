module

public import Krepi.Spec.Dispatch.Results
public import Krepi.Spec.Dispatch.Stops
public import Krepi.Spec.Loader.Validate
public import Krepi.SpecTests.Dispatch.Builder

/-!
# Dispatch: specification tests

The specification tests of the requirements DISP-R01 to DISP-R08 of
`docs/domains/runtime-sdk/dispatch/requirements.md`, for each one input or more
that the specification must accept, with the result that it must give, and some
that it must reject, with the error or the outcome that it must give. Each test is
a proposition on concrete values, and a theorem below
`Krepi.Proofs.Dispatch.Stp` proves it. Each but the two of DISP-R07 instantiates
the criterion of its requirement, the sentence that begins "The criterion:", and
its docstring quotes the words that it instantiates; the two of DISP-R07 are of the
first step of the return, on the model of the stops. The tests of DISP-R09 to
DISP-R12 are in `Krepi.SpecTests.Loader.Stp`.

The expected results are literals written from the requirements and the contract:
operations, values of registers, statuses, errors, handles, ledgers and saved
contexts. None is computed by the specification. The calls run on the table and
the state of `Krepi.SpecTests.Dispatch.Builder`, whose numbers and registers are
placeholders of the ABI inventory.

A refused call gives a status or an error and no state, by the types of `syscall`
and of the entries of the capabilities component, so the parts of the criteria
that a refused call changes nothing need no comparison of states here. The
criteria of DISP-R06 to DISP-R08 are of `dispatch::entry`, `resume` and
`compose_return`, which compose other components and are open obligations of the
contract. Their tests instantiate what the models of the results and of the stops
state (`Krepi.Spec.Dispatch.Results`, `Krepi.Spec.Dispatch.Stops`), and the
docstrings name the parts that belong to those entries.
-/

@[expose] public section

namespace Krepi.SpecTests.Dispatch

open Krepi.Spec.Dispatch
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (State)
open Krepi.Spec.Context (Context Bounds)
open Krepi.Spec.Loader (Boot Limits Plan Segment Step validate)
open Krepi.Spec.BudgetLedger (Composed)
open Krepi.Spec.BudgetLedger.ComposedWitnesses (s4 recordOf)

/-! ## Values -/

/-- $2^{64} - 1$ and $2^{63}$. -/
def MAX : UInt64 := 0xFFFF_FFFF_FFFF_FFFF
@[inherit_doc MAX] def HIGH : UInt64 := 0x8000_0000_0000_0000

/-- The registers of a call without arguments: 0 in `x0` to `x5`, and the values of
`x6`, `x7` and `x8`. -/
def bare (x6 x7 x8 : UInt64) : Registers := ⟨argsOf [], x6, x7, x8⟩

/-- The error of a result, none for one that is accepted. -/
def errorOf : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-! ## DISP-R01: operation numbers and versions -/

/-- **DISP-R01, accepted.** Criterion: "every operation of the ABI inventory is
reached through its number with the version 1", in the default image and in a test
build: the 31 operations of the contract in the order of its table; "and a
diagnostic number with a row of the test build reaches its operation there". The
tables meet the premises of the statements about `syscall`, and only that of the test
build has a diagnostic row. -/
def NumbersAccepted : Prop :=
  IMAGE.WellFormed ∧ IMAGE.NoDiagnostic ∧ TEST_BUILD.WellFormed ∧ ¬ TEST_BUILD.NoDiagnostic ∧
    (∀ t ∈ [IMAGE, TEST_BUILD],
      INVENTORY.map (fun (n, _, _) => (syscall t 0 (bare 0 1 n)).map Call.operation) =
        [Operation.copy, .derive, .close, .revoke, .call, .receive, .reply, .signal, .wait, .sleep,
          .waitSetAdd, .waitSetRemove, .waitSetWait, .yield, .createEndpoint, .createNotification,
          .spawnBegin, .spawnSegment, .spawnGrant, .spawnCommit, .spawnAbort, .reserve, .commit,
          .decommit, .mprotect, .release, .exit, .kill, .query, .reap, .watch].map
            fun o => .ok (Op.kernel o)) ∧
    syscall TEST_BUILD 0 ⟨argsOf [7], 0, 1, 0x8000⟩ = .ok ⟨.probe, [7]⟩

/-- **DISP-R01, rejected.** Criterion: "the version 0, of the prototype, and every
other version are refused", here 0, 2, $2^{32}$, $2^{32} + 1$ and $2^{64} - 1$ with
the first and the last number, "and every diagnostic number is refused in the default
image", here both ends of the range, the first of which is the number of the row of
the test build, and the number after it, as the property `DiagnosticRefused` states of
all. A test build refuses the diagnostic numbers without a row, both images 0 and the
numbers beside those of rows; and a table that also served a version 2 would still
accept only the rows of the version 1. That "a number is never reused" is a rule of
the inventory; a table with two rows of one number is not well formed. -/
def NumbersRejected : Prop :=
  (∀ x7 ∈ [0, 2, 0x1_0000_0000, 0x1_0000_0001, MAX], ∀ n ∈ [0x0001, 0x7FFF],
      syscall IMAGE 0 (bare 0 x7 n) = .error .unsupportedVersion) ∧
    (∀ n ∈ [0x8000, 0x8001, 0xFFFF],
      syscall IMAGE 0 (bare 0 1 n) = .error .unsupportedOperation) ∧
    (∀ n ∈ [0x8001, 0xFFFF],
      syscall TEST_BUILD 0 (bare 0 1 n) = .error .unsupportedOperation) ∧
    (∀ t ∈ [IMAGE, TEST_BUILD], ∀ n ∈ [0, 0x001F, 0x7FFE],
      syscall t 0 (bare 0 1 n) = .error .unsupportedOperation) ∧
    [1, 2].map (fun x7 => errorOf (syscall (⟨2, 0x001F, [], .probe⟩ :: IMAGE) 0
        (bare 0 x7 0x001F))) =
      [some .unsupportedOperation, some .unsupportedVersion] ∧
    ¬ Table.WellFormed (⟨1, 0x0003, [], .probe⟩ :: IMAGE)

/-! ## DISP-R02: rejection -/

/-- **DISP-R02, accepted.** Criterion: "a call for each row of the table of
rejection of the contract gets its result", here its last row, a number with a row
of the version 1: the checks of `x6` and of the unused registers, and then the
operation. A call with `x6` 1 alone wrong, or an unused register, is refused with
`INVALID_ARGUMENT`, so it has passed the checks of the immediate, the version and
the number. "The results of random registers equal those of an independent model of
the table" is a property test of the host; the rules of `syscall`
(`Krepi.SpecProperties.Dispatch.Rules`) state the table for all registers. -/
def RejectionsAccepted : Prop :=
  syscall IMAGE 0 (bare 0 1 0x0003) = .ok ⟨.kernel .close, [0]⟩ ∧
    syscall IMAGE 0 (bare 1 1 0x0003) = .error .invalidArgument ∧
    syscall IMAGE 0 ⟨argsOf [0, 1], 0, 1, 0x0003⟩ = .error .invalidArgument ∧
    syscall TEST_BUILD 0 (bare 1 1 0x8000) = .error .invalidArgument

/-- **DISP-R02, rejected.** Criterion: "a call for each row of the table of
rejection of the contract gets its result", its first seven rows in their order: the
immediates 1 and `0xFFFF`, whatever `x7` and `x8` hold; a version other than 1,
whatever `x8` holds; a bit of bits 16 to 63 of `x8` over a number with a row, and all
of them; the number 0; a production number without a row; a diagnostic number in the
default image; and one without a row in a test build. "A call that breaks two of the
checks gets the error of the earlier": a wrong immediate comes before a wrong
version, a wrong version before a wrong number, and a wrong number before an `x6`
other than 0. -/
def RejectionsRejected : Prop :=
  (∀ i ∈ [1, 0xFFFF], ∀ x7 ∈ [1, 0], ∀ x8 ∈ [0x0003, 0],
      syscall IMAGE i (bare 0 x7 x8) = .error .unsupportedOperation) ∧
    (∀ x7 ∈ [0, MAX], ∀ x8 ∈ [0x0003, 0x1_0003, 0, 0x001F, 0x8001],
      syscall IMAGE 0 (bare 0 x7 x8) = .error .unsupportedVersion) ∧
    ∀ x6 ∈ [0, 1],
      (∀ x8 ∈ [0x1_0003, 0x1_0000_0003, 0x8000_0000_0000_0003, MAX],
        syscall IMAGE 0 (bare x6 1 x8) = .error .unsupportedOperation) ∧
      syscall IMAGE 0 (bare x6 1 0) = .error .unsupportedOperation ∧
      syscall IMAGE 0 (bare x6 1 0x001F) = .error .unsupportedOperation ∧
      syscall IMAGE 0 (bare x6 1 0x8001) = .error .unsupportedOperation ∧
      syscall TEST_BUILD 0 (bare x6 1 0x8001) = .error .unsupportedOperation

/-! ## DISP-R03: reserved and unused registers -/

/-- **DISP-R03, accepted.** Criterion: "the same call with these registers 0 reaches
its operation": for each operation, with $2^{64} - 1$ in every register that it uses,
and with a value of its own in each, the values as they are and in the order of the
arguments, also of a row that takes them from other registers in another order. -/
def RegistersAccepted : Prop :=
  syscall (⟨1, 0x001F, [5, 0, 3], .probe⟩ :: IMAGE) 0 ⟨#v[11, 0, 0, 14, 0, 16], 0, 1, 0x001F⟩ =
      .ok ⟨.probe, [16, 11, 14]⟩ ∧
  ∀ row ∈ INVENTORY, ∀ values ∈ [List.replicate 6 MAX, [11, 12, 13, 14, 15, 16]],
    syscall IMAGE 0 ⟨argsOf (values.take row.2.1), 0, 1, row.1⟩ =
      .ok ⟨.kernel row.2.2, values.take row.2.1⟩

/-- **DISP-R03, rejected.** Criterion: "for each operation of the dispatch table,
`x6` and each unused argument register with 1, $2^{63}$ and $2^{64} - 1$ give
`INVALID_ARGUMENT`", each on a call whose used registers hold 5 and whose other
registers are 0. That `x6` comes before the unused registers, and these in ascending
order, shows in no result, since each gives the same status. -/
def RegistersRejected : Prop :=
  ∀ row ∈ INVENTORY, ∀ v ∈ [1, HIGH, MAX],
    syscall IMAGE 0 ⟨argsOf (List.replicate row.2.1 5), v, 1, row.1⟩ =
        .error .invalidArgument ∧
      ∀ i : Fin 6, row.2.1 ≤ i.val →
        syscall IMAGE 0 ⟨(argsOf (List.replicate row.2.1 5)).set i v, 0, 1, row.1⟩ =
          .error .invalidArgument

/-! ## DISP-R04: the order of errors -/

/-- The start of the image window, `0x40_2000_0000`; the guard of the limits `L`,
`0x40_201F_B000`; and $2^{64} - 4096$. -/
def B : UInt64 := 0x40_2000_0000
@[inherit_doc B] def G : UInt64 := 0x40_201F_B000
@[inherit_doc B] def M : UInt64 := 0xFFFF_FFFF_FFFF_F000

/-- The limits: a window of 512 pages, 8 segments, 64 private pages and a stack of 4
pages; 40 private pages of the root, and 1,000 pages and 100 entries of the bundle.
The facts of a boot that meet them exactly, with the 4 tables of that window. -/
def L : Limits := ⟨512, 8, 64, 4, 40, 1000, 100⟩
@[inherit_doc L] def BOOT : Boot := ⟨92, 4, 40, 1000, 100⟩

/-- The plan of an image of 8,192 bytes with the segments `ss`, and its RX segment of
one page. -/
def image (ss : List Segment) : Option Plan := some ⟨0, 0, 8192, ss⟩
@[inherit_doc image] def S : Segment := ⟨4096, 4096, B, 4096, 5⟩

/-- The errors of calls of `syscall`, each an immediate and its registers, and of steps
of `validate`, each with its plan and its limits; none for one that is accepted. -/
def decoded (l : List (UInt16 × Registers)) : List (Option Status) :=
  l.map fun (i, r) => errorOf (syscall IMAGE i r)
@[inherit_doc decoded] def validated (l : List (Option Plan × Step × Limits)) :
    List (Option Krepi.Spec.Loader.Error) := l.map fun (p, s, l) => errorOf (validate p s l)

/-- **DISP-R04, accepted.** Criterion: "for each pair of consecutive checks of the
dispatch and of the loading component", the call that breaks the later check of the
pair alone, with the error of that check, for the pairs of `ErrorOrderRejected` in
the same order: the three of `syscall`, the eight of a segment step, the three of a
commit step and the three of the step `Limits`. And a `derive` with a mask that is
well formed, through a handle that names no capability, gets the error of the
handle. -/
def ErrorOrderAccepted : Prop :=
  decoded [(0, bare 0 0 3), (0, bare 0 1 0), (0, bare 1 1 3)] =
    [some .unsupportedVersion, some .unsupportedOperation, some .invalidArgument] ∧
  validated [(image [], .segment ⟨1, 0, B, 4096, 6⟩, L),
      (image [], .segment { S with address := M }, L),
      (image [], .segment { S with flags := 7 }, L),
      (image [], .segment { S with address := G }, L),
      (none, .segment S, L), (image [S], .segment S, L),
      (image [S], .segment { S with address := B + 4096 }, { L with imageSegments := 1 }),
      (image [S], .segment ⟨0, 0, B + 4096, 8192, 6⟩, { L with imagePrivatePages := 1 }),
      (none, .commit B, L), (image [S], .commit (B + 4096), L),
      (image [S], .commit B, { L with imagePrivatePages := 3 }),
      (none, .limits { BOOT with tables := 3 }, L),
      (none, .limits { BOOT with rootPrivatePages := 41 }, L),
      (none, .limits { BOOT with bundlePages := 1001 }, L)] =
    [some .alignment, some .overflow, some .permissions, some .bounds, some .notStaged,
      some .overlap, some .capacity, some .privatePages, some .notStaged, some .entry,
      some .privatePages, some .windowTables, some .rootPrivatePages, some .bundleLimits] ∧
  answers START [(C, .derive, [h 4 1, 1, 5, 0])] = [.error .noCapability]

/-- **DISP-R04, rejected.** Criterion: "for each pair of consecutive checks of the
dispatch and of the loading component, a call that breaks both gets the error of the
earlier": the pairs of `ErrorOrderAccepted` in the same order, but those of checks
that give one error or that cannot both fail, whose order shows in no result; then the
segment of `loader-6`, whose addition exceeds 64 bits and whose range lies outside the
window. "A call that breaks a check of the dispatch and one of its operation gets the
error of the dispatch": a `derive` with the mask 0 through an empty slot, with the
version 0 and with `x6` 1, and a `kill` through that slot with an unused register set.
"And a malformed mask with a handle that names no capability gets the error of the
mask". -/
def ErrorOrderRejected : Prop :=
  decoded [(1, bare 0 0 3), (0, bare 0 0 0), (0, bare 1 1 0)] =
    [some .unsupportedOperation, some .unsupportedVersion, some .unsupportedOperation] ∧
  validated [(image [], .segment ⟨1, 0, B + 1, 0, 6⟩, L),
      (image [], .segment { S with address := M + 1 }, L),
      (image [], .segment { S with address := M, flags := 7 }, L),
      (image [], .segment { S with address := G, flags := 7 }, L),
      (none, .segment { S with address := G }, L),
      (image [S], .segment { S with offset := 8192 }, L),
      (image [S], .segment S, { L with imageSegments := 1 }),
      (image [S], .segment ⟨0, 0, B + 4096, 8192, 6⟩,
        { L with imageSegments := 1, imagePrivatePages := 1 }),
      (none, .commit (B + 1), L), (image [], .commit B, L),
      (image [S], .commit (B + 4096), { L with imagePrivatePages := 3 }),
      (none, .limits { BOOT with tables := 3 }, { L with imagePrivatePages := 3 }),
      (none, .limits { BOOT with tables := 3, rootPrivatePages := 41 }, L),
      (none, .limits { BOOT with rootPrivatePages := 41, bundlePages := 1001 }, L),
      (image [], .segment { S with address := M }, L)] =
    [some .bounds, some .alignment, some .overflow, some .permissions, some .bounds,
      some .truncated, some .overlap, some .capacity, some .entry, some .capacity, some .entry,
      some .invalidConfiguration, some .windowTables, some .rootPrivatePages, some .overflow] ∧
  [⟨argsOf [h 4 1, 0, 5, 0], 0, 0, 0x0002⟩, ⟨argsOf [h 4 1, 0, 5, 0], 1, 1, 0x0002⟩,
      request .kill [h 4 1, 1]].map (fun r => (call START C r).2) =
    [.refused .unsupportedVersion, .refused .invalidArgument, .refused .invalidArgument] ∧
  answers START [(C, .derive, [h 4 1, 0, 5, 0])] = [.error .invalidRights]

/-! ## DISP-R05: rights of the operations -/

/-- **DISP-R05, accepted.** Criterion: "a capability derived with OBSERVE alone
queries a process" and "one with CONTROL alone kills a process": C derives both from
`2@1`, and each passes the lookup of its operation. So do a query with a capability
without CONTROL and a kill with one without OBSERVE, whatever else they hold; REVOKE
alone revokes, and `close`, which needs no right, closes the one with OBSERVE alone. The
rights of all 31 operations are the witness `rightsOfOperations`
(`Krepi.Spec.Dispatch.Witnesses`). -/
def RightsAccepted : Prop :=
  answers START [(C, .derive, [h 2 1, 1, 4, 0]), (C, .query, [h 4 1, 0]),
      (C, .derive, [h 2 1, 2, 5, 0]), (C, .kill, [h 5 1]),
      (C, .derive, [h 2 1, 29, 6, 0]), (C, .query, [h 6 1, 0]),
      (C, .derive, [h 2 1, 30, 7, 0]), (C, .kill, [h 7 1]),
      (C, .derive, [h 2 1, 8, 0, 0]), (C, .revoke, [h 0 1]), (C, .close, [h 4 1])] =
    [.handle (h 4 1), .passed, .handle (h 5 1), .passed, .handle (h 6 1), .passed,
      .handle (h 7 1), .passed, .handle (h 0 1), .done, .done]

/-- **DISP-R05, rejected.** Criterion: "a call that passes the checks before the
rights, through a capability with fewer rights than its operation needs, is refused
with `PermissionDenied`": the capability with OBSERVE alone "neither kills nor
revokes" the process and derives nothing; the one with CONTROL alone "does not query
it", "and no value of another register supplies the right", here the selectors 0, 1
and $2^{64} - 1$; "GRANT and REVOKE imply no other right"; and neither does every right
but the one that the operation needs. "And the same value of a handle in another
process names a slot of that process's table": `2@1` of O, whose table is empty. -/
def RightsRejected : Prop :=
  answers START [(C, .derive, [h 2 1, 1, 4, 0]), (C, .kill, [h 4 1]), (C, .revoke, [h 4 1]),
      (C, .derive, [h 4 1, 1, 0, 0]), (C, .derive, [h 2 1, 2, 5, 0]), (C, .query, [h 5 1, 0]),
      (C, .query, [h 5 1, 1]), (C, .query, [h 5 1, MAX])] =
    [.handle (h 4 1), .error .permissionDenied, .error .permissionDenied,
      .error .permissionDenied, .handle (h 5 1), .error .permissionDenied,
      .error .permissionDenied, .error .permissionDenied] ∧
  answers START [(C, .derive, [h 2 1, 12, 6, 0]), (C, .query, [h 6 1, 0]), (C, .kill, [h 6 1]),
      (C, .derive, [h 2 1, 30, 4, 0]), (C, .query, [h 4 1, 0]), (C, .derive, [h 2 1, 29, 5, 0]),
      (C, .kill, [h 5 1])] =
    [.handle (h 6 1), .error .permissionDenied, .error .permissionDenied, .handle (h 4 1),
      .error .permissionDenied, .handle (h 5 1), .error .permissionDenied] ∧
  answers START [(O, .query, [h 2 1, 0]), (O, .kill, [h 2 1]), (O, .close, [h 2 1])] =
    [.error .noCapability, .error .noCapability, .error .noCapability]

/-! ## DISP-R06: results and no change on failure -/

/-- The bounds of a window with the code range `0x1000_0000+0x1000` and the stack range
`0x1000_3000+0x1000`, and a placeholder of the code of `OK`. -/
def BOUNDS : Bounds := ⟨0x1000_0000, 0x1000, 0x1000_3000, 0x1000⟩
@[inherit_doc BOUNDS] def OK : UInt64 := 0x4F

/-- A saved context with the values `x0` to `x5`, `x6` 0, the version 1 in `x7`, `n` in
`x8`, `elr` the address `pc`, and a value of its own in every other field. -/
def saved (x0 x1 x2 x3 x4 x5 n pc : UInt64) : Context :=
  ⟨#v[x0, x1, x2, x3, x4, x5, 0, 1, n, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
      35, 36, 37, 38, 39, 40, 41],
    0x1000_3FF0, pc, 0x2000_0340, 0x1234, 0x5678,
    Vector.ofFn fun i => BitVec.ofNat 128 (0xABC0 + i.val), 0x40_0000, 0x10⟩

/-- The saved context of a `derive` of C from `3@1` with OBSERVE into slot 5, after its
`SVC` at `0x1000_0100`, with other values in the registers that the call does not
reset. -/
def DERIVE : Context := saved (h 3 1) 1 5 0 0 0 0x0002 0x1000_0104

/-- **DISP-R06, accepted.** Criterion: "after a success and after each kind of
failure, the result registers hold what the contract states and every other field of
the saved context … is unchanged": the `derive` ends with `OK`, the handle `5@1` and 0
in `x2` to `x5`, a success without a result with 0 in `x1` to `x5`, and one with five
results with each in its register; and a refusal, with each of five codes, leaves
that code in `x0` and 0 in `x1` to `x5`. "A call whose capability table is full is
refused by the slot that it names and keeps every capability that it held": with every
slot of C's table full, a `derive` into slot 4 and one into slot 8 are refused, and
each capability to P still passes a query. That a refused call changes no other field
of the kernel state, and that the settlements before it stay, is of
`dispatch::entry`. -/
def ResultsAccepted : Prop :=
  (Ending.success [h 5 1]).apply OK BOUNDS DERIVE =
      saved OK (h 5 1) 0 0 0 0 0x0002 0x1000_0104 ∧
    (Ending.success []).apply OK BOUNDS DERIVE = saved OK 0 0 0 0 0 0x0002 0x1000_0104 ∧
    (Ending.success [1, 2, 3, 4, MAX]).apply OK BOUNDS DERIVE =
      saved OK 1 2 3 4 MAX 0x0002 0x1000_0104 ∧
    (∀ status ∈ [1, 2, 3, HIGH, MAX], (Ending.failure status).apply OK BOUNDS DERIVE =
      saved status 0 0 0 0 0 0x0002 0x1000_0104) ∧
    answers START ([0, 1, 4, 5, 6, 7].map (fun i => (C, .derive, [h 2 1, 1, i, 0])) ++
        [(C, .derive, [h 2 1, 1, 4, 0]), (C, .derive, [h 2 1, 1, 8, 0])] ++
        [0, 1, 2, 4, 5, 6, 7].map (fun i => (C, .query, [h i 1, 0]))) =
      [.handle (h 0 1), .handle (h 1 1), .handle (h 4 1), .handle (h 5 1), .handle (h 6 1),
        .handle (h 7 1), .error .slotOccupied, .error .invalidSlot, .passed, .passed, .passed,
        .passed, .passed, .passed, .passed]

/-- **DISP-R06, rejected.** Criterion: "the result registers hold what the contract
states": a call that blocks and one that does not return get no result, so the saved
context stays; and a success and a failure write nothing into a saved context that
`validate` refuses, for its return address, its stack pointer or its `spsr`. -/
def ResultsRejected : Prop :=
  (∀ e ∈ [Ending.blocked, .noReturn], e.apply OK BOUNDS DERIVE = DERIVE) ∧
    ∀ c ∈ [{ DERIVE with elr := 0x2000_0000 }, { DERIVE with sp := 0x1000_3FF8 },
        { DERIVE with spsr := 0x1340 }], ∀ e ∈ [Ending.success [h 5 1], .failure 3],
      e.apply OK BOUNDS c = c

/-! ## DISP-R07: the return of a transition -/

/-- The two threads of the ledger `s4` of the witnesses of the composed layer
(`Krepi.Spec.BudgetLedger.ComposedWitnesses`), whose period is 100 from 0: `CLIENT`, of
the class interactive with a budget of 30, has lent its context to `SERVER`. -/
def CLIENT : ObjectRef := ⟨2, 1, 1⟩
@[inherit_doc CLIENT] def SERVER : ObjectRef := ⟨2, 2, 1⟩

/-- The CPU that runs `SERVER` on the context of `CLIENT` from 10, with the deadline `d`
and the reschedule flag `f`. -/
def running (d : UInt64) (f : Bool) : Cpu := ⟨s4, some ⟨SERVER, CLIENT, 10, d⟩, f⟩

/-- The ledger `s4` after the one charge of the interval from 10 to 30: 20 ticks to
`CLIENT`, within its budget, and to the class interactive, in the period 0, and 20 ticks
of CPU time to `SERVER`. Every other value is that of `s4`. -/
def CHARGED : Composed :=
  { s4 with
    state.ledger.classes.interactive := ⟨20, 0⟩
    state.records :=
      [recordOf s4 0, { recordOf s4 1 with spent := 20, stamp := 0 },
        { recordOf s4 2 with cpu := 20 }] }

/-- **DISP-R07, accepted.** Requirement: a transition "then composes the return to the
thread that the scheduler chooses", whose first step stops a dispatch that has reached
its deadline, or whose reschedule flag is set, and continues any other: at 30, a
dispatch with the deadline 30 or 29, and one with the flag set, are charged once, for
the interval from 10, and leave the CPU without a dispatch and the flag clear, so a
second return charges nothing; the stops of a `yield` and of a call that blocks, before
the deadline, charge the same; and a dispatch with the deadline 31 or $2^{64} - 1$
continues with its start and is not charged. On an idle CPU nothing is charged, and a
choice then starts a dispatch at the time of the return. The criterion is of the entries
`dispatch::entry` and `compose_return` with a host double: the expiry before the
operation, the ends of processes, the interrupt pending at a return and the halt are not
in the model of the stops. -/
def ReturnsAccepted : Prop :=
  (∀ c ∈ [running 30 false, running 99 true, running 29 false],
      c.stopOrContinue 30 = .ok ⟨CHARGED, none, false⟩) ∧
    (Cpu.mk CHARGED none false).stopOrContinue 30 = .ok ⟨CHARGED, none, false⟩ ∧
    (∀ k ∈ [Stop.yieldNow, .block],
      (running 99 false).stop k 30 = .ok ⟨CHARGED, none, false⟩) ∧
    (∀ d ∈ [31, MAX], (running d false).stopOrContinue 30 = .ok (running d false)) ∧
    (Cpu.mk s4 none false).stopOrContinue 30 = .ok ⟨s4, none, false⟩ ∧
    (Cpu.mk s4 none false).choose SERVER CLIENT 40 30 =
      .ok ⟨s4, some ⟨SERVER, CLIENT, 30, 40⟩, false⟩

/-- **DISP-R07, rejected.** Requirement: the return stops only a dispatch that is due:
without a dispatch each of the three stops is refused, also with the flag set, and
`preempt` at 30 is refused before the deadline 31 with the flag clear, each with
`InvalidState` and no ledger, so nothing is charged; a choice is refused while a
dispatch runs; and a stop whose charge the ledger refuses, of a thread that is gone,
gives the error of the ledger. -/
def ReturnsRejected : Prop :=
  (∀ k ∈ [Stop.preempt, .yieldNow, .block], ∀ f ∈ [false, true],
      (Cpu.mk s4 none f).stop k 30 = .error .invalidState) ∧
    (running 31 false).preempt 30 = .error .invalidState ∧
    (running 31 false).choose SERVER CLIENT 40 30 = .error .invalidState ∧
    (Cpu.mk s4 (some ⟨⟨2, 2, 2⟩, CLIENT, 10, 30⟩) false).stopOrContinue 30 =
      .error (.ledger (.ledger .staleReference))

/-! ## DISP-R08: execution again -/

/-- The saved context of a `kill` by C of `2@1`, of a `revoke` by C of `2@1` and of a
`spawn_commit` with a value of its own in each argument register, after its `SVC` at
`0x1000_0100`. -/
def KILL : Context := saved (h 2 1) 0 0 0 0 0 0x001C 0x1000_0104
@[inherit_doc KILL] def REVOKE : Context := saved (h 2 1) 0 0 0 0 0 0x0004 0x1000_0104
@[inherit_doc KILL] def COMMIT : Context := saved 11 12 13 14 15 MAX 0x0014 0x1000_0104

/-- The saved context `c` after a step that ends with `Again`. -/
def again (c : Context) : Context := Ending.again.apply OK BOUNDS c

/-- The saved context `c` when the thread executes its `SVC` again, which leaves in
`elr` the address after it. -/
def entered (c : Context) : Context := { c with elr := c.elr + 4 }

/-- What the call of the saved context `c` by C gives when the thread executes it `n`
times, each time but the first with the registers that `Again` left. -/
def steps (s : State) (c : Context) : Nat → List Answer
  | 0 => []
  | n + 1 =>
    let (s', a) := call s C (.ofContext c)
    a :: steps s' (entered (again c)) n

/-- The state of the tests with five capabilities below `2@1` of C, in the slots 0, 1
and 4 to 6. -/
def FIVE : State :=
  [0, 1, 4, 5, 6].foldl (fun s i => (call s C (request .derive [h 2 1, 1, i, 0])).1) START

/-- **DISP-R08, accepted.** Criterion: "each step of a kill and of a release ends with
the address of the `SVC` in `elr` and continues from its progress when it is executed
again": after one step of a `kill`, and after a second, `elr` is `0x1000_0100` and no
other field has changed, and the registers decode to the same operation with the same
arguments, also of an operation that uses all six registers. A `revoke` with five
capabilities below its own, the long operation of the capabilities component, ends two
steps with `Again` and the third with its result, each executed from the registers that
the one before left. The plans of a commit and of a kill, their order and the zeroing of
frames are of `dispatch::entry` and `dispatch::resume`. -/
def AgainAccepted : Prop :=
  again KILL = { KILL with elr := 0x1000_0100 } ∧
    again (entered (again KILL)) = { KILL with elr := 0x1000_0100 } ∧
    syscall IMAGE 0 (.ofContext (again KILL)) = .ok ⟨.kernel .kill, [h 2 1]⟩ ∧
    syscall IMAGE 0 (.ofContext (again COMMIT)) =
      .ok ⟨.kernel .spawnCommit, [11, 12, 13, 14, 15, MAX]⟩ ∧
    steps FIVE REVOKE 3 = [.again, .again, .done]

/-- **DISP-R08, rejected.** Criterion: only a step that "continues from its progress when
it is executed again" moves `elr`: a call that has completed, refused or not, that blocks
or that does not return keeps the address after its `SVC`. A completed call holds its
status in `x0`, and not the argument that it had there, so its registers are not those of
the call; a step that ends with `Again` writes neither a status nor a result. -/
def AgainRejected : Prop :=
  (∀ e ∈ [Ending.success [], .success [7], .failure 3, .blocked, .noReturn],
      (e.apply OK BOUNDS KILL).elr = 0x1000_0104) ∧
    ((Ending.success []).apply OK BOUNDS KILL).x[0] = OK ∧
    ((Ending.failure 3).apply OK BOUNDS KILL).x[0] = 3 ∧
    (∀ e ∈ [Ending.success [], .failure 3],
      Registers.ofContext (e.apply OK BOUNDS KILL) ≠ .ofContext KILL) ∧
    Ending.again.registers? OK = none ∧ (again KILL).x[0] = h 2 1

end Krepi.SpecTests.Dispatch
