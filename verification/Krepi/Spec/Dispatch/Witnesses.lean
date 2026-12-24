module

public import Krepi.Spec.Dispatch.Syscall
public import Krepi.Spec.Dispatch.Operations
public import Krepi.Spec.Dispatch.Results
public import Krepi.Spec.Dispatch.Stops

/-!
# Dispatch: witnesses

Theorems that witness that the specification of the module `dispatch` is not
vacuous. Every expected value is a literal worked out from the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`), never computed by the
specification.

- `Krepi.Spec.Dispatch.Witnesses`: `syscall` succeeds on calls of several
  rows and refuses a call for each reason that the contract gives to each of
  its three statuses; for each pair of consecutive checks that give different
  statuses, a call that breaks both gets the status of the earlier. Checks 4
  and 5 give one status, so their order shows in no result. The variants that
  reject or accept every call are refuted. `rightsOfOperations` states the
  rights of the 31 operations, and `tablesWellFormed` that the premises on a
  table hold of the tables here and fail on others.
- `Krepi.Spec.Dispatch.StopWitnesses`: each stop of the model of the
  scheduler dispatch makes one step `account` of the composed layer of the
  budget ledger, with the values that it charges; a dispatch that continues
  makes none; and a stop that is not enabled is refused.
- `Krepi.Spec.Dispatch.ResultWitnesses`: what each end of a call leaves in
  the saved context.

The numbers and the registers of the tables are placeholders and not those of
the ABI inventory. Each witness is proved here, most by `decide +kernel` or
by `rfl`. Lean core decides no equality of `Except`, so the module does it with a
local instance, which appears in no statement.
-/

@[expose] public section

namespace Krepi.Spec.Dispatch.Witnesses

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- The operations of the tables below: one that uses all six argument
registers, one that uses none, one whose first argument is in `x2` and whose
second in `x0`, one of the version 2, and a diagnostic one. -/
inductive Op where
  | six
  | zero
  | pair
  | later
  | probe
  deriving DecidableEq, Repr

/-- The table of a default image: three rows of the version 1, the last at the
end of the production range, and a row of the version 2 whose number has no
row of the version 1. -/
def DEFAULT_IMAGE : Table Op :=
  [⟨1, 0x0001, [0, 1, 2, 3, 4, 5], .six⟩, ⟨1, 0x0002, [], .zero⟩, ⟨1, 0x7FFF, [2, 0], .pair⟩,
    ⟨2, 0x0003, [], .later⟩]

/-- The table of a test build: that of the default image with a diagnostic
row. -/
def TEST_IMAGE : Table Op := DEFAULT_IMAGE ++ [⟨1, 0x8001, [0], .probe⟩]

/-- The argument registers with 0 in each. -/
def ZERO : Vector UInt64 6 := #v[0, 0, 0, 0, 0, 0]

/-- The registers of a call with the arguments `a`, `x6` 0 and the version 1,
for the number `n`. -/
def call (a : Vector UInt64 6) (n : UInt64) : Registers := ⟨a, 0, 1, n⟩

/-- Both tables are well-formed, and only that of the default image has no
diagnostic row. A table with two rows for one version and number, with the
number 0, with the number `0x10000` or with a register used twice is not
well-formed. -/
theorem tablesWellFormed :
    DEFAULT_IMAGE.WellFormed ∧ DEFAULT_IMAGE.NoDiagnostic ∧ TEST_IMAGE.WellFormed ∧
      ¬ TEST_IMAGE.NoDiagnostic ∧ ¬ Table.WellFormed (⟨1, 0x0002, [0], Op.six⟩ :: DEFAULT_IMAGE) ∧
      ¬ Table.WellFormed [⟨1, 0, [], Op.zero⟩] ∧ ¬ Table.WellFormed [⟨1, 0x10000, [], Op.zero⟩] ∧
      ¬ Table.WellFormed [⟨1, 1, [0, 0], Op.pair⟩] := by
  decide +kernel

/-! ## `syscall` -/

/-- `syscall`: an operation that uses all six argument registers and one that
uses none, each with the values of its registers; one with its two values in
the order of its arguments; and a diagnostic operation of a test build. -/
theorem syscallOk :
    syscall DEFAULT_IMAGE 0 (call #v[10, 11, 12, 13, 14, 15] 0x0001) =
        .ok ⟨.six, [10, 11, 12, 13, 14, 15]⟩ ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0x0002) = .ok ⟨.zero, []⟩ ∧
      syscall DEFAULT_IMAGE 0 (call #v[7, 0, 9, 0, 0, 0] 0x7FFF) = .ok ⟨.pair, [9, 7]⟩ ∧
      syscall TEST_IMAGE 0 (call #v[0xFFFF_FFFF_FFFF_FFFF, 0, 0, 0, 0, 0] 0x8001) =
        .ok ⟨.probe, [0xFFFF_FFFF_FFFF_FFFF]⟩ := by
  decide +kernel

/-- `syscall`, check 1: the immediates 1 and `0xFFFF`. -/
theorem syscallImmediate :
    syscall DEFAULT_IMAGE 1 (call ZERO 0x0002) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0xFFFF (call ZERO 0x0002) = .error .unsupportedOperation := by
  decide +kernel

/-- `syscall`, check 2: the versions 0; 2, also for a number that has a row of
the version 2; $2^{32}$; $2^{32} + 1$; and $2^{64} - 1$. -/
theorem syscallVersion :
    syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0, 0x0002⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 2, 0x0002⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 2, 0x0003⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0x1_0000_0000, 0x0002⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0x1_0000_0001, 0x0002⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0xFFFF_FFFF_FFFF_FFFF, 0x0002⟩ =
        .error .unsupportedVersion := by
  decide +kernel

/-- `syscall`, check 3: an `x8` with a bit of bits 16 to 63 set above the number
of a row, and with every bit set; the number 0; a production number without a
row, and one with a row of the version 2 alone; a diagnostic number in the
default image; and one without a row in the image of a test build. -/
theorem syscallNumber :
    syscall DEFAULT_IMAGE 0 (call ZERO 0x1_0002) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0x1_0000_0002) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0xFFFF_FFFF_FFFF_FFFF) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0x0004) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0x0003) = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 (call ZERO 0x8001) = .error .unsupportedOperation ∧
      syscall TEST_IMAGE 0 (call ZERO 0x8002) = .error .unsupportedOperation := by
  decide +kernel

/-- `syscall`, check 4: an `x6` of 1, of $2^{32}$ and of $2^{64} - 1$. -/
theorem syscallReserved :
    syscall DEFAULT_IMAGE 0 ⟨ZERO, 1, 1, 0x0002⟩ = .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0x1_0000_0000, 1, 0x0002⟩ = .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0xFFFF_FFFF_FFFF_FFFF, 1, 0x0002⟩ =
        .error .invalidArgument := by
  decide +kernel

/-- `syscall`, check 5: the first and the last argument register of an
operation that uses none, and `x1`, `x3` and `x5` of one that uses `x0` and
`x2`. -/
theorem syscallUnused :
    syscall DEFAULT_IMAGE 0 (call #v[1, 0, 0, 0, 0, 0] 0x0002) = .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 (call #v[0, 0, 0, 0, 0, 1] 0x0002) = .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 (call #v[7, 1, 9, 0, 0, 0] 0x7FFF) = .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 (call #v[7, 0, 9, 0x1_0000_0000, 0, 0] 0x7FFF) =
        .error .invalidArgument ∧
      syscall DEFAULT_IMAGE 0 (call #v[7, 0, 9, 0, 0, 0xFFFF_FFFF_FFFF_FFFF] 0x7FFF) =
        .error .invalidArgument := by
  decide +kernel

/-! ### The order of its checks -/

/-- `syscall`: an immediate and a version that both fail, check 1 before
check 2. -/
theorem immediateBeforeVersion :
    syscall DEFAULT_IMAGE 1 ⟨ZERO, 0, 0, 0x0002⟩ = .error .unsupportedOperation := by
  decide +kernel

/-- `syscall`: a version and a number that both fail, check 2 before check
3. -/
theorem versionBeforeNumber :
    syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0, 0⟩ = .error .unsupportedVersion ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 0, 0, 0x0004⟩ = .error .unsupportedVersion := by
  decide +kernel

/-- `syscall`: a number without a row and an `x6` that both fail, check 3
before check 4. -/
theorem numberBeforeReserved :
    syscall DEFAULT_IMAGE 0 ⟨ZERO, 1, 1, 0x0004⟩ = .error .unsupportedOperation ∧
      syscall DEFAULT_IMAGE 0 ⟨ZERO, 1, 1, 0x1_0002⟩ = .error .unsupportedOperation := by
  decide +kernel

/-! ### The two variants -/

/-- The variant that rejects every call is refuted: `syscall` accepts one. -/
theorem syscallNotAlwaysRejecting :
    ∃ (t : Table Op) (i : UInt16) (r : Registers) (c : Call Op), syscall t i r = .ok c :=
  ⟨_, _, _, _, syscallOk.1⟩

/-- The variant that accepts every call is refuted: `syscall` refuses one with
each of its three statuses. -/
theorem syscallNotAlwaysSucceeding :
    ∀ e : Status, ∃ (t : Table Op) (i : UInt16) (r : Registers), syscall t i r = .error e
  | .unsupportedOperation => ⟨_, _, _, syscallNumber.1⟩
  | .unsupportedVersion => ⟨_, _, _, syscallVersion.1⟩
  | .invalidArgument => ⟨_, _, _, syscallReserved.1⟩

/-! ## The rights of the operations -/

section
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind)

/-- The checks of a lookup that needs a capability of the kind `k` with the
right `n`: its object live, and none marked for revocation. -/
def on (k : Kind) (n : Nat) : Checks := ⟨some k, true, n, false⟩

/-- The checks of a lookup that takes a capability of any kind with the rights
`n`: its object live, and none marked for revocation. -/
def any (n : Nat) : Checks := ⟨none, true, n, false⟩

/-- Whether the operation `o` has the name `n` and looks up the handles `l` when
its call requests the rights `r` for a new capability. -/
def Looks (r : Nat) (o : Operation) (n : String) (l : List Lookup) : Prop :=
  o.name = n ∧ o.lookups r = l

/-- The table of `Rights`, row by row: the 31 operations by their names, each
with the arguments that hold a handle and, for each, the kind of the capability
and the rights that it needs. An operation with no such argument needs none;
`close` needs no right, and its handle and that of `revoke` may name a
capability whose object is gone; `revoke` alone continues on a capability that
is marked for revocation; and `wait_set_add` takes two kinds. The rights that
the call requests, `r`, are needed of the source of a new capability alone. -/
theorem rightsOfOperations (r : Nat) :
    Looks r .copy "copy" [⟨"source", [any GRANT]⟩] ∧
      Looks r .derive "derive" [⟨"source", [any (GRANT ||| r)]⟩] ∧
      Looks r .close "close" [⟨"handle", [⟨none, false, 0, false⟩]⟩] ∧
      Looks r .revoke "revoke" [⟨"handle", [⟨none, false, REVOKE, true⟩]⟩] ∧
      Looks r .call "call" [⟨"endpoint", [on .endpoint SEND]⟩, ⟨"transfer", [any (GRANT ||| r)]⟩] ∧
      Looks r .receive "receive" [⟨"endpoint", [on .endpoint RECEIVE]⟩] ∧
      Looks r .reply "reply" [⟨"reply", [on .reply REPLY]⟩] ∧
      Looks r .signal "signal" [⟨"target", [on .notification SIGNAL]⟩] ∧
      Looks r .wait "wait" [⟨"handle", [on .notification WAIT]⟩] ∧
      Looks r .sleep "sleep" [] ∧
      Looks r .waitSetAdd "wait_set_add" [
        ⟨"handle", [on .notification WAIT, on .endpoint RECEIVE]⟩] ∧
      Looks r .waitSetRemove "wait_set_remove" [] ∧
      Looks r .waitSetWait "wait_set_wait" [] ∧
      Looks r .yield "yield" [] ∧
      Looks r .createEndpoint "create_endpoint" [⟨"create", [on .process CREATE]⟩,
        ⟨"thread", [on .thread CONTROL]⟩] ∧
      Looks r .createNotification "create_notification" [⟨"create", [on .process CREATE]⟩] ∧
      Looks r .spawnBegin "spawn_begin" [⟨"create", [on .process CREATE]⟩] ∧
      Looks r .spawnSegment "spawn_segment" [] ∧
      Looks r .spawnGrant "spawn_grant" [⟨"source", [any (GRANT ||| r)]⟩] ∧
      Looks r .spawnCommit "spawn_commit" [⟨"create", [on .process CREATE]⟩,
        ⟨"grant", [any (GRANT ||| r)]⟩] ∧
      Looks r .spawnAbort "spawn_abort" [] ∧
      Looks r .reserve "reserve" [] ∧
      Looks r .commit "commit" [] ∧
      Looks r .decommit "decommit" [] ∧
      Looks r .mprotect "mprotect" [] ∧
      Looks r .release "release" [] ∧
      Looks r .exit "exit" [] ∧
      Looks r .kill "kill" [⟨"process", [on .process CONTROL]⟩] ∧
      Looks r .query "query" [⟨"process", [on .process OBSERVE]⟩] ∧
      Looks r .reap "reap" [⟨"process", [on .process CONTROL]⟩] ∧
      Looks r .watch "watch" [⟨"process", [on .process OBSERVE]⟩,
        ⟨"notification", [on .notification SIGNAL]⟩] ∧
      Operation.all.length = 31 ∧ Operation.all.Nodup ∧ ∀ o : Operation, o ∈ Operation.all := by
  and_intros <;> first | rfl | decide | (intro o; cases o <;> decide)

end

end Krepi.Spec.Dispatch.Witnesses

/-! ## The stops of a scheduler dispatch -/

namespace Krepi.Spec.Dispatch.StopWitnesses

open Krepi.Spec.BudgetLedger (Composed)
open Krepi.Spec.BudgetLedger.ComposedWitnesses (A B s3 s4 recordOf)

attribute [local instance] Krepi.Spec.Dispatch.Witnesses.instDecidableEqExcept

/-! The states of the ledger are those of the witnesses of its composed layer
(`Krepi.Spec.BudgetLedger.ComposedWitnesses`), with a period of 100 from 0: in
`s4` the thread B runs on the context that A, of the class interactive, has lent
it; in `s3` no context is lent. -/

/-- The CPU that runs B on the context of A from 10, with the deadline `d` and the
reschedule flag `f`. -/
def running (d : UInt64) (f : Bool) : Cpu := ⟨s4, some ⟨B, A, 10, d⟩, f⟩

/-- The ledger `s4` with the interval from 10 to 15 of B on the context of A
charged: 5 ticks to A and to the class interactive in the period 0, and 5 ticks
of CPU time to B. Every other value is that of `s4`. -/
def CHARGED : Composed :=
  { s4 with
    state.ledger.classes.interactive := ⟨5, 0⟩
    state.records :=
      [recordOf s4 0, { recordOf s4 1 with spent := 5, stamp := 0 },
        { recordOf s4 2 with cpu := 5 }] }

/-- The ledger `s3` with the interval from 90 to 110 of A on its own context
charged: the 10 ticks before the boundary at 100 are within the budget 30 of A
and the cap 50 of its class, so the replenishment at the boundary brings them
to 0, and the 10 ticks after it are charged in the period 1; the CPU time of A
is all 20 ticks. -/
def CHARGED_OVER : Composed :=
  { s3 with
    state.ledger.classes.interactive := ⟨10, 1⟩
    state.records :=
      [recordOf s3 0, { recordOf s3 1 with spent := 10, stamp := 1, cpu := 20 }, recordOf s3 2] }

/-- `preempt` at 15, by itself and at a return, of a dispatch whose deadline is
15, and of one with the deadline 99 while the reschedule flag is set: the one
step `account` with the charge of B on the context of A from 10 to 15, no
dispatch left and the flag clear. -/
theorem preemptCharges :
    (running 15 false).preempt 15 = .ok ⟨CHARGED, none, false⟩ ∧
      (running 99 true).preempt 15 = .ok ⟨CHARGED, none, false⟩ ∧
      (running 15 false).stopOrContinue 15 = .ok ⟨CHARGED, none, false⟩ ∧
      (running 99 true).stopOrContinue 15 = .ok ⟨CHARGED, none, false⟩ ∧
      s4.apply (.account (.charge B A 10 15)) = some (.ok CHARGED) := by
  decide +kernel

/-- `yield_now` at 15 before the deadline, with the flag clear and with the flag
set: the same step, no dispatch left and the flag clear. -/
theorem yieldCharges :
    (running 99 false).yieldNow 15 = .ok ⟨CHARGED, none, false⟩ ∧
      (running 99 true).yieldNow 15 = .ok ⟨CHARGED, none, false⟩ := by
  decide +kernel

/-- `block` of a `wait`, a `sleep` or a `wait_set_wait`, at 15 before the
deadline, and at 110 of a dispatch of A on its own context from 90, over the
boundary at 100: one step `account` each, no dispatch left and the flag
clear. -/
theorem blockCharges :
    (running 99 true).block 15 = .ok ⟨CHARGED, none, false⟩ ∧
      (Cpu.mk s3 (some ⟨A, A, 90, 120⟩) false).block 110 = .ok ⟨CHARGED_OVER, none, false⟩ ∧
      s3.apply (.account (.charge A A 90 110)) = some (.ok CHARGED_OVER) := by
  decide +kernel

/-- A return at 15 with the deadline 16 or $2^{64} - 1$ and the flag clear: the
dispatch continues, and nothing changes, the start of the interval included. On
an idle CPU nothing changes either, and `choose` then starts a dispatch at 15,
with no step of the ledger. -/
theorem continueChargesNothing :
    (running 16 false).stopOrContinue 15 = .ok (running 16 false) ∧
      (running 0xFFFF_FFFF_FFFF_FFFF false).stopOrContinue 15 =
        .ok (running 0xFFFF_FFFF_FFFF_FFFF false) ∧
      (Cpu.mk s4 none false).stopOrContinue 15 = .ok ⟨s4, none, false⟩ ∧
      (Cpu.mk s4 none false).choose B A 40 15 = .ok ⟨s4, some ⟨B, A, 15, 40⟩, false⟩ := by
  decide +kernel

/-- The refusals: each stop without a dispatch, also while the flag is set;
`preempt` at 15 before the deadline 16 with the flag clear; `choose` while a
dispatch runs; and a stop whose charge the ledger refuses, that of a stale
reference to the thread. -/
theorem stopsRefused :
    (∀ k ∈ [Stop.preempt, .yieldNow, .block], ∀ f ∈ [false, true],
        (Cpu.mk s4 none f).stop k 15 = .error .invalidState) ∧
      (running 16 false).preempt 15 = .error .invalidState ∧
      (running 16 false).choose B A 40 15 = .error .invalidState ∧
      (Cpu.mk s4 (some ⟨⟨2, 2, 2⟩, A, 10, 15⟩) false).preempt 15 =
        .error (.ledger (.ledger .staleReference)) := by
  decide +kernel

end Krepi.Spec.Dispatch.StopWitnesses

/-! ## The results of a call -/

namespace Krepi.Spec.Dispatch.ResultWitnesses

open Krepi.Spec.Context (Context Bounds)

/-- The bounds of a window with the code range `0x1000_0000+0x1000` and the
stack range `0x1000_3000+0x1000`. -/
def BOUNDS : Bounds := ⟨0x1000_0000, 0x1000, 0x1000_3000, 0x1000⟩

/-- The code of `OK` here, a placeholder of the value of the ABI inventory. -/
def OK : UInt64 := 0x4F

/-- A saved context with `x0` to `x5` the given values, `elr` the address `pc`,
$i + 11$ in each register $i$ from `x6`, and values other than 0 in every other
field. -/
def saved (x0 x1 x2 x3 x4 x5 pc : UInt64) : Context :=
  ⟨#v[x0, x1, x2, x3, x4, x5, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
      34, 35, 36, 37, 38, 39, 40, 41],
    0x1000_4000, pc, 0x340, 0x1234, 0x5678, Vector.replicate 32 0xABCD, 1, 2⟩

/-- The saved context after the `SVC` at `0x1000_0100`, with the arguments 11 to
16. -/
def CALL : Context := saved 11 12 13 14 15 16 0x1000_0104

/-- The five ends of a call: a success with two results, with five and with
none; a failure with the status 3; a block and no return, which write nothing;
and execution again, which moves `elr` alone, to the `SVC`, whose call the
registers still hold. -/
theorem resultForms :
    (Ending.success [7, 8]).apply OK BOUNDS CALL = saved OK 7 8 0 0 0 0x1000_0104 ∧
      (Ending.success [1, 2, 3, 4, 5]).apply OK BOUNDS CALL = saved OK 1 2 3 4 5 0x1000_0104 ∧
      (Ending.success []).apply OK BOUNDS CALL = saved OK 0 0 0 0 0 0x1000_0104 ∧
      (Ending.failure 3).apply OK BOUNDS CALL = saved 3 0 0 0 0 0 0x1000_0104 ∧
      Ending.blocked.apply OK BOUNDS CALL = CALL ∧ Ending.noReturn.apply OK BOUNDS CALL = CALL ∧
      Ending.again.apply OK BOUNDS CALL = saved 11 12 13 14 15 16 0x1000_0100 ∧
      Registers.ofContext CALL = ⟨#v[11, 12, 13, 14, 15, 16], 17, 18, 19⟩ := by
  decide +kernel

/-- A success and a failure of a call whose saved context `validate` refuses, its
return address outside the code range: the context as it was. -/
theorem refusedContextKept :
    (Ending.success [7, 8]).apply OK BOUNDS (saved 11 12 13 14 15 16 0x2000_0000) =
        saved 11 12 13 14 15 16 0x2000_0000 ∧
      (Ending.failure 3).apply OK BOUNDS (saved 11 12 13 14 15 16 0x2000_0000) =
        saved 11 12 13 14 15 16 0x2000_0000 := by
  decide +kernel

end Krepi.Spec.Dispatch.ResultWitnesses
