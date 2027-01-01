module

public import Krepi.Spec.Lifecycle.Destroy
public import Krepi.Spec.Lifecycle.Reap
public import Krepi.Spec.Lifecycle.Observe
public import Krepi.Spec.Lifecycle.Witnesses.Fixture

/-!
# Lifecycle: witnesses of the operations

For `init`, `is_alive`, `exit`, `fault`, `query` and `watch` a witness of their success; for
the five operations `exit`, `kill`, `query`, `reap` and `watch` one for each error of theirs
in the table of `Errors`, and one for the order of the errors, with inputs that break two
rules at once; and one for the choice of the position of a registration. The success of
`kill` and of `reap` is in `Krepi.Spec.Lifecycle.Witnesses.Destroy`.

An error carries no state, so each refusal below also says that the call changes nothing. Of
an order, the text names the two rules that are broken, and the statement has the error of
the first. Every expected value is a literal worked out from the contract. The caller of an
operation is the current thread: `turn` makes another one current where that is not R.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle.Witnesses

open Krepi.Spec.Objects (Capacities ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## Success -/

/-- `init(Q, R)` once the slot of Q is occupied, P being the only child of R: Q is alive,
without a reason, an exit code, a fault record, a registration, a progress or a child, and
the last child of R, after P; and nothing else changes. With an empty chain the child is the
first and the last. A process of the kernel domain is in no chain. -/
theorem initOk :
    { F with processes :=
        [.new, .cleared, .cleared, { Record.new with firstChild := some 0, lastChild := some 0 }]
      }.init Q (.process R) = F ∧
    F.processes =
      [⟨.alive, none, 0, none, [none, none, none, none], none, none, none, none, some 1⟩,
        ⟨.alive, none, 0, none, [none, none, none, none], none, none, none, some 0, none⟩,
        ⟨.dead, none, 0, none, [none, none, none, none], none, none, none, none, none⟩,
        ⟨.alive, none, 0, none, [none, none, none, none], none, some 0, some 1, none, none⟩] ∧
    ({ F with processes := [.cleared, .cleared, .cleared, .new] }.init P (.process R)).processes =
      [.new, .cleared, .cleared, { Record.new with firstChild := some 0, lastChild := some 0 }] ∧
    ({ F with processes := [.cleared, .cleared, .cleared, .cleared] }.init R .kernel).processes =
      [.cleared, .cleared, .cleared, .new] := by
  decide +kernel

/-- P is alive in `F`, and not once it is dying or dead. The reference to P is false after its
reap, also when the next child has its slot, of which the new reference is true; and the
reference of a thread is false. -/
theorem isAliveOk :
    F.isAlive P = true ∧ exited.isAlive P = false ∧ dead.isAlive P = false ∧
      reaped.isAlive P = false ∧ F.isAlive S = false ∧
      let next := got (reaped.commit byR (child 8 ⟨0, 0, 0, 8, 1⟩ 1 ⟨0, 5, 1⟩) 30)
      next.isAlive P = false ∧ next.isAlive ⟨1, 0, 2⟩ = true := by
  decide +kernel

/-- `F` with N registered for P by R with bit 1, and S as the current thread. -/
def watched : State := turn (after (F.watch byR (handle 2) (handle 4) 1 false)) 0

/-- `exit(4294967295)` of P after 20 ticks: P is dying, with the reason Exited, that code and
the progress at phase 1, and without a registration; S is removed, charged for its ticks and
no longer the current thread; the word of N holds the bit of the registration; the call
gives no result, and nothing else changes. The root halts the system, and a process that has
left Alive changes nothing. -/
theorem exitOk :
    watched.exit byP 4294967295 20 false = .ok
      ({ watched with
          processes := watched.processes.set 0
            ⟨.dying, some .exited, 4294967295, none, [none, none, none, none], some .devices, none,
              none, none, some 1⟩
          threads := watched.threads.set 0 { Ipc.ThreadSlot.fresh with run := .blocked }
          dispatch := none
          notifications := watched.notifications.set 0 ⟨1, .none, .none⟩
          ledger.state.ledger.classes.interactive := ⟨20, 0⟩
          ledger.state.records := watched.ledger.state.records.set 0
            { interactive 20 10 with spent := 20, cpu := 20 } }, .noReturn) ∧
      F.exit byR 0 10 false = .ok (F, .halt) ∧
      exited.exit byP 9 30 false = .ok (exited, .noReturn) := by
  decide +kernel

/-- `F` with S as the current thread, and P after a fault with the record `r` at the time
20. -/
def faulted (r : FaultRecord) : State := got ((turn F 0).fault P r 20 false)

/-- A data translation fault at the address 0x1000: P is dying, with the reason Faulted, the
exit code 0 and the record as it is, whose cause is 1 with `EC` 0x24. A saved context that
`validate` refuses gives the class 9, neither `EC` nor an address. A second fault of P
changes nothing, and one of the root halts the system. -/
theorem faultOk :
    ((turn F 0).fault P (.dataTranslation 0x1000) 20 false).map (fun x => (x.1.recordAt 0, x.2)) =
      .ok (⟨.dying, some .faulted, 0, some (.dataTranslation 0x1000), [none, none, none, none],
        some .devices, none, none, none, some 1⟩, .noReturn) ∧
      (faulted .refusedContext).query byR (handle 2) 1 = .ok (.fault 9 0 0 0) ∧
      (faulted .refusedContext).recordAt 0 =
        ⟨.dying, some .faulted, 0, some .refusedContext, [none, none, none, none], some .devices,
          none, none, none, some 1⟩ ∧
      (faulted (.dataTranslation 0x1000)).fault P .undefined 30 false =
        .ok (faulted (.dataTranslation 0x1000), .noReturn) ∧
      F.fault R (.dataTranslation 0x1000) 10 false = .ok (F, .halt) := by
  decide +kernel

/-- The four results of the selector 0 for P alive, whose thread has run for 20 ticks, and
after its `exit(7)`, when the selector 1 gives the empty record; and the record of a data
translation fault at the address 0x1000: the class 1, both flags and `EC` 0x24. -/
theorem queryOk :
    F.query byR (handle 2) 0 = .ok (.state 0 0 0 0) ∧
      (dispatch (turn F 0) 7 20).query byR (handle 2) 0 = .ok (.state 0 0 0 20) ∧
      exited.query byR (handle 2) 0 = .ok (.state 1 1 7 20) ∧
      exited.query byR (handle 2) 1 = .ok (.fault 0 0 0 0) ∧
      (faulted (.dataTranslation 0x1000)).query byR (handle 2) 1 =
        .ok (.fault 1 3 0x24 0x1000) := by
  decide +kernel

/-- N registered for P by R with bit 1 and then with bit 2, in position 0; and M by Q, with a
capability to P with OBSERVE, with bit 8, in position 1. -/
def observed (n : Nat) : State :=
  let s1 := after (F.watch byR (handle 2) (handle 4) 1 false)
  let s2 := after (s1.watch byR (handle 2) (handle 4) 2 false)
  let s3 := turn (give s2 R (handle 2) 1 Q 3) 1
  [s1, s2, after (s3.watch byQ (handle 3) (handle 2) 8 false)].getD n default

/-- After the registrations of `observed` Q waits on M, and P leaves Alive by `exit(7)`. -/
def notified : State :=
  let s := observed 2
  let s := block s byQ 0 (s.waits.wait ⟨QT, Q⟩ (handle 2) 0 0)
  dispatch (got ((dispatch s 0 0).exit byP 7 20 false)) 7 20

/-- A registration of the owner of P takes position 0, and a second one with the same
notification joins its bits there; that of another process takes position 1. When P leaves
Alive, each notification gets its bits once: N, on which no thread waits, holds 3, and Q has
taken the word 8 of M, which is 0 again. A later `watch` registers nothing and signals N with
its bits, so that the word goes from 3 to 7. -/
theorem watchOk :
    ((observed 0).recordAt 0).watches = [some ⟨N, 1⟩, none, none, none] ∧
      ((observed 1).recordAt 0).watches = [some ⟨N, 3⟩, none, none, none] ∧
      ((observed 2).recordAt 0).watches = [some ⟨N, 3⟩, some ⟨M, 8⟩, none, none] ∧
      (notified.recordAt 0).watches = [none, none, none, none] ∧
      notified.notifications.take 2 = [⟨3, .none, .none⟩, ⟨0, .none, .none⟩] ∧
      (notified.ipc.threadAt 1).run = .ready ∧
      (notified.waits.threadAt 1).results = some ⟨.six, ⟨.success, .bits 8⟩⟩ ∧
      notified.watch byR (handle 2) (handle 4) 4 false =
        .ok { notified with
          notifications := notified.notifications.set 0 ⟨7, .none, .none⟩ } := by
  decide +kernel

/-! ## The states of the refusals -/

/-- `F` with slot 5 of R closed, and then filled again with a copy of its capability in slot
`source`: the handle of the new one is `5@2`. -/
def closed : State := close F R (handle 5)
@[inherit_doc closed] def refilled (source : UInt64) : State :=
  derive closed R (handle source) 7 5

/-- `F` with a copy in R[7] of the capability of R in slot `source`, with the rights
`rights`. -/
def derived (source rights : UInt64) : State := derive F R (handle source) rights 7

/-- P reaped, with a copy of the capability of R to it, with the rights `rights`, in R[8]. -/
def reapedWith (rights : UInt64) : State :=
  after ((derive dead R (handle 2) rights 8).reap byR (handle 2) 30 false)

/-- `F` with a copy, in Q[3], of the capability of R in slot `source`, and a revocation of
that capability begun and not complete. -/
def revoking (source : UInt64) : State :=
  revoke (give F R (handle source) 7 Q 3) R (handle source)

/-- `F` with the capability of R in slot `source` the source of a move into Q[3] that is
reserved and not committed. -/
def moving (source : UInt64) : State := move F R (handle source) 7 Q 3

/-- `F` with a copy in R[7] of the capability of R in slot `source` that is the source of
such a move and also in the subtree of a pending revocation of its parent. -/
def movingRevoked (source : UInt64) : State :=
  revoke (move (derived source 7) R (handle 7) 7 Q 3) R (handle source)

/-- Q killed as far as the release of its notification M, to which R[7] is a capability with
SIGNAL; R[8] is one to P with CONTROL alone. -/
def orphaned : State :=
  (run (·.kill byR (handle 5) 0 false) Q (fun _ => ())
    (derive (give F Q (handle 2) 1 R 7) R (handle 2) 2 8) 5).1

/-- R has created four more notifications, into R[7] to R[10]; and it has registered N and the
first three of them for P, each with bit 1, which fills the four positions. -/
def wide : State := [7, 8, 9, 10].foldl (notification · R ·) F
@[inherit_doc wide] def full : State :=
  { wide with
    processes := F.processes.set 0
      { F.recordAt 0 with
        watches := [some ⟨N, 1⟩, some ⟨⟨4, 2, 1⟩, 1⟩, some ⟨⟨4, 3, 1⟩, 1⟩, some ⟨⟨4, 4, 1⟩, 1⟩] } }

/-- The root of `crowdOf`, its process in slot 7. -/
def C : ObjectRef := ⟨1, 7, 1⟩

/-- The state for the refusals of a full set of positions, with 8 process slots: the root C,
here in process slot 7 with its thread in slot 7, has P in slot 0, the notification N in
C[4], and `n` more children, at most 4, in the slots from 1 on, whose capabilities are in C
from C[5] on. Each of these has a notification of its own, `2@1`, and a capability to P with
OBSERVE, `3@1`. -/
def crowdOf (n : Nat) : State :=
  let caps : Capacities := { CAPS with record.processes := 8 }
  let u := UInt64.ofNat
  let row := fun {α : Type} (a : α) (none : α) (c : α) =>
    List.replicate (n + 1) a ++ List.replicate (6 - n) none ++ [c]
  let below := fun (i : Nat) (slot : UInt16) => (⟨.ofNat i, 1, slot, 1⟩ : EntryRef)
  let one := fun k o (s : Nat) => { cap k o with path := [below 7 (.ofNat s)] }
  let table := fun i : Nat =>
    table16 [one .process ⟨1, .ofNat i, 1⟩ (3 + 2 * i), one .thread ⟨2, .ofNat i, 1⟩ (4 + 2 * i),
      cap .notification ⟨4, .ofNat i, 1⟩,
      { one .process P 2 with
        rights := 1, previous := if i = 1 then below 0 0 else below (i - 1) 3
        next := if i = n then .none else below (i + 1) 3 }]
  let names := fun i : Nat =>
    [cap .process ⟨1, .ofNat i, 1⟩ (below i 0), cap .thread ⟨2, .ofNat i, 1⟩ (below i 1)]
  let pool := ⟨row (slotOf C) freeSlot kernelSlot, ⟨6 - n, n + 2, 0⟩⟩
  { F with
    caps.kernel.table :=
      { F.caps.kernel.table with
        caps
        pools.process :=
          ⟨slotOf C (quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨16, 2, 0⟩ ⟨8, 0, 0⟩ ⟨1, 1, 0⟩) ::
              List.replicate n (slotOf C
                (quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ ⟨16, 4, 0⟩ ⟨8, 0, 0⟩ ⟨1, 1, 0⟩)) ++
              List.replicate (6 - n) freeSlot ++
              [kernelSlot (quota ⟨7, u (n + 1), 0⟩ ⟨8, 0, 0⟩ ⟨u (8 - n), 1, 0⟩
                ⟨16, u (5 + 2 * n), 0⟩ ⟨u (120 - 8 * n), 0, 0⟩ ⟨u (63 - n), 3, 0⟩)],
            ⟨6 - n, n + 2, 0⟩⟩
        pools.thread := pool
        pools.notification :=
          pool8 (slotOf C :: (List.range' 1 n).map fun i => slotOf ⟨1, .ofNat i, 1⟩) (n + 1) }
    caps.kernel.audit :=
      ⟨⟨u (n + 2), 0⟩, ⟨u (n + 2), 0⟩, ⟨0, 0⟩, ⟨u (n + 1), 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held :=
      ⟨2, 0, 1⟩ :: List.replicate n ⟨4, 0, 1⟩ ++ List.replicate (6 - n) ⟨0, 0, 0⟩ ++
        [⟨5 + 2 * n, 0, 3⟩]
    caps.kernel.rootStart.childProcesses := 7
    caps.tables :=
      table16 [{ one .process P 2 with next := if n = 0 then .none else below 1 3 },
          one .thread S 3] :: (List.range' 1 n).map table ++
        List.replicate (6 - n) (table16 []) ++
        [table16 ([cap .process C, cap .thread RT,
          { cap .process P (below 0 0) with
            lastChild := if n = 0 then below 0 0 else below n 3 },
          cap .thread S (below 0 1), cap .notification N] ++ (List.range' 1 n).flatMap names)]
    caps.counts :=
      ⟨(n + 2) :: (row 2 0 1).tail, row 2 0 1, List.replicate 8 0,
        List.replicate (n + 1) 1 ++ List.replicate (7 - n) 0, [0], [0]⟩
    ledger.state.records := row (interactive 5 1) .cleared
      ⟨.control, .control, ⟨20, u (45 - 5 * n), u (19 - n)⟩, 0, 0, 0, none, .control, 0⟩
    ledger.state.table :=
      { F.ledger.state.table with
        caps
        pools.process := pool8 [] 0
        pools.thread := pool }
    ledger.creator := row (some 7) none none
    processes :=
      (List.range (n + 1)).map (fun i =>
        { Record.new with
          previousSibling := if i = 0 then none else some (i - 1)
          nextSibling := if i = n then none else some (i + 1) }) ++
        List.replicate (6 - n) .cleared ++
        [{ Record.new with firstChild := some 0, lastChild := some n }]
    homes := (List.range (n + 1)).map (fun i => some ⟨1, .ofNat i, 1⟩) ++
      List.replicate (6 - n) none ++ [some C]
    threads := row { Ipc.ThreadSlot.fresh with run := .ready } .fresh
      { Ipc.ThreadSlot.fresh with run := .running }
    waiting := row { Waits.ThreadSlot.fresh with context := CHILD } .fresh
      { Waits.ThreadSlot.fresh with context := ROOT }
    pool := ⟨0x40000000, 8, List.range' (n + 1) (7 - n),
      (List.range (n + 1)).map (fun i => [⟨i, .loaded⟩]) ++ List.replicate (7 - n) []⟩
    spaces := row (space 0) .empty (space 3)
    asids := List.replicate (n + 2) ⟨true, 1⟩ ++ List.replicate (6 - n) ⟨false, 0⟩
    addressSpaces := (List.range (n + 1)).map (fun i => some ⟨i + 2, 1⟩) ++
      List.replicate (6 - n) none ++ [some ⟨1, 1⟩]
    staged := List.replicate 8 false }

/-- `crowdOf 4`, in which three of the four, Q1, Q2 and Q3, have each registered a notification
of their own for P. -/
def crowded : State :=
  [1, 2, 3].foldl (fun s i =>
    after ((turn s i.toNat).watch ⟨⟨2, i, 1⟩, ⟨1, i, 1⟩⟩ (handle 3) (handle 2) 1 false)) (crowdOf 4)

/-! ## The errors -/

/-- Codes above 32 bits, also of the root, which then does not halt. -/
theorem exitInvalidExitCode :
    (turn F 0).exit byP 4294967296 10 false = .error .invalidExitCode ∧
      (turn F 0).exit byP 18446744073709551615 10 false = .error .invalidExitCode ∧
      F.exit byR 4294967296 10 false = .error .invalidExitCode := by
  decide +kernel

/-- A handle whose slot is beyond the 16 of the table; one of a slot never filled; the old
handle of a slot that has been filled again; and that of the thread S. -/
theorem killBadHandle :
    F.kill byR (handle 16) 10 false = .error .invalidHandle ∧
      F.kill byR (handle 7) 10 false = .error .noCapability ∧
      (refilled 2).kill byR (handle 5) 10 false = .error .staleHandle ∧
      F.kill byR (handle 3) 10 false = .error .wrongType := by
  decide +kernel

/-- The capability of R to P, which it has reaped. -/
theorem killStaleReference : reaped.kill byR (handle 2) 30 false = .error .staleReference := by
  decide +kernel

/-- A capability with OBSERVE alone, without CONTROL. -/
theorem killPermissionDenied :
    (derived 2 1).kill byR (handle 7) 10 false = .error .permissionDenied := by
  decide +kernel

/-- The target of a pending revocation, by R; a capability in its subtree, by Q; and the
source of a pending move. -/
theorem killPending :
    (revoking 2).kill byR (handle 2) 10 false = .error .revocationPending ∧
      (turn (revoking 2) 1).kill byQ (handle 3) 10 false = .error .revocationPending ∧
      (moving 2).kill byR (handle 2) 10 false = .error .transferPending := by
  decide +kernel

/-- Selectors other than 0 and 1. -/
theorem queryInvalidSelector :
    F.query byR (handle 2) 2 = .error .invalidSelector ∧
      F.query byR (handle 2) 18446744073709551615 = .error .invalidSelector := by
  decide +kernel

/-- The four handles of `killBadHandle`. -/
theorem queryBadHandle :
    F.query byR (handle 16) 0 = .error .invalidHandle ∧
      F.query byR (handle 7) 0 = .error .noCapability ∧
      (refilled 2).query byR (handle 5) 0 = .error .staleHandle ∧
      F.query byR (handle 3) 0 = .error .wrongType := by
  decide +kernel

/-- The capability of R to P, which it has reaped. -/
theorem queryStaleReference : reaped.query byR (handle 2) 0 = .error .staleReference := by
  decide +kernel

/-- A capability with CONTROL alone, without OBSERVE. -/
theorem queryPermissionDenied :
    (derived 2 2).query byR (handle 7) 0 = .error .permissionDenied := by
  decide +kernel

/-- The three handles of `killPending`. -/
theorem queryPending :
    (revoking 2).query byR (handle 2) 0 = .error .revocationPending ∧
      (turn (revoking 2) 1).query byQ (handle 3) 0 = .error .revocationPending ∧
      (moving 2).query byR (handle 2) 0 = .error .transferPending := by
  decide +kernel

/-- The four handles of `killBadHandle`. -/
theorem reapBadHandle :
    F.reap byR (handle 16) 10 false = .error .invalidHandle ∧
      F.reap byR (handle 7) 10 false = .error .noCapability ∧
      (refilled 2).reap byR (handle 5) 10 false = .error .staleHandle ∧
      F.reap byR (handle 3) 10 false = .error .wrongType := by
  decide +kernel

/-- A second reap of P. -/
theorem reapStaleReference : reaped.reap byR (handle 2) 30 false = .error .staleReference := by
  decide +kernel

/-- A capability with OBSERVE alone, without CONTROL. -/
theorem reapPermissionDenied :
    (derived 2 1).reap byR (handle 7) 10 false = .error .permissionDenied := by
  decide +kernel

/-- The three handles of `killPending`. -/
theorem reapPending :
    (revoking 2).reap byR (handle 2) 10 false = .error .revocationPending ∧
      (turn (revoking 2) 1).reap byQ (handle 3) 10 false = .error .revocationPending ∧
      (moving 2).reap byR (handle 2) 10 false = .error .transferPending := by
  decide +kernel

/-- Q, which has CONTROL over P and does not own it, while P is alive, dying and dead; and the
two processes that no caller owns for a reap by itself: the root, by R, and P, by P. -/
theorem reapNotOwner :
    (turn (give F R (handle 2) 3 Q 3) 1).reap byQ (handle 3) 10 false = .error .notOwner ∧
      (turn exited 1).reap byQ (handle 3) 30 false = .error .notOwner ∧
      (turn dead 1).reap byQ (handle 3) 30 false = .error .notOwner ∧
      F.reap byR (handle 0) 10 false = .error .notOwner ∧
      (turn F 0).reap byP (handle 0) 10 false = .error .notOwner := by
  decide +kernel

/-- The owner of P, while P is alive and while it is dying. -/
theorem reapInvalidState :
    F.reap byR (handle 2) 10 false = .error .invalidState ∧
      exited.reap byR (handle 2) 30 false = .error .invalidState := by
  decide +kernel

/-- No bit. -/
theorem watchInvalidBits : F.watch byR (handle 2) (handle 4) 0 false = .error .invalidBits := by
  decide +kernel

/-- The four handles of `killBadHandle` as that of the process, and four of the same kinds as
that of the notification, of which the last names the process P. -/
theorem watchBadHandle :
    F.watch byR (handle 16) (handle 4) 1 false = .error .invalidHandle ∧
      F.watch byR (handle 7) (handle 4) 1 false = .error .noCapability ∧
      (refilled 2).watch byR (handle 5) (handle 4) 1 false = .error .staleHandle ∧
      F.watch byR (handle 3) (handle 4) 1 false = .error .wrongType ∧
      F.watch byR (handle 2) (handle 16) 1 false = .error .invalidHandle ∧
      F.watch byR (handle 2) (handle 7) 1 false = .error .noCapability ∧
      (refilled 4).watch byR (handle 2) (handle 5) 1 false = .error .staleHandle ∧
      F.watch byR (handle 2) (handle 2) 1 false = .error .wrongType := by
  decide +kernel

/-- P, which has been reaped; and M, which went with the destruction of Q. -/
theorem watchStaleReference :
    reaped.watch byR (handle 2) (handle 4) 1 false = .error .staleReference ∧
      orphaned.watch byR (handle 2) (handle 7) 1 false = .error .staleReference := by
  decide +kernel

/-- A capability to P with CONTROL alone, and one to N with WAIT alone. -/
theorem watchPermissionDenied :
    (derived 2 2).watch byR (handle 7) (handle 4) 1 false = .error .permissionDenied ∧
      (derived 4 2).watch byR (handle 2) (handle 7) 1 false = .error .permissionDenied := by
  decide +kernel

/-- The three handles of `killPending` as that of the process, and as that of the
notification, there of N, with the capability of Q to itself as the process. -/
theorem watchPending :
    (revoking 2).watch byR (handle 2) (handle 4) 1 false = .error .revocationPending ∧
      (turn (revoking 2) 1).watch byQ (handle 3) (handle 2) 1 false = .error .revocationPending ∧
      (moving 2).watch byR (handle 2) (handle 4) 1 false = .error .transferPending ∧
      (revoking 4).watch byR (handle 2) (handle 4) 1 false = .error .revocationPending ∧
      (turn (revoking 4) 1).watch byQ (handle 0) (handle 3) 1 false = .error .revocationPending ∧
      (moving 4).watch byR (handle 2) (handle 4) 1 false = .error .transferPending := by
  decide +kernel

/-- The fourth observer finds the positions 1 to 3 in use, and position 0, which is free, is
the owner's; and the owner, whose N is in position 0, finds none for another
notification. -/
theorem watchWatchCapacity :
    let r : Ipc.Party := ⟨RT, C⟩
    (crowded.recordAt 0).watches =
        [none, some ⟨⟨4, 1, 1⟩, 1⟩, some ⟨⟨4, 2, 1⟩, 1⟩, some ⟨⟨4, 3, 1⟩, 1⟩] ∧
      (turn crowded 4).watch ⟨⟨2, 4, 1⟩, ⟨1, 4, 1⟩⟩ (handle 3) (handle 2) 1 false =
        .error .watchCapacity ∧
      let s := after ((turn crowded 7).watch r (handle 2) (handle 4) 1 false)
      (s.recordAt 0).watches.head? = some (some ⟨N, 1⟩) ∧
        (notification s C 13).watch r (handle 2) (handle 13) 1 false =
          .error .watchCapacity := by
  decide +kernel

/-! ## The order of the errors -/

/-- An invalid code of the root, which would halt: the check of the code comes first. -/
theorem exitErrorOrder :
    F.exit byR 4294967296 10 false = .error .invalidExitCode ∧
      F.exit byR 4294967295 10 false = .ok (F, .halt) := by
  decide +kernel

/-- Two rules broken by one handle, in the order of the checks: a slot closed, by its old
handle; that handle after the slot has got a capability of another kind; a capability to the
reaped thread S; one to the reaped P, without CONTROL; one without CONTROL in the subtree of
a pending revocation; the source of a pending move in such a subtree; and the source of a
pending move that names the root, which would halt, as it does for the handle of a
capability in no transfer. A capability to the root in the subtree of a pending revocation
does not halt either. -/
theorem killErrorOrder :
    closed.kill byR (handle 5) 10 false = .error .noCapability ∧
      (refilled 3).kill byR (handle 5) 10 false = .error .staleHandle ∧
      reaped.kill byR (handle 3) 30 false = .error .wrongType ∧
      (reapedWith 1).kill byR (handle 8) 30 false = .error .staleReference ∧
      (revoke (derived 2 1) R (handle 2)).kill byR (handle 7) 10 false =
        .error .permissionDenied ∧
      (movingRevoked 2).kill byR (handle 7) 10 false = .error .revocationPending ∧
      (moving 0).kill byR (handle 0) 10 false = .error .transferPending ∧
      F.kill byR (handle 0) 10 false = .ok (F, .halt) ∧
      (revoke (derived 0 7) R (handle 0)).kill byR (handle 7) 10 false =
        .error .revocationPending := by
  decide +kernel

/-- An invalid selector with a slot beyond the table; and the first six handles of
`killErrorOrder`, those without a right here without OBSERVE. -/
theorem queryErrorOrder :
    F.query byR (handle 16) 2 = .error .invalidSelector ∧
      closed.query byR (handle 5) 0 = .error .noCapability ∧
      (refilled 3).query byR (handle 5) 0 = .error .staleHandle ∧
      reaped.query byR (handle 3) 0 = .error .wrongType ∧
      (reapedWith 2).query byR (handle 8) 0 = .error .staleReference ∧
      (revoke (derived 2 2) R (handle 2)).query byR (handle 7) 0 = .error .permissionDenied ∧
      (movingRevoked 2).query byR (handle 7) 0 = .error .revocationPending := by
  decide +kernel

/-- The first six handles of `killErrorOrder`; Q, which does not own P, while P is alive; the
source of a pending move of Q, which does not own P; and its capability in the subtree of a
pending revocation. -/
theorem reapErrorOrder :
    closed.reap byR (handle 5) 10 false = .error .noCapability ∧
      (refilled 3).reap byR (handle 5) 10 false = .error .staleHandle ∧
      reaped.reap byR (handle 3) 30 false = .error .wrongType ∧
      (reapedWith 1).reap byR (handle 8) 30 false = .error .staleReference ∧
      (revoke (derived 2 1) R (handle 2)).reap byR (handle 7) 10 false =
        .error .permissionDenied ∧
      (turn (give F R (handle 2) 3 Q 3) 1).reap byQ (handle 3) 10 false = .error .notOwner ∧
      (movingRevoked 2).reap byR (handle 7) 10 false = .error .revocationPending ∧
      (turn (move (give F R (handle 2) 7 Q 3) Q (handle 3) 7 R 7) 1).reap byQ (handle 3) 10 false =
        .error .transferPending ∧
      (turn (revoking 2) 1).reap byQ (handle 3) 10 false = .error .revocationPending := by
  decide +kernel

/-- No bit, with a slot beyond the table. For the process, and then for the notification: a
slot closed, by its old handle; that handle after the slot has got a capability of another
kind; and a capability to the reaped thread S. A reaped process and a slot of the
notification beyond the table, both at the place of the handles, where that of the process
decides. A released notification and a process without OBSERVE; a notification without SIGNAL
and a process in a pending revocation; and both rights missing, for which both lookups give
the same error. In built states: the process the source of a pending move in the subtree of a
pending revocation; the process the source of a move and the notification in a revocation;
the notification both at once; and it the source of a move with no position free. The last
is reached: the notification in a revocation with no position free, for which an ordinary
capability gives `WatchCapacity`. -/
theorem watchErrorOrder :
    F.watch byR (handle 16) (handle 4) 0 false = .error .invalidBits ∧
      closed.watch byR (handle 5) (handle 4) 1 false = .error .noCapability ∧
      (refilled 3).watch byR (handle 5) (handle 4) 1 false = .error .staleHandle ∧
      reaped.watch byR (handle 3) (handle 4) 1 false = .error .wrongType ∧
      closed.watch byR (handle 2) (handle 5) 1 false = .error .noCapability ∧
      (refilled 3).watch byR (handle 2) (handle 5) 1 false = .error .staleHandle ∧
      reaped.watch byR (handle 5) (handle 3) 1 false = .error .wrongType ∧
      reaped.watch byR (handle 2) (handle 16) 1 false = .error .staleReference ∧
      orphaned.watch byR (handle 8) (handle 7) 1 false = .error .staleReference ∧
      (derive (revoking 2) R (handle 4) 2 7).watch byR (handle 2) (handle 7) 1 false =
        .error .permissionDenied ∧
      (derive (derived 2 2) R (handle 4) 2 8).watch byR (handle 7) (handle 8) 1 false =
        .error .permissionDenied ∧
      (movingRevoked 2).watch byR (handle 7) (handle 4) 1 false = .error .revocationPending ∧
      (revoke (give (moving 2) R (handle 4) 7 Q 4) R (handle 4)).watch byR (handle 2) (handle 4) 1
        false = .error .transferPending ∧
      (movingRevoked 4).watch byR (handle 2) (handle 7) 1 false = .error .revocationPending ∧
      (move full R (handle 10) 7 Q 3).watch byR (handle 2) (handle 10) 1 false =
        .error .transferPending ∧
      (revoke (give full R (handle 10) 7 Q 3) R (handle 10)).watch byR (handle 2) (handle 10) 1
        false = .error .revocationPending ∧
      full.watch byR (handle 2) (handle 10) 1 false = .error .watchCapacity := by
  decide +kernel

/-! ## The position of a registration -/

/-- The position of a registration. With all four in use, a registration of a notification
that has one joins it, in position 2 here. N registered by Q, in position 1, is joined there by
R, whose position 0 stays free; and registered by R, in position 0, it is joined there by Q. A
registration in position 0 whose notification is no longer live gives the position to the
next one of R. While N of R is in position 0, another notification of R takes the lowest free
one of the positions 1 to 3: position 2 after that of Q. -/
theorem watchSlots :
    let two : State := give (give F R (handle 2) 1 Q 3) R (handle 4) 1 Q 4
    let byOwner : State → UInt64 → UInt64 → State := fun s x b =>
      after ((turn s 7).watch byR (handle 2) (handle x) b false)
    let byOther : State → UInt64 → UInt64 → State := fun s x b =>
      after ((turn s 1).watch byQ (handle 3) (handle x) b false)
    let watches : State → List (Option Registration) := fun s => (s.recordAt 0).watches
    watches (byOwner full 8 2) =
        [some ⟨N, 1⟩, some ⟨⟨4, 2, 1⟩, 1⟩, some ⟨⟨4, 3, 1⟩, 3⟩, some ⟨⟨4, 4, 1⟩, 1⟩] ∧
      watches (byOwner (byOther two 4 1) 4 2) = [none, some ⟨N, 3⟩, none, none] ∧
      watches (byOther (byOwner two 4 1) 4 2) = [some ⟨N, 3⟩, none, none, none] ∧
      watches (byOwner (close (byOwner (notification F R 7) 7 1) R (handle 7)) 4 1) =
        [some ⟨N, 1⟩, none, none, none] ∧
      watches (byOwner (byOther (byOwner (notification two R 7) 4 1) 2 1) 7 1) =
        [some ⟨N, 1⟩, some ⟨M, 1⟩, some ⟨⟨4, 2, 1⟩, 1⟩, none] := by
  decide +kernel

end Krepi.Spec.Lifecycle.Witnesses
