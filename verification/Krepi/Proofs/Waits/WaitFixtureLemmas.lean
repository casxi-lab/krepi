module

public import Krepi.SpecTests.Waits.Stp
public import Krepi.Proofs.Ipc.StpFixtureLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: literal states of the specification tests

The kernel decides a specification test by evaluating its steps from the
fixture. It evaluates lazily, and a write of the capabilities component on a
state that an entry of this component has just written, still an unevaluated
term, costs it far more than on a state written out, so the tests are decided
from literal states:

- `LF` and `LF4`, the fixtures `F` and `F4` (`F_eq`, `F4_eq`);
- `LN`, `F` after a signal to N, for `SignalsRejected` (`obs_signalled`);
- `LS` and `LQ`, `F4` after `SET` and after `QUEUE`, for `WinnersAccepted`,
  `WinnersRejected` and `ReleasesAccepted` (`obs_queue`, `obs_queue_append`);
- `LB` and `LR`, `F4` before and after the revocation of `REVOKED`, for
  `RevocationsAccepted` and `RevocationsRejected` (`obs_revoked`,
  `obs_revoked_append`).

Each literal is checked by one kernel decision; `obs_after` and `obs_append` say
what a case gives after leading steps whose state is known. The last two
conjuncts of `RevocationsAccepted` are theorems of their own (`revokedCall`,
`revokedReceive`), decided from `LF4`. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitFixtureLemmas

open Krepi.Spec Krepi.Spec.Waits Krepi.SpecTests.Waits
open Krepi.Proofs.Ipc.StpFixtureLemmas (pslot owned brec)
open Krepi.Proofs.Ipc.StpFixtureLemmas renaming cap → entry

attribute [local instance] Krepi.Proofs.Ipc.StpFixtureLemmas.instDecidableEqExcept

/-! ## Steps with a known state -/

/-- The state after the steps `l` from `s`, or the error of the first that
fails. -/
def after (s : Joint) (l : List Step) : Except StepError Joint := l.foldlM (fun s g => g s) s

/-- The state after further steps `l₂`, where the state after the steps `l₁` is
`s'`. -/
theorem after_append {s s' : Joint} {l₁ l₂ : List Step} (h : after s l₁ = .ok s') :
    after s (l₁ ++ l₂) = after s' l₂ := by
  simp only [after] at h ⊢; rw [List.foldlM_append, h]; rfl

/-- What a case gives when the state after its steps is `s'`. -/
theorem obs_after {α : Type} {s s' : Joint} {l : List Step} {f : Joint → Except StepError α}
    (h : after s l = .ok s') : obs s l f = f s' := by
  simp only [obs, after] at h ⊢; rw [h]; rfl

/-- What a case gives after leading steps `l₁` whose state is `s'`. -/
theorem obs_append {α : Type} {s s' : Joint} {l₁ l₂ : List Step}
    {f : Joint → Except StepError α} (h : after s l₁ = .ok s') :
    obs s (l₁ ++ l₂) f = obs s' l₂ f := by
  simp only [obs, after] at h ⊢; rw [List.foldlM_append, h]; rfl

/-! ## The fixtures -/

/-- A thread slot of the fixtures: fresh, with the saved context of the
builder. -/
def saved : ThreadSlot := { ThreadSlot.fresh with context := savedContext }

/-- The joint state of the capabilities state `c`, the notifications, the
threads and the deadline table of this component, and the ledger, the
endpoints, the threads and the dispatch of the IPC component. -/
def joint (c : Capabilities.State) (ns : List Notification) (ts : List ThreadSlot) (d : Ends)
    (l : BudgetLedger.Composed) (es : List Ipc.Endpoint) (is : List Ipc.ThreadSlot)
    (r : Option Ipc.Dispatch) : Joint :=
  ⟨⟨c, ns, ts, d, BOUNDS⟩, ⟨c, l, es, is, r⟩⟩

/-- The table of the process of process slot `p` in `F4`: its notification and its
endpoint, both of slot `i`, and two capabilities to the endpoint of slot `j`, the
first derived from the second. -/
def ringTable (p i j : UInt32) : List Capabilities.Entry :=
  [entry .notification 3 ⟨4, i, 1⟩ 0, entry .endpoint 2 ⟨3, i, 1⟩ 0,
    { entry .endpoint 1 ⟨3, j, 1⟩ 9 with path := [⟨p, 1, 3, 1⟩] },
    { entry .endpoint 5 ⟨3, j, 1⟩ 0 with firstChild := ⟨p, 1, 2, 1⟩, lastChild := ⟨p, 1, 2, 1⟩ }] ++
    List.replicate 8 Capabilities.Entry.fresh

/-- The fixture `F`. -/
def LF : Joint :=
  joint ⟨⟨⟨⟨3, 3, 1, 2, 1, 12, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1, ⟨⟨[.fresh, pslot 12 2, pslot 12 3],
    ⟨1, 2, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1, owned 2], ⟨0, 3, 0⟩⟩,
    ⟨[owned 2], ⟨0, 1, 0⟩⟩, ⟨[owned 2, owned 2], ⟨0, 2, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩],
    ⟨0, 1, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩, [List.replicate 12 Capabilities.Entry.fresh,
    [entry .notification 3 ⟨4, 0, 1⟩ 0, entry .endpoint 1 ⟨3, 0, 1⟩ 0] ++
      List.replicate 10 Capabilities.Entry.fresh,
    [entry .notification 3 ⟨4, 1, 1⟩ 0, entry .endpoint 2 ⟨3, 0, 1⟩ 0,
      entry .notification 15 ⟨4, 0, 1⟩ 0] ++ List.replicate 9 Capabilities.Entry.fresh],
    ⟨List.replicate 3 0, List.replicate 3 0, [2], [2, 1], [0], [0]⟩⟩
    [.cleared, .cleared] (List.replicate 3 saved) .none ⟨⟨⟨0, 100, ⟨20, 50, 20⟩, 10,
    ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩, true⟩, [⟨.control, .control, ⟨20, 10, 20⟩, 0, 0, 0, none,
    .control, 0⟩, ⟨.interactive, .interactive, ⟨0, 20, 0⟩, 0, 0, 0, none, .interactive, 0⟩,
    ⟨.interactive, .interactive, ⟨0, 20, 0⟩, 0, 0, 0, none, .interactive, 0⟩], ⟨⟨⟨3, 3, 1, 2, 1, 12,
    1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1, ⟨⟨List.replicate 3 Objects.Slot.fresh, ⟨3, 0, 0⟩⟩,
    ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1, owned 2], ⟨0, 3, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩,
    ⟨[.fresh, .fresh], ⟨2, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩,
    ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩⟩, [none, some 0, some 0], List.replicate 3 none⟩
    [⟨⟨2, 2, 1⟩, none, none, none⟩] (List.replicate 3 Ipc.ThreadSlot.fresh) none

/-- The fixture `F4`. -/
def LF4 : Joint :=
  joint ⟨⟨⟨⟨5, 5, 4, 4, 1, 12, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1, ⟨⟨[.fresh] ++ List.replicate 4
    (pslot 12 4), ⟨1, 4, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1, owned 2, owned 3,
    owned 4], ⟨0, 5, 0⟩⟩, ⟨[owned 1, owned 2, owned 3, owned 4], ⟨0, 4, 0⟩⟩, ⟨[owned 1, owned 2,
    owned 3, owned 4], ⟨0, 4, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩,
    ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩, [List.replicate 12 Capabilities.Entry.fresh, ringTable 1 0 1,
    ringTable 2 1 2, ringTable 3 2 3, ringTable 4 3 0], ⟨List.replicate 5 0,
    List.replicate 5 0, List.replicate 4 3, List.replicate 4 1, [0], [0]⟩⟩
    (List.replicate 4 Notification.cleared) (List.replicate 5 saved) .none
    ⟨⟨⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩,
    true⟩, [⟨.control, .control, ⟨20, 34, 20⟩, 0, 0, 0, none, .control, 0⟩] ++ List.replicate 4
    (brec none), ⟨⟨⟨5, 5, 4, 4, 1, 12, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1,
    ⟨⟨List.replicate 5 Objects.Slot.fresh, ⟨5, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1,
    owned 2, owned 3, owned 4], ⟨0, 5, 0⟩⟩, ⟨List.replicate 4 Objects.Slot.fresh, ⟨4, 0, 0⟩⟩,
    ⟨List.replicate 4 Objects.Slot.fresh, ⟨4, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩,
    ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩⟩, [none] ++ List.replicate 4 (some 0), List.replicate 5 none⟩
    [⟨⟨2, 1, 1⟩, none, none, none⟩, ⟨⟨2, 2, 1⟩, none, none, none⟩, ⟨⟨2, 3, 1⟩, none, none, none⟩,
    ⟨⟨2, 4, 1⟩, none, none, none⟩] (List.replicate 5 Ipc.ThreadSlot.fresh) none

/-- The fixture `F` is `LF`. -/
theorem F_eq : F = LF := by decide +kernel

/-- The fixture `F4` is `LF4`. -/
theorem F4_eq : F4 = LF4 := by decide +kernel

/-! ## The states after leading steps -/

/-- The capability tables `ts` with the entry `e` in slot `j` of the table of
process slot `p`. -/
def put (ts : List (List Capabilities.Entry)) (p j : Nat) (e : Capabilities.Entry) :
    List (List Capabilities.Entry) :=
  ts.set p ((ts.getD p []).set j e)

/-- A thread that waits directly on the notification of slot `n` through slot `j`
of the table of process slot `p`, with its links in the two queues. -/
def waiter (p : UInt32) (j : UInt16) (n : UInt32) (q d : Links) : ThreadSlot :=
  { saved with
    wait := ⟨.notification, some ⟨4, n, 1⟩, [⟨p, 1, j, 1⟩], 1, 0, .six, none, q, d, .none⟩ }

/-- A thread that waits on its wait set with the registrations `rs`. -/
def setWaiter (rs : List (Option Registration)) : ThreadSlot :=
  { saved with
    wait := ⟨.waitSet, none, [], 1, 0, .six, none, .none, .none, .none⟩, registrations := rs }

/-- The thread of `waiter` in the IPC component. -/
def ipcWaiter (p : UInt32) (j : UInt16) (n : UInt32) : Ipc.ThreadSlot :=
  { Ipc.ThreadSlot.fresh with
    wait := ⟨.other, ⟨4, n, 1⟩, [⟨p, 1, j, 1⟩], 1, 0, none, none, none⟩ }

/-- The thread of `setWaiter` in the IPC component, with the endpoints `es`
registered. -/
def ipcSetWaiter (es : List Objects.ObjectRef) : Ipc.ThreadSlot :=
  { Ipc.ThreadSlot.fresh with wait := ⟨.waitSet es, ⟨0, 0, 0⟩, [], 1, 0, none, none, none⟩ }

/-- The registrations of `SET`, with the links `l` in the waiter queue of N3. -/
def registered (l : Links) : List (Option Registration) :=
  [some ⟨⟨.notification, ⟨4, 0, 1⟩, ⟨1, 1, 0, 1⟩⟩, .none⟩,
    some ⟨⟨.endpoint, ⟨3, 0, 1⟩, ⟨1, 1, 1, 1⟩⟩, .none⟩, none,
    some ⟨⟨.notification, ⟨4, 3, 1⟩, ⟨1, 1, 8, 1⟩⟩, l⟩]

/-- `F` after a signal of 1 by the kernel to N: its word is 1. -/
def LN : Joint := { LF with waits.notifications := [⟨1, .none, .none⟩, .cleared] }

/-- `F4` after `SET`: T0 holds a capability to N3 and its three registrations. -/
def LS : Joint :=
  joint { LF4.waits.caps with
      objects.pools.process := ⟨[.fresh, pslot 12 5, pslot 12 4, pslot 12 4, pslot 12 4],
        ⟨1, 4, 0⟩⟩
      tables := put LF4.waits.caps.tables 1 8 (entry .notification 2 ⟨4, 3, 1⟩ 0)
      counts.notification := [1, 1, 1, 2] }
    LF4.waits.notifications
    [saved, { saved with registrations := registered .none }, saved, saved, saved]
    .none LF4.ipc.ledger LF4.ipc.endpoints LF4.ipc.threads none

/-- `F4` after `QUEUE`: T0, T2 and T1 in the waiter queue of N3, T2 and T1 in its
direct queue, and T0 in the waiter queue of N0. -/
def LQ : Joint :=
  joint { LS.waits.caps with
      objects.pools.process := ⟨[.fresh, pslot 12 5, pslot 12 5, pslot 12 5, pslot 12 4],
        ⟨1, 4, 0⟩⟩
      tables := put (put LS.waits.caps.tables 2 8 (entry .notification 2 ⟨4, 3, 1⟩ 0))
        3 8 (entry .notification 2 ⟨4, 3, 1⟩ 0)
      counts.notification := [1, 1, 1, 4] }
    [⟨0, ⟨some 1, some 1⟩, .none⟩, .cleared, .cleared, ⟨0, ⟨some 1, some 2⟩, ⟨some 3, some 2⟩⟩]
    [saved, setWaiter (registered ⟨none, some 3⟩), waiter 2 8 3 ⟨some 3, none⟩ ⟨some 3, none⟩,
      waiter 3 8 3 ⟨some 1, some 2⟩ ⟨none, some 2⟩, saved]
    .none LF4.ipc.ledger LF4.ipc.endpoints
    [.fresh, ipcSetWaiter [⟨3, 0, 1⟩], ipcWaiter 2 8 3, ipcWaiter 3 8 3, .fresh] none

/-- `F4` after the steps of `REVOKED` but the last: T0, T2 on its wait set and T3
in the waiter queue of N1, T0 and T3 in its direct queue, T2 in the waiter
queue of N2, and T0 and T2 through copies of the capability of T1. -/
def LB : Joint :=
  joint { LF4.waits.caps with
      objects.pools.process := ⟨[.fresh] ++ List.replicate 4 (pslot 12 5), ⟨1, 4, 0⟩⟩
      tables := put (put (put (put LF4.waits.caps.tables
        1 8 { entry .notification 2 ⟨4, 1, 1⟩ 0 with
          path := [⟨2, 1, 8, 1⟩], next := ⟨3, 1, 8, 1⟩ })
        2 8 { entry .notification 15 ⟨4, 1, 1⟩ 0 with
          firstChild := ⟨1, 1, 8, 1⟩, lastChild := ⟨3, 1, 8, 1⟩ })
        3 8 { entry .notification 2 ⟨4, 1, 1⟩ 0 with
          path := [⟨2, 1, 8, 1⟩], previous := ⟨1, 1, 8, 1⟩ })
        4 9 (entry .notification 2 ⟨4, 1, 1⟩ 0)
      counts.notification := [1, 5, 1, 1] }
    [.cleared, ⟨0, ⟨some 1, some 4⟩, ⟨some 1, some 4⟩⟩, ⟨0, ⟨some 3, some 3⟩, .none⟩, .cleared]
    [saved, waiter 1 8 1 ⟨none, some 3⟩ ⟨none, some 4⟩, saved,
      setWaiter [some ⟨⟨.notification, ⟨4, 2, 1⟩, ⟨3, 1, 0, 1⟩⟩, .none⟩,
        some ⟨⟨.notification, ⟨4, 1, 1⟩, ⟨3, 1, 8, 1⟩⟩, ⟨some 1, some 4⟩⟩, none, none],
      waiter 4 9 1 ⟨some 3, none⟩ ⟨some 1, none⟩]
    .none LF4.ipc.ledger LF4.ipc.endpoints
    [.fresh, ipcWaiter 1 8 1, .fresh, ipcSetWaiter [], ipcWaiter 4 9 1] none

/-- `F4` after `REVOKED`: the capability of T1 marked, the waits of T0 and T2 over
and paused, T3 alone in the queues of N1, and T1 running since 2. -/
def LR : Joint :=
  joint { LB.waits.caps with
      tables := put LB.waits.caps.tables 2 8 { entry .notification 15 ⟨4, 1, 1⟩ 0 with
        revocation := .removing, firstChild := ⟨1, 1, 8, 1⟩, lastChild := ⟨3, 1, 8, 1⟩ } }
    [.cleared, ⟨0, ⟨some 4, some 4⟩, ⟨some 4, some 4⟩⟩, .cleared, .cleared]
    [saved,
      { saved with
        wait := ⟨.none, some ⟨4, 1, 1⟩, [⟨1, 1, 8, 1⟩], 1, 0, .six, some ⟨1, 1, 8, 1⟩, .none,
          .none, .none⟩
        results := only .revoked }, saved,
      { saved with
        wait := ⟨.none, none, [], 1, 0, .six, some ⟨3, 1, 8, 1⟩, .none, .none, .none⟩
        registrations := [some ⟨⟨.notification, ⟨4, 2, 1⟩, ⟨3, 1, 0, 1⟩⟩, .none⟩, none, none, none]
        results := report [] [1] },
      waiter 4 9 1 .none .none]
    .none LF4.ipc.ledger LF4.ipc.endpoints
    [.fresh, { Ipc.ThreadSlot.fresh with
      wait := ⟨.none, ⟨4, 1, 1⟩, [⟨1, 1, 8, 1⟩], 1, 0, some ⟨1, 1, 8, 1⟩, none, none⟩ },
      { Ipc.ThreadSlot.fresh with run := .running },
      { Ipc.ThreadSlot.fresh with
        wait := ⟨.none, ⟨0, 0, 0⟩, [], 1, 0, some ⟨3, 1, 8, 1⟩, none, none⟩ }, ipcWaiter 4 9 1]
    (some ⟨2, 2, ⟨2, 2, 1⟩⟩)

/-- The state of `F` after a signal of 1 by the kernel to N is `LN`. -/
theorem signalled_ok : after LF [ks 0 1] = .ok LN := by decide +kernel

/-- The state of `F4` after `SET` is `LS`. -/
theorem set_ok : after LF4 SET = .ok LS := by decide +kernel

/-- The state of `F4` after `QUEUE` is `LQ`. -/
theorem queue_ok : after LF4 QUEUE = .ok LQ := by
  have h : after LS [ins T1 8 3 2, ins T2 8 3 2, sw T0 0 1, wt T2 8 0 2, wt T1 8 0 3] =
    .ok LQ := by decide +kernel
  exact (after_append set_ok).trans h

/-- The state of `F4` after the steps of `REVOKED` but the last is `LB`. -/
theorem blocked_ok :
    after LF4 [ins T1 8 1 15, sd T1 2 T0, sd T1 2 T2, ins T3 9 1 2, ad T2 0 0, ad T2 1 8,
      wt T0 8 0 1, sw T2 0 1, wt T3 9 0 1] = .ok LB := by
  decide +kernel

/-- The state of `F4` after `REVOKED` is `LR`. -/
theorem revoked_ok : after LF4 REVOKED = .ok LR := by
  have h : after LB [rv T1 2] = .ok LR := by decide +kernel
  exact (after_append blocked_ok).trans h

/-! ## The cases from them -/

variable {α : Type} {l : List Step} {f : Joint → Except StepError α}

/-- A case on `F` whose first step is a signal of 1 by the kernel to N. -/
theorem obs_signalled : obs LF (ks 0 1 :: l) f = obs LN l f := obs_append (l₂ := l) signalled_ok

/-- A case on `F4` with the steps of `QUEUE`. -/
theorem obs_queue : obs LF4 QUEUE f = f LQ := obs_after queue_ok

/-- A case on `F4` with further steps after those of `QUEUE`. -/
theorem obs_queue_append : obs LF4 (QUEUE ++ l) f = obs LQ l f := obs_append queue_ok

/-- A case on `F4` with the steps of `REVOKED`. -/
theorem obs_revoked : obs LF4 REVOKED f = f LR := obs_after revoked_ok

/-- A case on `F4` with further steps after those of `REVOKED`. -/
theorem obs_revoked_append : obs LF4 (REVOKED ++ l) f = obs LR l f := obs_append revoked_ok

/-- The fourth conjunct of `RevocationsAccepted`: a revocation ends and pauses a
call of T0 through a copy of a capability to E1. -/
theorem revokedCall :
    obs LF4 [fun s => (install s T1 8 .endpoint (ER 1) 13).map (·.1), sd T1 1 T0,
        fun s => (callBy s T0 (h 8 1) 1 2 0 1).map (·.1), rv T1 2]
        (fun s => .ok (paused T0 s)) =
      .ok ⟨only .revoked, some (cap T0 8), .blocked⟩ := by
  decide +kernel

/-- The fifth conjunct of `RevocationsAccepted`: a revocation ends and pauses a
receive of T0 on E0 through a copy, and its next step makes T0 ready. -/
theorem revokedReceive :
    [[rv T1 2], [rv T1 2, rv T1 3]].map (fun l => obs LF4 ([
        fun s => (install s T1 8 .endpoint (ER 0) 15).map (·.1), sd T1 2 T0,
        fun s => (receiveBy s T0 (h 8 1) 0 1).map (·.1)] ++ l)
        fun s => .ok (paused T0 s)) =
      [.ok ⟨only .revoked, some (cap T0 8), .blocked⟩, .ok ⟨only .revoked, none, .ready⟩] := by
  decide +kernel

end Krepi.Proofs.Waits.WaitFixtureLemmas
