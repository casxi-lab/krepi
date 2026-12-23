module

public import Krepi.Spec.Waits.Notification
public import Krepi.Spec.Waits.Deadline
public import Krepi.Spec.Waits.Release

/-!
# Waits: the shared fields as transactions that hold a token

The three shared rows of the contract's `State fields`
(`docs/domains/ipc-waits/waits/contract.md`):

- the word, the waiter queue and the direct queue of each notification, under
  the token of the notification slot;
- the `queue` and `direct` links of each wait record and the links of each
  registration, under the token of the notification whose queue they link; the
  `queue` links of a queued call are in the queue of an endpoint, under the
  token of that endpoint, and only the IPC component writes them, so that
  token is a token of its specification and not of this one;
- the `deadlines` links of each wait record and the ends of the deadline
  table, under the token of the deadline table.

The other fields of the wait record and the registrations are per-thread: the
CPU that runs the thread owns them, and while the thread waits the token of
the object that it waits on covers them, which every completer of that wait
holds: that of the notification, those of the sources of a wait set, that of
the deadline table for a sleep, and that of the endpoint for a wait of the IPC
component. The capability tables and the object table are covered by their own
tokens (`Krepi.Spec.Capabilities.Tokens`, `Krepi.Spec.Objects.Tokens`).

Every entry that reads or writes a shared field is here a transaction that
takes, during its checks, the tokens of the keys that it names and releases
them after its write-back. A transaction whose tokens do not cover one of its
keys is not enabled and gives none. The other seven entries, `check_source`,
`wait_set_add`, `wait_set_remove`, `sources`, `deliver`, `revoked` and
`unpause`, read and write no word and no queue and take no token of this page:
a registration that they add or clear is in no queue, since its thread runs, and
the record of a paused thread, which `unpause` writes, is covered by the token of
the capability table of its process, which the steps of the revocation hold.
With one CPU the executing CPU holds every token, `Tokens.executing`, so every
transaction is the entry itself.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## Tokens -/

/-- A token of a shared field: that of notification slot `i`, or that of the
deadline table. -/
inductive TokenKey where
  | notification (i : Nat)
  | deadlines
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds. -/
structure Tokens where
  notification : Nat → Bool
  deadlines : Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, true⟩

/-- The tokens of a transaction that holds none. -/
def Tokens.empty : Tokens := ⟨fun _ => false, false⟩

/-- Whether the tokens cover a key. -/
def Tokens.covers (tok : Tokens) : TokenKey → Bool
  | .notification i => tok.notification i
  | .deadlines => tok.deadlines

/-- A transaction under tokens: the result of the entry when the tokens cover
every key that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (keys : List TokenKey) (result : α) : Option α :=
  if keys.all tok.covers then some result else none

/-! ## The tokens of the entries -/

/-- The token of a queue. -/
def Queue.token : Queue → TokenKey
  | .waiters i | .direct i => .notification i
  | .deadlines => .deadlines

/-- The tokens of the end of the wait of thread slot `t`: those of the queues
that hold it. -/
def State.endTokens (s : State) (t : Nat) : List TokenKey := (s.queuesOf t).map Queue.token

/-- The token of the deadline table for a wait that would begin with the
deadline `d`, none without a deadline. -/
def joinTokens (d : UInt64) : List TokenKey := if d == 0 then [] else [.deadlines]

/-- The tokens of `signal`: that of the notification, and those of the end of
the wait that it completes; none for a target that it refuses. -/
def State.signalTokens (s : State) (target : SignalTarget) : List TokenKey :=
  match s.resolveSignal target with
  | .ok i => .notification i :: ((s.winner i).map s.endTokens).getD []
  | .error _ => []

/-- The tokens of `wait`: that of the notification that its lookup gives, and
that of the deadline table when it would block with a deadline; none when the
lookup fails. -/
def State.waitTokens (s : State) (p : Party) (h deadline now : UInt64) : List TokenKey :=
  match s.caps.lookupFor p.process h .wait with
  | .ok f =>
    let i := f.object.slot.toNat
    .notification i ::
      if passed deadline now || (s.notificationAt i).word != 0 then [] else joinTokens deadline
  | .error _ => []

/-- The tokens of `sleep`: that of the deadline table when it would block. -/
def sleepTokens (deadline now : UInt64) : List TokenKey :=
  if deadline.toNat ≤ now.toNat then [] else [.deadlines]

/-- The tokens of `wait_set_wait`: those of the notification sources of the
caller, whose words it reads and whose queues it joins, and that of the
deadline table for a wait with a deadline that has not passed. -/
def State.waitSetWaitTokens (s : State) (p : Party) (deadline now : UInt64) : List TokenKey :=
  if passed deadline now then []
  else (s.sourceSlots p.thread.slot.toNat).map .notification ++ joinTokens deadline

/-- The tokens of `complete`: those of the end of the wait when it is pending
with the generation. -/
def State.completeTokens (s : State) (t : ObjectRef) (g : UInt64) : List TokenKey :=
  if s.pending t.slot.toNat g then s.endTokens t.slot.toNat else []

/-- The tokens of `source_ready`: those of the end of the wait of the bound
thread when it waits on its wait set with the endpoint registered. -/
def State.sourceReadyTokens (s : State) (ep bound : ObjectRef) : List TokenKey :=
  if (s.waitsOnEndpoint bound.slot.toNat ep).isSome then s.endTokens bound.slot.toNat else []

/-- The tokens of `drain`: that of a notification that it drains, and those of
the end of the wait that it ends. -/
def State.drainTokens (s : State) (target : DrainTarget) : List TokenKey :=
  let object := match target with
    | .notification r => [.notification r.slot.toNat]
    | .endpoint _ _ => []
  match s.drained target with
  | .ok (some (t, _)) => object ++ s.endTokens t
  | _ => object

/-- The tokens of `cancel`: those of the end of a wait of this page; none for a
wait of the IPC component. -/
def State.cancelTokens (s : State) (t : ObjectRef) : List TokenKey :=
  match (s.waitAt t.slot.toNat).kind with
  | .call | .receive => []
  | _ => s.endTokens t.slot.toNat

/-! ## The entries under tokens -/

/-- `signal` under tokens. -/
def State.signalUnder (tok : Tokens) (s : State) (target : SignalTarget) (bits : UInt64) :
    Option (Except WaitsError (State × Option ObjectRef)) :=
  tok.hold (s.signalTokens target) (s.signal target bits)

/-- `wait` under tokens. -/
def State.waitUnder (tok : Tokens) (s : State) (p : Party) (h deadline now : UInt64) :
    Option (Except WaitsError (State × WaitReturn)) :=
  tok.hold (s.waitTokens p h deadline now) (s.wait p h deadline now)

/-- `sleep` under tokens. -/
def State.sleepUnder (tok : Tokens) (s : State) (p : Party) (deadline now : UInt64) :
    Option (Except WaitsError (State × WaitReturn)) :=
  tok.hold (sleepTokens deadline now) (s.sleep p deadline now)

/-- `wait_set_wait` under tokens. -/
def State.waitSetWaitUnder (tok : Tokens) (s : State) (p : Party) (deadline : UInt64)
    (queued : List Bool) (now : UInt64) : Option (Except WaitsError (State × WaitReturn)) :=
  tok.hold (s.waitSetWaitTokens p deadline now) (s.waitSetWait p deadline queued now)

/-- `begin` under tokens: that of the deadline table for a wait with a
deadline. -/
def State.beginUnder (tok : Tokens) (s : State) (t : ObjectRef) (k : IpcWait)
    (endpoint : ObjectRef) (entry : EntryRef) (transfer : Option EntryRef)
    (deadline now : UInt64) : Option (Except WaitsError State) :=
  tok.hold (joinTokens deadline) (s.begin t k endpoint entry transfer deadline now)

/-- `complete` under tokens. -/
def State.completeUnder (tok : Tokens) (s : State) (t : ObjectRef) (g : UInt64) (o : Outcome) :
    Option (Except WaitsError (State × Option ObjectRef)) :=
  tok.hold (s.completeTokens t g) (s.complete t g o)

/-- `first_deadline` under tokens: that of the deadline table. -/
def State.firstDeadlineUnder (tok : Tokens) (s : State) : Option (Option Expiry) :=
  tok.hold [.deadlines] s.firstDeadline

/-- `source_ready` under tokens. -/
def State.sourceReadyUnder (tok : Tokens) (s : State) (ep bound : ObjectRef) :
    Option (Except WaitsError (State × Option ObjectRef)) :=
  tok.hold (s.sourceReadyTokens ep bound) (s.sourceReady ep bound)

/-- `drain` under tokens. -/
def State.drainUnder (tok : Tokens) (s : State) (target : DrainTarget) :
    Option (Except WaitsError (State × Option ObjectRef)) :=
  tok.hold (s.drainTokens target) (s.drain target)

/-- `cancel` under tokens. -/
def State.cancelUnder (tok : Tokens) (s : State) (t : ObjectRef) :
    Option (Except WaitsError State) :=
  tok.hold (s.cancelTokens t) (s.cancel t)

end Krepi.Spec.Waits

/-! ## Witnesses

Theorems that witness that the transactions under tokens neither always run
nor never run: with the tokens of the executing CPU, each is the entry itself,
on every state and every input; without a token, none that reads or writes a
word or a queue is enabled, among them `first_deadline` on every state and a
signal of every notification that its target names. -/

namespace Krepi.Spec.Waits.TokenWitnesses

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-- With every token, a transaction gives its result. -/
private theorem hold_executing (keys : List TokenKey) (r : α) :
    Tokens.executing.hold keys r = some r :=
  ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl)

/-- Without a token, a transaction that names a key is not enabled. -/
private theorem hold_empty {keys : List TokenKey} (h : keys ≠ []) (r : α) :
    Tokens.empty.hold keys r = none := by
  cases keys with
  | nil => exact absurd rfl h
  | cons k ks => cases k <;> rfl

/-- With every token, each of the ten entries that take one is under tokens
the entry itself. -/
theorem executingEnables (s : State) (p : Party) (t ep : ObjectRef) (target : SignalTarget)
    (d : DrainTarget) (k : IpcWait) (e : EntryRef) (x : Option EntryRef) (o : Outcome)
    (q : List Bool) (h g bits deadline now : UInt64) :
    s.signalUnder .executing target bits = some (s.signal target bits) ∧
      s.waitUnder .executing p h deadline now = some (s.wait p h deadline now) ∧
      s.sleepUnder .executing p deadline now = some (s.sleep p deadline now) ∧
      s.waitSetWaitUnder .executing p deadline q now = some (s.waitSetWait p deadline q now) ∧
      s.beginUnder .executing t k ep e x deadline now = some (s.begin t k ep e x deadline now) ∧
      s.completeUnder .executing t g o = some (s.complete t g o) ∧
      s.firstDeadlineUnder .executing = some s.firstDeadline ∧
      s.sourceReadyUnder .executing ep t = some (s.sourceReady ep t) ∧
      s.drainUnder .executing d = some (s.drain d) ∧
      s.cancelUnder .executing t = some (s.cancel t) :=
  ⟨hold_executing _ _, hold_executing _ _, hold_executing _ _, hold_executing _ _,
    hold_executing _ _, hold_executing _ _, hold_executing _ _, hold_executing _ _,
    hold_executing _ _, hold_executing _ _⟩

/-- Without a token, none of the ten entries is enabled on an input on which it
reads or writes a word or a queue: a signal and a wait whose target or handle
names a notification; a sleep that would block; a wait on a wait set whose
deadline has not passed, with a deadline or a notification source; the beginning
of a wait with a deadline; `first_deadline`; a drain of a notification; and a
completion, `source_ready`, a drain of an endpoint and a `cancel` that end a wait
that a queue of this page holds. -/
theorem missingTokenDisables (s : State) (p : Party) (t ep : ObjectRef) (target : SignalTarget)
    (d : DrainTarget) (k : IpcWait) (e : EntryRef) (x : Option EntryRef) (o : Outcome)
    (q : List Bool) (h g bits deadline now : UInt64) :
    let queued (i : Nat) : Prop := s.queuesOf i ≠ []
    (isOk (s.resolveSignal target) = true → s.signalUnder .empty target bits = none) ∧
      (isOk (s.caps.lookupFor p.process h .wait) = true →
        s.waitUnder .empty p h deadline now = none) ∧
      (now.toNat < deadline.toNat → s.sleepUnder .empty p deadline now = none) ∧
      (passed deadline now = false → deadline ≠ 0 ∨ s.sourceSlots p.thread.slot.toNat ≠ [] →
        s.waitSetWaitUnder .empty p deadline q now = none) ∧
      (deadline ≠ 0 → s.beginUnder .empty t k ep e x deadline now = none) ∧
      (s.pending t.slot.toNat g = true → queued t.slot.toNat →
        s.completeUnder .empty t g o = none) ∧
      s.firstDeadlineUnder .empty = none ∧
      ((s.waitsOnEndpoint t.slot.toNat ep).isSome = true → queued t.slot.toNat →
        s.sourceReadyUnder .empty ep t = none) ∧
      (∀ r, s.drainUnder .empty (.notification r) = none) ∧
      (∀ i j, s.drained d = .ok (some (i, j)) → queued i → s.drainUnder .empty d = none) ∧
      ((s.waitAt t.slot.toNat).kind ∉ [WaitKind.call, .receive] → queued t.slot.toNat →
        s.cancelUnder .empty t = none) := by
  refine ⟨fun a => hold_empty ?_ _, fun a => hold_empty ?_ _, fun a => hold_empty ?_ _,
    fun a b => hold_empty ?_ _, fun a => hold_empty ?_ _, fun a b => hold_empty ?_ _, rfl,
    fun a b => hold_empty ?_ _, fun r => hold_empty ?_ _, fun i j a b => hold_empty ?_ _,
    fun a b => hold_empty ?_ _⟩
  · unfold State.signalTokens
    cases hr : s.resolveSignal target <;> simp_all [isOk]
  · unfold State.waitTokens
    cases hr : s.caps.lookupFor p.process h .wait <;> simp_all [isOk]
  · simp [sleepTokens, Nat.not_le.mpr a]
  · rcases b with b | b <;> simp [State.waitSetWaitTokens, joinTokens, a, b]
  · simp [joinTokens, a]
  · simpa [State.completeTokens, State.endTokens, a] using b
  · simpa [State.sourceReadyTokens, State.endTokens, a] using b
  · unfold State.drainTokens; dsimp only; split <;> simp
  · simpa [State.drainTokens, State.endTokens, a] using fun _ => b
  · unfold State.cancelTokens; split <;> simp_all [State.endTokens]

end Krepi.Spec.Waits.TokenWitnesses
