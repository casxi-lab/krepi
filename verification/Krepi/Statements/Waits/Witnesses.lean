module

public import Krepi.Statements.Waits.Notifications
public import Krepi.Statements.Waits.Premises
public import Krepi.Spec.Waits.Witnesses

/-!
# Waits: witnesses of the premises

A statement whose premises cannot hold together says nothing. The theorems here give
states of the specification on which the premises that speak of the state and of the
caller hold together (`premises`, all of them at once and so more than any one entry
takes), and arguments on which each of the seventeen entries succeeds there. None
proves a statement.

The last part adds the premises on values of the code. Two of them stand for `wSmall`,
where a direct waiter and a wait-set waiter are in one queue: `rest`, with empty copies
and an empty buffer, and `within`, in the write set in which B began its wait, with its
records in the copies. `related` and `stored` show the relations, and `callable` the
other premises, with keys to write for each of the seven entries that take
`NoticesCurrent`. Not covered are `BoundsWellFormed` and the premises of the five
propositions of `Krepi.Statements.Waits.Provided`.

**The states.** They start from `base` of `Krepi.Spec.Waits.Witnesses`: the threads
A, B, C and D in the slots 0 to 3, the notifications N0 and N1, and the endpoint E,
whose bound thread is A. Entries of the component lead from it to each state but
two, which change the generation of the slot of N0 beside. `wLeft` does so as the
release of N0 and the next occupation leave the slot: no thread waits on N0, though the
record of B and a registration of A still name it, and the premises hold. `wStale` is
made for the premise and keeps the queue of N0 with its two threads: `noticesFail` shows
that the invariants hold there and `NoticesCurrent` does not. Expected values are literals.
-/

@[expose] public section

open Aeneas KrepiGen.Waits Krepi.Spec.Waits
open Krepi.Spec.Waits.Witnesses (A B C D E N0 N1 PA H0 H1 H2 pA pB pC pD ref base CAPS)
open Krepi.Spec.Objects (ObjectRef Pool PoolState Kind WriteSet)
open Krepi.Spec.Capabilities (Entry)
open Krepi.Statements.Waits.Objects (refOf tableOf WriteSetRepr)

namespace Krepi.Statements.Waits.Witnesses

/-! ## The states: each an option, none if a step to it fails -/

/-- The state after `check_source` and `wait_set_add` by the party `p`. -/
def add (s : State) (p : Party) (position h : UInt64) : Option State := do
  (s.waitSetAdd p position (← (s.checkSource p position h).toOption)).toOption

/-- A has registered N0 at position 1 and E at position 2, and C has registered N1 at
position 0; no thread waits. -/
def registered? : Option State := do add (← add (← add base pA 1 H0) pA 2 H2) pC 0 H1

/-- B waits on N0 from 10 until 20; behind it in the queue of N0, A waits on its wait
set from 11, without a deadline. -/
def mixed? : Option State := do
  let (s, _) ← ((← registered?).wait pB H0 20 10).toOption
  return (← (s.waitSetWait pA 0 [] 11).toOption).1

/-- A waits on its wait set from 10; behind it in the queue of N0, B waits on N0 from
11 until 20. -/
def behind? : Option State := do
  let (s, _) ← ((← registered?).waitSetWait pA 0 [] 10).toOption
  return (← (s.wait pB H0 20 11).toOption).1

/-- A alone waits, on its wait set. -/
def set? : Option State := do return (← ((← registered?).waitSetWait pA 0 [] 10).toOption).1

/-- The wait of B on `mixed?` has ended with a revocation of its capability to N0, and
B is paused; A keeps waiting. -/
def paused? : Option State := do
  return (← ((← mixed?).complete B 1 (.revoked (ref 1 0) [])).toOption).1

/-- A waits in a call to E from 1 until 9, with a transfer of its capability to N0. -/
def calls? : Option State := do
  ((← registered?).begin A .call E (ref 0 2) (some (ref 0 0)) 9 1).toOption

/-- Notification slot 0 at the generation 2: a later notification than N0. -/
def renewed (s : State) : Option State := do
  let x ← s.table.slot? .notification 0
  return { s with caps.objects := s.table.setSlot .notification 0 { x with generation := 2 } }

/-- B has waited on N0 until 20 and no thread waits; then the slot of N0 holds another
notification. -/
def left? : Option State := do
  let (s, _) ← ((← registered?).wait pB H0 20 10).toOption
  renewed (← (s.complete B 1 .timeout).toOption).1

/-- The slot of N0 holds another notification while B and A wait on N0. -/
def stale? : Option State := do renewed (← mixed?)

/-- The state of each option; `reached` excludes the default one. -/
def wRegistered : State := registered?.getD default
@[inherit_doc wRegistered] def wMixed : State := mixed?.getD default
@[inherit_doc wRegistered] def wBehind : State := behind?.getD default
@[inherit_doc wRegistered] def wSet : State := set?.getD default
@[inherit_doc wRegistered] def wPaused : State := paused?.getD default
@[inherit_doc wRegistered] def wCalls : State := calls?.getD default
@[inherit_doc wRegistered] def wLeft : State := left?.getD default
@[inherit_doc wRegistered] def wStale : State := stale?.getD default

/-- The states on which the premises hold, each with a party that runs. -/
def cases : List (State × Party) :=
  [(wRegistered, pA), (wMixed, pC), (wBehind, pC), (wSet, pC), (wPaused, pC), (wCalls, pC),
    (wLeft, pA)]

/-- What an entry returns, and the results of thread slot `i` after it. -/
def gives (r : Except WaitsError (State × α)) (i : Nat) : Option (α × Option Results) :=
  r.toOption.map fun x => (x.2, (x.1.threadAt i).results.map (·.results))

/-! ## Decidability: a premise on what a value holds is decided on what is there -/

local instance {p : α → Prop} [DecidablePred p] : (o : Option α) → Decidable (∀ a, o = some a → p a)
  | none => isTrue nofun
  | some a => decidable_of_iff (p a) ⟨fun h _ e => Option.some.inj e ▸ h, (· a rfl)⟩
local instance [DecidableEq α] (a : α) : (r : Except ε α) → Decidable (r = .ok a)
  | .ok b => decidable_of_iff (b = a) ⟨(· ▸ rfl), Except.ok.inj⟩
  | .error _ => isFalse nofun

/-- Every step to every state succeeds. -/
theorem reached : registered?.isSome ∧ mixed?.isSome ∧ behind?.isSome ∧ set?.isSome ∧
    paused?.isSome ∧ calls?.isSome ∧ left?.isSome ∧ stale?.isSome := by decide +kernel

/-- Of what `StateRepr` asks of the state alone: at most 256 slots in each pool, one
thread slot and one notification slot for each, and four positions in every wait set.
Beyond it, every saved context passes `validate`, so that a completion writes. -/
theorem represented : ∀ x ∈ cases, let s := x.1
    (s.table.capacity .thread ≤ 256 ∧ s.threads.length = s.table.capacity .thread) ∧
    (s.table.capacity .notification ≤ 256 ∧
      s.notifications.length = s.table.capacity .notification) ∧
    ∀ i < 4, (s.threadAt i).registrations.length = 4 ∧
      isOk ((s.threadAt i).context.validate s.bounds) = true := by decide +kernel

/-- The premises on the state and on the caller, all of them together. -/
theorem premises : ∀ x ∈ cases, (x.1.PartyRuns x.2 ∧ PartyLive x.1 x.2) ∧ x.1.WellFormed ∧
    x.1.Holds ∧ NoticesCurrent x.1 := by
  unfold State.PartyRuns PartyLive NoticesCurrent
  refine fun x hx => ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> revert x <;> decide +kernel

/-- What they speak of is there: a direct waiter before a wait-set waiter in one queue,
and behind one; a wait with a deadline; a third thread with a registration; a pause; a
call with two entries; and, of threads that do not wait, a record and a registration that
name a notification which is not live. -/
theorem present : (wMixed.queue (.waiters 0) = [1, 0] ∧ wMixed.queue (.direct 0) = [1] ∧
      wMixed.queue .deadlines = [1] ∧ (wMixed.registrationAt 2 0).isSome) ∧
    (wBehind.queue (.waiters 0) = [0, 1] ∧ wBehind.queue (.direct 0) = [1]) ∧
    ((wPaused.waitAt 1).pause = some (ref 1 0) ∧ wPaused.queue (.waiters 0) = [0]) ∧
    (wCalls.waitAt 0).entries = [ref 0 2, ref 0 0] ∧
    ((wLeft.waitAt 1).source = some N0 ∧ (wLeft.waitAt 1).kind = .none ∧
      (wLeft.registrationAt 0 1).map (·.source.object) = some N0 ∧
      isOk (wLeft.resolveNotification N0) = false) := by decide +kernel

/-- `NoticesCurrent` follows neither from the invariants nor from the premise on the
caller: with another notification in the slot on which two threads wait it fails
alone. -/
theorem noticesFail : (wStale.PartyRuns pC ∧ wStale.WellFormed ∧ wStale.Holds) ∧
    wStale.queue (.waiters 0) = [1, 0] ∧ ¬ NoticesCurrent wStale := by
  unfold State.PartyRuns NoticesCurrent
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-- There is a state after the boot, the premise of `BootNoticesCurrent`. -/
theorem boots : ∃ s : State, s.Boot := by
  let t? := Krepi.Spec.Objects.ObjectTable.new CAPS 1 ⟨4, 4, 1, 2, 1⟩
  let tables? := Krepi.Spec.Capabilities.Tables.new CAPS 16
  exact ⟨_, CAPS, 1, ⟨4, 4, 1, 2, 1⟩, t?.toOption.getD default, 16,
    tables?.toOption.getD default, ⟨0, 0, 0, 0⟩, by decide +kernel, by decide +kernel, rfl⟩

/-! ## The entries: what each gives on these states -/

/-- `signal` of N0 with the bits 4 ends the wait of B, whether A waits before it or
behind it; that of A where it waits alone, with a report; and none on `wLeft`, where
the reference is that of the later notification. -/
theorem signal :
    (∀ s ∈ [wMixed, wBehind], s.resolveSignal (.handle pD H0) = .ok 0 ∧
      signalEnds s 0 4 = some (1, ⟨.success, .bits 4⟩) ∧
      gives (s.signal (.handle pD H0) 4) 1 = some (some B, some ⟨.success, .bits 4⟩)) ∧
    (signalEnds wSet 0 4 = some (0, ⟨.success, .report ⟨[1], []⟩⟩) ∧
      gives (wSet.signal (.reference N0) 4) 0 =
        some (some A, some ⟨.success, .report ⟨[1], []⟩⟩)) ∧
    signalEnds wLeft 0 4 = none ∧
      gives (wLeft.signal (.reference { N0 with generation := 2 }) 4) 0 = some (none, none) := by
  decide +kernel

/-- `wait` by C on `wMixed`: on N1, before the deadline of B; behind both waiters on N0;
and with a deadline that has passed. `sleep` by C until 15, and until a time that has
come. And `first_deadline` gives the wait of B. -/
theorem waits :
    ((wMixed.wait pC H1 15 12).toOption.map fun x => (x.2, x.1.queue .deadlines)) =
      some (.blocked, [2, 1]) ∧
    ((wMixed.wait pC H0 0 12).toOption.map fun x => (x.2, x.1.queue (.waiters 0))) =
      some (.blocked, [1, 0, 2]) ∧
    (wMixed.wait pC H1 12 12).toOption.map (·.2) = some (.results (.only .timeout)) ∧
    ((wMixed.sleep pC 15 12).toOption.map fun x => (x.2, x.1.queue .deadlines)) =
      some (.blocked, [2, 1]) ∧
    (wMixed.sleep pC 12 12).toOption.map (·.2) = some (.results (.only .success)) ∧
    wMixed.firstDeadline = some ⟨B, 1, 20, .notification⟩ := by decide +kernel

/-- The wait set of C on `wMixed`: N0 checked for position 1 and registered there, N1
removed from position 0, and a wait that blocks. `sources` gives the endpoint of A. And
on `wLeft` a wait of A finds N0 removed and returns at once. -/
theorem waitSets :
    wMixed.checkSource pC 1 H0 = .ok ⟨.notification, N0, ref 2 0⟩ ∧
    ((wMixed.waitSetAdd pC 1 ⟨.notification, N0, ref 2 0⟩).toOption.map fun s =>
      (s.registrationAt 2 1).map (·.source.object)) = some (some N0) ∧
    ((wMixed.waitSetRemove pC 0).toOption.map (·.registrationAt 2 0)) = some none ∧
    wMixed.sources pA = [none, none, some E, none] ∧
    ((wMixed.waitSetWait pC 25 [] 12).toOption.map fun x => (x.2, x.1.queue (.waiters 1))) =
      some (.blocked, [2]) ∧
    ((wLeft.waitSetWait pA 0 [] 30).toOption.map fun x => (x.2, x.1.registrationAt 0 1)) =
      some (.results ⟨.success, .report ⟨[], [1]⟩⟩, none) := by decide +kernel

/-- `begin` of a receive of D, `deliver` of the call of A, and the ends of waits on
`wMixed`: that of B by a timeout; that of A by the call on its endpoint; and that of A by
a revocation, which gives no thread though the wait has ended with results. For another
generation `complete` gives no thread as well, and nothing has ended. -/
theorem records :
    ((wMixed.begin D .receive E (ref 0 2) none 0 12).toOption.map (·.waitAt 3 |>.kind)) =
      some .receive ∧
    ((wCalls.deliver A).toOption.map (·.waitAt 0 |>.entries)) = some [ref 0 2] ∧
    gives (wMixed.complete B 1 .timeout) 1 = some (some B, some (.only .timeout)) ∧
    gives (wMixed.sourceReady E A) 0 = some (some A, some ⟨.success, .report ⟨[2], []⟩⟩) ∧
    gives (wMixed.complete A 1 (.revoked (ref 0 0) [1])) 0 =
      some (none, some ⟨.success, .report ⟨[], [1]⟩⟩) ∧
    (wMixed.pending 1 7 = false ∧ gives (wMixed.complete B 7 .timeout) 1 = some (none, none)) := by
  decide +kernel

/-- `drain` of N0 ends the first wait of the queue, that of B or that of A, and `drain` of
E that of A. `revoked`, for a revocation of a capability of A, finds the direct wait of B
through its copy, and that of C on its wait set, once it waits, at position 0. `unpause`
ends the pause of B, and `cancel` the wait of B without a result. -/
theorem releases :
    gives (wMixed.drain (.notification N0)) 1 = some (some B, some (.only .peerClosed)) ∧
    gives (wBehind.drain (.notification N0)) 0 =
      some (some A, some ⟨.success, .report ⟨[], [1]⟩⟩) ∧
    gives (wMixed.drain (.endpoint E A)) 0 = some (some A, some ⟨.success, .report ⟨[], [2]⟩⟩) ∧
    ((ref 0 1).isNone = false ∧ wMixed.revoked B (ref 0 0) = .ok (some ⟨1, ref 1 0, []⟩) ∧
      ((wMixed.waitSetWait pC 0 [] 12).toOption.bind fun x =>
        (x.1.revoked C (ref 0 1)).toOption) = some (some ⟨1, ref 2 1, [0]⟩)) ∧
    ((wPaused.unpause B (ref 1 0)).toOption.map fun x => (x.2, (x.1.waitAt 1).pause)) =
      some (some B, none) ∧
    ((wMixed.cancel B).toOption.map fun s =>
      ((s.waitAt 1).kind, (s.threadAt 1).results, s.queue (.waiters 0))) =
        some (.none, none, [0]) := by decide +kernel

/-! ## A state of the code -/

/-- 1 process with 4 capability slots, 3 threads, 1 endpoint and 2 notifications, all at the
generation 1. The slots 0 to 2 hold N0, N1 and E with the rights that the waits ask for. -/
def smallCaps : Krepi.Spec.Capabilities.State :=
  let held (n : Nat) : PoolState := ⟨List.replicate n ⟨.allocated .kernel, 1, .zero⟩, ⟨0, n, 0⟩⟩
  let entry (k : Kind) (r : ObjectRef) : Entry :=
    { Entry.cleared .usable 1 1 with kind := k, object := r, rights := 3 }
  { objects :=
      { caps := ⟨⟨1, 3, 1, 2, 0, 4, 0, 0, 0, 0, 0, 0⟩, 1, 1⟩, first := 1, kernel := .zero
        pools := ⟨held 1, held 3, held 1, held 2, .directory, held 0⟩ }
    tables := [[entry .notification N0, entry .notification N1, entry .endpoint E, .fresh]]
    counts := ⟨[0], [0, 0, 0], [1], [1, 1], [0], []⟩ }

/-- A waits on N0 from 10 until 20; behind it B waits on its wait set, with N0 at position 0
and E at position 2, from 11; and C, which runs, has N1 at position 3. All three are
threads of one process. -/
def small? : Option State := do
  let (s, _) ← ((State.init smallCaps base.bounds).wait ⟨A, PA⟩ H0 20 10).toOption
  let s ← add (← add (← add s ⟨B, PA⟩ 0 H0) ⟨B, PA⟩ 2 H2) ⟨C, PA⟩ 3 H1
  return (← (s.waitSetWait ⟨B, PA⟩ 0 [] 11).toOption).1
@[inherit_doc small?] def wSmall : State := small?.getD default

/-- The array of `n` items that begins with `l` and holds `x` after it. -/
def pad {α : Type} (n : Std.Usize) (l : List α) (x : α) : Std.Array α n :=
  .from ((l ++ List.replicate n.val x).take n.val) (by simp)
/-- The slice of at most 4 items. -/
def slice {α : Type} (l : List α) (h : l.length ≤ 4 := by decide) : Aeneas.Std.Slice α :=
  .from l (by scalar_tac)

/-- The records of the code: the wait of A before the thread in the slot `next`, that of B,
the wait sets of B, with the links in the queue of N0, and of C, and N0 with the slot
`last` at the end of its queue. -/
def cN0 : objects.ObjectRef := ⟨4#u64, 0#u32, 1#u64⟩
@[inherit_doc cN0] def cap (i : Std.U16) : capabilities.EntryRef := ⟨0#u32, 1#u64, i, 1#u64⟩
@[inherit_doc cN0] def recA (next : Option Std.U32) : waits.WaitRecord :=
  { wait :=
      { NEW with
        thread := ⟨2#u64, 0#u32, 1#u64⟩, kind := .Notification, source := some cN0, form := .Six
        entries := .make 2#usize [some (cap 0#u16), none], generation := 1#u64, deadline := 20#u64 }
    queue := ⟨none, next⟩ }
@[inherit_doc cN0] def recB : waits.WaitRecord :=
  ⟨{ NEW with thread := ⟨2#u64, 1#u32, 1#u64⟩, kind := .WaitSet, form := .Six
              generation := 1#u64 }, UNLINKED⟩
@[inherit_doc cN0] def setB (links : waits.Links) : waits.WaitSet :=
  ⟨⟨2#u64, 1#u32, 1#u64⟩, .make 4#usize [⟨some ⟨⟨.Notification, cN0, cap 0#u16⟩, links⟩⟩, ⟨none⟩,
    ⟨some ⟨⟨.Endpoint, ⟨3#u64, 0#u32, 1#u64⟩, cap 2#u16⟩, UNLINKED⟩⟩, ⟨none⟩]⟩
@[inherit_doc cN0] def setC : waits.WaitSet :=
  ⟨⟨2#u64, 2#u32, 1#u64⟩, .make 4#usize [⟨none⟩, ⟨none⟩, ⟨none⟩,
    ⟨some ⟨⟨.Notification, ⟨4#u64, 1#u32, 1#u64⟩, cap 1#u16⟩, UNLINKED⟩⟩]⟩
@[inherit_doc cN0] def noteN0 (last : Std.U32) : waits.Notification :=
  ⟨cN0, 0#u64, ⟨some 0#u32, some last⟩, ⟨some 0#u32, some 0#u32⟩⟩

/-- Copies of no record. -/
def noCopies : waits.WaitCopies :=
  { index := pad _ [] 0#u8, slots := pad _ [] 0#u32, records := pad _ [] ⟨NEW, UNLINKED⟩
    len := 0#usize, sets := ⟨pad _ [] 0#u8, pad _ [] NO_SET, 0#usize⟩
    notifications := ⟨pad _ [] 0#u8, pad _ [] CLEARED, 0#usize⟩
    deadlines := ⟨none, none⟩, changed := false, completion := none }

/-- The tables, the copies and the buffer of the code, and the buffer of the specification. -/
structure Code where
  w : waits.Waits
  wc : waits.WaitCopies
  ws : objects.WriteSet
  B : WriteSet

/-- The three indices of the copies, each with its slots and its length. -/
def Code.indices (c : Code) : List (Std.Array Std.U8 256#usize × List Std.U32 × Nat) :=
  [(c.wc.index, c.wc.slots.val, c.wc.len.val),
    (c.wc.sets.index, c.wc.sets.fields.val.map (·.thread.slot), c.wc.sets.len.val),
    (c.wc.notifications.index, c.wc.notifications.fields.val.map (·.object.slot),
      c.wc.notifications.len.val)]

/-- The tables hold the state, and the copies and the buffer are empty. -/
def rest : Code where
  w :=
    { records := pad _ [recA (some 1#u32), recB] ⟨NEW, UNLINKED⟩
      sets := pad _ [NO_SET, setB ⟨some 0#u32, none⟩, setC] NO_SET
      notifications := ⟨pad _ [noteN0 1#u32] CLEARED⟩, deadlines := ⟨some 0#u32, some 0#u32⟩ }
  wc := noCopies
  ws := ⟨pad _ [] .Kernel, pad _ [] .None, 0#usize⟩
  B := .empty

/-- The write set in which B began its wait: its record and that of A, its wait set and N0 in
the copies, and their keys in the buffer. The table still holds a new record for B. -/
def within : Code where
  w :=
    { records := pad _ [recA none] ⟨NEW, UNLINKED⟩
      sets := pad _ [NO_SET, setB UNLINKED, setC] NO_SET
      notifications := ⟨pad _ [noteN0 0#u32] CLEARED⟩, deadlines := ⟨some 0#u32, some 0#u32⟩ }
  wc :=
    { noCopies with
      index := pad _ [2#u8, 1#u8] 0#u8, slots := pad _ [1#u32, 0#u32] 0#u32, len := 2#usize
      records := pad _ [recB, recA (some 1#u32)] ⟨NEW, UNLINKED⟩
      sets := ⟨pad _ [0#u8, 1#u8] 0#u8, pad _ [setB ⟨some 0#u32, none⟩] NO_SET, 1#usize⟩
      notifications := ⟨pad _ [1#u8] 0#u8, pad _ [noteN0 1#u32] CLEARED, 1#usize⟩ }
  ws :=
    let copy := .Slot ⟨.Allocated .Kernel, 1#u64, ⟨pad _ [] ⟨0#u64, 0#u64, 0#u64⟩⟩⟩
    ⟨pad _ [.Slot .Thread 1#u32, .Slot .Thread 0#u32, .Slot .Notification 0#u32] .Kernel,
      pad _ [copy, copy, copy] .None, 3#usize⟩
  B :=
    let copy := .slot ⟨.allocated .kernel, 1, .zero⟩
    ⟨[(T 1, copy), (T 0, copy), (.slot .notification 0, copy)]⟩

/-- The object table of the code, with the words of the capability table, and `Tables`. -/
def cTable : objects.ObjectTable :=
  let quota : objects.QuotaRecord := ⟨pad _ [] ⟨0#u64, 0#u64, 0#u64⟩⟩
  let held (n : Std.U64) : objects.ObjectSlot := ⟨.Allocated .Kernel, 1#u64, n⟩
  let words (l : List Std.U64) : objects.CapabilityEntry := ⟨pad _ l 0#u64⟩
  { capacities := ⟨1#u32, 3#u32, 1#u32, 2#u32, 0#u32, 4#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32,
      0#u32, 1#u64, 1#u64⟩
    first := 1#u64
    processes := slice [⟨.Allocated .Kernel, 1#u64, quota, 0#u64⟩]
    threads := slice [held 0#u64, held 0#u64, held 0#u64], endpoints := slice [held 1#u64]
    notifications := slice [held 1#u64, held 1#u64], device_grants := slice []
    capability_tables := slice [
      words [1#u64, 1#u64, 1#u64, 772#u64, 4#u64, 0#u64, 1#u64],
      words [1#u64, 1#u64, 1#u64, 772#u64, 4#u64, 1#u64, 1#u64],
      words [1#u64, 1#u64, 1#u64, 770#u64, 3#u64, 0#u64, 1#u64], words [0#u64, 1#u64]]
    directory := held 0#u64
    counts := pad _ [⟨0#u64, 1#u64, 0#u64⟩, ⟨0#u64, 3#u64, 0#u64⟩, ⟨0#u64, 1#u64, 0#u64⟩,
      ⟨0#u64, 2#u64, 0#u64⟩, ⟨0#u64, 1#u64, 0#u64⟩] ⟨0#u64, 0#u64, 0#u64⟩
    kernel := quota }
@[inherit_doc cTable] def cTables : capabilities.Tables :=
  ⟨4#u32, ⟨pad _ [] ⟨.Thread, 0#u32, 0#u64⟩, 0#usize⟩⟩

/-! ### The relations: decided at the slot numbers below 4, new records beyond -/

local instance {R : α → β → Prop} [∀ a b, Decidable (R a b)] :
    (a : Option α) → (b : Option β) → Decidable (OptionRel R a b)
  | none, none => isTrue trivial
  | some a, some b => inferInstanceAs (Decidable (R a b))
  | none, some _ | some _, none => isFalse id

private theorem pad_beyond {n : Std.Usize} {l : List α} {x : α} {i : Nat} (h : l.length ≤ i) :
    (pad n l x).val[i]?.getD x = x := by
  rw [pad, Std.Array.from_val, List.getElem?_take]
  split; swap; · rfl
  rw [List.getElem?_append_right h, List.getElem?_replicate]; split <;> rfl

private theorem beyond {c : Code} (hc : c ∈ [rest, within]) {i : Nat} (h : 4 ≤ i) :
    (∀ x ∈ c.indices, placeOf x.1 i = 0) ∧ rawWait c.w c.wc i = ⟨NEW, UNLINKED⟩ ∧
      rawSet c.w c.wc i = NO_SET ∧ rawNotification c.w c.wc i = CLEARED := by
  have le : 1 ≤ i ∧ 2 ≤ i ∧ 3 ≤ i := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    simp [Code.indices, rawWait, rawSet, rawNotification, rawAt, placeOf, rest, within, noCopies,
      pad_beyond, le]

/-- What `StateRepr` asks at slot number `i`; a wait set there is current or empty. -/
private abbrev Code.At (c : Code) (i : Nat) : Prop :=
  (readWait c.w c.wc wSmall i = wSmall.waitAt i ∧
    readSet c.w c.wc wSmall i = (wSmall.threadAt i).registrations ∧
    readNotification c.w c.wc wSmall i = wSmall.notificationAt i) ∧
  ((rawWait c.w c.wc i).wait.entries.val.getD 1 none).isNone ∧
  (Current wSmall .thread i (refOf (rawSet c.w c.wc i).thread) (wSmall.threadRef i) ∨
    ∀ x ∈ (rawSet c.w c.wc i).positions.val, x.held.isNone) ∧
  (∀ x ∈ c.indices, placeOf x.1 i ≠ 0 →
    placeOf x.1 i ≤ x.2.2 ∧ (x.2.1.getD (placeOf x.1 i - 1) 0#u32).val = i) ∧
  (placeOf c.wc.index i ≠ 0 ∨ placeOf c.wc.sets.index i ≠ 0 → T i ∈ c.B.keys) ∧
  (placeOf c.wc.notifications.index i ≠ 0 → .slot .notification i ∈ c.B.keys)

/-- The records, the copies and the buffer of both stand for `wSmall`, with the object table. -/
theorem related : ∀ c ∈ [rest, within], StateRepr c.w c.wc cTable c.ws c.B wSmall := by
  have sizes : (wSmall.table.capacity .thread = 3 ∧ wSmall.threads.length = 3) ∧
      wSmall.table.capacity .notification = 2 ∧ wSmall.notifications.length = 2 := by decide +kernel
  have whole : ∀ c ∈ [rest, within], (WriteSetRepr c.ws c.B ∧ c.B.WellFormed (tableOf cTable) ∧
      c.B.result (tableOf cTable) = wSmall.table) ∧ readDeadlines c.w c.wc = wSmall.deadlines ∧
      c.wc.changed = false ∧ ∀ x ∈ c.indices,
        x.2.2 ≤ 64 ∧ ∀ j < x.2.2, placeOf x.1 (x.2.1.getD j 0#u32).val = j + 1 := by
    unfold WriteSetRepr; decide +kernel
  have near : ∀ c ∈ [rest, within], ∀ i < 4, c.At i := by
    refine fun c hc i hi => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert c i <;> decide +kernel
  intro c hc
  have all (i : Nat) : c.At i := (Nat.lt_or_ge i 4).elim (near c hc i) fun h => by
    obtain ⟨e, e1, e2, -⟩ := beyond hc h
    have cur {p r own} (hp : wSmall.table.capacity p ≤ 3) : ¬ Current wSmall p i r own := by
      rw [Current, Krepi.Spec.Objects.ObjectTable.slot?, ite_eq_right (by omega)]; simp
    have fresh : wSmall.threadAt i = .fresh := List.getD_eq_default _ _ (by omega)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, .inr ?_, fun x hx h' => absurd (e x hx) h', ?_, ?_⟩
    · rw [State.waitAt, fresh]; exact ite_eq_right (cur (by omega))
    · rw [fresh]; exact ite_eq_right (cur (by omega))
    · rw [State.notificationAt, List.getD_eq_default _ _ (by omega)]
      exact ite_eq_right (cur (by omega))
    iterate 2 · simp only [e1, e2]; decide +kernel
    · exact fun h' => h'.elim (absurd (e _ (.head _))) (absurd (e _ (.tail _ (.head _))))
    · exact absurd (e _ (.tail _ (.tail _ (.head _))))
  obtain ⟨⟨buffer, shaped, result⟩, deadlines, same, places⟩ := whole c hc
  have shape : ∀ x ∈ c.indices, PlacesShaped x.1 x.2.1 x.2.2 := fun x hx =>
    ⟨(places x hx).1, (places x hx).2, fun i => (all i).2.2.2.1 x hx⟩
  refine ⟨buffer, shaped, result, by omega, by omega, by omega, by omega, fun i => (all i).1.1,
    fun i _ _ => Option.isNone_iff_eq_none.mp (all i).2.1, fun i => (all i).1.2.1,
    fun i => (all i).1.2.2, deadlines, ⟨shape _ (.head _), shape _ (.tail _ (.head _)),
      shape _ (.tail _ (.tail _ (.head _)))⟩, ⟨fun i => (all i).2.2.2.2.1,
      fun i => (all i).2.2.2.2.2⟩, fun h => absurd (same.symm.trans h) (by decide), fun i => ?_⟩
  intro set held stale
  have free : ∀ p x, held p ≠ some x := fun p x h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    have := (all i).2.2.1.resolve_left stale y (List.mem_of_getElem? hy)
    rw [h] at this; exact absurd this (by simp)
  exact ⟨fun p _ x _ h => absurd h (free p x), fun p x h => absurd h (free p x)⟩

/-- The capability tables, with the object table, stand for those of `wSmall`. -/
theorem stored : Caps.Stored cTables cTable wSmall.caps := by
  have sizes : tableOf cTable = wSmall.caps.objects ∧ cTable.capability_tables.val.length = 4 ∧
      wSmall.caps.tables.length = 1 ∧ (wSmall.caps.tables.getD 0 []).length = 4 ∧
      ∀ l ∈ wSmall.caps.tables, l.length = 4 := by decide +kernel
  have entries : ∀ i < 4, OptionRel Caps.EntryRepr (Caps.storedEntry cTable 0 i)
      (wSmall.caps.entry? 0 i) := by unfold Caps.EntryRepr; decide +kernel
  have counts : ∀ q ∈ Pool.all, (wSmall.caps.counts.get q).length ≤ 4 ∧
      ∀ i < 4, Caps.storedCount cTable q i = wSmall.caps.countAt q i := by decide +kernel
  have slots : cTable.capacities.capability_slots.val = 4 := rfl
  have none {a b} : a = none → b = none → OptionRel Caps.EntryRepr a b := by rintro rfl rfl; trivial
  refine ⟨⟨rfl, sizes.2.1, sizes.2.2.1, sizes.2.2.2.2, fun p i => ?_, fun q i => ?_⟩, sizes.1⟩
  · rcases Nat.lt_or_ge i 4 with hi | hi
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact entries i hi
      · refine none ((ite_eq_left (by omega)).trans (List.getElem?_eq_none ?_)) ?_
        · rw [sizes.2.1, slots]; omega
        · rw [Krepi.Spec.Capabilities.State.entry?, List.getD_eq_default _ _ (by omega)]; rfl
    · refine none (ite_eq_right (by omega)) (List.getElem?_eq_none (Nat.le_trans ?_ hi))
      rcases Nat.eq_zero_or_pos p with rfl | hp; · omega
      rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  · have hq : q ∈ Pool.all := by cases q <;> decide
    rcases Nat.lt_or_ge i 4 with hi | hi
    · exact (counts q hq).2 i hi
    · rw [Krepi.Spec.Capabilities.State.countAt,
        List.getD_eq_default _ _ (Nat.le_trans (counts q hq).1 hi)]
      cases q <;> simp only [Caps.storedCount]
      case deviceDirectory => exact ite_eq_right (by omega)
      all_goals
        rw [List.getElem?_eq_none]
        exacts [rfl, Nat.le_trans (by decide +kernel) hi]

/-- The other premises hold with them: the references resolve alike on the table of the code;
C runs, and the invariants and `NoticesCurrent` hold; and each of the seven entries that
take it succeeds, has keys to write, and finds room for them in both buffers. -/
theorem callable : (∀ k, SameLive cTable wSmall k) ∧ OutcomeRel .Timeout .timeout ∧
    (wSmall.PartyRuns ⟨C, PA⟩ ∧ wSmall.WellFormed ∧ wSmall.Holds ∧ NoticesCurrent wSmall) ∧
    ∀ x ∈ [(isOk (wSmall.signal (.reference N0) 1), wSmall.signalKeys (.reference N0) 1),
        (isOk (wSmall.signal (.handle ⟨C, PA⟩ H0) 1), wSmall.signalKeys (.handle ⟨C, PA⟩ H0) 1),
        (isOk (wSmall.wait ⟨C, PA⟩ H0 15 12), wSmall.waitKeys ⟨C, PA⟩ H0 15 12),
        (isOk (wSmall.waitSetWait ⟨C, PA⟩ 25 [] 12), wSmall.waitSetWaitKeys ⟨C, PA⟩ 25 [] 12),
        (isOk (wSmall.complete A 1 .timeout), wSmall.completeKeys A 1),
        (isOk (wSmall.sourceReady E B), wSmall.sourceReadyKeys E B),
        (isOk (wSmall.drain (.notification N0)), wSmall.drainKeys (.notification N0)),
        (isOk (wSmall.drain (.endpoint E B)), wSmall.drainKeys (.endpoint E B)),
        (isOk (wSmall.cancel A), wSmall.cancelKeys A)],
      x.1 = true ∧ x.2 ≠ [] ∧ ∀ c ∈ [rest, within], Room c.B (x.2.map itemKey) 0 := by
  have same : tableOf cTable = wSmall.table := by decide +kernel
  refine ⟨fun k r => by rw [same], trivial, ?_, by unfold Room; decide +kernel⟩
  unfold State.PartyRuns NoticesCurrent
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Krepi.Statements.Waits.Witnesses
