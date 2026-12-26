module

public import Krepi.Statements.Waits.Provided
public import Krepi.Statements.Waits.Representation
public import Krepi.Proofs.Waits.Refinement.PlacesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the view of the records and the operations on it

What the code of `waits` reads through its copies is one value, the `View` of each record by its
slot number; `viewOf w wc` is that of the tables `w` with the copies `wc`. The operations of the
code on its records (`splice`, `leave`, `join`, `start`, `finish`, ..) are written once, over a
`Store`, which holds a view and writes one item of it. There are two stores: `views`, the view
itself, whose writes are never lost, and `copies w`, the copies of the code, where a write that
finds none of the 64 places is lost. So a function of the code equals an operation on `copies w`
whatever the copies are, and what the operation does to the records is a fact of `views` alone.
The end of the module has the agreement with the statements and the reads after one write.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Objects (Key)
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf keyOf InPlace)
open Krepi.Proofs.Objects.Refinement (word32_inj word64_inj)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas (scalarOf)
open Krepi.Proofs.Waits.Refinement.CopiesLemmas

namespace Krepi.Proofs.Waits.Refinement.ViewLemmas

/-! ## Values -/

/-- Whether a kind is that of a wait on the wait set of the thread. -/
def onSet : waits.WaitKind → Bool
  | .WaitSet => true
  | .None | .Notification | .Call | .Receive | .Sleep => false

/-- The object of a registration whose source has the kind `k`. -/
def sourceIn (x : Option waits.Registered) (k : waits.SourceKind) : Option objects.ObjectRef :=
  match x with
  | none => none
  | some y =>
    match y.source.kind, k with
    | .Notification, .Notification | .Endpoint, .Endpoint => some y.source.object
    | .Notification, .Endpoint | .Endpoint, .Notification => none

/-- Whether a position registers the object `o` as a source of the kind `k`. -/
def registersIn (x : Option waits.Registered) (k : waits.SourceKind) (o : objects.ObjectRef) :
    Bool :=
  (sourceIn x k).any fun o' => decide (refOf o' = refOf o)

/-- Whether a position registers the object `o` at all. -/
def holdsIn (x : Option waits.Registered) (o : objects.ObjectRef) : Bool :=
  x.any fun y => decide (refOf y.source.object = refOf o)

/-- The links of a position, none at a free one. -/
def linksIn : Option waits.Registered → waits.Links
  | none => UNLINKED
  | some x => x.links

/-- What position `p` of the wait set `s` holds for the thread `r`. -/
def heldIn (s : waits.WaitSet) (r : objects.ObjectRef) (p : Nat) : Option waits.Registered :=
  if refOf s.thread = refOf r then s.positions.val[p]?.bind (·.held) else none

/-- The wait set of the thread `r` with the positions `h 0` to `h 3`. -/
def setOf (r : objects.ObjectRef) (h : Nat → Option waits.Registered) : waits.WaitSet :=
  ⟨r, Std.Array.make 4#usize [⟨h 0⟩, ⟨h 1⟩, ⟨h 2⟩, ⟨h 3⟩]⟩

/-- The mark of position `p`. -/
def marked {n : Usize} (a : Std.Array Bool n) (p : Nat) : Bool := a.val.getD p false

/-- Four positions without a mark. -/
def noMarks : Std.Array Bool 4#usize := Std.Array.make 4#usize [false, false, false, false]

/-- Whether one of the four positions has a mark. -/
def anyMark (a : Std.Array Bool 4#usize) : Bool :=
  marked a 0 || marked a 1 || marked a 2 || marked a 3

/-- The marks as the bits 1, 2, 4 and 8. -/
def maskWord (a : Std.Array Bool 4#usize) : U64 :=
  (((if marked a 0 then 1#u64 else 0#u64) ||| (if marked a 1 then 2#u64 else 0#u64)) |||
    (if marked a 2 then 4#u64 else 0#u64)) ||| (if marked a 3 then 8#u64 else 0#u64)

/-- The five values of a report. -/
def valuesOf (r : waits.Report) : Std.Array U64 5#usize :=
  Std.Array.make 5#usize [maskWord r.ready, maskWord r.removed, 0#u64, 0#u64, 0#u64]

/-- The key of the ends of a queue. -/
def endsKey : waits.Queue → objects.WriteKey
  | .Waiters o | .Direct o => .Slot .Notification o.slot
  | .Deadlines => .Other 6287387181304512512#u64

/-- The key of a neighbour in a queue: its thread slot, or the ends where there is none. -/
def neighbour (q : waits.Queue) : Option U32 → objects.WriteKey
  | some j => .Slot .Thread j
  | none => endsKey q

/-- The keys of slot `i` and of its place in the deadline table, its own again without one. -/
def tableKeys (place : Option waits.Links) (i : U32) : Std.Array objects.WriteKey 3#usize :=
  match place with
  | none => Std.Array.make 3#usize [.Slot .Thread i, .Slot .Thread i, .Slot .Thread i]
  | some l => Std.Array.make 3#usize
      [.Slot .Thread i, neighbour .Deadlines l.prev, neighbour .Deadlines l.next]

/-- A wait record with the links `l` in `q`; those of a waiter on its wait set stand there. -/
def relink (q : waits.Queue) (l : waits.Links) (x : waits.WaitRecord) : waits.WaitRecord :=
  match q with
  | .Waiters _ => if onSet x.wait.kind then x else { x with queue := l }
  | .Direct _ => { x with wait := { x.wait with direct := l } }
  | .Deadlines => { x with wait := { x.wait with deadlines := l } }

/-- The table `t` with the storage of `u`: the backward function of the borrows of the code. -/
def backOf (t u : objects.ObjectTable) : objects.ObjectTable :=
  { u with
    capacities := t.capacities, first := t.first, directory := t.directory, counts := t.counts
    kernel := t.kernel }

/-! ## The view and its reads -/

/-- What the code reads of its records through their copies, by slot number, with the ends of the
deadline table. -/
structure View where
  wait : Nat → waits.WaitRecord
  set : Nat → waits.WaitSet
  notice : Nat → waits.Notification
  ends : waits.Ends
  completion : Option waits.Completion

/-- The view of the tables `w` with the copies `wc`. -/
def viewOf (w : waits.Waits) (wc : waits.WaitCopies) : View :=
  let d := if wc.changed then wc.deadlines else w.deadlines
  ⟨rawWait w wc, rawSet w wc, rawNotification w wc, ⟨d.first, d.last⟩, wc.completion⟩

namespace View

variable (V : View)

/-- The wait of the thread `r`, that of a new thread where the record is of another. -/
def waitOf (r : objects.ObjectRef) : waits.Wait :=
  let x := (V.wait r.slot.val).wait
  if refOf x.thread = refOf r then x else NEW

/-- What the thread `r` has registered at position `p`. -/
def held (r : objects.ObjectRef) (p : Nat) : Option waits.Registered :=
  heldIn (V.set r.slot.val) r p

/-- The notification `o`, cleared where the record is of another. -/
def noticeOf (o : objects.ObjectRef) : waits.Notification :=
  let n := V.notice o.slot.val
  if refOf n.object = refOf o then n else { CLEARED with object := o }

/-- The first position of `r` that registers the object `o` as a source of the kind `k`. -/
def positionOf (r : objects.ObjectRef) (k : waits.SourceKind) (o : objects.ObjectRef) :
    Option Nat :=
  (List.range 4).find? fun p => registersIn (V.held r p) k o

/-- The links of `r` in the waiter queue of `o`, held in its wait set. -/
def regLinks (r o : objects.ObjectRef) : waits.Links :=
  match V.positionOf r .Notification o with
  | none => UNLINKED
  | some p => linksIn (V.held r p)

/-- The links of slot `i` in the queue `q`. -/
def links (q : waits.Queue) (i : U32) : waits.Links :=
  let x := V.wait i.val
  match q with
  | .Waiters o => if onSet x.wait.kind then V.regLinks x.wait.thread o else x.queue
  | .Direct _ => x.wait.direct
  | .Deadlines => x.wait.deadlines

/-- The ends of the queue `q`. -/
def endsIn : waits.Queue → waits.Ends
  | .Waiters o => (V.noticeOf o).waiters
  | .Direct o => (V.noticeOf o).direct
  | .Deadlines => V.ends

/-- The place in `q` behind a thread, or before all where there is none. -/
def after (q : waits.Queue) : Option U32 → waits.Links
  | none => ⟨none, (V.endsIn q).first⟩
  | some i => ⟨some i, (V.links q i).next⟩

/-- The place behind all threads of `q`. -/
def tail (q : waits.Queue) : waits.Links := V.after q (V.endsIn q).last

/-- The first `n` threads backwards from `cur` in the deadline table, linked or not. -/
def back (V : View) : Nat → Option U32 → List U32
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some j => j :: back V n (V.wait j.val).wait.deadlines.prev

/-- The first of them whose deadline is not later than `d`. -/
def notLater (d : U64) (n : Nat) (cur : Option U32) : Option U32 :=
  (V.back n cur).find? fun j => decide ((V.wait j.val).wait.deadline ≤ d)

/-- The place of a new wait with the deadline `d`, none without a deadline. -/
def placeFor (d : U64) : Option waits.Links :=
  if d = 0#u64 then none else some (V.after .Deadlines (V.notLater d 256 V.ends.last))

/-- Whether a position registers a notification with a word that is not 0. -/
def signalled (x : Option waits.Registered) : Bool :=
  (sourceIn x .Notification).any fun o => decide ((V.noticeOf o).word ≠ 0#u64)

/-- Whether a position is reported as ready, given its two marks. -/
def readyAt (x : Option waits.Registered) (ready removed : Bool) : Bool :=
  x.isSome && !removed && (ready || V.signalled x)

/-- The report of the wait set of `r`, given the marks of its positions. -/
def report (r : objects.ObjectRef) (ready removed : Std.Array Bool 4#usize) : waits.Report :=
  let f := fun p => V.readyAt (V.held r p) (marked ready p) (marked removed p)
  let g := fun p => (V.held r p).isSome && marked removed p
  ⟨Std.Array.make 4#usize [f 0, f 1, f 2, f 3], Std.Array.make 4#usize [g 0, g 1, g 2, g 3]⟩

/-- The position at which the wait `x` waits on the source `o` through its wait set. -/
def waitsOn (x : waits.Wait) (k : waits.SourceKind) (o : objects.ObjectRef) : Option Nat :=
  if onSet x.kind then V.positionOf x.thread k o else none

/-- The entry of position `p` for a wait on its wait set. -/
def entryAt (x : waits.Wait) (p : Nat) : Option capabilities.EntryRef :=
  if onSet x.kind then (V.held x.thread p).map (·.source.entry) else none

/-- The waiter queue of the notification that `r` registers at position `p`. -/
def queueAt (r : objects.ObjectRef) (p : Nat) : Option waits.Queue :=
  (sourceIn (V.held r p) .Notification).map .Waiters

/-- The four places of the queues of the source of the wait `x`, in the order of the code. -/
def sourceCells (x : waits.Wait) : List (Option waits.Queue) :=
  match x.kind, x.source with
  | .Notification, some o => [some (.Waiters o), some (.Direct o), none, none]
  | .WaitSet, _ =>
    [V.queueAt x.thread 0, V.queueAt x.thread 1, V.queueAt x.thread 2, V.queueAt x.thread 3]
  | _, _ => [none, none, none, none]

/-- The queues that the end of the wait `x` leaves, in the order of the code. -/
def queuesOf (x : waits.Wait) : List waits.Queue :=
  (V.sourceCells x).filterMap id ++ if x.deadline = 0#u64 then [] else [.Deadlines]

/-! ### Keys -/

/-- The two keys of a place of `sourceCells`, the own key twice where it has no queue. -/
def cellKeys (i : U32) : Option waits.Queue → Std.Array objects.WriteKey 2#usize
  | none => Std.Array.make 2#usize [.Slot .Thread i, .Slot .Thread i]
  | some q => Std.Array.make 2#usize
      [neighbour q (V.links q i).prev, neighbour q (V.links q i).next]

/-- The eleven keys of the end of the wait `x`, whose own record gives the last two. -/
def endKeys (x : waits.Wait) : List objects.WriteKey :=
  .Slot .Thread x.thread.slot ::
      (V.sourceCells x).flatMap (fun c => (V.cellKeys x.thread.slot c).val) ++
    if x.deadline = 0#u64 then [.Slot .Thread x.thread.slot, .Slot .Thread x.thread.slot]
    else [neighbour .Deadlines x.deadlines.prev, neighbour .Deadlines x.deadlines.next]

theorem endKeys_length (x : waits.Wait) : (V.endKeys x).length = 11 := by
  have hc : ∀ c, (V.cellKeys x.thread.slot c).val.length = 2 := fun c => (V.cellKeys _ c).property
  have hs : (V.sourceCells x).length = 4 := by unfold sourceCells; split <;> rfl
  have hf : ((V.sourceCells x).flatMap fun c => (V.cellKeys x.thread.slot c).val).length = 8 := by
    simp only [List.length_flatMap, hc, List.map_const', hs, List.sum_replicate_nat]
  simp only [endKeys, List.length_append, List.length_cons, hf]
  split <;> rfl

/-- The eleven keys as the array of the code. -/
def endKeyArray (x : waits.Wait) : Std.Array objects.WriteKey 11#usize :=
  Std.Array.make 11#usize (V.endKeys x) (V.endKeys_length x)

/-- The keys of the neighbours of slot `i` in the queue `q`, as those of the specification. -/
def linkKeys (q : waits.Queue) (i : U32) : List Key :=
  [keyOf (neighbour q (V.links q i).prev), keyOf (neighbour q (V.links q i).next)]

/-- The keys of the end of the wait `x` without the repetitions of the code. -/
def leaveKeys (x : waits.Wait) : List Key :=
  T x.thread.slot.val :: (V.queuesOf x).flatMap (V.linkKeys · x.thread.slot)

/-- The keys of a new wait of slot `i` with the deadline `d`, without those repetitions. -/
def startKeys (i : U32) (d : U64) : List Key :=
  T i.val :: match V.placeFor d with
    | none => []
    | some l => [nbr l.prev, nbr l.next]

/-- The slot under whose key the links of slot `i` in the queue `q` are held. -/
def home (q : waits.Queue) (i : U32) : Nat :=
  let x := (V.wait i.val).wait
  match q with
  | .Waiters _ => if onSet x.kind then x.thread.slot.val else i.val
  | .Direct _ | .Deadlines => i.val

/-- The record of the neighbour `n` keeps its links in the queue `q` under its own slot. -/
def Named (q : waits.Queue) (n : Option U32) : Prop := ∀ j, n = some j → V.home q j = j.val

/-- The key under which the write of a neighbour stands. -/
def homeKey (q : waits.Queue) : Option U32 → Key
  | some j => T (V.home q j)
  | none => keyOf (endsKey q)

end View

/-! ## The stores -/

/-- Something that holds the records of the waits: the view of it, and its writes of the record of
a thread slot, of a notification in the slot of its reference, of the wait set of a thread by its
positions, of the ends of the deadline table and of the completion. -/
structure Store (σ : Type) where
  view : σ → View
  put : σ → U32 → waits.WaitRecord → σ
  putNotice : σ → waits.Notification → σ
  putSet : σ → objects.ObjectRef → (Nat → Option waits.Registered) → σ
  putEnds : σ → waits.Ends → σ
  putDone : σ → Option waits.Completion → σ

/-- One slot replaced; at 256 and beyond there is nothing to write. -/
def put {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i ∧ i < 256 then x else f j

/-- The view as a store: no write is lost. -/
def views : Store View where
  view V := V
  put V i x := { V with wait := ViewLemmas.put V.wait i.val x }
  putNotice V n := { V with notice := ViewLemmas.put V.notice n.object.slot.val n }
  putSet V r h := { V with set := ViewLemmas.put V.set r.slot.val (setOf r h) }
  putEnds V e := { V with ends := e }
  putDone V o := { V with completion := o }

/-- The copies with the wait record `x` at the place that slot `i` has or takes. -/
def withWait (wc : waits.WaitCopies) (i : U32) (x : waits.WaitRecord) : waits.WaitCopies :=
  { wc with
    index := takeIndex wc.index wc.len i
    slots := takeSlots wc.index wc.slots wc.len i
    records := wc.records.set (scalarOf .Usize (placeTo wc.index wc.len.val i.val)) x
    len := takeLen wc.index wc.len i }

/-- The copies with the wait set of `r` with the positions `h` at the place of its slot. -/
def withSet (wc : waits.WaitCopies) (r : objects.ObjectRef) (h : Nat → Option waits.Registered) :
    waits.WaitCopies :=
  let c := wc.sets
  { wc with sets := ⟨takeIndex c.index c.len r.slot,
      c.fields.set (scalarOf .Usize (placeTo c.index c.len.val r.slot.val)) (setOf r h),
      takeLen c.index c.len r.slot⟩ }

/-- The copies with the notification `n` at the place of its slot. -/
def withNotice (wc : waits.WaitCopies) (n : waits.Notification) : waits.WaitCopies :=
  let c := wc.notifications
  { wc with notifications := ⟨takeIndex c.index c.len n.object.slot,
      c.fields.set (scalarOf .Usize (placeTo c.index c.len.val n.object.slot.val)) n,
      takeLen c.index c.len n.object.slot⟩ }

/-- The copies over the tables `w` as a store: a write that finds no place is lost. -/
def copies (w : waits.Waits) : Store waits.WaitCopies where
  view := viewOf w
  put wc i x := if HasPlace wc.index wc.len.val i.val then withWait wc i x else wc
  putNotice wc n :=
    if HasPlace wc.notifications.index wc.notifications.len.val n.object.slot.val then
      withNotice wc n else wc
  putSet wc r h :=
    if HasPlace wc.sets.index wc.sets.len.val r.slot.val then withSet wc r h else wc
  putEnds wc e := { wc with deadlines := ⟨e.first, e.last⟩, changed := true }
  putDone wc o := { wc with completion := o }

section Rules

variable (V : View)

theorem copies_view (w : waits.Waits) : (copies w).view = viewOf w := rfl
theorem views_view : views.view V = V := rfl
theorem views_put (i : U32) (x : waits.WaitRecord) :
    views.put V i x = { V with wait := put V.wait i.val x } := rfl
theorem views_putNotice (n : waits.Notification) :
    views.putNotice V n = { V with notice := put V.notice n.object.slot.val n } := rfl
theorem views_putSet (r : objects.ObjectRef) (h : Nat → Option waits.Registered) :
    views.putSet V r h = { V with set := put V.set r.slot.val (setOf r h) } := rfl
theorem views_putEnds (e : waits.Ends) : views.putEnds V e = { V with ends := e } := rfl
theorem views_putDone (o : Option waits.Completion) :
    views.putDone V o = { V with completion := o } := rfl

end Rules

/-! ## The operations -/

section Operations

variable {σ : Type} (S : Store σ) (c : σ)

/-- Position `p` of the wait set of `r` replaced, under the thread `r`. -/
def putHeld (r : objects.ObjectRef) (p : Nat) (x : Option waits.Registered) : σ :=
  S.putSet c r fun p' => if p' = p then x else (S.view c).held r p'

/-- The ends of the queue `q` replaced. -/
def setEnds (q : waits.Queue) (e : waits.Ends) : σ :=
  match q with
  | .Waiters o => S.putNotice c { (S.view c).noticeOf o with waiters := e }
  | .Direct o => S.putNotice c { (S.view c).noticeOf o with direct := e }
  | .Deadlines => S.putEnds c e

/-- The links of `r` in the waiter queue of `o` replaced in its wait set. -/
def setRegLinks (r o : objects.ObjectRef) (l : waits.Links) : σ :=
  match (S.view c).positionOf r .Notification o with
  | none => c
  | some p => putHeld S c r p (((S.view c).held r p).map fun x => { x with links := l })

/-- The links of slot `i` in the queue `q` replaced. -/
def setLinks (q : waits.Queue) (i : U32) (l : waits.Links) : σ :=
  let x := (S.view c).wait i.val
  match q with
  | .Waiters o =>
    if onSet x.wait.kind then setRegLinks S c x.wait.thread o l else S.put c i { x with queue := l }
  | .Direct _ => S.put c i { x with wait := { x.wait with direct := l } }
  | .Deadlines => S.put c i { x with wait := { x.wait with deadlines := l } }

/-- What follows `prev` in `q` is now `next`; without a `prev` it is the first. -/
def setNext (q : waits.Queue) (prev next : Option U32) : σ :=
  match prev with
  | none => setEnds S c q { (S.view c).endsIn q with first := next }
  | some j => setLinks S c q j { (S.view c).links q j with next := next }

/-- What precedes `next` in `q` is now `prev`; without a `next` it is the last. -/
def setPrev (q : waits.Queue) (next prev : Option U32) : σ :=
  match next with
  | none => setEnds S c q { (S.view c).endsIn q with last := prev }
  | some j => setLinks S c q j { (S.view c).links q j with prev := prev }

/-- The three writes of a queue: behind `p` comes `u`, before `n` comes `v`, and slot `t` has the
links `l`, each on the records as the one before left them. -/
def splice (q : waits.Queue) (p n u v : Option U32) (t : U32) (l : waits.Links) : σ :=
  setLinks S (setPrev S (setNext S c q p u) q n v) q t l

/-- Slot `i` joins the queue `q` at the place `l`. -/
def join (q : waits.Queue) (l : waits.Links) (i : U32) : σ :=
  splice S c q l.prev l.next (some i) (some i) i l

/-- Slot `i` leaves the queue `q`. -/
def leave (q : waits.Queue) (i : U32) : σ :=
  let l := (S.view c).links q i
  splice S c q l.prev l.next l.next l.prev i UNLINKED

/-- The thread `r` leaves the queue of its position `p`. -/
def leaveAt (r : objects.ObjectRef) (p : Nat) : σ :=
  match (S.view c).queueAt r p with
  | none => c
  | some q => leave S c q r.slot

/-- The positions `ps` in turn, each on the queues as the ones before left them. -/
def leaveSources (r : objects.ObjectRef) (ps : List Nat) : σ :=
  ps.foldl (fun c p => leaveAt S c r p) c

/-- The wait `x` leaves the queues of its source. -/
def leaveCells (x : waits.Wait) : σ :=
  match x.kind, x.source with
  | .Notification, some o =>
    leave S (leave S c (.Waiters o) x.thread.slot) (.Direct o) x.thread.slot
  | .WaitSet, _ => leaveSources S c x.thread (List.range 4)
  | _, _ => c

/-- The wait `x` leaves the queues of its source, and with a deadline the deadline table. -/
def leaveQueues (x : waits.Wait) : σ :=
  if x.deadline = 0#u64 then leaveCells S c x
  else leave S (leaveCells S c x) .Deadlines x.thread.slot

/-- The marked positions among `ps` of the wait set of `r` are free. -/
def clear (r : objects.ObjectRef) (a : Std.Array Bool 4#usize) (ps : List Nat) : σ :=
  ps.foldl (fun c p => if marked a p then putHeld S c r p none else c) c

/-- The beginning of the wait `x`, with a place in the deadline table where it has one. -/
def start (x : waits.Wait) (place : Option waits.Links) : σ :=
  let c1 := S.put c x.thread.slot { (S.view c).wait x.thread.slot.val with wait := x }
  let c2 := S.put c1 x.thread.slot { (S.view c1).wait x.thread.slot.val with queue := UNLINKED }
  match place with
  | none => c2
  | some l => join S c2 .Deadlines l x.thread.slot

/-- The completion that the end `e` of the wait `x` leaves. -/
def doneOf (x : waits.Wait) (e : waits.Ending) : Option waits.Completion :=
  e.outcome.map fun o => ⟨x.thread, o, x.form⟩

/-- The end `e` of the wait `x`: it leaves its queues, the removed positions are free, and the
record has no kind, the pause of `e` and a completion. -/
def finish (x : waits.Wait) (e : waits.Ending) : σ :=
  let c1 := clear S (leaveQueues S c x) x.thread e.removed (List.range 4)
  let y := (S.view c1).wait x.thread.slot.val
  S.putDone (S.put c1 x.thread.slot
    { y with wait := { y.wait with kind := .None, pause := e.pause } }) (doneOf x e)

end Operations

/-! ## The view and the statements -/

/-- A wait record of the code as that of the specification. -/
def waitVal (x : waits.WaitRecord) : Krepi.Spec.Waits.WaitRecord :=
  { kind := waitKindOf x.wait.kind
    source := x.wait.source.map refOf
    entries := x.wait.entries.val.filterMap (·.map Caps.entryRefOf)
    generation := word64 x.wait.generation
    deadline := word64 x.wait.deadline
    form := formOf x.wait.form
    pause := x.wait.pause.map Caps.entryRefOf
    queue := linksOf x.queue
    direct := linksOf x.wait.direct
    deadlines := linksOf x.wait.deadlines }

/-- The positions of a wait set as the registrations of the specification. -/
def setVal (y : waits.WaitSet) : List (Option Krepi.Spec.Waits.Registration) :=
  y.positions.val.map (·.held.map registrationOf)

/-- The fields of a notification as those of the specification. -/
def noticeVal (n : waits.Notification) : Krepi.Spec.Waits.Notification :=
  ⟨word64 n.word, endsOf n.waiters, endsOf n.direct⟩

section Agree

variable (w : waits.Waits) (wc : waits.WaitCopies) (s : Krepi.Spec.Waits.State) (i : Nat)
  (r e : objects.ObjectRef)

theorem rawWait_view : rawWait w wc i = (viewOf w wc).wait i := rfl
theorem rawSet_view : rawSet w wc i = (viewOf w wc).set i := rfl
theorem rawNotification_view : rawNotification w wc i = (viewOf w wc).notice i := rfl
theorem heldAt_view : heldAt w wc r i = (viewOf w wc).held r i := rfl
theorem waitFor_view : waitFor w wc r = (viewOf w wc).waitOf r := rfl
theorem readDeadlines_view : readDeadlines w wc = endsOf (viewOf w wc).ends := rfl

theorem registeredAt_view : registeredAt w wc r e = (viewOf w wc).positionOf r .Endpoint e := by
  refine congrArg (List.find? · (List.range 4)) (funext fun p => ?_)
  rw [heldAt_view]
  cases (viewOf w wc).held r p with
  | none => rfl
  | some y => obtain ⟨⟨k, _, _⟩, _⟩ := y; cases k <;> rfl

theorem readWait_view : readWait w wc s i =
    if Current s .thread i (refOf ((viewOf w wc).wait i).wait.thread) (s.threadRef i) then
      waitVal ((viewOf w wc).wait i) else .fresh := rfl

theorem readSet_view : readSet w wc s i =
    if Current s .thread i (refOf ((viewOf w wc).set i).thread) (s.threadRef i) then
      setVal ((viewOf w wc).set i) else [none, none, none, none] := rfl

theorem readNotification_view : readNotification w wc s i =
    if Current s .notification i (refOf ((viewOf w wc).notice i).object) (noticeRef s i) then
      noticeVal ((viewOf w wc).notice i) else .cleared := rfl

end Agree

/-! ## Values -/

section Values

variable {q : waits.Queue} {l l' : waits.Links} {x : waits.WaitRecord}

theorem refOf_inj {a b : objects.ObjectRef} : refOf a = refOf b ↔ a = b := by
  obtain ⟨p, s, g⟩ := a; obtain ⟨p', s', g'⟩ := b
  simp only [refOf, Krepi.Spec.Objects.ObjectRef.mk.injEq, objects.ObjectRef.mk.injEq, word32_inj,
    word64_inj]

theorem onSet_iff {k : waits.WaitKind} : onSet k = true ↔ k = .WaitSet := by
  cases k <;> simp only [onSet, reduceCtorEq]

theorem onSet_waitKindOf (k : waits.WaitKind) : (waitKindOf k == .waitSet) = onSet k := by
  cases k <;> rfl

theorem keyOf_table : keyOf (endsKey .Deadlines) = TAB := rfl

theorem keyOf_neighbour (n : Option U32) : keyOf (neighbour .Deadlines n) = nbr n := by
  cases n <;> rfl

theorem relink_relink : relink q l (relink q l' x) = relink q l x := by
  cases q with
  | Direct | Deadlines => rfl
  | Waiters =>
    cases h : onSet x.wait.kind <;> simp only [relink, h, Bool.false_eq_true, ↓reduceIte]

/-- The write of links leaves every other field of the wait. -/
theorem relink_wait : (relink q l x).wait = { x.wait with
    direct := (relink q l x).wait.direct, deadlines := (relink q l x).wait.deadlines } := by
  cases q <;> simp only [relink]
  split <;> rfl

theorem mem_positionsOf {a : Std.Array Bool 4#usize} {p : Nat} :
    p ∈ positionsOf a ↔ p < 4 ∧ marked a p = true := by
  simp only [positionsOf, List.mem_filter, List.mem_range, marked]

theorem word64_maskWord (a : Std.Array Bool 4#usize) :
    word64 (maskWord a) = maskOf (positionsOf a) := by
  simp only [maskWord, maskOf, mem_positionsOf, Nat.reduceLT, true_and]
  generalize marked a 0 = b₀, marked a 1 = b₁, marked a 2 = b₂, marked a 3 = b₃
  decide +revert

theorem testBit_maskWord (a : Std.Array Bool 4#usize) {p : Nat} (hp : p < 4) :
    (maskWord a).val.testBit p = marked a p := by
  unfold maskWord
  match p, hp with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    generalize marked a 0 = b₀, marked a 1 = b₁, marked a 2 = b₂, marked a 3 = b₃
    decide +revert

theorem backOf_inPlace (t : objects.ObjectTable) : InPlace t (backOf t) := fun _ => rfl

theorem backOf_backOf (t u : objects.ObjectTable) : backOf t (backOf t u) = backOf t u := rfl

/-- A wait that is neither on a notification nor on its wait set is in no queue of a source. -/
theorem cells_other {σ : Type} {S : Store σ} {c : σ} {V : View} {x : waits.Wait}
    (hk : x.kind ≠ .WaitSet) (hs : x.kind = .Notification → x.source = none) :
    V.sourceCells x = [none, none, none, none] ∧ leaveCells S c x = c := by
  unfold View.sourceCells leaveCells
  cases h : x.kind with
  | WaitSet => exact absurd h hk
  | Notification => rw [hs h]; exact ⟨rfl, rfl⟩
  | None | Call | Receive | Sleep => exact ⟨rfl, rfl⟩

end Values

/-! ## Reads after one write -/

section Reads

variable {α : Type} {f : Nat → α} {i j : Nat} {x y : α}

theorem put_self (h : i < 256) : put f i x i = x := by simp only [put, h, and_self, ↓reduceIte]

theorem put_ne (h : j ≠ i) : put f i x j = f j := by simp only [put, h, false_and, ↓reduceIte]

theorem put_put : put (put f i x) i y = put f i y := by
  funext j; simp only [put]; split <;> rfl

theorem put_eta : put f i (f i) = f := by
  funext j; simp only [put]; split
  · next h => rw [h.1]
  · rfl

variable {V : View} {r r' o : objects.ObjectRef} {p : Nat} {k : waits.SourceKind}

/-- A wait of a kind stands in the record of its slot. -/
theorem waitOf_own (h : (V.waitOf r).kind ≠ .None) :
    (V.wait r.slot.val).wait = V.waitOf r ∧ (V.waitOf r).thread = r := by
  unfold View.waitOf at h ⊢
  by_cases hr : refOf (V.wait r.slot.val).wait.thread = refOf r
  · simp only [hr, ↓reduceIte]; exact ⟨trivial, refOf_inj.1 hr⟩
  · simp only [hr, ↓reduceIte] at h; exact absurd rfl h

theorem noticeOf_object : (V.noticeOf o).object = o := by
  unfold View.noticeOf
  by_cases h : refOf (V.notice o.slot.val).object = refOf o
  · simp only [h, ↓reduceIte]; exact refOf_inj.1 h
  · simp only [h, ↓reduceIte]

/-- A registration is held at one of the four positions, in a wait set that names the thread. -/
theorem heldIn_some {s : waits.WaitSet} {z : waits.Registered} (h : heldIn s r p = some z) :
    p < 4 ∧ s.thread = r := by
  unfold heldIn at h
  split at h
  · next hr =>
    refine ⟨Nat.not_le.1 fun hp => ?_, refOf_inj.1 hr⟩
    rw [List.getElem?_eq_none (by rw [s.positions.property]; exact hp)] at h
    simp only [Option.bind_none, reduceCtorEq] at h
  · exact nomatch h

theorem heldIn_setOf (h : Nat → Option waits.Registered) :
    heldIn (setOf r h) r' p = if refOf r = refOf r' ∧ p < 4 then h p else none := by
  by_cases hr : refOf r = refOf r' ∧ p < 4
  · rw [ite_eq_left hr, heldIn, ite_eq_left (show refOf (setOf r h).thread = _ from hr.1)]
    match p, hr.2 with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · rw [ite_eq_right hr]
    refine Option.eq_none_iff_forall_ne_some.2 fun z hz => hr ?_
    exact ⟨congrArg refOf (heldIn_some hz).2, (heldIn_some hz).1⟩

theorem positionOf_some (h : V.positionOf r k o = some p) :
    p < 4 ∧ ∃ z, V.held r p = some z ∧ z.source.kind = k ∧ z.source.object = o := by
  refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), ?_⟩
  have hx := List.find?_some h
  cases hz : V.held r p with
  | none => simp only [hz, registersIn, sourceIn, Option.any_none, Bool.false_eq_true] at hx
  | some z =>
    obtain ⟨⟨k', o', _⟩, _⟩ := z
    rw [hz] at hx
    cases k' <;> cases k <;>
      first
      | exact ⟨_, rfl, rfl, refOf_inj.1 (of_decide_eq_true hx)⟩
      | exact absurd hx Bool.false_ne_true

theorem putNotice_noticeOf (n : waits.Notification) : (views.putNotice V n).noticeOf o =
    if o.slot = n.object.slot ∧ o.slot.val < 256 then
      if refOf n.object = refOf o then n else { CLEARED with object := o }
    else V.noticeOf o := by
  by_cases hs : o.slot = n.object.slot
  · by_cases hl : o.slot.val < 256
    · rw [ite_eq_left ⟨hs, hl⟩]
      simp only [View.noticeOf, views, ← hs, put_self hl]
    · rw [ite_eq_right fun h => hl h.2]
      simp only [View.noticeOf, views, put, ← hs, hl, and_false, ↓reduceIte]
  · rw [ite_eq_right fun h => hs h.1]
    simp only [View.noticeOf, views, put_ne fun h => hs (UScalar.eq_of_val_eq h)]

theorem setEnds_noticeOf (ho : o.slot.val < 256) (e : waits.Ends) :
    (setEnds views V (.Waiters o) e).noticeOf o = { V.noticeOf o with waiters := e } ∧
      (setEnds views V (.Direct o) e).noticeOf o = { V.noticeOf o with direct := e } := by
  constructor <;>
    simp only [setEnds, putNotice_noticeOf, views_view, noticeOf_object, ho, and_self, ↓reduceIte]

theorem putHeld_held (x : Option waits.Registered) (p' : Nat) : (putHeld views V r p x).held r' p' =
    if r'.slot = r.slot ∧ r.slot.val < 256 then
      if refOf r = refOf r' ∧ p' < 4 then if p' = p then x else V.held r p' else none
    else V.held r' p' := by
  by_cases hs : r'.slot = r.slot
  · by_cases hl : r.slot.val < 256
    · rw [ite_eq_left ⟨hs, hl⟩]
      refine Eq.trans ?_ (heldIn_setOf fun p' => if p' = p then x else V.held r p')
      simp only [View.held, putHeld, views, hs, put_self hl]
    · rw [ite_eq_right fun h => hl h.2]
      simp only [View.held, putHeld, views, put, hl, and_false, ↓reduceIte]
  · rw [ite_eq_right fun h => hs h.1]
    simp only [View.held, putHeld, views, put_ne fun h => hs (UScalar.eq_of_val_eq h)]

theorem setRegLinks_held (l : waits.Links) : (setRegLinks views V r o l).held r' p =
    if refOf r' = refOf r ∧ V.positionOf r .Notification o = some p ∧ r.slot.val < 256 then
      (V.held r p).map fun z => { z with links := l }
    else V.held r' p := by
  unfold setRegLinks
  simp only [views_view]
  cases hq : V.positionOf r .Notification o with
  | none => rw [ite_eq_right fun h => nomatch h.2.1]
  | some p₀ =>
    obtain ⟨hp₀, z, hz, -⟩ := positionOf_some hq
    rw [putHeld_held]
    by_cases hs : r'.slot = r.slot ∧ r.slot.val < 256
    · rw [ite_eq_left hs]
      by_cases hr : refOf r = refOf r' ∧ p < 4
      · cases refOf_inj.1 hr.1
        rw [ite_eq_left hr]
        by_cases hp : p = p₀
        · subst hp; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, hs.2⟩]
        · rw [ite_eq_right hp, ite_eq_right fun h => hp (Option.some.inj h.2.1).symm]
      · have hn : ¬(refOf r' = refOf r ∧ some p₀ = some p ∧ r.slot.val < 256) :=
          fun h => hr ⟨h.1.symm, Option.some.inj h.2.1 ▸ hp₀⟩
        rw [ite_eq_right hr, ite_eq_right hn]
        refine (Option.eq_none_iff_forall_ne_some.2 fun y hy => hr ⟨?_, (heldIn_some hy).1⟩).symm
        rw [← (heldIn_some hz).2, ← hs.1, (heldIn_some hy).2]
    · rw [ite_eq_right hs, ite_eq_right fun h => hs ⟨by rw [refOf_inj.1 h.1], h.2.2⟩]

/-- The links of a waiter on its wait set are written there. -/
theorem setLinks_onSet {σ : Type} {S : Store σ} {c : σ} {i : U32}
    (h : onSet ((S.view c).wait i.val).wait.kind = true) (l : waits.Links) :
    setLinks S c (.Waiters o) i l = setRegLinks S c ((S.view c).wait i.val).wait.thread o l :=
  ite_eq_left h

/-- All other links are written in the wait record. -/
theorem setLinks_put {σ : Type} {S : Store σ} {c : σ} {q : waits.Queue} {i : U32}
    (h : ∀ o, q = .Waiters o → onSet ((S.view c).wait i.val).wait.kind = false) (l : waits.Links) :
    setLinks S c q i l = S.put c i (relink q l ((S.view c).wait i.val)) := by
  cases q with
  | Direct | Deadlines => rfl
  | Waiters o => simp only [setLinks, relink, h o rfl, Bool.false_eq_true, ↓reduceIte]

theorem setLinks_wait (V : View) (q : waits.Queue) (i : U32) (l : waits.Links) (j : Nat) :
    (setLinks views V q i l).wait j =
      if j = i.val ∧ i.val < 256 then relink q l (V.wait i.val) else V.wait j := by
  by_cases h : ∀ o, q = .Waiters o → onSet (V.wait i.val).wait.kind = false
  · rw [setLinks_put h]; rfl
  · simp only [not_forall, Bool.not_eq_false] at h
    obtain ⟨o, rfl, hk⟩ := h
    have hw : (setRegLinks views V (V.wait i.val).wait.thread o l).wait = V.wait := by
      unfold setRegLinks; split <;> rfl
    rw [setLinks_onSet hk, views_view, hw, relink, ite_eq_left hk]
    split
    · next hj => rw [hj.1]
    · rfl

end Reads

end Krepi.Proofs.Waits.Refinement.ViewLemmas
