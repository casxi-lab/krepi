module

public import Krepi.Statements.Waits.ObjectsRepresentation

/-!
# Waits: the records of the code and the keys of their copies

What the code of the module `waits` reads at a slot number, the shape of the
copies of a write set in progress, and the keys and the room of the write-set
buffer beside them. The representation of the state
(`Krepi.Statements.Waits.Representation`) and the propositions for the target
`ipc` (`Krepi.Statements.Waits.Provided`) both rest on these definitions. The
module imports no specification of the component: the propositions say what the
code does to its own records.

**Reads.** The code holds each record twice while a write set is in progress,
in its table and as a copy, and reads the copy where there is one, whatever the
buffer holds (`rawAt`). `rawWait`, `rawSet` and `rawNotification` are the
record, the wait set and the notification of a slot whatever object they
name. The code reads a record by its slot number when it walks a queue, and
otherwise compares the reference in the record with the one that it looks for.

Every definition but `CLEARED` and `rawNotification` is that of the same name
of the target `ipc`, in the modules `Representation`, `WriteSets`,
`LedgerRepresentation` and `Assumptions` of `Krepi.Statements.Ipc`, in the
namespace of the generated types of this target, and a change of one is a change
of the other. The copy is necessary because a module of statements imports the
generated definitions of one target alone (`Krepi.Statements.Basic`).
`stageEach` and `Staged` are `Ledger.stageEach` and `Ledger.Staged` there; the
documentation of `T` and of `stageEach` differs where it speaks of the
components of that target. The numbers that they hold, such as that of `TAB`, are
literals and not the constants of the code. The argument `T` of `stageEach` and
`Staged` is an object table, named as there, and not the key `T` of a thread.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U8 U32)
open KrepiGen.Waits
open Krepi.Spec
open Krepi.Spec.Objects (ObjectTable WriteSet W)
open Krepi.Statements.Waits.Objects (refOf tableOf WriteSetRepr InPlace)

namespace Krepi.Statements.Waits

/-! ## Records that hold nothing

The fields that the code reads beyond its tables and in a record of another
object, but for the reference. They are literals here, not the constants of the
code, so that a change of one of those contradicts the statements. -/

/-- The reference that no object has, since no pool has the number 0. -/
def NOREF : objects.ObjectRef := ⟨0#u64, 0#u32, 0#u64⟩

/-- The links of a thread in no queue. -/
def UNLINKED : waits.Links := ⟨none, none⟩

/-- The fields of the wait record of a new thread. -/
def NEW : waits.Wait :=
  { thread := NOREF, kind := .None, source := none,
    entries := Std.Array.make 2#usize [none, none], generation := 0#u64, deadline := 0#u64,
    form := .Two, pause := none, direct := UNLINKED, deadlines := UNLINKED }

/-- A wait set without a registration. -/
def NO_SET : waits.WaitSet :=
  ⟨NOREF, Std.Array.make 4#usize [⟨none⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩]⟩

/-- The fields of a notification slot that no signal and no wait has written. -/
def CLEARED : waits.Notification := ⟨NOREF, 0#u64, ⟨none, none⟩, ⟨none, none⟩⟩

/-! ## Reads through the copies -/

/-- The entry of slot `i` in the index of a table of copies: 0 when the copies
hold no record of the slot, one more than the place of its copy when they do,
and 0 at and beyond the 256 slots of the array. -/
def placeOf (index : Std.Array U8 256#usize) (i : Nat) : Nat := (index.val.getD i 0#u8).val

/-- What the code reads for slot `i`, whose entry in the index is `place`: its
copy when it has one, otherwise the item of the table, and `d` beyond it. -/
def rawAt {α : Type} (place : Nat) (table copies : List α) (i : Nat) (d : α) : α :=
  if place = 0 then table.getD i d else copies.getD (place - 1) d

/-- The wait record of thread slot `i` with its links in the queue of its
source, whatever thread it describes. -/
def rawWait (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitRecord :=
  rawAt (placeOf wc.index i) w.records.val wc.records.val i ⟨NEW, UNLINKED⟩

/-- The wait set of thread slot `i`, whatever thread it describes. -/
def rawSet (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitSet :=
  rawAt (placeOf wc.sets.index i) w.sets.val wc.sets.fields.val i NO_SET

/-- The fields of notification slot `i`, whatever notification they describe. -/
def rawNotification (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.Notification :=
  rawAt (placeOf wc.notifications.index i) w.notifications.slots.val
    wc.notifications.fields.val i CLEARED

/-- What position `p` of the wait set of the thread `r` holds: its
registration, and none at a free position, beyond the four positions and when
the wait set of its slot is that of another thread. -/
def heldAt (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) (p : Nat) :
    Option waits.Registered :=
  let set := rawSet w wc r.slot.val
  if refOf set.thread = refOf r then set.positions.val[p]?.bind (·.held) else none

/-! ## The shape of the copies -/

/-- The shape of a table of copies: at most 64 of them, and `index` and
`slots`, the slot number of each copy, are the inverse of each other on the
places below `len`. -/
def PlacesShaped (index : Std.Array U8 256#usize) (slots : List U32) (len : Nat) : Prop :=
  len ≤ 64 ∧ (∀ j < len, placeOf index (slots.getD j 0#u32).val = j + 1) ∧
    ∀ i, placeOf index i ≠ 0 →
      placeOf index i ≤ len ∧ (slots.getD (placeOf index i - 1) 0#u32).val = i

/-- The three tables of copies of the waits keep their shape. Those of the wait
sets and of the notifications hold no slot numbers: the slot of a copy is that
of the reference in it. -/
def WaitsShaped (wc : waits.WaitCopies) : Prop :=
  PlacesShaped wc.index wc.slots.val wc.len.val ∧
    PlacesShaped wc.sets.index (wc.sets.fields.val.map (·.thread.slot)) wc.sets.len.val ∧
    PlacesShaped wc.notifications.index (wc.notifications.fields.val.map (·.object.slot))
      wc.notifications.len.val

/-- The buffer `B` holds the key of the slot of each copy of the waits: of a
wait record and of a wait set the thread slot, and of a notification its slot. -/
def WaitsStaged (wc : waits.WaitCopies) (B : WriteSet) : Prop :=
  (∀ i, placeOf wc.index i ≠ 0 ∨ placeOf wc.sets.index i ≠ 0 → .slot .thread i ∈ B.keys) ∧
    ∀ i, placeOf wc.notifications.index i ≠ 0 → .slot .notification i ∈ B.keys

/-! ## Keys -/

/-- The key of thread slot `i`, under which the buffer holds every record of
its thread. -/
abbrev T (i : Nat) : Objects.Key := .slot .thread i

/-- The key of the ends of the deadline table, the ASCII bytes of `WAITS` above
24 bits. -/
abbrev TAB : Objects.Key := .other 0x5741_4954_5300_0000

/-- The key of a neighbour in the deadline table: its thread slot, or the ends
of the table where there is none. -/
def nbr : Option U32 → Objects.Key
  | some j => T j.val
  | none => TAB

/-- The keys of the two neighbours of the wait `x` in the deadline table, none
for a wait without a deadline. -/
def deadlineKeys (x : waits.Wait) : List Objects.Key :=
  if x.deadline.val = 0 then [] else [nbr x.deadlines.prev, nbr x.deadlines.next]

/-- The keys of the neighbours of the thread `r`, which waits on its wait set,
in the waiter queue of each notification that it has registered: the thread
slot of each, or the slot of the notification where there is none. -/
def noticeKeys (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) :
    List Objects.Key :=
  (List.range 4).flatMap fun p =>
    match heldAt w wc r p with
    | none => []
    | some x =>
      match x.source.kind with
      | .Endpoint => []
      | .Notification =>
        let key : Option U32 → Objects.Key := fun
          | some j => T j.val
          | none => .slot .notification x.source.object.slot.val
        [key x.links.prev, key x.links.next]

/-! ## Room in the buffer and what is staged -/

/-- The number of the keys `keys` that the buffer `B` does not hold, each
counted once. -/
def newKeys (B : WriteSet) (keys : List Objects.Key) : Nat :=
  ((keys.filter (· ∉ B.keys)).eraseDups).length

/-- The buffer `B` has room for the keys `keys` and for `n` more: its items,
those of `keys` that it does not hold, each once, and `n` are at most $W$. -/
def Room (B : WriteSet) (keys : List Objects.Key) (n : Nat) : Prop :=
  B.entries.length + newKeys B keys + n ≤ W

/-- The buffer `B` with the keys `keys` staged one after the other over the
table `T`, each by `WriteSet.stage`, whose error leaves the buffer as it was
and does not end the staging. `WriteSet.stageAll` ends at the first error
and gives no buffer then, so it does not describe an entry that ignores the
results of its calls of `stage`, as those of the waits do. -/
def stageEach (B : WriteSet) (T : ObjectTable) (keys : List Krepi.Spec.Objects.Key) :
    WriteSet :=
  keys.foldl (init := B) fun B k =>
    match B.stage T k with
    | .ok B' => B'
    | .error _ => B

/-- What an entry that stages the keys `keys` over the table `T` does to the
buffer `ws`, which stands for `B`: the buffer `ws'` that it leaves stands for
`stageEach B T keys`, and the items that `ws` held are its first items, each
key and each copy as it was. -/
def Staged (ws ws' : objects.WriteSet) (B : WriteSet) (T : ObjectTable)
    (keys : List Krepi.Spec.Objects.Key) : Prop :=
  WriteSetRepr ws' (stageEach B T keys) ∧
    (ws'.keys.val.zip ws'.copies.val).take ws.len.val =
      (ws.keys.val.zip ws.copies.val).take ws.len.val

/-! ## The object table -/

/-- An entry that takes the object table by `&mut` leaves it: it returns the
table `t` itself, and a backward function that writes the storage in place. -/
def TableKept (t t' : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable) :
    Prop :=
  t' = t ∧ InPlace t back

end Krepi.Statements.Waits
