module

public import Krepi.Proofs.Ipc.Refinement.CapsWordsLemmas
public import Krepi.Proofs.Ipc.Refinement.ReleaseLemmas
import Mathlib.Util.CountHeartbeats

/-!
# IPC: a run of a call on the capability tables

The definitions that the refinement proofs of the entries share:

- `Wrote`, the conclusion of a write entry, with the keys that it stages
  (`stagedKeys`, `failedKeys`);
- `Reads` and `TableReads`, that the storage of the object table, with the
  copies of a buffer over it or alone, holds the entries of a state, and
  `AncestorsOf`, what the walk of a path finds;
- `Run`, that the tables and the buffer which a call has reached stand for a
  state, with the keys that it has staged and the copies that it has changed;
- `RoomFor`, that a buffer has room for the keys which a call stages.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Ipc
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-! ## The keys and the conclusion of a write entry -/

/-- The keys that a successful call stages: those of its write set `keys`, or the
process slot `process` of its table alone when that is empty. -/
def stagedKeys (process : Nat) : List Key → List Krepi.Spec.Objects.Key
  | [] => [.slot .process process]
  | keys => keys.map itemKey

/-- The items of the write set `keys` whose keys a call that fails with `x`
has staged: all of them after an error of the write phase, which `object`
carries, and none after that of a check. -/
def failedKeys (x : CapabilityError) (keys : List Key) : List Key :=
  match x with
  | .object _ => keys
  | _ => []

/-- The conclusion of a call of a write entry on the tables `T` and the buffer
`ws`, which with the object table `t` stand for the state `s`: the call gives
`r` and leaves `T'` and `ws'`, where the specification gives `e` on `s` with
the write set `keys`; `process` is the process slot of the table of the call,
and `rel` relates the values.

- **Success.** The values are related, what the call leaves stands for the state
  of the specification, the items outside the write set keep their copies, and
  the keys added are exactly `stagedKeys`.
- **Failure.** The error is that of the specification, the tables and every
  item are as they were, the buffer still stands for `s`, and the keys added
  are exactly those of a call with the write set `failedKeys`. -/
def Wrote {α β : Type} (rel : α → β → Prop) (T : capabilities.Tables) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (s : State) (process : Nat) (keys : List Key)
    (e : Except CapabilityError (State × β))
    (r : core.result.Result α capabilities.CapabilityError) (T' : capabilities.Tables)
    (ws' : objects.WriteSet) : Prop :=
  Writes (fun T' s' => ∃ B', StateRepr T' t ws' B' s') rel (errorOf · = ·) T r T' e ∧
    match e with
    | .ok _ =>
      Kept ws ws' (keys.map itemKey) ∧
        ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨ k ∈ stagedKeys process keys
    | .error x =>
      Kept ws ws' [] ∧ (∃ B', StateRepr T t ws' B' s) ∧
        ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨ k ∈ stagedKeys process (failedKeys x keys)

/-! ## Reading -/

/-- The words of entry `i` of table `p` in the storage. -/
def tableEntry (st : capabilities.reads.Stored) (p i : Nat) : Option objects.CapabilityEntry :=
  if i < st.slots.val then st.entries.val[p * st.slots.val + i]? else none

/-- The words of entry `i` of table `p` that a read finds: the copy of the
buffer, and those of the storage where it holds none. -/
def seenEntry (st : capabilities.reads.Stored) (ws : objects.WriteSet) (p i : Nat) :
    Option objects.CapabilityEntry :=
  (heldEntry ws p i).or (tableEntry st p i)

/-- The storage alone holds the entries of `s`. -/
structure TableReads (st : capabilities.reads.Stored) (s : State) : Prop where
  slots : st.slots.val = s.slots
  entry : ∀ p i, OptionRel EntryRepr (tableEntry st p i) (s.entry? p i)

/-- The storage with the copies of `ws` over it holds the entries of `s`. -/
structure Reads (st : capabilities.reads.Stored) (ws : objects.WriteSet) (s : State) : Prop where
  slots : st.slots.val = s.slots
  entry : ∀ p i, OptionRel EntryRepr (seenEntry st ws p i) (s.entry? p i)

/-- What the walk of the path `P` finds in `s`: its live references in their
order, their number, and whether one of them is marked. -/
structure AncestorsOf (s : State) (P : List EntryRef) (a : capabilities.reads.Ancestors) :
    Prop where
  live : a.live.val.map entryRefOf = pad16 (P.filter s.live)
  len : a.len.val = (P.filter s.live).length
  marked : a.marked = s.markedAncestor P

/-! ## Running -/

/-- `ws₀` is the buffer of the call. The call has staged the keys `staged`
and changed copies under the keys `changed` alone, and what it has reached,
`T` and `ws`, stands for `s`. -/
structure Run (t : objects.ObjectTable) (ws₀ : objects.WriteSet)
    (staged changed : List Krepi.Spec.Objects.Key) (T : capabilities.Tables)
    (ws : objects.WriteSet) (s : State) : Prop where
  repr : ∃ B, StateRepr T t ws B s
  keys : ∀ k, k ∈ keysOf ws ↔ k ∈ keysOf ws₀ ∨ k ∈ staged
  kept : Kept ws₀ ws changed

/-- The buffer `ws` has room for the keys `keys`: its own and those of `keys`
that it does not hold, each once, are at most 64. -/
def RoomFor (ws : objects.WriteSet) (keys : List Krepi.Spec.Objects.Key) : Prop :=
  (keysOf ws).length + ((keys.filter (· ∉ keysOf ws)).eraseDups).length ≤ 64

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
