module

public import Krepi.Proofs.Capabilities.Refinement.WordsLemmas
public import Krepi.Proofs.Capabilities.Refinement.ReleaseLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: the state while a call of an entry runs

The definitions that the refinement proofs of the entries share:

- `Reads` and `TableReads`, that the storage of the object table, with the
  copies of a buffer over it or alone, holds the entries of a state, and
  `AncestorsOf`, what the walk of a path finds;
- `Run`, that the tables and the buffer which a call has reached stand for a
  state, with the keys that it has staged and the copies that it has changed;
- `RoomFor`, that a buffer has room for the keys which a call stages.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Capabilities

namespace Krepi.Proofs.Capabilities.Refinement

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

end Krepi.Proofs.Capabilities.Refinement
