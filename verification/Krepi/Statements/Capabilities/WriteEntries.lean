module

public import Krepi.Statements.Capabilities.Representation

/-!
# Capabilities: what the refinement statements of the write entries share

The nine write entries take the tables and the write-set buffer of the
executing CPU by `&mut` and the object table by `&`, and change only the
copies of the buffer and the changed counts of `Tables`. Each stages the keys
of its write set into the buffer after its checks, then changes the copies;
a call that is refused, or that has no key to change, stages one key, the
process slot of its table, with the copy as it is
(`docs/domains/objects-capabilities/capabilities/contract.md`,
Extractability). Their statements share:

- `itemKey`, the key of the buffer for each item of a write set of the
  specification, `stagedKeys`, the keys that a call stages, and `Room`, their
  premise that the buffer holds them;
- `Wrote`, their conclusion: the value and the state, or the error, of the
  specification, and what becomes of the buffer;
- `ReleaseCovers`, the premise of the three entries that release an object at
  its last capability, and `OwnersLive`, which `teardown_step` takes beside
  it.

The conclusion ends at the buffer and at the changed counts. The write-back
of the copies and of the counts, and their discard, are those of the
composing operation.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectTable WriteSet W)
open Krepi.Statements.Capabilities.Objects (keyOf)

namespace Krepi.Statements.Capabilities

/-! ## The keys of a write set -/

/-- The key under which the buffer holds an item of a write set of the
specification: an entry by the number that `Objects.keyOf` gives it, an object
slot, the counts of a pool and the record of the kernel domain under the keys
of the same names, and the quota record of a process under the key of its
process slot. The slot of a process and its record are two items of the
specification and one of the buffer. -/
def itemKey : Key → Krepi.Spec.Objects.Key
  | .entry p i => .other (2 ^ 64 + p * 2 ^ 32 + i)
  | .object q i => .slot q i
  | .counts q => .counts q
  | .record i => .slot .process i
  | .kernel => .kernel

/-- The keys that a successful call stages: those of its write set `keys`, and
the process slot `process` of its table alone when it changes none, as a
`revoke` of an unmarked capability without children, an `abort` of a
reservation that is gone and a `teardown_step` over empty slots. -/
def stagedKeys (process : Nat) : List Key → List Krepi.Spec.Objects.Key
  | [] => [.slot .process process]
  | keys => keys.map itemKey

/-- The keys that a buffer of the code holds. -/
def keysOf (ws : objects.WriteSet) : List Krepi.Spec.Objects.Key :=
  (itemsOf ws).map (keyOf ·.1)

/-- The buffer `B` has room for a call: its items and the keys that the call
stages and that it does not hold, each once, are at most $W$. The composer
keeps the parts of the other components within the items that the largest
write set of this one leaves (`Check and execute`). -/
def Room (B : WriteSet) (process : Nat) (keys : List Key) : Prop :=
  B.entries.length + ((stagedKeys process keys).filter (· ∉ B.keys)).eraseDups.length ≤ W

/-- The items of the write set `keys` whose keys a call that fails with `x`
has staged. A call that a check refuses has staged none of them, and stages
the process slot of its table alone, as one that changes nothing does; the
errors of the checks have names of their own, those of the objects component
among them (`Errors`). `CapabilityError.object` carries the errors of the
write phase: under the premises of the statements only the charge of an entry
that is filled fails there, once every key is staged. -/
def failedKeys (x : CapabilityError) (keys : List Key) : List Key :=
  match x with
  | .object _ => keys
  | _ => []

/-! ## The conclusion -/

/-- The buffer `ws'` holds the items of `ws` at their places, under their keys,
and with their copies, as values of the code, unless the key is one of
`changed`. -/
def Kept (ws ws' : objects.WriteSet) (changed : List Krepi.Spec.Objects.Key) : Prop :=
  ∀ (i : Nat) k c, (itemsOf ws)[i]? = some (k, c) →
    ∃ c', (itemsOf ws')[i]? = some (k, c') ∧ (keyOf k ∉ changed → c' = c)

/-- The conclusion of a call of a write entry on the tables `T` and the buffer
`ws`, which with the object table `t` stand for the state `s`: the call gives
`r` and leaves `T'` and `ws'`, where the specification gives `e` on `s` with
the write set `keys`; `process` is the process slot of the table of the call,
and `rel` relates the values.

- **Success.** Both succeed with related values, and what the call leaves
  stands for the state of the specification. The buffer keeps its items in
  their places, those outside the write set with their copies, and the keys
  added to it are exactly those that the call stages and that it did not
  hold, in no stated order.
- **Failure.** The error is that of the specification, the first of its
  order; the tables, the changed counts among them, are unchanged; and the
  buffer keeps every item as it was and still stands, with the tables, for
  the state `s`. Its keys are distinct, so each slot, entry, counts and
  record of the object table that the call added has the copy that it has
  there. A key beyond a pool, which names no item, reads as having no copy.
  The keys added are exactly those that a call with the write set
  `failedKeys` stages and that the buffer did not hold. -/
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

/-! ## The premises of a release -/

/-- The credit of a release to the kernel domain or to a live process never
fails: the ordinary usage of each for the endpoints and for the notifications
is at least the number of them that it owns. The deletion of the last
capability of such an object releases it and credits its owner after its first
write, so without this a call could fail after it has changed a copy. The
invariants of this component do not state it and no registered statement gives
it yet: the conservation of the objects component counts the ordinary and the
control usage together, and the creation of these objects is to charge the
ordinary one. -/
def ReleaseCovers (t : ObjectTable) : Prop :=
  ∀ q item, releasedItem? q.kind = some item →
    t.ownedIn q .kernel ≤ (t.kernel.get item).ordinary.toNat ∧
      ∀ r slot, t.resolve r .process = .ok slot →
        t.ownedIn q (.process r) ≤ (slot.record.get item).ordinary.toNat

/-- The owner of each allocated endpoint and notification is the kernel domain
or a live process, as `Kernel.OwnersLive` of the objects component states of
every object. A deletion whose release would credit a process that is not live
fails before its first write (`Check and execute`), so `close` and `abort`,
which make one deletion, change nothing then and do not take this;
`teardown_step` could fail so after an earlier deletion of its batch. -/
def OwnersLive (t : ObjectTable) : Prop :=
  ∀ q item, releasedItem? q.kind = some item → ∀ r, .process r ∈ t.ownersIn q →
    ∃ slot, t.resolve r .process = .ok slot

end Krepi.Statements.Capabilities
