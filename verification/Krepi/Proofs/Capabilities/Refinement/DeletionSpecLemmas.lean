module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Capabilities.RemoveLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: the deletions of a call

What the refinement proofs of `close`, `commit`, `abort`, `revoke` and
`teardown_step` share on the side of the specification, without a generated
definition:

- `Removable`, what the deletion of an entry takes, and `Deletes`, a
  sequence of deletions with the nearest live ancestor of each;
- `planStep` and `planClose`, the deletions that a step of a revocation and
  a step of a teardown choose on the state before the call, as the code
  does. The specification chooses each on the state that the one before it
  left; `Deletes` is where the two meet.
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef ObjectTable Item Pool)
open Krepi.Proofs.Capabilities.RemoveLemmas (At)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The premises of a deletion -/

/-- The kernel domain and each live process count at least as many endpoints
and notifications in their ordinary usage as they own. -/
def CreditCovers (t : ObjectTable) : Prop :=
  ∀ (q : Pool) (item : Item), releasedItem? q.kind = some item →
    t.ownedIn q .kernel ≤ (t.kernel.get item).ordinary.toNat ∧
      ∀ r slot, t.resolve r .process = .ok slot →
        t.ownedIn q (.process r) ≤ (slot.record.get item).ordinary.toNat

/-- Each process that owns an endpoint or a notification is live. -/
def OwnersKnown (t : ObjectTable) : Prop :=
  ∀ (q : Pool) (item : Item), releasedItem? q.kind = some item → ∀ r, .process r ∈ t.ownersIn q →
    ∃ slot, t.resolve r .process = .ok slot

/-- What the deletion of the filled entry `e` of slot `i` of table `p` takes: a
well-formed state whose links match and whose usage of capability slots covers
its filled entries, a well-formed object table and, unless the deletion
releases nothing, a usage of each owner that covers what it owns. -/
structure Removable (s : State) (p i : Nat) (e : Entry) : Prop extends At s p i e where
  links : s.LinksMatch
  usage : s.UsageCovers
  table : s.objects.WellFormed
  covers : CreditCovers s.objects ∨ s.releaseKeys e = []

/-- The deletions `ds`, each an entry with its nearest live ancestor, or none
for no deletion, lead one after the other from `s` to `u` and write the items
`ks`. -/
inductive Deletes : State → List (EntryRef × EntryRef) → State → List Key → Prop
  | nil (s : State) : Deletes s [] s []
  | skip {s u : State} {r a : EntryRef} {ds : List (EntryRef × EntryRef)} {ks : List Key} :
      r.isNone = true → Deletes s ds u ks → Deletes s ((r, a) :: ds) u ks
  | delete {s t u : State} {r a : EntryRef} {e : Entry} {ds : List (EntryRef × EntryRef)}
      {ks : List Key} :
      s.live r = true → s.deref? r = some e → Removable s r.process.toNat r.slot.toNat e →
      a = s.nearest e.path → s.remove r.process.toNat r.slot.toNat = .ok t →
      Deletes t ds u ks →
      Deletes s ((r, a) :: ds) u (s.removeKeys r.process.toNat r.slot.toNat ++ ks)

/-! ## The plan of a step of a revocation -/

/-- The first child of the entry that `r` names, when it is live. -/
def firstLive (s : State) (r : EntryRef) : EntryRef :=
  if r.isNone then .none else s.liveOr (s.entryOf r).firstChild

/-- The next sibling of the entry that `r` names, when it is live. -/
def nextLive (s : State) (r : EntryRef) : EntryRef :=
  if r.isNone then .none else s.liveOr (s.entryOf r).next

/-- The entry that the live first children lead to from `r` in at most `n`
steps. -/
def lowestFrom (s : State) (r : EntryRef) : Nat → EntryRef
  | 0 => r
  | n + 1 => if (firstLive s r).isNone then r else lowestFrom s (firstLive s r) n

/-- Where the search for the next leaf starts, and whether that entry has
lost its last child. -/
structure Descending where
  start : EntryRef
  childless : Bool

/-- The next leaf. -/
def planLeaf (s : State) (d : Descending) : EntryRef :=
  if d.childless then d.start else lowestFrom s d.start MAX_DEPTH

/-- Where the search goes on after the deletion of `r` with the ancestor `a`:
at the next sibling, else at the ancestor, which then has no child, and
nowhere when that is the target. -/
def planAfter (s : State) (target r a : EntryRef) : Descending :=
  if (nextLive s r).isNone then ⟨if a = target then .none else a, true⟩ else ⟨nextLive s r, false⟩

/-- The deletions of `n` rounds from `d`, none once the search has ended, and
where it stands after them. -/
def planStep (s : State) (target : EntryRef) :
    Nat → Descending → List (EntryRef × EntryRef) × Descending
  | 0, d => ([], d)
  | n + 1, d =>
    if d.start.isNone then ((.none, .none) :: (planStep s target n d).1, (planStep s target n d).2)
    else
      let r := planLeaf s d
      let a := s.nearest (s.entryOf r).path
      ((r, a) :: (planStep s target n (planAfter s target r a)).1,
        (planStep s target n (planAfter s target r a)).2)

/-! ## The plan of a step of a teardown -/

/-- The first live reference of `path` that is not in `gone`. -/
def leftOf (s : State) (path gone : List EntryRef) : EntryRef :=
  ((path.filter s.live).find? (· ∉ gone)).getD .none

/-- The deletions of the `n` slots from `i` of the table of `process`: each
filled entry with its first live ancestor that none before it, nor `gone`,
names, and none for an entry that is not filled. -/
def planClose (s : State) (process : ObjectRef) : Nat → Nat → List EntryRef →
    List (EntryRef × EntryRef)
  | _, 0, _ => []
  | i, n + 1, gone =>
    let e := s.view process i
    if e.filled then
      let r := refAt process i e.generation
      (r, leftOf s e.path gone) :: planClose s process (i + 1) n (r :: gone)
    else (.none, .none) :: planClose s process (i + 1) n gone

end Krepi.Proofs.Capabilities.Refinement
