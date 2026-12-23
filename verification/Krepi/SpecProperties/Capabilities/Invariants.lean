module

public import Krepi.Spec.Capabilities.Composed

/-!
# Capabilities: invariants

The invariants of the state of the `capabilities` component and the
statements that `Tables::new`, the write entries and the transitions of the
composed layer establish and preserve them
(`docs/domains/objects-capabilities/capabilities/contract.md`). The state is
the object table of the objects component, the capability table of each
process slot and the count of capabilities of each object slot; the state of
the composed layer adds the state of the composed layer of the objects
component.

The invariants are of two kinds:

- **Structural**, the shape of the values that the entries write: a
  well-formed state (`State.WellFormed`), with at most $2^{16}$ slots in a
  table, one table of `capability_slots` entries for each process slot, one
  count for each object slot and every entry shaped (`Entry.shaped`); and a
  well-formed state of the composed layer (`Composed.WellFormed`), with one
  abstract count for each process slot.
- **Functional**, what the state means: the epoch and the generation of each
  entry against its process slot (`State.EpochsMatch`); the references to
  objects against the slots of the pools of their kinds
  (`State.ObjectsFresh`); the references that
  the filled entries hold against the entries that they name
  (`State.RefsFresh`); the derivation links, matching in both directions in
  chains of siblings that end at both sides (`State.LinksMatch`), with the
  children of every capability listed by them (`State.ChildrenListed`); the
  paths, matching those of their live ancestors (`State.PathsMatch`);
  attenuation, kind, object, rights and badge against the nearest live
  ancestor (`State.Attenuated`); the counts, equal to the filled entries
  other than replies whose object is live (`State.Counted`); the ordinary
  usage of capability slots of each process, at least its filled entries
  (`State.UsageCovers`); the marks of revocation, only on usable entries
  that are not the source of a move
  (`State.MarksShaped`); the moves, each source with its reservation
  (`State.MovesMatch`); and, on the composed layer, the abstract count of
  capability slots of each process, at least its filled entries
  (`Composed.HeldCovers`).

Every invariant quantifies over lists, the entries of the tables, the pools
and their slots, so it is decidable in the specification: the definitions
are reducible, so that `decide` finds the instances of their quantifiers. The
statements are propositions that theorems below `Krepi.Proofs.Capabilities`
prove, in five groups: the establishment of the invariants by `Tables::new`
and the state after it, one statement for each invariant; for each write
entry, one lemma that it keeps the state well-formed and one statement for
each functional invariant that it keeps it on a well-formed state where all
of them hold, with the premise that the processes that it names are live,
which the composing operation checks; the two measures of termination of a
revocation and of a teardown; the establishment of the invariants of the
composed layer and their preservation by each of its transitions; and, on
every reachable state, the invariants and the alignment of each transaction
with the steps of the composed layer of the objects component, with no
premise but reachability. A refused call gives an error and no state, so it
needs no statement. The definitions extend the namespace of the
specification, so that they read as fields of its values.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Capacities Storage Kernel)

/-! ## Entries and references -/

/-- An entry with its process slot and slot number. -/
structure Cell where
  process : Nat
  slot : Nat
  entry : Entry
  deriving DecidableEq, Repr, Inhabited

/-- The reference of the entry of a cell, at its epoch and generation. -/
def Cell.ref (c : Cell) : EntryRef := c.entry.ref c.process c.slot

/-- The entries of every table with their process slots and slot numbers. -/
def State.cells (s : State) : List Cell :=
  s.tables.zipIdx.flatMap fun (t, p) => t.zipIdx.map fun (e, i) => ⟨p, i, e⟩

/-- The cells of the filled entries. -/
def State.filledCells (s : State) : List Cell := s.cells.filter (·.entry.filled)

/-- The entry that a reference names, whatever its generations; the default
entry where the tables hold none. -/
def State.entryOf (s : State) (q : EntryRef) : Entry := (s.deref? q).getD default

/-- Whether a reference is none or live. -/
def State.liveOrNone (s : State) (q : EntryRef) : Bool := q.isNone || s.live q

/-- The references that an entry holds: its `moving`, its four links and its
path. -/
def Entry.refs (e : Entry) : List EntryRef :=
  e.moving :: e.previous :: e.next :: e.firstChild :: e.lastChild :: e.path

/-! ## Structural invariants -/

/-- Whether an entry has its shape: a generation from 1 to $2^{48} - 1$, the
largest when it is retired; an entry that is not filled keeps only its
state, generation and epoch; a filled one has rights that are not 0 and that
its kind defines, a path of at most `MAX_DEPTH` references, and a badge of 0
unless it names an endpoint or is a reply, whose badge field holds its
record. -/
def Entry.shaped (e : Entry) : Bool :=
  1 ≤ e.generation.toNat && e.generation.toNat ≤ TABLE_GENERATION_MAX &&
    (e.state != .retired || e.generation.toNat == TABLE_GENERATION_MAX) &&
    if e.filled then
      e.rights.toNat != 0 && Rights.holds (kindRights e.kind) e.rights.toNat &&
        decide (e.path.length ≤ MAX_DEPTH) &&
        (e.badge == 0 || e.kind == .endpoint || e.kind == .reply)
    else e == .cleared e.state e.generation e.epoch

/-- **Structural invariant of the state.** At most $2^{16}$ slots in a table,
so that the slot numbers of entry references and handles name them all; one
table for each slot of the process pool, of `capability_slots` entries; one
count for each slot of each pool; and every entry shaped. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.slots ≤ HANDLE_SLOTS ∧ s.tables.length = s.objects.capacity .process ∧
    (∀ t ∈ s.tables, t.length = s.slots) ∧
    (∀ q ∈ Pool.all, (s.counts.get q).length = s.objects.capacity q) ∧
    ∀ c ∈ s.cells, c.entry.shaped = true

/-! ## Functional invariants -/

/-- Whether the epoch of the entry of a cell agrees with its process slot:
at most its generation, and below it when the slot is free, so that no
process that occupies the slot later has the epoch of an entry; and for a
filled entry, the generation of the process that occupies the slot. -/
def State.epochOk (s : State) (c : Cell) : Bool :=
  match s.objects.slot? .process c.process with
  | some sl =>
    (c.entry.epoch.toNat < sl.generation.toNat ||
        (c.entry.epoch == sl.generation && !sl.isFree)) &&
      (!c.entry.filled || sl.liveAt c.entry.epoch)
  | none => false

/-- **Epochs** (`Handles`, Generations). Every entry belongs to its process
slot as `epochOk` states: a filled entry to the process that occupies the
slot, so that a capability never outlives the process of its table. -/
abbrev State.EpochsMatch (s : State) : Prop := ∀ c ∈ s.cells, s.epochOk c = true

/-- Whether the reference to the object of a filled entry is fresh: it names
a slot of the pool of the kind of its object, at a generation at most that
of the slot, and below it when the slot is free, so that an object that the
slot holds later is not named by it. -/
def State.objectFresh (s : State) (e : Entry) : Bool :=
  match (objectKind e.kind).pool? with
  | none => false
  | some q =>
    s.objects.numberNat q == e.object.pool.toNat &&
      match s.objects.slot? q e.object.slot.toNat with
      | some sl =>
        e.object.generation.toNat < sl.generation.toNat ||
          (e.object.generation == sl.generation && !sl.isFree)
      | none => false

/-- **References to objects** (`Terms`, Entry; the objects contract's
generations). Every filled entry names a slot of the pool of the kind of its
object, freshly. -/
abbrev State.ObjectsFresh (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.objectFresh c.entry = true

/-- Whether a reference is fresh: none, or it names an entry of the tables
whose epoch and generation are not below its own, and not equal to them for
an empty entry; so a reference names the entry at its generations or an
earlier one, and no entry filled later. -/
def State.fresh (s : State) (q : EntryRef) : Bool :=
  q.isNone || (s.deref? q).any fun e =>
    q.epoch.toNat < e.epoch.toNat ||
      (q.epoch == e.epoch &&
        (q.generation.toNat < e.generation.toNat ||
          (q.generation == e.generation && e.state != .empty)))

/-- **Fresh references** (`Terms`, Entry reference). Every reference that a
filled entry holds is fresh, so the filling of an empty slot makes no
reference that an entry holds live. -/
abbrev State.RefsFresh (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → ∀ q ∈ c.entry.refs, s.fresh q = true

/-- The siblings from `q` on, each the next of the one before, while they are
live, at most `n` of them. -/
def State.chainFrom (s : State) (q : EntryRef) : Nat → List EntryRef
  | 0 => []
  | n + 1 => if s.live q then q :: s.chainFrom (s.entryOf q).next n else []

/-- Whether the links of the filled entry of a cell match (`Derivation
links`): each is none or live; its previous sibling has it as its next, and
its next sibling it as its previous, with the same nearest live ancestor;
its first and last children are both none or both not, the first without a
previous sibling, the last without a next, and both with it as their nearest
live ancestor; without a previous or a next sibling it is the first or the
last child of its nearest live ancestor, if it has one; and the siblings
after it, as many as the filled entries, do not come back to it, so that its
chain has two ends, also when no entry is its ancestor (`Derivation links`,
Sibling chains). -/
def State.linkOk (s : State) (c : Cell) : Bool :=
  let e := c.entry
  let r := c.ref
  let a := s.nearest e.path
  [e.previous, e.next, e.firstChild, e.lastChild].all s.liveOrNone &&
    (!s.live e.previous || (s.entryOf e.previous).next == r) &&
    (!s.live e.next ||
      ((s.entryOf e.next).previous == r && s.nearest (s.entryOf e.next).path == a)) &&
    e.firstChild.isNone == e.lastChild.isNone &&
    (!s.live e.firstChild ||
      ((s.entryOf e.firstChild).previous.isNone &&
        s.nearest (s.entryOf e.firstChild).path == r)) &&
    (!s.live e.lastChild ||
      ((s.entryOf e.lastChild).next.isNone && s.nearest (s.entryOf e.lastChild).path == r)) &&
    (!e.previous.isNone || a.isNone || (s.entryOf a).firstChild == r) &&
    (!e.next.isNone || a.isNone || (s.entryOf a).lastChild == r) &&
    !(s.chainFrom e.next s.filledCount).contains r

/-- **Derivation links** (`Derivation links`). The links of every filled
entry match in both directions, and every chain of siblings ends at both
sides. -/
abbrev State.LinksMatch (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.linkOk c = true

/-- The children of the entry of `r` by its links: the siblings from its first
child on, at most as many as the filled entries. -/
def State.children (s : State) (r : EntryRef) : List EntryRef :=
  s.chainFrom (s.entryOf r).firstChild s.filledCount

/-- The references of the filled entries whose nearest live ancestor is `r`. -/
def State.childrenOf (s : State) (r : EntryRef) : List EntryRef :=
  (s.filledCells.filter fun d => s.nearest d.entry.path == r).map (·.ref)

/-- Whether the links of the filled entry of a cell list its children: the
siblings from its first child end at its last child before they repeat, and
are the filled entries whose nearest live ancestor it is. -/
def State.childrenOk (s : State) (c : Cell) : Bool :=
  let ch := s.children c.ref
  let all := s.childrenOf c.ref
  ch.length == all.length && ch.all all.contains &&
    ch.getLast?.getD .none == (s.entryOf c.ref).lastChild

/-- **Children** (`Derivation links`; `Revocation`, Order and steps). The links
of every filled entry list its children, so a walk by first children and
next siblings reaches every descendant once. -/
abbrev State.ChildrenListed (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.childrenOk c = true

/-- Whether the path of an entry matches those of its live ancestors: after
each live reference of the path, its live references are those of the path
of the entry that it names (`Derivation links`, Path). -/
def State.pathOk (s : State) (e : Entry) : Bool :=
  e.path.zipIdx.all fun (q, k) =>
    !s.live q || (e.path.drop (k + 1)).filter s.live == (s.entryOf q).path.filter s.live

/-- **Paths** (`Derivation links`, Path; `Derivation and badges`, Depth). The
path of every filled entry matches those of its live ancestors. -/
abbrev State.PathsMatch (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.pathOk c.entry = true

/-- Whether an entry is within its nearest live ancestor, if it has one: the
same kind and object, no right that the ancestor lacks, and the badge of the
ancestor unless that is 0 (`Derivation and badges`). -/
def State.attenuated (s : State) (e : Entry) : Bool :=
  let a := s.nearest e.path
  a.isNone ||
    let p := s.entryOf a
    p.kind == e.kind && p.object == e.object && Rights.holds p.rights.toNat e.rights.toNat &&
      (p.badge == 0 || p.badge == e.badge)

/-- **Attenuation** (`Derivation and badges`). Every filled entry is within
its nearest live ancestor, so no capability has a right that a live ancestor
lacks. -/
abbrev State.Attenuated (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.attenuated c.entry = true

/-- Whether an entry counts for slot `i` of pool `q`: filled, not a reply, of
the kind of the pool, and naming the slot at its current generation. -/
def State.countsFor (s : State) (q : Pool) (i : Nat) (e : Entry) : Bool :=
  e.filled && e.kind != .reply && e.kind.pool? == some q && e.object.slot.toNat == i &&
    match s.objects.resolve e.object e.kind with
    | .ok _ => true
    | .error _ => false

/-- The entries that count for slot `i` of pool `q`. -/
def State.holders (s : State) (q : Pool) (i : Nat) : Nat :=
  (s.cells.filter fun c => s.countsFor q i c.entry).length

/-- **Counts** (`Capability counts`). The count of every slot of every pool is
the number of entries that count for it, so 0 for a slot that holds no
object. -/
abbrev State.Counted (s : State) : Prop :=
  ∀ q ∈ Pool.all, ∀ i < s.objects.capacity q, s.countAt q i = s.holders q i

/-- The filled entries of table `p` against the usage of capability slots of
the record of its process slot in the ordinary class, the class of the charge
of an entry and of its credit: at most that usage, and none where the pool
has no slot. -/
def State.usageOk (s : State) (p : Nat) : Bool :=
  match s.objects.slot? .process p with
  | some sl => decide (s.filledIn p ≤ (sl.record.get .capabilitySlots).ordinary.toNat)
  | none => s.filledIn p == 0

/-- **Usage of capability slots** (`Capability counts`, the charge). The
ordinary usage of capability slots of the record of each process slot is at
least the filled entries of its table: each filled entry was charged in the
ordinary class, and the boot of the root and the creations charge the first
capabilities there as well; so the credit of a deletion does not fail. -/
abbrev State.UsageCovers (s : State) : Prop := ∀ p < s.tables.length, s.usageOk p = true

/-- **Marks** (`Derivation links`, `revocation`; `Revocation`). An entry is
marked only while it is usable and not the source of a move. -/
abbrev State.MarksShaped (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.revocation = .removing →
    c.entry.state = .usable ∧ c.entry.moving.isNone = true

/-- Whether the moves of the filled entry of a cell match (`Transfer`): its
`moving`, when not none, names a reservation of a move at both of its
generations whose path starts with the entry, which is usable; and a
reservation of a move whose source is live is the `moving` of that source. -/
def State.moveOk (s : State) (c : Cell) : Bool :=
  let e := c.entry
  let src := e.path.headD .none
  (e.moving.isNone ||
      (e.state == .usable && s.reservedAt e.moving &&
        (s.entryOf e.moving).state == .reservedMove &&
        (s.entryOf e.moving).path.head? == some c.ref)) &&
    (e.state != .reservedMove || !s.live src || (s.entryOf src).moving == c.ref)

/-- **Moves** (`Transfer`). The moves of every filled entry match. -/
abbrev State.MovesMatch (s : State) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → s.moveOk c = true

/-- The functional invariants of the state together: the hypothesis of their
preservation by the entries. -/
abbrev State.Holds (s : State) : Prop :=
  s.EpochsMatch ∧ s.ObjectsFresh ∧ s.RefsFresh ∧ s.LinksMatch ∧ s.ChildrenListed ∧
    s.PathsMatch ∧ s.Attenuated ∧ s.Counted ∧ s.UsageCovers ∧ s.MarksShaped ∧ s.MovesMatch

/-! ## Measures of termination -/

/-- The entries marked for revocation. -/
def State.markedCount (s : State) : Nat :=
  (s.cells.filter (·.entry.revocation == .removing)).length

/-- The measure of the steps of a teardown at one progress: twice the filled
entries and the marked ones. -/
def State.revocationMeasure (s : State) : Nat := 2 * s.filledCount + s.markedCount

/-- The measure of the calls of `revoke` of `h` by `caller`: twice the filled
entries, and one more while the target is not marked. -/
def State.revokeMeasure (s : State) (caller : ObjectRef) (h : UInt64) : Nat :=
  2 * s.filledCount + if (s.view caller (Handle.slot h)).revocation == .clear then 1 else 0

/-! ## The write entries -/

/-- The nine write entries. -/
inductive WriteEntry where
  | install
  | derive
  | copy
  | close
  | revoke
  | reserve
  | commit
  | abort
  | teardownStep
  deriving DecidableEq, Repr

/-- Whether the process `p` is live, as the composing operation checks the
processes that an entry names. -/
def State.alive (s : State) (p : ObjectRef) : Prop := ∃ sl, s.objects.resolve p .process = .ok sl

/-- A successful call of a write entry from `s` to `s'`, with any arguments,
the processes that it names live. -/
def State.Step : WriteEntry → State → State → Prop
  | .install, s, s' => ∃ p sl k r rt rc h, s.alive p ∧ s.install p sl k r rt rc = .ok (s', h)
  | .derive, s, s' => ∃ a src rt sl b h, s.alive a ∧ s.derive a src rt sl b = .ok (s', h)
  | .copy, s, s' => ∃ a src sl h, s.alive a ∧ s.copy a src sl = .ok (s', h)
  | .close, s, s' => ∃ a h, s.alive a ∧ s.close a h = .ok s'
  | .revoke, s, s' => ∃ a h v, s.alive a ∧ s.revoke a h = .ok (s', v)
  | .reserve, s, s' =>
    ∃ a src rt m b sl r, s.alive a ∧ s.alive b ∧ s.reserve a src rt m b sl = .ok (s', r)
  | .commit, s, s' => ∃ r h, s.commit r = .ok (s', h)
  | .abort, s, s' => ∃ r v, s.abort r = .ok (s', v)
  | .teardownStep, s, s' => ∃ p n v, s.alive p ∧ s.teardownStep p n = .ok (s', v)

/-! ## The composed layer -/

/-- **Structural invariant of the composed layer.** A well-formed state and
one abstract count for each slot of the process pool. -/
abbrev Composed.WellFormed (c : Composed) : Prop :=
  c.state.WellFormed ∧ c.kernel.held.length = c.kernel.table.capacity .process

/-- **Abstract counts of capability slots** (`Krepi.Spec.Capabilities.Composed`).
The abstract count of capability slots of each process slot is at least the
filled entries of its table. -/
abbrev Composed.HeldCovers (c : Composed) : Prop :=
  ∀ p < c.tables.length, c.state.filledIn p ≤ (c.kernel.heldAt p).capabilitySlots

/-- The functional invariants of the composed layer together: those of its
state and the abstract counts. -/
abbrev Composed.Holds (c : Composed) : Prop := c.state.Holds ∧ c.HeldCovers

/-- The fifteen transitions of the composed layer: the transactions of the
nine write entries and the six steps of the composed layer of the objects
component that it admits. -/
inductive Transition where
  | install
  | derive
  | copy
  | close
  | revoke
  | reserve
  | commit
  | abort
  | teardownStep
  | bootRoot
  | create
  | spawn
  | releaseObject
  | reap
  | count
  deriving DecidableEq, Repr

/-- The transition of an action. -/
def Action.transition : Action → Transition
  | .kernel (.bootRoot ..) => .bootRoot
  | .kernel (.create ..) => .create
  | .kernel (.spawn ..) => .spawn
  | .kernel (.releaseObject ..) => .releaseObject
  | .kernel (.reap ..) => .reap
  | .kernel (.count ..) => .count
  | .install .. => .install
  | .derive .. => .derive
  | .copy .. => .copy
  | .close .. => .close
  | .revoke .. => .revoke
  | .reserve .. => .reserve
  | .commit .. => .commit
  | .abort .. => .abort
  | .teardownStep .. => .teardownStep

/-- A successful transition `tr` from `c` to `c'`, with any arguments. -/
def Composed.StepBy (tr : Transition) (c c' : Composed) : Prop :=
  ∃ a, a.transition = tr ∧ c.apply a = some (.ok c')

end Krepi.Spec.Capabilities

namespace Krepi.SpecProperties.Capabilities

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities Storage)

/-! ## Establishment

`Tables::new` and the state after `ObjectTable::new` and `Tables::new`, with
every entry empty at generation 1 with the epoch 0 and every count 0,
establish the invariants of the state, for every table: the structural one
in two lemmas, and each functional invariant in a statement of its own. -/

/-- `Tables::new` gives one table for each slot of the process pool, of
`capability_slots` entries, each empty at generation 1 with the epoch 0.
Feature: `krepi.kernel.capabilities`. -/
def NewWellFormed : Prop :=
  ∀ (caps : Capacities) (n : Nat) (tables : List (List Entry)),
    Tables.new caps n = .ok tables → tables.length = caps.capacity .process ∧
      ∀ t ∈ tables, t.length = caps.record.capabilitySlots.toNat ∧ ∀ e ∈ t, e = Entry.fresh

/-- The state after `ObjectTable::new` and `Tables::new` is well-formed.
Feature: `krepi.kernel.capabilities`. -/
def InitWellFormed : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).WellFormed

/-- After `ObjectTable::new` and `Tables::new` every entry has the epoch 0,
below the generation of every process slot.
Feature: `krepi.kernel.capabilities`. -/
def InitEpochsMatch : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).EpochsMatch

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none
names an object.
Feature: `krepi.kernel.capabilities`. -/
def InitObjectsFresh : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).ObjectsFresh

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none
holds a reference.
Feature: `krepi.kernel.capabilities`. -/
def InitRefsFresh : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).RefsFresh

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none has
a link.
Feature: `krepi.kernel.capabilities`. -/
def InitLinksMatch : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).LinksMatch

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none has
a child.
Feature: `krepi.kernel.capabilities`. -/
def InitChildrenListed : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).ChildrenListed

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none has
a path.
Feature: `krepi.kernel.capabilities`. -/
def InitPathsMatch : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).PathsMatch

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none has
an ancestor.
Feature: `krepi.kernel.capabilities`. -/
def InitAttenuated : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).Attenuated

/-- After `ObjectTable::new` and `Tables::new` every count is 0 and no entry
counts.
Feature: `krepi.kernel.capabilities`. -/
def InitCounted : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).Counted

/-- After `ObjectTable::new` and `Tables::new` no table holds a filled entry.
Feature: `krepi.kernel.capabilities`.
-/
def InitUsageCovers : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).UsageCovers

/-- After `ObjectTable::new` and `Tables::new` no entry is marked.
Feature: `krepi.kernel.capabilities`. -/
def InitMarksShaped : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).MarksShaped

/-- After `ObjectTable::new` and `Tables::new` no entry is filled, so none is
moving.
Feature: `krepi.kernel.capabilities`. -/
def InitMovesMatch : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables → (State.init t tables).MovesMatch


/-! ## The write entries

For each write entry, one lemma that it keeps the state well-formed, and
one statement for each functional invariant that it keeps it, on a
well-formed state where all of them hold, from a call whose processes are
live. -/

/-- `install` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def InstallWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .install s s' → s'.WellFormed

/-- `install` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def InstallEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.EpochsMatch

/-- `install` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def InstallObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.ObjectsFresh

/-- `install` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def InstallRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.RefsFresh

/-- `install` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def InstallLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.LinksMatch

/-- `install` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def InstallChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.ChildrenListed

/-- `install` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def InstallPathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.PathsMatch

/-- `install` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def InstallAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.Attenuated

/-- `install` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def InstallCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.Counted

/-- `install` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def InstallUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.UsageCovers

/-- `install` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def InstallMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.MarksShaped

/-- `install` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def InstallMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .install s s' → s'.MovesMatch

/-- `derive` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def DeriveWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .derive s s' → s'.WellFormed

/-- `derive` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def DeriveEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.EpochsMatch

/-- `derive` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def DeriveObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.ObjectsFresh

/-- `derive` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def DeriveRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.RefsFresh

/-- `derive` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def DeriveLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.LinksMatch

/-- `derive` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def DeriveChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.ChildrenListed

/-- `derive` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def DerivePathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.PathsMatch

/-- `derive` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def DeriveAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.Attenuated

/-- `derive` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def DeriveCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.Counted

/-- `derive` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def DeriveUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.UsageCovers

/-- `derive` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def DeriveMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.MarksShaped

/-- `derive` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def DeriveMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .derive s s' → s'.MovesMatch

/-- `copy` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def CopyWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .copy s s' → s'.WellFormed

/-- `copy` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def CopyEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.EpochsMatch

/-- `copy` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def CopyObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.ObjectsFresh

/-- `copy` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def CopyRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.RefsFresh

/-- `copy` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def CopyLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.LinksMatch

/-- `copy` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def CopyChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.ChildrenListed

/-- `copy` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def CopyPathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.PathsMatch

/-- `copy` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def CopyAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.Attenuated

/-- `copy` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def CopyCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.Counted

/-- `copy` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def CopyUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.UsageCovers

/-- `copy` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def CopyMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.MarksShaped

/-- `copy` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def CopyMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .copy s s' → s'.MovesMatch

/-- `close` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def CloseWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .close s s' → s'.WellFormed

/-- `close` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def CloseEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.EpochsMatch

/-- `close` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def CloseObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.ObjectsFresh

/-- `close` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def CloseRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.RefsFresh

/-- `close` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def CloseLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.LinksMatch

/-- `close` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def CloseChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.ChildrenListed

/-- `close` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def ClosePathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.PathsMatch

/-- `close` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def CloseAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.Attenuated

/-- `close` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def CloseCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.Counted

/-- `close` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def CloseUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.UsageCovers

/-- `close` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def CloseMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.MarksShaped

/-- `close` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def CloseMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .close s s' → s'.MovesMatch

/-- A call of `revoke` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def RevokeWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .revoke s s' → s'.WellFormed

/-- A call of `revoke` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def RevokeEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.EpochsMatch

/-- A call of `revoke` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def RevokeObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.ObjectsFresh

/-- A call of `revoke` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def RevokeRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.RefsFresh

/-- A call of `revoke` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def RevokeLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.LinksMatch

/-- A call of `revoke` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def RevokeChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.ChildrenListed

/-- A call of `revoke` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def RevokePathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.PathsMatch

/-- A call of `revoke` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def RevokeAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.Attenuated

/-- A call of `revoke` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def RevokeCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.Counted

/-- A call of `revoke` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def RevokeUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.UsageCovers

/-- A call of `revoke` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def RevokeMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.MarksShaped

/-- A call of `revoke` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def RevokeMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .revoke s s' → s'.MovesMatch

/-- `reserve` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def ReserveWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .reserve s s' → s'.WellFormed

/-- `reserve` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def ReserveEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.EpochsMatch

/-- `reserve` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def ReserveObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.ObjectsFresh

/-- `reserve` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def ReserveRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.RefsFresh

/-- `reserve` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def ReserveLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.LinksMatch

/-- `reserve` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def ReserveChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.ChildrenListed

/-- `reserve` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def ReservePathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.PathsMatch

/-- `reserve` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def ReserveAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.Attenuated

/-- `reserve` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def ReserveCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.Counted

/-- `reserve` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def ReserveUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.UsageCovers

/-- `reserve` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def ReserveMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.MarksShaped

/-- `reserve` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def ReserveMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reserve s s' → s'.MovesMatch

/-- `commit` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def CommitWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .commit s s' → s'.WellFormed

/-- `commit` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def CommitEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.EpochsMatch

/-- `commit` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def CommitObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.ObjectsFresh

/-- `commit` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def CommitRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.RefsFresh

/-- `commit` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def CommitLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.LinksMatch

/-- `commit` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def CommitChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.ChildrenListed

/-- `commit` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def CommitPathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.PathsMatch

/-- `commit` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def CommitAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.Attenuated

/-- `commit` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def CommitCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.Counted

/-- `commit` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def CommitUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.UsageCovers

/-- `commit` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def CommitMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.MarksShaped

/-- `commit` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def CommitMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .commit s s' → s'.MovesMatch

/-- `abort` keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def AbortWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .abort s s' → s'.WellFormed

/-- `abort` keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def AbortEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.EpochsMatch

/-- `abort` keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def AbortObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.ObjectsFresh

/-- `abort` keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def AbortRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.RefsFresh

/-- `abort` keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def AbortLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.LinksMatch

/-- `abort` keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def AbortChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.ChildrenListed

/-- `abort` keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def AbortPathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.PathsMatch

/-- `abort` keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def AbortAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.Attenuated

/-- `abort` keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def AbortCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.Counted

/-- `abort` keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def AbortUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.UsageCovers

/-- `abort` keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def AbortMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.MarksShaped

/-- `abort` keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def AbortMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .abort s s' → s'.MovesMatch

/-- A step of a teardown keeps the state well-formed.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → State.Step .teardownStep s s' → s'.WellFormed

/-- A step of a teardown keeps the epochs of the entries matching their process slots.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepEpochsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.EpochsMatch

/-- A step of a teardown keeps the references to objects fresh.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepObjectsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.ObjectsFresh

/-- A step of a teardown keeps the references that the filled entries hold fresh.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepRefsFresh : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.RefsFresh

/-- A step of a teardown keeps the derivation links matching.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepLinksMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.LinksMatch

/-- A step of a teardown keeps the children of every capability listed by their links.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepChildrenListed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.ChildrenListed

/-- A step of a teardown keeps the paths matching those of the ancestors.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepPathsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.PathsMatch

/-- A step of a teardown keeps every capability within its nearest live ancestor.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepAttenuated : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.Attenuated

/-- A step of a teardown keeps the counts equal to the entries that count.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepCounted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.Counted

/-- A step of a teardown keeps the usage of capability slots covering the filled entries.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepUsageCovers : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.UsageCovers

/-- A step of a teardown keeps the marks of revocation on usable entries without a move.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepMarksShaped : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.MarksShaped

/-- A step of a teardown keeps the moves matching their reservations.
Feature: `krepi.kernel.capabilities`. -/
def TeardownStepMovesMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .teardownStep s s' → s'.MovesMatch


/-! ## Termination (`Revocation`, Continuation and progress; `Teardown of a table`)

The calls of a revocation and the steps of a teardown end: each call of
`revoke` that ends with `Again` lowers a measure of the state, and each step
of a teardown either advances its progress within the table or, while it
completes a revocation pending in its batch, lowers another. Neither needs
that no other call runs between them. -/

/-- **Termination of a revocation.** A call of `revoke` that ends with
`Again` lowers twice the filled entries and the mark of the target: the
pending transition marks the target, and a step that does not complete
removes `REVOKE_BATCH` capabilities and leaves the target.
Feature: `krepi.kernel.capabilities`. -/
def RevokeTerminates : Prop :=
  ∀ (s s' : State) (caller : ObjectRef) (h : UInt64), s.WellFormed → s.Holds →
    s.revoke caller h = .ok (s', .again) → s'.revokeMeasure caller h < s.revokeMeasure caller h

/-- **Termination of a teardown.** A step of a teardown from the progress
`next` completes only from the last batch of the table, and otherwise gives
a progress within the table that is above `next`, or equal to it with a
lower measure, when it runs a step of a revocation pending in its batch;
so the steps from any progress end.
Feature: `krepi.kernel.capabilities`. -/
def TeardownTerminates : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (next : UInt64) (r : TeardownResult),
    s.WellFormed → s.Holds → s.teardownStep process next = .ok (s', r) →
      match r with
      | .complete => s.slots ≤ next.toNat + REVOKE_BATCH
      | .next n =>
        n.toNat < s.slots ∧
          (next.toNat < n.toNat ∨ n = next ∧ s'.revocationMeasure < s.revocationMeasure)

/-! ## The composed layer

The state after `ObjectTable::new` and `Tables::new` establishes the
invariants of the composed layer, and each transition keeps them, in one
statement for each transition: the transactions of the write entries by the
statements of the write entries above, whose premises `Composed.run` checks,
and the steps of the objects component, which write no entry, since a
release clears the count of its slot, the slots that they allocate were free
and a reap takes a process whose table holds no filled entry. -/

/-- The state after `ObjectTable::new` and `Tables::new` is well-formed, and
the invariants of the composed layer hold on it.
Feature: `krepi.kernel.capabilities`. -/
def ComposedInitHolds : Prop :=
  ∀ (caps : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Entry)), ObjectTable.new caps first st = .ok t →
      Tables.new caps n = .ok tables →
        (Composed.init t tables).WellFormed ∧ (Composed.init t tables).Holds

/-- The transaction of `install` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedInstallKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .install c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `derive` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedDeriveKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .derive c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `copy` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedCopyKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .copy c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `close` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedCloseKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .close c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of a call of `revoke` keeps the composed state well-formed
and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedRevokeKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .revoke c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `reserve` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedReserveKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reserve c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `commit` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedCommitKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .commit c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of `abort` keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedAbortKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .abort c' →
    c'.WellFormed ∧ c'.Holds

/-- The transaction of a step of a teardown keeps the composed state well-
formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedTeardownStepKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .teardownStep c' →
    c'.WellFormed ∧ c'.Holds

/-- The boot of the root keeps the composed state well-formed and its
invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedBootRootKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .bootRoot c' →
    c'.WellFormed ∧ c'.Holds

/-- The creation of an endpoint or a notification keeps the composed state
well-formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedCreateKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .create c' →
    c'.WellFormed ∧ c'.Holds

/-- The creation of a process and its thread keeps the composed state well-
formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedSpawnKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .spawn c' →
    c'.WellFormed ∧ c'.Holds

/-- The release of an endpoint or a notification without a holder keeps the
composed state well-formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedReleaseObjectKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .releaseObject c' →
    c'.WellFormed ∧ c'.Holds

/-- The reap of a process whose table holds no filled entry keeps the composed
state well-formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedReapKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .reap c' →
    c'.WellFormed ∧ c'.Holds

/-- A step of a counted item other than the capability slots keeps the
composed state well-formed and its invariants.
Feature: `krepi.kernel.capabilities`. -/
def ComposedCountKeeps : Prop :=
  ∀ c c' : Composed, c.WellFormed → c.Holds → c.StepBy .count c' →
    c'.WellFormed ∧ c'.Holds


/-! ## Reachable states

The invariants hold on every state of the composed layer that a successful
`ObjectTable::new` and `Tables::new` and a sequence of its transitions reach,
with no premise but reachability, and each transaction of a write entry from
such a state projects to a finite sequence of steps of the composed layer of
the objects component (`Krepi.Spec.Capabilities.Composed`, Projection and
alignment). -/

/-- Every reachable state is well-formed.
Feature: `krepi.kernel.capabilities`. -/
def ReachableWellFormed : Prop := ∀ c : Composed, Composed.Reachable c → c.WellFormed

/-- **The invariants on every reachable state.** The derivation links, paths
and children match, every capability is within its live ancestors, every
count is the number of the entries that count, and the capability slots of
each process cover its filled entries.
Feature: `krepi.kernel.capabilities`. -/
def ReachableHolds : Prop := ∀ c : Composed, Composed.Reachable c → c.Holds

/-- **Alignment.** Each transaction of a write entry from a reachable state
projects to a finite sequence of steps `count` of one capability slot and
`releaseObject` of an endpoint or a notification with a holder, from the
projection of the state before it to that of the state after it.
Feature: `krepi.kernel.capabilities`. -/
def ReachableProjects : Prop :=
  ∀ (c c' : Composed) (a : Action), Composed.Reachable c → (∀ k, a ≠ .kernel k) →
    c.apply a = some (.ok c') → c.Projects c'

end Krepi.SpecProperties.Capabilities
