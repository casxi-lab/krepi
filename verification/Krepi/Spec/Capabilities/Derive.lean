module

public import Krepi.Spec.Capabilities.Lookup

/-!
# Capabilities: derivation, copy and installation

`Tables::derive`, `Tables::copy` and `Tables::install` of the contract's entry
table (`docs/domains/objects-capabilities/capabilities/contract.md`), with the
rules of `Derivation and badges`, `Derivation links`, `Capability counts` and
`Check and execute`, and the filling of an entry that they share with
`Tables::reserve`.

- `derive(root, buffer, caller, source, rights, slot, badge)` checks its
  rights mask (`InvalidRights`) and the range of its target slot
  (`InvalidSlot`); then its source, as `Lookup` states, with GRANT and the
  requested rights; then `InvalidBadge`, `SlotOccupied` and
  `GenerationExhausted`; and last `DepthExceeded`.
- `copy(root, buffer, caller, source, slot)` checks in the same order,
  without a mask and a badge, and gives the new capability the rights and the
  badge of the source.
- `install(root, buffer, process, slot, kind, reference, rights, record)`
  checks its rights mask, which holds only bits of the kind
  (`InvalidRights`), the range of its slot (`InvalidSlot`), its reference
  with `resolve` (`WrongPool`, `StaleReference`), then `InvalidBadge`,
  `SlotOccupied` and `GenerationExhausted`, and puts a root entry: an empty
  path and no badge, or the record of a reply in its `badge` field.

A filled entry takes the generation that its slot has for the process, and
the generation of the process as its epoch (`Handles`, Generations). A child
joins the end of the sibling chain of its source, and its path is the
reference of the source followed by the live references of the path of the
source (`Derivation links`, Path; Sibling chains). Each of the four entries
adds one to the count of the object, but for a reply, and charges one
capability slot to the process of the table, in the write set that fills the
entry. The contract has the charge never fail, since the limit of capability
slots is the size of the table and the target slot is empty; the
specification returns its `QuotaExceeded` as it is
(`Krepi.Spec.Capabilities.Basic`).

Write sets: `install` writes the entry, the object slot and the process slot
of the table, 3 items; `derive`, `copy` and `reserve` the new entry, the
source, the former last child of the source, the object slot and the process
slot of the table that receives, 5 items (`Check and execute`).
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef)

/-! ## Filling an entry -/

/-- The path of a new child of the source `src`, whose reference is `r`: the
reference of the source followed by the live references of its path, in
their order (`Derivation links`, Path). -/
def State.childPath (s : State) (r : EntryRef) (src : Entry) : List EntryRef :=
  r :: src.path.filter s.live

/-- The capability that a filled entry takes: its state, kind, rights,
object, badge and path. -/
structure Capability where
  state : EntryState
  kind : Kind
  rights : UInt8
  object : ObjectRef
  badge : UInt64
  path : List EntryRef
  deriving DecidableEq, Repr, Inhabited

/-- The filling of slot `i` of the table of `proc` with the capability `c` as
the last child of the entry of `parent`, none for a root entry: the entry at
the generation that the slot has for the process, with the generation of the
process as its epoch and no moving, mark or children; the former last child
of the parent, which becomes its previous sibling, and the parent's last
child and, when it had none, first child; the count of the object; and the
charge of one capability slot. It gives the state and the reference of the
new entry. -/
def State.place (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (parent : EntryRef) :
    Except CapabilityError (State × EntryRef) := do
  let g := (s.view proc i).generation
  let r := refAt proc i g
  let pe := s.deref? parent
  let prev := match pe with
    | some e => if s.live parent && s.live e.lastChild then e.lastChild else .none
    | none => .none
  let first := pe.any fun e => s.live e.firstChild
  let e : Entry := ⟨c.state, g, proc.generation, c.kind, c.rights, .clear, c.object, c.badge, .none,
    c.path, prev, .none, .none, .none⟩
  let s1 := s.setEntry proc.slot.toNat i e
  let s2 := s1.update prev ({ · with next := r })
  let s3 := s2.update parent fun p =>
    { p with lastChild := r, firstChild := if first then p.firstChild else r }
  let s4 ← (s3.addCount c.object c.kind).charge proc.slot.toNat
  pure (s4, r)

/-- The keys of the filling of slot `i` of the table of `proc` as a child of
the entry of `parent`: the new entry, the parent and its former last child
when they are live, the object slot and the process slot of the table. -/
def State.placeKeys (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (parent : EntryRef) :
    List Key :=
  let last := if s.live parent then ((s.deref? parent).map (·.lastChild)).getD .none else .none
  .entry proc.slot.toNat i :: ([parent, last].filter s.live).map (·.key) ++
    objectKey c.object c.kind ++ [.record proc.slot.toNat]

/-- The checks of a target slot of the table of `proc` that come after the
source: it holds no capability (`SlotOccupied`) and has not retired
(`GenerationExhausted`). -/
def State.checkTarget (s : State) (proc : ObjectRef) (i : Nat) : Except CapabilityError Unit :=
  let t := s.view proc i
  if t.filled then .error .slotOccupied
  else if t.state == .retired then .error .generationExhausted
  else .ok ()

/-- The path of a new child of the source in slot `si` of the caller's table,
refused when it is longer than `MAX_DEPTH` (`DepthExceeded`). -/
def State.newPath (s : State) (caller : ObjectRef) (si : Nat) (se : Entry) :
    Except CapabilityError (EntryRef × List EntryRef) :=
  let src := refAt caller si se.generation
  let path := s.childPath src se
  if MAX_DEPTH < path.length then .error .depthExceeded else .ok (src, path)

/-! ## `Tables::derive` and `Tables::copy` -/

/-- `Tables::derive(root, buffer, caller, source, rights, slot, badge)`: the
new capability in slot `slot` of the caller's table, a child of the source
with the requested rights and the badge `badge`, or the badge of the source
for the badge 0; a nonzero badge requires an endpoint capability without a
badge as the source and SEND among the requested rights (`InvalidBadge`). It
gives the handle of the new capability. -/
def State.derive (s : State) (caller : ObjectRef) (source rights slot badge : UInt64) :
    Except CapabilityError (State × UInt64) := do
  if !Rights.wellFormed rights.toNat then throw .invalidRights
  if s.slots ≤ slot.toNat then throw .invalidSlot
  let (si, se) ← s.resolveHandle caller source (.source rights.toNat)
  if badge != 0 && !(se.kind == .endpoint && se.badge == 0 && Rights.holds rights.toNat SEND) then
    throw .invalidBadge
  s.checkTarget caller slot.toNat
  let (src, path) ← s.newPath caller si se
  let c : Capability := ⟨.usable, se.kind, UInt8.ofNat rights.toNat, se.object,
    if badge == 0 then se.badge else badge, path⟩
  let (s', r) ← s.place caller slot.toNat c src
  pure (s', Handle.make slot.toNat r.generation.toNat)

/-- `Tables::copy(root, buffer, caller, source, slot)`: the new capability in
slot `slot` of the caller's table, a child of the source with its rights and
its badge. It gives the handle of the new capability. -/
def State.copy (s : State) (caller : ObjectRef) (source slot : UInt64) :
    Except CapabilityError (State × UInt64) := do
  if s.slots ≤ slot.toNat then throw .invalidSlot
  let (si, se) ← s.resolveHandle caller source (.source 0)
  s.checkTarget caller slot.toNat
  let (src, path) ← s.newPath caller si se
  let c : Capability := ⟨.usable, se.kind, se.rights, se.object, se.badge, path⟩
  let (s', r) ← s.place caller slot.toNat c src
  pure (s', Handle.make slot.toNat r.generation.toNat)

/-- The capability and parent that `derive` or `copy` would fill, for the
keys of their write set: none when a check before the target fails. -/
def State.childOf (s : State) (caller : ObjectRef) (source : UInt64) : Option (EntryRef × Entry) :=
  match s.resolveHandle caller source (.source 0) with
  | .ok (si, se) => some (refAt caller si se.generation, se)
  | .error _ => none

/-- The keys of the write set of `derive` and `copy` into slot `slot` from the
source `source`: the new entry, the source, its former last child, the object
slot and the process slot of the caller's table. -/
def State.deriveKeys (s : State) (caller : ObjectRef) (source slot : UInt64) : List Key :=
  match s.childOf caller source with
  | some (src, se) => s.placeKeys caller slot.toNat ⟨.usable, se.kind, 0, se.object, 0, []⟩ src
  | none => []

/-! ## `Tables::install` -/

/-- `Tables::install(root, buffer, process, slot, kind, reference, rights,
record)`: a root entry of the kind in slot `slot` of the table of `process`,
with the rights, a well-formed mask of bits that the kind defines, the
reference, live for the kind or, for a reply, for the calling thread, and
the record of a reply in its `badge` field; for every other kind the record
is 0 (`InvalidBadge`). It gives the handle of the new capability. -/
def State.install (s : State) (process : ObjectRef) (slot : UInt64) (k : Kind) (r : ObjectRef)
    (rights record : UInt64) : Except CapabilityError (State × UInt64) := do
  if !(rights != 0 && Rights.holds (kindRights k) rights.toNat) then throw .invalidRights
  if s.slots ≤ slot.toNat then throw .invalidSlot
  match s.objects.resolve r (objectKind k) with
  | .ok _ => pure ()
  | .error e => throw (.ofObject e)
  if k != .reply && record != 0 then throw .invalidBadge
  s.checkTarget process slot.toNat
  let c : Capability := ⟨.usable, k, UInt8.ofNat rights.toNat, r, record, []⟩
  let (s', e) ← s.place process slot.toNat c .none
  pure (s', Handle.make slot.toNat e.generation.toNat)

/-- The keys of the write set of `install`: the entry, the object slot and the
process slot of the table. -/
def State.installKeys (process : ObjectRef) (slot : UInt64) (k : Kind) (r : ObjectRef) : List Key :=
  .entry process.slot.toNat slot.toNat :: objectKey r k ++ [.record process.slot.toNat]

end Krepi.Spec.Capabilities
