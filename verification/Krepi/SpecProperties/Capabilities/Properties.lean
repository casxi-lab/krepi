module

public import Krepi.Spec.Capabilities.Composed

/-!
# Capabilities: properties

The cross-cutting properties of the `capabilities` component, each a
proposition that a theorem below `Krepi.Proofs.Capabilities` proves, drawn
from its requirements
(`docs/domains/objects-capabilities/capabilities/requirements.md`) and the
sentences of its contract that they restate:

1. `RightsNeverGrow`: `derive`, `copy` and `reserve` give a capability of the
   kind and object of its source with no right that the source lacks, `copy`
   with its rights and badge, and the badge of the source unless a
   derivation sets one on a source without (CAPS-R02, CAPS-R04).
2. `RevokeEmptiesSubtree`: on every reachable state, a call of `revoke` that
   reports completion leaves its target live and unmarked and no filled
   entry whose path holds it (CAPS-R07).
3. `WritesWithinKeys`: on every reachable state, each write entry that
   succeeds changes only the items of its write set (CAPS-R11; `Check and
   execute`).
4. `ClosedHandleRefused`: after `close`, every lookup of the closed handle is
   refused, and its slot is empty at a higher generation or retired
   (CAPS-R01, CAPS-R06).
5. `GenerationsGrow`: on every reachable state, no transition lowers the
   generation of a slot of a table as the process that is live after it sees
   it, so a stale handle never names a capability again while that process
   lives (CAPS-R01).
6. `DeletionsBounded`: a call of `revoke` and a step of a teardown fill no
   entry and delete at most `REVOKE_BATCH` capabilities (CAPS-R07,
   CAPS-R09; `Work bounds`).
7. `TeardownClearsBatch`: a step of a teardown that runs no revocation
   leaves no capability in any slot of its batch (CAPS-R09).
8. `CountIsHolders`: on every reachable state, the count of a live object is
   the number of filled entries other than replies that name it (CAPS-R10).

That a refused call changes nothing holds by the types: an entry that fails
gives its error and no state, and `lookup` and `count` give no state at all,
so the caller keeps the state that it had (CAPS-R11). Property 3 states what
the types do not, that a call that succeeds writes only the items that its
write set names. The errors of the write phase that the specification does
not model, `WriteSetFull` and `InjectedFault`, are not stated.
-/

@[expose] public section

namespace Krepi.SpecProperties.Capabilities

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef)

/-- **Rights never grow** (CAPS-R04: "no capability ever has a right that one
of its ancestors lacks"; CAPS-R02). The capability that `derive`, `copy` or
`reserve` puts into its target slot, as the process of that table sees it,
has the kind and the object of the source and no right that the source
lacks; `copy` keeps its rights and badge; `derive` keeps the badge of the
source unless the source has none, and `reserve` keeps it.
Feature: `krepi.kernel.capabilities`. -/
def RightsNeverGrow : Prop :=
  (∀ (s s' : State) (a : ObjectRef) (src rights slot badge h : UInt64),
    s.derive a src rights slot badge = .ok (s', h) →
      let se := s.view a (Handle.slot src)
      let e := s'.view a slot.toNat
      e.kind = se.kind ∧ e.object = se.object ∧
        Rights.holds se.rights.toNat e.rights.toNat = true ∧
        (e.badge = se.badge ∨ se.badge = 0)) ∧
  (∀ (s s' : State) (a : ObjectRef) (src slot h : UInt64), s.copy a src slot = .ok (s', h) →
      let se := s.view a (Handle.slot src)
      let e := s'.view a slot.toNat
      e.kind = se.kind ∧ e.object = se.object ∧ e.rights = se.rights ∧ e.badge = se.badge) ∧
  ∀ (s s' : State) (a b : ObjectRef) (src rights slot : UInt64) (m : TransferMode) (r : EntryRef),
    s.reserve a src rights m b slot = .ok (s', r) →
      let se := s.view a (Handle.slot src)
      let e := s'.view b slot.toNat
      e.kind = se.kind ∧ e.object = se.object ∧
        Rights.holds se.rights.toNat e.rights.toNat = true ∧ e.badge = se.badge

/-- **Revocation empties the subtree** (CAPS-R07: "`revoke` withdraws every
descendant of a capability that holds REVOKE and keeps the capability
itself"). On a reachable state, a call of `revoke` that reports completion
leaves its target live with its mark clear, and no filled entry has the
target in its path.
Feature: `krepi.kernel.capabilities`. -/
def RevokeEmptiesSubtree : Prop :=
  ∀ (c : Composed) (s' : State) (a : ObjectRef) (h : UInt64), Composed.Reachable c →
    c.state.revoke a h = .ok (s', .complete) →
      let t := refAt a (Handle.slot h) (c.state.view a (Handle.slot h)).generation
      s'.live t = true ∧ (s'.view a (Handle.slot h)).revocation = .clear ∧
        ∀ p i e, s'.entry? p i = some e → e.filled = true → t ∉ e.path

/-- **Writes within the write set** (CAPS-R11; `Check and execute`). On a
reachable state, each write entry that succeeds leaves every item outside
the keys of its write set as it was.
Feature: `krepi.kernel.capabilities`. -/
def WritesWithinKeys : Prop :=
  ∀ c : Composed, Composed.Reachable c →
    let s := c.state
    (∀ (s' : State) (p : ObjectRef) (sl : UInt64) (k : Kind) (r : ObjectRef) (rt rc h : UInt64),
      s.install p sl k r rt rc = .ok (s', h) →
        State.SameOutside (State.installKeys p sl k r) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (src rt sl b h : UInt64),
      s.derive a src rt sl b = .ok (s', h) → State.SameOutside (s.deriveKeys a src sl) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (src sl h : UInt64), s.copy a src sl = .ok (s', h) →
      State.SameOutside (s.deriveKeys a src sl) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (h : UInt64), s.close a h = .ok s' →
      State.SameOutside (s.closeKeys a h) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (h : UInt64) (v : RevokeResult), s.revoke a h = .ok (s', v) →
      State.SameOutside (s.revokeKeys a h) s s') ∧
    (∀ (s' : State) (a b : ObjectRef) (src rt sl : UInt64) (m : TransferMode) (r : EntryRef),
      s.reserve a src rt m b sl = .ok (s', r) → State.SameOutside (s.reserveKeys a src b sl) s s') ∧
    (∀ (s' : State) (r : EntryRef) (h : UInt64), s.commit r = .ok (s', h) →
      State.SameOutside (s.commitKeys r) s s') ∧
    (∀ (s' : State) (r : EntryRef) (v : AbortResult), s.abort r = .ok (s', v) →
      State.SameOutside (s.abortKeys r) s s') ∧
    ∀ (s' : State) (p : ObjectRef) (n : UInt64) (v : TeardownResult),
      s.teardownStep p n = .ok (s', v) → State.SameOutside (s.teardownKeys p n) s s'

/-- **A closed handle is refused** (CAPS-R01: "a handle that has gone stale
never names one again"; CAPS-R06: "the slot of a closed capability free at
once"). After `close` of `h`, every lookup of `h` by the caller fails, and
its slot is empty at a generation above that of `h`, or retired.
Feature: `krepi.kernel.capabilities`. -/
def ClosedHandleRefused : Prop :=
  ∀ (s s' : State) (a : ObjectRef) (h : UInt64), s.close a h = .ok s' →
    (∀ (k : Kind) (rt : UInt8), ∃ e, s'.lookup a h k rt = .error e) ∧
      let v := s'.view a (Handle.slot h)
      (v.state = .empty ∧ Handle.generation h < v.generation.toNat) ∨ v.state = .retired

/-- **Generations grow** (CAPS-R01: "every slot of its table starts at
generation 1 and gains one each time its capability is deleted"). On a
reachable state, no transition lowers the generation of a slot of the table
of a process that is live after it, as that process sees it; with
`ClosedHandleRefused`, a stale handle never names a capability again while
its process lives.
Feature: `krepi.kernel.capabilities`. -/
def GenerationsGrow : Prop :=
  ∀ (c c' : Composed) (x : ObjectRef) (i : Nat), Composed.Reachable c → Composed.Step c c' →
    (∃ sl, c'.kernel.table.resolve x .process = .ok sl) →
      (c.state.view x i).generation.toNat ≤ (c'.state.view x i).generation.toNat

/-- **Deletions are bounded** (CAPS-R07: "in steps of at most four
capabilities"; CAPS-R09: "in steps of at most four slots"). A call of
`revoke` and a step of a teardown fill no entry and delete at most
`REVOKE_BATCH` filled entries.
Feature: `krepi.kernel.capabilities`. -/
def DeletionsBounded : Prop :=
  (∀ (s s' : State) (a : ObjectRef) (h : UInt64) (v : RevokeResult), s.revoke a h = .ok (s', v) →
    s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + REVOKE_BATCH) ∧
  ∀ (s s' : State) (p : ObjectRef) (n : UInt64) (v : TeardownResult),
    s.teardownStep p n = .ok (s', v) →
      s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + REVOKE_BATCH

/-- **A step of a teardown clears its batch** (CAPS-R09: "its capability
table is closed in steps of at most four slots"). A step from the progress
`n` whose batch holds no pending revocation leaves no capability in any slot
of the batch, as the dying process sees it.
Feature: `krepi.kernel.capabilities`. -/
def TeardownClearsBatch : Prop :=
  ∀ (s s' : State) (p : ObjectRef) (n : UInt64) (v : TeardownResult),
    s.pendingTarget? p n.toNat = none → s.teardownStep p n = .ok (s', v) →
      ∀ i ∈ s.batch n.toNat, (s'.view p i).filled = false

/-- **The count is the holders** (CAPS-R10: "every count equal to the filled
entries other than replies that name its object"). On a reachable state, the
count that `Tables::count` gives for a live object is the number of filled
entries other than replies that name it.
Feature: `krepi.kernel.capabilities`. -/
def CountIsHolders : Prop :=
  ∀ (c : Composed) (r : ObjectRef) (n : Nat), Composed.Reachable c → c.state.count r = .ok n →
    n = (c.state.tables.flatten.filter fun e =>
      e.filled && e.kind != .reply && e.object == r).length

end Krepi.SpecProperties.Capabilities
