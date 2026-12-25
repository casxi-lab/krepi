module

public import Krepi.Spec.Capabilities.Derive
public import Krepi.Spec.Capabilities.Lookup
public import Krepi.Spec.Creation.Core

/-!
# Creation: the checks that the entries share

The checks of the operations of this component, one definition for each, in the
order of the places of the security model
(`docs/domains/objects-capabilities/creation/contract.md`, `Rights`,
`Endpoints`, `Child processes`, `Initial capabilities`, `Quotas and admission`
and `Errors`). A check reads the state and gives an error or what the write
phase takes from it; none writes. Each entry composes the checks that its rule
section lists, in the order of that section:

- the form of the arguments: a slot of the caller's table (`Core.checkSlot`);
- handle resolution, rights and the object state of a capability: the lookups of
  `create`, of the thread to bind and of the source of a grant
  (`Core.lookupCreate`, `Core.lookupThread`, `Core.lookupSource`). Where an
  entry makes two lookups, `both` gives the error of the earlier place, and at
  the same place that of the first;
- object state: that the process of `create` is the caller's (`checkOwn`); that a
  slot of the caller's table is empty and has not retired (`Core.checkTarget`),
  for a child its two slots one after the other, so that a retired slot for the
  process comes before an occupied one for the thread (`Core.checkTargets`);
- the caller's quota: one object of an item (`Core.checkItem`), the five shares,
  that of child processes with the child itself (`Core.checkShares`), the class
  and the ceiling (`Core.checkClasses`) and the amounts (`Core.checkAmounts`);
- shared capacity: a free slot of the ordinary class of a pool
  (`Core.choosePool`), an ASID (`Core.chooseAsid`), the free frames
  (`Core.checkFrames`) and the depth of a grant (`Core.checkDepth`).

The capability slots of the caller are not checked: the limit of that item is the
size of the table, its usage the number of the filled entries, and each entry
that a creation fills is empty.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (Item Limits ObjectError ObjectRef Pool QuotaRecord SplitItem)
open Krepi.Spec.Capabilities (Found)
open Krepi.Spec.BudgetLedger (Class PerClass)

/-! ## The form of the arguments -/

/-- The slot `slot` is below `capability_slots` (`InvalidSlot`). -/
def Core.checkSlot (c : Core) (slot : UInt64) : Except Error Unit :=
  if slot.toNat < c.caps.state.slots then .ok () else .error .invalidSlot

/-! ## The lookups -/

/-- The lookup of `create` in the table of `caller`: a usable capability to a
process with CREATE (`Rights`, By operation). -/
def Core.lookupCreate (c : Core) (caller : ObjectRef) (create : UInt64) : Except Error Found :=
  (c.caps.state.lookupFor caller create .create).mapError .ofCapability

/-- The lookup of `thread` in the table of `caller`: a usable capability to a
thread with CONTROL, the right that binds it as the receive thread of an
endpoint (`Rights`, By operation). -/
def Core.lookupThread (c : Core) (caller : ObjectRef) (thread : UInt64) : Except Error Found :=
  (c.caps.state.lookupFor caller thread .bindReceiver).mapError .ofCapability

/-- The lookup of the source of a grant, as a derivation makes it: a usable
capability of any kind with GRANT and every right of `rights` (`Initial
capabilities`, Grants). It gives the slot of the source and its entry. -/
def Core.lookupSource (c : Core) (caller : ObjectRef) (source rights : UInt64) :
    Except Error (Nat × Capabilities.Entry) :=
  (c.caps.state.resolveHandle caller source (.source rights.toNat)).mapError .ofCapability

/-! ## Object state -/

/-- The process that the capability `create` names is the caller's own
(`NotOwnProcess`), by its reference: a capability to an earlier process of the
same slot fails its lookup. -/
def checkOwn (caller : ObjectRef) (create : Found) : Except Error Unit :=
  if create.object = caller then .ok () else .error .notOwnProcess

/-- The process of the thread to bind, which its thread slot records, is alive
(`ProcessNotAlive`). -/
def Core.checkThreadAlive (c : Core) (thread : Found) : Except Error Unit :=
  if c.threadAlive thread.object then .ok () else .error .processNotAlive

/-- Slot `slot` of the table of `caller` holds no capability (`SlotOccupied`) and
has not retired (`GenerationExhausted` of the capabilities component). -/
def Core.checkTarget (c : Core) (caller : ObjectRef) (slot : UInt64) : Except Error Unit :=
  (c.caps.state.checkTarget caller slot.toNat).mapError .ofCapability

/-- The two slots of the creator's table for a child: every check of the slot for
the process, and then every check of the slot for the thread. -/
def Core.checkTargets (c : Core) (creator : ObjectRef) (processSlot threadSlot : UInt64) :
    Except Error Unit := do
  c.checkTarget creator processSlot
  c.checkTarget creator threadSlot

/-! ## The caller's quota -/

/-- The quota record of the live process `p` (`StaleReference`). -/
def Core.recordOf (c : Core) (p : ObjectRef) : Except Error QuotaRecord :=
  ((c.table.resolve p .process).map (·.record)).mapError .ofObject

/-- One object more of item `i` within the limit of `caller` (`QuotaExceeded`). -/
def Core.checkItem (c : Core) (caller : ObjectRef) (i : Item) : Except Error Unit := do
  let r ← c.recordOf caller
  (r.check i 1).mapError .ofObject

/-- The five shares within what `creator` has left, for the items child processes,
endpoints, notifications, committed VM pages and private pages of loaded images
in this order, that of child processes with 1 more for the child itself
(`QuotaExceeded`). -/
def Core.checkShares (c : Core) (creator : ObjectRef) (shares : Limits) : Except Error Unit := do
  let r ← c.recordOf creator
  SplitItem.all.forM fun i => (r.checkShare shares i).mapError .ofObject

/-- The class of the thread of a child and its service ceiling are not above the
class of the thread `creator` (`AdmissionRejected` of the scheduler). -/
def Core.checkClasses (c : Core) (creator : ObjectRef) (cls ceiling : Class) : Except Error Unit :=
  let own := (c.ledger.state.recordAt creator.slot.toNat).cls
  if cls.above own || ceiling.above own then .error .classRejected else .ok ()

/-- Each amount is at most the holding of the thread `creator` of its class
(`AdmissionRejected` of the budget-ledger component). -/
def Core.checkAmounts (c : Core) (creator : ObjectRef) (amounts : PerClass UInt64) :
    Except Error Unit :=
  if BudgetLedger.amountsHeld (c.ledger.state.recordAt creator.slot.toNat) amounts then .ok ()
  else .error .amountRejected

/-! ## Shared capacity -/

/-- The lowest free slot of the ordinary class of the pool `q`
(`PoolExhausted`). -/
def Core.choosePool (c : Core) (q : Pool) : Except Error UInt32 :=
  (c.table.choose (c.table.number q) .ordinary).mapError .ofObject

/-- `Asids::choose()`: the index of the lowest ASID that is free and whose
generation is below $2^{64} - 1$; `Exhausted` when every ASID is held, and
`GenerationExhausted` when the free ones have reached the last generation. -/
def Core.chooseAsid (c : Core) : Except Error Nat :=
  match c.asids.findIdx? fun a => !a.held && a.generation.toNat < 2 ^ 64 - 1 with
  | some i => .ok i
  | none =>
    if c.asids.all (·.held) then .error .asidsExhausted else .error .asidGenerationExhausted

/-- The page pool has at least `pages` free frames (`OutOfPages`). -/
def Core.checkFrames (c : Core) (pages : Nat) : Except Error Unit :=
  if pages ≤ c.freeFrames then .ok () else .error .outOfPages

/-- The path of a copy of the source that `Core.lookupSource` gave is at most
`MAX_DEPTH` long (`DepthExceeded`). -/
def Core.checkDepth (c : Core) (caller : ObjectRef) (source : Nat × Capabilities.Entry) :
    Except Error Unit :=
  ((c.caps.state.newPath caller source.1 source.2).map fun _ => ()).mapError .ofCapability

end Krepi.Spec.Creation
