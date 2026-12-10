module

public import Krepi.SpecProperties.Objects.Invariants

/-!
# Objects: properties

The cross-cutting properties of the `objects` component, each a proposition
that a theorem below `Krepi.Proofs.Objects` proves, drawn from its
requirements (`docs/domains/objects-capabilities/objects/requirements.md`)
and the sentences of its contract that they restate:

1. `CountsAddUp`: the free, allocated and retired slots of every pool of a
   well-formed table add up to its capacity (OBJ-R01, OBJ-R02).
2. `GenerationsGrow`: no transition of the composed layer lowers the current
   generation of a slot, a release raises it, and a reference that is not
   live with a generation below that of its slot never becomes live again
   (OBJ-R02, OBJ-R03).
3. `ResolveTotal`: `resolve` gives a slot exactly for a live reference to an
   object of the kind, `WrongPool` exactly for a kind without a pool or a
   pool number of another pool, and every other reference
   `StaleReference` (OBJ-R03).
4. `ChooseLowest`: `choose` gives the lowest free slot of the range of the
   class, the reserved tail first for the control class, and `PoolExhausted`
   only when that range has no free slot (OBJ-R01, OBJ-R04).
5. `QuotaEntriesExact`: `charge`, `credit`, `split`, `merge` and `start_root`
   change exactly the limit or the usage that their rule names and nothing
   else (OBJ-R07, OBJ-R08).
6. `WritesAsListed`: `stage`, `occupy`, `release`, `commit` and `discard`
   change only the items of the write-set table of the contract (OBJ-R09).
7. `FaultInjection`, the property that a failure changes nothing: `commit`
   fails only at an armed fault-injection point and `stage` only with
   `WriteSetFull` for a new key in a full buffer; a transition of the
   composed layer with an armed point fails with `InjectedFault` exactly
   when it would succeed, and otherwise with the same error (OBJ-R09,
   OBJ-R10).
8. `NoFailureCounted`: on every reachable state, the audit counters of each
   carved pool count exactly the committed occupations and releases, so no
   failure is counted (OBJ-R10).

Property 7 is the property that a failure changes nothing, in three layers.
A failed entry returns its error and no value, so it changes no field of the
state by the type of its result: an entry of this component and a transition
of the composed layer that fail give no table, buffer, record or counter,
and their caller keeps the state that it had. Property 7 states what the
type does not: that the write phase fails only where the contract allows
it, so that a failure after every check leaves the table and the records as
before. That the code of a failing entry writes nothing back is the part of
the refinement theorems of the target `objects` that a failure returns
nothing else and writes nothing. Property 8 adds that no failure is counted.
The definitions that the properties need extend the namespace of the
specification.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-- The current generation of slot `j` of pool `p`, 0 where the pool has no
slot. -/
def ObjectTable.currentAt (t : ObjectTable) (p : Pool) (j : Nat) : Nat :=
  (t.slot? p j).elim 0 (·.current)

/-- Whether slot `j` of pool `p` is free. -/
def ObjectTable.freeAt (t : ObjectTable) (p : Pool) (j : Nat) : Bool := (t.slot? p j).any (·.isFree)

/-- Whether slot `j` of pool `p` is allocated. -/
def ObjectTable.allocatedAt (t : ObjectTable) (p : Pool) (j : Nat) : Bool :=
  (t.slot? p j).any (·.owner?.isSome)

/-- The transition with its fault-injection point armed or not. -/
def Action.withArmed (b : Bool) : Action → Action
  | .bootRoot c l p n _ => .bootRoot c l p n b
  | .create r k c _ => .create r k c b
  | .spawn r sh p n _ => .spawn r sh p n b
  | .releaseObject r k c h _ => .releaseObject r k c h b
  | .reap r th c _ => .reap r th c b
  | .count d i n dir _ => .count d i n dir b

/-- Whether a key is a key of a slot of pool `p`. -/
def Key.isSlotOf (p : Pool) : Key → Bool
  | .slot q _ => q == p
  | _ => false

end Krepi.Spec.Objects

namespace Krepi.SpecProperties.Objects

open Krepi.Spec.Objects

/-- **Property 1: the counts add up.** For every pool of a well-formed table,
its free, allocated and retired slots add up to its capacity after every
write-back (`Identities and generations`, Counts).
Feature: `krepi.kernel.object-table`. -/
def CountsAddUp : Prop :=
  ∀ t : ObjectTable, t.WellFormed → ∀ p ∈ Pool.all,
    (t.counts p).free + (t.counts p).allocated + (t.counts p).retired = t.capacity p

/-- **Property 2: generations grow.** For every successful transition of the
composed layer from a well-formed state and every slot: its current
generation does not decrease; when it is allocated before and not after, it
increases; and a reference to it whose generation is below its current
generation before is not live after. So a generation never wraps, never
decreases and never repeats for a slot, and a stale reference never becomes
live again (`Identities and generations`, Generations).
Feature: `krepi.kernel.object-table`. -/
def GenerationsGrow : Prop :=
  ∀ s s' : Kernel, s.WellFormed → Kernel.Step s s' → ∀ p ∈ Pool.all, ∀ j : Nat,
    s.table.currentAt p j ≤ s'.table.currentAt p j ∧
    (s.table.allocatedAt p j = true → s'.table.allocatedAt p j = false →
      s.table.currentAt p j < s'.table.currentAt p j) ∧
    ∀ r : ObjectRef, r.pool = s.table.number p → r.slot.toNat = j →
      r.generation.toNat < s.table.currentAt p j → s'.table.live r = false

/-- **Property 3: resolution is total.** For every table, reference and kind,
`resolve` gives a slot exactly when the reference is live and its pool is the
pool of the kind, that slot; it gives `WrongPool` exactly when the kind has
no pool or the pool number of the reference is not that of the pool of the
kind; and every error it gives is `WrongPool` or `StaleReference`, so every
other refused reference gives `StaleReference` (`Identities and
generations`, Resolution).
Feature: `krepi.kernel.object-table`. -/
def ResolveTotal : Prop :=
  ∀ (t : ObjectTable) (r : ObjectRef) (k : Kind),
    ((∃ s, t.resolve r k = .ok s) ↔
      ∃ p, k.pool? = some p ∧ t.poolOf? r.pool = some p ∧ t.live r = true) ∧
    (∀ s, t.resolve r k = .ok s → ∃ p, k.pool? = some p ∧ t.slot? p r.slot.toNat = some s) ∧
    (t.resolve r k = .error .wrongPool ↔ ∀ p, k.pool? = some p → t.poolOf? r.pool ≠ some p) ∧
    ∀ e, t.resolve r k = .error e → e = .wrongPool ∨ e = .staleReference

/-- **Property 4: the choice is the lowest free slot of its range.** On a pool
of capacity $N$ and control reserve $r$, whose ordinary range is the slots
$0$ to $N - r - 1$: an ordinary allocation gets the lowest free slot of the
ordinary range; a control allocation the lowest free slot of the reserved
tail or, when the tail has none, of the ordinary range; and `PoolExhausted`
means that the ranges searched have no free slot. A retired slot is not free,
so it is never chosen (`Identities and generations`, Choice).
Feature: `krepi.kernel.object-table`. -/
def ChooseLowest : Prop :=
  ∀ (t : ObjectTable) (n : UInt64) (cls : AllocClass),
    (∀ i : UInt32, t.choose n cls = .ok i → ∃ p, t.poolOf? n = some p ∧
      t.freeAt p i.toNat = true ∧
      let o := t.capacity p - t.reserve p
      match cls with
      | .ordinary => i.toNat < o ∧ ∀ j < i.toNat, t.freeAt p j = false
      | .control =>
        (o ≤ i.toNat ∧ i.toNat < t.capacity p ∧ ∀ j, o ≤ j → j < i.toNat → t.freeAt p j = false) ∨
        (i.toNat < o ∧ (∀ j, o ≤ j → j < t.capacity p → t.freeAt p j = false) ∧
          ∀ j < i.toNat, t.freeAt p j = false)) ∧
    (t.choose n cls = .error .poolExhausted → ∃ p, t.poolOf? n = some p ∧
      ∀ j < t.capacity p, (cls = .ordinary → j < t.capacity p - t.reserve p) → t.freeAt p j = false)

/-- **Property 5: the quota entries are exact.** `charge` adds $n$ to the usage
of its class of its item, and `credit` takes $n$ from it; `split` moves the
share of its item from the parent's limit to the child's; `merge` adds the
child's limits of the five split items to the parent's and sets the child's
to 0; `start_root` writes the five limits. Each leaves every other limit and
usage as it was (`Metadata quotas`, Charges, Splitting limits, Returning
limits, The root).
Feature: `krepi.kernel.object-table`. -/
def QuotaEntriesExact : Prop :=
  (∀ (r r' : QuotaRecord) (i : Item) (n : UInt64) (c : AllocClass), r.charge i n c = .ok r' →
    r' = r.set i (match c with
      | .ordinary => { r.get i with ordinary := (r.get i).ordinary + n }
      | .control => { r.get i with control := (r.get i).control + n }) ∧
    (r.get i).used + n.toNat = (r'.get i).used) ∧
  (∀ (r r' : QuotaRecord) (i : Item) (n : UInt64) (c : AllocClass), r.credit i n c = .ok r' →
    r' = r.set i (match c with
      | .ordinary => { r.get i with ordinary := (r.get i).ordinary - n }
      | .control => { r.get i with control := (r.get i).control - n }) ∧
    (r'.get i).used + n.toNat = (r.get i).used) ∧
  (∀ (p c p' c' : QuotaRecord) (i : SplitItem) (n : UInt64), p.split c i n = .ok (p', c') →
    (p'.get i.item).limit.toNat + n.toNat = (p.get i.item).limit.toNat ∧
    (c'.get i.item).limit.toNat = (c.get i.item).limit.toNat + n.toNat ∧
    ∀ k ∈ Item.all, k ≠ i.item → p'.get k = p.get k ∧ c'.get k = c.get k) ∧
  (∀ (p c p' c' : QuotaRecord), p.merge c = .ok (p', c') →
    (∀ k ∈ Item.all, (∀ j ∈ SplitItem.all, j.item ≠ k) → p'.get k = p.get k ∧ c'.get k = c.get k) ∧
    ∀ j ∈ SplitItem.all, (p'.get j.item).ordinary = (p.get j.item).ordinary ∧
      (p'.get j.item).control = (p.get j.item).control ∧ c'.get j.item = .zero) ∧
  (∀ (r r' : QuotaRecord) (l : Limits), r.startRoot l = .ok r' →
    (∀ j ∈ SplitItem.all, r'.get j.item = ⟨l.get j, 0, 0⟩) ∧
    ∀ k ∈ Item.all, (∀ j ∈ SplitItem.all, j.item ≠ k) → r'.get k = r.get k)

/-- **Property 6: the writes are those of the write-set table.** `occupy` and
`release` change only the copies of their slot and of the counts of its pool
and keep the keys of the buffer; `stage` keeps every item of the buffer and
adds at most its key; `commit` changes in the table only the items whose keys
the buffer holds, and only the audit counters of the pools of its slots;
`discard` empties the buffer (`Write-set transactions`, the table of write
sets).
Feature: `krepi.kernel.object-table`. -/
def WritesAsListed : Prop :=
  (∀ (t : ObjectTable) (ws ws' : WriteSet) (n : UInt64) (i : UInt32) (o : Owner) (r : ObjectRef),
    t.occupy ws n i o = .ok (ws', r) → ∃ p, t.poolOf? n = some p ∧ ws'.keys = ws.keys ∧
      ∀ k, k ≠ .slot p i.toNat → k ≠ .counts p → ws'.find? k = ws.find? k) ∧
  (∀ (t : ObjectTable) (ws ws' : WriteSet) (r : ObjectRef) (k : Kind),
    t.release ws r k = .ok ws' → ∃ p, k.pool? = some p ∧ ws'.keys = ws.keys ∧
      ∀ k', k' ≠ .slot p r.slot.toNat → k' ≠ .counts p → ws'.find? k' = ws.find? k') ∧
  (∀ (ws ws' : WriteSet) (t : ObjectTable) (k : Key), ws.stage t k = .ok ws' →
    ws'.entries = ws.entries ∨ ws'.entries = ws.entries ++ [(k, t.item k)]) ∧
  (∀ (ws : WriteSet) (t t' : ObjectTable) (a a' : Audit) (armed : Bool),
    ws.commit t a armed = .ok (t', a') →
      t'.caps = t.caps ∧ t'.first = t.first ∧
      (∀ p j, .slot p j ∉ ws.keys → t'.slot? p j = t.slot? p j) ∧
      (∀ p, .counts p ∉ ws.keys → t'.counts p = t.counts p) ∧
      (Key.kernel ∉ ws.keys → t'.kernel = t.kernel) ∧
      ∀ p, (ws.keys.all fun k => !k.isSlotOf p) = true → a'.get p = a.get p) ∧
  ∀ ws : WriteSet, ws.discard.entries = []

/-- **Property 7: a failure changes nothing; the failures of the write
phase.** `commit` fails only at an armed fault-injection point, with
`InjectedFault`, and commits otherwise; `stage` fails only with
`WriteSetFull`, for a key that the buffer does not hold when it holds $W$
items; and a transition of the composed layer whose fault-injection point is
armed fails with `InjectedFault` exactly when the same transition without it
succeeds, and with the same error otherwise, so a failure at the point
leaves the table and the records as before (`Write-set transactions`,
Failures of the write phase). With the type of the results, by which a
failed entry or transition gives no state, this is the property that a
failure changes nothing; that the code of a failing entry writes nothing
back is a part of the refinement theorems of the target.
Feature: `krepi.kernel.object-table`. -/
def FaultInjection : Prop :=
  (∀ (ws : WriteSet) (t : ObjectTable) (a : Audit),
    ws.commit t a true = .error .injectedFault ∧ ∃ y, ws.commit t a false = .ok y) ∧
  (∀ (ws : WriteSet) (t : ObjectTable) (k : Key) (e : ObjectError), ws.stage t k = .error e →
    e = .writeSetFull ∧ k ∉ ws.keys ∧ W ≤ ws.entries.length) ∧
  ∀ (s : Kernel) (a : Action),
    (∀ s', s.apply (a.withArmed false) = some (.ok s') →
      s.apply (a.withArmed true) = some (.error .injectedFault)) ∧
    (∀ e, s.apply (a.withArmed false) = some (.error e) →
      s.apply (a.withArmed true) = some (.error e)) ∧
    (s.apply (a.withArmed false) = none → s.apply (a.withArmed true) = none)

/-- **Property 8: no failure is counted.** On every reachable state, for each
of the five carved pools, the audit counts of occupied less released slots
are the allocated slots of the pool, modulo $2^{64}$: the counters count the
committed occupations and releases only, and a rejected request or a failed
write phase counts nothing (`Write-set transactions`, No failure counter).
Feature: `krepi.kernel.object-table`. -/
def NoFailureCounted : Prop :=
  ∀ s : Kernel, Kernel.Reachable s → ∀ p ∈ Pool.all, p ≠ .deviceDirectory →
    (s.audit.get p).occupied - (s.audit.get p).released = UInt64.ofNat (s.table.allocatedIn p)

end Krepi.SpecProperties.Objects
