module

public import Krepi.Proofs.Creation.OccupyLemmas
public import Krepi.Proofs.Creation.InstallEffectLemmas
public import Krepi.SpecProperties.Creation.FirstCaps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.ExactLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Capabilities.CapWritesLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas

/-!
# Creation: the first capability of a new object

The transaction `createObject` of the layer of the first capabilities, for an endpoint and
for a notification:

- `Created`: what a success changes, field by field, on every state (`created`);
- `createObject_run`: it succeeds from what the checks of its entry give;
- `createObject_holds`: it keeps the four invariants of the layer, which do not say that the
  object table is well-formed, and so does each of the two steps of the layer
  (`createEndpoint_step`, `createNotification_step`);
- `createObject_projects`: it is one step `create` of the objects component.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.CreateLayerLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Capabilities (Composed State Handle.make objectKind kindRights)
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.OccupyStepLemmas Krepi.Proofs.Creation.OccupyLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Capabilities.InstallLemmas (installCap)
open Krepi.Proofs.Capabilities.PlaceLemmas (placed)

/-! ## What a success changes -/

/-- The record `r` of a caller after the creation of an object of the item `i`: one object more and
one capability slot more. -/
def charged (r : QuotaRecord) (i : Item) : QuotaRecord := addUse (addUse r i 1) .capabilitySlots 1

/-- The entry of the first capability of `r` in slot `i` of the table of `p`. -/
def firstCap (s : State) (p : ObjectRef) (i : Nat) (kind : SimpleKind) (r : ObjectRef) :
    Krepi.Spec.Capabilities.Entry :=
  placed s p i (installCap kind.kind r (UInt64.ofNat (kindRights kind.kind)) 0) .none

/-- The items of the write set of a creation, as items of the capabilities component. -/
def createdKeys (caller r : ObjectRef) (kind : SimpleKind) (slot : UInt64) :
    List Krepi.Spec.Capabilities.Key :=
  [.object kind.pool r.slot.toNat, .counts kind.pool, .object .process caller.slot.toNat,
    .record caller.slot.toNat, .entry caller.slot.toNat slot.toNat]

/-- `c'` is `c` after the creation of the object `r` of the kind `kind` by the process `caller`,
whose slot was `cs`, in the free slot `x`, with its first capability in slot `slot`. -/
structure Created (c c' : Composed) (caller r : ObjectRef) (kind : SimpleKind) (slot : UInt64)
    (cs x : Slot) : Prop where
  facts : ObjectFacts c.kernel caller kind cs x r.slot
  ref : r = ⟨c.kernel.table.number kind.pool, r.slot, x.generation⟩
  target : c.state.checkTarget caller slot.toNat = .ok ()
  room : (cs.record.get .capabilitySlots).ordinary.toNat + 1 ≤
    (cs.record.get .capabilitySlots).limit.toNat
  table : c'.kernel.table = objectTable c.kernel.table caller kind.pool r.slot.toNat cs x
    (charged cs.record kind.item)
  booted : c'.kernel.booted = c.kernel.booted
  rootStart : c'.kernel.rootStart = c.kernel.rootStart
  entry : c'.state.entry? caller.slot.toNat slot.toNat =
    some (firstCap c.state caller slot.toNat kind r)
  same : State.SameOutside (createdKeys caller r kind slot) c.state c'.state

variable {c c' : Composed} {caller r : ObjectRef} {kind : SimpleKind} {slot hd : UInt64}
  {cs x : Slot}

/-- The fields of each item of the record of the caller after a creation, when the object and the
capability slot fit: one more in the ordinary usage of these two items, and nothing else. -/
theorem charged_get {r : QuotaRecord} (h : r.check kind.item 1 = .ok ())
    (h' : (r.get .capabilitySlots).ordinary.toNat + 1 ≤ (r.get .capabilitySlots).limit.toNat)
    (i : Item) : ((charged r kind.item).get i).limit = (r.get i).limit ∧
      ((charged r kind.item).get i).control = (r.get i).control ∧
      ((charged r kind.item).get i).ordinary.toNat = (r.get i).ordinary.toNat +
        if i = kind.item ∨ i = .capabilitySlots then 1 else 0 := by
  have h := check_iff.1 h
  rw [UInt64.toNat_one] at h
  have l := (r.get kind.item).limit.toNat_lt
  have l' := (r.get .capabilitySlots).limit.toNat_lt
  have add (a : UInt64) (b : Nat) (hb : b < 2 ^ 64) (ha : a.toNat + 1 ≤ b) :
      (a + 1).toNat = a.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  cases kind <;> cases i <;> refine ⟨rfl, rfl, ?_⟩ <;>
    first | rfl | exact add _ _ l h | exact add _ _ l' h'

/-! ## The transaction -/

private theorem mapError_ok {α ε ε' : Type} {x : Except ε α} {f : ε → ε'} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

/-- The two steps of a creation that succeeds. -/
private theorem steps_of_ok (h : createObject c caller kind slot = .ok (c', r, hd)) :
    ∃ cs x k s, occupyObject c.kernel caller kind = .ok (k, r) ∧
      ObjectFacts c.kernel caller kind cs x r.slot ∧
      k = objectState c.kernel caller kind cs x r.slot.toNat ∧
      r = ⟨c.kernel.table.number kind.pool, r.slot, x.generation⟩ ∧
      ({ c with kernel := k } : Composed).state.install caller slot kind.kind r
        (UInt64.ofNat (kindRights kind.kind)) 0 = .ok (s, hd) ∧
      c' = ({ c with kernel := k } : Composed).after s := by
  simp only [createObject] at h
  rw [except_bind_ok] at h; obtain ⟨⟨k, r'⟩, ho, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨s, hd'⟩, hi, h⟩ := h
  cases h
  have ho := mapError_ok ho
  obtain ⟨cs, x, i, hF, hk, rfl⟩ := occupyObject_ok ho
  exact ⟨cs, x, k, s, ho, hF, hk, rfl, hi, rfl⟩

private theorem vacant_setRecord (h : ObjectFacts c.kernel caller kind cs x r.slot)
    (q : QuotaRecord) : (c.kernel.table.setSlot .process caller.slot.toNat
      { cs with record := q }).slot? kind.pool r.slot.toNat = some x := by
  rw [slot?_setSlot_ne _ (Or.inl (pool_ne_process kind))]; exact h.vacant

open CapWritesLemmas in
/-- The writes of the occupation. -/
private theorem occupied_same (h : ObjectFacts c.kernel caller kind cs x r.slot) (slot : UInt64) :
    State.SameOutside (createdKeys caller r kind slot) c.state
      ({ c with kernel := objectState c.kernel caller kind cs x r.slot.toNat } :
        Composed).state := by
  let t := c.kernel.table.setSlot .process caller.slot.toNat
    { cs with record := addUse cs.record kind.item 1 }
  let u := t.setSlot kind.pool r.slot.toNat (taken (.process caller) x x.record)
  have h1 : State.SameOutside (createdKeys caller r kind slot) c.state ⟨t, c.tables, c.counts⟩ :=
    so_setSlot rfl rfl rfl (resolve_slot? h.live).1 (fun _ => ⟨rfl, rfl⟩)
      fun hk => absurd (by simp [createdKeys]) (hk rfl)
  have h2 : State.SameOutside (createdKeys caller r kind slot) ⟨t, c.tables, c.counts⟩
      ⟨u, c.tables, c.counts⟩ :=
    so_setSlot rfl rfl rfl (vacant_setRecord h _) (fun hk => absurd (by simp [createdKeys]) hk)
      fun _ => rfl
  exact so_trans h1 (so_trans h2 (so_setCounts (by simp [createdKeys])))

/-- **What a creation changes**, on every state: a call that succeeds gives a state with the
changes of `Created` and the handle of the new entry. -/
theorem created (h : createObject c caller kind slot = .ok (c', r, hd)) :
    ∃ cs x, Created c c' caller r kind slot cs x ∧
      hd = Handle.make slot.toNat (c.state.view caller slot.toNat).generation.toNat := by
  have hP := pool_ne_process kind
  obtain ⟨cs, x, k, s, -, hF, rfl, hr, hi, rfl⟩ := steps_of_ok h
  obtain ⟨-, -, -, -, -, ht, R, hp, hR⟩ := InstallLemmas.install_ok hi
  obtain ⟨rfl, hT, -, sl, q, hsl, hq, ho⟩ :=
    PlaceLemmas.placeRoot_after hp
  have hs := object_slot? hF .process caller.slot.toNat
  rw [ite_eq_right (fun e => hP e.1.symm), ite_eq_left ⟨rfl, rfl⟩] at hs
  cases hs.symm.trans hsl
  obtain ⟨hroom, rfl⟩ := charge_iff.1 hq
  have hroom := check_iff.1 hroom
  have htable : s.objects = objectTable c.kernel.table caller kind.pool r.slot.toNat cs x
      (charged cs.record kind.item) := by
    rw [ho]
    show (objectTable _ _ _ _ _ _ _).setSlot _ _ _ = _
    rw [objectTable, objectTable, take_setSlot_ne _ _ _ (Or.inl hP), setSlot_setSlot]
    rfl
  have hent : (c.state.entry? caller.slot.toNat slot.toNat).isSome = true := by
    cases h1 : c.state.entry? caller.slot.toNat slot.toNat with
    | some e => rfl
    | none =>
      have := (PlaceLemmas.checkTarget_ok (s := c.state) ht).2
      exact absurd (by rw [State.view, h1]; rfl) this
  refine ⟨cs, x, ⟨hF, hr, ht, ?_, htable, rfl, rfl, ?_, ?_⟩, hR⟩
  · cases kind <;> exact hroom
  · show s.entry? _ _ = _
    rw [CapFrameLemmas.entry?_of_tables hT]
    exact CapTableLemmas.entry?_setEntry_self _ hent
  · refine CapWritesLemmas.so_trans (occupied_same hF slot)
      (CapWritesLemmas.so_mono (fun k hk => ?_)
        (CapWritesLemmas.install_so hi))
    revert hk
    cases kind <;> simp [State.installKeys, Krepi.Spec.Capabilities.objectKey, objectKind,
      SimpleKind.kind, SimpleKind.pool, Kind.pool?, createdKeys] <;> grind

namespace Created

/-- The slots after a creation: that of the object, that of the caller with its new record, and
the others as they were. -/
theorem slot? (h : Created c c' caller r kind slot cs x) (q : Pool) (j : Nat) :
    c'.kernel.table.slot? q j =
      if q = kind.pool ∧ j = r.slot.toNat then some (taken (.process caller) x x.record)
      else if q = .process ∧ j = caller.slot.toNat then
        some { cs with record := charged cs.record kind.item }
      else c.kernel.table.slot? q j := by
  rw [h.table, objectTable, take_slot? (vacant_setRecord h.facts _),
    setSlot_slot? (resolve_slot? h.facts.live).1]

/-- The process slots after a creation. -/
theorem process (h : Created c c' caller r kind slot cs x) (j : Nat) :
    c'.kernel.table.slot? .process j =
      if j = caller.slot.toNat then some { cs with record := charged cs.record kind.item }
      else c.kernel.table.slot? .process j := by
  rw [h.slot?, ite_eq_right fun e => pool_ne_process kind e.1.symm]
  simp

/-- The capacities are kept, and with them the size of a table. -/
theorem caps (h : Created c c' caller r kind slot cs x) :
    c'.kernel.table.caps = c.kernel.table.caps := h.same.1

/-- Every other entry is as it was. -/
theorem other (h : Created c c' caller r kind slot cs x) {p i : Nat}
    (hn : ¬ (p = caller.slot.toNat ∧ i = slot.toNat)) :
    c'.state.entry? p i = c.state.entry? p i :=
  h.same.2.2.2.2.1 p i (by simpa [createdKeys] using hn)

/-- The object table stays well-formed. -/
theorem wellFormed (h : Created c c' caller r kind slot cs x) (hw : c.kernel.table.WellFormed) :
    c'.kernel.table.WellFormed := by
  obtain ⟨hs, ho⟩ := resolve_slot? h.facts.live
  rw [h.table]
  exact take_wellFormed (setRecord_wellFormed hw hs ho _) (by cases kind <;> decide)
    (vacant_setRecord h.facts _) h.facts.free _ fun _ => rfl

end Created

/-! ## The invariants and the projection -/

/-- The state after the occupation keeps the invariants of the layer, and the caller is live
in it. -/
private theorem occupied_keeps {k : Kernel} (hh : Holds c)
    (hF : ObjectFacts c.kernel caller kind cs x r.slot)
    (hk : k = objectState c.kernel caller kind cs x r.slot.toNat) :
    Holds { c with kernel := k } ∧ ({ c with kernel := k } : Composed).state.alive caller := by
  subst hk
  refine ⟨⟨occupies_keeps hh.1.1 hh.1.2 (object_occupies hF) rfl fun _ => rfl,
    ExactLemmas.exact_occupied hh.1.1 hh.2 (.trans (.setProcess (resolve_slot? hF.live).1 ?_)
      (.trans (.setOther (pool_ne_process kind) _ _) (.setCounts _ _)))⟩, _, (object_live hF).1⟩
  exact .inl (by cases kind <;> exact ⟨rfl, rfl, rfl⟩)

/-- **A creation keeps the invariants of the layer.** -/
theorem createObject_holds (hh : Holds c)
    (h : createObject c caller kind slot = .ok (c', r, hd)) : Holds c' := by
  obtain ⟨cs, x, k, s, -, hF, hk, -, hi, rfl⟩ := steps_of_ok h
  obtain ⟨hk, ha⟩ := occupied_keeps hh hF hk
  have hi := (install_installed hk.1.1.1 hk.1.2.1 ha hi).1
  have hc := ComposedEntryLemmas.after_keeps hk.1.1 hk.1.2 hi.wellFormed
    hi.holds hi.grown.objects.1
  exact ⟨hc, ExactLemmas.exact_filled hk.1.1 hc.1 hk.2 ha hi.charged hi.filledIn⟩

/-- **A creation is one step of the objects component**, the creation of the object in the ordinary
class. -/
theorem createObject_projects (hh : Holds c)
    (h : createObject c caller kind slot = .ok (c', r, hd)) :
    c.kernel.create caller kind .ordinary false = .ok c'.kernel := by
  obtain ⟨cs, x, k, s, ho, hF, hk, -, hi, rfl⟩ := steps_of_ok h
  obtain ⟨hk, ha⟩ := occupied_keeps hh hF hk
  have hi := (install_installed hk.1.1.1 hk.1.2.1 ha hi).1
  obtain ⟨h1, h2⟩ := after_fill (c := { c with kernel := k }) (s' := s) hk.1.2.2
    (PlaceLemmas.alive_lt hk.1.1.1 ha) hi.charged hi.filledIn
  rw [CapReachableLemmas.after_self] at h1 h2
  rw [h2]
  exact create_of_occupy ho h1

/-- **A creation succeeds from what its checks give**, on a state that keeps the invariants: the
facts of the object, and a vacant slot of the table of the caller. The charge of the capability
slot has no check of its own, since the invariants give room for it. -/
theorem createObject_run {i : UInt32} (hh : Holds c) (hF : ObjectFacts c.kernel caller kind cs x i)
    (ht : c.state.checkTarget caller slot.toNat = .ok ()) :
    ∃ c' hd, createObject c caller kind slot =
      .ok (c', ⟨c.kernel.table.number kind.pool, i, x.generation⟩, hd) := by
  obtain ⟨hk, ha⟩ := occupied_keeps
    (r := ⟨c.kernel.table.number kind.pool, i, x.generation⟩) hh hF rfl
  obtain ⟨s, hi, -⟩ := install_run (k := kind.kind) (rights := UInt64.ofNat (kindRights kind.kind))
    hk.1.1.1 hk.1.2.1 ha ht ⟨_, by
      rw [show objectKind kind.kind = kind.kind by cases kind <;> rfl]
      exact (object_live hF).2⟩ (by cases kind <;> decide) (by cases kind <;> decide)
    (ExactLemmas.fits_of_vacant (l := [slot.toNat]) hk.1.1 hk.1.2 hk.2 ha (by simp)
      fun j hj => by rw [List.mem_singleton.1 hj]; exact ht)
  simp only [createObject, occupyObject_eq hF, Except.mapError, ok_bind, hi]
  exact ⟨_, _, rfl⟩

/-! ## The steps of the layer -/

/-- A step `create_endpoint` or `create_notification` of the layer keeps its invariants. -/
theorem createEndpoint_step (hh : Holds c) (h : StepBy .createEndpoint c c') : Holds c' := by
  obtain ⟨a, ha, h⟩ := h
  cases a <;> cases ha
  simp only [apply] at h
  split at h
  · obtain ⟨⟨r, hd⟩, h⟩ := ComposedEntryLemmas.map_ok
      (Option.some.inj h)
    exact createObject_holds hh h
  · cases h

@[inherit_doc createEndpoint_step]
theorem createNotification_step (hh : Holds c) (h : StepBy .createNotification c c') :
    Holds c' := by
  obtain ⟨a, ha, h⟩ := h
  cases a <;> cases ha
  simp only [apply] at h
  split at h
  · obtain ⟨⟨r, hd⟩, h⟩ := ComposedEntryLemmas.map_ok
      (Option.some.inj h)
    exact createObject_holds hh h
  · cases h

end Krepi.Proofs.Creation.CreateLayerLemmas
