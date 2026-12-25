module

public import Krepi.Proofs.Creation.CreateLayerLemmas
public import Krepi.SpecProperties.Creation.Align
public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.Creation.StagingRowLemmas
import Krepi.Proofs.Creation.ThreadLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas

/-!
# Creation: `create_endpoint` and `create_notification`

The two entries that create one object, on the state of the component. A call that succeeds
gives the state `made s caps b`, with another layer of the first capabilities and other bound
threads (`Made`, `createEndpoint_ok`, `createNotification_ok`). From this result:

- the eight invariants of the state (`createEndpoint_holds`, `createNotification_holds`) and
  the four of the layer (`createEndpoint_caps`, `createNotification_caps`);
- the steps of the layers below (`createEndpoint_projects`, `createNotification_projects`);
- the charges and the first capability (`createEndpoint_charged`,
  `createNotification_charged`);
- the write set (`createEndpoint_writes`, `createNotification_writes`);
- the order of the errors (`createEndpoint_errors`, `createNotification_errors`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.CreateLemmas

open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed Found)
open Krepi.Spec.Creation.FirstCaps (createObject)
open Krepi.Spec.Objects (Kind ObjectRef SimpleKind Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Objects (except_bind_ok)
open Krepi.Proofs.Creation.CreateLayerLemmas Krepi.Proofs.Creation.LinkLemmas
open Krepi.Proofs.Creation.OccupyLemmas Krepi.Proofs.Creation.OccupyStepLemmas

/-! ## The result of a call -/

/-- The state `s` with the layer `caps` of the first capabilities and the bound threads `b`. -/
def made (s : State) (caps : Composed) (b : List (Option ObjectRef)) : State :=
  { s with core := { s.core with caps := caps, bound := b } }

/-- `caps` and `b` are what a creation of the object `r` of the kind `kind` by `caller` with its
first capability in slot `slot` gives in `s`, with the handle `h`: only the slot of an endpoint has
another bound thread. -/
structure Made (s : State) (caps : Composed) (b : List (Option ObjectRef)) (caller : ObjectRef)
    (kind : SimpleKind) (slot h : UInt64) (r : ObjectRef) : Prop where
  layer : createObject s.core.caps caller kind slot = .ok (caps, r, h)
  length : b.length = s.core.bound.length
  bound : ∀ i, (kind = .endpoint → i ≠ r.slot.toNat) → b[i]? = s.core.bound[i]?

variable {s s' : State} {caps : Composed} {b : List (Option ObjectRef)} {caller r : ObjectRef}
  {kind : SimpleKind} {create thread slot h : UInt64}

private theorem map_ok {α β ε : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem makeObject_ok {c c' : Core} (e : c.makeObject caller kind slot = .ok (c', r, h)) :
    ∃ caps, createObject c.caps caller kind slot = .ok (caps, r, h) ∧ c' = { c with caps } := by
  unfold Core.makeObject at e
  cases hc : createObject c.caps caller kind slot with
  | error e' => rw [hc] at e; cases e
  | ok x => rw [hc] at e; cases e; exact ⟨_, rfl, rfl⟩

/-- **The result of `create_endpoint`**, on every state: the thread that the checks found is the
bound thread of the new endpoint. -/
theorem createEndpoint_ok
    (e : s.createEndpoint caller create thread slot false = .ok (s', h)) :
    ∃ caps f r, s.core.createEndpointChecks caller create thread slot = .ok f ∧
      Made s caps (s.core.bound.set r.slot.toNat (some f.object)) caller .endpoint slot h r ∧
      s' = made s caps (s.core.bound.set r.slot.toNat (some f.object)) := by
  obtain ⟨⟨core, h'⟩, e, he⟩ := map_ok e
  cases he
  unfold Core.createEndpoint at e
  obtain ⟨f, hf, e⟩ := except_bind_ok.1 e
  obtain ⟨⟨c', r, h''⟩, hm, e⟩ := except_bind_ok.1 e
  obtain ⟨caps, hc, rfl⟩ := makeObject_ok hm
  change Except.ok _ = Except.ok _ at e
  cases e
  exact ⟨caps, f, r, hf, ⟨hc, List.length_set, fun i hi =>
    List.getElem?_set_ne (Ne.symm (hi rfl))⟩, rfl⟩

/-- **The result of `create_notification`**, on every state. -/
theorem createNotification_ok
    (e : s.createNotification caller create slot false = .ok (s', h)) :
    ∃ caps r, Made s caps s.core.bound caller .notification slot h r ∧
      s' = made s caps s.core.bound := by
  obtain ⟨⟨core, h'⟩, e, he⟩ := map_ok e
  cases he
  unfold Core.createNotification at e
  obtain ⟨-, -, e⟩ := except_bind_ok.1 e
  obtain ⟨⟨c', r, h''⟩, hm, e⟩ := except_bind_ok.1 e
  obtain ⟨caps, hc, rfl⟩ := makeObject_ok hm
  change Except.ok _ = Except.ok _ at e
  cases e
  exact ⟨caps, r, ⟨hc, rfl, fun _ _ => rfl⟩, rfl⟩

/-- Once a process is live the root has booted. -/
theorem booted_of_live {cs : Slot} (hp : s.PoolsAgree)
    (hl : s.core.table.resolve caller .process = .ok cs) : s.core.caps.kernel.booted = true := by
  refine (Bool.or_eq_true _ _ ▸ hp.2.2.2.2.2.1).resolve_right fun hu => ?_
  have h := (objectAt_of_resolve hl rfl).1
  rw [(objectAt_of_unused hu _).1] at h
  cases h

/-! ## The invariants -/

section Holds

variable {cs x : Slot}

private theorem sameObjects (hC : Created s.core.caps caps caller r kind slot cs x)
    (b : List (Option ObjectRef)) : SameObjects s.core (made s caps b).core := by
  refine .of_slots hC.caps hC.same.2.1 fun q hq i => ?_
  have hqk : q ≠ kind.pool := by rcases hq with rfl | rfl <;> cases kind <;> decide
  show (caps.kernel.table.slot? q i).map _ = (s.core.caps.kernel.table.slot? q i).map _
  rw [hC.slot?, ite_eq_right fun e => hqk e.1]
  split
  · rename_i e
    rw [e.1, e.2, (resolve_slot? hC.facts.live).1]; rfl
  · rfl

/-- A capability that a live process has stays in its slot: the slot that a creation fills was
vacant. -/
private theorem names_kept (hC : Created s.core.caps caps caller r kind slot cs x) {i : Nat}
    {p o : ObjectRef} (hp : s.core.objectAt .process i = some p) {j : UInt64} {k : Kind}
    (hn : s.core.names p j k o = true) : (made s caps b).core.names p j k o = true := by
  have hv : caps.state.view p j.toNat = s.core.caps.state.view p j.toNat := by
    by_cases e : p.slot.toNat = caller.slot.toNat ∧ j.toNat = slot.toNat
    · have hc := (objectAt_of_resolve (c := s.core) hC.facts.live rfl).1
      rw [← e.1, (slot_of_objectAt hp).1, hp] at hc
      cases hc
      have hf := (PlaceLemmas.checkTarget_ok hC.target).1
      simp only [Core.names, Bool.and_eq_true, beq_iff_eq] at hn
      rw [← e.2, Krepi.Spec.Capabilities.Entry.filled, hn.1.1] at hf
      cases hf
    · unfold Krepi.Spec.Capabilities.State.view; rw [hC.other e]
  unfold Core.names at hn ⊢
  rw [show (made s caps b).core.caps.state.view p j.toNat = _ from hv]
  exact hn

private theorem cursorSettled (hC : Created s.core.caps caps caller r kind slot cs x) {i : Nat}
    (old : s.cursorSettled i = true) : (made s caps b).cursorSettled i = true := by
  have hso := sameObjects hC b
  have e1 : (made s caps b).records = s.records := rfl
  have e2 : (made s caps b).limits = s.limits := rfl
  have e3 (p) : (made s caps b).core.threadOf p = s.core.threadOf p := rfl
  have e4 (i) : (made s caps b).core.linksAt i = s.core.linksAt i := rfl
  have e5 : (made s caps b).core.contexts = s.core.contexts := rfl
  unfold State.cursorSettled at old ⊢
  simp only [e1, e2, e3, e4, e5, fun i => (hso.process i).1, fun i => (hso.process i).2,
    fun i => (hso.thread i).1]
  rcases hk : (s.records.getD i .empty).cursor with _ | k
  · rfl
  rcases ho : s.core.objectAt .process i with _ | p
  · simp only [hk, ho] at old
    cases old
  simp only [hk, ho] at old ⊢
  rcases hr : k.root with _ | root <;> rcases ht : (s.records.getD i .empty).staged with _ | t <;>
    simp only [hr, ht] at old ⊢ <;> try exact old
  simp only [Bool.and_eq_true] at old ⊢
  refine ⟨old.1, ⟨old.2.1.1, names_kept hC ho old.2.1.2⟩, ?_⟩
  obtain ⟨j, hj, h1⟩ := (Option.any_eq_true _ _).1 old.2.2
  obtain ⟨u, hu, h2⟩ := (Option.any_eq_true _ _).1 h1
  exact (Option.any_eq_true _ _).2 ⟨j, hj, (Option.any_eq_true _ _).2 ⟨u, hu, names_kept hC ho h2⟩⟩

end Holds

/-- **A creation of an object keeps the eight invariants.** -/
theorem made_holds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (hm : Made s caps b caller kind slot h r) : (made s caps b).Holds := by
  obtain ⟨cs, x, hC, -⟩ := created hm.layer
  have hso := sameObjects hC b
  have hcap (q) : (made s caps b).core.table.capacity q = s.core.table.capacity q := by
    show caps.kernel.table.capacity q = _
    rw [Krepi.Spec.Objects.ObjectTable.capacity, hC.caps]; rfl
  have hslots : (made s caps b).core.caps.state.slots = s.core.caps.state.slots := by
    show caps.kernel.table.caps.record.capabilitySlots.toNat = _
    rw [hC.caps]; rfl
  have hthread : caps.kernel.table.pools.thread = s.core.caps.kernel.table.pools.thread := by
    have hk : kind.pool ≠ .thread := by cases kind <;> decide
    rw [hC.table]
    exact (((LedgerLemmas.sameThreads_setCounts _ hk _).trans
      (LedgerLemmas.sameThreads_setSlot _ hk _ _)).trans
      (LedgerLemmas.sameThreads_setSlot _ (by decide) _ _)).pool
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hv, hd, hw, ⟨hc, hj⟩, hl, ht, hp⟩ := hs
  refine ⟨⟨⟨hC.wellFormed h1.1, (createObject_holds hf hm.layer).1.1.2, ?_⟩, h2, ?_, ?_, ?_, h6, h7,
    ?_⟩, fun i hi => ?_, hd, hw, ⟨fun i hi => cursorSettled hC (hc i hi), fun j hi => ?_⟩,
    fun i hi => (hso.linked rfl rfl rfl i).1.trans (hl i hi),
    ThreadLemmas.threadsPaired_of_same hso rfl rfl rfl (fun _ _ => rfl) rfl ht,
    hp.1, hp.2.1.trans hC.caps.symm, hp.2.2.1.trans hC.same.2.1.symm, hp.2.2.2.1.trans hthread.symm,
    hp.2.2.2.2.1.trans hC.booted.symm, ?_, fun i hi => ?_⟩
  · show caps.kernel.booted = false → caps.kernel.rootStart = _
    rw [hC.booted, hC.rootStart]; exact h1.2.2
  · rw [hcap]; exact h3
  · rw [hcap]; exact h4
  · rw [hcap]; exact hm.length.trans h5
  · rw [hslots]; exact h8
  · rw [(hso.process i).1]; exact hv i hi
  · rw [(hso.thread j).1]; exact hj j hi
  · show (caps.kernel.booted || _) = true
    rw [hC.booted, booted_of_live hp hC.facts.live]; rfl
  · have old := hp.2.2.2.2.2.2 i hi
    unfold Core.spaceHeld at old ⊢
    rw [(hso.process i).1]; exact old

private theorem step_endpoint (e : StepBy .createEndpoint s s') :
    ∃ caps b caller slot h r, Made s caps b caller .endpoint slot h r ∧ s' = made s caps b := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  obtain ⟨⟨_, h⟩, e', rfl⟩ := map_ok e
  obtain ⟨caps, f, r, -, hm, he⟩ := createEndpoint_ok e'
  exact ⟨caps, _, _, _, h, r, hm, he⟩

private theorem step_notification (e : StepBy .createNotification s s') :
    ∃ caps b caller slot h r, Made s caps b caller .notification slot h r ∧
      s' = made s caps b := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  obtain ⟨⟨_, h⟩, e', rfl⟩ := map_ok e
  obtain ⟨caps, r, hm, he⟩ := createNotification_ok e'
  exact ⟨caps, _, _, _, h, r, hm, he⟩

/-- `create_endpoint` keeps the eight invariants of the state. -/
theorem createEndpoint_holds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : StepBy .createEndpoint s s') : s'.Holds := by
  obtain ⟨caps, b, caller, slot, h, r, hm, rfl⟩ := step_endpoint e
  exact made_holds hf hs hm

/-- `create_notification` keeps the eight invariants of the state. -/
theorem createNotification_holds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : StepBy .createNotification s s') : s'.Holds := by
  obtain ⟨caps, b, caller, slot, h, r, hm, rfl⟩ := step_notification e
  exact made_holds hf hs hm

/-- `create_endpoint` keeps the four invariants of the layer of the first capabilities. -/
theorem createEndpoint_caps (hf : FirstCaps.Holds s.core.caps)
    (e : StepBy .createEndpoint s s') : FirstCaps.Holds s'.core.caps := by
  obtain ⟨caps, b, caller, slot, h, r, hm, rfl⟩ := step_endpoint e
  exact createObject_holds hf hm.layer

/-- `create_notification` keeps the four invariants of the layer of the first capabilities. -/
theorem createNotification_caps (hf : FirstCaps.Holds s.core.caps)
    (e : StepBy .createNotification s s') : FirstCaps.Holds s'.core.caps := by
  obtain ⟨caps, b, caller, slot, h, r, hm, rfl⟩ := step_notification e
  exact createObject_holds hf hm.layer

/-! ## The steps of the layers below -/

private theorem made_projects (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (hm : Made s caps b caller kind slot h r) :
    s.core.caps.kernel.booted = true ∧
      s.core.caps.kernel.apply (.create caller kind .ordinary false) = some (.ok caps.kernel) := by
  obtain ⟨cs, x, hC, -⟩ := created hm.layer
  have hb := booted_of_live hs.2.2.2.2.2.2.2 hC.facts.live
  refine ⟨hb, ?_⟩
  show (if _ then _ else _) = _
  rw [ite_eq_left hb, createObject_projects hf hm.layer]

/-- `create_endpoint` is one creation of the two layers below. -/
theorem createEndpoint_projects : CreateEndpointProjects := by
  intro s s' caller create thread slot h hf hs e
  obtain ⟨caps, f, r, -, hm, rfl⟩ := createEndpoint_ok e
  obtain ⟨hb, hp⟩ := made_projects hf hs hm
  refine ⟨hp, ?_⟩
  show (if _ then _ else _) = _
  rw [ite_eq_left hb, hm.layer]; rfl

/-- `create_notification` is one creation of the two layers below. -/
theorem createNotification_projects : CreateNotificationProjects := by
  intro s s' caller create slot h hf hs e
  obtain ⟨caps, r, hm, rfl⟩ := createNotification_ok e
  obtain ⟨hb, hp⟩ := made_projects hf hs hm
  refine ⟨hp, ?_⟩
  show (if _ then _ else _) = _
  rw [ite_eq_left hb, hm.layer]; rfl

/-! ## The charges and the first capability -/

/-- **A creation charges the object and one capability slot**, and its first capability has every
right of the kind. -/
theorem made_charged (hf : FirstCaps.Holds s.core.caps)
    (hm : Made s caps b caller kind slot h r) :
    ObjectCharged s.core (made s caps b).core caller kind.pool kind.kind kind.item slot h := by
  obtain ⟨cs, x, hC, rfl⟩ := created hm.layer
  obtain ⟨hsl, ho⟩ := resolve_slot? hC.facts.live
  have hw := hf.1.1.1
  have hlt := InstallEffectLemmas.target_lt hw hC.target
  have hgen : (s.core.caps.state.view caller slot.toNat).generation.toNat ≤ 2 ^ 48 - 1 := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (CapTableLemmas.entry?_isSome_of_lt hw
      (PlaceLemmas.alive_lt hw ⟨cs, hC.facts.live⟩) hlt)
    exact (PlaceLemmas.view_generation hw he).2
  have hslot := Nat.lt_of_lt_of_le hlt (CapTableLemmas.slots_le hw)
  have hobj := objectAt_of_slot (c := (made s caps b).core) (o := .process caller)
    ((hC.slot? kind.pool r.slot.toNat).trans (ite_eq_left ⟨rfl, rfl⟩)) rfl
  have href : some r = (made s caps b).core.objectAt kind.pool r.slot.toNat := by
    rw [hobj.1, hC.ref]
    simp only [taken, UInt32.ofNat_toNat]
    rw [show (made s caps b).core.table.number kind.pool = s.core.caps.kernel.table.number kind.pool
      by show caps.kernel.table.number _ = _
         unfold Krepi.Spec.Objects.ObjectTable.number Krepi.Spec.Objects.ObjectTable.numberNat
         rw [show caps.kernel.table.first = _ from hC.same.2.1]; rfl]
  refine ⟨fun i _ => ?_, hC.same.2.2.2.2.2.2.2.2 (by simp [createdKeys]), _, hC.entry, ?_, ?_,
    href.symm, hobj.2, _, hC.entry, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h1 : quotaOf (made s caps b).core caller i = (charged cs.record kind.item).get i := by
      show ((caps.kernel.table.slot? .process caller.slot.toNat).map _).getD _ = _
      rw [hC.process, ite_eq_left rfl]; rfl
    have h2 : quotaOf s.core caller i = cs.record.get i := by
      show ((s.core.caps.kernel.table.slot? .process caller.slot.toNat).map _).getD _ = _
      rw [hsl]; rfl
    obtain ⟨g1, g2, g3⟩ := charged_get hC.facts.quota hC.room i
    simp only [h1, h2, amounts, g1, g2, g3]
    split <;> rfl
  · show (UInt64.ofNat _).toNat =
      65536 * (s.core.caps.state.view caller slot.toNat).generation.toNat + slot.toNat
    rw [UInt64.toNat_ofNat', Krepi.Spec.Capabilities.HANDLE_SLOTS]
    omega
  · show (s.core.caps.kernel.table.slot? kind.pool r.slot.toNat).any _ = true
    rw [hC.facts.vacant]; exact hC.facts.free
  · cases kind <;> rfl

/-- The part of `CreationCharged` on `create_endpoint`. -/
theorem createEndpoint_charged (s s' : State) (caller : ObjectRef) (create thread slot h : UInt64)
    (hf : FirstCaps.Holds s.core.caps) (_ : s.Holds)
    (e : s.createEndpoint caller create thread slot false = .ok (s', h)) :
    ObjectCharged s.core s'.core caller .endpoint .endpoint .endpoints slot h := by
  obtain ⟨caps, f, r, -, hm, rfl⟩ := createEndpoint_ok e
  exact made_charged hf hm

/-- The part of `CreationCharged` on `create_notification`. -/
theorem createNotification_charged (s s' : State) (caller : ObjectRef) (create slot h : UInt64)
    (hf : FirstCaps.Holds s.core.caps) (_ : s.Holds)
    (e : s.createNotification caller create slot false = .ok (s', h)) :
    ObjectCharged s.core s'.core caller .notification .notification .notifications slot h := by
  obtain ⟨caps, r, hm, rfl⟩ := createNotification_ok e
  exact made_charged hf hm

/-! ## The write set -/

/-- **A creation writes four items.** -/
theorem made_writes (hm : Made s caps b caller kind slot h r) :
    State.SameOutside (s.core.createKeys caller kind slot) s (made s caps b) ∧
      (s.core.createKeys caller kind slot).Nodup ∧
      (s.core.createKeys caller kind slot).length = 4 := by
  obtain ⟨cs, x, hC, -⟩ := created hm.layer
  have hk : s.core.createKeys caller kind slot = [.slot kind.pool r.slot.toNat, .counts kind.pool,
      .slot .process caller.slot.toNat, .entry caller.slot.toNat slot.toNat] := by
    unfold Core.createKeys Core.choosePool
    rw [show s.core.table.choose (s.core.table.number kind.pool) .ordinary = .ok r.slot from
      hC.facts.choice]
    rfl
  have hq := pool_ne_process kind
  have hK : Key.capsKeys [.slot kind.pool r.slot.toNat, .counts kind.pool,
      .slot .process caller.slot.toNat, .entry caller.slot.toNat slot.toNat] =
        createdKeys caller r kind slot := by cases kind <;> rfl
  rw [hk]
  refine ⟨⟨⟨by rw [hK]; exact hC.same,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun i hi => hm.bound i fun hk hir => ?_, rfl, rfl, rfl, rfl, rfl, rfl, hm.length,
    fun _ => rfl⟩, rfl, fun _ _ => rfl, rfl, rfl⟩, by simp [hq], rfl⟩
  subst hk hir
  exact hi (by simp [SimpleKind.pool])

/-- The part of `WritesWithinKeys` on `create_endpoint`. -/
theorem createEndpoint_writes (s s' : State) (caller : ObjectRef) (create thread slot h : UInt64)
    (e : s.createEndpoint caller create thread slot false = .ok (s', h)) :
    let keys := s.core.createKeys caller .endpoint slot
    State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length = 4 ∧
      s' = { s with core.caps := s'.core.caps, core.bound := s'.core.bound } := by
  obtain ⟨caps, f, r, -, hm, rfl⟩ := createEndpoint_ok e
  obtain ⟨h1, h2, h3⟩ := made_writes hm
  exact ⟨h1, h2, h3, rfl⟩

/-- The part of `WritesWithinKeys` on `create_notification`. -/
theorem createNotification_writes (s s' : State) (caller : ObjectRef) (create slot h : UInt64)
    (e : s.createNotification caller create slot false = .ok (s', h)) :
    let keys := s.core.createKeys caller .notification slot
    State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length = 4 ∧
      s' = { s with core.caps := s'.core.caps } := by
  obtain ⟨caps, r, hm, rfl⟩ := createNotification_ok e
  obtain ⟨h1, h2, h3⟩ := made_writes hm
  exact ⟨h1, h2, h3, rfl⟩

/-! ## The order of the errors -/

open Krepi.Proofs.Creation.RowLemmas Krepi.Proofs.Creation.StagingRowLemmas

/-- The write phase succeeds after the checks of an object. -/
private theorem makeObject_run (hf : FirstCaps.Holds s.core.caps) {sl : Slot} {i : UInt32}
    (hc : ObjectChecked s.core caller kind slot sl i) :
    ∃ x, s.core.makeObject caller kind slot = .ok x := by
  obtain ⟨x, hx, hfree⟩ := choose_slot hc.choice
  obtain ⟨caps, h, he⟩ := createObject_run hf ⟨hc.live, hc.choice, hx, hfree, hc.quota⟩ hc.target
  exact ⟨_, by unfold Core.makeObject; rw [he]; rfl⟩

/-- The part of `ErrorsAsListed` on `create_endpoint`. -/
theorem createEndpoint_errors (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (caller : ObjectRef) (create thread slot : UInt64) (e : Error) :
    s.createEndpoint caller create thread slot false = .error e ↔
      firstBroken (createEndpointTable s caller create thread slot) = some e := by
  refine Follows.error_iff (P := fun _ => True) (Follows.map (P := fun _ => True)
    ((createEndpointChecks_follows hs.1.1.1 caller create thread slot).last fun f _ hc =>
      follows_total ?_) fun _ _ => trivial)
  obtain ⟨-, -, sl, i, hc⟩ := hc
  obtain ⟨x, hx⟩ := makeObject_run hf hc
  rw [hx]
  exact ⟨_, rfl, trivial⟩

/-- The part of `ErrorsAsListed` on `create_notification`. -/
theorem createNotification_errors (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (caller : ObjectRef) (create slot : UInt64) (e : Error) :
    s.createNotification caller create slot false = .error e ↔
      firstBroken (createNotificationTable s caller create slot) = some e := by
  refine Follows.error_iff (P := fun _ => True) (Follows.map (P := fun _ => True)
    ((createNotificationChecks_follows hs.1.1.1 caller create slot).last fun _ _ hc =>
      follows_total ?_) fun _ _ => trivial)
  obtain ⟨sl, i, hc⟩ := hc
  obtain ⟨x, hx⟩ := makeObject_run hf hc
  rw [hx]
  exact ⟨_, rfl, trivial⟩

end Krepi.Proofs.Creation.CreateLemmas
