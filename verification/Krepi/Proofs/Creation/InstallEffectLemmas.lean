module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Creation.Errors
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
public import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
public import Krepi.Proofs.Capabilities.PlaceLemmas
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
public import Krepi.Proofs.Capabilities.InstallLemmas

/-!
# Creation: the effect of an installation

What `Tables::install` does to a state of the capabilities component whose
target slot is vacant and whose charge fits, and the facts on such steps that
the copies of the initial capabilities share with it:

- `Charged` and `Fits`: the ordinary charge of a number of capability slots to
  the record of one process slot, how such charges add up, and when they
  succeed;
- the fields of an entry, its view and the check of a target without the three links
  that a new child changes (`unlinked_eq`, `view_unlinked`, `checkTarget_unlinked`),
  the slots that can take a capability (`target_lt`, `target_new`), and the checks of
  a resolution as conditions on the entry (`resolve_iff`);
- `Grown`: a state after some fills of empty slots and changes of the three
  links that a new child changes; every handle that resolved before resolves
  after it to the same slot (`Grown.resolve`);
- `place_run` and `install_eq`: the state of `place` and of `install` in closed
  form, when their checks passed;
- `Installed`: what an installation changes, and that it changes nothing else
  (`install_installed`, `install_run`), with the resolution of the new handle
  (`Installed.source`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.InstallEffectLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef Pool Slot QuotaRecord)
open Krepi.SpecProperties.Creation (unlinked)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapLinkLemmas
open Krepi.Proofs.Capabilities.CapFillLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas Krepi.Proofs.Capabilities.PlaceLinkLemmas
open Krepi.Proofs.Capabilities.PlaceChildLemmas (fresh_of_live refsFresh_of_live)
open Krepi.Proofs.Capabilities.CloseLemmas Krepi.Proofs.Capabilities.InstallLemmas

/-! ## Charges of capability slots -/

/-- `s'` has the object table of `s` after the ordinary charge of `n`
capability slots to the record of process slot `p`. -/
def Charged (s s' : State) (p n : Nat) : Prop :=
  ∃ sl r, s.objects.slot? .process p = some sl ∧
    sl.record.charge .capabilitySlots (UInt64.ofNat n) .ordinary = .ok r ∧
    s'.objects = s.objects.setSlot .process p { sl with record := r }

/-- `n` more capability slots are within the limit of the record of process
slot `p`. -/
def Fits (s : State) (p n : Nat) : Prop :=
  ∃ sl, s.objects.slot? .process p = some sl ∧
    (sl.record.get .capabilitySlots).ordinary.toNat + n ≤
      (sl.record.get .capabilitySlots).limit.toNat

private theorem toNat_ofNat64 (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

/-- What fits also fits for fewer capability slots. -/
theorem Fits.mono {s : State} {p n m : Nat} (h : Fits s p n) (hm : m ≤ n) : Fits s p m :=
  h.imp fun _ h => ⟨h.1, Nat.le_trans (Nat.add_le_add_left hm _) h.2⟩

/-- Charges within the limit succeed. -/
theorem Fits.charge {s : State} {p n : Nat} (h : Fits s p n) :
    ∃ sl r, s.objects.slot? .process p = some sl ∧
      sl.record.charge .capabilitySlots (UInt64.ofNat n) .ordinary = .ok r := by
  obtain ⟨sl, hs, hl⟩ := h
  have := UInt64.toNat_lt (sl.record.get .capabilitySlots).limit
  exact ⟨sl, _, hs, charge_ordinary_ok.2 ⟨by rw [toNat_ofNat64]; omega, rfl⟩⟩

/-- A charge leaves every slot of the object table but its record, so that
every reference resolves as before. -/
theorem Charged.sameSlots {s s' : State} {p n : Nat} (h : Charged s s' p n) :
    SameSlots s.objects s'.objects := by
  obtain ⟨sl, r, hs, -, ho⟩ := h
  rw [ho]; exact sameSlots_setRecord hs r

private theorem set_set (r : QuotaRecord) (a b : Krepi.Spec.Objects.ItemQuota) :
    (r.set .capabilitySlots a).set .capabilitySlots b = r.set .capabilitySlots b := rfl

private theorem set_get (r : QuotaRecord) :
    r.set .capabilitySlots (r.get .capabilitySlots) = r := rfl

/-- A state is its own state after the charge of 0 capability slots, when the usage
of the process slot is within its limit. -/
theorem Charged.refl {s : State} {p : Nat} (h : Fits s p 0) : Charged s s p 0 := by
  obtain ⟨sl, r, hs, hr⟩ := h.charge
  refine ⟨sl, r, hs, hr, ?_⟩
  have h1 : r = sl.record := by
    rw [(charge_ordinary_ok.1 hr).2]
    have h0 : (sl.record.get .capabilitySlots).ordinary + UInt64.ofNat 0 =
        (sl.record.get .capabilitySlots).ordinary := UInt64.add_zero _
    rw [h0]; exact set_get _
  rw [h1]; exact (setSlot_of_slot? hs).symm

/-- Two charges to one record are one charge of their sum. -/
theorem Charged.trans {s t u : State} {p n m : Nat} (h : Charged s t p n) (h' : Charged t u p m) :
    Charged s u p (n + m) := by
  obtain ⟨sl, r, hs, hr, ho⟩ := h
  obtain ⟨sl', r', hs', hr', ho'⟩ := h'
  rw [ho, slot?_setSlot_self _ (by simp [hs])] at hs'
  cases hs'
  obtain ⟨h1, h2⟩ := charge_ordinary_ok.1 hr
  obtain ⟨h3, h4⟩ := charge_ordinary_ok.1 hr'
  simp only [h2, quota_get_set_self] at h3 h4
  have hl := UInt64.toNat_lt (sl.record.get .capabilitySlots).limit
  rw [UInt64.toNat_add] at h3
  simp only [toNat_ofNat64] at h1 h3
  refine ⟨sl, r', hs, charge_ordinary_ok.2 ⟨?_, ?_⟩, ?_⟩
  · rw [toNat_ofNat64]; omega
  · rw [h4, set_set, UInt64.ofNat_add, UInt64.add_assoc]
  · rw [ho', ho, setSlot_setSlot]

/-- What fits after a charge, from what fits before it. -/
theorem Charged.fits {s t : State} {p n m : Nat} (h : Charged s t p n) (hf : Fits s p (n + m)) :
    Fits t p m := by
  obtain ⟨sl, r, hs, hr, ho⟩ := h
  obtain ⟨sl', hs', hl⟩ := hf
  rw [hs] at hs'; cases hs'
  obtain ⟨h1, h2, h3⟩ := charge_get hr .capabilitySlots
  have hlt := UInt64.toNat_lt (sl.record.get .capabilitySlots).limit
  refine ⟨{ sl with record := r }, by rw [ho, slot?_setSlot_self _ (by simp [hs])], ?_⟩
  simp only [and_self, ite_true, toNat_ofNat64] at h3
  simp only [h1, h3]
  omega

/-- A charge of fewer than $2^{64}$ capability slots was within the limit. -/
theorem Charged.toFits {s t : State} {p n : Nat} (h : Charged s t p n) (hn : n < 2 ^ 64) :
    Fits s p n := by
  obtain ⟨sl, r, hs, hr, -⟩ := h
  have h1 := (charge_ordinary_ok.1 hr).1
  rw [toNat_ofNat64, Nat.mod_eq_of_lt hn] at h1
  exact ⟨sl, hs, h1⟩

/-! ## Entries without the links that a new child changes -/

/-- The fields that two entries share when they are equal without the three
links that a new child changes. -/
theorem unlinked_eq {e e' : Entry} (h : unlinked e' = unlinked e) :
    e'.state = e.state ∧ e'.generation = e.generation ∧ e'.epoch = e.epoch ∧ e'.kind = e.kind ∧
      e'.rights = e.rights ∧ e'.revocation = e.revocation ∧ e'.object = e.object ∧
      e'.badge = e.badge ∧ e'.moving = e.moving ∧ e'.path = e.path ∧ e'.previous = e.previous := by
  simp only [unlinked, Entry.mk.injEq, and_true] at h
  exact h

/-- The links say nothing on whether an entry is filled. -/
theorem unlinked_filled {e e' : Entry} (h : unlinked e' = unlinked e) : e'.filled = e.filled := by
  unfold Entry.filled; rw [(unlinked_eq h).1]

/-- Entries of a slot that are equal without these links give a process views of the
slot that are equal without them. -/
theorem view_unlinked {s s' : State} {proc : ObjectRef} {i : Nat}
    (h : (s'.entry? proc.slot.toNat i).map unlinked = (s.entry? proc.slot.toNat i).map unlinked) :
    unlinked (s'.view proc i) = unlinked (s.view proc i) := by
  unfold State.view
  cases h1 : s.entry? proc.slot.toNat i <;> cases h2 : s'.entry? proc.slot.toNat i <;>
    rw [h1, h2] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · simp only [Option.map_some, Option.some.injEq] at h
    simp only [(unlinked_eq h).2.2.1]
    split
    · exact h
    · rfl

/-- The check of a target slot reads no link. -/
theorem checkTarget_unlinked {s s' : State} {proc : ObjectRef} {i : Nat}
    (h : (s'.entry? proc.slot.toNat i).map unlinked = (s.entry? proc.slot.toNat i).map unlinked) :
    s'.checkTarget proc i = s.checkTarget proc i := by
  have hv := view_unlinked h
  simp only [State.checkTarget, unlinked_filled hv, (unlinked_eq hv).1]

/-- A slot that can take a capability is a slot of the tables. -/
theorem target_lt {s : State} (hw : s.WellFormed) {proc : ObjectRef} {i : Nat}
    (h : s.checkTarget proc i = .ok ()) : i < s.slots := by
  cases h1 : s.entry? proc.slot.toNat i with
  | some e => exact (entry?_lt hw h1).2
  | none =>
    have := (checkTarget_ok h).2
    simp [State.view, h1, Entry.cleared] at this

/-- A slot whose entry has the epoch of another process can take a capability,
at generation 1: every slot of the table of a new process. -/
theorem target_new {s : State} {proc : ObjectRef} {i : Nat} {e : Entry}
    (h : s.entry? proc.slot.toNat i = some e) (he : e.epoch ≠ proc.generation) :
    s.checkTarget proc i = .ok () ∧ (s.view proc i).generation = 1 := by
  have hv : s.view proc i = .cleared .empty 1 proc.generation := by rw [view_eq h]; simp [he]
  unfold State.checkTarget
  rw [hv]
  exact ⟨rfl, rfl⟩

/-! ## The resolution of a handle -/

/-- A resolution whose other checks pass fails exactly when the kind is another
one or an ancestor is marked. -/
private theorem resolve_run {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks} {e : Entry}
    (he : s.view caller (Handle.slot hd) = e) (h1 : Handle.slot hd < s.slots)
    (h2 : e.state = .usable) (h3 : e.generation.toNat = Handle.generation hd)
    (h4 : c.object = true → ∃ x, s.objects.resolve e.object (objectKind e.kind) = .ok x)
    (h5 : Rights.holds e.rights.toNat c.rights = true)
    (h6 : c.continuing = false → e.revocation = .clear) (h7 : e.moving.isNone = true) :
    s.resolveHandle caller hd c = if c.kind.any (· != e.kind) then .error .wrongType
      else if s.markedAncestor e.path then .error .revocationPending
      else .ok (Handle.slot hd, e) := by
  have h6' : (e.revocation == .removing && !c.continuing) = false := by
    cases hc : c.continuing <;> simp [h6, hc]
  unfold State.resolveHandle
  simp only [he, Nat.not_le.2 h1, h2, h3, h5, h6', h7, ite_false, bne_self_eq_false,
    Bool.false_eq_true, Bool.not_true, Bool.false_or]
  split
  · rfl
  · cases ho : c.object
    · simp only [Bool.false_eq_true, ite_false]
      split <;> rfl
    · obtain ⟨x, hx⟩ := h4 ho
      simp only [hx]
      split <;> rfl

/-- The checks of a resolution, each as a condition on the entry that the
caller sees in the slot of the handle. -/
theorem resolve_iff {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks} {i : Nat}
    {e : Entry} : s.resolveHandle caller hd c = .ok (i, e) ↔
      i = Handle.slot hd ∧ s.view caller (Handle.slot hd) = e ∧ Handle.slot hd < s.slots ∧
        e.state = .usable ∧ e.generation.toNat = Handle.generation hd ∧
        (c.object = true → ∃ x, s.objects.resolve e.object (objectKind e.kind) = .ok x) ∧
        Rights.holds e.rights.toNat c.rights = true ∧
        (c.continuing = false → e.revocation = .clear) ∧ e.moving.isNone = true ∧
        c.kind.any (· != e.kind) = false ∧ s.markedAncestor e.path = false := by
  constructor
  · intro h
    obtain ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := resolveHandle_ok h
    have hv : s.view caller (Handle.slot hd) = e := by rw [view_eq h2, ite_eq_left h3]
    rw [resolve_run hv h1 h4 h5 h8 h6 h9 h7] at h
    refine ⟨rfl, hv, h1, h4, h5, h8, h6, h9, h7, ?_⟩
    cases hk : c.kind.any (· != e.kind) <;> cases hm : s.markedAncestor e.path <;>
      simp [hk, hm] at h ⊢
  · rintro ⟨rfl, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [resolve_run hv h1 h2 h3 h4 h5 h6 h7, h8, h9]; rfl

/-! ## States with more entries -/

/-- `s'` has every filled entry of `s`, but for the three links that a new
child changes, and the same objects; and each reference that is fresh in `s`
stays fresh, and is live in `s'` exactly when it is in `s`. -/
structure Grown (s s' : State) : Prop where
  objects : SameSlots s.objects s'.objects
  fresh : ∀ y, s.fresh y = true → s'.fresh y = true ∧ s'.live y = s.live y
  entry : ∀ q j e, s.entry? q j = some e → e.filled = true →
    ∃ e', s'.entry? q j = some e' ∧ unlinked e' = unlinked e

namespace Grown

variable {s t u : State}

/-- A state is grown from itself. -/
theorem refl (s : State) : Grown s s :=
  ⟨sameSlots_refl _, fun _ h => ⟨h, rfl⟩, fun _ _ e h _ => ⟨e, h, rfl⟩⟩

/-- What is grown from a grown state is grown. -/
theorem trans (h : Grown s t) (h' : Grown t u) : Grown s u := by
  refine ⟨⟨h'.objects.1.trans h.objects.1, h'.objects.2.1.trans h.objects.2.1,
    fun q j => (h'.objects.2.2 q j).trans (h.objects.2.2 q j)⟩, fun y hy => ?_,
    fun q j e he hf => ?_⟩
  · obtain ⟨h1, h2⟩ := h.fresh y hy
    obtain ⟨h3, h4⟩ := h'.fresh y h1
    exact ⟨h3, h4.trans h2⟩
  · obtain ⟨e1, h1, h2⟩ := h.entry q j e he hf
    obtain ⟨e2, h3, h4⟩ := h'.entry q j e1 h1 (by rw [unlinked_filled h2]; exact hf)
    exact ⟨e2, h3, h4.trans h2⟩

/-- The tables have as many slots as before. -/
theorem slots (h : Grown s t) : t.slots = s.slots := by
  unfold State.slots; rw [h.objects.1]

/-- An object that resolves still does. -/
theorem resolve_ok (h : Grown s t) {r : ObjectRef} {k : Kind}
    (hr : ∃ x, s.objects.resolve r k = .ok x) : ∃ x, t.objects.resolve r k = .ok x :=
  resolves_iff.1 ((resolves_sameSlots h.objects r k).trans (resolves_iff.2 hr))

/-- A live process is still live. -/
theorem alive (h : Grown s t) {p : ObjectRef} (ha : s.alive p) : t.alive p := h.resolve_ok ha

/-- A live reference is still live. -/
theorem live (h : Grown s t) {y : EntryRef} (hy : s.live y = true) : t.live y = true := by
  rw [(h.fresh y (fresh_of_live hy)).2]; exact hy

/-- The live references of a list of fresh ones are the same. -/
theorem filter (h : Grown s t) {l : List EntryRef} (hl : ∀ x ∈ l, s.fresh x = true) :
    l.filter t.live = l.filter s.live :=
  filter_live_congr fun x hx => (h.fresh x (hl x hx)).2

/-- No fresh ancestor became marked, and none stopped being marked. -/
theorem marked (h : Grown s t) {l : List EntryRef} (hl : ∀ x ∈ l, s.fresh x = true) :
    t.markedAncestor l = s.markedAncestor l := by
  have key : ∀ x ∈ l, (t.live x && (t.deref? x).any (·.revocation == .removing)) =
      (s.live x && (s.deref? x).any (·.revocation == .removing)) := by
    intro x hx
    rw [(h.fresh x (hl x hx)).2]
    cases hlv : s.live x
    · rfl
    · obtain ⟨e, hd, hf, -, -, -⟩ := live_cell hlv
      obtain ⟨e', h1, h2⟩ := h.entry _ _ e hd hf
      rw [deref?_eq t, h1, hd]
      simp [(unlinked_eq h2).2.2.2.2.2.1]
  unfold State.markedAncestor
  clear hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons]
    rw [key x List.mem_cons_self, ih fun y hy => key y (List.mem_cons_of_mem _ hy)]

/-- A handle that resolves still resolves to the same slot, with the same
entry but for the three links that a new child changes. -/
theorem resolve (h : Grown s t) (hr : s.RefsFresh) {caller : ObjectRef} {hd : UInt64} {c : Checks}
    {i : Nat} {e : Entry} (hs : s.resolveHandle caller hd c = .ok (i, e)) :
    ∃ e', t.resolveHandle caller hd c = .ok (i, e') ∧ unlinked e' = unlinked e := by
  obtain ⟨-, -, hent, hep, -⟩ := resolveHandle_ok hs
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := resolve_iff.1 hs
  have hf : e.filled = true := by unfold Entry.filled; rw [h4]
  obtain ⟨e', h12, h13⟩ := h.entry _ _ e hent hf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -, g9, g10, -⟩ := unlinked_eq h13
  have hp : ∀ x ∈ e.path, s.fresh x = true := fun x hx =>
    hr _ (mk_mem_cells.2 hent) hf x (by simp [Entry.refs, hx])
  subst h1
  rw [← g4, ← g7] at h6
  rw [← g1] at h4; rw [← g2] at h5; rw [← g5] at h7; rw [← g6] at h8; rw [← g9] at h9
  rw [← g4] at h10; rw [← h.marked hp, ← g10] at h11
  exact ⟨e', resolve_iff.2 ⟨rfl, by rw [view_eq h12, ite_eq_left (g3.trans hep)],
    by rw [h.slots]; exact h3, h4, h5, fun ho => h.resolve_ok (h6 ho), h7, h8, h9, h10, h11⟩, h13⟩

end Grown

/-! ## `State.place` in closed form -/

section Place

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability}

/-- The state after `place`: the new entry and its links, the count of its
object, and `q` as the record of the process slot `sl` of the table. -/
def placedState (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (parent : EntryRef)
    (sl : Slot) (q : QuotaRecord) : State :=
  { (linked s proc i c parent).addCount c.object c.kind with
    objects := s.objects.setSlot .process proc.slot.toNat { sl with record := q } }

/-- `place` succeeds with the state `placedState` when its charge does. -/
theorem place_run {parent : EntryRef} {sl : Slot} {q : QuotaRecord}
    (hsl : s.objects.slot? .process proc.slot.toNat = some sl)
    (hq : sl.record.charge .capabilitySlots 1 .ordinary = .ok q) :
    s.place proc i c parent =
      .ok (placedState s proc i c parent sl q, refAt proc i (s.view proc i).generation) := by
  have h : ((linked s proc i c parent).addCount c.object c.kind).charge proc.slot.toNat =
      .ok (placedState s proc i c parent sl q) := by
    unfold State.charge State.withRecord
    have ho : ((linked s proc i c parent).addCount c.object c.kind).objects = s.objects := by simp
    rw [ho, hsl]
    simp only [hq]
    unfold placedState
    rfl
  change (((linked s proc i c parent).addCount c.object c.kind).charge proc.slot.toNat >>=
    fun s4 => pure (s4, refAt proc i (s.view proc i).generation)) = _
  rw [h]; rfl

/-- A state with the tables of another has its fresh references. -/
theorem fresh_of_tables (h : s'.tables = s.tables) : s'.fresh = s.fresh := by
  funext y; unfold State.fresh; rw [deref?_of_tables h]

/-- A state with the tables of another has its children. -/
theorem children_of_tables (h : s'.tables = s.tables) : s'.children = s.children := by
  funext y; unfold State.children
  rw [entryOf_of_tables h, filledCount_of_tables h, chainFrom_of_tables h]

/-- An entry that is not filled has no children. -/
theorem children_of_empty (hw : s.WellFormed) {y : EntryRef} {e : Entry} (h : s.deref? y = some e)
    (hf : e.filled = false) : s.children y = [] := by
  have hsh := hw.2.2.2.2 _ (mk_mem_cells.2 h)
  simp only [Entry.shaped, hf, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hsh
  unfold State.children
  rw [entryOf_eq, h, Option.getD_some, hsh.2]
  exact chainFrom_of_not_live (not_live_none s) _

end Place

/-! ## The effect of an installation -/

/-- The state `s'` after the root entry of the capability `c` was put into the
vacant slot `i` of the table of `proc`: one capability slot charged and one
object counted, the new entry with no children, and every other entry, live
reference and list of children as before. -/
structure Installed (s s' : State) (proc : ObjectRef) (i : Nat) (c : Capability) : Prop where
  wellFormed : s'.WellFormed
  holds : s'.Holds
  charged : Charged s s' proc.slot.toNat 1
  counts : s'.counts = (s.addCount c.object c.kind).counts
  filledIn : ∀ q, s'.filledIn q = s.filledIn q + if q = proc.slot.toNat then 1 else 0
  entry : s'.entry? proc.slot.toNat i = some (placed s proc i c .none)
  other : ∀ q j, ¬ (q = proc.slot.toNat ∧ j = i) → s'.entry? q j = s.entry? q j
  live : ∀ y, s'.live y = true ↔ s.live y = true ∨ y = refAt proc i (s.view proc i).generation
  grown : Grown s s'
  children : ∀ y, s.live y = true → s'.children y = s.children y
  leaf : s'.children (refAt proc i (s.view proc i).generation) = []

section Install

variable {s s' : State} {proc : ObjectRef} {slot : UInt64} {k : Kind} {r : ObjectRef}
  {rights : UInt64}

/-- A successful call of `install` on a live process is an installation, and
gives the handle of the new entry. -/
theorem install_installed {record h : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (ha : s.alive proc) (hi : s.install proc slot k r rights record = .ok (s', h)) :
    Installed s s' proc slot.toNat (installCap k r rights record) ∧
      h = Handle.make slot.toNat (s.view proc slot.toNat).generation.toNat := by
  obtain ⟨-, -, hlt, -, -, ht, R, hp, hR⟩ := install_ok hi
  have hf := placeFill hw hh.1 ha hlt ht (c := installCap k r rights record) (Or.inl rfl) .none
  obtain ⟨hR', hT, hcn, sl, q, hsl, hq, ho⟩ := placeRoot_after hp
  have hent : ∀ q j, s'.entry? q j = if q = proc.slot.toNat ∧ j = slot.toNat
      then some (placed s proc slot.toNat (installCap k r rights record) .none)
      else s.entry? q j := fun q j => by rw [entry?_of_tables hT]; exact hf.entry? q j
  have hoth : ∀ q j, ¬ (q = proc.slot.toNat ∧ j = slot.toNat) → s'.entry? q j = s.entry? q j :=
    fun q j hn => by rw [hent, ite_eq_right hn]
  refine ⟨⟨installCall_wellFormed hw ha hi, installCall_holds hw hh ha hi, ⟨sl, q, hsl, hq, ho⟩,
    hcn, installCall_filledIn hw hh ha hi, by rw [hent]; simp, hoth, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
    by rw [hR, hR']; rfl⟩
  · intro y; rw [live_of_tables hT]; exact hf.live_iff y
  · rw [ho]; exact sameSlots_setRecord hsl q
  · intro y hy
    rw [fresh_of_tables hT, live_of_tables hT]
    exact ⟨hf.fresh hy, hf.live_ne (hf.fresh_ne hy)⟩
  · intro q j e he hfl
    refine ⟨e, ?_, rfl⟩
    rw [hoth q j ?_]; exact he
    rintro ⟨rfl, rfl⟩
    obtain ⟨e₀, h0, h1, -⟩ := hf.old
    rw [he] at h0; cases h0; rw [hfl] at h1; cases h1
  · intro y hy
    rw [children_of_tables hT]
    unfold State.children
    rw [hf.entryOf_of_live hy]
    exact hf.chainFrom_stable hh.2.2.1 hh.2.2.2.1
      (hf.refs_ne_live hh.2.2.1 hy _ (by simp [Entry.refs]))
  · rw [children_of_tables hT]
    unfold State.children
    rw [hf.entryOf_R]
    exact chainFrom_of_not_live (not_live_none _) _

/-- `install` with the record 0, when its checks pass: the state `placedState`
and the handle of the new entry. -/
theorem install_eq {sl : Slot} {q : QuotaRecord} (hw : s.WellFormed)
    (ht : s.checkTarget proc slot.toNat = .ok ())
    (hr : ∃ x, s.objects.resolve r (objectKind k) = .ok x) (h0 : rights ≠ 0)
    (hrt : Rights.holds (kindRights k) rights.toNat = true)
    (hsl : s.objects.slot? .process proc.slot.toNat = some sl)
    (hq : sl.record.charge .capabilitySlots 1 .ordinary = .ok q) :
    s.install proc slot k r rights 0 =
      .ok (placedState s proc slot.toNat (installCap k r rights 0) .none sl q,
        Handle.make slot.toNat (s.view proc slot.toNat).generation.toNat) := by
  obtain ⟨x, hx⟩ := hr
  have hi := Nat.not_le.2 (target_lt hw ht)
  have hb : (rights != 0) = true := by simpa using h0
  have hp := place_run (i := slot.toNat) (c := installCap k r rights 0) (parent := .none) hsl hq
  unfold installCap at hp ⊢
  unfold State.install
  simp only [hb, hrt, hi, hx, ht, Bool.and_true, Bool.not_true, bne_self_eq_false,
    Bool.and_false, Bool.false_eq_true, ite_false]
  change (s.place proc slot.toNat _ .none >>= fun x => pure (x.1, _)) = _
  rw [hp]; rfl

/-- `install` with the record 0 into a vacant slot of a live process succeeds
when its object resolves, its rights are not 0 and among those of the kind, and
one capability slot fits the limit of the process. -/
theorem install_run (hw : s.WellFormed) (hh : s.Holds) (ha : s.alive proc)
    (ht : s.checkTarget proc slot.toNat = .ok ())
    (hr : ∃ x, s.objects.resolve r (objectKind k) = .ok x) (h0 : rights ≠ 0)
    (hrt : Rights.holds (kindRights k) rights.toNat = true) (hf : Fits s proc.slot.toNat 1) :
    ∃ s', s.install proc slot k r rights 0 =
        .ok (s', Handle.make slot.toNat (s.view proc slot.toNat).generation.toNat) ∧
      Installed s s' proc slot.toNat (installCap k r rights 0) := by
  obtain ⟨sl, q, hsl, hq⟩ := hf.charge
  have h := install_eq hw ht hr h0 hrt hsl hq
  exact ⟨_, h, (install_installed hw hh ha h).1⟩

end Install

/-! ## Handles after an installation -/

/-- The slot of a handle, for a slot of a table. -/
theorem slot_make {i g : Nat} (hi : i < 2 ^ 16) : Handle.slot (Handle.make i g) = i := by
  unfold Handle.slot Handle.make HANDLE_SLOTS
  rw [toNat_ofNat64]; omega

/-- The generation of a handle, for a generation of a table slot. -/
theorem generation_make {i g : Nat} (hi : i < 2 ^ 16) (hg : g < 2 ^ 48) :
    Handle.generation (Handle.make i g) = g := by
  unfold Handle.generation Handle.make HANDLE_SLOTS
  rw [toNat_ofNat64]; omega

namespace Installed

variable {s s' : State} {proc : ObjectRef} {i : Nat} {c : Capability}

/-- The view of every other slot, by any process, is as it was. -/
theorem view_other (h : Installed s s' proc i c) {q : ObjectRef} {j : Nat}
    (hn : ¬ (q.slot.toNat = proc.slot.toNat ∧ j = i)) : s'.view q j = s.view q j := by
  unfold State.view; rw [h.other _ _ hn]

/-- The process sees the new entry in its slot. -/
theorem view_new (h : Installed s s' proc i c) : s'.view proc i = placed s proc i c .none := by
  rw [view_eq h.entry]; simp [placed]

/-- The handle of a new capability with GRANT and the rights `req` resolves as
a source to the new entry, whose copies have a path of one reference. -/
theorem source (h : Installed s s' proc i c) (hw : s.WellFormed) (hc : c.state = .usable)
    (hp : c.path = []) (hr : ∃ x, s.objects.resolve c.object (objectKind c.kind) = .ok x)
    {req : Nat} (hg : Rights.holds c.rights.toNat (GRANT ||| req) = true) :
    s'.resolveHandle proc (Handle.make i (s.view proc i).generation.toNat) (.source req) =
        .ok (i, placed s proc i c .none) ∧
      s'.newPath proc i (placed s proc i c .none) = .ok (refAt proc i (s.view proc i).generation,
        [refAt proc i (s.view proc i).generation]) := by
  have hi := (entry?_lt h.wellFormed h.entry).2
  have hi16 : i < 2 ^ 16 := Nat.lt_of_lt_of_le hi (slots_le h.wellFormed)
  obtain ⟨e₀, h0⟩ : ∃ e₀, s.entry? proc.slot.toNat i = some e₀ := by
    have hl := entry?_lt h.wellFormed h.entry
    rw [h.grown.slots, h.wellFormed.2.1, h.grown.objects.capacity, ← hw.2.1] at hl
    exact Option.isSome_iff_exists.1 (entry?_isSome_of_lt hw hl.1 hl.2)
  have hgen := (view_generation hw h0).2
  have hg48 : (s.view proc i).generation.toNat < 2 ^ 48 := by
    unfold TABLE_GENERATION_MAX at hgen; omega
  constructor
  · rw [resolve_iff, slot_make hi16, generation_make hi16 hg48]
    exact ⟨rfl, h.view_new, hi, hc, rfl, fun _ => h.grown.resolve_ok hr, hg, fun _ => rfl, rfl, rfl,
      by simp [placed, hp, State.markedAncestor]⟩
  · simp [State.newPath, State.childPath, placed, hp, MAX_DEPTH]

end Installed

end Krepi.Proofs.Creation.InstallEffectLemmas
