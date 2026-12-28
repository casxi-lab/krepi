module

public import Krepi.Proofs.Capabilities.CapFrameLemmas
public import Krepi.Proofs.Capabilities.RemoveLemmas
public import Krepi.Proofs.Capabilities.ReserveLemmas
public import Krepi.Proofs.Capabilities.Refinement.PlaceSpecLemmas
public import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RemoveLinkLemmas
import Krepi.Proofs.Capabilities.Refinement.PlanSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas

/-!
# IPC: the capabilities that a step keeps

A step of `ipc` on the capability tables deletes at most one entry: a delivery the
source of a move (`deliverCaps_step`), a reply its reply capability
(`close_reply_step`). `CapsKept` says that every other live entry stays live, with its
kind, its object and its path, and that the object table keeps its slots and the thread
pool. The tables stay well formed with their invariants (`Good`).

`lookupFor_entry` and `transferOf_entry` give what the lookups of a call, a receive and
a reply say of the entries that they find: live, below no marked entry, and in the table
of the caller.
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Ipc (deliverCaps handleOf checkTransferForm QueuedTransfer TransferArg Party)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas Krepi.Proofs.Capabilities.PlaceLinkLemmas
open Krepi.Proofs.Capabilities.CommitLemmas Krepi.Proofs.Capabilities.ReserveLemmas
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok target_ok close_ok)
open Krepi.Proofs.Capabilities.DeriveLemmas (newPath_ok)
open Krepi.Proofs.Capabilities.InstallLemmas (install_ok)
open Krepi.Proofs.Capabilities.CapLinkLemmas (live_of_reservedAt)
open Krepi.Proofs.Capabilities.CapUpdateLemmas (update_entryOf')
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (epochOk_iff)
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas
open Krepi.Proofs.Capabilities.RemoveLinkLemmas (self_not_mem)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept threadsKept_refl deliverCaps_kept
  remove_entries)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas

namespace Krepi.Proofs.Ipc.CapsKeptLemmas

variable {a b c : State} {y : EntryRef}

/-- The tables and the object table are well formed, and the invariants of the tables hold. -/
abbrev Good (a : State) : Prop := a.WellFormed ∧ a.Holds ∧ a.objects.WellFormed

/-! ## Entries that stay -/

/-- The reference `y` is live in `b`, with the kind, the object and the path that it has in `a`. -/
def Stays (a b : State) (y : EntryRef) : Prop :=
  b.live y = true ∧ (b.entryOf y).kind = (a.entryOf y).kind ∧
    (b.entryOf y).object = (a.entryOf y).object ∧ (b.entryOf y).path = (a.entryOf y).path

theorem Stays.trans (h : Stays a b y) (h' : Stays b c y) : Stays a c y :=
  ⟨h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- `b` keeps the entries of `a` but those that `gone` names. -/
structure CapsKept (a b : State) (gone : EntryRef → Prop) : Prop where
  same : SameSlots a.objects b.objects
  threads : ThreadsKept a.objects b.objects
  live : ∀ y, a.live y = true → ¬ gone y → b.live y = true
  fields : ∀ y, a.live y = true → b.live y = true →
    (b.entryOf y).kind = (a.entryOf y).kind ∧ (b.entryOf y).object = (a.entryOf y).object ∧
      (b.entryOf y).path = (a.entryOf y).path

theorem capsKept_refl (a : State) : CapsKept a a fun _ => False :=
  ⟨sameSlots_refl _, threadsKept_refl _, fun _ h _ => h, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem CapsKept.of {gone : EntryRef → Prop} (hS : SameSlots a.objects b.objects)
    (hT : ThreadsKept a.objects b.objects)
    (h : ∀ y, a.live y = true → Stays a b y ∨ gone y ∧ b.live y = false) : CapsKept a b gone where
  same := hS
  threads := hT
  live y hy hn := ((h y hy).resolve_right fun h => hn h.1).1
  fields y hy hb := ((h y hy).resolve_right fun h => by rw [h.2] at hb; cases hb).2

/-- The place of a live entry is that of a live process, whatever pool number it is given. -/
theorem occupied_of_live (he : a.EpochsMatch) (hy : a.live y = true) (n : UInt64) :
    Occupied a ⟨n, y.process, y.epoch⟩ := by
  obtain ⟨e, -, hf, hc, hr, -⟩ := live_cell hy
  obtain ⟨x, hx, -, hl⟩ := epochOk_iff.1 (he _ hc)
  have h : e.epoch = y.epoch := congrArg EntryRef.epoch hr
  exact ⟨x, hx, by show x.liveAt y.epoch = true; rw [← h]; exact hl hf⟩

theorem any_deref (hy : a.live y = true) (f : Entry → Bool) :
    (a.deref? y).any f = f (a.entryOf y) := by
  obtain ⟨e, hd, -, -, -, he⟩ := live_cell hy
  rw [hd, he]; rfl

theorem stays_kept (h : Kept a b) (hy : a.live y = true) : Stays a b y := by
  obtain ⟨x, hd, -, -, -, hx⟩ := live_cell hy
  obtain ⟨z, hz, k, -⟩ := h.entry _ _ x hd
  have hb : b.entryOf y = z := by rw [entryOf_eq, deref?_eq, hz]; rfl
  exact ⟨by rw [h.live]; exact hy, by rw [hb, hx]; exact ⟨k.kind, k.object, k.path⟩⟩

theorem stays_tables (h : b.tables = a.tables) (hy : a.live y = true) : Stays a b y :=
  ⟨by rw [live_of_tables h]; exact hy, by rw [entryOf_of_tables h]; exact ⟨rfl, rfl, rfl⟩⟩

/-! ## The new entries of a delivery -/

/-- A filling keeps every live entry; its reference was not live and is now, with the state and the
path of the capability. -/
theorem place_stays {proc : ObjectRef} {i : Nat} {k : Capability} {P R : EntryRef}
    (hw : a.WellFormed) (he : a.EpochsMatch) (ho : Occupied a proc) (hi : i < a.slots)
    (ht : a.checkTarget proc i = .ok ())
    (hk : k.state = .usable ∨ k.state = .reservedCopy ∨ k.state = .reservedMove)
    (h : a.place proc i k P = .ok (b, R)) :
    a.live R = false ∧ (∀ y, a.live y = true → Stays a b y) ∧ b.live R = true ∧
      (b.entryOf R).state = k.state ∧ (b.entryOf R).path = k.path := by
  obtain ⟨p, hp, ha⟩ := occupied_alive ho
  rw [hp.eq a.place fun _ _ => rfl] at h
  rw [hp.checkTarget] at ht
  obtain ⟨hR, hT, -⟩ := place_after h
  have hF := placeFill hw he ha hi ht hk (prevOf a P)
  rw [← hR] at hF
  have hK : Kept (a.setEntry p.slot.toNat i (placed a p i k (prevOf a P))) (linked a p i k P) := by
    unfold linked
    refine Kept.update (Kept.update (Kept.refl _) fun _ => ?_) fun _ => ?_ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hL := (stays_kept hK hF.live_R).trans (stays_tables hT (stays_kept hK hF.live_R).1)
  refine ⟨hF.not_live_R, fun y hy => ?_, hL.1, ?_, by rw [hL.2.2.2, hF.entryOf_R]; rfl⟩
  · have h1 : Stays a (a.setEntry p.slot.toNat i (placed a p i k (prevOf a P))) y :=
      ⟨by rw [hF.live_ne (hF.ne_R_of_live hy)]; exact hy,
        by rw [hF.entryOf_of_live hy]; exact ⟨rfl, rfl, rfl⟩⟩
    have h2 := h1.trans (stays_kept hK h1.1)
    exact h2.trans (stays_tables hT h2.1)
  · obtain ⟨x, hd, -, -, -, hx⟩ := live_cell hF.live_R
    obtain ⟨z, hz, k, -⟩ := hK.entry _ _ x hd
    rw [entryOf_of_tables hT, entryOf_eq, deref?_eq, hz]
    refine k.1.trans ?_
    rw [← hx, hF.entryOf_R]; rfl

/-- A reservation keeps every live entry; its reference was not live and is now, reserved for the
mode, below the source. -/
theorem reserve_stays {sender rp : ObjectRef} {src rights slot : UInt64} {mode : TransferMode}
    {res : EntryRef} (hw : a.WellFormed) (he : a.EpochsMatch) (ho : Occupied a rp)
    (h : a.reserve sender src rights mode rp slot = .ok (b, res)) :
    a.live res = false ∧ (∀ y, a.live y = true → Stays a b y) ∧ b.live res = true ∧
      (b.entryOf res).state = reservedState mode ∧ ∃ i e,
        a.resolveHandle sender src (.source rights.toNat) = .ok (i, e) ∧
        (b.entryOf res).path.headD .none = refAt sender i e.generation := by
  obtain ⟨-, hlt, i, e, q, path, s, hs, ht, hn, hp, hm⟩ := reserve_ok h
  obtain ⟨h0, h1, hl, hst, hpa⟩ := place_stays hw he ho hlt ht (reservedState_filled mode) hp
  obtain ⟨rfl, rfl, -⟩ := newPath_ok hn
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨h0, h1, hl, hst, i, e, hs, by rw [hpa]; rfl⟩
  have hK : Kept s (s.update (refAt sender i e.generation) (setMoving res)) :=
    (Kept.refl s).update fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR := stays_kept hK hl
  refine ⟨h0, fun y hy => (h1 y hy).trans (stays_kept hK (h1 y hy).1), hR.1, ?_, i, e, hs,
    by rw [hR.2.2.2, hpa]; rfl⟩
  rw [update_entryOf' hl, apply_ite Entry.state]
  exact (ite_self _).trans hst

/-! ## A deletion that releases nothing -/

/-- A deletion keeps every live entry but the deleted one, which is not live after it. -/
theorem remove_stays {p i : Nat} {e : Entry} (h : At a p i e) (hu : a.remove p i = .ok b)
    (hy : a.live y = true) : Stays a b y ∨ y = e.ref p i ∧ b.live y = false := by
  by_cases hne : y = e.ref p i
  · exact .inr ⟨hne, by rw [live_remove h hu, hne]; simp⟩
  refine .inl ⟨by rw [live_remove h hu, hy]; simpa using hne, ?_⟩
  rw [entryOf_of_tables (tables_remove h hu).1, h.entryOf_del hy hne]
  have k := rmEntry_keep a p i e y (a.entryOf y)
  exact ⟨k.kind, k.object, k.path⟩

/-- A deletion of an entry that is not the last capability of its object keeps the slots of the
object table and its form. -/
theorem remove_shared {p i : Nat} {e : Entry} (h : At a p i e) (hU : a.UsageCovers)
    (hf : a.objects.WellFormed) (hk : RevokeShared a e) (hu : a.remove p i = .ok b) :
    SameSlots a.objects b.objects ∧ b.objects.WellFormed := by
  obtain ⟨_, h1, -, hwf⟩ := revoke_remove h hU hf hk
  rw [hu] at h1; cases h1
  refine ⟨?_, hwf⟩
  rcases remove_objects hu with ⟨-, h0⟩ | ⟨e', he, -, sl, r', hs, -, t, ho, hc, hd⟩
  · rw [h.entry] at h0; simp [h.filled] at h0
  rw [h.entry] at he; cases he
  have hS := sameSlots_setRecord hs r'
  rw [← ho] at hS
  obtain ⟨_, h1, -, h2⟩ := revoke_dropCount (s := t) (e := e) fun q hq hit hsl => by
    have h2 := hk q hq hit (resolves_iff.1 (by
      rw [← resolves_sameSlots hS]; exact resolves_iff.2 hsl))
    unfold State.countAt at h2 ⊢
    rw [hc]; exact h2
  rw [hd] at h1; cases h1
  rw [h2]; exact hS

/-- A commit keeps the form of the object table and every live entry but the source of a move. -/
theorem commit_stays {r : EntryRef} {th : UInt64} (hg : Good a) (h : a.commit r = .ok (b, th)) :
    b.objects.WellFormed ∧ ∀ y, a.live y = true → y ≠ r → Stays a b y ∨
      (a.entryOf r).state = .reservedMove ∧ y = (a.entryOf r).path.headD .none ∧
        b.live y = false := by
  obtain ⟨hw, hh, hf⟩ := hg
  obtain ⟨e, hc, hm⟩ := commit_ok h
  obtain ⟨hd, hr, hsrc, -⟩ := checkCommit_ok hc
  have hfl := (reserved_state hd hr).2
  have hlr := live_of_reservedAt hr
  have he : a.entryOf r = e := by rw [entryOf_eq, hd]; rfl
  have hU : usable (commitSet a r e) = usable a := usable_commit hd hfl
  have hl : (commitSet a r e).live = a.live := by rw [← usable_live, hU, usable_live]
  have hD : ∀ y, a.live y = true → y ≠ r → (commitSet a r e).deref? y = a.deref? y := by
    intro y hy hne
    refine entry?_setEntry_ne _ _ ?_
    by_cases h1 : y.process.toNat = r.process.toNat
    · exact .inr fun h2 => hne (live_inj hy hlr h1 h2)
    · exact .inl h1
  have hS : ∀ y, a.live y = true → y ≠ r → Stays a (commitSet a r e) y := fun y hy hne =>
    ⟨by rw [hl]; exact hy, by rw [entryOf_eq, hD y hy hne]; exact ⟨rfl, rfl, rfl⟩⟩
  rw [he]
  rcases hm.symm with ⟨-, rfl⟩ | ⟨hs, hrm⟩
  · exact ⟨hf, fun y hy hne => .inl (hS y hy hne)⟩
  have hq := (hsrc hs).1
  revert hq hrm
  generalize hqe : e.path.headD .none = q
  intro hrm hq
  -- the source is another entry, with the kind and the object of the reservation
  obtain ⟨hqm, hn⟩ : q ∈ e.path ∧ a.nearest e.path = q := by
    cases hp : e.path with
    | nil => rw [hp] at hqe; rw [← hqe] at hq; cases hq
    | cons z l =>
      rw [hp] at hqe
      obtain rfl : z = q := hqe
      exact ⟨List.mem_cons_self, by simp [State.nearest, hq]⟩
  have hqr : q ≠ r := by
    rintro rfl
    refine self_not_mem hh.2.2.2.2.2.1 hq ?_
    rw [he]; exact List.mem_filter.2 ⟨hqm, hq⟩
  have hat := hh.2.2.2.2.2.2.1 _ (mk_mem_cells.2 hd) hfl
  unfold State.attenuated at hat
  simp only [hn, (live_iff.1 hq).1, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hat
  have hk : RevokeShared a (a.entryOf q) := revoke_shared_of_two hh hq hlr hqr
    (by rw [he]; exact hat.1.1.1.symm) (by rw [he]; exact hat.1.1.2.symm)
  obtain ⟨x, hdx, hxf, -, hxr, hxe⟩ := live_cell hq
  rw [hxe] at hk
  have hA : At (commitSet a r e) q.process.toNat q.slot.toNat x :=
    ⟨commitSet_wellFormed hw hd hfl, (hD q hq hqr).trans hdx, hxf⟩
  have hUC : (commitSet a r e).UsageCovers := by
    obtain ⟨hE, hO, hR, hL, hC, hP, hAt, hN, hV, -⟩ := hh
    exact ((usable_iff (s := commitSet a r e)).1
      (by rw [hU]; exact usable_iff.2 ⟨hE, hO, hR, hL, hC, hP, hAt, hN, hV⟩)).2.2.2.2.2.2.2.2
  refine ⟨(remove_shared hA hUC hf hk hrm).2, fun y hy hne => ?_⟩
  rcases remove_stays hA hrm (hS y hy hne).1 with h1 | ⟨h1, h2⟩
  · exact .inl ((hS y hy hne).trans h1)
  · exact .inr ⟨hs, h1.trans hxr, h2⟩

/-! ## The delivery -/

/-- The handle of a live reference resolves to it. -/
theorem source_ref {q : EntryRef} {n : UInt64} {ch : Checks} {i : Nat} {e : Entry}
    (hw : a.WellFormed) (hq : a.live q = true)
    (h : a.resolveHandle ⟨n, q.process, q.epoch⟩ (handleOf q) ch = .ok (i, e)) :
    refAt ⟨n, q.process, q.epoch⟩ i e.generation = q := by
  obtain ⟨x, -, -, hc, hr, -⟩ := live_cell hq
  have hg : x.generation = q.generation := congrArg EntryRef.generation hr
  obtain ⟨h1, h2⟩ := handle_make q.slot.toNat_lt
    (hg ▸ (shaped_generation (hw.2.2.2.2 _ hc)).2 : q.generation.toNat ≤ TABLE_GENERATION_MAX)
  obtain ⟨hi, -, -, -, -, h3, -⟩ := resolveHandle_ok h
  rw [hi]
  refine ref_ext rfl ?_ rfl (UInt64.toNat_inj.1 (h3.trans h2))
  show (UInt16.ofNat (Handle.slot (handleOf q))).toNat = _
  rw [show Handle.slot (handleOf q) = q.slot.toNat from h1, UInt16.ofNat_toNat]

/-- **A delivery** keeps the invariants and every entry but the source of a move. -/
theorem deliverCaps_step {f : EntryRef → ObjectRef} {rp cr : ObjectRef} {slots : UInt64 × UInt64}
    {g rh th : UInt64} {t : Option QueuedTransfer} {ks : List Key} (hg : Good a)
    (ho : Occupied a rp) (hs : ∀ x, t = some x → a.live x.source = true ∧
      ∃ n, f x.source = ⟨n, x.source.process, x.source.epoch⟩)
    (h : deliverCaps a f rp cr slots g t = .ok (b, rh, th, ks)) :
    Good b ∧ CapsKept a b fun y => ∃ x, t = some x ∧ x.mode = .move ∧ y = x.source := by
  obtain ⟨hw, hh, hf⟩ := hg
  have hS := deliverCaps_sameSlots hw hh hf ho h
  have hT := deliverCaps_kept h
  obtain ⟨s, hi, ht⟩ := IpcEntryLemmas.deliverCaps_ok h
  obtain ⟨w1, h1, C1⟩ := install_keeps hw hh ho hi
  obtain ⟨-, -, hlt, -, -, htg, R, hpl, -⟩ := install_ok hi
  have S1 := (place_stays hw hh.1 ho hlt htg (.inl rfl) hpl).2.1
  rcases ht with ⟨-, rfl, -⟩ | ⟨x, u, res, rfl, hv, hc, -⟩
  · exact ⟨⟨w1, h1, C1.table hf⟩, .of hS hT fun y hy => .inl (S1 y hy)⟩
  have o1 := occupied_sameSlots C1.same ho
  obtain ⟨w2, h2, C2⟩ := reserve_keeps w1 h1 o1 hv
  obtain ⟨n0, S2, -, hst, i, e, hr, hp⟩ := reserve_stays w1 h1.1 o1 hv
  obtain ⟨hq, n, hn⟩ := hs x rfl
  rw [hn] at hr hp
  rw [source_ref w1 (S1 _ hq).1 hr] at hp
  obtain ⟨hwf, S3⟩ := commit_stays ⟨w2, h2, C2.table (C1.table hf)⟩ hc
  refine ⟨⟨commitCall_wellFormed w2 hc, commitCall_holds w2 h2 hc, hwf⟩, .of hS hT fun y hy => ?_⟩
  have s1 := S1 y hy
  have s2 := s1.trans (S2 y s1.1)
  refine (S3 y s2.1 (by rintro rfl; rw [s1.1] at n0; cases n0)).imp s2.trans fun ⟨h3, h4, h5⟩ =>
    ⟨⟨x, rfl, ?_, h4.trans hp⟩, h5⟩
  rw [hst] at h3
  cases hm : x.mode
  · rw [hm] at h3; cases h3
  · rfl

/-! ## The lookups -/

/-- What a lookup that succeeds says of the entry that it finds. -/
theorem lookupFor_entry {caller : ObjectRef} {hd : UInt64} {u : Use} {k : Found}
    (hw : a.WellFormed) (he : a.EpochsMatch) (h : a.lookupFor caller hd u = .ok k) :
    a.live k.entry = true ∧ (a.entryOf k.entry).kind = u.kind ∧
      (a.entryOf k.entry).object = k.object ∧
      a.markedAncestor (a.entryOf k.entry).path = false ∧ Occupied a caller ∧
      (∃ sl, a.objects.resolve k.object (objectKind u.kind) = .ok sl) ∧
      k.entry = refAt caller (Handle.slot hd) k.entry.generation ∧
      k.entry.generation.toNat = Handle.generation hd := by
  unfold State.lookupFor State.lookup at h
  obtain ⟨⟨i, e⟩, hr, hk⟩ := cap_bind_ok.1 h
  rw [cap_pure_ok] at hk
  subst hk
  have hkd : e.kind = u.kind := CallFrameLemmas.resolveHandle_kind hr rfl
  obtain ⟨rfl, hl, hen, -⟩ := target_ok hw hr
  obtain ⟨-, -, -, -, -, hg, -, -, hob, -⟩ := resolveHandle_ok hr
  dsimp only
  rw [hen]
  exact ⟨hl, hkd, rfl, resolve_unmarked hw hr, occupied_of_resolve he hr, hkd ▸ hob rfl, rfl, hg⟩

/-- **The close of a reply capability** keeps the invariants and every other entry. -/
theorem close_reply_step {caller : ObjectRef} {hd : UInt64} {k : Found} (hg : Good a)
    (hl : a.lookupFor caller hd .reply = .ok k) (h : a.close caller hd = .ok b) :
    Good b ∧ CapsKept a b (· = k.entry) := by
  obtain ⟨hw, hh, hf⟩ := hg
  obtain ⟨h1, h2, -, -, -, -, h3, -⟩ := lookupFor_entry hw hh.1 hl
  obtain ⟨i, e, hr, hrm⟩ := close_ok h
  obtain ⟨rfl, -, -, -, hu, -, hsl⟩ := target_ok hw hr
  have hA : At a caller.slot.toNat (Handle.slot hd) e :=
    ⟨hw, (resolveHandle_ok hr).2.2.1, by unfold Entry.filled; rw [hu]⟩
  have hR : k.entry = e.ref caller.slot.toNat (Handle.slot hd) :=
    hA.eq_of_live h1 (congrArg (·.process.toNat) h3) ((congrArg (·.slot.toNat) h3).trans hsl)
  rw [hR, hA.entryOf] at h2
  obtain ⟨hS, hwf⟩ := remove_shared hA hh.2.2.2.2.2.2.2.2.1 hf
    (fun q _ hit => by rw [show e.kind = .reply from h2] at hit; cases hit) hrm
  exact ⟨⟨remove_wellFormed hw hrm, remove_holds hw hh hrm, hwf⟩,
    .of hS (remove_entries hrm).1 fun y hy => (remove_stays hA hrm hy).imp_right
      fun h => ⟨h.1.trans hR.symm, h.2⟩⟩

theorem handle_ext {h h' : UInt64} (h1 : Handle.slot h = Handle.slot h')
    (h2 : Handle.generation h = Handle.generation h') : h = h' := by
  unfold Handle.slot at h1
  unfold Handle.generation at h2
  refine UInt64.toNat_inj.1 ?_
  rw [← Nat.div_add_mod h.toNat HANDLE_SLOTS, h1, h2, Nat.div_add_mod]

/-- The two lookups of a call whose lookups succeed. -/
theorem lookupCall_ok {s : Krepi.Spec.Ipc.State} {p : Party} {hd : UInt64} {x : Option TransferArg}
    {f : Found} {src : Option (Nat × Entry)} (h : s.lookupCall p hd x = .ok (f, src)) :
    s.caps.lookupFor p.process hd .call = .ok f ∧ ∀ t, x = some t → ∃ z, src = some z ∧
      s.caps.resolveHandle p.process t.source (.source t.rights.toNat) = .ok z := by
  unfold Krepi.Spec.Ipc.State.lookupCall at h
  cases x with
  | none =>
    simp only at h
    split at h <;> cases h
    exact ⟨by assumption, fun t ht => by cases ht⟩
  | some t =>
    simp only at h
    split at h <;> cases h
    exact ⟨by assumption, fun t ht => by cases ht; exact ⟨_, rfl, by assumption⟩⟩

/-- The source of the transfer of a call: a live entry of the caller's table below no marked entry,
and for a move not the capability of the call. -/
theorem transferOf_entry {s : Krepi.Spec.Ipc.State} {p : Party} {hd : UInt64}
    {x : Option TransferArg} {f : Found} {src : Option (Nat × Entry)} {q : QueuedTransfer}
    (hw : s.caps.WellFormed) (he : s.caps.EpochsMatch) (hc : checkTransferForm hd x = .ok ())
    (hl : s.lookupCall p hd x = .ok (f, src)) (ht : s.transferOf p src x = .ok (some q)) :
    s.caps.live q.source = true ∧
      s.caps.markedAncestor (s.caps.entryOf q.source).path = false ∧
      q.source.process = p.process.slot ∧ q.source.epoch = p.process.generation ∧
      (q.mode = .move → q.source ≠ f.entry) := by
  obtain ⟨hf, hz⟩ := lookupCall_ok hl
  cases x with
  | none => unfold Krepi.Spec.Ipc.State.transferOf at ht; cases src <;> cases ht
  | some t =>
    obtain ⟨⟨i, e⟩, rfl, hr⟩ := hz t rfl
    unfold Krepi.Spec.Ipc.State.transferOf at ht
    simp only at ht
    split at ht <;> cases ht
    rename_i hn
    obtain ⟨rfl, -, -⟩ := newPath_ok hn
    obtain ⟨hi, h1, h2, -, -, -, h3⟩ := target_ok hw hr
    refine ⟨h1, by rw [h2]; exact resolve_unmarked hw hr, rfl, rfl, fun hm hE => ?_⟩
    obtain ⟨-, -, -, -, -, -, g1, g2⟩ := lookupFor_entry hw he hf
    have hs : t.source = hd := by
      refine handle_ext ?_ ?_
      · rw [← hi, ← h3]
        exact (congrArg (·.slot.toNat) (Eq.trans hE g1)).trans
          (toNat_ofNat16 (Nat.mod_lt _ (by decide)))
      · rw [← (resolveHandle_ok hr).2.2.2.2.2.1, ← g2, ← hE]; rfl
    unfold checkTransferForm at hc
    simp only [hs, show t.mode = .move from hm, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
    split at hc <;> cases hc

end Krepi.Proofs.Ipc.CapsKeptLemmas
