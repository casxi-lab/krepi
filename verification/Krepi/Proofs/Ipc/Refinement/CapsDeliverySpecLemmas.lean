module

public import Krepi.Spec.Ipc.Call
public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Capabilities.CapFrameLemmas
public import Krepi.Proofs.Capabilities.Refinement.PlaceSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.Refinement.QuotaRecordSpecLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.Refinement.PlanSpecLemmas
import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas

/-!
# IPC: the capability side of a delivery succeeds

What the entries of `ipc` use of the specification alone:

- no function of the tables reads the pool number of a process reference
  (`SamePlace`);
- the handle of an entry reference resolves as the handle that gave it
  (`resolve_handleOf`);
- the checks of a delivery, made before its first write, are enough for each
  of its steps (`deliverCaps_succeeds`): they pass again after the
  installation of the reply capability, and the commit of a move releases
  nothing, since the reservation counts for the same object;
- a delivery changes process records alone (`deliverCaps_sameSlots`) and has
  at most 19 keys (`deliverCaps_length`).
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable)
open Krepi.Spec.Ipc (deliverCaps handleOf QueuedTransfer REPLY_RIGHTS)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas Krepi.Proofs.Capabilities.PlaceLinkLemmas
open Krepi.Proofs.Capabilities.PlaceChildLemmas Krepi.Proofs.Capabilities.PlaceHoldsLemmas
open Krepi.Proofs.Capabilities.PlaceMovingLemmas
open Krepi.Proofs.Capabilities.InstallLemmas Krepi.Proofs.Capabilities.ReserveLemmas
open Krepi.Proofs.Capabilities.DeriveLemmas Krepi.Proofs.Capabilities.CommitLemmas
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Capabilities.CapLinkLemmas (live_of_reservedAt filter_live_congr)
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok target_ok)
open Krepi.Proofs.Ipc.IpcEntryLemmas (deliverCaps_ok)
open Krepi.Proofs.Objects (wf_shaped wellFormed_setSlot liveAt_iff slot?_setSlot_self charge_get
  mem_pool_all slot?_eq_some_iff)

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

variable {s s' : State} {p p' q q' cr : ObjectRef} {hd rt g slot : UInt64} {mode : TransferMode}
  {r : EntryRef} {e : Entry}

/-! ## The pool number of a process reference -/

/-- Two references that differ at most in the pool number, which no function of the tables reads. -/
def SamePlace (p q : ObjectRef) : Prop := p.slot = q.slot ∧ p.generation = q.generation

namespace SamePlace

theorem refl (p : ObjectRef) : SamePlace p p := ⟨rfl, rfl⟩

theorem eq {α : Sort _} (h : SamePlace p q) (f : ObjectRef → α)
    (hf : ∀ (x : ObjectRef) (n : UInt64), f { x with pool := n } = f x) : f p = f q := by
  obtain ⟨n, i, g⟩ := p
  obtain ⟨m, j, k⟩ := q
  obtain ⟨rfl, rfl⟩ : i = j ∧ g = k := h
  exact hf ⟨m, i, g⟩ n

theorem resolveHandle (h : SamePlace p q) : s.resolveHandle p = s.resolveHandle q :=
  h.eq s.resolveHandle fun _ _ => rfl

theorem lookup (h : SamePlace p q) : s.lookup p = s.lookup q := h.eq s.lookup fun _ _ => rfl

theorem checkTarget (h : SamePlace p q) : s.checkTarget p = s.checkTarget q :=
  h.eq s.checkTarget fun _ _ => rfl

theorem newPath (h : SamePlace p q) : s.newPath p = s.newPath q := h.eq s.newPath fun _ _ => rfl

theorem install (h : SamePlace p q) : s.install p = s.install q := h.eq s.install fun _ _ => rfl

theorem installKeys (h : SamePlace p q) : State.installKeys p = State.installKeys q :=
  h.eq State.installKeys fun _ _ => rfl

theorem reserve (h : SamePlace p q) (h' : SamePlace p' q') :
    s.reserve p hd rt mode p' = s.reserve q hd rt mode q' :=
  (h.eq (fun x => s.reserve x hd rt mode p') fun _ _ => rfl).trans
    (h'.eq (s.reserve q hd rt mode) fun _ _ => rfl)

theorem reserveKeys (h : SamePlace p q) (h' : SamePlace p' q') :
    s.reserveKeys p hd p' = s.reserveKeys q hd q' :=
  (h.eq (fun x => s.reserveKeys x hd p') fun _ _ => rfl).trans
    (h'.eq (s.reserveKeys q hd) fun _ _ => rfl)

theorem close (h : SamePlace p q) : s.close p = s.close q := h.eq s.close fun _ _ => rfl

theorem closeKeys (h : SamePlace p q) : s.closeKeys p = s.closeKeys q :=
  h.eq s.closeKeys fun _ _ => rfl

theorem deliverCaps {f f' : EntryRef → ObjectRef} (hf : ∀ y, SamePlace (f y) (f' y))
    (h : SamePlace p q) {slots : UInt64 × UInt64} {t : Option QueuedTransfer} :
    deliverCaps s f p cr slots g t = deliverCaps s f' q cr slots g t := by
  unfold Krepi.Spec.Ipc.deliverCaps
  rw [h.install, h.installKeys]
  cases t with
  | none => rfl
  | some x => simp only [(hf x.source).reserve h, (hf x.source).reserveKeys h]

end SamePlace

/-- An occupied place is that of a live process. -/
theorem occupied_alive (h : Occupied s p) : ∃ p₀, SamePlace p p₀ ∧ s.alive p₀ := by
  obtain ⟨sl, hs, hl⟩ := h
  refine ⟨{ p with pool := s.objects.first }, ⟨rfl, rfl⟩, sl, ?_⟩
  exact remove_resolve_intro (by simp [ObjectTable.numberNat, Krepi.Spec.Objects.Pool.offset]) hs hl

theorem occupied_sameSlots (h : SameSlots s.objects s'.objects) (ho : Occupied s p) :
    Occupied s' p := by
  obtain ⟨sl, hs, hl⟩ := ho
  obtain ⟨x, hx, h1, h2⟩ := h.slot? hs
  exact ⟨x, hx, by rw [slot_liveAt_congr h1 h2]; exact hl⟩

theorem sameSlots_trans {o o' o'' : ObjectTable} (h : SameSlots o o') (h' : SameSlots o' o'') :
    SameSlots o o'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun a j => (h'.2.2 a j).trans (h.2.2 a j)⟩

/-! ## The handle of an entry reference -/

theorem handle_make {i n : Nat} (hi : i < 2 ^ 16) (hn : n ≤ TABLE_GENERATION_MAX) :
    Handle.slot (Handle.make i n) = i ∧ Handle.generation (Handle.make i n) = n := by
  unfold TABLE_GENERATION_MAX at hn
  have h : (UInt64.ofNat (n * 2 ^ 16 + i)).toNat = n * 2 ^ 16 + i := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold Handle.slot Handle.generation Handle.make HANDLE_SLOTS
  rw [h]
  omega

/-- The handle of the reference of a source resolves as the handle that gave it. -/
theorem resolve_handleOf {c : Checks} {i : Nat} (hw : s.WellFormed)
    (h : s.resolveHandle p hd c = .ok (i, e)) :
    s.resolveHandle p (handleOf (refAt p i e.generation)) c = .ok (i, e) := by
  obtain ⟨hi, hlt, hen, -, -, hg, -⟩ := resolveHandle_ok h
  have hlt' : i < 2 ^ 16 := Nat.lt_of_lt_of_le hlt hw.1
  obtain ⟨h1, h2⟩ := handle_make hlt' (shaped_generation (hw.2.2.2.2 _ (mk_mem_cells.2 hen))).2
  have h0 : (refAt p i e.generation).slot.toNat = i := toNat_ofNat16 hlt'
  rw [← h]
  unfold handleOf State.resolveHandle
  rw [h0]
  simp only [refAt, h1, h2, ← hi, ← hg]

/-! ## One capability slot more -/

/-- The record of the process slot of `p` has room for `n` more capability slots, ordinary. -/
def Spare (s : State) (p : ObjectRef) (n : Nat) : Prop :=
  ∀ sl, s.objects.slot? .process p.slot.toNat = some sl →
    (sl.record.get .capabilitySlots).ordinary.toNat + n ≤
      (sl.record.get .capabilitySlots).limit.toNat

/-- A filling fails for the quota alone. -/
theorem place_succeeds (ho : Occupied s p) (hq : Spare s p 1) (i : Nat) (c : Capability)
    (P : EntryRef) : ∃ s' R, s.place p i c P = .ok (s', R) := by
  obtain ⟨sl, hs, -⟩ := ho
  have h1 : (sl.record.get .capabilitySlots).ordinary.toNat + (1 : UInt64).toNat ≤
    (sl.record.get .capabilitySlots).limit.toNat := hq sl hs
  rw [place_writes (Or.inr rfl), State.charge, State.withRecord, hs]
  simp only [Krepi.Proofs.Objects.Refinement.quota_charge_ordinary_eq, h1, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/-- What one capability slot charged to `p` keeps. -/
structure OneCharged (s s' : State) (p : ObjectRef) : Prop where
  same : SameSlots s.objects s'.objects
  table : s.objects.WellFormed → s'.objects.WellFormed
  spare : ∀ n, Spare s p (n + 1) → Spare s' p n

theorem charged_of (ho : Occupied s p)
    (h : ∃ sl r', s.objects.slot? .process p.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = s.objects.setSlot .process p.slot.toNat { sl with record := r' }) :
    OneCharged s s' p := by
  obtain ⟨sl, r', hs, hr, he⟩ := h
  obtain ⟨x, hx, hl⟩ := ho
  cases hs.symm.trans hx
  refine ⟨by rw [he]; exact sameSlots_setRecord hs r', fun hw => ?_, fun n hq y hy => ?_⟩
  · obtain ⟨g1, g2, -⟩ := wf_shaped hw hs
    rw [he]
    exact wellFormed_setSlot hw (by decide) hs
      ⟨g1, g2, Or.inl ⟨rfl, ((liveAt_iff _ _).1 hl).1⟩⟩ rfl rfl rfl
  · rw [he, slot?_setSlot_self _ (by rw [hs]; rfl)] at hy
    cases hy
    obtain ⟨h1, -, h2⟩ := charge_get hr .capabilitySlots
    have h3 := hq sl hs
    simp only [and_self, ↓reduceIte, UInt64.toNat_one] at h2
    rw [h1, h2]
    omega

/-- An installation keeps the invariants, for a process of any pool number. -/
theorem install_keeps {k : Kind} {h : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (ho : Occupied s p) (hi : s.install p slot k cr rt g = .ok (s', h)) :
    s'.WellFormed ∧ s'.Holds ∧ OneCharged s s' p := by
  have hC := charged_of ho (installCall_objects hi).1
  obtain ⟨p₀, hp, ha⟩ := occupied_alive ho
  rw [hp.install] at hi
  exact ⟨installCall_wellFormed hw ha hi, installCall_holds hw hh ha hi, hC⟩

/-- A reservation keeps the invariants, for a receiver of any pool number. -/
theorem reserve_keeps (hw : s.WellFormed) (hh : s.Holds) (ho : Occupied s p)
    (hi : s.reserve q hd rt mode p slot = .ok (s', r)) :
    s'.WellFormed ∧ s'.Holds ∧ OneCharged s s' p := by
  have hC := charged_of ho (reserveCall_objects hi).1
  obtain ⟨p₀, hp, ha⟩ := occupied_alive ho
  rw [(SamePlace.refl q).reserve hp] at hi
  exact ⟨reserveCall_wellFormed hw ha hi, reserveCall_holds hw hh ha hi, hC⟩

/-! ## The checks after the installation -/

/-- No live reference of a path is marked. -/
theorem unmarked_iff {l : List EntryRef} : s.markedAncestor l = false ↔
    ∀ y ∈ l, s.live y = true → (s.entryOf y).revocation = .clear := by
  unfold State.markedAncestor
  rw [List.any_eq_false]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  cases h : s.live y
  · simp
  · obtain ⟨x, hx, -, -, -, hx'⟩ := live_cell h
    rw [hx, hx']
    cases hr : x.revocation <;> simp [hr]

/-- No live ancestor of a resolved handle is marked. -/
theorem resolve_unmarked {c : Checks} {i : Nat} (hw : s.WellFormed)
    (h : s.resolveHandle p hd c = .ok (i, e)) : s.markedAncestor e.path = false := by
  obtain ⟨rfl, -, -, hv, -⟩ := target_ok hw h
  unfold State.resolveHandle at h
  extract_lets _ e' _ _ _ j4 j3 _ _ _ at h
  have h1 : j3 () = .ok _ := (ite_throw_ok (ite_throw_ok (ite_throw_ok (ite_throw_ok h).2).2).2).2
  have h2 : j4 () = .ok (Handle.slot hd, e) := by
    simp only [j3] at h1
    repeat' split at h1
    all_goals first | exact h1 | exact absurd h1 (cap_throw_bind_ne _ _ _)
  have h3 := (ite_throw_ok (ite_throw_ok h2).2).1
  rw [show e' = e from hv, Bool.or_eq_true, not_or] at h3
  exact Bool.eq_false_iff.2 h3.2

/-- An installation leaves the other target slots and what a source gives. -/
theorem install_reads {k : Kind} {h : UInt64} (hw : s.WellFormed) (hh : s.Holds)
    (ho : Occupied s p) (hi : s.install p slot k cr rt g = .ok (s', h)) :
    (∀ j, j ≠ slot.toNat → s'.checkTarget p j = s.checkTarget p j) ∧
      ∀ {q hd n i e}, s.resolveHandle q hd (.source n) = .ok (i, e) →
        s'.resolveHandle q hd (.source n) = .ok (i, e) ∧ s'.newPath q i e = s.newPath q i e := by
  have hS := (install_keeps hw hh ho hi).2.2.same
  obtain ⟨p₀, hp, ha⟩ := occupied_alive ho
  rw [hp.install] at hi
  obtain ⟨-, -, hlt, -, -, ht, R, hpl, -⟩ := install_ok hi
  obtain ⟨-, hT, -⟩ := placeRoot_after hpl
  have hF := placeFill hw hh.1 ha hlt ht (c := installCap k cr rt g) (Or.inl rfl) .none
  rw [← hp.1] at hF hT
  have hE : ∀ a b, ¬(a = p.slot.toNat ∧ b = slot.toNat) → s'.entry? a b = s.entry? a b :=
    fun _ _ h => by rw [entry?_of_tables hT, hF.entry?, ite_eq_right h]
  refine ⟨fun j hj => ?_, fun {q hd n i e} hr => ?_⟩
  · unfold State.checkTarget State.view
    rw [hE _ _ fun h => hj h.2]
  have hU := resolve_unmarked hw hr
  obtain ⟨rfl, -, hen, -, hu, -, -, -, hres, -⟩ := resolveHandle_ok hr
  have hve := (target_ok hw hr).2.2.2.1
  have hfl : e.filled = true := by unfold Entry.filled; rw [hu]
  have hne : ¬(q.slot.toNat = p.slot.toNat ∧ Handle.slot hd = slot.toNat) := fun hn => by
    obtain ⟨e₀, h0, h1, -⟩ := hF.old
    rw [hn.1, hn.2, h0] at hen
    cases hen; rw [hfl] at h1; cases h1
  have hv : s'.view q (Handle.slot hd) = s.view q (Handle.slot hd) := by
    unfold State.view; rw [hE _ _ hne]
  have hP : ∀ y ∈ e.path, s'.live y = s.live y := fun y hy => by
    rw [live_of_tables hT]
    exact hF.live_ne (hF.refs_ne hh.2.2.1 (mk_mem_cells.2 hen) hfl y (by simp [Entry.refs, hy]))
  have hU' : s'.markedAncestor e.path = false := unmarked_iff.2 fun y hy hl => by
    rw [hP y hy] at hl
    rw [entryOf_of_tables hT, hF.entryOf_of_live hl]
    exact unmarked_iff.1 hU y hy hl
  obtain ⟨x, hx⟩ := hres rfl
  obtain ⟨x', hx'⟩ := resolves_iff.1 ((resolves_sameSlots hS _ _).trans (resolves_iff.2 ⟨x, hx⟩))
  refine ⟨?_, ?_⟩
  · rw [← hr]
    unfold State.resolveHandle
    simp only [show s'.slots = s.slots by unfold State.slots; rw [hS.1], hv, hve, hx, hx', hU, hU']
  · unfold State.newPath State.childPath
    rw [filter_live_congr hP]

/-! ## The steps of a delivery -/

theorem install_succeeds (ho : Occupied s p) (hq : Spare s p 1) (hlt : slot.toNat < s.slots)
    (ht : s.checkTarget p slot.toNat = .ok ()) (hc : ∃ sl, s.objects.resolve cr .thread = .ok sl) :
    ∃ s' h, s.install p slot .reply cr REPLY_RIGHTS g = .ok (s', h) := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨s', R, hp⟩ := place_succeeds ho hq slot.toNat (installCap .reply cr REPLY_RIGHTS g) .none
  refine ⟨s', Handle.make slot.toNat R.generation.toNat, ?_⟩
  have h0 : (REPLY_RIGHTS != 0 && Rights.holds (kindRights .reply) REPLY_RIGHTS.toNat) = true := by
    decide
  unfold State.install
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.not_le.2 hlt, objectKind, hx,
    ht]
  exact congrArg (· >>= fun y => pure (y.1, Handle.make slot.toNat y.2.generation.toNat)) hp

theorem reserve_succeeds {i : Nat} {src : EntryRef} {path : List EntryRef} (ho : Occupied s p)
    (hq : Spare s p 1) (hwf : Rights.wellFormed rt.toNat = true) (hlt : slot.toNat < s.slots)
    (hs : s.resolveHandle q hd (.source rt.toNat) = .ok (i, e))
    (ht : s.checkTarget p slot.toNat = .ok ()) (hn : s.newPath q i e = .ok (src, path)) :
    ∃ s' r, s.reserve q hd rt mode p slot = .ok (s', r) := by
  obtain ⟨s1, R, hp⟩ := place_succeeds ho hq slot.toNat
    ⟨reservedState mode, e.kind, UInt8.ofNat rt.toNat, e.object, e.badge, path⟩ src
  unfold State.reserve
  cases mode <;> simp only [reservedState] at hp <;>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.not_le.2 hlt, hs, ht, hn,
      placing_ok_bind, hp] <;>
    exact ⟨_, _, rfl⟩

/-- A new reservation passes the checks of its commit. -/
theorem reserve_checkCommit (hw : s.WellFormed) (hh : s.Holds) (ho : Occupied s p)
    (hi : s.reserve q hd rt mode p slot = .ok (s', r)) : ∃ e, s'.checkCommit r = .ok e := by
  have hM := (reserve_keeps hw hh ho hi).2.1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨p₀, hp, ha⟩ := occupied_alive ho
  rw [(SamePlace.refl q).reserve hp] at hi
  obtain ⟨hwf, hlt, i, x, src, path, s1, hs, ht, hn, hpl, hm⟩ := reserve_ok hi
  obtain ⟨-, -, hse, -, -, -, hg, hrev, -⟩ := source_ok hw hs
  rw [← (newPath_ok hn).1] at hse
  obtain ⟨-, hr, hlen, hbd, hP, hpath, hk, hob, hrt, hbg⟩ :=
    child_facts hw hs hn (mask_ok hwf hg) (Or.inl rfl)
  have hc := placeChild_child (c := ⟨reservedState mode, x.kind, UInt8.ofNat rt.toNat, x.object,
    x.badge, path⟩) hw hh ha hlt ht (reservedState_filled mode) hr hlen hbd hP hpath hk hob hrt hbg
  obtain ⟨hR, hT, -⟩ := place_after hpl
  rw [linked_eq hP] at hT
  rw [← hR] at hc hT
  -- the state after the filling, but for the `moving` of the source
  have hLX : s'.live = s1.live ∧ ∀ y, eraseE (s'.entryOf y) = eraseE (s1.entryOf y) := by
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨moving_live (setMoving_erase r), moving_entryOf (setMoving_erase r)⟩
  rw [live_of_tables hT, entryOf_of_tables hT] at hLX
  obtain ⟨hL, hX⟩ := hLX
  have hlr : s'.live r = true := by rw [hL]; exact hc.live_R
  have hsrc : s'.live src = true := by rw [hL]; exact (hc.live_iff src).2 (Or.inl hP)
  obtain ⟨e, hd, hfl, hce, hcr, hee⟩ := live_cell hlr
  have he := hX r
  rw [hee, hc.entryOf_R] at he
  obtain ⟨hst, hpe⟩ := eraseE_eq he
  replace hpe : e.path = src :: x.path.filter s.live := by rw [← hse]; exact hpe.trans hpath
  have hrs : s'.reservedAt r = true := reservedAt_of_live hlr (by
    rw [hee]; unfold Entry.reserved; rw [hst]; cases mode <;> rfl)
  have hmk : s'.markedAncestor (src :: x.path.filter s.live) = false :=
    unmarked_iff.2 fun y hy _ => by
      have h1 : s.live y = true ∧ (s.entryOf y).revocation = .clear := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hP, by rw [hse]; exact hrev⟩
        · obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
          exact ⟨h2, unmarked_iff.1 (resolve_unmarked hw hs) y h1 h2⟩
      exact (congrArg Entry.revocation (hX y)).trans ((hc.core h1.1).2.2.2.2.2.1.trans h1.2)
  obtain ⟨z, hz, -, -, -, hz'⟩ := live_cell hsrc
  have hmv := hM _ hce hfl
  unfold State.moveOk at hmv
  simp only [hcr, hpe, List.headD_cons, hsrc, hz', Bool.and_eq_true] at hmv
  have h2 : (e.state == .reservedMove && !(z.moving == r)) = false := by
    rw [← Bool.not_eq_true', Bool.not_and, Bool.not_not]
    simpa only [bne, Bool.not_true, Bool.or_false] using hmv.2
  refine ⟨e, ?_⟩
  unfold State.checkCommit
  rw [hd]
  simp only [hrs, hmk, hpe, List.headD_cons, hsrc, hz, Option.any_some, Bool.true_and, h2,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Two entries of two slots that a predicate counts. -/
theorem two_le_count {P : Entry → Bool} {a i b j : Nat} {x y : Entry} (hx : s.entry? a i = some x)
    (hy : s.entry? b j = some y) (hne : a ≠ b ∨ i ≠ j) (h1 : P x = true) (h2 : P y = true)
    (h0 : P default = false) : 2 ≤ (s.tables.map (·.countP P)).sum := by
  have k1 := sum_countP_setEntry s P hy default
  have hx' : (s.setEntry b j default).entry? a i = some x := by
    rw [entry?_setEntry_ne _ _ hne]; exact hx
  have k2 := sum_countP_setEntry (s.setEntry b j default) P hx' default
  simp only [h1, h2, h0, Bool.false_eq_true, ↓reduceIte] at k1 k2
  omega

/-- A commit whose checks pass succeeds: the deletion of the source of a move releases nothing,
since the reservation counts for the same object. -/
theorem commit_succeeds (hw : s.WellFormed) (hh : s.Holds) (ho : s.objects.WellFormed)
    (hc : s.checkCommit r = .ok e) :
    ∃ s', s.commit r = .ok (s', Handle.make r.slot.toNat r.generation.toNat) ∧
      SameSlots s.objects s'.objects := by
  obtain ⟨hd, hr, hm, -⟩ := checkCommit_ok hc
  obtain ⟨hst, hfl⟩ := reserved_state hd hr
  rcases hst with hst | hst
  · refine ⟨commitSet s r e, ?_, sameSlots_refl _⟩
    unfold State.commit
    simp only [hc, placing_ok_bind, hst]
    rfl
  obtain ⟨hl, hmv⟩ := hm hst
  generalize hsrc : e.path.headD .none = src at hl hmv
  obtain ⟨x, hx, hxf, hxc, hxr, hxe⟩ := live_cell hl
  rw [hx, Option.any_some, beq_iff_eq] at hmv
  have hlr := live_of_reservedAt hr
  -- the source is usable, so another entry than the reservation
  have hxu : x.state = .usable := by
    have h1 := hh.2.2.2.2.2.2.2.2.2.2 _ hxc hxf
    unfold State.moveOk at h1
    simp only [hmv, (live_iff.1 hlr).1, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1.1
  have hne : src.process.toNat ≠ r.process.toNat ∨ src.slot.toNat ≠ r.slot.toNat := by
    by_cases h1 : src.process.toNat = r.process.toNat ∧ src.slot.toNat = r.slot.toNat
    · rw [deref?_eq, h1.1, h1.2, ← deref?_eq, hd] at hx
      cases hx; rw [hxu] at hst; cases hst
    · omega
  -- they name one object
  have hsame : x.kind = e.kind ∧ x.object = e.object := by
    have h1 := hh.2.2.2.2.2.2.1 _ (mk_mem_cells.2 hd) hfl
    have hn : s.nearest e.path = src := by
      cases hp : e.path with
      | nil => rw [hp] at hsrc; rw [← hsrc] at hl; cases hl
      | cons y l =>
        obtain rfl : y = src := by rw [hp] at hsrc; exact hsrc
        simp [State.nearest, hl]
    unfold State.attenuated at h1
    simp only [hn, (live_iff.1 hl).1, hxe, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2⟩
  have hU := usable_commit hd hfl
  obtain ⟨hE, hO, hR, hL, hC, hP, hA, hN, hV, -⟩ := hh
  obtain ⟨-, -, -, hL', -, -, -, hN', hV'⟩ := (usable_iff (s := commitSet s r e)).1
    (by unfold commitSet; rw [hU]; exact usable_iff.2 ⟨hE, hO, hR, hL, hC, hP, hA, hN, hV⟩)
  have hx' : (commitSet s r e).entry? src.process.toNat src.slot.toNat = some x := by
    unfold commitSet; rw [entry?_setEntry_ne _ _ hne]; exact hx
  have hd' : (commitSet s r e).entry? r.process.toNat r.slot.toNat =
      some { e with state := .usable } :=
    entry?_setEntry_self _ (by rw [← deref?_eq, hd]; rfl)
  have hq : releasedAfter (commitSet s r e) x = none := by
    cases h : releasedAfter (commitSet s r e) x with
    | none => rfl
    | some item =>
      obtain ⟨a, sl, w, hR⟩ := releases_of h
      have h1 := hN' a (mem_pool_all a) _ (slot?_eq_some_iff.1 hR.slot).1
      have hres : resolves (commitSet s r e).objects x.object x.kind = true :=
        resolves_iff.2 ⟨sl, hR.object⟩
      have hk : x.kind ≠ .reply := by intro h0; have := hR.pool; rw [h0] at this; cases this
      have h2 := two_le_count (P := (commitSet s r e).countsFor a x.object.slot.toNat) hx' hd' hne
        (by rw [countsFor_eq]; simp [hxf, hk, hR.pool, hres])
        (by rw [countsFor_eq]; simp [Entry.filled, ← hsame.1, ← hsame.2, hk, hR.pool, hres]) rfl
      rw [holders_eq] at h1
      have h3 := hR.count
      omega
  obtain ⟨t, -, -, hCr, hrm⟩ := remove_order (s := commitSet s r e)
    ⟨⟨commitSet_wellFormed hw hd hfl, hx', hxf⟩, hL', hV', ho, Or.inr (releaseKeys_nil hq)⟩
  have hCr' := credited_emptied hCr src.slot.toNat x
  obtain ⟨u, hu, hSu⟩ : ∃ u, (commitSet s r e).remove src.process.toNat src.slot.toNat = .ok u ∧
      SameSlots s.objects u.objects := by
    obtain ⟨sl, r', hsl, -, h1⟩ := hCr'.objects
    have hS := sameSlots_setRecord hsl r'
    rw [← h1] at hS
    rw [hrm]
    cases hn : countAfter (commitSet s r e) x with
    | none => exact ⟨_, drop_none hCr' hn, hS⟩
    | some n => obtain ⟨a, -, h1⟩ := drop_some hCr' hn hq; exact ⟨_, h1, hS⟩
  refine ⟨u, ?_, hSu⟩
  unfold commitSet at hu
  unfold State.commit
  simp only [hc, placing_ok_bind, hst, hsrc, beq_self_eq_true, ↓reduceIte, hu]
  rfl

/-! ## The delivery -/

/-- The capability side of a delivery succeeds when its checks passed on the state before it. The
premise on the quota is that of `call` and `receive`. -/
theorem deliverCaps_succeeds {a : State} {f : EntryRef → ObjectRef} {slots : UInt64 × UInt64}
    {t : Option QueuedTransfer} (hw : a.WellFormed) (hh : a.Holds) (hf : a.objects.WellFormed)
    (ho : Occupied a p) (hcr : ∃ sl, a.objects.resolve cr .thread = .ok sl)
    (hq : ∀ slot, a.objects.slot? .process p.slot.toNat = some slot →
      let item := slot.record.get .capabilitySlots
      item.ordinary.toNat + (if t.isSome then 2 else 1) ≤ item.limit.toNat)
    (hrs : slots.1.toNat < a.slots) (hr : a.checkTarget p slots.1.toNat = .ok ())
    (ht : ∀ x, t = some x → slots.1 ≠ slots.2 ∧ slots.2.toNat < a.slots ∧
      a.checkTarget p slots.2.toNat = .ok () ∧ Rights.wellFormed x.rights.toNat = true ∧
      ∃ i e y, a.resolveHandle (f x.source) (handleOf x.source) (.source x.rights.toNat) =
        .ok (i, e) ∧ a.newPath (f x.source) i e = .ok y) :
    ∃ c1 rh, a.install p slots.1 .reply cr REPLY_RIGHTS g = .ok (c1, rh) ∧
      c1.WellFormed ∧ c1.Holds ∧ SameSlots a.objects c1.objects ∧
      match t with
      | none => deliverCaps a f p cr slots g t =
          .ok (c1, rh, 0, State.installKeys p slots.1 .reply cr)
      | some x => ∃ c2 res c3 th,
          c1.reserve (f x.source) (handleOf x.source) x.rights x.mode p slots.2 = .ok (c2, res) ∧
          c2.WellFormed ∧ c2.Holds ∧ SameSlots a.objects c2.objects ∧
          c2.commit res = .ok (c3, th) ∧
          deliverCaps a f p cr slots g t = .ok (c3, rh, th, State.installKeys p slots.1 .reply cr ++
            c1.reserveKeys (f x.source) (handleOf x.source) p slots.2 ++ c2.commitKeys res) := by
  have hq1 : Spare a p 1 := fun sl hs => Nat.le_trans
    (Nat.add_le_add_left (by split <;> decide) _) (hq sl hs)
  obtain ⟨c1, rh, hi⟩ := install_succeeds (g := g) ho hq1 hrs hr hcr
  obtain ⟨w1, h1, S1, F1, Q1⟩ := install_keeps hw hh ho hi
  refine ⟨c1, rh, hi, w1, h1, S1, ?_⟩
  cases t with
  | none => simp only [deliverCaps, hi, placing_ok_bind]; rfl
  | some x =>
    obtain ⟨hne, hlt, hct, hwf, i, e, ⟨src, path⟩, hs, hn⟩ := ht x rfl
    obtain ⟨hT, hR⟩ := install_reads hw hh ho hi
    obtain ⟨hs', hn'⟩ := hR hs
    have o1 := occupied_sameSlots S1 ho
    obtain ⟨c2, res, hv⟩ := reserve_succeeds (mode := x.mode) o1 (Q1 1 hq) hwf
      (by unfold State.slots; rw [S1.1]; exact hlt) hs'
      (by rw [hT _ fun h => hne (UInt64.toNat_inj.1 h.symm)]; exact hct) (by rw [hn']; exact hn)
    obtain ⟨w2, h2, S2, F2, -⟩ := reserve_keeps w1 h1 o1 hv
    obtain ⟨e', hc⟩ := reserve_checkCommit w1 h1 o1 hv
    obtain ⟨c3, hc3, -⟩ := commit_succeeds w2 h2 (F2 (F1 hf)) hc
    refine ⟨c2, res, c3, _, hv, w2, h2, sameSlots_trans S1 S2, hc3, ?_⟩
    simp only [deliverCaps, hi, hv, hc3, placing_ok_bind]; rfl

/-- A delivery changes process records alone: every slot keeps its state and generation. -/
theorem deliverCaps_sameSlots {a c' : State} {f : EntryRef → ObjectRef} {slots : UInt64 × UInt64}
    {t : Option QueuedTransfer} {rh th : UInt64} {ks : List Key} (hw : a.WellFormed) (hh : a.Holds)
    (hf : a.objects.WellFormed) (ho : Occupied a p)
    (h : deliverCaps a f p cr slots g t = .ok (c', rh, th, ks)) :
    SameSlots a.objects c'.objects := by
  obtain ⟨c1, hi, ht⟩ := deliverCaps_ok h
  obtain ⟨w1, h1, S1, F1, -⟩ := install_keeps hw hh ho hi
  rcases ht with ⟨-, rfl, -⟩ | ⟨x, c2, res, -, hv, hc, -⟩
  · exact S1
  have o1 := occupied_sameSlots S1 ho
  obtain ⟨w2, h2, S2, F2, -⟩ := reserve_keeps w1 h1 o1 hv
  obtain ⟨e, he, -⟩ := commit_ok hc
  obtain ⟨u, hu, S3⟩ := commit_succeeds w2 h2 (F2 (F1 hf)) he
  rw [hc] at hu
  cases hu
  exact sameSlots_trans (sameSlots_trans S1 S2) S3

/-! ## The number of keys -/

theorem objectKey_length (o : ObjectRef) (k : Kind) : (objectKey o k).length ≤ 1 := by
  unfold objectKey; split <;> simp

theorem installKeys_length (k : Kind) : (State.installKeys p slot k cr).length ≤ 3 := by
  have := objectKey_length cr k
  unfold State.installKeys
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem reserveKeys_length : (s.reserveKeys q hd p slot).length ≤ 5 := by
  unfold State.reserveKeys
  split
  · rename_i src e _
    have h1 := objectKey_length e.object e.kind
    have h2 := List.length_filter_le s.live [src, if s.live src then
      ((s.deref? src).map (·.lastChild)).getD .none else .none]
    unfold State.placeKeys
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at h2 ⊢
    omega
  · simp

theorem removeKeys_length (a i : Nat) : (s.removeKeys a i).length ≤ 10 := by
  unfold State.removeKeys
  split
  · rename_i e _
    have h1 := objectKey_length e.object e.kind
    have h2 := List.length_filter_le s.live
      [e.previous, e.next, e.firstChild, e.lastChild, s.nearest e.path]
    have h3 : (s.releaseKeys e).length ≤ 2 := by
      unfold State.releaseKeys; repeat' split
      all_goals simp
    split
    · simp
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at h2 ⊢
    omega
  · simp

theorem deliverCaps_length {a c' : State} {f : EntryRef → ObjectRef} {slots : UInt64 × UInt64}
    {t : Option QueuedTransfer} {rh th : UInt64} {ks : List Key}
    (h : deliverCaps a f p cr slots g t = .ok (c', rh, th, ks)) : ks.length ≤ 19 := by
  obtain ⟨c1, -, ht⟩ := deliverCaps_ok h
  have h1 := installKeys_length (p := p) (cr := cr) (slot := slots.1) .reply
  rcases ht with ⟨-, -, -, rfl⟩ | ⟨x, c2, res, -, -, -, rfl⟩
  · omega
  · have h2 := reserveKeys_length (s := c1) (q := f x.source) (hd := handleOf x.source) (p := p)
      (slot := slots.2)
    have h3 : (c2.commitKeys res).length ≤ 11 := by
      unfold State.commitKeys
      repeat' split
      all_goals first | exact Nat.succ_le_succ (removeKeys_length _ _) | simp
    simp only [List.length_append]
    omega

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
