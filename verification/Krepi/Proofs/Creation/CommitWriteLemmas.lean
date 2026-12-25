module

public import Krepi.SpecProperties.Creation.Properties
public import Krepi.Proofs.Creation.CommitStateLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Creation.BootLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.SpawnTableLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the charges and the write set of `spawn_commit`

Read off the state after a commit (`CommitStateLemmas.after`):

- the slots of the object table, with the quota records of the creator and of the child
  (`objects`), and from them the charges, the owners and the first capabilities. With the parts of
  the other entries this is the whole of `CreationCharged` (`creationCharged`);
- the write set (`spawnCommit_writes`): nothing changes outside the items of `State.commitKeys`,
  and these are at most 31, since the thread that makes the call is also the thread of the dispatch
  that the commit charges.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.CommitWriteLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed Handle.slot)
open Krepi.Spec.Objects (Item Kernel Kind ObjectRef Pool Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapFrameLemmas (countAt_addCount)
open Krepi.Proofs.Capabilities.CapTableLemmas (not_live_none slots_le toNat_ofNat16)
open Krepi.Proofs.Capabilities.PlaceLemmas (checkTarget_ok placed)
open Krepi.Proofs.Creation.CommitStateLemmas
open Krepi.Proofs.Creation.GiveLemmas (sourceOf)
open Krepi.Proofs.Creation.InstallEffectLemmas (Installed resolve_iff target_lt unlinked_eq)
open Krepi.Proofs.Creation.LedgerLemmas (owned commitLedgerKeys)
open Krepi.Proofs.Creation.LinkLemmas (length_linkChild slot_of_objectAt)
open Krepi.Proofs.Creation.OccupyLemmas
open Krepi.Proofs.Creation.OccupyStepLemmas
open Krepi.Proofs.Creation.SpawnLemmas (Steps firstCap)

variable {s s' : State} {decode : ClassDecoding} {creator thread : ObjectRef}
  {a : CommitArguments} {now : UInt64} {k : Checked} {caps : Composed} {new : FirstCaps.Spawned}
  {y : Slot} {step : Step}

/-! ## The object table after a commit -/

/-- `fill` keeps the record of the kernel domain and the counts of the pools. -/
private theorem fill_frame (k : Kernel) (p : Nat) (n : UInt64) :
    (fill k p n).table.kernel = k.table.kernel ∧
      ∀ u, (fill k p n).table.counts u = k.table.counts u := by
  cases h : k.table.slot? .process p with
  | none => rw [fill_of_none h]; exact ⟨rfl, fun _ => rfl⟩
  | some sl => rw [fill_table h]; exact ⟨setSlot_kernel _ _ _ _, counts_setSlot _ _ _ _⟩

/-- The layer below makes as many initial capabilities as were staged. -/
private theorem length_initial (k : Checked) (p t : UInt64) :
    ((layerArgs k).initial p t).length = (initialSlots k.staged).length := by
  rw [SpawnLemmas.initial_length]
  by_cases h1 : k.staged.request.processMask = 0 <;>
    by_cases h2 : k.staged.request.threadMask = 0 <;>
      simp [layerArgs, initialSlots, h1, h2] <;> omega

/-- **The object table after a commit**: the slots of the child, of its thread and of the creator,
whose record had room for two capability slots, and every other slot as before; the record of the
kernel domain, and the counts of the other pools, as before. -/
theorem objects (h : Commit s decode creator thread a k caps new y) : ∃ cs x,
    PairFacts s.core.caps.kernel creator k.staged.request.shares (UInt64.ofNat k.pages) cs x y
      new.child.slot new.thread.slot ∧
    cs.record.check .capabilitySlots 2 = .ok () ∧
    (∀ u j, caps.kernel.table.slot? u j =
      if u = .process ∧ j = new.child.slot.toNat then some (taken (.process creator) x (addUse
        (startRecord s.core.table k.staged.request.shares (UInt64.ofNat k.pages))
          .capabilitySlots (UInt64.ofNat (initialSlots k.staged).length)))
      else if u = .thread ∧ j = new.thread.slot.toNat then
        some (taken (.process creator) y y.record)
      else if u = .process ∧ j = creator.slot.toNat then some { cs with
        record := addUse (creatorRecord cs.record k.staged.request.shares) .capabilitySlots 2 }
      else s.core.table.slot? u j) ∧
    caps.kernel.table.kernel = s.core.table.kernel ∧
    ∀ u, u ≠ .process → u ≠ .thread →
      caps.kernel.table.counts u = s.core.table.counts u := by
  obtain ⟨kn, _, _, _, cs, x, hS, -, -, hF, rfl, -, -⟩ := h.layer
  obtain ⟨hr, -, hK⟩ := hS.kernel
  rw [length_initial] at hK
  have hne := pair_ne hF
  obtain ⟨f1, f2⟩ := pair_frame s.core.caps.kernel creator k.staged.request.shares
    (UInt64.ofNat k.pages) cs x y new.child.slot.toNat new.thread.slot.toNat
  refine ⟨cs, x, hF, ?_, fun u j => ?_, ?_, fun u h1 h2 => ?_⟩
  · have := hr _ ((pair_slot? hF _ _).trans ((ite_eq_right fun e => hne e.2).trans
      ((ite_eq_right (by simp)).trans (ite_eq_left ⟨rfl, rfl⟩))))
    rw [check_iff] at this ⊢
    exact this
  · rw [hK, fill_slot?, fill_slot?, pair_slot? hF]
    by_cases h1 : u = .process ∧ j = new.child.slot.toNat
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [Ne.symm hne, and_self, and_false, ↓reduceIte]
      rfl
    by_cases h2 : u = .process ∧ j = creator.slot.toNat
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [hne, and_self, and_false, reduceCtorEq, false_and, ↓reduceIte]
      rfl
    · simp only [h1, h2, ↓reduceIte]
      rfl
  · rw [hK, (fill_frame _ _ _).1, (fill_frame _ _ _).1, f1]; rfl
  · rw [hK, (fill_frame _ _ _).2, (fill_frame _ _ _).2, f2, ite_eq_right (by simp [h1, h2])]; rfl

/-- The slot of the child is within the list of the address spaces. -/
private theorem child_lt (h : Commit s decode creator thread a k caps new y) (hs : s.Holds) :
    new.child.slot.toNat < s.core.spaces.length := by
  have hE := h.entered (now := 0)
  rw [hs.1.2.2.1 s.core.spaces.length (by simp), ← hE.capacity]
  exact (slot_of_objectAt hE.process.new).2

/-! ## The charges -/

private theorem toNat_add_le {a b l : UInt64} (h : a.toNat + b.toNat ≤ l.toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h l.toNat_lt)]

/-- An entry that a commit makes for the creator is the first capability of its object. -/
private theorem first_entry {kd : Kind} {slot : UInt64} {o : ObjectRef}
    (h : SpawnTableLemmas.NewEntry s.core.caps caps creator slot kd o) :
    ∃ e ∈ caps.state.entry? creator.slot.toNat slot.toNat, e.state = .usable ∧
      e.epoch = creator.generation ∧ e.kind = kd ∧ e.object = o ∧
      e.rights.toNat = (firstCap kd o).rights.toNat ∧ e.badge = 0 ∧ e.path = [] ∧
      e.previous = .none ∧ e.next = .none ∧ e.revocation = .clear ∧ e.moving = .none ∧
      e.generation = (s.core.caps.state.view creator slot.toNat).generation := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := unlinked_eq
    (e := placed s.core.caps.state creator slot.toNat (firstCap kd o) .none) h2
  exact ⟨e, h1, k1, k3, k4, k7, congrArg _ k5, k8, k10, k11, h3, k6, k9, k2⟩

/-- **`CreationCharged` holds.** The part on `spawn_commit` is read off the state after a commit;
the others are those of the lemmas on their entries. -/
theorem creationCharged : CreationCharged := by
  refine ⟨CreateLemmas.createEndpoint_charged, CreateLemmas.createNotification_charged,
    fun s s' decode creator thread a now step hf hs _ e => ?_,
    fun _ _ _ _ _ _ hf hs e => BootLemmas.bootRoot_charged hf hs e⟩
  obtain ⟨-, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  have hE := h.entered (now := now)
  obtain ⟨cs, x, hF, hroom, hslot, hkernel, -⟩ := objects h
  obtain ⟨_, _, _, _, _, _, hS, -, hG, -⟩ := h.layer
  obtain ⟨n1, n2⟩ := SpawnTableLemmas.Steps.new_entries hS hG
  obtain ⟨ha, z, hz, -⟩ := h.asid
  have hne := pair_ne hF
  refine ⟨_, h.checked.staged, _, h.childOf_after hs, _, hE.thread.new, fun i _ => ?_,
    fun i _ => ?_, hkernel, ⟨?_, hE.process.new, hE.process.owner, first_entry n1⟩,
    ⟨?_, hE.thread.new, hE.thread.owner, first_entry n2⟩, ?_, _, ha, z, hz, ?_, ?_⟩
  · -- the creator
    rw [show quotaOf (after s creator thread a now k caps new y).core creator i =
        (addUse (creatorRecord cs.record k.staged.request.shares) .capabilitySlots 2).get i from
      congrArg (fun o => (o.map (·.record.get i)).getD .zero) ((hslot .process _).trans
        ((ite_eq_right fun e => hne e.2).trans ((ite_eq_right (by simp)).trans
          (ite_eq_left ⟨rfl, rfl⟩)))),
      show quotaOf s.core creator i = cs.record.get i from
        congrArg (fun o => (o.map (·.record.get i)).getD .zero) (resolve_slot? hF.live).1]
    have hc := fun j => checkShare_iff.1 (hF.share j)
    have hsub : ∀ j, ((cs.record.get j.item).limit - k.staged.request.shares.get j).toNat =
        (cs.record.get j.item).limit.toNat - (k.staged.request.shares.get j).toNat := fun j =>
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by have := hc j; omega))
    have h1 := toNat_add_le (a := (cs.record.get .childProcesses).ordinary) (b := 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) (hc .childProcesses))
    cases i
    · exact Prod.ext (hsub .childProcesses) (Prod.ext h1 rfl)
    · exact Prod.ext (hsub .endpoints) rfl
    · exact Prod.ext (hsub .notifications) rfl
    · exact Prod.ext rfl (Prod.ext (toNat_add_le (check_iff.1 hroom)) rfl)
    · exact Prod.ext (hsub .committedPages) rfl
    · exact Prod.ext (hsub .loadedPages) rfl
    · rfl
  · -- the child
    rw [show quotaOf (after s creator thread a now k caps new y).core new.child i =
        (addUse (startRecord s.core.table k.staged.request.shares (UInt64.ofNat k.pages))
          .capabilitySlots (UInt64.ofNat (initialSlots k.staged).length)).get i from
      congrArg (fun o => (o.map (·.record.get i)).getD .zero)
        ((hslot .process _).trans (ite_eq_left ⟨rfl, rfl⟩))]
    have hpages : (UInt64.ofNat k.pages).toNat = k.pages := UInt64.toNat_ofNat_of_lt'
      (Nat.lt_of_le_of_lt h.checked.within (Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
    have hgiven : (initialSlots k.staged).length < 2 ^ 64 := by
      have := h.fits.1
      simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq] at this
      have := this.1.1.2
      unfold SPAWN_GRANTS at this
      rw [initialSlots, List.length_append, List.length_append, List.length_map]
      by_cases h1 : k.staged.request.processMask = 0 <;>
        by_cases h2 : k.staged.request.threadMask = 0 <;> simp [h1, h2] <;> omega
    cases i
    · rfl
    · rfl
    · rfl
    · refine Prod.ext (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
        (Prod.ext ?_ rfl)
      show ((0 : UInt64) + _).toNat = _
      rw [UInt64.zero_add]; exact UInt64.toNat_ofNat_of_lt' hgiven
    · rfl
    · exact Prod.ext rfl (Prod.ext (hpages.trans h.checked.pages) rfl)
    · rfl
  · rw [show s.core.table.slot? .process _ = some x from hF.processVacant]
    exact hF.processFree
  · rw [show s.core.table.slot? .thread _ = some y from hF.threadVacant]
    exact hF.threadFree
  · rw [show SpecProperties.Loader.privatePagesOf k.staged.plan.segments +
      s.limits.imageStackPages.toNat = k.pages from h.checked.pages.symm]
    exact Nat.sub_add_cancel h.checked.frames
  · show s.core.asids.set k.asid ⟨true, (s.core.asids.getD k.asid default).generation + 1⟩ = _
    rw [List.getD_eq_getElem?_getD, hz]; rfl
  · show (s.core.spaces.set new.child.slot.toNat
      (some ⟨k.asid + 1, (s.core.asids.getD k.asid default).generation + 1⟩))[_]? = _
    rw [List.getElem?_set_self (child_lt h hs), List.getD_eq_getElem?_getD, hz]; rfl

/-! ## The items of a commit -/

/-- The items of the charge of the dispatch, as `State.commitKeys` lists them. -/
private def charged (c : Core) (thread : ObjectRef) : List Key :=
  match c.dispatch with
  | some d => if d.owner = thread then
      [.classLedger (c.ledger.state.recordAt thread.slot.toNat).cls,
        .slot .thread d.thread.slot.toNat] else []
  | none => []

private theorem charged_eq (c : Core) (thread : ObjectRef) :
    charged c thread = match owned c thread with
      | some d => [.classLedger (c.ledger.state.recordAt thread.slot.toNat).cls,
          .slot .thread d.thread.slot.toNat]
      | none => [] := by
  unfold charged owned
  cases c.dispatch with
  | none => rfl
  | some d =>
    by_cases h : d.owner = thread
    · simp only [h, Option.filter_some, beq_self_eq_true, ↓reduceIte]
    · simp only [h, Option.filter_some, beq_iff_eq, ↓reduceIte]

/-- The items that `State.commitKeys` lists for the child in process slot `p` and its thread in
slot `t`, some of them twice, with `q` for the tail of a queue and `d` for the charge of the
dispatch. -/
private def items (s : State) (creator thread : ObjectRef) (k : Checked) (p t : Nat)
    (q d : List Key) : List Key :=
  let r := k.staged.request
  let i := creator.slot.toNat
  [.slot .process i, .slot .process p, .slot .thread t, .counts .process, .counts .thread,
      .entry i r.processSlot.toNat, .entry i r.threadSlot.toNat] ++
    (if r.processMask ≠ 0 then [.entry p PROCESS_SLOT.toNat] else []) ++
    (if r.threadMask ≠ 0 then [.entry p THREAD_SLOT.toNat] else []) ++
    k.staged.grants.flatMap (s.core.grantKeys creator p) ++
    [.slot .thread thread.slot.toNat, .scheduler, .vmHead p] ++ q ++ d ++
    ((s.core.linksAt i).last.map (Key.slot .process)).toList

private theorem commitKeys_eq (h : Commit s decode creator thread a k caps new y) :
    ∃ q, q.length ≤ 1 ∧ s.commitKeys decode creator thread a = (items s creator thread k
      new.child.slot.toNat new.thread.slot.toNat q (charged s.core thread)).eraseDups := by
  obtain ⟨_, _, _, _, _, _, -, -, -, hF, -⟩ := h.layer
  have h1 : s.core.choosePool .process = .ok new.child.slot := by
    unfold Core.choosePool
    rw [show s.core.table.choose (s.core.table.number .process) .ordinary = _ from hF.process]
    rfl
  have h2 : s.core.choosePool .thread = .ok new.thread.slot := by
    unfold Core.choosePool
    rw [show s.core.table.choose (s.core.table.number .thread) .ordinary = _ from hF.thread]
    rfl
  refine ⟨if (List.range s.core.ready.length).any (fun i => s.core.ready.getD i false &&
    (s.core.ledger.state.recordAt i).effective == k.cls) then [.queueTail k.cls] else [],
    by split <;> simp, ?_⟩
  unfold State.commitKeys
  simp only [h.checks, h1, h2]
  rfl

/-- The items `K` hold those of a commit for the child in process slot `p` and its thread in slot
`t`, but for the tail of a queue and the VM head, which the state does not have. -/
private structure Covers (s : State) (creator thread : ObjectRef) (k : Checked) (p t : Nat)
    (K : List Key) : Prop where
  own : .slot .process creator.slot.toNat ∈ K
  child : .slot .process p ∈ K
  started : .slot .thread t ∈ K
  processes : .counts .process ∈ K
  threads : .counts .thread ∈ K
  processSlot : .entry creator.slot.toNat k.staged.request.processSlot.toNat ∈ K
  threadSlot : .entry creator.slot.toNat k.staged.request.threadSlot.toNat ∈ K
  processCopy : k.staged.request.processMask ≠ 0 → .entry p PROCESS_SLOT.toNat ∈ K
  threadCopy : k.staged.request.threadMask ≠ 0 → .entry p THREAD_SLOT.toNat ∈ K
  grants : ∀ g ∈ k.staged.grants, ∀ x ∈ s.core.grantKeys creator p g, x ∈ K
  caller : .slot .thread thread.slot.toNat ∈ K
  scheduler : .scheduler ∈ K
  dispatch : ∀ x ∈ charged s.core thread, x ∈ K
  last : ∀ l, (s.core.linksAt creator.slot.toNat).last = some l → .slot .process l ∈ K

private theorem covers {p t : Nat} {q K : List Key}
    (h : ∀ x ∈ items s creator thread k p t q (charged s.core thread), x ∈ K) :
    Covers s creator thread k p t K := by
  simp only [items, List.mem_append, or_imp, forall_and] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h6⟩, h7⟩ := h
  exact ⟨h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h1 _ (by simp),
    h1 _ (by simp), h1 _ (by simp), fun e => h2 _ (by simp [e]), fun e => h3 _ (by simp [e]),
    fun g hg x hx => h4 x (List.mem_flatMap.2 ⟨g, hg, hx⟩), h5 _ (by simp), h5 _ (by simp), h6,
    fun l hl => h7 _ (by simp [hl])⟩

/-- `eraseDups` leaves no element twice. -/
private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem length_grantKeys (c : Core) (creator : ObjectRef) (p : Nat) :
    ∀ gs : List Grant, (gs.flatMap (c.grantKeys creator p)).length ≤ 4 * gs.length
  | [] => by simp
  | g :: gs => by
    have h1 := length_grantKeys c creator p gs
    have h2 : (c.grantKeys creator p g).length ≤ 4 := by
      unfold Core.grantKeys
      split
      · rename_i i e _
        cases e.kind.pool? <;> split <;> simp
      · simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- At most 31 items: the thread of the dispatch that the commit charges is the caller. -/
private theorem length_items {p t : Nat} {q : List Key} (hr : s.core.CreatorRuns creator thread)
    (hg : k.staged.grants.length ≤ 4) (hq : q.length ≤ 1) :
    (items s creator thread k p t q (charged s.core thread)).eraseDups.length ≤ 31 := by
  obtain ⟨d, hd, h⟩ : ∃ d : List Key, d.length ≤ 1 ∧
      ∀ x ∈ charged s.core thread, x ∈ d ∨ x = .slot .thread thread.slot.toNat := by
    have h1 := hr.2.2
    unfold charged
    cases hc : s.core.dispatch with
    | none => exact ⟨[], by simp, by simp⟩
    | some d =>
      rw [hc, Option.all_some, beq_iff_eq] at h1
      refine ⟨[.classLedger (s.core.ledger.state.recordAt thread.slot.toNat).cls], Nat.le_refl _,
        fun x hx => ?_⟩
      simp only at hx
      split at hx
      · simpa [h1] using hx
      · cases hx
  refine Nat.le_trans ((nodup_eraseDups _).length_le_of_subset
    (l₂ := items s creator thread k p t q d) fun x hx => ?_) ?_
  · have hx := List.mem_eraseDups.1 hx
    simp only [items, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl hx)
    · rcases h x hx with hx | rfl
      · exact .inl (.inr hx)
      · exact .inl (.inl (.inl (.inr (by simp))))
    · exact .inr hx
  · have h1 := length_grantKeys s.core creator p k.staged.grants
    have h2 : ∀ (b : Prop) [Decidable b] (x : Key), (if b then [x] else []).length ≤ 1 := by
      intro b _ x; split <;> simp
    have h3 : ((s.core.linksAt creator.slot.toNat).last.map (Key.slot .process)).toList.length ≤
        1 := by cases (s.core.linksAt creator.slot.toNat).last <;> simp
    have h4 := h2 (k.staged.request.processMask ≠ 0) (.entry p PROCESS_SLOT.toNat)
    have h5 := h2 (k.staged.request.threadMask ≠ 0) (.entry p THREAD_SLOT.toNat)
    simp only [items, List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## Nothing else changes -/

private theorem mem_entry {K : List Key} {p i : Nat} (h : .entry p i ∈ K) :
    .entry p i ∈ Key.capsKeys K := List.mem_flatMap.2 ⟨_, h, by simp⟩

private theorem mem_object {K : List Key} {q : Pool} {i : Nat} (h : .slot q i ∈ K) :
    .object q i ∈ Key.capsKeys K := List.mem_flatMap.2 ⟨_, h, by cases q <;> simp⟩

private theorem mem_record {K : List Key} {i : Nat} (h : .slot .process i ∈ K) :
    .record i ∈ Key.capsKeys K := List.mem_flatMap.2 ⟨_, h, by simp⟩

private theorem mem_counts {K : List Key} {q : Pool} (h : .counts q ∈ K) :
    .counts q ∈ Key.capsKeys K := List.mem_flatMap.2 ⟨_, h, by simp⟩

private theorem mem_thread {K : List Key} {i : Nat} (h : .slot .thread i ∈ K) :
    .slot i ∈ Key.ledgerKeys K := List.mem_filterMap.2 ⟨_, h, rfl⟩

private theorem mem_class {K : List Key} {c : BudgetLedger.Class} (h : .classLedger c ∈ K) :
    .classLedger c ∈ Key.ledgerKeys K := List.mem_filterMap.2 ⟨_, h, rfl⟩

private theorem length_table {t : Krepi.Spec.Capabilities.State} (hw : t.WellFormed) (p : Nat) :
    (t.tables.getD p []).length = if p < t.tables.length then t.slots else 0 := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i hp
    rw [List.getElem?_eq_getElem hp]
    exact hw.2.2.1 _ (List.getElem_mem hp)
  · rename_i hp
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hp)]; rfl

private theorem countAt_installed {t t' : Krepi.Spec.Capabilities.State} {p : ObjectRef} {i : Nat}
    {c : Krepi.Spec.Capabilities.Capability} (h : Installed t t' p i c) {q : Pool} {j : Nat}
    (hn : ¬ (c.kind.pool? = some q ∧ j = c.object.slot.toNat)) :
    t'.countAt q j = t.countAt q j := by
  have : t'.countAt q j = (t.addCount c.object c.kind).countAt q j := by
    unfold Krepi.Spec.Capabilities.State.countAt; rw [h.counts]
  rw [this, countAt_addCount, ite_eq_right fun e => hn ⟨e.2.1, e.2.2.1⟩, Nat.add_zero]

/-- What the grant of an initial capability changes is among the items: the slot of the copy, its
source, the last child of that, and the slot of the object. -/
private theorem source_keys {K : List Key} {kn : Kernel}
    {s1 s2 s3 : Krepi.Spec.Capabilities.State} (h : Commit s decode creator thread a k caps new y)
    (hK : Covers s creator thread k new.child.slot.toNat new.thread.slot.toNat K)
    (hw : s.core.caps.state.WellFormed)
    (hS : Steps s.core.caps caps creator (layerArgs k) new kn s1 s2 s3) {g : Grant}
    (hg : g ∈ (layerArgs k).initial new.process new.threadHandle) :
    .entry new.child.slot.toNat g.slot.toNat ∈ K ∧
      .entry creator.slot.toNat (Handle.slot g.source) ∈ K ∧
      (s2.live (sourceOf s2 creator g).lastChild = true →
        .entry (sourceOf s2 creator g).lastChild.process.toNat
          (sourceOf s2 creator g).lastChild.slot.toNat ∈ K) ∧
      ∀ q, (sourceOf s2 creator g).kind.pool? = some q →
        .slot q (sourceOf s2 creator g).object.slot.toNat ∈ K := by
  obtain ⟨e1, e2⟩ := SpawnTableLemmas.Steps.handles hS
  have hnone : ∀ {P : Prop}, s2.live .none = true → P := fun hl => by
    rw [not_live_none] at hl; cases hl
  rcases SpawnLemmas.mem_initial.1 hg with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | hg
  · have hv : sourceOf s2 creator ⟨new.process, (layerArgs k).processMask, PROCESS_SLOT⟩ = _ :=
      (congrArg (s2.view creator) e1).trans ((hS.second.view_other fun e =>
        hS.slots (UInt64.toNat_inj.1 e.2)).trans hS.first.view_new)
    rw [hv, e1]
    exact ⟨hK.processCopy hm, hK.processSlot, hnone, fun q hq => by cases hq; exact hK.child⟩
  · have hv : sourceOf s2 creator ⟨new.threadHandle, (layerArgs k).threadMask, THREAD_SLOT⟩ = _ :=
      (congrArg (s2.view creator) e2).trans hS.second.view_new
    rw [hv, e2]
    exact ⟨hK.threadCopy hm, hK.threadSlot, hnone, fun q hq => by cases hq; exact hK.started⟩
  · obtain ⟨⟨i, e⟩, hr, -⟩ := h.checked.sources g hg
    obtain ⟨rfl, hv, -, hu, -⟩ := resolve_iff.1 hr
    have hvac : ∀ {i : UInt64}, s.core.caps.state.checkTarget creator i.toNat = .ok () →
        Handle.slot g.source ≠ i.toNat := fun ht he => by
      have := (checkTarget_ok ht).1
      rw [← he, hv, Krepi.Spec.Capabilities.Entry.filled, hu] at this
      cases this
    have hs : sourceOf s2 creator g = e := by
      rw [← hv]
      unfold sourceOf Krepi.Spec.Capabilities.State.view
      rw [SpawnTableLemmas.Steps.entry_two hS fun e =>
        e.2.elim (hvac h.checked.processSlot) (hvac h.checked.threadSlot)]
    have hk := hK.grants g hg
    unfold Core.grantKeys Core.lookupSource at hk
    simp only [hr, Except.mapError, List.mem_append, List.mem_cons] at hk
    have hslot : ∀ {i : UInt64}, s.core.caps.state.checkTarget creator i.toNat = .ok () →
        (UInt16.ofNat i.toNat).toNat = i.toNat := fun ht =>
      toNat_ofNat16 (Nat.lt_of_lt_of_le (target_lt hw ht) (slots_le hw))
    rw [hs]
    refine ⟨hk _ (by simp), hk _ (by simp), fun hl => ?_, fun q hq => hk _ (by simp [hq])⟩
    rcases (SpawnTableLemmas.Steps.live_two hS _).1 hl with hl | hl | hl
    · exact hk _ (by simp [hl])
    · rw [hl]
      show .entry creator.slot.toNat (UInt16.ofNat k.staged.request.processSlot.toNat).toNat ∈ K
      rw [hslot h.checked.processSlot]; exact hK.processSlot
    · rw [hl]
      show .entry creator.slot.toNat (UInt16.ofNat k.staged.request.threadSlot.toNat).toNat ∈ K
      rw [hslot h.checked.threadSlot]; exact hK.threadSlot

/-- **A commit changes nothing of the capabilities component outside its items.** -/
private theorem caps_sameOutside {K : List Key}
    (h : Commit s decode creator thread a k caps new y)
    (hK : Covers s creator thread k new.child.slot.toNat new.thread.slot.toNat K)
    (hw : s.core.caps.state.WellFormed) :
    Krepi.Spec.Capabilities.State.SameOutside (Key.capsKeys K) s.core.caps.state caps.state := by
  obtain ⟨cs, x, hF, -, hslot, hkernel, hcounts⟩ := objects h
  obtain ⟨kn, s1, s2, s3, _, _, hS, -, hG, -⟩ := h.layer
  have hkeys := fun {g} => source_keys (g := g) h hK hw hS
  have hsl : ∀ {q i}, Key.slot q i ∉ K →
      caps.kernel.table.slot? q i = s.core.table.slot? q i := fun {q i} hn => by
    rw [hslot, ite_eq_right, ite_eq_right, ite_eq_right] <;> rintro ⟨rfl, rfl⟩
    · exact hn hK.own
    · exact hn hK.started
    · exact hn hK.child
  have hf := SpawnTableLemmas.Steps.final hS
  have hw' : caps.state.WellFormed := by rw [hf]; exact hG.wellFormed
  have hlen : caps.state.tables.length = s.core.caps.state.tables.length := by
    rw [hw'.2.1, hw.2.1]; exact congrArg (·.capacity .process) h.table.1
  have hslots : caps.state.slots = s.core.caps.state.slots :=
    congrArg (·.record.capabilitySlots.toNat) h.table.1
  refine ⟨h.table.1, h.table.2.1, hlen, fun p => ?_, fun p i hn => ?_, fun q i hn => ⟨?_, ?_⟩,
    fun q hn => ?_, fun q i hn => ?_, fun _ => hkernel⟩
  · rw [length_table hw', length_table hw, hlen, hslots]
  · have hn := mt mem_entry hn
    rw [hf]
    refine (hG.same p i fun g hg => ?_).trans (SpawnTableLemmas.Steps.entry_two hS ?_)
    · obtain ⟨h1, h2, h3, -⟩ := hkeys hg
      have h4 : (UInt16.ofNat (Handle.slot g.source)).toNat = Handle.slot g.source :=
        toNat_ofNat16 (Nat.mod_lt _ (by decide))
      refine ⟨?_, ?_, fun hl => ?_⟩ <;> rintro ⟨rfl, rfl⟩
      · exact hn h1
      · exact hn (h4.symm ▸ h2)
      · exact hn (h3 hl)
    · rintro ⟨rfl, rfl | rfl⟩
      · exact hn hK.processSlot
      · exact hn hK.threadSlot
  · exact congrArg _ (hsl (mt mem_object hn))
  · have hn := mt mem_object hn
    rw [hf]
    refine (hG.counts q i fun g hg => ?_).trans ((countAt_installed hS.second ?_).trans
      (countAt_installed hS.first ?_)) <;> rintro ⟨e, rfl⟩
    · exact hn ((hkeys hg).2.2.2 q e)
    · cases e; exact hn hK.started
    · cases e; exact hn hK.child
  · have hn := mt mem_counts hn
    exact hcounts q (fun e => hn (e ▸ hK.processes)) fun e => hn (e ▸ hK.threads)
  · by_cases hq : q = .process
    · exact congrArg _ (hsl fun e => hn hq (mem_record (hq ▸ e)))
    · show (caps.kernel.table.slot? q i).map _ = _
      rw [hslot, ite_eq_right fun e => hq e.1]
      split
      · rename_i e
        rw [e.1, e.2, show s.core.caps.state.objects.slot? .thread _ = some y from hF.threadVacant]
        rfl
      · rw [ite_eq_right fun e => hq e.1]; rfl

/-- **A commit changes nothing outside its items.** -/
private theorem after_sameOutside {K : List Key}
    (h : Commit s decode creator thread a k caps new y)
    (hK : Covers s creator thread k new.child.slot.toNat new.thread.slot.toNat K)
    (hw : s.core.caps.state.WellFormed) :
    State.SameOutside K s (after s creator thread a now k caps new y) := by
  have hO := LedgerLemmas.commit_occupies h.ledger now (.process creator)
  refine ⟨⟨caps_sameOutside h hK hw, LedgerLemmas.sameOutside_mono (fun x hx => ?_)
    (LedgerLemmas.commit_sameOutside h.ledger now (.process creator)),
    fun hn => absurd hK.threads hn, fun i hn => ?_, fun i hn => ?_, fun _ _ => rfl,
    length_linkChild _ _ _, List.length_set, List.length_set, List.length_set, List.length_set, rfl,
    rfl, fun hn => absurd hK.scheduler hn⟩, List.length_set,
    fun i hn => List.getElem?_set_ne fun e : creator.slot.toNat = i => hn (e ▸ hK.own), rfl, rfl⟩
  · have hd := hK.dispatch
    unfold commitLedgerKeys at hx
    rw [charged_eq] at hd
    cases ho : owned s.core thread with
    | none =>
      simp only [ho, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact mem_thread hK.caller
      · exact mem_thread hK.started
    | some d =>
      simp only [ho] at hd
      simp only [ho, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_thread hK.caller
      · exact mem_thread hK.started
      · exact mem_class (hd _ (by simp))
      · exact mem_thread (hd _ (by simp))
  · have hi : i ≠ new.thread.slot.toNat := fun e => hn (e ▸ hK.started)
    exact ⟨hO.slot?_ne hi, hO.creatorAt i hi, hO.lentAt i, List.getElem?_set_ne (Ne.symm hi),
      List.getElem?_set_ne (Ne.symm hi), rfl⟩
  · have h1 : creator.slot.toNat ≠ i := fun e => hn (e ▸ hK.own)
    have h2 : new.child.slot.toNat ≠ i := fun e => hn (e ▸ hK.child)
    refine ⟨?_, List.getElem?_set_ne h2, List.getElem?_set_ne h2⟩
    show (s.core.linkChild creator.slot.toNat new.child.slot.toNat).links[i]? = _
    have h3 := hK.last
    simp only [Core.linkChild]
    rw [List.getElem?_set_ne h1]
    cases hl : (s.core.linksAt creator.slot.toNat).last with
    | none => exact List.getElem?_set_ne h2
    | some l =>
      have h4 : l ≠ i := fun e => hn (e ▸ h3 l hl)
      simp only [List.getElem?_modify, h4, ↓reduceIte, List.getElem?_set_ne h2]
      exact Option.map_id'

/-- **The part of `WritesWithinKeys` on `spawn_commit`.** -/
theorem spawnCommit_writes (s s' : State) (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64)
    (step : Step) (hr : s.core.CreatorRuns creator thread)
    (e : s.spawnCommit decode creator thread a now false = .ok (s', step)) :
    let keys := s.commitKeys decode creator thread a
    State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length ≤ 31 ∧
      ∃ new ∈ childOf s' creator, s' = committed s s' creator new.1 new.2 := by
  obtain ⟨-, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  obtain ⟨q, hq, hkeys⟩ := commitKeys_eq h
  have hg := h.fits.1
  simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq] at hg
  rw [hkeys]
  refine ⟨after_sameOutside h (covers (q := q) fun x hx => List.mem_eraseDups.2 hx) hf.1.1.1,
    nodup_eraseDups _, length_items hr hg.1.1.2 hq, _, h.childOf_after hs, ?_⟩
  simp only [committed, List.getD_eq_getElem?_getD, h.record_after hs]
  simp only [after, List.getElem?_set_self (child_lt h hs), Option.getD_some]

end Krepi.Proofs.Creation.CommitWriteLemmas
