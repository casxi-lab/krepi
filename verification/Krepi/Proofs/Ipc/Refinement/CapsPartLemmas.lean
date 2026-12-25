module

public import Krepi.Proofs.Capabilities.Refinement.RemoveSpecLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsStateLemmas
public import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Statements.Ipc.Premises
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the capability tables beside the relation

The capability tables keep their state while an entry stages keys that are not
those of their entries (`Plain`, `Staging.caps`). A function of the capabilities
is a growth of the buffer (`Grown.of_wrote`), and the rest of the relation goes on
at the state that it leaves (`Parts.caps`), since it keeps the thread and the
endpoint pool: a whole delivery (`deliverCaps_pools`), and the close of a reply
capability (`PoolsKept.of_credited`).
-/

@[expose] public section

open Aeneas.Std
open KrepiGen.Ipc
open Krepi.Spec.Ipc (State QueuedTransfer deliverCaps)
open Krepi.Spec.Objects (Key Kind ObjectRef ObjectTable Pool Slot WriteSet)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (tableOf)
open Krepi.Statements.Ipc.Caps (itemsOf isEntry keysOf readEntry Kept)
open Krepi.Proofs.Capabilities.CapFrameLemmas (SameSlots countsFor_eq resolves_iff)
open Krepi.Proofs.Capabilities.CommitLemmas (commit_ok)
open Krepi.Proofs.Capabilities.InstallLemmas (installCall_objects)
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas (dropCount_ok release_ok remove_objects)
open Krepi.Proofs.Capabilities.ReserveLemmas (reserveCall_objects)
open Krepi.Proofs.Capabilities.Refinement (Credited Occupied)
open Krepi.Proofs.Ipc.IpcEntryLemmas (deliverCaps_ok)
open Krepi.Proofs.Objects (liveAt_iff resolve_ok slot?_setSlot_ne)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (RoomFor Wrote stagedKeys)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (isEntry_eq isEntry_eq_false writeSetRepr_keysOf)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

local notation "CKey" => Krepi.Spec.Capabilities.Key

variable {t : objects.ObjectTable} {ws ws' : objects.WriteSet} {B B' : WriteSet}
  {L changed : List Key} {C C' : capabilities.Tables} {a a' : Krepi.Spec.Capabilities.State}
  {o o' o'' : ObjectTable} {s s' : State}

/-! ## The keys of ipc -/

/-- A key that is not that of an entry of the capability tables. -/
def Plain : Key → Prop
  | .other n => n < 2 ^ 64
  | _ => True

theorem plain_cls (k : Krepi.Spec.BudgetLedger.Class) : Plain (CLS k) := by
  cases k <;> simp [Plain, CLS, Ledger.itemKey, Krepi.Spec.BudgetLedger.Class.level]

theorem plain_charge (s : State) : ∀ k ∈ chargeItems s, Plain k := by
  unfold chargeItems
  cases s.dispatch <;> simp [Plain]
  exact plain_cls _

theorem plain_deadline (x : waits.Wait) : ∀ k ∈ deadlineKeys x, Plain k := by
  unfold deadlineKeys nbr
  split
  · simp
  · cases x.deadlines.prev <;> cases x.deadlines.next <;> simp [Plain]

theorem plain_notice (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) :
    ∀ k ∈ noticeKeys w wc r, Plain k := fun k hk => by
  obtain ⟨p, -, hk⟩ := List.mem_flatMap.1 hk
  repeat' split at hk
  · cases hk
  · cases hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> split <;> exact True.intro

theorem plain_delivered (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (c v : Nat)
    (b : Bool) : ∀ k ∈ deliveredKeys w wc s c v b, Plain k := by
  have h : ∀ k ∈ requeueKeys s v, Plain k := by
    unfold requeueKeys
    split
    · simp
    · split
      · simpa [Plain] using plain_charge s
      · simp [Plain]
  have hb : ∀ k ∈ if b then [REC] else [], Plain k := by cases b <;> simp [Plain]
  simp only [deliveredKeys, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  exact ⟨⟨⟨⟨True.intro, True.intro, fun _ _ => True.intro⟩, h⟩, plain_deadline _⟩, hb⟩

/-! ## The capability tables past the stagings of ipc -/

/-- The relation of the capability tables on a buffer that keeps its items and took no key of an
entry. -/
theorem capsRepr_kept (h : Caps.StateRepr C t ws B a) (hb : Buffered t ws' B')
    (hr : B'.result (tableOf t) = a.objects) (hk : Kept ws ws' [])
    (hn : ∀ k ∈ B'.keys, k ∈ B.keys ∨ Plain k) : Caps.StateRepr C t ws' B' a := by
  obtain ⟨xs, hx⟩ : itemsOf ws <+: itemsOf ws' := List.prefix_iff_getElem?.2 fun i hi => by
    obtain ⟨c, h1, h2⟩ := hk i _ _ (List.getElem?_eq_getElem hi)
    rw [h1, h2 List.not_mem_nil]; rfl
  have hB : B.keys = keysOf ws := writeSetRepr_keysOf h.buffer_eq
  have hB' : B'.keys = keysOf ws ++ xs.map (Objects.keyOf ·.1) := by
    rw [← hb.keysOf, keysOf, ← hx, List.map_append]; rfl
  refine { CapsLemmas.tablesRepr_congr h.toTablesRepr rfl rfl fun p i => ?_ with
    buffer_eq := hb.repr, buffer_shaped := hb.formed, objects_eq := hr
    changes_shaped := CapsLemmas.state_changes h.changes_shaped fun k hk => by
      rw [hB', ← hB]; exact List.mem_append_left _ hk }
  unfold readEntry
  rw [← hx, List.find?_append]
  cases hf : (itemsOf ws).find? (isEntry p i ·.1) with
  | some x => rfl
  | none =>
    have hf' : xs.find? (isEntry p i ·.1) = none := List.find?_eq_none.2 fun x hm he => by
      by_cases hi : i < 2 ^ 32
      · rw [isEntry_eq hi, beq_iff_eq] at he
        have hm := hn _ (hB' ▸ List.mem_append_right _ (List.mem_map.2 ⟨x, hm, rfl⟩))
        rcases hB ▸ hm with h1 | h1
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 h1
          exact List.find?_eq_none.1 hf y hy (by rw [isEntry_eq hi, e, he, beq_self_eq_true])
        · rw [he] at h1
          have h1 : 2 ^ 64 + p * 2 ^ 32 + i < 2 ^ 64 := h1
          omega
      · rw [isEntry_eq_false hi] at he; cases he
    rw [hf', Option.none_or]

theorem Staging.caps (h : Staging t ws ws' B B' L) (hc : Caps.StateRepr C t ws B a)
    (hL : ∀ k ∈ L, Plain k) : Caps.StateRepr C t ws' B' a :=
  capsRepr_kept hc h.buffered (h.result.trans hc.objects_eq) h.kept fun k hk =>
    ((h.keys k).1 hk).imp_right (hL k)

/-! ## A function of the capabilities, as a growth -/

/-- The room of an entry, for a function that stages the keys of the write set `keys`, which has an
item. For the close, whose room is not over `stagedKeys`, it is `CapsLemmas.roomFor_of_room`. -/
theorem Buffered.roomFor (h : Buffered t ws B) {keys : List CKey} {n : Nat}
    (hR : Room B (capsKeys keys) n) {k : CKey} (hk : k ∈ keys) (p : Nat) :
    RoomFor ws (stagedKeys p keys) := by
  rw [CapsLemmas.stagedKeys_of_mem hk]; exact CapsLemmas.roomFor_of_room h.repr hR

theorem Buffered.of_caps (h : Caps.StateRepr C t ws B a) : Buffered t ws B :=
  ⟨h.buffer_eq, h.buffer_shaped⟩

theorem Grown.of_caps (hb : Buffered t ws B) (h : Caps.StateRepr C t ws' B' a)
    (hk : Kept ws ws' changed) (hkeys : ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨ k ∈ L) :
    Grown t ws ws' B B' L changed :=
  ⟨.of_caps h, fun k => by rw [← (Buffered.of_caps h).keysOf, ← hb.keysOf]; exact hkeys k, hk⟩

/-- What a function of the capabilities that succeeds in the specification leaves. -/
theorem Grown.of_wrote {α β : Type} {rel : α → β → Prop} {keys : List CKey} {k : CKey} {p : Nat}
    {b : β} {r : core.result.Result α capabilities.CapabilityError} (hb : Buffered t ws B)
    (h : Wrote rel C t ws a p keys (.ok (a', b)) r C' ws') (hk : k ∈ keys) :
    ∃ x B', r = .Ok x ∧ rel x b ∧ Caps.StateRepr C' t ws' B' a' ∧
      Grown t ws ws' B B' (capsKeys keys) (capsKeys keys) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [CapsLemmas.stagedKeys_of_mem hk] at h3
  cases r with
  | Err e => exact h1.elim
  | Ok x =>
    obtain ⟨hr, B', hB⟩ := h1
    exact ⟨x, B', rfl, hr, hB, .of_caps hb hB h2 h3⟩

/-! ## The two pools that the relation reads -/

theorem PoolsKept.trans (h : PoolsKept o o') (h' : PoolsKept o' o'') : PoolsKept o o'' :=
  ⟨h.1.trans h'.1, fun p hp => ⟨((h.2 p hp).1).trans (h'.2 p hp).1, fun i =>
    ((h.2 p hp).2 i).trans ((h'.2 p hp).2 i)⟩⟩

theorem PoolsKept.sameLive {k : Kind} {p : Pool} (h : PoolsKept s.table s'.table)
    (hT : SameLive t s k) (hk : k.pool? = some p) (hp : p = .thread ∨ p = .endpoint) :
    SameLive t s' k := fun r => by
  rw [hT r]
  unfold ObjectTable.resolve ObjectTable.numberNat
  simp only [hk, h.1, (h.2 p hp).2]

/-- A new slot of the process pool, as a charge or a credit of a process makes it. -/
theorem poolsKept_setProcess {i : Nat} {x : Slot} (h : o' = o.setSlot .process i x) :
    PoolsKept o o' := by
  subst h
  exact ⟨by simp, fun p hp => ⟨by simp, fun j => (slot?_setSlot_ne _
    (.inl (by rcases hp with rfl | rfl <;> decide))).symm⟩⟩

/-- The close of a reply capability, by `tables_close_reply_spec`. -/
theorem PoolsKept.of_credited {p : Nat} (h : Credited a a' p) :
    PoolsKept a.objects a'.objects :=
  let ⟨_, _, _, _, he⟩ := h.objects
  poolsKept_setProcess he

/-- A commit that leaves every slot at its state has released nothing. -/
theorem commit_pools {r : EntryRef} {hd : UInt64} (h : a.commit r = .ok (a', hd))
    (hS : SameSlots a.objects a'.objects) : PoolsKept a.objects a'.objects := by
  obtain ⟨e, -, ⟨-, h⟩ | ⟨-, rfl⟩⟩ := commit_ok h
  swap; · exact poolsKept_refl _
  obtain ⟨rfl, -⟩ | ⟨x, -, hf, sl, r', -, -, u, hu, -, hd⟩ := remove_objects h
  · exact poolsKept_refl _
  obtain ⟨rfl, -⟩ | ⟨q, hq, rfl | ⟨item, hp, hi, -, hr⟩⟩ := dropCount_ok hf hd
  iterate 2 exact poolsKept_setProcess hu
  -- the slot released was allocated before, and is not after
  obtain ⟨-, -, hR⟩ := release_ok hp hi hr
  obtain ⟨y, z, hy, hz, hn, -⟩ := hR.slot
  have hc := (hq q _).2 ⟨rfl, rfl⟩
  simp only [countsFor_eq, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨sl', hs⟩ := resolves_iff.1 hc.2
  obtain ⟨q', hq', -, hs, hl⟩ := resolve_ok hs
  obtain rfl := Option.some.inj (hq'.symm.trans hc.1.1.2)
  obtain rfl := Option.some.inj (hs.symm.trans hy)
  have hg := hS.2.2 q' x.object.slot.toNat
  rw [hu, slot?_setSlot_ne _ (.inl hp)] at hs
  have hs : a.objects.slot? q' x.object.slot.toNat = some sl' := hs
  rw [hz, hs, Option.map_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
  have hl := ((liveAt_iff _ _).1 hl).1
  unfold Krepi.Spec.Objects.Slot.owner? at hn hl
  rw [← hg.1, hn] at hl
  cases hl

/-- A delivery, under the premises of `deliverCaps_succeeds`. -/
theorem deliverCaps_pools {f : EntryRef → ObjectRef} {p cr : ObjectRef} {slots : UInt64 × UInt64}
    {g rh th : UInt64} {x : Option QueuedTransfer} {ks : List CKey}
    (hw : a.WellFormed) (hh : a.Holds) (hf : a.objects.WellFormed) (ho : Occupied a p)
    (h : deliverCaps a f p cr slots g x = .ok (a', rh, th, ks)) :
    PoolsKept a.objects a'.objects := by
  obtain ⟨c1, hi, ht⟩ := deliverCaps_ok h
  obtain ⟨w1, h1, S1, F1, -⟩ := CapsLemmas.install_keeps hw hh ho hi
  obtain ⟨⟨_, _, -, -, e1⟩, -⟩ := installCall_objects hi
  obtain ⟨-, rfl, -⟩ | ⟨y, c2, res, -, hv, hc, -⟩ := ht
  · exact poolsKept_setProcess e1
  obtain ⟨w2, h2, -, F2, -⟩ :=
    CapsLemmas.reserve_keeps w1 h1 (CapsLemmas.occupied_sameSlots S1 ho) hv
  obtain ⟨⟨_, _, -, -, e2⟩, -⟩ := reserveCall_objects hv
  obtain ⟨e, he, -⟩ := commit_ok hc
  obtain ⟨u, hu, S3⟩ := CapsLemmas.commit_succeeds w2 h2 (F2 (F1 hf)) he
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (hc.symm.trans hu))
  exact (poolsKept_setProcess e1).trans ((poolsKept_setProcess e2).trans (commit_pools hc S3))

/-- The parts of the relation after a function of the capabilities; with `s.caps` for `a`, after a
staging alone. The receivers go along by `PartiesStand.links`. -/
theorem Parts.caps {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
    {q : scheduler.RunQueues} {l : ledger.Ledger} (h : Parts I c w wc q l t ws B s)
    (hg : Grown t ws ws' B B' L changed) (ho : B'.result (tableOf t) = a.objects)
    (hp : PoolsKept s.caps.objects a.objects) :
    Parts I c w wc q l t ws' B' { s with caps := a } :=
  have hp : PoolsKept s.table ({ s with caps := a } : State).table := hp
  ⟨hg.buffered, ho, h.ipcHeld.mono hg.sub, h.waitsHeld.mono hg.sub, h.runHeld.mono hg.sub,
    h.ledgerHeld.mono hg.sub, h.endpoints.congr hp rfl fun _ => rfl,
    h.threads.congr hp rfl fun _ => rfl, h.dispatch.congr rfl hp.reads.1, h.ledger.congr rfl hp⟩

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
