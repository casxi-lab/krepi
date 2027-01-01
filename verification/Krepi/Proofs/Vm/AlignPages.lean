module

public import Krepi.SpecProperties.Vm.AlignPages
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Krepi.Proofs.Vm.CallLemmas
import Krepi.Proofs.Vm.CommitLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Krepi.Proofs.Vm.StandsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: proofs of the alignment with the page tables

One theorem for each statement of `Krepi.SpecProperties.Vm.AlignPages`, whose
type is exactly that statement, in the order of that module: a plan in flight
is one that the entries of the page-tables component give, and leaves a table
set that stands for the state after its `acknowledge`; the other steps leave
one that stands for the state; and the lookup of a page finds the leaves of
the state.

Every theorem here is proved, from what a map, an unmap, a commit and a new
process do to a table set that stands for a space
(`Krepi.Proofs.Vm.StandsLemmas`) and from what each step writes. No proof
module imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Vm.AlignPages

open Krepi.Spec.Vm
open Krepi.Spec.Objects (CountedItem Direction ObjectRef)
open Krepi.Spec.PageTables (Kind Tables)
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas Krepi.Proofs.Vm.CommitLemmas
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.OtherLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.StandsLemmas

variable {s s' : State} {i : Nat} {p : ObjectRef} {T : Tables .lower 32} {base : UInt64}
  {bits : UInt8} {w : Work}

/-! ## The plans in flight -/

/-- The page in flight of an operation lies in the window. -/
private theorem page_in {rows : Nat} {x : Space} {c : List Holding} (h : Shape rows x c)
    {q : Region → Prop} (hw : Works x.head w q) :
    VM_START ≤ addressOf w.page ∧ addressOf w.page < VM_END := by
  obtain ⟨r, hr, -, -, h1, h2, h3⟩ := hw
  have h4 := (contains_page (h.rows.shape r hr).1 w.page).2 ⟨h1, by omega⟩
  rw [contains_iff] at h4
  have := window_of_rows h.rows hr
  omega

/-- The map of the page in flight, with the cursor `o` after it. -/
private theorem map_plan (h : s.Holds) (e : s.resolve p = .ok i)
    (H : Represents T base bits s i) {q : Region → Prop} (hw : Works (s.spaceAt i).head w q)
    (hs : slotOf w.page ∈ (s.spaceAt i).head.slots) (hn : (s.spaceAt i).leafAt w.page = none)
    (hf : Taken (s.spaceAt i) (s.pool.chainAt i) w.frame) (k : Kind) {o : Option Cursor}
    (hm : ∀ j, Mapping (s.spaceAt i).head j →
      j = slotOf w.page ∨ Mapping (withCursor (s.spaceAt i) o).head j) :
    ∃ T' plan, T.mapPage (UInt64.ofNat (addressOf w.page)) (frameAddress s.pool w.frame) k base
        bits = .ok (T', plan) ∧
      Represents (T'.apply plan) base bits
        (s.changeSpace i fun x => withCursor (x.map ⟨w.page, w.frame, k⟩) o) i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  obtain ⟨-, hx, S⟩ := represents_iff.1 H
  obtain ⟨b, f, -⟩ := holds_iff.1 h
  have sh := (fits_of_holds h hl ho).shape
  obtain ⟨h1, h2⟩ := page_in sh hw
  obtain ⟨T', plan, e, hk⟩ := map_stands S sh hx b.aligned h1 h2 hn hs
    (frame_of_chain f (List.mem_map.2 ⟨_, hf.1, rfl⟩)).1 k
  refine ⟨T', plan, e, represents_iff.2 ?_⟩
  rw [spaceAt_self hl]
  exact ⟨ho, hx, hk _ rfl rfl rfl hm⟩

/-- The unmap of the page in flight of an operation that is no commit. -/
private theorem unmap_plan (h : s.Holds) (e : s.resolve p = .ok i)
    (H : Represents T base bits s i)
    (hf : InFlight (s.spaceAt i) (s.pool.chainAt i) w false)
    (hc : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w)) (o : Option Cursor) :
    ∃ plan, T.unmapPage (UInt64.ofNat (addressOf w.page)) base bits =
        .ok (plan, frameAddress s.pool w.frame) ∧
      Represents (T.apply plan) base bits
        (s.changeSpace i fun x => withCursor (x.unmap w.page) o) i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  obtain ⟨-, hx, S⟩ := represents_iff.1 H
  simp only [InFlight, Bool.false_eq_true, ite_false] at hf
  obtain ⟨l, h1, h2⟩ := hf
  obtain ⟨plan, e, hk⟩ := unmap_stands S (fits_of_holds h hl ho).shape h1
  refine ⟨plan, h2 ▸ e, represents_iff.2 ?_⟩
  rw [spaceAt_self hl]
  exact ⟨ho, hx, hk _ rfl rfl rfl fun j hj => absurd hj (not_mapping hc j)⟩

/-- Proves `PlansApply`. Feature: `krepi.kernel.private-memory`. -/
public theorem plansApply : PlansApply := by
  intro s s' p step T base bits h H e
  obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  have hs := (fits_of_holds h hl ho).settled
  have done {t : State} {u : Step} (q : s.acknowledge p = .ok (t, u)) : s' = t ∧ step = u :=
    Prod.mk.inj (Except.ok.inj (e.symm.trans q))
  dsimp only
  rw [hc]
  simp only [Option.map_some, Option.some.injEq]
  match cu, hc with
  | .commit w, hc =>
    simp only [Settled, hc] at hs
    obtain ⟨-, hw, hp, -, ht⟩ := hs
    have lt : w.page < w.stop := hw.elim fun _ k => k.2.2.2.2.1
    have hf := ht w.frame (by
      unfold transit
      rw [hc]
      show w.frame ∈ framesFrom _ w.frame (w.stop - w.page)
      rw [show w.stop - w.page = w.stop - w.page - 1 + 1 by omega]
      exact List.mem_cons_self)
    refine ⟨fun a f k q => ?_, nofun⟩
    obtain ⟨rfl, rfl, rfl⟩ := Plan.map.inj q
    by_cases hlt : w.page + 1 < w.stop
    · obtain ⟨g, -, -, q⟩ := acknowledge_commit_next h hi hc hlt
      obtain ⟨rfl, -⟩ := done q
      refine map_plan h hi H hw (hp _ (Nat.le_refl _) lt).2 (hp _ (Nat.le_refl _) lt).1 hf _ ?_
      rintro j ⟨w', e', u, h1, h2, rfl⟩
      obtain rfl := Cursor.commit.inj (Option.some.inj (hc.symm.trans e'))
      by_cases hu : u = w.page
      · exact .inl (hu ▸ rfl)
      · exact .inr ⟨_, rfl, u, Nat.lt_of_le_of_ne h1 (Ne.symm hu), h2, rfl⟩
    · obtain ⟨rfl, -⟩ := done (acknowledge_commit_last hi hc (Nat.not_lt.mp hlt))
      refine map_plan h hi H hw (hp _ (Nat.le_refl _) lt).2 (hp _ (Nat.le_refl _) lt).1 hf _ ?_
      rintro j ⟨w', e', u, h1, h2, rfl⟩
      obtain rfl := Cursor.commit.inj (Option.some.inj (hc.symm.trans e'))
      exact .inl (congrArg slotOf (by omega))
  | .mprotect w k true, hc =>
    simp only [Settled, hc, InFlight, ite_true] at hs
    obtain ⟨-, hw, ⟨hn, hf⟩, -, hp, -⟩ := hs
    refine ⟨fun a f k' q => ?_, nofun⟩
    obtain ⟨rfl, rfl, rfl⟩ := Plan.map.inj q
    obtain ⟨rfl, -⟩ := done (acknowledge_mprotect_map h hi hc)
    exact map_plan h hi H hw hp hn hf _ fun j hj => absurd hj (not_mapping (by simp [hc]) j)
  | .decommit w false, hc =>
    simp only [Settled, hc] at hs
    refine ⟨nofun, fun a q => ?_⟩
    obtain rfl := Plan.unmap.inj q
    obtain ⟨rfl, rfl⟩ := done (acknowledge_decommit_unmap hi hc)
    obtain ⟨plan, h1, h2⟩ := unmap_plan h hi H hs.2.2.1 (by simp [hc]) _
    exact ⟨plan, _, h1, .inl rfl, h2⟩
  | .mprotect w k false, hc =>
    simp only [Settled, hc] at hs
    refine ⟨nofun, fun a q => ?_⟩
    obtain rfl := Plan.unmap.inj q
    obtain ⟨rfl, rfl⟩ := done (acknowledge_mprotect_unmap hi hc)
    obtain ⟨plan, h1, h2⟩ := unmap_plan h hi H hs.2.2.1 (by simp [hc]) _
    exact ⟨plan, _, h1, .inr ⟨k, rfl⟩, h2⟩
  | .release w false, hc =>
    simp only [Settled, hc] at hs
    refine ⟨nofun, fun a q => ?_⟩
    obtain rfl := Plan.unmap.inj q
    obtain ⟨rfl, rfl⟩ := done (acknowledge_release_unmap hi hc)
    obtain ⟨plan, h1, h2⟩ := unmap_plan h hi H hs.2.2 (by simp [hc]) _
    exact ⟨plan, _, h1, .inl rfl, h2⟩
  | .decommit w true, _ | .release w true, _ | .revoke f n, _ => exact ⟨nofun, nofun⟩

/-! ## The steps without a plan of the tables -/

/-- A step `count` does not change whether a slot holds a process. -/
private theorem occupied_count (h : s.Holds) {q : ObjectRef} {c : CountedItem} {n : UInt64}
    {d : Direction} (e : s.kernel.apply (.count q c n d false) = some (.ok s'.kernel)) :
    s'.occupied i = s.occupied i := by
  have e : s.kernel.count q c n d false = .ok s'.kernel := by
    simp only [Krepi.Spec.Objects.Kernel.apply] at e
    split at e
    · exact Option.some.inj e
    · cases e
  rw [occupied_eq, occupied_eq]
  exact congrArg Option.isSome ((count_effect (holds_iff.1 h).1.kernel e).2.2.2.1 i)

/-- A call does not change whether a slot holds a process. -/
private theorem occupied_call {c : Call} (h : s.Holds)
    (e : (countOf s c).elim (some (.ok s.kernel)) s.kernel.apply = some (.ok s'.kernel)) :
    s'.occupied i = s.occupied i := by
  cases hc : countOf s c with
  | none =>
    rw [hc] at e
    unfold State.occupied
    rw [Except.ok.inj (Option.some.inj e)]
  | some a =>
    rw [hc] at e
    cases c with
    | commit => cases hc; exact occupied_count h e
    | acknowledge =>
      obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact occupied_count h e
    | _ => cases hc

/-- A call but `acknowledge` finds no plan in flight. -/
private theorem idle_call {c : Call} (h : s.Holds) (hp : s.Permits c) (e : s.call c = .ok s')
    (hc : c.entry ≠ .acknowledge) :
    (s.spaceAt (processOf c).slot.toNat).head.cursor = none := by
  cases c with
  | take p => exact Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 hp.2.1)
  | acknowledge p => exact absurd rfl hc
  | reserve p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    exact (reserve_ok h e).2.1.idle
  | commit p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, r, top, kernel, k, -⟩ := commit_ok h e
    exact k.range.idle
  | decommit p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, r, l, k, -⟩ := decommit_ok h e
    exact k.idle
  | mprotect p a n m =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, -, r, k, -⟩ := mprotect_ok h e
    exact k.idle
  | release p a =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    obtain ⟨-, r, k, -⟩ := release_ok h e
    exact k.idle
  | revokeStep p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 e
    exact (revokeStep_ok h e).2.2.1

/-- A call that confirms no plan of the tables of a process leaves a set that stands for it. -/
private theorem call_keeps {c : Call} (h : s.Holds) (H : Represents T base bits s i)
    (hp : s.Permits c) (e : s.call c = .ok s') (hn : confirmsTables s i c = false) :
    Represents T base bits s' i := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 H
  have li := (lt_of_occupied h ho).1
  obtain ⟨-, hb, hf, others, -, hr, -, -, hl, hrows, ht, -, hk⟩ := writes_within s s' c h hp e
  have ho' : s'.occupied i = true := (occupied_call h hk).trans ho
  by_cases hi : i = (processOf c).slot.toNat
  · subst hi
    refine represents_iff.2 ⟨ho', hr.trans hx, ?_⟩
    have same (h1 : c.entry ≠ .commit) (h2 : c.entry ≠ .revokeStep)
        (h3 : (s'.spaceAt (processOf c).slot.toNat).leaves =
          (s.spaceAt (processOf c).slot.toNat).leaves)
        (h4 : ∀ w, (s.spaceAt (processOf c).slot.toNat).head.cursor ≠ some (.commit w)) :
        Stands T base bits s'.pool (s'.spaceAt (processOf c).slot.toNat) :=
      stands_congr S hb hf h3 ((hrows.resolve_left fun q => h2 q.1).2.2.resolve_left h1)
        (ht.resolve_left h1) fun k q => absurd q (not_mapping h4 k)
    cases c with
    | commit p a n =>
      obtain ⟨step, e⟩ := map_fst_ok.1 e
      obtain ⟨-, r, top, kernel, k, -, rfl, -⟩ := commit_ok h e
      change Stands T base bits _ (((charged s p.slot.toNat n.toNat kernel).changeSpace
        p.slot.toNat _).spaceAt p.slot.toNat)
      rw [spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) (i := p.slot.toNat) li]
      exact stands_congr (commit_stands (x' := written r a.toNat n.toNat top _) S k.range.idle
        k.range.least rfl rfl rfl rfl rfl rfl) hb hf rfl rfl rfl fun _ => id
    | revokeStep p => exact absurd (hp.2.symm.trans hx) nofun
    | acknowledge p =>
      obtain ⟨step, e⟩ := map_fst_ok.1 e
      obtain ⟨j, cu, hj, hc⟩ := acknowledge_cursor e
      obtain ⟨-, g, -, hg⟩ := acknowledge_moved h hj hc e
      obtain ⟨rfl, -, -⟩ := resolve_ok h hj
      have hz : zeroing s p.slot.toNat ≠ none ∧ ∀ w, cu ≠ .commit w := by
        rcases cu with w | ⟨w, _ | _⟩ | ⟨w, k, _ | _⟩ | ⟨w, _ | _⟩ | ⟨f, n⟩ <;>
          simp [confirmsTables, processOf, zeroing, hc, Cursor.plan] at hn ⊢
      refine same nofun nofun ?_ fun w q => hz.2 w (Option.some.inj (hc.symm.trans q))
      rcases hg with ⟨h0, -⟩ | ⟨f, k, kernel, -, -, -, rfl, stay⟩
      · exact absurd h0 hz.1
      · exact (congrArg Space.leaves
          (spaceAt_self (s := ReturnLemmas.returned s p.slot.toNat f kernel) li g)).trans stay
    | take | reserve | decommit | mprotect | release =>
      exact same nofun nofun (hl.resolve_right fun q => nomatch q.1)
        (by rw [idle_call h hp e nofun]; exact nofun)
  · rw [represents_iff, (others i li hi).1]
    exact ⟨ho', hx, stands_congr S hb hf rfl rfl rfl fun _ => id⟩

/-- Proves `OthersKeepTables`. Feature: `krepi.kernel.private-memory`. -/
public theorem othersKeepTables : OthersKeepTables := by
  intro s s' i base bits h
  refine ⟨fun T H => ⟨fun c hp e hn => call_keeps h H hp e hn, fun o e hw => ?_⟩,
    fun a e h0 h1 hp hw => ?_⟩
  · obtain ⟨ho, hx, S⟩ := represents_iff.1 H
    obtain ⟨h1, h2⟩ := other_keeps h e hw ho
    rw [represents_iff, h2, other_pool e]
    exact ⟨h1, hx, S⟩
  · obtain ⟨h2, ⟨u, v, h3⟩, -⟩ := other_creates h e h0 h1
    rw [represents_iff, h2, h3, other_pool e]
    exact ⟨h1, rfl, new_stands hp hw rfl rfl rfl⟩

/-! ## The lookup -/

/-- Proves `LookupMatchesLeaves`. Feature: `krepi.kernel.private-memory`. -/
public theorem lookupMatchesLeaves : LookupMatchesLeaves := by
  intro s i T base bits h H q hq
  obtain ⟨ho, -, S⟩ := represents_iff.1 H
  have sh := (fits_of_holds h (lt_of_occupied h ho).1 ho).shape
  rw [Window.contains, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
  refine lookup_stands S sh (fun l hl => ?_) hq.1 hq.2
  obtain ⟨k, hk⟩ : ∃ k, ⟨l.frame, k⟩ ∈ s.pool.chainAt i :=
    (sh.held l hl).elim (fun h => ⟨_, h.2.2.1⟩) fun h => ⟨_, h.2.1⟩
  exact (frame_of_chain (holds_iff.1 h).2.1 (List.mem_map.2 ⟨_, hk, rfl⟩)).1

end Krepi.Proofs.Vm.AlignPages
