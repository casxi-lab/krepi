module

public import Krepi.Proofs.Vm.AcknowledgeLemmas
public import Krepi.Proofs.Vm.CallLemmas
public import Krepi.Proofs.Vm.CommitLemmas
public import Krepi.Proofs.Vm.StandsLemmas
public import Krepi.Statements.Vm.Representation
import Krepi.Proofs.PageTables.WalkLemmas
import Krepi.Proofs.Vm.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the table sets after a step

What the specification says of a table set that stands for the space of a process, where the entries
of the code need it, and in `represents_acknowledged` the same of the table set of the code:

- `used_idle`: without a commit in progress the set has as many tables as the space records;
- `newTables_two`: the tables that a commit needs, by the slots of its first and last page;
- `represents_changeSpace`, `represents_commit`, `represents_acknowledged`: the set stands for the
  space after each entry; for an acknowledgement it is the set with the plan executed;
- `plan_given`, `plan_applied`: a plan in flight is one that the table set gives.

`plan_applied` says for the entries of the code what `plansApply` of `Krepi.Proofs.Vm.AlignPages`
says. No proof module imports that one, so the lemmas that both need are proved here again.
-/

@[expose] public section

open Krepi.Spec.Vm
open Krepi.Spec.Objects (CountedItem Direction Kernel ObjectRef)
open Krepi.Spec.PageTables (Kind Tables gib GIB_SIZE BLOCK_SIZE ENTRIES)
open Krepi.SpecProperties.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Statements.Vm.PageTables (lowerOf)
open Krepi.Proofs.PageTables (walk_ok_level3)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CallLemmas Krepi.Proofs.Vm.CommitLemmas
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.ReturnLemmas
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.StandsLemmas Krepi.Proofs.Vm.TableLemmas

namespace Krepi.Proofs.Vm.Refinement.TablesLemmas

variable {s s' : State} {i : Nat} {p : ObjectRef} {T : Tables .lower 32} {base : UInt64}
  {bits : UInt8} {w : Work} {P : Pool} {x : Space} {kernel : Kernel} {step : Step}

/-! ## The tables of the window -/

/-- A level 3 table of the window is under a level 2 table. -/
theorem level2_of_level3 {k : Nat} (hk : k < 512) (h : T.P base (slotAddress k)) :
    T.G base (slotAddress 0) := by
  obtain ⟨hr, -, t2, t3, d, hw⟩ := h
  obtain ⟨e2, h2, -⟩ := walk_ok_level3.1 hw
  have e : (slotAddress k).toNat = 275951648768 + 2097152 * k :=
    UInt64.toNat_ofNat_of_lt' (show 275951648768 + 2097152 * k < 2 ^ 64 by omega)
  have g : gib (slotAddress k) = slotAddress 0 := by
    unfold gib
    rw [e]
    unfold slotAddress
    refine congrArg UInt64.ofNat ?_
    simp only [GIB_SIZE, WINDOW, VM_START, BLOCK_SIZE]
    omega
  exact g ▸ (G_gib hr).2 ⟨t2, e2, h2⟩

/-- Without a commit in progress no table is still to build. -/
theorem used_idle (S : Stands T base bits P x) (cn : Counted x)
    (hc : ∀ w, x.head.cursor ≠ some (.commit w)) : T.usedTables = x.tables := by
  have p : ∀ k ∈ x.head.slots, T.P base (slotAddress k) := fun k hk =>
    (S.slots k hk).resolve_right (not_mapping hc k)
  have count : x.head.slots.countP (fun k => !(T.pSlots base).contains (slotAddress k)) = 0 :=
    List.countP_eq_zero.2 fun k hk => by
      simp only [List.contains_iff_mem.2 (mem_pSlots.2 (p k hk)), Bool.not_true,
        Bool.false_eq_true, not_false_eq_true]
  have gibs : x.head.slots = [] ∨ (T.gSlots base).contains (slotAddress 0) = true := by
    rcases hs : x.head.slots with _ | ⟨k, t⟩
    · exact .inl rfl
    · have m : k ∈ x.head.slots := hs ▸ List.mem_cons_self
      exact .inr (List.contains_iff_mem.2 (mem_gSlots.2
        (level2_of_level3 (cn.small k m) (p k m))))
  have used := S.used
  unfold toBuild at used
  rw [count, ite_eq_left gibs] at used
  exact used

/-- The slots of a range of 1 to 512 pages are those of its first and last page. -/
theorem two_slots {a n k : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 512) :
    (∃ q, pageOf a ≤ q ∧ q < pageOf a + n ∧ slotOf q = k) ↔
      k = slotOf (pageOf a) ∨ k = slotOf (pageOf a + n - 1) := by
  simp only [slotOf, ENTRIES]
  constructor
  · rintro ⟨q, q1, q2, rfl⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨pageOf a, Nat.le_refl _, by omega, rfl⟩
    · exact ⟨pageOf a + n - 1, by omega, by omega, rfl⟩

/-- The slots that are recorded after a commit. -/
theorem mem_slots_after {h : Regions} {a n k : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 512) :
    k ∈ h.slots ++ h.newSlots a n ↔
      (k ∈ h.slots ∨ k = slotOf (pageOf a)) ∨ k = slotOf (pageOf a + n - 1) := by
  rw [List.mem_append, mem_newSlots, two_slots h1 h2]
  by_cases hk : k ∈ h.slots <;> simp only [hk, true_or, false_or, not_true_eq_false,
    not_false_eq_true, and_true, and_false]

private theorem length_two {l : List Nat} {f g : Nat} {q : Nat → Prop} [DecidablePred q]
    (nd : l.Nodup) (hm : ∀ k, k ∈ l ↔ (k = f ∨ k = g) ∧ ¬ q k) :
    l.length = (if q f then 0 else 1) + if g ≠ f ∧ ¬ q g then 1 else 0 := by
  have e : l.Perm ((if q f then [] else [f]) ++ if g ≠ f ∧ ¬ q g then [g] else []) := by
    refine (List.perm_ext_iff_of_nodup nd ?_).2 fun k => ?_
    · grind
    · grind
  rw [e.length_eq]
  split <;> split <;> rfl

/-- The tables that a commit needs, as the code counts them. -/
theorem newTables_two {h : Regions} {a n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 512) :
    h.newTables a n = (if slotOf (pageOf a) ∈ h.slots then 0 else 1) +
      (if slotOf (pageOf a + n - 1) ≠ slotOf (pageOf a) ∧
        slotOf (pageOf a + n - 1) ∉ h.slots then 1 else 0) +
      if h.slots = [] then 1 else 0 := by
  unfold Regions.newTables
  rw [length_two (q := (· ∈ h.slots)) (newSlots_nodup h a n) fun k => by
    rw [mem_newSlots, two_slots h1 h2]]
  simp only [List.isEmpty_iff]

/-! ## The space after an entry -/

/-- The frames of the leaves are frames of the pool. -/
theorem frames_in_pool (h : s.Holds) (hl : i < s.spaces.length) :
    ∀ l ∈ (s.spaceAt i).leaves, l.frame < s.pool.frames := fun _ hm =>
  (frame_of_chain (holds_iff.1 h).2.1 (leaf_frame h hl hm)).1

/-- A set stands for the space after a change that keeps what it reads, when no commit was in
progress. -/
theorem represents_changeSpace {f : Space → Space} (H : Represents T base bits s i)
    (hl : i < s.spaces.length) (hc : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w))
    (reset : (f (s.spaceAt i)).reset = (s.spaceAt i).reset)
    (leaves : (f (s.spaceAt i)).leaves = (s.spaceAt i).leaves)
    (slots : (f (s.spaceAt i)).head.slots = (s.spaceAt i).head.slots)
    (tables : (f (s.spaceAt i)).tables = (s.spaceAt i).tables) :
    Represents T base bits (s.changeSpace i f) i := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 H
  rw [represents_iff, spaceAt_self hl]
  exact ⟨ho, reset.trans hx, stands_congr S rfl rfl leaves slots tables fun k q =>
    absurd q (not_mapping hc k)⟩

/-- A slot that holds a process still holds one after a charge or a credit. -/
private theorem occupied_counted (h : s.Holds) {c : CountedItem} {n : UInt64} {d : Direction}
    (e : s.kernel.count p c n d false = .ok kernel) (ho : s.occupied i = true)
    (hk : s'.kernel = kernel) : s'.occupied i = true := by
  subst hk
  rw [occupied_eq] at ho ⊢
  exact (congrArg Option.isSome ((count_effect (holds_iff.1 h).1.kernel e).2.2.2.1 i)).trans ho

/-- A set stands for the space after the write-back of a commit. -/
theorem represents_commit {a n : UInt64} {r : Region} {top : Nat} (k : Committable s i a n r top)
    (h : s.Holds) (hk : s.kernel.count p .committedPages n .charge false = .ok kernel)
    (H : Represents T base bits s i) : Represents T base bits
      ((charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top)) i := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 H
  have pool := takeCommitted_eq (i := i) k.free
  rw [represents_iff, spaceAt_self (s := charged s i n.toNat kernel) k.range.slot]
  refine ⟨occupied_counted h hk ho rfl, hx, stands_congr
    (commit_stands (x' := written r a.toNat n.toNat top _) S k.range.idle k.range.least
      rfl rfl rfl rfl rfl rfl) ?_ ?_ rfl rfl rfl fun _ => id⟩
  · exact (congrArg Pool.base pool :)
  · exact (congrArg Pool.frames pool :)

/-! ## The plan in flight -/

/-- A page of an operation in progress lies in the window. -/
theorem window_of_works {h : Regions} (hr : Rows h.regions) {q : Region → Prop}
    (hw : Works h w q) {u : Nat} (h1 : w.page ≤ u) (h2 : u < w.stop) :
    VM_START ≤ addressOf u ∧ addressOf u < VM_END := by
  obtain ⟨r, hm, -, -, h3, h4, h5⟩ := hw
  have h6 := (contains_page (hr.shape r hm).1 u).2 ⟨by omega, by omega⟩
  rw [contains_iff] at h6
  have := window_of_rows hr hm
  omega

private theorem map_plan (h : s.Holds) (H : Represents T base bits s i)
    {q : Region → Prop} (hw : Works (s.spaceAt i).head w q)
    (hs : slotOf w.page ∈ (s.spaceAt i).head.slots) (hn : (s.spaceAt i).leafAt w.page = none)
    (hf : Taken (s.spaceAt i) (s.pool.chainAt i) w.frame) (k : Kind) {o : Option Cursor}
    (hm : ∀ j, Mapping (s.spaceAt i).head j →
      j = slotOf w.page ∨ Mapping (withCursor (s.spaceAt i) o).head j) :
    ∃ T' plan, T.mapPage (UInt64.ofNat (addressOf w.page)) (frameAddress s.pool w.frame) k base
        bits = .ok (T', plan) ∧
      Represents (T'.apply plan) base bits
        (s.changeSpace i fun x => withCursor (x.map ⟨w.page, w.frame, k⟩) o) i := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 H
  have hl := (lt_of_occupied h ho).1
  obtain ⟨b, f, -⟩ := holds_iff.1 h
  have sh := (fits_of_holds h hl ho).shape
  obtain ⟨h1, h2⟩ := window_of_works sh.rows hw (Nat.le_refl _) (hw.elim fun _ k => k.2.2.2.2.1)
  obtain ⟨T', plan, e, hk⟩ := map_stands S sh hx b.aligned h1 h2 hn hs
    (frame_of_chain f (List.mem_map.2 ⟨_, hf.1, rfl⟩)).1 k
  refine ⟨T', plan, e, represents_iff.2 ?_⟩
  rw [spaceAt_self hl]
  exact ⟨ho, hx, hk _ rfl rfl rfl hm⟩

private theorem unmap_plan (h : s.Holds) (H : Represents T base bits s i)
    (hf : InFlight (s.spaceAt i) (s.pool.chainAt i) w false)
    (hc : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w)) (o : Option Cursor) :
    ∃ plan page, T.unmapPage (UInt64.ofNat (addressOf w.page)) base bits = .ok (plan, page) ∧
      Represents (T.apply plan) base bits
        (s.changeSpace i fun x => withCursor (x.unmap w.page) o) i := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 H
  have hl := (lt_of_occupied h ho).1
  simp only [InFlight, Bool.false_eq_true, ite_false] at hf
  obtain ⟨l, h1, -⟩ := hf
  obtain ⟨plan, e, hk⟩ := unmap_stands S (fits_of_holds h hl ho).shape h1
  refine ⟨plan, _, e, represents_iff.2 ?_⟩
  rw [spaceAt_self hl]
  exact ⟨ho, hx, hk _ rfl rfl rfl fun j hj => absurd hj (not_mapping hc j)⟩

/-- What a commit in progress says of the page in flight. -/
private theorem commit_page (h : s.Holds) (ho : s.occupied i = true)
    (hc : (s.spaceAt i).head.cursor = some (.commit w)) :
    Works (s.spaceAt i).head w (·.phase = .live) ∧ w.page < w.stop ∧
      slotOf w.page ∈ (s.spaceAt i).head.slots ∧ (s.spaceAt i).leafAt w.page = none ∧
      Taken (s.spaceAt i) (s.pool.chainAt i) w.frame := by
  have hs := (fits_of_holds h (lt_of_occupied h ho).1 ho).settled
  simp only [Settled, hc] at hs
  obtain ⟨-, hw, hp, -, ht⟩ := hs
  have lt : w.page < w.stop := hw.elim fun _ k => k.2.2.2.2.1
  refine ⟨hw, lt, (hp _ (Nat.le_refl _) lt).2, (hp _ (Nat.le_refl _) lt).1, ht w.frame ?_⟩
  unfold transit
  rw [hc]
  show w.frame ∈ framesFrom _ w.frame (w.stop - w.page)
  rw [show w.stop - w.page = w.stop - w.page - 1 + 1 by omega]
  exact List.mem_cons_self

/-- The table set gives the plan of the cursor, before the acknowledgement. A zero plan concerns no
table. -/
theorem plan_given (h : s.Holds) (H : Represents T base bits s i) {cu : Cursor}
    (hc : (s.spaceAt i).head.cursor = some cu) : match cu.plan with
      | .map a f k => a < 2 ^ 64 ∧ ∃ T' plan,
          T.mapPage (UInt64.ofNat a) (frameAddress s.pool f) k base bits = .ok (T', plan)
      | .unmap a => a < 2 ^ 64 ∧ ∃ plan page,
          T.unmapPage (UInt64.ofNat a) base bits = .ok (plan, page)
      | .zero _ => True := by
  have ho := (represents_iff.1 H).1
  have fits := fits_of_holds h (lt_of_occupied h ho).1 ho
  have hs := fits.settled
  have small {w : Work} {q : Region → Prop} (hw : Works (s.spaceAt i).head w q) :
      addressOf w.page < 2 ^ 64 :=
    Nat.lt_trans (window_of_works fits.shape.rows hw (Nat.le_refl _)
      (hw.elim fun _ k => k.2.2.2.2.1)).2 (by decide)
  match cu, hc with
  | .commit w, hc =>
    obtain ⟨hw, -, hp, hn, hf⟩ := commit_page h ho hc
    obtain ⟨T', plan, k, -⟩ := map_plan h H hw hp hn hf .userReadWrite
      (o := (s.spaceAt i).head.cursor) fun _ => .inr
    exact ⟨small hw, T', plan, k⟩
  | .mprotect w k true, hc =>
    simp only [Settled, hc, InFlight, ite_true] at hs
    obtain ⟨-, hw, ⟨hn, hf⟩, -, hp, -⟩ := hs
    obtain ⟨T', plan, k, -⟩ := map_plan h H hw hp hn hf k (o := (s.spaceAt i).head.cursor)
      fun _ => .inr
    exact ⟨small hw, T', plan, k⟩
  | .decommit w false, hc =>
    simp only [Settled, hc] at hs
    obtain ⟨plan, page, k, -⟩ := unmap_plan h H hs.2.2.1 (by simp [hc]) none
    exact ⟨small hs.2.1, plan, page, k⟩
  | .mprotect w k false, hc =>
    simp only [Settled, hc] at hs
    obtain ⟨plan, page, k, -⟩ := unmap_plan h H hs.2.2.1 (by simp [hc]) none
    exact ⟨small hs.2.1, plan, page, k⟩
  | .release w false, hc =>
    simp only [Settled, hc] at hs
    obtain ⟨plan, page, k, -⟩ := unmap_plan h H hs.2.2 (by simp [hc]) none
    exact ⟨small hs.2.1, plan, page, k⟩
  | .decommit w true, _ | .release w true, _ | .revoke f n, _ => trivial

private theorem zero_keeps (h : s.Holds) (e : s.resolve p = .ok i) {cu : Cursor}
    (hc : (s.spaceAt i).head.cursor = some cu) (H : Represents T base bits s i)
    (he : s.acknowledge p = .ok (s', step)) (hz : zeroing s i ≠ none) :
    Represents T base bits s' i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  obtain ⟨-, hx, S⟩ := represents_iff.1 H
  have commit (w : Work) : (s.spaceAt i).head.cursor ≠ some (.commit w) := fun q => by
    simp only [zeroing, q, ne_eq, not_true_eq_false] at hz
  obtain ⟨-, g, m, ⟨hn, -⟩ | ⟨f, k, kernel, -, -, count, rfl, stay⟩⟩ := acknowledge_moved h e hc he
  · exact absurd hn hz
  · rw [represents_iff, spaceAt_self (s := returned s i f kernel) hl]
    exact ⟨occupied_counted h count ho rfl, m.reset.trans hx, stands_congr S rfl rfl stay
      ((m.rows.resolve_left fun q => nomatch q.1).2.2.resolve_left nofun)
      (m.tables.resolve_left nofun) fun j q => absurd q (not_mapping commit j)⟩

/-- **The plan in flight** is one that the table set gives, and the set with the plan executed
stands for the space after the acknowledgement. A zero plan concerns no table. -/
theorem plan_applied (h : s.Holds) (e : s.resolve p = .ok i) {cu : Cursor}
    (hc : (s.spaceAt i).head.cursor = some cu) (H : Represents T base bits s i)
    (he : s.acknowledge p = .ok (s', step)) : match cu.plan with
      | .map a f k => ∃ T' plan, T.mapPage (UInt64.ofNat a) (frameAddress s.pool f) k base bits =
          .ok (T', plan) ∧ Represents (T'.apply plan) base bits s' i
      | .unmap a => ∃ plan page, T.unmapPage (UInt64.ofNat a) base bits = .ok (plan, page) ∧
          Represents (T.apply plan) base bits s' i
      | .zero _ => Represents T base bits s' i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have hs := (fits_of_holds h hl ho).settled
  have done {t : State} {u : Step} (q : s.acknowledge p = .ok (t, u)) : s' = t :=
    (Prod.mk.inj (Except.ok.inj (he.symm.trans q))).1
  match cu, hc with
  | .commit w, hc =>
    obtain ⟨hw, lt, hp, hn, hf⟩ := commit_page h ho hc
    by_cases hlt : w.page + 1 < w.stop
    · obtain ⟨g, -, -, q⟩ := acknowledge_commit_next h e hc hlt
      obtain rfl := done q
      refine map_plan h H hw hp hn hf _ ?_
      rintro j ⟨w', e', u, h1, h2, rfl⟩
      obtain rfl := Cursor.commit.inj (Option.some.inj (hc.symm.trans e'))
      by_cases hu : u = w.page
      · exact .inl (hu ▸ rfl)
      · exact .inr ⟨_, rfl, u, Nat.lt_of_le_of_ne h1 (Ne.symm hu), h2, rfl⟩
    · obtain rfl := done (acknowledge_commit_last e hc (Nat.not_lt.mp hlt))
      refine map_plan h H hw hp hn hf _ ?_
      rintro j ⟨w', e', u, h1, h2, rfl⟩
      obtain rfl := Cursor.commit.inj (Option.some.inj (hc.symm.trans e'))
      exact .inl (congrArg slotOf (by omega))
  | .mprotect w k true, hc =>
    simp only [Settled, hc, InFlight, ite_true] at hs
    obtain ⟨-, hw, ⟨hn, hf⟩, -, hp, -⟩ := hs
    obtain rfl := done (acknowledge_mprotect_map h e hc)
    exact map_plan h H hw hp hn hf _ fun j hj => absurd hj (not_mapping (by simp [hc]) j)
  | .decommit w false, hc =>
    simp only [Settled, hc] at hs
    obtain rfl := done (acknowledge_decommit_unmap e hc)
    exact unmap_plan h H hs.2.2.1 (by simp [hc]) _
  | .mprotect w k false, hc =>
    simp only [Settled, hc] at hs
    obtain rfl := done (acknowledge_mprotect_unmap e hc)
    exact unmap_plan h H hs.2.2.1 (by simp [hc]) _
  | .release w false, hc =>
    simp only [Settled, hc] at hs
    obtain rfl := done (acknowledge_release_unmap e hc)
    exact unmap_plan h H hs.2.2 (by simp [hc]) _
  | .decommit w true, hc | .release w true, hc | .revoke f n, hc =>
    exact zero_keeps h e hc H he (by simp [zeroing, hc])

/-- **After an acknowledgement** the table set of the code, on which the plan in flight has been
executed, stands for the space. -/
theorem represents_acknowledged {t : KrepiGen.Vm.page_tables.Tables 32#usize false}
    {base : Aeneas.Std.U64} {bits : Aeneas.Std.U8} (h : s.Holds) (e : s.resolve p = .ok i)
    (hx : TablesConfirmed t base bits s i) (he : s.acknowledge p = .ok (s', step)) :
    Represents (lowerOf t) (word64 base) (byte bits) s' i := by
  obtain ⟨j, cu, hj, hc⟩ := acknowledge_cursor he
  obtain rfl := Except.ok.inj (e.symm.trans hj)
  obtain ⟨T, H, hx⟩ := hx
  have k := plan_applied h e hc H he
  rw [hc, Option.map_some] at hx
  cases hp : cu.plan with
  | map a f kind =>
    rw [hp] at hx k
    obtain ⟨T₁, plan₁, q₁, ht⟩ := hx
    obtain ⟨T₂, plan₂, q₂, k⟩ := k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (q₁.symm.trans q₂))
    exact ht ▸ k
  | unmap a =>
    rw [hp] at hx k
    obtain ⟨plan₁, page₁, q₁, ht⟩ := hx
    obtain ⟨plan₂, page₂, q₂, k⟩ := k
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (q₁.symm.trans q₂))
    exact ht ▸ k
  | zero f =>
    rw [hp] at hx k
    exact hx ▸ k

end Krepi.Proofs.Vm.Refinement.TablesLemmas
