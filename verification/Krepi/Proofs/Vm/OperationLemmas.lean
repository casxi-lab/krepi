module

public import Krepi.Proofs.Objects.TableLemmas
public import Krepi.Proofs.Vm.FitsLemmas
public import Krepi.Proofs.Vm.PoolLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `Pool::take`, `reserve`, `decommit`, `mprotect`, `release` and `revoke_step`

For each of these entries:

- `<entry>_iff`: it succeeds exactly when its checks pass, and what it then gives, on any state;
- `<entry>_ok`: on a state that keeps the invariants, what the checks of a call that succeeds have
  found, and the state after it as an explicit change of the state before;
- `<entry>_holds` and `<entry>_step`: the invariants after it.

`release_total` and `revokeStep_total` say when a step of a long operation succeeds.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.OperationLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.PageTables (Kind PAGE_SIZE)
open Krepi.Proofs.Objects (except_bind_ok except_pure_ok)
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas
open Krepi.Proofs.Vm.FitsLemmas

/-! ## Runs of checks -/

/-- A check has one value. -/
theorem exists_unit {q : Unit → Prop} : (∃ u, q u) ↔ q () :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

/-- An armed fault-injection point refuses, and another does nothing. -/
theorem armed_ok {β : Type} {armed : Bool} {e : Error} {x : Except Error β} {b : β} :
    (if armed = true then (throw e : Except Error PUnit) >>= fun _ => x else x) = .ok b ↔
      armed = false ∧ x = .ok b := by
  cases armed <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A call that gives a state succeeds with what it gives beside it. -/
theorem map_fst_ok {α β : Type} {x : Except Error (α × β)} {a : α} :
    x.map (·.1) = .ok a ↔ ∃ b, x = .ok (a, b) := by
  cases x <;> simp [Except.map, Prod.ext_iff]

variable {s s' : State} {i : Nat} {p : ObjectRef} {a n v : UInt64} {armed : Bool} {step : Step}

/-- No plan is in flight. -/
theorem checkIdle_ok {h : Regions} : h.checkIdle = .ok () ↔ h.cursor = none := by
  unfold Regions.checkIdle Regions.inFlight
  cases h.cursor <;> simp

/-- The region is live. -/
theorem checkLive_ok {r : Region} : r.checkLive = .ok () ↔ r.phase = .live := by
  unfold Region.checkLive Region.isPending
  cases r.phase <;> simp

/-- A row of the region table is free. -/
theorem checkRows_ok {h : Regions} : s.checkRows h = .ok () ↔ h.regions.length < s.rows := by
  unfold State.checkRows
  split <;> simp [*]

/-- The protection has its form. -/
theorem checkProtection_ok {m : UInt64} :
    checkProtection m = .ok () ↔ protectionValid m = true := by
  unfold checkProtection; split <;> simp [*]

/-- The protection does not execute. -/
theorem checkExecute_ok {m : UInt64} : checkExecute m = .ok () ↔ protectionExecutes m = false := by
  unfold checkExecute
  split <;> simp [*]

/-- The address of a release that passes its checks. -/
theorem checkStart_ok : checkStart WINDOW a = .ok () ↔
    a.toNat % PAGE_SIZE = 0 ∧ VM_START ≤ a.toNat ∧ a.toNat < VM_END := by
  have hw : WINDOW.contains a.toNat = true ↔ VM_START ≤ a.toNat ∧ a.toNat < VM_END := by
    simp only [Window.contains, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  rw [← hw]
  unfold checkStart checkAlignment
  simp only [except_bind_ok, exists_unit]
  by_cases h : a.toNat % PAGE_SIZE = 0 <;> cases WINDOW.contains a.toNat <;>
    simp [h, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The region of a release that passes its check. -/
theorem checkStarting_ok {h : Regions} (hl : Rows h.regions) {r : Region} :
    h.checkStarting a = .ok r ↔ r ∈ h.regions ∧ r.start = a.toNat := by
  rw [← startingAt_eq_some hl]
  unfold Regions.checkStarting
  cases h.startingAt a.toNat <;> simp

/-! ## The slot of an idle process -/

/-- The space of a slot after a change of it. -/
theorem spaceAt_self (hi : i < s.spaces.length) (f : Space → Space) :
    (s.changeSpace i f).spaceAt i = f (s.spaceAt i) := by
  rw [spaceAt_changeSpace, ite_eq_left ⟨rfl, hi⟩]

/-- Two changes of a space are one. -/
theorem changeSpace_changeSpace (s : State) (i : Nat) (f g : Space → Space) :
    (s.changeSpace i f).changeSpace i g = s.changeSpace i fun x => g (f x) := by
  simp only [State.changeSpace, List.modify_modify_eq]
  rfl

/-- The end of a step of a release as one change of the space. -/
theorem endRelease_eq (s : State) (i : Nat) (r : Region) :
    s.endRelease i r = (s.changeSpace i (ended r),
      if r.pages ≤ r.progress ∨ r.count = 0 then .done else .again) := by
  unfold State.endRelease
  split
  · next h =>
    rw [show ended r = fun x => withCursor { x with head := x.head.remove r.start } none from by
      funext x; unfold ended; rw [ite_eq_left h]]
    simp only [State.settle, State.changeHead, changeSpace_changeSpace, withCursor]
  · next h =>
    rw [show ended r = (withCursor · none) from by funext x; unfold ended; rw [ite_eq_right h]]
    rfl

/-- What the invariants say of an occupied slot without a plan in flight. -/
theorem idle_quiet (h : s.Holds) (ho : s.occupied i = true)
    (e : (s.spaceAt i).head.cursor = none) :
    Quiet s.rows (s.spaceAt i) (s.pool.chainAt i) ∧
      ((s.spaceAt i).reset = false → Swept (s.spaceAt i)) := by
  have f := fits_of_holds h (lt_of_occupied h ho).1 ho
  refine ⟨quiet_of_fits f ?_, fun hx => swept_of_fits f hx fun w z he => ?_⟩
  · unfold transit; rw [e]; rfl
  · rw [e] at he; cases he

/-! ## `Pool::take` -/

/-- The state after `Pool::take` for process slot `i`, whose frame `f` was the top of the stack. -/
def takeState (s : State) (i f : Nat) (rest : List Nat) : State :=
  let pool := { s.pool with
    stack := rest
    chains := s.pool.chains.modify i (⟨f, .loaded⟩ :: ·) }
  { s with pool }.changeSpace i fun x => { x with untaken := x.untaken - 1 }

/-- `Pool::take` succeeds exactly when the reference resolves and a frame is free. -/
theorem take_iff {g : State × UInt64} : s.take p = .ok g ↔
    ∃ i, s.resolve p = .ok i ∧ ∃ f rest, s.pool.stack = f :: rest ∧
      (takeState s i f rest, UInt64.ofNat (s.pool.addressOf f)) = g := by
  unfold State.take
  simp only [except_bind_ok]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  unfold Pool.take
  cases s.pool.stack with
  | nil => simp [throw, throwThe, MonadExceptOf.throw]
  | cons f rest =>
    simp only [except_pure_ok]
    refine ⟨fun e => ⟨f, rest, rfl, e⟩, fun ⟨f', rest', hf, e⟩ => ?_⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hf
    exact e

/-- What `Pool::take` found and did. -/
theorem take_ok (h : s.Holds) (e : s.take p = .ok (s', v)) :
    let i := p.slot.toNat
    s.occupied i = true ∧ i < s.spaces.length ∧ ∃ f rest, s.pool.stack = f :: rest ∧
      s' = takeState s i f rest ∧ v = UInt64.ofNat (s.pool.addressOf f) := by
  obtain ⟨i, hi, f, rest, hf, hg⟩ := take_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  exact ⟨ho, hl, f, rest, hf, rfl, rfl⟩

/-- The space and the chain of the slot after `Pool::take`. -/
theorem takeState_slot (h : s.Holds) (ho : s.occupied i = true) (f : Nat) (rest : List Nat) :
    (takeState s i f rest).spaceAt i =
        { s.spaceAt i with untaken := (s.spaceAt i).untaken - 1 } ∧
      (takeState s i f rest).pool.chainAt i = ⟨f, .loaded⟩ :: s.pool.chainAt i := by
  obtain ⟨h1, h2⟩ := lt_of_occupied h ho
  constructor
  · exact spaceAt_self (s := { s with pool := _ }) h1 _
  · show (s.pool.chains.modify i _).getD i [] = _
    rw [getD_modify, ite_eq_left ⟨rfl, h2⟩]
    rfl

/-- A slot without a cursor fits with a loaded frame at the head of its chain that it did not hold,
and one page less to take. -/
private theorem fits_take {rows : Nat} {x : Space} {c : List Holding} (q : Quiet rows x c)
    (sw : x.reset = false → Swept x) (e : x.head.cursor = none) {f : Nat}
    (hf : f ∉ c.map (·.frame)) (m : Nat) :
    Fits rows { x with untaken := m } (⟨f, .loaded⟩ :: c) := by
  have k : Quiet rows { x with untaken := m } (⟨f, .loaded⟩ :: c) :=
    { shape :=
        { length := q.shape.length
          rows := q.shape.rows
          chain := List.nodup_cons.2 ⟨hf, q.shape.chain⟩
          pages := q.shape.pages
          frames := q.shape.frames
          held := fun l hl => by
            rcases q.shape.held l hl with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
            · exact .inl ⟨h1, h2, .tail _ h3, h4⟩
            · exact .inr ⟨h1, .tail _ h2, h3⟩
          unmapped := q.shape.unmapped
          root := q.shape.root
          counted := fun e =>
            let k := q.shape.counted e; ⟨k.nodup, k.small, k.mapped, k.used, k.bound⟩ }
      mapped := fun hx g hg => by
        rcases List.mem_cons.1 hg with hg | hg
        · cases hg
        · exact q.mapped hx g hg
      counts := q.counts }
  exact fits_of_quiet k e sw

/-- **`Pool::take` keeps the invariants.** -/
theorem take_holds (h : s.Holds) (hp : s.Loading p) (e : s.take p = .ok (s', v)) : s'.Holds := by
  obtain ⟨ho, hi, f, rest, hf, rfl, -⟩ := take_ok h e
  generalize hs : p.slot.toNat = i at *
  obtain ⟨hs1, hs2⟩ := takeState_slot h ho f rest
  obtain ⟨hb, hfr, hsl⟩ := holds_iff.1 h
  obtain ⟨-, u1, u2, u3, u4⟩ := hsl i hi
  have untaken := hs ▸ hp.2.2
  have idle := hs ▸ hp.2.1
  simp only [Regions.inFlight, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at idle
  have st := (frame_of_stack hfr).2 f (hf ▸ .head _)
  obtain ⟨q, sw⟩ := idle_quiet h ho idle
  have o : Only s (takeState s i f rest) i :=
    { kernel := hb.kernel
      booted := rfl
      caps := rfl
      config := rfl
      base := rfl
      frames := rfl
      contents := rfl
      chains := List.length_modify _ _ _
      spaces := List.length_modify _ _ _
      owner := fun _ => rfl
      space := fun j hj => by
        refine (spaceAt_changeSpace { s with pool := _ } i _ j).trans ?_
        rw [ite_eq_right fun e => hj e.1]
        rfl
      chain := fun j hj => by
        refine (getD_modify s.pool.chains i _ j).trans ?_
        rw [ite_eq_right fun e => hj e.1]
        rfl
      record := fun _ _ => rfl
      held := fun _ _ => rfl }
  refine holds_of_only h o ho ?_ ?_ (fun _ _ _ => rfl) ?_ ?_ ?_
  · rw [hs2, hf]
    exact List.perm_middle
  · exact fun g hg => hfr.stack g (hf ▸ .tail _ hg)
  · intro w hw
    rw [hs1] at hw
    exact absurd (idle.symm.trans hw) nofun
  · rw [hs1, hs2]
    exact fits_take q sw idle (st.2 i) _
  · have c1 : (takeState s i f rest).pool.heldBy i .committed = s.pool.heldBy i .committed := by
      unfold Pool.heldBy
      rw [hs2, List.countP_cons_of_neg fun h => Bool.false_ne_true h]
    have c2 : (takeState s i f rest).pool.heldBy i .loaded = s.pool.heldBy i .loaded + 1 := by
      unfold Pool.heldBy
      rw [hs2, List.countP_cons_of_pos rfl]
    unfold Usage
    rw [c1, c2, hs1]
    refine ⟨u1, u2, ?_, ?_⟩
    · have e : s.pool.heldBy i .loaded + 1 + ((s.spaceAt i).untaken - 1) + (s.spaceAt i).outside =
          s.pool.heldBy i .loaded + (s.spaceAt i).untaken + (s.spaceAt i).outside := by omega
      exact e ▸ u3
    · show if s.ownerAt i = some .kernel then _ - 1 = 0 else (s.spaceAt i).outside = 0
      split at u4
      · omega
      · next hn => rw [ite_eq_right hn]; exact u4

/-- `Pool::take` keeps the invariants, as a call. -/
theorem take_step (h : s.Holds) : State.StepBy .take s s' → s'.Holds
  | ⟨.take .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => take_holds h hp e

/-! ## `reserve` -/

/-- `reserve` succeeds exactly when its checks pass. -/
theorem reserve_iff {g : State × UInt64} : s.reserve p a n armed = .ok g ↔
    checkPlacement WINDOW a n = .ok () ∧ ∃ i, s.resolve p = .ok i ∧
      (s.spaceAt i).head.checkIdle = .ok () ∧
      ∃ start, (s.spaceAt i).head.place WINDOW a n = .ok start ∧
        s.checkRows (s.spaceAt i).head = .ok () ∧ armed = false ∧
        (s.changeSpace i fun x => { x with head := x.head.insert ⟨start, n.toNat, 0, .live⟩ },
          UInt64.ofNat start) = g := by
  unfold State.reserve
  simp only [except_bind_ok, exists_unit, armed_ok, except_pure_ok]
  rfl

/-- What the checks of a `reserve` have found, for a new region from `start`: a slot without a plan
in flight and with a free row; and a range of the window apart from every region, at the address
given or, with the address 0, at the lowest place. -/
structure Placed (s : State) (i : Nat) (a n : UInt64) (start : Nat) : Prop where
  occupied : s.occupied i = true
  slot : i < s.spaces.length
  idle : (s.spaceAt i).head.cursor = none
  row : (s.spaceAt i).head.regions.length < s.rows
  least : 1 ≤ n.toNat
  given : a ≠ 0 → start = a.toNat
  aligned : start % PAGE_SIZE = 0
  first : VM_START ≤ start
  last : start + 4096 * n.toNat ≤ VM_END
  apart : ∀ r ∈ (s.spaceAt i).head.regions, r.stop ≤ start ∨ start + 4096 * n.toNat ≤ r.start
  lowest : a = 0 → ∀ b, VM_START ≤ b → b < start →
    ∃ r ∈ (s.spaceAt i).head.regions, b < r.stop ∧ r.start < b + 4096 * n.toNat

/-- What a `reserve` found and did. -/
theorem reserve_ok (h : s.Holds) (e : s.reserve p a n armed = .ok (s', v)) :
    let i := p.slot.toNat
    armed = false ∧ Placed s i a n v.toNat ∧
      s' = s.changeSpace i fun x =>
        { x with head := x.head.insert ⟨v.toNat, n.toNat, 0, .live⟩ } := by
  obtain ⟨c1, i, hi, c2, start, c3, c4, ha, hg⟩ := reserve_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  have f := fits_of_holds h hl ho
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := place_ok f.shape.rows c1 c3
  have hv : (UInt64.ofNat start).toNat = start := by
    refine UInt64.toNat_ofNat_of_lt' ?_
    simp only [VM_END] at h5
    show start < 2 ^ 64
    omega
  rw [hv]
  exact ⟨ha, ⟨ho, hl, checkIdle_ok.1 c2, checkRows_ok.1 c4, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩

/-- **`reserve` keeps the invariants.** -/
theorem reserve_holds (h : s.Holds) (e : s.reserve p a n armed = .ok (s', v)) : s'.Holds := by
  obtain ⟨-, k, rfl⟩ := reserve_ok h e
  obtain ⟨q, sw⟩ := idle_quiet h k.occupied k.idle
  refine holds_changeSpace h k.occupied rfl rfl (fun w hw => ?_) ?_
  · exact absurd (k.idle.symm.trans hw) nofun
  · have hr : (⟨v.toNat, n.toNat, 0, .live⟩ : Region).progress = 0 := rfl
    have no := no_leaf_apart (r := ⟨v.toNat, n.toNat, 0, .live⟩) q.shape k.first k.apart
    have q' := quiet_insert (r := ⟨v.toNat, n.toNat, 0, .live⟩) q k.row
      ⟨k.aligned, k.least, k.first, k.last, rfl, hr ▸ Nat.zero_le _⟩ k.apart
    refine fits_of_quiet q' k.idle fun hx g hg l hl hc => ?_
    rcases mem_insertRegion.1 hg with rfl | hg
    · rw [no l hl] at hc; cases hc
    · exact sw hx g hg l hl hc

/-- `reserve` keeps the invariants, as a call. -/
theorem reserve_step (h : s.Holds) : State.StepBy .reserve s s' → s'.Holds
  | ⟨.reserve .., _, _, e⟩ => (map_fst_ok.1 e).elim fun _ e => reserve_holds h e

/-! ## The range of a commit, a decommit or an `mprotect` -/

/-- What the checks of a commit, a decommit or an `mprotect` have found of a range of `n` pages from
`a`: a slot without a plan in flight, a range of 1 to 512 pages of the window, and the live region
`r` that holds its pages. -/
structure Ranged (s : State) (i : Nat) (a n : UInt64) (r : Region) : Prop where
  occupied : s.occupied i = true
  slot : i < s.spaces.length
  idle : (s.spaceAt i).head.cursor = none
  aligned : a.toNat % PAGE_SIZE = 0
  least : 1 ≤ n.toNat
  most : n.toNat ≤ 512
  start : VM_START ≤ a.toNat
  stop : a.toNat + 4096 * n.toNat ≤ VM_END
  mem : r ∈ (s.spaceAt i).head.regions
  contains : r.contains a.toNat = true
  live : r.phase = .live
  first : pageOf r.start ≤ pageOf a.toNat
  last : pageOf a.toNat + n.toNat ≤ pageOf r.start + r.pages

/-- The checks of a range that pass. -/
theorem ranged (h : s.Holds) {r : Region} (c1 : checkRange WINDOW a n = .ok ())
    (c2 : s.resolve p = .ok i) (c3 : (s.spaceAt i).head.checkRegion a n = .ok r)
    (c4 : r.checkLive = .ok ()) (c5 : (s.spaceAt i).head.checkIdle = .ok ()) :
    i = p.slot.toNat ∧ Ranged s i a n r := by
  obtain ⟨hi, ho, hl⟩ := resolve_ok h c2
  obtain ⟨h1, h2, h3, h4, h5⟩ := checkRange_ok.1 c1
  have f := fits_of_holds h hl ho
  obtain ⟨h6, h7, h8, h9⟩ := (checkRegion_ok f.shape.rows h1).1 c3
  exact ⟨hi, ho, hl, checkIdle_ok.1 c5, h1, h2, h3, h4, h5, h6, h7, checkLive_ok.1 c4, h8, h9⟩

/-! ## `decommit` -/

/-- `decommit` succeeds exactly when its checks pass. -/
theorem decommit_iff {g : State × Step} : s.decommit p a n armed = .ok g ↔
    checkRange WINDOW a n = .ok () ∧ ∃ i, s.resolve p = .ok i ∧
      ∃ r, (s.spaceAt i).head.checkRegion a n = .ok r ∧ r.checkLive = .ok () ∧
        (s.spaceAt i).head.checkIdle = .ok () ∧ (s.spaceAt i).checkAllCommitted a n = .ok () ∧
        ∃ w, (s.spaceAt i).next (fun _ => true) r.start (pageOf a.toNat)
            (pageOf a.toNat + n.toNat) = some w ∧ armed = false ∧
          (s.changeSpace i (withCursor · (some (.decommit w false))),
            .plan (.unmap (addressOf w.page))) = g := by
  unfold State.decommit
  simp only [except_bind_ok, exists_unit]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  cases (s.spaceAt i).next (fun _ => true) r.start (pageOf a.toNat) (pageOf a.toNat + n.toNat) with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some w => simp only [armed_ok, except_pure_ok, Option.some.injEq, exists_eq_left']; rfl

/-- What a `decommit` found and did: every page of the range is mapped, and the cursor is that of
the first. -/
theorem decommit_ok (h : s.Holds) (e : s.decommit p a n armed = .ok (s', step)) :
    let i := p.slot.toNat
    armed = false ∧ ∃ r l, Ranged s i a n r ∧
      (∀ q, pageOf a.toNat ≤ q → q < pageOf a.toNat + n.toNat →
        ∃ m, (s.spaceAt i).leafAt q = some m) ∧
      (s.spaceAt i).leafAt (pageOf a.toNat) = some l ∧
      let w : Work := ⟨r.start, pageOf a.toNat, pageOf a.toNat + n.toNat, l.frame⟩
      (s.spaceAt i).next (fun _ => true) r.start w.page w.stop = some w ∧
        s' = s.changeSpace i (withCursor · (some (.decommit w false))) ∧
        step = .plan (.unmap (addressOf w.page)) := by
  obtain ⟨c1, i, hi, r, c2, c3, c4, c5, w, hw, ha, hg⟩ := decommit_iff.1 e
  obtain ⟨rfl, k⟩ := ranged h c1 hi c2 c3 c4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  have hc := checkAllCommitted_ok.1 c5
  obtain ⟨m, rfl, h1, h2, h3, -, h5⟩ := next_eq_some hw
  have hm : m.page = pageOf a.toNat := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) h1
    obtain ⟨m', hm'⟩ := hc _ (Nat.le_refl _) (Nat.lt_add_of_pos_right k.least)
    have := h5 _ (Nat.le_refl _) hlt m' hm'
    simp at this
  rw [hm] at hw h3
  rw [hm]
  exact ⟨ha, r, m, k, hc, h3, hw, rfl, rfl⟩

/-- **`decommit` keeps the invariants.** -/
theorem decommit_holds (h : s.Holds) (hp : s.Running p)
    (e : s.decommit p a n armed = .ok (s', step)) : s'.Holds := by
  obtain ⟨-, r, l, k, hc, -, hn, rfl, -⟩ := decommit_ok h e
  obtain ⟨q, sw⟩ := idle_quiet h k.occupied k.idle
  refine holds_changeSpace h k.occupied rfl rfl (fun w hw => ?_) ?_
  · cases hw
  · exact next_decommit_fits q hp.2 (sw hp.2) k.mem k.live k.first k.last hc hn

/-- `decommit` keeps the invariants, as a call. -/
theorem decommit_step (h : s.Holds) : State.StepBy .decommit s s' → s'.Holds
  | ⟨.decommit .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => decommit_holds h hp e

/-! ## `mprotect` -/

/-- `mprotect` succeeds exactly when its checks pass; the fault-injection point counts only for a
call that changes a page. -/
theorem mprotect_iff {m : UInt64} {g : State × Step} : s.mprotect p a n m armed = .ok g ↔
    checkRange WINDOW a n = .ok () ∧ checkProtection m = .ok () ∧ ∃ i, s.resolve p = .ok i ∧
      ∃ r, (s.spaceAt i).head.checkRegion a n = .ok r ∧ checkExecute m = .ok () ∧
        r.checkLive = .ok () ∧ (s.spaceAt i).head.checkIdle = .ok () ∧
        (s.spaceAt i).checkAllCommitted a n = .ok () ∧
        let o := (s.spaceAt i).next (·.kind != protectionKind m) r.start (pageOf a.toNat)
          (pageOf a.toNat + n.toNat)
        (o = none ∧ (s, .done) = g) ∨ armed = false ∧ ∃ w, o = some w ∧
          (s.changeSpace i (withCursor · (some (.mprotect w (protectionKind m) false))),
            .plan (.unmap (addressOf w.page))) = g := by
  unfold State.mprotect
  simp only [except_bind_ok, exists_unit]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i =>
    and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  cases (s.spaceAt i).next (·.kind != protectionKind m) r.start (pageOf a.toNat)
    (pageOf a.toNat + n.toNat) with
  | none => simp only [except_pure_ok, true_and, reduceCtorEq, false_and, exists_false, and_false,
      or_false]
  | some w =>
    simp only [armed_ok, except_pure_ok, reduceCtorEq, false_and, false_or, Option.some.injEq,
      exists_eq_left']
    rfl

/-- The kind that an `mprotect` asks for is read-write or read-only. -/
theorem protectionKind_cases (m : UInt64) :
    protectionKind m = .userReadWrite ∨ protectionKind m = .userReadOnly := by
  unfold protectionKind; split <;> simp

/-- What an `mprotect` found and did: every page of the range is mapped, and the cursor is that of
the first page of another kind, or there is none and nothing changed. -/
theorem mprotect_ok {m : UInt64} (h : s.Holds)
    (e : s.mprotect p a n m armed = .ok (s', step)) :
    let i := p.slot.toNat
    protectionValid m = true ∧ protectionExecutes m = false ∧ ∃ r, Ranged s i a n r ∧
      (∀ q, pageOf a.toNat ≤ q → q < pageOf a.toNat + n.toNat →
        ∃ l, (s.spaceAt i).leafAt q = some l) ∧
      let o := (s.spaceAt i).next (·.kind != protectionKind m) r.start (pageOf a.toNat)
        (pageOf a.toNat + n.toNat)
      (o = none ∧ s' = s ∧ step = .done) ∨ armed = false ∧ ∃ w, o = some w ∧
        s' = s.changeSpace i (withCursor · (some (.mprotect w (protectionKind m) false))) ∧
        step = .plan (.unmap (addressOf w.page)) := by
  obtain ⟨c1, c6, i, hi, r, c2, c7, c3, c4, c5, o⟩ := mprotect_iff.1 e
  obtain ⟨rfl, k⟩ := ranged h c1 hi c2 c3 c4
  refine ⟨checkProtection_ok.1 c6, checkExecute_ok.1 c7, r, k, checkAllCommitted_ok.1 c5, ?_⟩
  rcases o with ⟨ho, hg⟩ | ⟨ha, w, ho, hg⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  · exact .inl ⟨ho, rfl, rfl⟩
  · exact .inr ⟨ha, w, ho, rfl, rfl⟩

/-- **`mprotect` keeps the invariants.** -/
theorem mprotect_holds {m : UInt64} (h : s.Holds) (hp : s.Running p)
    (e : s.mprotect p a n m armed = .ok (s', step)) : s'.Holds := by
  obtain ⟨-, -, r, k, hc, ⟨-, rfl, -⟩ | ⟨-, w, hw, rfl, -⟩⟩ := mprotect_ok h e
  · exact h
  · obtain ⟨q, sw⟩ := idle_quiet h k.occupied k.idle
    refine holds_changeSpace h k.occupied rfl rfl (fun w hw => ?_) ?_
    · cases hw
    · exact next_mprotect_fits q hp.2 (sw hp.2) k.mem k.live (protectionKind_cases m) k.first
        k.last hc hw

/-- `mprotect` keeps the invariants, as a call. -/
theorem mprotect_step (h : s.Holds) : State.StepBy .mprotect s s' → s'.Holds
  | ⟨.mprotect .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => mprotect_holds h hp e

/-! ## `release` -/

/-- The region `r` after the write-back of a step of its release: pending, its progress past the
pages that the step examines. -/
def begun (r : Region) : Region :=
  { r with phase := .pending (min r.pages (r.progress + RELEASE_BATCH)) }

/-- The space with the region `r` as a step of its release writes it back. -/
def marked (r : Region) (x : Space) : Space :=
  { x with head := x.head.change r.start fun _ => begun r }

/-- `release` succeeds exactly when its checks pass. -/
theorem release_iff {g : State × Step} : s.release p a armed = .ok g ↔
    checkStart WINDOW a = .ok () ∧ ∃ i, s.resolve p = .ok i ∧
      ∃ r, (s.spaceAt i).head.checkStarting a = .ok r ∧ (s.spaceAt i).head.checkIdle = .ok () ∧
        armed = false ∧
        let o := (s.spaceAt i).next (fun _ => true) r.start (pageOf r.start + r.progress)
          (pageOf r.start + (begun r).progress)
        (o = none ∧ (s.changeSpace i (fun x => ended (begun r) (marked r x)),
            if r.pages ≤ (begun r).progress ∨ r.count = 0 then .done else .again) = g) ∨
          ∃ w, o = some w ∧
            (s.changeSpace i (fun x => withCursor (marked r x) (some (.release w false))),
              .plan (.unmap (addressOf w.page))) = g := by
  unfold State.release
  simp only [except_bind_ok, exists_unit, armed_ok]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  show _ ↔ ((s.spaceAt i).next _ _ _ (pageOf r.start + min r.pages (r.progress + RELEASE_BATCH)) =
    none ∧ _) ∨ ∃ w, (s.spaceAt i).next _ _ _
      (pageOf r.start + min r.pages (r.progress + RELEASE_BATCH)) = some w ∧ _
  cases (s.spaceAt i).next (fun _ => true) r.start (pageOf r.start + r.progress)
    (pageOf r.start + min r.pages (r.progress + RELEASE_BATCH)) with
  | none =>
    simp only [except_pure_ok, endRelease_eq, State.changeHead, changeSpace_changeSpace, true_and,
      reduceCtorEq, false_and, exists_false, or_false]
    rfl
  | some w =>
    simp only [except_pure_ok, State.give, State.changeHead, changeSpace_changeSpace,
      reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']
    rfl

/-- What the checks of a `release` have found: a slot without a plan in flight, and the region `r`
of the window that starts at the address. -/
structure Starting (s : State) (i : Nat) (a : UInt64) (r : Region) : Prop where
  occupied : s.occupied i = true
  slot : i < s.spaces.length
  idle : (s.spaceAt i).head.cursor = none
  aligned : a.toNat % PAGE_SIZE = 0
  first : VM_START ≤ a.toNat
  last : a.toNat < VM_END
  mem : r ∈ (s.spaceAt i).head.regions
  start : r.start = a.toNat

/-- What a `release` found and did, by the next page of its step. -/
theorem release_ok (h : s.Holds) (e : s.release p a armed = .ok (s', step)) :
    let i := p.slot.toNat
    armed = false ∧ ∃ r, Starting s i a r ∧
      let o := (s.spaceAt i).next (fun _ => true) r.start (pageOf r.start + r.progress)
        (pageOf r.start + (begun r).progress)
      (o = none ∧ s' = s.changeSpace i (fun x => ended (begun r) (marked r x)) ∧
          step = if r.pages ≤ (begun r).progress ∨ r.count = 0 then .done else .again) ∨
        ∃ w, o = some w ∧
          s' = s.changeSpace i (fun x => withCursor (marked r x) (some (.release w false))) ∧
          step = .plan (.unmap (addressOf w.page)) := by
  obtain ⟨c1, i, hi, r, c2, c3, ha, o⟩ := release_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  obtain ⟨h1, h2, h3⟩ := checkStart_ok.1 c1
  obtain ⟨h4, h5⟩ := (checkStarting_ok (fits_of_holds h hl ho).shape.rows).1 c2
  refine ⟨ha, r, ⟨ho, hl, checkIdle_ok.1 c3, h1, h2, h3, h4, h5⟩, ?_⟩
  rcases o with ⟨ho, hg⟩ | ⟨w, ho, hg⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  · exact .inl ⟨ho, rfl, rfl⟩
  · exact .inr ⟨w, ho, rfl, rfl⟩

/-- A step of the release of a region of an idle process succeeds. -/
theorem release_total (h : s.Holds) (hp : (s.resolve p).isOk = true) {r : Region}
    (hi : (s.spaceAt p.slot.toNat).head.cursor = none)
    (hr : r ∈ (s.spaceAt p.slot.toNat).head.regions) (ha : r.start = a.toNat) :
    ∃ g, s.release p a false = .ok g := by
  cases hj : s.resolve p with
  | error e => rw [hj] at hp; cases hp
  | ok j =>
    obtain ⟨rfl, ho, hl⟩ := resolve_ok h hj
    have f := fits_of_holds h hl ho
    have h1 := window_of_rows f.shape.rows hr
    have h2 := f.shape.rows.shape r hr
    have k {g} := fun o => (release_iff (g := g)).2 ⟨checkStart_ok.2 ⟨ha ▸ h2.1, by omega,
      by omega⟩, _, hj, r, (checkStarting_ok f.shape.rows).2 ⟨hr, ha⟩, checkIdle_ok.2 hi, rfl, o⟩
    cases ho : (s.spaceAt p.slot.toNat).next (fun _ => true) r.start (pageOf r.start + r.progress)
      (pageOf r.start + (begun r).progress) with
    | none => exact ⟨_, k (.inl ⟨ho, rfl⟩)⟩
    | some w => exact ⟨_, k (.inr ⟨w, ho, rfl⟩)⟩

section Marked

variable {rows : Nat} {x : Space} {c : List Holding} {r : Region}

/-- The progress of a region after the write-back of a step of its release. -/
theorem begun_progress (r : Region) :
    (begun r).progress = min r.pages (r.progress + RELEASE_BATCH) := rfl

/-- The row of a region after the write-back of a step of its release. -/
theorem mem_marked (hr : r ∈ x.head.regions) : begun r ∈ (marked r x).head.regions :=
  mem_change.2 ⟨r, hr, ite_eq_left rfl⟩

/-- The write-back of a step of a release keeps a space quiet. -/
theorem quiet_marked (q : Quiet rows x c) (hr : r ∈ x.head.regions) :
    Quiet rows (marked r x) c :=
  quiet_change q fun g hg e => by
    obtain rfl := eq_of_start q.shape.rows hg hr e
    exact ⟨rfl, rfl, rfl, Nat.min_le_left _ _⟩

/-- After the write-back of a step of a release, the pages of the region from its progress before
the step on may have a leaf. -/
theorem sweptFrom_marked (q : Quiet rows x c) (hr : r ∈ x.head.regions) (sw : Swept x) :
    SweptFrom (marked r x) r.start (pageOf r.start + r.progress) := by
  intro g' hg' l hl hc
  obtain ⟨g, hg, rfl⟩ := mem_change.1 hg'
  split at hc
  · next e =>
    obtain rfl := eq_of_start q.shape.rows hg hr e
    rw [ite_eq_left e, ite_eq_left (show g.start = (begun g).start from rfl)]
    exact sw g hg l hl hc
  · next e =>
    rw [ite_eq_right e, ite_eq_right fun e' => e e'.symm]
    exact sw g hg l hl hc

end Marked

/-- **`release` keeps the invariants.** -/
theorem release_holds (h : s.Holds) (hp : s.Running p)
    (e : s.release p a armed = .ok (s', step)) : s'.Holds := by
  obtain ⟨-, r, k, o⟩ := release_ok h e
  obtain ⟨q, sw⟩ := idle_quiet h k.occupied k.idle
  have q' := quiet_marked q k.mem
  have sw' := sweptFrom_marked q k.mem (sw hp.2)
  rcases o with ⟨ho, rfl, -⟩ | ⟨w, ho, rfl, -⟩
  · have hc := ended_eq (begun r) (marked r (s.spaceAt p.slot.toNat))
    refine holds_changeSpace h k.occupied hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 (fun w hw => ?_) ?_
    · exact absurd (hc.1.symm.trans hw) nofun
    · exact endRelease_fits q' hp.2 (mem_marked k.mem) (swept_of_next q' (mem_marked k.mem) sw' ho)
  · refine holds_changeSpace h k.occupied rfl rfl (fun w hw => ?_) ?_
    · cases hw
    · exact next_release_fits q' hp.2 (mem_marked k.mem) rfl sw' (Nat.le_add_right _ _) ho

/-- `release` keeps the invariants, as a call. -/
theorem release_step (h : s.Holds) : State.StepBy .release s s' → s'.Holds
  | ⟨.release .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => release_holds h hp e

/-! ## `revoke_step` -/

/-- `revoke_step` succeeds exactly when the reference resolves and no plan is in flight. -/
theorem revokeStep_iff {g : State × Step} : s.revokeStep p = .ok g ↔
    ∃ i, s.resolve p = .ok i ∧ (s.spaceAt i).head.checkIdle = .ok () ∧
      ((s.pool.chainAt i = [] ∧ (s.changeSpace i (fun x => { x with head := .new }), .done) = g) ∨
        ∃ h rest, s.pool.chainAt i = h :: rest ∧
          (s.changeSpace i (withCursor · (some (.revoke h.frame RELEASE_BATCH))),
            .plan (.zero h.frame)) = g) := by
  unfold State.revokeStep
  simp only [except_bind_ok, exists_unit]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases s.pool.chainAt i with
  | nil =>
    simp only [except_pure_ok, true_and, reduceCtorEq, false_and, exists_false, or_false]
    rfl
  | cons h rest =>
    simp only [except_pure_ok, reduceCtorEq, false_and, false_or, List.cons.injEq]
    exact ⟨fun e => ⟨h, rest, ⟨rfl, rfl⟩, e⟩, fun ⟨_, _, ⟨e, _⟩, e'⟩ => by subst e; exact e'⟩

/-- What a `revoke_step` found and did, by the chain of the process. -/
theorem revokeStep_ok (h : s.Holds) (e : s.revokeStep p = .ok (s', step)) :
    let i := p.slot.toNat
    s.occupied i = true ∧ i < s.spaces.length ∧ (s.spaceAt i).head.cursor = none ∧
      ((s.pool.chainAt i = [] ∧ s' = s.changeSpace i (fun x => { x with head := .new }) ∧
          step = .done) ∨
        ∃ g rest, s.pool.chainAt i = g :: rest ∧
          s' = s.changeSpace i (withCursor · (some (.revoke g.frame RELEASE_BATCH))) ∧
          step = .plan (.zero g.frame)) := by
  obtain ⟨i, hi, c1, o⟩ := revokeStep_iff.1 e
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
  refine ⟨ho, hl, checkIdle_ok.1 c1, ?_⟩
  rcases o with ⟨hc, hg⟩ | ⟨g, rest, hc, hg⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  · exact .inl ⟨hc, rfl, rfl⟩
  · exact .inr ⟨g, rest, hc, rfl, rfl⟩

/-- A step of the revocation of an idle process succeeds. -/
theorem revokeStep_total (h : s.Holds) (hp : (s.resolve p).isOk = true)
    (hi : (s.spaceAt p.slot.toNat).head.cursor = none) : ∃ g, s.revokeStep p = .ok g := by
  cases hj : s.resolve p with
  | error e => rw [hj] at hp; cases hp
  | ok j =>
    obtain ⟨rfl, -, -⟩ := resolve_ok h hj
    cases hc : s.pool.chainAt p.slot.toNat with
    | nil => exact ⟨_, revokeStep_iff.2 ⟨_, hj, checkIdle_ok.2 hi, .inl ⟨hc, rfl⟩⟩⟩
    | cons g rest =>
      exact ⟨_, revokeStep_iff.2 ⟨_, hj, checkIdle_ok.2 hi, .inr ⟨g, rest, hc, rfl⟩⟩⟩

/-- **`revoke_step` keeps the invariants.** -/
theorem revokeStep_holds (h : s.Holds) (hp : s.Reset p)
    (e : s.revokeStep p = .ok (s', step)) : s'.Holds := by
  obtain ⟨ho, -, hi, ⟨hc, rfl, -⟩ | ⟨g, rest, hc, rfl, -⟩⟩ := revokeStep_ok h e
  · refine holds_changeSpace h ho rfl rfl (fun w hw => ?_) ?_
    · cases hw
    · have q := (idle_quiet h ho hi).1.shape
      rw [hc] at q ⊢
      exact fits_revoked q hp.2
  · refine holds_changeSpace h ho rfl rfl (fun w hw => ?_) ?_
    · cases hw
    · exact fits_revoke (idle_quiet h ho hi).1 hp.2 hc (by decide) (Nat.le_refl _)

/-- `revoke_step` keeps the invariants, as a call. -/
theorem revokeStep_step (h : s.Holds) : State.StepBy .revokeStep s s' → s'.Holds
  | ⟨.revokeStep .., _, hp, e⟩ => (map_fst_ok.1 e).elim fun _ e => revokeStep_holds h hp e

end Krepi.Proofs.Vm.OperationLemmas
