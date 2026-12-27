module

public import Krepi.Proofs.Vm.AcknowledgeLemmas
public import Krepi.Proofs.Vm.CommitLemmas
public import Krepi.SpecProperties.Vm.Properties
import Krepi.Proofs.Objects.CountLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: what one call leaves

- `resolve_count`: a step `count` leaves what a reference resolves to;
- `acknowledge_moved`: what any acknowledgement writes, in one statement: the space of its process
  as `Moved` says and, for a zero plan alone, the return of its frame;
- the four properties of `Krepi.SpecProperties.Vm.Properties` that speak of single calls:
  `reserve_places`, `never_executable`, `writes_within` and `frames_return_zeroed`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.CallLemmas

open Krepi.Spec.Vm Krepi.SpecProperties.Vm
open Krepi.Spec.Objects (CountedItem Direction Kernel ObjectRef)
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CommitLemmas Krepi.Proofs.Vm.FitsLemmas
open Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.PoolLemmas
open Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.ReturnLemmas hiding stepOf

variable {s s' : State} {p : ObjectRef} {i : Nat} {x : Space} {r : Region} {v : Nat} {c : Call}

/-! ## The reference after a step `count` -/

/-- A step `count` changes the record of one slot, so every reference resolves as before. -/
theorem resolve_count {item : CountedItem} {n : UInt64} {d : Direction}
    (hk : s.kernel.count p item n d false = .ok s'.kernel) (q : ObjectRef) :
    s'.resolve q = s.resolve q := by
  obtain ⟨y, r', a, hy, -, -, -, e⟩ := Krepi.Proofs.Objects.count_ok hk
  have ht : s'.kernel.table =
      s.kernel.table.setSlot .process p.slot.toNat { y with record := r' } := by
    rw [e]; cases d <;> rfl
  have hs := Krepi.Proofs.Objects.slot?_setSlot s.kernel.table .process p.slot.toNat
    { y with record := r' } .process q.slot.toNat
  have hn : (s.kernel.table.setSlot .process p.slot.toNat { y with record := r' }).numberNat
    .process = s.kernel.table.numberNat .process := by simp
  unfold State.resolve Krepi.Spec.Objects.ObjectTable.resolve
  rw [ht]
  simp only [show Krepi.Spec.Objects.Kind.process.pool? = some .process from rfl, hn, hs, hy,
    Option.isSome_some, and_true, true_and]
  by_cases hj : q.slot.toNat = p.slot.toNat
  · simp only [hj, hy, ite_true]
    rw [show ({ y with record := r' } : Krepi.Spec.Objects.Slot).liveAt q.generation =
      y.liveAt q.generation from rfl]
    by_cases hp : s.kernel.table.numberNat .process = q.pool.toNat <;>
      cases y.liveAt q.generation <;> simp [hp]
  · simp only [hj, ite_false]

/-! ## The space of the process of a call -/

/-- A change that leaves the space of the slot leaves the state. -/
theorem changeSpace_self {g : Space → Space} (e : g (s.spaceAt i) = s.spaceAt i) :
    s.changeSpace i g = s :=
  (changeSpace_congr (g' := id) e).trans (by simp [State.changeSpace])

/-- What `WritesWithin` says of the space `x` of the process of the call `c` and of the space `y`
after it. -/
structure Moved (s : State) (c : Call) (x y : Space) : Prop where
  reset : y.reset = x.reset
  outside : y.outside = x.outside
  untaken : c.entry = .take ∨ y.untaken = x.untaken
  leaves : y.leaves = x.leaves ∨ c.entry = .acknowledge ∧
    ∀ l ∈ x.leaves ++ y.leaves, placeOf s c ≠ some (4096 * l.page) → l ∈ x.leaves ∧ l ∈ y.leaves
  rows : (c.entry = .revokeStep ∧ s.pool.chainAt (processOf c).slot.toNat = []) ∨
    (∀ r ∈ x.head.regions, r ∉ y.head.regions → (placeOf s c).any (covers r) = true) ∧
    (∀ r ∈ y.head.regions, c.entry = .reserve ∨ ∃ q ∈ x.head.regions, q.start = r.start ∧
      q.pages = r.pages ∧ (c.entry = .release ∨ q.phase = r.phase) ∧
      (q = r ∨ (placeOf s c).any (covers q) = true)) ∧
    (c.entry = .commit ∨ y.head.slots = x.head.slots)
  tables : c.entry = .commit ∨ y.tables = x.tables

/-- The rows that a call leaves alone. -/
private theorem rows_same (s : State) (c : Call) (l : List Region) :
    (∀ r ∈ l, r ∉ l → (placeOf s c).any (covers r) = true) ∧
      ∀ r ∈ l, c.entry = .reserve ∨ ∃ q ∈ l, q.start = r.start ∧ q.pages = r.pages ∧
        (c.entry = .release ∨ q.phase = r.phase) ∧
        (q = r ∨ (placeOf s c).any (covers q) = true) :=
  ⟨fun _ hr hn => absurd hr hn, fun r hr => .inr ⟨r, hr, rfl, rfl, .inr rfl, .inl rfl⟩⟩

/-- The rows after a change, and perhaps the removal, of that of the region of the call. -/
private theorem rows_moved (hx : Rows x.head.regions) (hr : r ∈ x.head.regions)
    (hv : r.start = v) (hp : (placeOf s c).any (covers r) = true) {f : Region → Region}
    (h1 : (f r).start = r.start) (h2 : (f r).pages = r.pages)
    (h3 : c.entry = .release ∨ r.phase = (f r).phase) {l : List Region}
    (hl : l = (x.head.change v f).regions ∨ l = ((x.head.change v f).remove v).regions) :
    (∀ r ∈ x.head.regions, r ∉ l → (placeOf s c).any (covers r) = true) ∧
      ∀ r ∈ l, c.entry = .reserve ∨ ∃ q ∈ x.head.regions, q.start = r.start ∧
        q.pages = r.pages ∧ (c.entry = .release ∨ q.phase = r.phase) ∧
        (q = r ∨ (placeOf s c).any (covers q) = true) := by
  subst hv
  constructor
  · intro q hq hn
    by_cases e : q.start = r.start
    · exact eq_of_start hx hq hr e ▸ hp
    · have hm : q ∈ (x.head.change r.start f).regions := mem_change.2 ⟨q, hq, ite_eq_right e⟩
      rcases hl with rfl | rfl
      · exact absurd hm hn
      · exact absurd (mem_remove.2 ⟨hm, e⟩) hn
  · intro g hg
    have hm : g ∈ (x.head.change r.start f).regions := by
      rcases hl with rfl | rfl
      · exact hg
      · exact (mem_remove.1 hg).1
    obtain ⟨q, hq, rfl⟩ := mem_change.1 hm
    refine .inr ⟨q, hq, ?_⟩
    split
    · next e =>
      obtain rfl := eq_of_start hx hq hr e
      exact ⟨h1.symm, h2.symm, h3, .inr hp⟩
    · exact ⟨rfl, rfl, .inr rfl, .inl rfl⟩

/-- A new cursor alone. -/
theorem moved_cursor (s : State) (c : Call) (x : Space) (o : Option Cursor) :
    Moved s c x (withCursor x o) :=
  ⟨rfl, rfl, .inr rfl, .inl rfl, .inr ⟨(rows_same ..).1, (rows_same ..).2, .inr rfl⟩, .inr rfl⟩

/-- The map of the page in flight. -/
private theorem moved_map {l : Leaf} (hp : placeOf s (.acknowledge p) = some (4096 * l.page))
    (o : Option Cursor) : Moved s (.acknowledge p) x (withCursor (x.map l) o) := by
  refine ⟨rfl, rfl, .inr rfl, .inr ⟨rfl, fun m hm hn => ?_⟩,
    .inr ⟨(rows_same ..).1, (rows_same ..).2, .inr rfl⟩, .inr rfl⟩
  have : m ∈ x.leaves := by
    rcases List.mem_append.1 hm with hm | hm
    · exact hm
    · exact (List.mem_cons.1 hm).resolve_left fun e => hn (e ▸ hp)
  exact ⟨this, List.mem_cons_of_mem _ this⟩

/-- The unmap of the page in flight. -/
private theorem moved_unmap {q : Nat} (hp : placeOf s (.acknowledge p) = some (4096 * q))
    (o : Option Cursor) : Moved s (.acknowledge p) x (withCursor (x.unmap q) o) := by
  refine ⟨rfl, rfl, .inr rfl, .inr ⟨rfl, fun m hm hn => ?_⟩,
    .inr ⟨(rows_same ..).1, (rows_same ..).2, .inr rfl⟩, .inr rfl⟩
  have : m ∈ x.leaves := (List.mem_append.1 hm).elim id fun hm => (List.mem_filter.1 hm).1
  exact ⟨this, List.mem_filter.2 ⟨this, bne_iff_ne.2 fun e => hn (e ▸ hp)⟩⟩

/-- The return of a page of the region of the call, and a new cursor. -/
private theorem moved_lowered (hx : Rows x.head.regions) (hr : r ∈ x.head.regions)
    (hv : r.start = v) (hp : (placeOf s c).any (covers r) = true) (o : Option Cursor) :
    Moved s c x (withCursor (lowered v x) o) := by
  have k := rows_moved hx hr hv hp (f := fun r => { r with count := r.count - 1 }) rfl rfl
    (.inr rfl) (.inl rfl)
  exact ⟨rfl, rfl, .inr rfl, .inl rfl, .inr ⟨k.1, k.2, .inr rfl⟩, .inr rfl⟩

/-- The end of a step of the release of the region of the call, after a change `f` of its row. -/
private theorem moved_ended (hx : Rows x.head.regions) (hr : r ∈ x.head.regions)
    (hv : r.start = v) (hp : (placeOf s c).any (covers r) = true) {f : Region → Region}
    (h1 : (f r).start = r.start) (h2 : (f r).pages = r.pages)
    (h3 : c.entry = .release ∨ r.phase = (f r).phase) {q : Region} (hq : q.start = v) :
    Moved s c x (ended q { x with head := x.head.change v f }) := by
  obtain ⟨-, e2, e3, e4, e5, e6, e7, e8⟩ := ended_eq q { x with head := x.head.change v f }
  have k := rows_moved (l := (ended q { x with head := x.head.change v f }).head.regions)
    hx hr hv hp h1 h2 h3 (by
      rw [e8, hq]
      split
      · exact .inr rfl
      · exact .inl rfl)
  exact ⟨e5, e7, .inr e6, .inl e3, .inr ⟨k.1, k.2, .inr e2⟩, .inr e4⟩

/-! ## What an acknowledgement writes -/

/-- A step whose cursor has another plan than a map, and whose end has none, is no map. -/
private theorem stepOf_map {α : Type} {last : Step} {o : Option α} {f : α → Cursor} {a g : Nat}
    {k : Krepi.Spec.PageTables.Kind} (hl : last ≠ .plan (.map a g k))
    (ho : ∀ w, (f w).plan ≠ .map a g k) :
    ReturnLemmas.stepOf last (o.map f) ≠ .plan (.map a g k) := by
  cases o with
  | none => exact hl
  | some w => exact fun e => ho w (Step.plan.inj e)

/-- **An acknowledgement in one statement.** A plan that it then gives maps no page but read-write
or read-only; the space of the process is `Moved`; and the rest of the state is as before or, for
the zero plan of a frame of the chain, that after its return, which changes no leaf. -/
theorem acknowledge_moved (h : s.Holds) (e : s.resolve p = .ok i) {cu : Cursor}
    (hc : (s.spaceAt i).head.cursor = some cu) {step : Step}
    (he : s.acknowledge p = .ok (s', step)) :
    (∀ a f k, step = .plan (.map a f k) → k = .userReadWrite ∨ k = .userReadOnly) ∧
    ∃ g : Space → Space, Moved s (.acknowledge p) (s.spaceAt i) (g (s.spaceAt i)) ∧
      ((zeroing s i = none ∧ s' = s.changeSpace i g) ∨
        ∃ f k kernel, zeroing s i = some f ∧ ⟨f, k⟩ ∈ s.pool.chainAt i ∧
          s.kernel.count p k.item 1 .credit false = .ok kernel ∧
          s' = (returned s i f kernel).changeSpace i g ∧
          (g (s.spaceAt i)).leaves = (s.spaceAt i).leaves) := by
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h e
  have fits := fits_of_holds h hl ho
  have rows := fits.shape.rows
  have hs := fits.settled
  have done {t : State} {u : Step} (q : s.acknowledge p = .ok (t, u)) : s' = t ∧ step = u :=
    Prod.mk.inj (Except.ok.inj (he.symm.trans q))
  have inside {w : Work} {q : Region → Prop} (hw : Works (s.spaceAt p.slot.toNat).head w q) :
      ∃ r ∈ (s.spaceAt p.slot.toNat).head.regions, r.start = w.region ∧
        (some (4096 * w.page)).any (covers r) = true := by
    obtain ⟨r, hm, er, -, h1, h2, h3⟩ := hw
    exact ⟨r, hm, er, (contains_page (rows.shape r hm).1 _).2 ⟨h1, by omega⟩⟩
  match cu, hc with
  | .commit w, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = none := by simp only [zeroing, hc]
    by_cases hlt : w.page + 1 < w.stop
    · obtain ⟨g, -, -, q⟩ := acknowledge_commit_next h e hc hlt
      obtain ⟨rfl, rfl⟩ := done q
      exact ⟨fun _ _ _ q => by (cases q; exact .inl rfl), _, moved_map pl _, .inl ⟨zr, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := done (acknowledge_commit_last e hc (Nat.not_lt.mp hlt))
      exact ⟨nofun, _, moved_map pl _, .inl ⟨zr, rfl⟩⟩
  | .decommit w false, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = none := by simp only [zeroing, hc]
    obtain ⟨rfl, rfl⟩ := done (acknowledge_decommit_unmap e hc)
    exact ⟨nofun, _, moved_unmap pl _, .inl ⟨zr, rfl⟩⟩
  | .mprotect w k false, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = none := by simp only [zeroing, hc]
    obtain ⟨rfl, rfl⟩ := done (acknowledge_mprotect_unmap e hc)
    simp only [Settled, hc] at hs
    exact ⟨fun _ _ _ q => by (cases q; exact hs.2.2.2.2.2.1), _, moved_unmap pl _, .inl ⟨zr, rfl⟩⟩
  | .release w false, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = none := by simp only [zeroing, hc]
    obtain ⟨rfl, rfl⟩ := done (acknowledge_release_unmap e hc)
    exact ⟨nofun, _, moved_unmap pl _, .inl ⟨zr, rfl⟩⟩
  | .mprotect w k true, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = none := by simp only [zeroing, hc]
    obtain ⟨rfl, rfl⟩ := done (acknowledge_mprotect_map h e hc)
    exact ⟨fun _ _ _ q => absurd q (stepOf_map nofun nofun), _,
      moved_map (l := ⟨w.page, w.frame, k⟩) pl _, .inl ⟨zr, rfl⟩⟩
  | .decommit w true, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = some w.frame := by simp only [zeroing, hc]
    obtain ⟨hf, kernel, hk, q⟩ := acknowledge_decommit_zero h e hc
    obtain ⟨rfl, rfl⟩ := done q
    simp only [Settled, hc] at hs
    obtain ⟨r, hm, er, cv⟩ := inside hs.2.1
    exact ⟨fun _ _ _ q => absurd q (stepOf_map nofun nofun), _,
      moved_lowered rows hm er (pl ▸ cv) _, .inr ⟨_, _, _, zr, hf, hk, rfl, rfl⟩⟩
  | .release w true, hc =>
    have pl : placeOf s (.acknowledge p) = some (4096 * w.page) := by simp only [placeOf, hc]
    have zr : zeroing s p.slot.toNat = some w.frame := by simp only [zeroing, hc]
    obtain ⟨hf, kernel, hk, r, hm, er, -, -, q⟩ := acknowledge_release_zero h e hc
    simp only [Settled, hc] at hs
    obtain ⟨r', hm', er', cv⟩ := inside hs.2.1
    obtain rfl := eq_of_start rows hm hm' (er.trans er'.symm)
    split at q
    · obtain ⟨rfl, rfl⟩ := done q
      refine ⟨fun _ _ _ q => ?_, _, moved_ended rows hm er (pl ▸ cv)
        (f := fun r => { r with count := r.count - 1 }) rfl rfl (.inr rfl)
        (q := { r with count := r.count - 1 }) er,
        .inr ⟨_, _, _, zr, hf, hk, rfl, (ended_eq _ _).2.2.1⟩⟩
      split at q <;> cases q
    · obtain ⟨rfl, rfl⟩ := done q
      exact ⟨nofun, _, moved_lowered rows hm er (pl ▸ cv) _,
        .inr ⟨_, _, _, zr, hf, hk, rfl, rfl⟩⟩
  | .revoke f left, hc =>
    have zr : zeroing s p.slot.toNat = some f := by simp only [zeroing, hc]
    obtain ⟨k, rest, hch, kernel, hk, q⟩ := acknowledge_revoke h e hc
    obtain ⟨rfl, rfl⟩ := done q
    refine ⟨fun _ _ _ q => absurd q ?_, _, moved_cursor ..,
      .inr ⟨_, _, _, zr, hch ▸ List.mem_cons_self, hk, rfl, rfl⟩⟩
    unfold revokeNext
    split
    · exact stepOf_map nofun nofun
    · exact nofun

/-! ## The calls that write for one process -/

/-- The state after the return of a frame and a change of the space of its process. -/
theorem only_returned (h : s.Holds) (e : s.resolve p = .ok i) {item : CountedItem} {n : UInt64}
    {d : Direction} {kernel : Kernel} (hk : s.kernel.count p item n d false = .ok kernel)
    (f : Nat) (g : Space → Space) : Only s ((returned s i f kernel).changeSpace i g) i :=
  only_count (pool := s.pool.giveBack i f) (contents := s.contents.set f 0) h e hk rfl rfl
    (List.length_set ..) (List.length_modify ..)
    (fun j hj => (chainAt_giveBack s.pool i f j).trans (ite_eq_right hj)) g

/-- The state after `Pool::take`. -/
private theorem only_take (h : s.Holds) (i f : Nat) (rest : List Nat) :
    Only s (takeState s i f rest) i where
  kernel := h.1.1
  booted := rfl
  caps := rfl
  config := rfl
  base := rfl
  frames := rfl
  contents := rfl
  chains := List.length_modify ..
  spaces := List.length_modify ..
  owner _ := rfl
  space j hj := by
    refine (spaceAt_changeSpace { s with pool := _ } i _ j).trans ?_
    rw [ite_eq_right fun e => hj e.1]
    rfl
  chain j hj := (getD_modify s.pool.chains i _ j).trans (ite_eq_right fun e => hj e.1)
  record _ _ := rfl
  held _ _ := rfl

/-- **Proves `WritesWithin`.** -/
theorem writes_within : WritesWithin := by
  intro s s' c h hp hc
  refine (fun (k : Only s s' (processOf c).slot.toNat ∧ Moved s c _ _ ∧ _ ∧ _ ∧ _) =>
    ⟨k.1.config, k.1.base, k.1.frames, fun j _ hj =>
      ⟨k.1.space j hj, k.1.chain j hj, k.1.record j hj, k.1.held j hj⟩,
      k.2.2.1, k.2.1.reset, k.2.1.outside, k.2.1.untaken, k.2.1.leaves, k.2.1.rows, k.2.1.tables,
      k.2.2.2.1, k.2.2.2.2⟩) ?_
  -- A call that changes the space of its process alone.
  have changed {c : Call} (g : Space → Space) (hi : (processOf c).slot.toNat < s.spaces.length)
      (m : Moved s c (s.spaceAt (processOf c).slot.toNat)
        (g (s.spaceAt (processOf c).slot.toNat))) :
      Only s (s.changeSpace (processOf c).slot.toNat g) (processOf c).slot.toNat ∧
        Moved s c (s.spaceAt (processOf c).slot.toNat)
          ((s.changeSpace (processOf c).slot.toNat g).spaceAt (processOf c).slot.toNat) :=
    ⟨only_changeSpace h g, by rw [spaceAt_self hi]; exact m⟩
  cases c with
  | take p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨ho, -, f, rest, -, rfl, -⟩ := take_ok h e
    refine ⟨only_take h _ f rest, ?_, fun _ _ _ => rfl, .inl rfl, rfl⟩
    show Moved s _ _ ((takeState s p.slot.toNat f rest).spaceAt p.slot.toNat)
    rw [(takeState_slot h ho f rest).1]
    exact ⟨rfl, rfl, .inl rfl, .inl rfl, .inr ⟨(rows_same ..).1, (rows_same ..).2, .inr rfl⟩,
      .inr rfl⟩
  | reserve p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, k, rfl⟩ := reserve_ok h e
    obtain ⟨o, m⟩ := changed (c := .reserve p a n) (fun x => { x with
      head := x.head.insert ⟨v.toNat, n.toNat, 0, .live⟩ }) k.slot ⟨rfl, rfl, .inr rfl, .inl rfl,
        .inr ⟨fun r hr hn => absurd (mem_insertRegion.2 (.inr hr)) hn, fun _ _ => .inl rfl,
          .inr rfl⟩, .inr rfl⟩
    exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
  | commit p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, i, hi, -⟩ := commit_iff.1 e
    obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
    obtain ⟨-, r, top, kernel, k, hk, rfl, -⟩ := commit_ok h e
    obtain ⟨-, -, others⟩ := takes_eq (lt_of_occupied h ho).2 k.free
    refine ⟨only_count (pool := s.pool.takeCommitted p.slot.toNat n.toNat)
      (contents := s.contents) h hi hk (by rw [takeCommitted_eq k.free])
      (by rw [takeCommitted_eq k.free]) rfl
      (by rw [takeCommitted_eq k.free]; exact List.length_modify ..) others _, ?_,
      fun _ _ _ => rfl, .inr (.inl rfl), (apply_count h ho ..).trans (congrArg some hk)⟩
    show Moved s _ _ (((charged s p.slot.toNat n.toNat kernel).changeSpace _ _).spaceAt
      p.slot.toNat)
    rw [spaceAt_self (s := charged s p.slot.toNat n.toNat kernel) hl]
    have m := rows_moved (s := s) (c := .commit p a n)
      (fits_of_holds h hl ho).shape.rows k.range.mem rfl k.range.contains
      (f := ({ · with count := r.count + n.toNat })) rfl rfl (.inr rfl) (.inl rfl)
    exact ⟨rfl, rfl, .inr rfl, .inl rfl, .inr ⟨m.1, m.2, .inl rfl⟩, .inl rfl⟩
  | decommit p a n =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, r, l, k, -, -, -, e, -⟩ := decommit_ok h e
    obtain ⟨o, m⟩ := changed (c := .decommit p a n) (withCursor · _) k.slot (moved_cursor ..)
    subst e
    exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
  | mprotect p a n b =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, -, r, k, -, ⟨-, e, -⟩ | ⟨-, w, -, e, -⟩⟩ := mprotect_ok h e
    · obtain ⟨o, m⟩ := changed (c := .mprotect p a n b) (withCursor · none) k.slot
        (moved_cursor ..)
      have e : s.changeSpace (processOf (.mprotect p a n b)).slot.toNat (withCursor · none) =
          s' := (changeSpace_self (withCursor_self k.idle)).trans e.symm
      rw [e] at o m
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
    · obtain ⟨o, m⟩ := changed (c := .mprotect p a n b) (withCursor · _) k.slot (moved_cursor ..)
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
  | release p a =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, r, k, hr⟩ := release_ok h e
    have rows := (fits_of_holds h k.slot k.occupied).shape.rows
    have cv : (placeOf s (.release p a)).any (covers r) = true :=
      (contains_iff r _).2 (by have := (rows.shape r k.mem).2.1; have := k.start; omega)
    rcases hr with ⟨-, e, -⟩ | ⟨w, -, e, -⟩
    · obtain ⟨o, m⟩ := changed (c := .release p a) (fun x => ended (begun r) (marked r x)) k.slot
        (moved_ended rows k.mem rfl cv (f := fun _ => begun r) rfl rfl (.inl rfl) (q := begun r)
          rfl)
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
    · have q := rows_moved rows k.mem rfl cv (f := fun _ => begun r) rfl rfl (.inl rfl) (.inl rfl)
      obtain ⟨o, m⟩ := changed (c := .release p a)
        (fun x => withCursor (marked r x) (some (.release w false))) k.slot
        ⟨rfl, rfl, .inr rfl, .inl rfl, .inr ⟨q.1, q.2, .inr rfl⟩, .inr rfl⟩
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
  | revokeStep p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨-, hl, -, ⟨hch, e, -⟩ | ⟨g, rest, -, e, -⟩⟩ := revokeStep_ok h e
    · obtain ⟨o, m⟩ := changed (c := .revokeStep p) (fun x => { x with head := .new }) hl
        ⟨rfl, rfl, .inr rfl, .inl rfl, .inl ⟨rfl, hch⟩, .inr rfl⟩
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
    · obtain ⟨o, m⟩ := changed (c := .revokeStep p) (withCursor · _) hl (moved_cursor ..)
      subst e
      exact ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), rfl⟩
  | acknowledge p =>
    obtain ⟨v, e⟩ := map_fst_ok.1 hc
    obtain ⟨i, cu, hi, hcu⟩ := acknowledge_cursor e
    obtain ⟨-, g, m, hg⟩ := acknowledge_moved h hi hcu e
    obtain ⟨rfl, ho, hl⟩ := resolve_ok h hi
    rcases hg with ⟨hz, rfl⟩ | ⟨f, k, kernel, hz, hf, hk, rfl, -⟩
    · obtain ⟨o, m⟩ := changed (c := .acknowledge p) g hl m
      refine ⟨o, m, fun _ _ _ => rfl, .inr (.inr (.inr rfl)), ?_⟩
      simp only [countOf, hz]
      rw [List.find?_eq_none.2 (by simp)]
      rfl
    · have m' : Moved s (.acknowledge p) (s.spaceAt p.slot.toNat)
          (((returned s p.slot.toNat f kernel).changeSpace p.slot.toNat g).spaceAt
            p.slot.toNat) := by
        rw [spaceAt_self (s := returned s p.slot.toNat f kernel) hl]; exact m
      refine ⟨only_returned h hi hk f g, m', fun a _ ha => ?_, .inr (.inr (.inl ?_)), ?_⟩
      · refine (contentAt_returned s p.slot.toNat f a kernel).trans (ite_eq_right fun e => ha ?_)
        exact e ▸ hz.symm
      · exact (congrArg Option.isSome hz).trans rfl
      · have hd := (fits_of_holds h hl ho).shape.chain
        have : (s.pool.chainAt p.slot.toNat).find? (fun h => some f == some h.frame) =
            some ⟨f, k⟩ := by
          refine Eq.trans ?_ ((find_frame hd).2 ⟨hf, rfl⟩)
          congr 1
          funext h
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq, eq_comm]
        simp only [countOf, hz, this]
        exact (apply_count h ho ..).trans (congrArg some hk)

/-! ## The place of a new region -/

/-- **Proves `ReservePlaces`.** -/
theorem reserve_places : ReservePlaces := by
  intro s s' p a n v h _ e
  obtain ⟨-, k, rfl⟩ := reserve_ok h e
  have rows := (fits_of_holds h k.slot k.occupied).shape.rows
  have hd : ∀ q ∈ (s.spaceAt p.slot.toNat).head.regions, q.start ≠ v.toNat := by
    intro q hq e
    have h1 := k.apart q hq
    have h2 := (rows.shape q hq).2.1
    have h3 := k.least
    simp only [Region.stop, Krepi.Spec.PageTables.PAGE_SIZE] at h1
    omega
  obtain ⟨f1, f2⟩ := filter_insertRegion (r := ⟨v.toNat, n.toNat, 0, .live⟩) hd
  dsimp only
  rw [spaceAt_self k.slot]
  refine ⟨fun ha => UInt64.toNat_inj.1 (k.given ha), k.first, k.last, fun q hq o => ?_, k.lowest,
    f1, f2, changeSpace_congr rfl⟩
  have h1 := k.apart q hq
  simp only [Region.stop, Krepi.Spec.PageTables.PAGE_SIZE] at h1
  omega

/-! ## No page is executable -/

/-- What the invariants say of a leaf of any slot. -/
theorem leaf_held (h : s.Holds) (hi : i < s.spaces.length) {l : Leaf}
    (hl : l ∈ (s.spaceAt i).leaves) : LeafIn (s.spaceAt i) (s.pool.chainAt i) l := by
  rcases ((holds_iff.mp h).2.2 i hi).1 with ⟨-, f⟩ | ⟨-, e, -⟩
  · exact f.shape.held l hl
  · rw [e] at hl; cases hl

/-- A space of the state is that of a slot. -/
private theorem spaceAt_of_mem (hx : x ∈ s.spaces) : ∃ i < s.spaces.length, s.spaceAt i = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, hi, by simp [State.spaceAt, List.getD_eq_getElem?_getD, hi]⟩

private theorem not_executable {k : Krepi.Spec.PageTables.Kind}
    (h : k = .userReadWrite ∨ k = .userReadOnly) : k.attributes.executable = false := by
  rcases h with rfl | rfl <;> decide

private theorem toOption_step {y : Except Error (State × Step)} {u : Step}
    (h : y.toOption.map (·.2) = some u) : ∃ t, y = .ok (t, u) := by
  cases y with
  | error => cases h
  | ok g => exact ⟨g.1, by cases h; rfl⟩

private theorem bind_error {α β : Type} {y : Except Error α} {f : α → Except Error β}
    {e : Error} : (y >>= f) = .error e ↔ y = .error e ∨ ∃ a, y = .ok a ∧ f a = .error e := by
  cases y <;> simp [bind, Except.bind]

private theorem checkRange_error {a n : UInt64} {e : Error}
    (h : checkRange WINDOW a n = .error e) : e = .alignment ∨ e = .length ∨ e = .window := by
  unfold checkRange checkAlignment at h
  rcases bind_error.1 h with h | ⟨_, -, h⟩
  · split at h <;> cases h
    exact .inl rfl
  · dsimp only at h
    by_cases h2 : n.toNat < 1 ∨ MAX_CALL_PAGES < n.toNat
    · rw [ite_eq_left h2] at h; cases h; exact .inr (.inl rfl)
    · rw [ite_eq_right h2] at h
      split at h <;> cases h
      exact .inr (.inr rfl)

private theorem resolve_error {e : Error} (h : s.resolve p = .error e) :
    e = .wrongPool ∨ e = .staleReference := by
  unfold State.resolve Krepi.Spec.Objects.ObjectTable.resolve at h
  simp only [show Krepi.Spec.Objects.Kind.process.pool? = some .process from rfl] at h
  by_cases h1 : s.kernel.table.numberNat .process = p.pool.toNat
  · cases h2 : s.kernel.table.slot? .process p.slot.toNat with
    | none => simp [h1, h2, Error.ofObject] at h; exact .inr h.symm
    | some y =>
      cases h3 : y.liveAt p.generation <;> simp [h1, h2, h3, Error.ofObject] at h
      exact .inr h.symm
  · simp [h1, Error.ofObject] at h; exact .inl h.symm

/-- **Proves `NeverExecutable`.** -/
theorem never_executable : NeverExecutable := by
  refine fun s h => ⟨fun x hx l hl => ?_, fun c a f k hp hs => not_executable ?_,
    fun p a n m armed hm => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := spaceAt_of_mem hx
    rcases leaf_held h hi hl with ⟨-, -, -, -, hk⟩ | ⟨-, -, hk⟩
    · exact not_executable hk
    · exact not_executable (.inl hk)
  · cases c with
    | take | reserve => cases hs
    | commit p a n =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨-, r, top, kernel, -, -, -, e⟩ := commit_ok h e
      cases e; exact .inl rfl
    | decommit p a n =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨-, r, l, -, -, -, -, -, e⟩ := decommit_ok h e
      cases e
    | mprotect p a n m =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨-, -, r, -, -, ⟨-, -, e⟩ | ⟨-, w, -, -, e⟩⟩ := mprotect_ok h e <;> cases e
    | release p a =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨-, r, -, ⟨-, -, e⟩ | ⟨w, -, -, e⟩⟩ := release_ok h e
      · split at e <;> cases e
      · cases e
    | revokeStep p =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨-, -, -, ⟨-, -, e⟩ | ⟨g, rest, -, -, e⟩⟩ := revokeStep_ok h e <;> cases e
    | acknowledge p =>
      obtain ⟨t, e⟩ := toOption_step hs
      obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
      exact (acknowledge_moved h hi hc e).1 _ _ _ rfl
  · have hx : protectionExecutes m = true := beq_iff_eq.2 hm
    cases e : s.mprotect p a n m armed with
    | ok g =>
      obtain ⟨-, -, i, -, r, -, c, -⟩ := mprotect_iff.1 e
      rw [checkExecute_ok.1 c] at hx; cases hx
    | error e' =>
      refine ⟨e', rfl, ?_⟩
      unfold State.mprotect at e
      simp only [bind_error] at e
      rcases e with e | ⟨_, -, e | ⟨_, -, e | ⟨i, -, e | ⟨r, -, e | ⟨_, c, -⟩⟩⟩⟩⟩
      · rcases checkRange_error e with rfl | rfl | rfl <;> simp
      · unfold checkProtection at e
        split at e <;> cases e; simp
      · rcases resolve_error e with rfl | rfl <;> simp
      · unfold Regions.checkRegion at e
        split at e
        · cases e; simp
        · split at e <;> cases e; simp
      · rw [checkExecute, hx] at e; cases e; simp
      · rw [checkExecute_ok.1 c] at hx; cases hx

/-! ## The frames of the pool -/

/-- The frame of a leaf of any slot is on the chain of the slot. -/
theorem leaf_frame (h : s.Holds) (hi : i < s.spaces.length) {l : Leaf}
    (hl : l ∈ (s.spaceAt i).leaves) : l.frame ∈ (s.pool.chainAt i).map (·.frame) := by
  rcases leaf_held h hi hl with ⟨-, -, hm, -⟩ | ⟨-, hm, -⟩ <;> exact List.mem_map_of_mem hm

/-- No step of another component changes the pool. -/
private theorem pool_of_other (h : s.OtherStep s') : s'.pool = s.pool := by
  obtain ⟨o, h⟩ := h
  cases o <;> simp only [State.other] at h <;> repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- What an acknowledgement of the zero plan of `f` changes. -/
private theorem returned_as (h : s.Holds) (e : s.resolve p = .ok i) {f : Nat} {k : FrameKind}
    {kernel : Kernel} {g : Space → Space} (hf : ⟨f, k⟩ ∈ s.pool.chainAt i)
    (hk : s.kernel.count p k.item 1 .credit false = .ok kernel)
    (hs : ((returned s i f kernel).changeSpace i g).Holds)
    (hg : (g (s.spaceAt i)).leaves = (s.spaceAt i).leaves) :
    returnedAs s ((returned s i f kernel).changeSpace i g) i f := by
  have o := only_returned h e hk f g
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h e
  have hx := spaceAt_self (s := returned s p.slot.toNat f kernel) hl g
  have hd := (fits_of_holds h hl ho).shape.chain
  have new : ∀ j < s.spaces.length, ∀ l ∈
      (((returned s p.slot.toNat f kernel).changeSpace p.slot.toNat g).spaceAt j).leaves,
      l.frame ≠ f := by
    rintro j hj l hm rfl
    exact ((frame_of_stack (holds_iff.mp hs).2.1).2 l.frame (.head _)).2 j
      (leaf_frame hs (o.spaces ▸ hj) hm)
  refine ⟨?_, ?_, rfl, chainAt_returned s p.slot.toNat f kernel, ⟨f, k⟩,
    (find_frame hd).2 ⟨hf, rfl⟩, fun j hj => ?_⟩
  · simp only [List.all_eq_true, bne_iff_ne]
    intro x hx' l hm
    rcases List.mem_append.1 hx' with hx' | hx'
    · obtain ⟨j, hj, rfl⟩ := spaceAt_of_mem hx'
      refine new j hj l ?_
      by_cases hji : j = p.slot.toNat
      · subst hji
        have : l ∈ (g (s.spaceAt p.slot.toNat)).leaves := hg.symm ▸ hm
        rw [hx]; exact this
      · rw [o.space j hji]; exact hm
    · obtain ⟨j, hj, rfl⟩ := spaceAt_of_mem hx'
      exact new j (o.spaces ▸ hj) l hm
  · exact (contentAt_returned s p.slot.toNat f f kernel).trans (ite_eq_left rfl)
  · obtain ⟨-, -, -, -, -, a, b, c, -, d, -⟩ := count_effect (holds_iff.mp h).1.kernel hk
    dsimp only
    by_cases hjk : j = k
    · subst hjk; exact ⟨a, b, (congrArg _ (ite_eq_left rfl)).trans d⟩
    · have := (c j.item (by cases j <;> cases k <;> simp_all [FrameKind.item])).1
      rw [ite_eq_right hjk]
      change ((recordIn kernel _).get _).limit = ((recordIn s.kernel _).get _).limit ∧
        ((recordIn kernel _).get _).control = ((recordIn s.kernel _).get _).control ∧
        ((recordIn kernel _).get _).ordinary.toNat + 0 =
          ((recordIn s.kernel _).get _).ordinary.toNat
      rw [this]
      exact ⟨rfl, rfl, rfl⟩

/-- **Proves `FramesReturnZeroed`.** -/
theorem frames_return_zeroed : FramesReturnZeroed := by
  refine ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun s h => ?_, fun s s' p v h hl' e => ?_,
    fun s s' c h hp hc => ?_, fun s s' _ => pool_of_other⟩
  · cases h; rfl
  · obtain ⟨ho, hl, f, rest, hf, rfl, rfl⟩ := take_ok h e
    obtain ⟨b, fr, -⟩ := holds_iff.mp h
    have hm : f ∈ s.pool.stack := hf ▸ .head _
    have hlt := ((frame_of_stack fr).2 f hm).1
    obtain ⟨h1, h2⟩ := takeState_slot h ho f rest
    refine ⟨f, by rw [hf]; rfl, ?_, fr.stack f hm, by rw [hf]; rfl, h2, ?_, by rw [h1]⟩
    · refine UInt64.toNat_ofNat_of_lt' ?_
      have := b.within
      simp only [Krepi.Spec.PageTables.PAGE_SIZE, Krepi.Spec.PageTables.MAX_BITS] at this
      change s.pool.base.toNat + 4096 * f < 2 ^ 64
      omega
    · rw [h1]
      have := hl'.2.2
      dsimp only
      omega
  · cases c with
    | take p =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, -, f, rest, hf, rfl, -⟩ := take_ok h e
      exact ⟨[f], hf.symm⟩
    | commit p a n =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, r, top, kernel, k, -, rfl, -⟩ := commit_ok h e
      show (s.pool.takeCommitted _ _).stack <:+ _
      rw [takeCommitted_eq k.free]
      exact List.drop_suffix ..
    | reserve p a n =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, -, rfl⟩ := reserve_ok h e; rfl
    | decommit p a n =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, r, l, -, -, -, -, rfl, -⟩ := decommit_ok h e; rfl
    | mprotect p a n m =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, -, r, -, -, ⟨-, rfl, -⟩ | ⟨-, w, -, rfl, -⟩⟩ := mprotect_ok h e <;> rfl
    | release p a =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, r, -, ⟨-, rfl, -⟩ | ⟨w, -, rfl, -⟩⟩ := release_ok h e <;> rfl
    | revokeStep p =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨-, -, -, ⟨-, rfl, -⟩ | ⟨g, rest, -, rfl, -⟩⟩ := revokeStep_ok h e <;> rfl
    | acknowledge p =>
      obtain ⟨v, e⟩ := map_fst_ok.1 hc
      obtain ⟨i, cu, hi, hcu⟩ := acknowledge_cursor e
      obtain ⟨-, g, -, hg⟩ := acknowledge_moved h hi hcu e
      have hs := acknowledge_holds h e
      obtain rfl := (resolve_ok h hi).1
      rcases hg with ⟨hz, rfl⟩ | ⟨f, k, kernel, hz, hf, hk, rfl, hg⟩
      · simp only [hz]; rfl
      · simp only [hz]
        exact returned_as h hi hf hk hs hg

end Krepi.Proofs.Vm.CallLemmas
