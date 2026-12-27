module

public import Krepi.Proofs.Vm.RangeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: what a change of the VM head keeps of the invariants of a slot

`SlotLemmas.Fits` is what the invariants say of the space and the chain of an occupied process slot.
Between two operations, and while an unmap is in flight, no frame is in transit; `Quiet` is then
what `Fits` says but for the cursor and the pages that a release has passed; of those pages it says
`Swept` while no release is in progress. For such a space this module proves:

- a new row, a row that changes and a row that goes keep `Quiet`;
- `Fits` holds with no cursor, with the cursor of the next page of a decommit, of an `mprotect` or
  of a step of a release, as `Space.next` finds it, and with that of a revocation;
- `Fits` holds at the end of a step of a release (`endRelease_fits`), whose row leaves the table
  when its pages are examined or its count is 0, and at the end of a revocation.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.FitsLemmas

open Krepi.Spec.Vm
open Krepi.Spec.PageTables (Kind PAGE_SIZE)
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.RangeLemmas

/-! ## A space without a frame in transit -/

/-- The space with `o` for the cursor of its VM head. -/
def withCursor (x : Space) (o : Option Cursor) : Space :=
  { x with head := { x.head with cursor := o } }

/-- No page of a region before its progress has a leaf. -/
def Swept (x : Space) : Prop :=
  ∀ r ∈ x.head.regions, ∀ l ∈ x.leaves, r.contains (addressOf l.page) = true →
    pageOf r.start + r.progress ≤ l.page

/-- What the invariants say of a slot without a frame in transit, but for its cursor and the pages
that a release has passed: a committed frame is mapped, and a count is that of the mapped pages. -/
structure Quiet (rows : Nat) (x : Space) (c : List Holding) : Prop where
  shape : Shape rows x c
  mapped : x.reset = false → ∀ f, ⟨f, .committed⟩ ∈ c → ∃ l ∈ x.leaves, l.frame = f
  counts : x.reset = false → ∀ r ∈ x.head.regions, r.count = x.mappedIn r

variable {rows : Nat} {x : Space} {c : List Holding} {r : Region}

/-- The cursor of a space, written again, changes nothing. -/
theorem withCursor_self {o : Option Cursor} (e : x.head.cursor = o) : withCursor x o = x := by
  subst e; rfl

/-- The space of a slot that fits, with no frame in transit, is quiet. -/
theorem quiet_of_fits (h : Fits rows x c) (e : transit x c = []) : Quiet rows x c where
  shape := h.shape
  mapped := fun hx f hf => by
    rcases h.mapped hx f hf with h | h
    · exact h
    · rw [e] at h; exact absurd h List.not_mem_nil
  counts := fun hx r hr => by
    have := h.counts hx r hr
    simpa only [transitOf, e, List.length_nil, ite_self, Nat.add_zero] using this

/-- While no release is in progress, no page before the progress of its region has a leaf. -/
theorem swept_of_fits (h : Fits rows x c) (hx : x.reset = false)
    (e : ∀ w z, x.head.cursor ≠ some (.release w z)) : Swept x := by
  intro r hr l hl hc
  have := h.swept hx r hr l hl hc
  unfold Regions.sweptTo at this
  split at this
  · next he => exact absurd he (e _ _)
  all_goals exact this

/-- The part of the invariants that does not read the cursor, for another VM head with the same
slots whose rows hold the leaves that a row held. -/
theorem shape_head (h : Shape rows x c) {t : Regions} (es : t.slots = x.head.slots)
    (hn : t.regions.length ≤ rows) (ht : Rows t.regions)
    (hc : ∀ l ∈ x.leaves, ∀ r ∈ x.head.regions, r.contains (addressOf l.page) = true →
      ∃ g ∈ t.regions, g.contains (addressOf l.page) = true) :
    Shape rows { x with head := t } c where
  length := hn
  rows := ht
  chain := h.chain
  pages := h.pages
  frames := h.frames
  held := fun l hl => by
    rcases h.held l hl with ⟨h1, h2, h3, ⟨r, hr, hc'⟩, h4⟩ | h'
    · exact .inl ⟨h1, h2, h3, hc l hl r hr hc', h4⟩
    · exact .inr h'
  unmapped := h.unmapped
  root := h.root
  counted := fun e => by
    have k := h.counted e
    refine ⟨es ▸ k.nodup, es ▸ k.small, es ▸ k.mapped, ?_, k.bound⟩
    show (if t.slots.isEmpty then 0 else t.slots.length + 1) + 1 ≤ x.tables
    rw [es]
    exact k.used

/-- A quiet space fits with a cursor that is settled and has no frame in transit, when no page that
a release has passed, as the cursor gives it, is mapped. -/
theorem fits_withCursor {o : Option Cursor} (q : Quiet rows x c)
    (ht : transit (withCursor x o) c = [])
    (sw : x.reset = false → ∀ r ∈ x.head.regions, ∀ l ∈ x.leaves,
      r.contains (addressOf l.page) = true → (withCursor x o).head.sweptTo r ≤ l.page)
    (st : Settled (withCursor x o) c) : Fits rows (withCursor x o) c where
  shape := shape_head q.shape rfl q.shape.length q.shape.rows fun _ _ r hr hc => ⟨r, hr, hc⟩
  mapped := fun e f hf => .inl (q.mapped e f hf)
  counts := fun e r hr => by
    show r.count = x.mappedIn r + _
    simpa only [transitOf, ht, List.length_nil, ite_self, Nat.add_zero] using q.counts e r hr
  swept := sw
  settled := st

/-- A quiet and swept space fits without a cursor. -/
theorem fits_idle (q : Quiet rows x c) (sw : x.reset = false → Swept x) :
    Fits rows (withCursor x none) c :=
  fits_withCursor q rfl (fun e r hr l hl hc => sw e r hr l hl hc) trivial

/-- A quiet and swept space that has no cursor fits. -/
theorem fits_of_quiet (q : Quiet rows x c) (e : x.head.cursor = none)
    (sw : x.reset = false → Swept x) : Fits rows x c := by
  have := fits_idle q sw
  rwa [withCursor_self e] at this

/-! ## The rows of a quiet space -/

/-- Regions of one start and as many pages hold the same addresses. -/
theorem contains_congr {a b : Region} (hs : a.start = b.start) (hp : a.pages = b.pages) (v : Nat) :
    a.contains v = b.contains v := by
  unfold Region.contains Region.stop
  rw [hs, hp]

/-- Regions of one start and as many pages have the same mapped pages. -/
theorem mappedIn_congr (x : Space) {a b : Region} (hs : a.start = b.start)
    (hp : a.pages = b.pages) : x.mappedIn a = x.mappedIn b := by
  simp only [Space.mappedIn, contains_congr hs hp]

/-- A region has no mapped page exactly when no leaf lies in it. -/
theorem mappedIn_eq_zero :
    x.mappedIn r = 0 ↔ ∀ l ∈ x.leaves, r.contains (addressOf l.page) = false := by
  simp only [Space.mappedIn, List.countP_eq_zero, Bool.not_eq_true]

/-- The members of the rows after a removal. -/
theorem mem_remove {h : Regions} {v : Nat} {g : Region} :
    g ∈ (h.remove v).regions ↔ g ∈ h.regions ∧ g.start ≠ v := by
  simp only [Regions.remove, List.mem_filter, bne_iff_ne]

/-- The members of the rows after a change of one. -/
theorem mem_change {h : Regions} {v : Nat} {f : Region → Region} {g : Region} :
    g ∈ (h.change v f).regions ↔ ∃ r ∈ h.regions, (if r.start = v then f r else r) = g := by
  simp only [Regions.change, List.mem_map]

/-- No leaf lies in a region of the window that is apart from every row. -/
theorem no_leaf_apart (h : Shape rows x c) (hs : VM_START ≤ r.start)
    (ha : ∀ q ∈ x.head.regions, q.stop ≤ r.start ∨ r.stop ≤ q.start) :
    ∀ l ∈ x.leaves, r.contains (addressOf l.page) = false := by
  intro l hl
  rw [Bool.eq_false_iff]
  intro hc
  have h1 := (contains_iff r _).1 hc
  rcases h.held l hl with ⟨-, -, -, ⟨g, hg, hgc⟩, -⟩ | ⟨hlt, -, -⟩
  · have h2 := (contains_iff g _).1 hgc
    have h3 := ha g hg
    simp only [Region.stop, PAGE_SIZE] at h3
    omega
  · omega

/-- The part of the invariants that does not read the cursor, after a change of a row that keeps its
start and its pages. -/
theorem shape_change (h : Shape rows x c) {v : Nat} {f : Region → Region}
    (hf : ∀ r ∈ x.head.regions, r.start = v → (f r).start = r.start ∧ (f r).pages = r.pages ∧
      (f r).count ≤ r.pages ∧ (f r).progress ≤ r.pages) :
    Shape rows { x with head := x.head.change v f } c := by
  refine shape_head h rfl ?_ (rows_change h.rows hf) fun l _ r hr hc => ?_
  · simpa only [Regions.change, List.length_map] using h.length
  · refine ⟨_, mem_change.2 ⟨r, hr, rfl⟩, ?_⟩
    split
    · next e => rw [contains_congr (hf r hr e).1 (hf r hr e).2.1]; exact hc
    · exact hc

/-- A quiet space stays quiet after a change of a row that keeps its start, its pages and its
count. -/
theorem quiet_change (q : Quiet rows x c) {v : Nat} {f : Region → Region}
    (hf : ∀ r ∈ x.head.regions, r.start = v → (f r).start = r.start ∧ (f r).pages = r.pages ∧
      (f r).count = r.count ∧ (f r).progress ≤ r.pages) :
    Quiet rows { x with head := x.head.change v f } c where
  shape := shape_change q.shape fun r hr e => by
    obtain ⟨h1, h2, h3, h4⟩ := hf r hr e
    exact ⟨h1, h2, h3 ▸ (q.shape.rows.shape r hr).2.2.2.1, h4⟩
  mapped := q.mapped
  counts := fun e r' hr' => by
    obtain ⟨r, hr, rfl⟩ := mem_change.1 hr'
    have := q.counts e r hr
    split
    · next ev =>
      obtain ⟨h1, h2, h3, -⟩ := hf r hr ev
      rw [h3, this]
      exact (mappedIn_congr x h1 h2).symm
    · exact this

/-- A quiet space stays quiet with a new row apart from the others, whose count is 0. -/
theorem quiet_insert (q : Quiet rows x c) (hn : x.head.regions.length < rows)
    (hr : r.start % PAGE_SIZE = 0 ∧ 1 ≤ r.pages ∧ VM_START ≤ r.start ∧
      r.start + 4096 * r.pages ≤ VM_END ∧ r.count = 0 ∧ r.progress ≤ r.pages)
    (ha : ∀ q ∈ x.head.regions, q.stop ≤ r.start ∨ r.stop ≤ q.start) :
    Quiet rows { x with head := x.head.insert r } c where
  shape := by
    refine shape_head q.shape rfl (length_insertRegion r _ ▸ hn)
      (rows_insert q.shape.rows ⟨hr.1, hr.2.1, ?_, by omega, hr.2.2.2.2.2⟩ ha)
      fun l _ g hg hc => ⟨g, mem_insertRegion.2 (.inr hg), hc⟩
    simp only [Window.holds, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr.2.2.1, hr.2.2.2.1⟩
  mapped := q.mapped
  counts := fun e g hg => by
    rcases mem_insertRegion.1 hg with rfl | hg
    · rw [hr.2.2.2.2.1]
      exact (mappedIn_eq_zero.2 (no_leaf_apart q.shape hr.2.2.1 ha)).symm
    · exact q.counts e g hg

/-- A quiet space stays quiet without a row in which no leaf lies. -/
theorem quiet_remove (q : Quiet rows x c) (hr : r ∈ x.head.regions)
    (hl : ∀ l ∈ x.leaves, r.contains (addressOf l.page) = false) :
    Quiet rows { x with head := x.head.remove r.start } c where
  shape := by
    refine shape_head q.shape rfl (Nat.le_trans (List.length_filter_le _ _) q.shape.length)
      (rows_remove q.shape.rows r.start) fun l hm g hg hc =>
        ⟨g, mem_remove.2 ⟨hg, fun e => ?_⟩, hc⟩
    rw [eq_of_start q.shape.rows hg hr e, hl l hm] at hc
    exact absurd hc Bool.false_ne_true
  mapped := q.mapped
  counts := fun e g hg => q.counts e g (mem_remove.1 hg).1

/-! ## The end of a step of a release -/

/-- The space at the end of a step of the release of the region `r` (`State.endRelease`): without
the row when its pages are all examined or its count is 0, and in any case without a cursor. -/
def ended (r : Region) (x : Space) : Space :=
  if r.pages ≤ r.progress ∨ r.count = 0 then
    withCursor { x with head := x.head.remove r.start } none
  else withCursor x none

/-- **The end of a step of a release keeps what the invariants say of the slot.** The row that
leaves the table has no mapped page: its progress has passed them all, or its count is 0. -/
theorem endRelease_fits (q : Quiet rows x c) (hx : x.reset = false) (hr : r ∈ x.head.regions)
    (sw : Swept x) : Fits rows (ended r x) c := by
  unfold ended
  split
  · next h =>
    have none : ∀ l ∈ x.leaves, r.contains (addressOf l.page) = false := by
      rcases h with h | h
      · intro l hl
        rw [Bool.eq_false_iff]
        intro hc
        have h1 := sw r hr l hl hc
        have h2 := (contains_page (q.shape.rows.shape r hr).1 _).1 hc
        omega
      · exact mappedIn_eq_zero.1 ((q.counts hx r hr).symm.trans h)
    exact fits_idle (quiet_remove q hr none) fun _ g hg => sw g (mem_remove.1 hg).1
  · exact fits_idle q fun _ => sw

/-- The end of a step of a release clears the cursor and otherwise changes the rows alone: the row
of the region leaves when its pages are all examined or its count is 0. -/
theorem ended_eq (r : Region) (x : Space) : (ended r x).head.cursor = none ∧
    (ended r x).head.slots = x.head.slots ∧ (ended r x).leaves = x.leaves ∧
    (ended r x).tables = x.tables ∧ (ended r x).reset = x.reset ∧
    (ended r x).untaken = x.untaken ∧ (ended r x).outside = x.outside ∧
    (ended r x).head.regions = if r.pages ≤ r.progress ∨ r.count = 0 then
      x.head.regions.filter (·.start != r.start) else x.head.regions := by
  unfold ended
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The next page of an operation -/

/-- A quiet and swept space fits with the cursor of the next page of a decommit in a live region,
whose later pages are committed. -/
theorem next_decommit_fits (q : Quiet rows x c) (hx : x.reset = false) (sw : Swept x)
    (hr : r ∈ x.head.regions) (hl : r.phase = .live) {page stop : Nat}
    (hp : pageOf r.start ≤ page) (hs : stop ≤ pageOf r.start + r.pages)
    (hc : ∀ p, page ≤ p → p < stop → ∃ l, x.leafAt p = some l) {w : Work}
    (e : x.next (fun _ => true) r.start page stop = some w) :
    Fits rows (withCursor x (some (.decommit w false))) c := by
  obtain ⟨m, rfl, h1, h2, h3, -, -⟩ := next_eq_some e
  refine fits_withCursor q rfl (fun _ => sw) ?_
  exact ⟨hx, ⟨r, hr, rfl, hl, Nat.le_trans hp h1, h2, hs⟩, ⟨m, h3, rfl⟩,
    fun p hp' => hc p (Nat.le_trans h1 (Nat.le_of_lt hp'))⟩

/-- The page of a leaf in a region of the window has its 2 MiB slot recorded. -/
theorem slot_of_leaf (h : Shape rows x c) (hx : x.reset = false) (hr : r ∈ x.head.regions)
    {l : Leaf} (hl : l ∈ x.leaves) (hc : r.contains (addressOf l.page) = true) :
    slotOf l.page ∈ x.head.slots := by
  have h1 := window_of_rows h.rows hr
  have h2 := (contains_iff r _).1 hc
  exact (h.counted hx).mapped l hl (by omega) (by omega)

/-- A quiet and swept space fits with the cursor of the next page of an `mprotect` in a live region,
whose later pages are committed. -/
theorem next_mprotect_fits (q : Quiet rows x c) (hx : x.reset = false) (sw : Swept x)
    (hr : r ∈ x.head.regions) (hl : r.phase = .live) {kind : Kind}
    (hk : kind = .userReadWrite ∨ kind = .userReadOnly) {page stop : Nat}
    (hp : pageOf r.start ≤ page) (hs : stop ≤ pageOf r.start + r.pages)
    (hc : ∀ p, page ≤ p → p < stop → ∃ l, x.leafAt p = some l) {w : Work}
    (e : x.next (·.kind != kind) r.start page stop = some w) :
    Fits rows (withCursor x (some (.mprotect w kind false))) c := by
  obtain ⟨m, rfl, h1, h2, h3, h4, -⟩ := next_eq_some e
  have hm := ((leafAt_eq_some q.shape.pages).1 h3).1
  refine fits_withCursor q rfl (fun _ => sw) ?_
  refine ⟨hx, ⟨r, hr, rfl, hl, Nat.le_trans hp h1, h2, hs⟩, ⟨m, h3, rfl⟩,
    fun p hp' => hc p (Nat.le_trans h1 (Nat.le_of_lt hp')), ?_, hk, fun _ l hl' => ?_⟩
  · exact slot_of_leaf q.shape hx hr hm
      ((contains_page (q.shape.rows.shape r hr).1 _).2 ⟨by omega, by omega⟩)
  · rw [show x.leafAt m.page = some l from hl'] at h3
    exact Option.some.inj h3 ▸ bne_iff_ne.1 h4

/-- What is left mapped of the regions while a step of the release of the region that starts at `v`
goes on from `page`: of that region the pages from there on, and of the others those after their
progress. -/
def SweptFrom (x : Space) (v page : Nat) : Prop :=
  ∀ g ∈ x.head.regions, ∀ l ∈ x.leaves, g.contains (addressOf l.page) = true →
    (if v = g.start then page else pageOf g.start + g.progress) ≤ l.page

/-- A quiet space fits with the cursor of the next page of a step of a release, when it is swept up
to the page from which the step goes on (`SweptFrom`). -/
theorem next_release_fits (q : Quiet rows x c) (hx : x.reset = false) (hr : r ∈ x.head.regions)
    (hp : r.isPending = true) {page : Nat} (sw : SweptFrom x r.start page)
    (h : pageOf r.start ≤ page) {w : Work}
    (e : x.next (fun _ => true) r.start page (pageOf r.start + r.progress) = some w) :
    Fits rows (withCursor x (some (.release w false))) c := by
  obtain ⟨m, rfl, h1, h2, h3, -, h5⟩ := next_eq_some e
  refine fits_withCursor q rfl (fun _ g hg l hl hc => ?_) ?_
  · have := sw g hg l hl hc
    show (if r.start = g.start then m.page else pageOf g.start + g.progress) ≤ l.page
    split
    · next hs =>
      rw [ite_eq_left hs] at this
      refine Nat.le_of_not_lt fun hlt => ?_
      have := h5 l.page this hlt l ((leafAt_eq_some q.shape.pages).2 ⟨hl, rfl⟩)
      simp at this
    · next hs => rwa [ite_eq_right hs] at this
  · exact ⟨hx, ⟨r, hr, rfl, ⟨hp, rfl⟩, Nat.le_trans h h1, h2,
      Nat.add_le_add_left (q.shape.rows.shape r hr).2.2.2.2 _⟩, ⟨m, h3, rfl⟩⟩

/-- When a step of a release finds no next page, no page before the progress has a leaf. -/
theorem swept_of_next (q : Quiet rows x c) (hr : r ∈ x.head.regions) {page : Nat}
    (sw : SweptFrom x r.start page)
    (e : x.next (fun _ => true) r.start page (pageOf r.start + r.progress) = none) : Swept x := by
  intro g hg l hl hc
  have := sw g hg l hl hc
  split at this
  · next hs =>
    obtain rfl := eq_of_start q.shape.rows hr hg hs
    refine Nat.le_of_not_lt fun hlt => ?_
    have := next_eq_none.1 e l.page this hlt l ((leafAt_eq_some q.shape.pages).2 ⟨hl, rfl⟩)
    simp at this
  · exact this

/-! ## The revocation -/

/-- After the reset of its tables a slot fits with the cursor of the frame at the head of its
chain. -/
theorem fits_revoke (q : Quiet rows x c) (hx : x.reset = true) {g : Holding} {rest : List Holding}
    (hc : c = g :: rest) {left : Nat} (h1 : 1 ≤ left) (h2 : left ≤ RELEASE_BATCH) :
    Fits rows (withCursor x (some (.revoke g.frame left))) c :=
  fits_withCursor q rfl (fun e => by rw [hx] at e; cases e)
    ⟨hx, ⟨g, rest, hc, rfl⟩, h1, h2⟩

/-- After the reset of its tables a slot with an empty chain fits with a new VM head. -/
theorem fits_revoked (h : Shape rows x []) (hx : x.reset = true) :
    Fits rows { x with head := .new } [] := by
  have hl := h.unmapped hx
  have no {P : Prop} (e : x.reset = false) : P := by rw [hx] at e; cases e
  exact
    { shape :=
        { length := Nat.zero_le _
          rows := ⟨fun _ hr => absurd hr List.not_mem_nil, .nil⟩
          chain := h.chain
          pages := h.pages
          frames := h.frames
          held := fun l hm => by rw [show _ = _ from hl] at hm; exact absurd hm List.not_mem_nil
          unmapped := h.unmapped
          root := h.root
          counted := no }
      mapped := no
      counts := no
      swept := no
      settled := trivial }

end Krepi.Proofs.Vm.FitsLemmas
