module

public import Krepi.Proofs.Vm.ReturnLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the acknowledgement of the plan in flight

For a state on which the invariants hold, a reference that resolves and each cursor, one equation
gives what `acknowledge` returns, with the explicit state and the next step:

- `acknowledge_commit_next` and `acknowledge_commit_last`, for the map of a page of a commit;
- `acknowledge_decommit_unmap`, `acknowledge_mprotect_unmap` and `acknowledge_release_unmap`, for an
  unmap, which need no invariant;
- `acknowledge_mprotect_map`, for the second plan of a page of an `mprotect`;
- `acknowledge_decommit_zero`, `acknowledge_release_zero` and `acknowledge_revoke`, for a zero plan,
  whose frame returns with a credit of its item.

So `acknowledge` refuses only a slot without a plan in flight (`acknowledge_total`), and it keeps
the invariants (`acknowledge_holds`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.AcknowledgeLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (Kernel ObjectRef)
open Krepi.Spec.PageTables (Kind)
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas
open Krepi.Proofs.Vm.ReturnLemmas Krepi.Proofs.Vm.SlotLemmas

variable {s s' : State} {p : ObjectRef} {i : Nat} {rows : Nat} {x : Space} {c : List Holding}
  {w : Work} {r : Region} {l : Leaf}

/-! ## The leaves after a map and an unmap -/

/-- The leaf of a page after the map of `l`. -/
theorem leafAt_map (x : Space) (l : Leaf) (q : Nat) :
    (x.map l).leafAt q = if l.page = q then some l else x.leafAt q := by
  simp only [Space.leafAt, Space.map, List.find?_cons]
  by_cases h : l.page = q
  · simp [h]
  · rw [show (l.page == q) = false by simpa using h, ite_eq_right h]

/-- The leaf of a page after the unmap of `q`. -/
theorem leafAt_unmap (x : Space) (q u : Nat) :
    (x.unmap q).leafAt u = if u = q then none else x.leafAt u := by
  simp only [Space.leafAt, Space.unmap, List.find?_filter]
  split
  · next h => subst h; simp
  · next h =>
    congr 1
    funext a
    by_cases ha : a.page = u <;> simp [ha, h]

/-- The next page of an operation depends on the leaves of the pages of its range alone. -/
theorem next_congr {y : Space} {q : Leaf → Bool} {region page stop : Nat}
    (h : ∀ u, page ≤ u → u < stop → x.leafAt u = y.leafAt u) :
    x.next q region page stop = y.next q region page stop := by
  have aux {g g' : Nat → Option Work} : ∀ t : List Nat, (∀ u ∈ t, g u = g' u) →
      t.findSome? g = t.findSome? g' := by
    intro t
    induction t with
    | nil => intro; rfl
    | cons a t ih =>
      intro ht
      rw [List.findSome?_cons, List.findSome?_cons, ht a List.mem_cons_self,
        ih fun u hu => ht u (List.mem_cons_of_mem _ hu)]
  refine aux _ fun u hu => ?_
  have := List.mem_range'_1.mp hu
  rw [h u this.1 (by omega)]

/-- The frames in transit of a region, for the space with a cursor of the region that starts
at `v`. -/
theorem transitOf_withCursor {cu : Cursor} {v : Nat} (e : cu.region = some v) (r : Region) :
    transitOf (withCursor x (some cu)) c r =
      if v = r.start then (cu.inTransit c).length else 0 := by
  change (if cu.region = some r.start then _ else _) = _
  rw [e]
  simp only [Option.some.injEq]
  rfl

/-! ## A page mapped to a frame in transit -/

/-- **The space with a page mapped** to the first frame in transit of the live region `r` that holds
the page: its shape, the swept pages, and the committed frames and the counts with the frames in
transit that are left. -/
theorem fits_map (h : Fits rows x c) (hr : x.reset = false) (hm : r ∈ x.head.regions)
    (live : r.phase = .live) (h1 : pageOf r.start ≤ l.page)
    (h2 : l.page < pageOf r.start + r.pages) (hp : x.leafAt l.page = none)
    (hs : slotOf l.page ∈ x.head.slots) (hk : l.kind = .userReadWrite ∨ l.kind = .userReadOnly)
    (hv : x.head.cursor.bind (·.region) = some r.start) {rest : List Nat}
    (ht : transit x c = l.frame :: rest) (taken : Taken x c l.frame)
    (rel : ∀ w z, x.head.cursor ≠ some (.release w z)) :
    Shape rows (x.map l) c ∧ Swept (x.map l) ∧
      (∀ f, ⟨f, .committed⟩ ∈ c → (∃ m ∈ (x.map l).leaves, m.frame = f) ∨ f ∈ rest) ∧
      ∀ q ∈ x.head.regions, q.count = (x.map l).mappedIn q +
        if r.start = q.start then rest.length else 0 := by
  have hin : r.contains (addressOf l.page) = true :=
    (contains_page (h.shape.rows.shape r hm).1 _).mpr ⟨h1, h2⟩
  refine ⟨⟨h.shape.length, h.shape.rows, h.shape.chain, ?_, ?_, ?_, ?_, h.shape.root, ?_⟩,
    ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hn => ?_, h.shape.pages⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hn
    exact leafAt_eq_none.mp hp m hm e
  · refine List.nodup_cons.mpr ⟨fun hn => ?_, h.shape.frames⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hn
    exact taken.2 m hm e
  · intro m hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have a := window_of_rows h.shape.rows hm
      have b := (contains_iff r _).mp hin
      exact .inl ⟨by omega, by omega, taken.1, ⟨r, hm, hin⟩, hk⟩
    · exact h.shape.held m hmem
  · exact fun e => absurd (hr.symm.trans e) (by simp)
  · intro e
    have k := h.shape.counted hr
    refine ⟨k.nodup, k.small, fun m hmem => ?_, k.used, k.bound⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact fun _ _ => hs
    · exact k.mapped m hmem
  · intro q hq m hmem hc
    rcases List.mem_cons.mp hmem with rfl | hmem
    · obtain rfl := eq_of_contains h.shape.rows hq hm hc hin
      simpa [Region.progress, live] using h1
    · exact swept_of_fits h hr rel q hq m hmem hc
  · intro f hf
    rcases h.mapped hr f hf with ⟨m, hmem, e⟩ | hf
    · exact .inl ⟨m, List.mem_cons_of_mem _ hmem, e⟩
    · rw [ht] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inl ⟨l, List.mem_cons_self, rfl⟩
      · exact .inr hf
  · intro q hq
    have old := h.counts hr q hq
    have new : (x.map l).mappedIn q =
      x.mappedIn q + if q.contains (addressOf l.page) = true then 1 else 0 := List.countP_cons
    simp only [transitOf, hv, Option.some.injEq, ht, List.length_cons] at old
    by_cases e : r.start = q.start
    · obtain rfl := eq_of_start h.shape.rows hm hq e
      simp only [ite_true] at old ⊢
      rw [new, ite_eq_left hin]
      omega
    · have : q.contains (addressOf l.page) ≠ true := fun hc =>
        e (congrArg _ (eq_of_contains h.shape.rows hm hq hin hc))
      simp only [e, ite_false] at old ⊢
      rw [new, ite_eq_right this]
      omega

/-- The space with a page mapped to the one frame in transit. -/
theorem quiet_map (h : Fits rows x c) (hr : x.reset = false) (hm : r ∈ x.head.regions)
    (live : r.phase = .live) (h1 : pageOf r.start ≤ l.page)
    (h2 : l.page < pageOf r.start + r.pages) (hp : x.leafAt l.page = none)
    (hs : slotOf l.page ∈ x.head.slots) (hk : l.kind = .userReadWrite ∨ l.kind = .userReadOnly)
    (hv : x.head.cursor.bind (·.region) = some r.start) (ht : transit x c = [l.frame])
    (taken : Taken x c l.frame) (rel : ∀ w z, x.head.cursor ≠ some (.release w z)) :
    Quiet rows (x.map l) c ∧ Swept (x.map l) := by
  obtain ⟨shape, sw, hf, hc⟩ := fits_map h hr hm live h1 h2 hp hs hk hv ht taken rel
  exact ⟨⟨shape, fun _ f hm => (hf f hm).resolve_right List.not_mem_nil,
    fun _ q hq => by simpa using hc q hq⟩, sw⟩

/-- The frames in transit of a commit are different. -/
theorem framesFrom_nodup {f n : Nat} {k : FrameKind} (hc : (c.map (·.frame)).Nodup)
    (hf : ⟨f, k⟩ ∈ c) : (framesFrom c f n).Nodup := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hf
  rw [framesFrom_eq hc]
  refine List.Nodup.sublist (List.take_sublist _ _) ?_
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hc
  refine List.nodup_cons.mpr ⟨fun hn => ?_, List.pairwise_reverse.mpr ?_⟩
  · exact hc.2.2 f (List.mem_reverse.mp hn) f List.mem_cons_self rfl
  · exact hc.1.imp Ne.symm

/-- The space after the map of a page of a commit that is not its last: the chain links the frame of
the next page just before that of the page. -/
theorem fits_commit_next (h : Fits rows x c) (hc : x.head.cursor = some (.commit w))
    (hlt : w.page + 1 < w.stop) : ∃ g, before w.frame c = some g ∧
      transit x c = w.frame :: framesFrom c g (w.stop - (w.page + 1)) ∧
      Fits rows (withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩)
        (some (.commit { w with page := w.page + 1, frame := g }))) c := by
  have hs := h.settled
  simp only [Settled, hc] at hs
  obtain ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, hpages, hlen, htaken⟩ := hs
  obtain ⟨n, hn⟩ : ∃ n, w.stop - w.page = n + 2 := ⟨w.stop - w.page - 2, by omega⟩
  have hn' : w.stop - (w.page + 1) = n + 1 := by omega
  have et : transit x c = framesFrom c w.frame (n + 2) := by
    simp [transit, hc, Cursor.inTransit, hn]
  obtain ⟨g, hg, hf⟩ := framesFrom_succ (c := c) (f := w.frame) (n := n) (by rw [← et]; omega)
  rw [hf] at et
  have tw : Taken x c w.frame := htaken _ (by rw [et]; exact List.mem_cons_self)
  have nd := framesFrom_nodup (n := n + 2) h.shape.chain tw.1
  rw [hf, List.nodup_cons] at nd
  have hlast := hpages w.page (Nat.le_refl _) h2
  obtain ⟨shape, sw, mapped, counts⟩ := fits_map (l := ⟨w.page, w.frame, .userReadWrite⟩) h hr hm
    live h1 (by simpa using Nat.lt_of_lt_of_le h2 h3) hlast.1 hlast.2 (.inl rfl)
    (by simp [hc, Cursor.region, e]) et tw (by simp [hc])
  have new : transit (withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩)
      (some (.commit { w with page := w.page + 1, frame := g }))) c = framesFrom c g (n + 1) := by
    simp [transit, withCursor, Cursor.inTransit, hn']
  refine ⟨g, hg, by rw [et, hn'], shape_withCursor shape _, fun _ f hf => ?_, fun _ q hq => ?_,
    fun _ => sw, ?_⟩
  · rw [new]; exact mapped f hf
  · have := counts q hq
    rw [e, ← hn'] at this
    rw [transitOf_withCursor (v := w.region) rfl]
    exact this
  · simp only [Settled, withCursor]
    refine ⟨hr, ⟨r, hm, e, live, Nat.le_succ_of_le h1, hlt, h3⟩, fun u hu hu' => ?_, ?_, ?_⟩
    · have := hpages u (by omega) hu'
      exact ⟨(leafAt_map ..).trans ((ite_eq_right (by simp; omega)).trans this.1), this.2⟩
    · rw [et, List.length_cons] at hlen
      exact (congrArg (w.page + 1 + ·) (congrArg List.length new)).trans (by omega)
    · intro f hf
      have hf : f ∈ framesFrom c g (n + 1) := new ▸ hf
      have old := htaken f (by rw [et]; exact List.mem_cons_of_mem _ hf)
      refine ⟨old.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact fun e => nd.1 (by rw [show w.frame = f from e]; exact hf)
      · exact old.2 m hm

/-- The space after the map of the last page of a commit. -/
theorem fits_commit_last (h : Fits rows x c) (hc : x.head.cursor = some (.commit w))
    (hle : w.stop ≤ w.page + 1) :
    Fits rows (withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩) none) c := by
  have hs := h.settled
  simp only [Settled, hc] at hs
  obtain ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, hpages, hlen, htaken⟩ := hs
  have et : transit x c = [w.frame] := by
    simp [transit, hc, Cursor.inTransit, show w.stop - w.page = 0 + 1 by omega, framesFrom,
      Option.elim]
    split <;> rfl
  have hlast := hpages w.page (Nat.le_refl _) h2
  obtain ⟨q, sw⟩ := quiet_map (l := ⟨w.page, w.frame, .userReadWrite⟩) h hr hm live h1
    (by simpa using Nat.lt_of_lt_of_le h2 h3) hlast.1 hlast.2 (.inl rfl)
    (by simp [hc, Cursor.region, e]) et (htaken _ (by simp [et])) (by simp [hc])
  exact fits_idle q fun _ => sw

/-- The space after the map of a page of an `mprotect`: the cursor of the next page or none. -/
theorem fits_mprotect_map {k : Kind} (h : Fits rows x c)
    (hc : x.head.cursor = some (.mprotect w k true)) :
    Fits rows (withCursor (x.map ⟨w.page, w.frame, k⟩)
      ((x.next (·.kind != k) w.region (w.page + 1) w.stop).map (.mprotect · k false))) c := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, ite_true] at hs
  obtain ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, ⟨hp, tw⟩, later, slot, hk, -⟩ := hs
  obtain ⟨q, sw⟩ := quiet_map (l := ⟨w.page, w.frame, k⟩) h hr hm live h1
    (by simpa using Nat.lt_of_lt_of_le h2 h3) hp slot hk (by simp [hc, Cursor.region, e])
    (by simp [transit, hc, Cursor.inTransit]) tw (by simp [hc])
  have at_ (u : Nat) (hu : w.page + 1 ≤ u) : (x.map ⟨w.page, w.frame, k⟩).leafAt u = x.leafAt u :=
    (leafAt_map ..).trans (ite_eq_right (by simp; omega))
  rw [← next_congr (x := x.map ⟨w.page, w.frame, k⟩) fun u hu _ => at_ u hu]
  cases hn : (x.map ⟨w.page, w.frame, k⟩).next (·.kind != k) w.region (w.page + 1) w.stop with
  | none => exact fits_idle q fun _ => sw
  | some w' =>
    exact next_mprotect_fits q hr sw hm live hk (Nat.le_succ_of_le h1) h3
      (fun u hu hu' => (later u hu hu').imp fun _ hl => (at_ u hu).trans hl) (e ▸ hn)

/-! ## A page unmapped -/

/-- **The space with the page in flight unmapped**, and its frame in transit: what is left to say of
it is that the cursor `cu` is settled. -/
theorem fits_unmap (h : Fits rows x c) (hr : x.reset = false) (hm : r ∈ x.head.regions)
    (e : r.start = w.region) (h1 : pageOf r.start ≤ w.page)
    (h2 : w.page < pageOf r.start + r.pages) (hl : x.leafAt w.page = some l)
    (hf : l.frame = w.frame) (ht : transit x c = []) {cu : Cursor}
    (hcu : cu.inTransit c = [w.frame]) (hcv : cu.region = some w.region)
    (sw : ∀ q ∈ x.head.regions,
      (withCursor x (some cu)).head.sweptTo q = x.head.sweptTo q)
    (settled : (x.unmap w.page).leafAt w.page = none ∧ Taken (x.unmap w.page) c w.frame →
      Settled (withCursor (x.unmap w.page) (some cu)) c) :
    Fits rows (withCursor (x.unmap w.page) (some cu)) c := by
  have hin : r.contains (addressOf w.page) = true :=
    (contains_page (h.shape.rows.shape r hm).1 _).mpr ⟨h1, h2⟩
  obtain ⟨hl, hlp⟩ := (leafAt_eq_some h.shape.pages).mp hl
  have mem {m : Leaf} (hm : m ∈ (x.unmap w.page).leaves) : m ∈ x.leaves ∧ m.page ≠ w.page := by
    simpa [Space.unmap] using hm
  have new : transit (withCursor (x.unmap w.page) (some cu)) c = [w.frame] := hcu
  obtain ⟨a, b, hab⟩ := List.append_of_mem hl
  have pages := h.shape.pages
  have frames := h.shape.frames
  rw [hab] at pages frames
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at pages frames
  have rest : (x.unmap w.page).leaves = a ++ b := by
    simp only [Space.unmap, hab, List.filter_append]
    rw [List.filter_cons_of_neg (by simp [hlp]), List.filter_eq_self.mpr, List.filter_eq_self.mpr]
    · intro m hm
      simpa [← hlp] using fun e => pages.2.1.1 ⟨m, hm, e⟩
    · intro m hm
      simpa [← hlp] using pages.2.2 m hm _ (.inl rfl)
  have others : ∀ m ∈ (x.unmap w.page).leaves, m.frame ≠ w.frame := by
    intro m hm
    rw [rest] at hm
    rw [← hf]
    rcases List.mem_append.mp hm with hm | hm
    · exact frames.2.2 m hm _ (.inl rfl)
    · exact fun e => frames.2.1.1 ⟨m, hm, e⟩
  have k := h.shape.counted hr
  have shape : Shape rows (x.unmap w.page) c := ⟨h.shape.length, h.shape.rows, h.shape.chain,
    h.shape.pages.sublist (List.filter_sublist.map _),
    h.shape.frames.sublist (List.filter_sublist.map _), fun m hm => h.shape.held m (mem hm).1,
    fun e => absurd (hr.symm.trans e) (by simp), h.shape.root,
    fun _ => ⟨k.nodup, k.small, fun m hm => k.mapped m (mem hm).1, k.used, k.bound⟩⟩
  refine ⟨shape_withCursor shape _, fun _ f hc => ?_, fun _ q hq => ?_, fun _ q hq m hm hc => ?_,
    settled ⟨?_, ?_, others⟩⟩
  · rcases h.mapped hr f hc with ⟨m, hm, rfl⟩ | hn
    · by_cases hp : m.page = w.page
      · refine .inr ?_
        have : m = l := by
          have := (leafAt_eq_some h.shape.pages).mpr ⟨hm, hp⟩
          rw [(leafAt_eq_some h.shape.pages).mpr ⟨hl, hlp⟩] at this
          exact (Option.some.inj this).symm
        rw [new, this, hf]
        exact List.mem_cons_self
      · exact .inl ⟨m, by simpa [withCursor, Space.unmap] using ⟨hm, hp⟩, rfl⟩
    · rw [ht] at hn; exact absurd hn List.not_mem_nil
  · have old := h.counts hr q hq
    simp only [transitOf, ht, List.length_nil, ite_self, Nat.add_zero] at old
    have now : x.mappedIn q = (x.unmap w.page).mappedIn q +
        if q.contains (addressOf w.page) = true then 1 else 0 := by
      simp only [Space.mappedIn, rest, hab, List.countP_append, List.countP_cons, hlp]
      omega
    change q.count = (x.unmap w.page).mappedIn q + _
    rw [old, now]
    congr 1
    rw [transitOf_withCursor hcv, hcu]
    by_cases hq' : w.region = q.start
    · obtain rfl := eq_of_start h.shape.rows hm hq (e.trans hq')
      simp only [hq', hin, ite_true, List.length_singleton]
    · have : q.contains (addressOf w.page) ≠ true := fun hc =>
        hq' (e.symm.trans (congrArg _ (eq_of_contains h.shape.rows hm hq hin hc)))
      simp only [hq', this, ite_false, Bool.false_eq_true]
  · exact (sw q hq).symm ▸ h.swept hr q hq m (mem hm).1 hc
  · exact (leafAt_unmap ..).trans (ite_eq_left rfl)
  · have win := window_of_rows h.shape.rows hm
    have := (contains_iff r _).mp hin
    rcases h.shape.held l hl with ⟨-, -, hh, -⟩ | ⟨hh, -, -⟩
    · exact hf ▸ hh
    · rw [hlp] at hh; omega

/-- The leaf of a later page stays with an unmap. -/
theorem later_unmap {u : Nat} (hu : w.page < u) (h : ∃ l, x.leafAt u = some l) :
    ∃ l, (x.unmap w.page).leafAt u = some l :=
  h.imp fun _ hl => (leafAt_unmap ..).trans ((ite_eq_right (by omega)).trans hl)

/-- The space after the unmap of a page of a decommit. -/
theorem fits_decommit_unmap (h : Fits rows x c) (hc : x.head.cursor = some (.decommit w false)) :
    Fits rows (withCursor (x.unmap w.page) (some (.decommit w true))) c := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, Bool.false_eq_true, ite_false] at hs
  obtain ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, ⟨l, hl, hf⟩, later⟩ := hs
  refine fits_unmap h hr hm e h1 (Nat.lt_of_lt_of_le h2 h3) hl hf
    (by simp [transit, hc, Cursor.inTransit]) rfl rfl
    (fun q _ => by simp [Regions.sweptTo, hc, withCursor]) fun ht => ?_
  simp only [Settled, withCursor, InFlight, ite_true]
  exact ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, ht, fun u hu hu' => later_unmap hu (later u hu hu')⟩

/-- The space after the unmap of a page of an `mprotect`. -/
theorem fits_mprotect_unmap {k : Kind} (h : Fits rows x c)
    (hc : x.head.cursor = some (.mprotect w k false)) :
    Fits rows (withCursor (x.unmap w.page) (some (.mprotect w k true))) c := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, Bool.false_eq_true, ite_false] at hs
  obtain ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, ⟨l, hl, hf⟩, later, slot, hk, -⟩ := hs
  refine fits_unmap h hr hm e h1 (Nat.lt_of_lt_of_le h2 h3) hl hf
    (by simp [transit, hc, Cursor.inTransit]) rfl rfl
    (fun q _ => by simp [Regions.sweptTo, hc, withCursor]) fun ht => ?_
  simp only [Settled, withCursor, InFlight, ite_true]
  exact ⟨hr, ⟨r, hm, e, live, h1, h2, h3⟩, ht, fun u hu hu' => later_unmap hu (later u hu hu'),
    slot, hk, fun hn => by simp at hn⟩

/-- The space after the unmap of a page of a step of a release. -/
theorem fits_release_unmap (h : Fits rows x c) (hc : x.head.cursor = some (.release w false)) :
    Fits rows (withCursor (x.unmap w.page) (some (.release w true))) c := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, Bool.false_eq_true, ite_false] at hs
  obtain ⟨hr, ⟨r, hm, e, hq, h1, h2, h3⟩, ⟨l, hl, hf⟩⟩ := hs
  refine fits_unmap h hr hm e h1 (Nat.lt_of_lt_of_le h2 h3) hl hf
    (by simp [transit, hc, Cursor.inTransit]) rfl rfl
    (fun q _ => by simp [Regions.sweptTo, hc, withCursor]) fun ht => ?_
  simp only [Settled, withCursor, InFlight, ite_true]
  exact ⟨hr, ⟨r, hm, e, hq, h1, h2, h3⟩, ht⟩

/-! ## What `acknowledge` returns -/

/-- The map of a page of a commit that is not its last. -/
theorem acknowledge_commit_next (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.commit w)) (hlt : w.page + 1 < w.stop) :
    ∃ g, before w.frame (s.pool.chainAt i) = some g ∧
      transit (s.spaceAt i) (s.pool.chainAt i) =
        w.frame :: framesFrom (s.pool.chainAt i) g (w.stop - (w.page + 1)) ∧
      let next := Cursor.commit { w with page := w.page + 1, frame := g }
      s.acknowledge p = .ok (s.changeSpace i fun x =>
        withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩) (some next), .plan next.plan) := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  obtain ⟨g, hg, ht, -⟩ := fits_commit_next (fits_of_holds h hl ho) hc hlt
  refine ⟨g, hg, ht, ?_⟩
  have hb : before w.frame ((s.changeSpace i
    (·.map ⟨w.page, w.frame, .userReadWrite⟩)).pool.chainAt i) = some g := hg
  simp only [State.acknowledge, e, hc, bind, Except.bind, State.afterMapped, hlt, ite_true, hb,
    give_eq, changeSpace_changeSpace]

/-- The map of the last page of a commit. -/
theorem acknowledge_commit_last (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.commit w)) (hle : w.stop ≤ w.page + 1) :
    s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.map ⟨w.page, w.frame, .userReadWrite⟩) none, .done) := by
  simp only [State.acknowledge, e, hc, bind, Except.bind, State.afterMapped, Nat.not_lt.mpr hle,
    ite_false, settle_eq, changeSpace_changeSpace]

/-- The unmap of a page of a decommit. -/
theorem acknowledge_decommit_unmap (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.decommit w false)) :
    s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.unmap w.page) (some (.decommit w true)), .plan (.zero w.frame)) := by
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, give_eq,
    changeSpace_changeSpace, Cursor.plan]

/-- The unmap of a page of an `mprotect`. -/
theorem acknowledge_mprotect_unmap {k : Kind} (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.mprotect w k false)) :
    s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.unmap w.page) (some (.mprotect w k true)),
        .plan (.map (addressOf w.page) w.frame k)) := by
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, give_eq,
    changeSpace_changeSpace, Cursor.plan]

/-- The unmap of a page of a step of a release. -/
theorem acknowledge_release_unmap (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.release w false)) :
    s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.unmap w.page) (some (.release w true)), .plan (.zero w.frame)) := by
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, give_eq,
    changeSpace_changeSpace, Cursor.plan]

/-- The map of a page of an `mprotect`: the unmap of the next page whose leaf has another kind, or
the result. -/
theorem acknowledge_mprotect_map {k : Kind} (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.mprotect w k true)) :
    let next := ((s.spaceAt i).next (·.kind != k) w.region (w.page + 1) w.stop).map
      (Cursor.mprotect · k false)
    s.acknowledge p = .ok (s.changeSpace i fun x =>
      withCursor (x.map ⟨w.page, w.frame, k⟩) next, stepOf .done next) := by
  obtain ⟨-, -, hl⟩ := resolve_ok h e
  have hn : ((s.changeSpace i (·.map ⟨w.page, w.frame, k⟩)).spaceAt i).next (·.kind != k) w.region
      (w.page + 1) w.stop = (s.spaceAt i).next (·.kind != k) w.region (w.page + 1) w.stop := by
    rw [spaceAt_self hl]
    exact next_congr fun u hu _ => (leafAt_map ..).trans (ite_eq_right (by simp; omega))
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, hn]
  cases (s.spaceAt i).next (·.kind != k) w.region (w.page + 1) w.stop <;>
    simp only [give_eq, settle_eq, changeSpace_changeSpace, Option.map_none, Option.map_some,
      stepOf]

/-- The zero plan of a page of a decommit: the return of its frame, and the unmap of the next page
or the result. -/
theorem acknowledge_decommit_zero (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.decommit w true)) :
    ⟨w.frame, .committed⟩ ∈ s.pool.chainAt i ∧
    ∃ kernel, s.kernel.count p .committedPages 1 .credit false = .ok kernel ∧
      let next := ((s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop).map
        (Cursor.decommit · false)
      s.acknowledge p = .ok ((returned s i w.frame kernel).changeSpace i fun x =>
        withCursor (lowered w.region x) next, stepOf .done next) := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have hs := (fits_of_holds h hl ho).settled
  simp only [Settled, hc, InFlight, ite_true] at hs
  obtain ⟨-, ⟨r, hm, er, -⟩, ⟨-, hf, -⟩, -⟩ := hs
  obtain ⟨kernel, hk, hp⟩ := returnPage_eq h e hf hm er
  refine ⟨hf, kernel, hk, ?_⟩
  have hn : (((returned s i w.frame kernel).changeSpace i (lowered w.region)).spaceAt i).next
      (fun _ => true) w.region (w.page + 1) w.stop =
        (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop := by
    rw [spaceAt_self (s := returned s i w.frame kernel) hl]; rfl
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, hp, hn]
  cases (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop <;>
    simp only [give_eq, settle_eq, changeSpace_changeSpace, Option.map_none, Option.map_some,
      stepOf]

/-- The end of a step of a release, as a change of the space of the slot. -/
theorem endRelease_eq (s : State) (i : Nat) (r : Region) : s.endRelease i r =
    (s.changeSpace i (ended r), if r.pages ≤ r.progress ∨ r.count = 0 then .done else .again) := by
  unfold State.endRelease
  split
  · next h =>
    have e : ended r = fun x => withCursor { x with head := x.head.remove r.start } none := by
      funext x; exact ite_eq_left h
    rw [e, settle_eq, State.changeHead, changeSpace_changeSpace]
  · next h =>
    have e : ended r = (withCursor · none) := by funext x; exact ite_eq_right h
    rw [e, settle_eq]

/-- The zero plan of a page of a step of a release: the return of its frame, and the unmap of the
next page of the step or its end, for the row `r` of the region with one page less. -/
theorem acknowledge_release_zero (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.release w true)) :
    ⟨w.frame, .committed⟩ ∈ s.pool.chainAt i ∧
    ∃ kernel, s.kernel.count p .committedPages 1 .credit false = .ok kernel ∧
      ∃ r ∈ (s.spaceAt i).head.regions, r.start = w.region ∧ r.isPending = true ∧
        w.stop = pageOf r.start + r.progress ∧
        let r' := { r with count := r.count - 1 }
        s.acknowledge p = .ok
          (match (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
          | none => ((returned s i w.frame kernel).changeSpace i fun x =>
              ended r' (lowered w.region x),
              if r'.pages ≤ r'.progress ∨ r'.count = 0 then .done else .again)
          | some w' => ((returned s i w.frame kernel).changeSpace i fun x =>
              withCursor (lowered w.region x) (some (.release w' false)),
              .plan (.unmap (addressOf w'.page)))) := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have hs := (fits_of_holds h hl ho).settled
  simp only [Settled, hc, InFlight, ite_true] at hs
  obtain ⟨-, ⟨r, hm, er, ⟨hr, hstop⟩, -⟩, -, hf, -⟩ := hs
  obtain ⟨kernel, hk, hp⟩ := returnPage_eq h e hf hm er
  refine ⟨hf, kernel, hk, r, hm, er, hr, hstop, ?_⟩
  have hn : (((returned s i w.frame kernel).changeSpace i (lowered w.region)).spaceAt i).next
      (fun _ => true) w.region (w.page + 1) w.stop =
        (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop := by
    rw [spaceAt_self (s := returned s i w.frame kernel) hl]; rfl
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, hp, hn]
  cases (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop <;>
    simp only [give_eq, endRelease_eq, changeSpace_changeSpace, Cursor.plan]

/-- A zero plan of a step of a revocation: the return of the frame at the head of the chain, and the
zero plan of the frame linked after it or the end of the step. -/
theorem acknowledge_revoke {f left : Nat} (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.cursor = some (.revoke f left)) :
    ∃ k rest, s.pool.chainAt i = ⟨f, k⟩ :: rest ∧
      ∃ kernel, s.kernel.count p k.item 1 .credit false = .ok kernel ∧
        s.acknowledge p = .ok ((returned s i f kernel).changeSpace i
          (withCursor · (revokeNext rest left)), stepOf .again (revokeNext rest left)) := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have fits := fits_of_holds h hl ho
  have hs := fits.settled
  simp only [Settled, hc] at hs
  obtain ⟨-, ⟨⟨g, k⟩, rest, hch, rfl⟩, -⟩ := hs
  obtain ⟨kernel, hk, hr⟩ := returnFrame_eq h e (hch ▸ List.mem_cons_self)
  refine ⟨k, rest, hch, kernel, hk, ?_⟩
  have hrest : (returned s i g kernel).pool.chainAt i = rest := by
    rw [chainAt_returned, hch]
    exact filter_frame (a := []) (by have := fits.shape.chain; rwa [hch] at this)
  simp only [State.acknowledge, e, hc, bind, Except.bind, pure, Except.pure, hr, hrest]
  match rest, left with
  | [], _ => simp [settle_eq, revokeNext, stepOf]
  | _ :: _, 0 => simp [settle_eq, revokeNext, stepOf]
  | _ :: _, 1 => simp [settle_eq, revokeNext, stepOf]
  | _ :: _, n + 2 => simp [give_eq, revokeNext, stepOf]

/-! ## The invariants after `acknowledge` -/

/-- **With a plan in flight `acknowledge` succeeds**, and the invariants hold after it. -/
theorem acknowledge_ok (h : s.Holds) (e : s.resolve p = .ok i) {cu : Cursor}
    (hc : (s.spaceAt i).head.cursor = some cu) :
    ∃ s' step, s.acknowledge p = .ok (s', step) ∧ s'.Holds := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have fits := fits_of_holds h hl ho
  match cu, hc with
  | .commit w, hc =>
    by_cases hlt : w.page + 1 < w.stop
    · obtain ⟨g, hg, ht, he⟩ := acknowledge_commit_next h e hc hlt
      obtain ⟨g', hg', -, hf⟩ := fits_commit_next fits hc hlt
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      refine ⟨_, _, he, holds_changeSpace h ho rfl rfl (fun w' hw f hf => ?_) hf⟩
      exact (holds_iff.mp h).2.1.commit i hl w hc f (ht ▸ List.mem_cons_of_mem _ hf)
    · exact ⟨_, _, acknowledge_commit_last e hc (Nat.not_lt.mp hlt),
        holds_changeSpace h ho rfl rfl (by simp [withCursor])
          (fits_commit_last fits hc (Nat.not_lt.mp hlt))⟩
  | .decommit w false, hc =>
    exact ⟨_, _, acknowledge_decommit_unmap e hc,
      holds_changeSpace h ho rfl rfl (by simp [withCursor]) (fits_decommit_unmap fits hc)⟩
  | .mprotect w k false, hc =>
    exact ⟨_, _, acknowledge_mprotect_unmap e hc,
      holds_changeSpace h ho rfl rfl (by simp [withCursor]) (fits_mprotect_unmap fits hc)⟩
  | .release w false, hc =>
    exact ⟨_, _, acknowledge_release_unmap e hc,
      holds_changeSpace h ho rfl rfl (by simp [withCursor]) (fits_release_unmap fits hc)⟩
  | .mprotect w k true, hc =>
    exact ⟨_, _, acknowledge_mprotect_map h e hc,
      holds_changeSpace h ho rfl rfl (by simp [withCursor]) (fits_mprotect_map fits hc)⟩
  | .decommit w true, hc =>
    obtain ⟨hf, kernel, hk, he⟩ := acknowledge_decommit_zero h e hc
    exact ⟨_, _, he, holds_returned h e hf hk rfl rfl (by simp [withCursor])
      (fits_decommit_zero fits hc)⟩
  | .release w true, hc =>
    obtain ⟨hf, kernel, hk, r, hm, er, -, -, he⟩ := acknowledge_release_zero h e hc
    have hz := fits_release_zero fits hc hm er
    cases hn : (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
    | none =>
      rw [hn] at he hz
      refine ⟨_, _, he, holds_returned h e hf hk ?_ ?_ ?_ hz⟩ <;>
        (unfold ended; split <;> simp [withCursor, lowered])
    | some w' =>
      rw [hn] at he hz
      exact ⟨_, _, he, holds_returned h e hf hk rfl rfl (by simp [withCursor]) hz⟩
  | .revoke f left, hc =>
    obtain ⟨k, rest, hch, kernel, hk, he⟩ := acknowledge_revoke h e hc
    have hf : ⟨f, k⟩ ∈ s.pool.chainAt i := hch ▸ List.mem_cons_self
    have hd := fits.shape.chain
    rw [hch] at fits hd
    refine ⟨_, _, he, holds_returned h e hf hk rfl rfl (fun w => ?_) ?_⟩
    · simp only [withCursor, revokeNext]
      split <;> simp
    · rw [hch, show (⟨f, k⟩ :: rest).filter (·.frame != f) = rest from filter_frame (a := []) hd]
      exact fits_revoke_zero fits hc

/-- An `acknowledge` with a plan in flight, for a reference that resolves, is not refused. -/
theorem acknowledge_total (h : s.Holds) (e : s.resolve p = .ok i)
    (hc : (s.spaceAt i).head.inFlight = true) : ∃ s' step, s.acknowledge p = .ok (s', step) := by
  obtain ⟨cu, hc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨s', step, he, -⟩ := acknowledge_ok h e hc
  exact ⟨s', step, he⟩

/-- An `acknowledge` that succeeds is one with a plan in flight, for a reference that resolves. -/
theorem acknowledge_cursor {step : Step} (he : s.acknowledge p = .ok (s', step)) :
    ∃ i cu, s.resolve p = .ok i ∧ (s.spaceAt i).head.cursor = some cu := by
  cases e : s.resolve p with
  | error => simp [State.acknowledge, e, bind, Except.bind] at he
  | ok i =>
    cases hc : (s.spaceAt i).head.cursor with
    | none => simp [State.acknowledge, e, hc, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at he
    | some cu => exact ⟨i, cu, rfl, hc⟩

/-- **`acknowledge` keeps the invariants.** -/
theorem acknowledge_holds (h : s.Holds) {step : Step} (he : s.acknowledge p = .ok (s', step)) :
    s'.Holds := by
  obtain ⟨i, cu, e, hc⟩ := acknowledge_cursor he
  obtain ⟨t, u, ht, hold⟩ := acknowledge_ok h e hc
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (he.symm.trans ht))
  exact hold

/-- A successful call of `acknowledge` keeps the invariants. -/
theorem acknowledge_step (h : s.Holds) (hs : State.StepBy .acknowledge s s') : s'.Holds := by
  obtain ⟨call, hcall, -, he⟩ := hs
  cases call <;> simp only [Call.entry, reduceCtorEq] at hcall
  next p =>
    simp only [State.call] at he
    cases ha : s.acknowledge p with
    | error => simp [ha, Except.map] at he
    | ok r =>
      simp only [ha, Except.map, Except.ok.injEq] at he
      exact he ▸ acknowledge_holds h ha

end Krepi.Proofs.Vm.AcknowledgeLemmas
