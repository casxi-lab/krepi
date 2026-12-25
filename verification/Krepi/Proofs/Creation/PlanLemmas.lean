module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Loader.StepLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the plans and their round trip

Lemmas about the lists of plans of a commit and of the boot of the root, and
about `acknowledge`, which gives them one at a time:

- `commitPlans_eq`, `rootPlans_eq` and `privatePages_eq`: the lists and the
  private pages of the root are the same in the specification and in the
  statements;
- `imagePlans_once` and `imagePlans_pages`: the plans of a staged image map no
  address twice and never the guard, and map the private pages in their order;
- `plans_root`, `plans_image`, `plans_pos` and `next_eq`: the plans of a cursor,
  of which there is at least one, and the next of them;
- `stagedBy_eq`: what the operations find staged is what the statements call staged;
- `settled` and `handleTo_of_names`: what a settled cursor gives;
- `acknowledge_plan`, `acknowledge_root`, `acknowledge_child` and
  `finished_refused`: the states and the results of `acknowledge`;
- `plansInOrder_of`: the property of the plans from what the two entries that
  write a cursor at step 0 give.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.PlanLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Loader (Segment PAGE)
open Krepi.Spec.Objects (Kind ObjectRef)
open Krepi.SpecProperties.Creation
open Krepi.SpecProperties.Loader (privatePagesOf)

/-! ## The lists of the statements -/

private theorem pages_append (a b : List Segment) :
    privatePagesOf (a ++ b) = privatePagesOf a + privatePagesOf b := by
  simp [privatePagesOf]

/-- The segments after those of `pre`, each with its first private page. -/
private theorem segmentPlans_zip (base : Nat) : ∀ ts pre : List Segment,
    segmentPlans base (privatePagesOf pre) ts = (ts.zipIdx pre.length).flatMap fun x =>
      (List.range x.1.memoryPages).flatMap
        (pagePlans base (privatePagesOf ((pre ++ ts).take x.2)) x.1)
  | [], _ => rfl
  | t :: ts, pre => by
    have h := segmentPlans_zip base ts (pre ++ [t])
    rw [pages_append, List.length_append, List.append_assoc] at h
    rw [segmentPlans, Loader.rwPages_eq, List.zipIdx_cons, List.flatMap_cons, List.take_left, h]
    rfl

/-- The plans of page `j` of a segment as the statements write them. -/
private theorem pagePlans_eq (base first : Nat) (t : Segment) (j : Nat) :
    pagePlans base first t j =
      if t.flags = 6 then
        (if t.fileBytes.toNat - 4096 * j = 0 then [] else
          [.copy (base + t.offset.toNat + 4096 * j) (first + j)
            (min 4096 (t.fileBytes.toNat - 4096 * j))]) ++
          [.map (t.address.toNat + 4096 * j) (.privatePage (first + j)) .readWrite]
      else [.map (t.address.toNat + 4096 * j) (.bundle (base + t.offset.toNat + 4096 * j))
        (if t.flags = 5 then .readExecute else .readOnly)] := by
  simp only [pagePlans, Loader.FLAGS_RW, Loader.FLAGS_RX, PAGE]
  by_cases h6 : t.flags = 6
  · by_cases hb : 4096 * j < t.fileBytes.toNat
    · simp [h6, hb, show t.fileBytes.toNat - 4096 * j ≠ 0 by omega]
    · simp [h6, hb, Nat.not_lt.1 hb]
  · by_cases h5 : t.flags = 5 <;> simp [h6, h5]

/-- Compatible limits leave a page of the window below the stack and its guard. -/
theorem stack_lt_window {l : Loader.Limits} (h : l.checkCompatible = true) :
    l.imageStackPages.toNat + 1 < l.imageWindowPages.toNat := by
  simp only [Loader.Limits.checkCompatible, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- The plans of a commit are those that the statements list, for compatible limits. -/
theorem commitPlans_eq (p : Loader.Plan) {l : Loader.Limits} (h : l.checkCompatible = true) :
    commitPlans p l = imagePlans p l := by
  have hw := stack_lt_window h
  rw [commitPlans, imagePlans]
  refine congr (congrArg HAppend.hAppend (congrArg (Plan.cloneKernel :: ·)
    ((segmentPlans_zip p.offset.toNat p.segments []).trans ?_))) ?_
  · refine congrArg (List.flatMap · p.segments.zipIdx) (funext fun x => ?_)
    exact congrArg (List.flatMap · _) (funext fun j => pagePlans_eq _ _ _ _)
  · rw [stackPlans, Loader.rwPages_eq]
    refine List.map_congr_left fun j _ => ?_
    simp only [Loader.Limits.top, Loader.Limits.stackBytes, Loader.IMAGE_BASE, PAGE]
    exact congrArg (Plan.map · _ _) (by omega)

/-- The plans of the boot of the root are those that the statements list. -/
theorem rootPlans_eq (p : RootPlan) : p.plans = rootPlans p := by
  refine congrArg (Plan.cloneKernel :: ·) (congrArg (List.flatMap · p.mappings) (funext ?_))
  rintro ⟨a, n, src, acc⟩
  cases src <;> rfl

/-- The private pages of the root are those that the statements count. -/
theorem privatePages_eq (p : RootPlan) : p.privatePages = rootPages p := rfl

/-! ## The addresses and the private pages of an image -/

/-- The virtual address that a plan maps, none for a plan that maps nothing. -/
def addressOf : Plan → Option Nat
  | .map address _ _ => some address
  | _ => none

/-- The private page that a plan maps, none for a plan that maps none. -/
def privatePageOf : Plan → Option Nat
  | .map _ (.privatePage n) _ => some n
  | _ => none

private theorem filterMap_map_some {α β γ : Type} {g : β → Option γ} {f : α → β} {h : α → γ}
    (hg : ∀ a, g (f a) = some (h a)) (l : List α) : (l.map f).filterMap g = l.map h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hg, ih]

private theorem pagePlans_address (base first : Nat) (t : Segment) (j : Nat) :
    (pagePlans base first t j).filterMap addressOf = [t.address.toNat + 4096 * j] := by
  rw [pagePlans_eq]
  split
  · split <;> rfl
  · rfl

private theorem pagePlans_page (base first : Nat) (t : Segment) (j : Nat) :
    (pagePlans base first t j).filterMap privatePageOf =
      if t.flags = 6 then [first + j] else [] := by
  rw [pagePlans_eq]
  by_cases h : t.flags = 6
  · simp only [h, ↓reduceIte]
    split <;> rfl
  · simp [h, privatePageOf]

private theorem segmentPlans_addresses (base : Nat) : ∀ (ts : List Segment) (first : Nat),
    (segmentPlans base first ts).filterMap addressOf =
      ts.flatMap fun t => (List.range t.memoryPages).map (t.address.toNat + 4096 * ·)
  | [], _ => rfl
  | t :: ts, first => by
    rw [segmentPlans, List.filterMap_append, segmentPlans_addresses base ts, List.flatMap_cons,
      List.filterMap_flatMap, List.map_eq_flatMap]
    simp only [pagePlans_address]

private theorem segmentPlans_pages (base : Nat) : ∀ (ts : List Segment) (first : Nat),
    (segmentPlans base first ts).filterMap privatePageOf =
      (List.range (privatePagesOf ts)).map (first + ·)
  | [], _ => rfl
  | t :: ts, first => by
    have h : ((List.range t.memoryPages).flatMap (pagePlans base first t)).filterMap
        privatePageOf = (List.range (privatePagesOf [t])).map (first + ·) := by
      simp only [List.filterMap_flatMap, pagePlans_page]
      by_cases h : t.flags = 6
      · simp [h, privatePagesOf, Segment.memoryPages, PAGE, List.map_eq_flatMap]
      · simp [h, privatePagesOf]
    rw [segmentPlans, List.filterMap_append, segmentPlans_pages base ts, h, Loader.rwPages_eq,
      show privatePagesOf (t :: ts) = _ from pages_append [t] ts, List.range_add, List.map_append,
      List.map_map]
    simp [Function.comp_def, Nat.add_assoc]

/-- The addresses that the plans of an image map, for compatible limits: the pages of the segments
in their order, and then those of the initial stack. -/
theorem imagePlans_addresses (p : Loader.Plan) {l : Loader.Limits}
    (h : l.checkCompatible = true) :
    (imagePlans p l).filterMap addressOf =
      (p.segments.flatMap fun t => (List.range t.memoryPages).map (t.address.toNat + 4096 * ·)) ++
        (List.range l.imageStackPages.toNat).map fun j =>
          0x4020000000 + 4096 * (l.imageWindowPages.toNat - l.imageStackPages.toNat + j) := by
  have hw := stack_lt_window h
  rw [← commitPlans_eq p h, commitPlans, List.filterMap_append]
  refine congr (congrArg HAppend.hAppend (segmentPlans_addresses _ _ _))
    ((filterMap_map_some (g := addressOf) (h := fun j => l.top - l.stackBytes + PAGE * j)
      (fun _ => by rfl) _).trans (List.map_congr_left fun j _ => ?_))
  simp only [Loader.Limits.top, Loader.Limits.stackBytes, Loader.IMAGE_BASE, PAGE]
  omega

/-- The private pages that the plans of an image map, for compatible limits: each once, in their
order. -/
theorem imagePlans_pages (p : Loader.Plan) {l : Loader.Limits} (h : l.checkCompatible = true) :
    (imagePlans p l).filterMap privatePageOf =
      List.range (privatePagesOf p.segments + l.imageStackPages.toNat) := by
  rw [← commitPlans_eq p h, commitPlans, List.filterMap_append, List.range_add,
    ← Loader.rwPages_eq]
  refine congr (congrArg HAppend.hAppend ((segmentPlans_pages _ _ _).trans ?_))
    (filterMap_map_some (g := privatePageOf) (h := (Loader.rwPages p.segments + ·))
      (fun _ => by rfl) _)
  simp [Loader.rwPages_eq]

/-- For compatible limits `l`, the plans of a plan within them map no address twice, and never the
page below the initial stack. -/
theorem imagePlans_once {d : List DirectoryEntry} {l : Loader.Limits} {p : Loader.Plan}
    (hp : planWithin d l p = true) (hl : l.checkCompatible = true) :
    ((imagePlans p l).filterMap addressOf).Nodup ∧
      0x4020000000 + 4096 * l.imageWindowPages.toNat - 4096 * (l.imageStackPages.toNat + 1) ∉
        (imagePlans p l).filterMap addressOf := by
  have hw := stack_lt_window hl
  simp only [planWithin, Bool.and_eq_true] at hp
  have hd : p.segments.Pairwise fun s t => s.meets t = false :=
    of_decide_eq_true hp.1.1.1.1.1.2
  have hg : ∀ t ∈ p.segments, t.memoryEnd + 4096 * (l.imageStackPages.toNat + 1) ≤
      0x4020000000 + 4096 * l.imageWindowPages.toNat := fun t ht => by
    have h := List.all_eq_true.1 hp.1.1.1.1.2 t ht
    simp only [Loader.Limits.inSegmentRange, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Loader.Limits.top, Loader.Limits.stackBytes, Loader.IMAGE_BASE, PAGE] at h
    omega
  have hs : ∀ (t : Segment), ∀ a ∈ (List.range t.memoryPages).map (t.address.toNat + 4096 * ·),
      t.address.toNat ≤ a ∧ a < t.memoryEnd := fun t a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    simp only [Segment.memoryPages, Segment.memoryEnd, PAGE] at hj ⊢
    omega
  rw [imagePlans_addresses p hl]
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun t _ => ?_, hd.imp ?_⟩, ?_, ?_⟩, ?_⟩
  · exact List.pairwise_map.2 (List.nodup_range.imp fun h => by omega)
  · intro s t h x hx y hy
    have := And.intro (hs s x hx) (hs t y hy)
    simp only [Segment.meets, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega
  · exact List.pairwise_map.2 (List.nodup_range.imp fun h => by omega)
  · intro x hx y hy
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    have := And.intro (hs t x hx) (hg t ht)
    omega
  · intro hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
      have := And.intro (hs t _ hx) (hg t ht)
      omega
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 hx
      omega

/-! ## The plans of a cursor -/

/-- The plans of a cursor of the boot are those of its plan of the root. -/
theorem plans_root {r : Record} {k : Cursor} {root : RootPlan} (hk : r.cursor = some k)
    (h : k.root = some root) (l : Loader.Limits) : r.plans l = rootPlans root := by
  obtain ⟨staged, cursor⟩ := r
  obtain ⟨process, entry, step, x⟩ := k
  obtain rfl : cursor = _ := hk
  obtain rfl : x = _ := h
  exact rootPlans_eq root

/-- The plans of a cursor of a commit are those of the staged image. -/
theorem plans_image {r : Record} {k : Cursor} {t : Staged} (hk : r.cursor = some k)
    (h : k.root = none) (ht : r.staged = some t) {l : Loader.Limits}
    (hl : l.checkCompatible = true) : r.plans l = imagePlans t.plan l := by
  obtain ⟨staged, cursor⟩ := r
  obtain ⟨process, entry, step, x⟩ := k
  obtain rfl : cursor = _ := hk
  obtain rfl : x = _ := h
  obtain rfl : staged = _ := ht
  exact commitPlans_eq t.plan hl

/-- A commit has at least one plan, and so has the boot of the root. -/
theorem plans_pos (p : Loader.Plan) (l : Loader.Limits) (root : RootPlan) :
    0 < (commitPlans p l).length ∧ 0 < root.plans.length := by
  simp [commitPlans, RootPlan.plans]

/-- The next plan is the one after the step of the cursor in the list. -/
theorem next_eq {r : Record} {k : Cursor} (hk : r.cursor = some k) (l : Loader.Limits) :
    r.next l = (r.plans l)[k.step + 1]? := by
  rw [Record.next, hk]
  rfl

/-- While the step of a cursor is that of a plan, there is no next plan exactly when that plan
is the last. -/
theorem next_eq_none_iff {r : Record} {k : Cursor} (hk : r.cursor = some k) {l : Loader.Limits}
    (h : k.step < (r.plans l).length) : r.next l = none ↔ (r.plans l).length = k.step + 1 := by
  rw [next_eq hk, List.getElem?_eq_none_iff]
  omega

/-! ## The round trip -/

/-- The state after the last `acknowledge` of the process `p`, with the cursor `k` of a process
whose thread is that of slot `j`: the initial context of the thread, whose stack ends at `top`,
and the empty record. -/
def finished (s : State) (p : ObjectRef) (k : Cursor) (j : Nat) (top : UInt64) : State :=
  { s with
    records := s.records.set p.slot.toNat ⟨none, none⟩
    core.contexts := s.core.contexts.set j (some (Context.Context.new k.entry top)) }

variable {s : State} {p : ObjectRef} {r : Record} {k : Cursor}

private theorem resolve_isOk {c : Core} (hw : c.caps.kernel.WellFormed)
    (h : c.objectAt .process p.slot.toNat = some p) :
    (c.table.resolve p .process).isOk = true := by
  obtain ⟨sl, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h
  have hn : c.table.numberNat .process = p.pool.toNat :=
    (Objects.wf_number_toNat hw.1 .process).symm.trans (congrArg (·.pool.toNat) h)
  have hg : sl.generation = p.generation := congrArg (·.generation) h
  simp [Objects.ObjectTable.resolve, Kind.pool?, hn, hs, Objects.Slot.liveAt, ho, hg,
    Except.isOk, Except.toBool]

private theorem recordAt_eq (hr : s.records[p.slot.toNat]? = some r) : s.recordAt p = r := by
  rw [State.recordAt, List.getD_eq_getElem?_getD, hr]
  rfl

/-- While a plan follows, `acknowledge` gives it and advances the step of the cursor by 1. -/
theorem acknowledge_plan (hw : s.core.caps.kernel.WellFormed)
    (hp : s.core.objectAt .process p.slot.toNat = some p)
    (hr : s.records[p.slot.toNat]? = some r) (hk : r.cursor = some k) {x : Plan}
    (hx : r.next s.limits = some x) :
    let r' : Record := ⟨r.staged, some { k with step := k.step + 1 }⟩
    s.acknowledge p = .ok ({ s with records := s.records.set p.slot.toNat r' }, .plan x) := by
  simp [State.acknowledge, resolve_isOk hw hp, recordAt_eq hr, hk, hx, State.setRecord]
  rfl

/-- After the last plan of the boot of the root, `acknowledge` writes the initial context of the
root's thread, empties the record and gives the result without a value. -/
theorem acknowledge_root (hw : s.core.caps.kernel.WellFormed)
    (hp : s.core.objectAt .process p.slot.toNat = some p)
    (hr : s.records[p.slot.toNat]? = some r) (hk : r.cursor = some k)
    (hx : r.next s.limits = none) {root : RootPlan} (h : k.root = some root) {j : Nat}
    (hj : s.core.threadOf k.process = some j) :
    s.acknowledge p = .ok (finished s p k j ROOT_STACK_TOP, .root) := by
  simp [State.acknowledge, resolve_isOk hw hp, recordAt_eq hr, hk, hx, h, State.setRecord,
    Core.setContext, hj]
  rfl

/-- After the last plan of a commit, `acknowledge` writes the initial context of the thread of the
child, empties the record and gives the handles of the two staged slots. -/
theorem acknowledge_child (hw : s.core.caps.kernel.WellFormed)
    (hp : s.core.objectAt .process p.slot.toNat = some p)
    (hr : s.records[p.slot.toNat]? = some r) (hk : r.cursor = some k)
    (hx : r.next s.limits = none) {t : Staged} (h : k.root = none) (ht : r.staged = some t)
    {j : Nat} (hj : s.core.threadOf k.process = some j) :
    s.acknowledge p = .ok (finished s p k j (UInt64.ofNat s.limits.top),
      .child (s.core.handleAt p t.request.processSlot)
        (s.core.handleAt p t.request.threadSlot)) := by
  simp [State.acknowledge, resolve_isOk hw hp, recordAt_eq hr, hk, hx, h, ht, State.setRecord,
    Core.setContext, hj]
  rfl

/-- After the last `acknowledge` the record is empty, and the next one is refused. -/
theorem finished_refused (hr : s.records[p.slot.toNat]? = some r) (j : Nat) (top : UInt64) :
    (finished s p k j top).acknowledge p = .error .invalidState := by
  have h : (finished s p k j top).recordAt p = ⟨none, none⟩ :=
    recordAt_eq (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hr).1)
  rw [State.acknowledge, h]
  by_cases ho : ((finished s p k j top).core.table.resolve p .process).isOk = true <;>
    simp [ho] <;> rfl

/-- What the staging operations find in a record is what it stages in the statements. -/
theorem stagedBy_eq (s : State) (p : ObjectRef) : (s.recordAt p).staging = stagedBy s p := by
  unfold State.recordAt stagedBy Record.staging
  rw [List.getD_eq_getElem?_getD]
  rcases s.records[p.slot.toNat]? with _ | ⟨t, _ | k⟩ <;> rfl

/-- What a settled cursor in the record of the live process `p` gives: a step within the plans,
the thread of its process, and either a plan of the root with nothing staged, or a staged
creation whose two slots hold the capabilities to the child and to its thread. -/
theorem settled (h : s.cursorSettled p.slot.toNat = true)
    (hp : s.core.objectAt .process p.slot.toNat = some p)
    (hr : s.records[p.slot.toNat]? = some r) (hk : r.cursor = some k) :
    k.step < (r.plans s.limits).length ∧ ∃ j, s.core.threadOf k.process = some j ∧
      ((∃ root, k.root = some root ∧ r.staged = none) ∨
        ∃ t, k.root = none ∧ r.staged = some t ∧
          s.core.names p t.request.processSlot .process k.process = true ∧
          ∃ th, s.core.objectAt .thread j = some th ∧
            s.core.names p t.request.threadSlot .thread th = true) := by
  have e : s.records.getD p.slot.toNat .empty = r := recordAt_eq hr
  simp only [State.cursorSettled, e, hk, hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases hj : s.core.threadOf k.process with
  | none => simp [hj] at h2
  | some j =>
    refine ⟨h1, j, rfl, ?_⟩
    cases hroot : k.root <;> cases hst : r.staged <;> simp only [hroot, hst] at h3
    · cases h3
    · rename_i t
      simp only [Bool.and_eq_true, hj, Option.any_some] at h3
      obtain ⟨⟨-, hn⟩, ht⟩ := h3
      cases hth : s.core.objectAt .thread j with
      | none => simp [hth] at ht
      | some th =>
        rw [hth, Option.any_some] at ht
        exact .inr ⟨t, rfl, rfl, hn, th, rfl, ht⟩
    · exact .inl ⟨_, rfl, rfl⟩
    · cases h3

/-- The handle that the result of a commit gives for a slot names the capability that the slot
holds. -/
theorem handleTo_of_names {c : Core} (hw : c.caps.state.WellFormed) {i : UInt64} {q : Kind}
    {o : ObjectRef} (hi : i.toNat < c.caps.state.slots) (h : c.names p i q o = true) :
    HandleTo c p q o i (c.handleAt p i) := by
  simp only [Core.names, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases he : c.caps.state.entry? p.slot.toNat i.toNat with
  | none => simp [Capabilities.State.view, he, Capabilities.Entry.cleared] at h1
  | some e =>
    by_cases hg : e.epoch = p.generation
    · have hv : c.caps.state.view p i.toNat = e := by simp [Capabilities.State.view, he, hg]
      rw [hv] at h1 h2 h3
      have hs := hw.2.2.2.2 _ (Capabilities.CapTableLemmas.mk_mem_cells.2 he)
      simp only [Capabilities.Entry.shaped, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hb := And.intro hs.1.1.2 hw.1
      refine ⟨e, he, h1, hg, h2, h3, ?_⟩
      rw [Core.handleAt, hv, Capabilities.Handle.make]
      simp only [Capabilities.TABLE_GENERATION_MAX, Capabilities.HANDLE_SLOTS] at hb ⊢
      rw [UInt64.toNat_ofNat']
      omega
    · simp [Capabilities.State.view, he, hg, Capabilities.Entry.cleared] at h1

/-! ## The property of the plans -/

/-- `PlansInOrder` holds when a commit and the boot of the root give the first plan and write the
cursor as it states: the rest of the property is the round trip. -/
theorem plansInOrder_of
    (hc : ∀ s : State, FirstCaps.Holds s.core.caps → s.Holds →
      ∀ decode creator thread a now s' step,
        s.spawnCommit decode creator thread a now false = .ok (s', step) →
          step = .plan .cloneKernel ∧ ∃ r ∈ s'.records[creator.slot.toNat]?, ∃ k ∈ r.cursor,
            r.staged = stagedBy s creator ∧ k.entry = a.entry ∧ k.step = 0 ∧ k.root = none)
    (hb : ∀ s : State, FirstCaps.Holds s.core.caps → s.Holds →
      ∀ committed plan now s' step, s.bootRoot committed plan now false = .ok (s', step) →
        step = .plan .cloneKernel ∧ ∃ r ∈ s'.records, ∃ k ∈ r.cursor,
          r.staged = none ∧ k.entry = plan.entry ∧ k.step = 0 ∧ k.root = some plan) :
    PlansInOrder := by
  intro s hf h
  refine ⟨hc s hf h, hb s hf h, fun p r (hr : _ = some r) k (hk : _ = some k) hp => ?_⟩
  have hw := h.1.1
  have hl := h.1.2.2.2.2.2.1
  have hm := List.mem_of_getElem? hr
  obtain ⟨hlt, j, hj, hcase⟩ :=
    settled (h.2.2.2.2.1.1 _ (List.getElem?_eq_some_iff.1 hr).1) hp hr hk
  have hchild : (k.process, j) ∈ childOf s p := by
    rw [Core.threadOf] at hj
    simp [childOf, hr, hk, hj]
  have hnext := next_eq hk s.limits
  have hlast := next_eq_none_iff hk hlt
  have hplan := fun x => acknowledge_plan (x := x) hw hp hr hk
  rcases hcase with ⟨root, hroot, hst⟩ | ⟨t, hroot, hst, hn1, th, hth, hn2⟩
  · have hpl := plans_root hk hroot s.limits
    rw [hpl] at hlt hnext hlast
    simp only [hroot, hst] at hplan ⊢
    refine ⟨hlt, hnext, fun x hx => hplan x (hnext.trans hx),
      fun he => ⟨_, hchild, finished_refused hr j _, ?_⟩, nofun⟩
    rw [acknowledge_root hw hp hr hk (hlast.2 he) hroot hj]
    rfl
  · have hpl := plans_image hk hroot hst hl
    have hsh := h.1.2.2.2.2.2.2.2 r hm
    have hpw := h.2.2.2.1 r hm
    rw [hpl] at hlt hnext hlast
    simp only [hroot, hst] at hplan hsh hpw ⊢
    simp only [Option.all_some, Staged.shaped, Bool.and_eq_true, decide_eq_true_eq] at hsh hpw
    refine ⟨hlt, hnext, fun x hx => hplan x (hnext.trans hx),
      fun he => ⟨_, hchild, finished_refused hr j _, ?_⟩, fun _ x hx => ?_⟩
    · rw [acknowledge_child hw hp hr hk (hlast.2 he) hroot hst hj]
      exact ⟨rfl, handleTo_of_names hf.1.1.1 hsh.1.1.1.1.1.1 hn1, th, hth,
        handleTo_of_names hf.1.1.1 hsh.1.1.1.1.1.2 hn2⟩
    · obtain rfl : t = x := Option.some.inj hx
      exact ⟨(imagePlans_once hpw hl).1, (imagePlans_once hpw hl).2, imagePlans_pages _ hl⟩

end Krepi.Proofs.Creation.PlanLemmas
