module

public import Krepi.Proofs.Creation.ThreadLemmas
public import Krepi.SpecProperties.Creation.Align
public import Krepi.SpecProperties.Creation.Properties
import Krepi.Proofs.Creation.InstallEffectLemmas
import Krepi.Proofs.Creation.PlanLemmas
import Krepi.Proofs.Loader.StepLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Creation: lemmas about the staging operations and `acknowledge`

The five entries that write no layer below, as explicit states, and the invariants after
them:

- `written_holds`: the eight invariants after a write of the record of a live process and of
  the saved context of the thread of its cursor, and `staging_holds` for a record without a
  cursor before and after;
- `spawnBegin_ok`, `spawnSegment_ok`, `spawnGrant_ok`, `spawnAbort_ok` and `acknowledge_ok`:
  the state after each success, with what its checks give, and `acknowledge_writes`: the
  items that `acknowledge` writes;
- `spawnBegin_holds`, `spawnSegment_holds`, `spawnGrant_holds`, `spawnAbort_holds` and
  `acknowledge_holds`: each entry keeps the eight invariants;
- `others_project` and `others_projectLedger`: the entries that are no step of the two layers
  below.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.StagingLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Context (Context)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.LinkLemmas Krepi.Proofs.Creation.ThreadLemmas
open Krepi.Proofs.Objects (except_bind_ok)

/-- What the invariants say of a staged creation: its shape, its different slots and its plan. -/
def Fits (s : State) (t : Staged) : Prop :=
  t.shaped s.core.caps.state.slots = true ∧ t.slotsDistinct = true ∧
    planWithin s.directory s.limits t.plan = true

/-- The state with the record `r` in the slot of the process `p` and with the contexts `X`. -/
def written (s : State) (p : ObjectRef) (r : Record) (X : List (Option Context)) : State :=
  { s with records := s.records.set p.slot.toNat r, core.contexts := X }

variable {s s' : State} {p : ObjectRef}

/-! ## The record of a process -/

/-- What the staging operations find in a record is what it stages in the statements. -/
theorem stagedBy_eq (s : State) (p : ObjectRef) : (s.recordAt p).staging = stagedBy s p := by
  unfold State.recordAt stagedBy Record.staging
  rw [List.getD_eq_getElem?_getD]
  rcases s.records[p.slot.toNat]? with _ | ⟨t, _ | k⟩ <;> rfl

/-- The slot of a live process has a record. -/
theorem slot_lt (h : s.Holds) (hp : (s.core.objectAt .process p.slot.toNat).isSome = true) :
    p.slot.toNat < s.records.length := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hp
  rw [h.1.2.2.1 s.records.length (by simp)]
  exact (slot_of_objectAt ho).2

private theorem getD_written {r : Record} {X : List (Option Context)}
    (hi : p.slot.toNat < s.records.length) :
    (written s p r X).records.getD p.slot.toNat .empty = r := by
  simp [written, List.getD_eq_getElem?_getD, hi]

/-- A settled cursor in slot `i` is that of the process of the slot: the thread of the process
that the cursor names has no context, and that process is the root in the slot itself, or a child
of the process of the slot. -/
theorem owner_of_settled {i : Nat} {k : Cursor} (h : s.cursorSettled i = true)
    (hk : (s.records.getD i .empty).cursor = some k) :
    ∃ o j, s.core.objectAt .process i = some o ∧ s.core.threadOf k.process = some j ∧
      ((k.process = o ∧ s.core.ownerAt .process i = some .kernel) ∨
        s.core.ownerAt .process k.process.slot.toNat = some (.process o)) := by
  unfold State.cursorSettled at h
  simp only [hk] at h
  rcases ho : s.core.objectAt .process i with _ | o
  · simp [ho] at h
  simp only [ho, Bool.and_eq_true] at h
  obtain ⟨⟨-, ht⟩, h⟩ := h
  obtain ⟨j, hj, -⟩ := (Option.any_eq_true _ _).1 ht
  refine ⟨o, j, rfl, hj, ?_⟩
  split at h
  · exact .inl (by simpa using h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr h.1.1.1.1.1.2
  · cases h

/-- Settled cursors in two slots name two processes. -/
theorem cursor_inj {i i' : Nat} {k k' : Cursor} (h : s.cursorSettled i = true)
    (h' : s.cursorSettled i' = true) (hk : (s.records.getD i .empty).cursor = some k)
    (hk' : (s.records.getD i' .empty).cursor = some k') (hp : k.process = k'.process) :
    i = i' := by
  obtain ⟨o, _, a, _, b⟩ := owner_of_settled h hk
  obtain ⟨o', _, a', _, b'⟩ := owner_of_settled h' hk'
  have c := (slot_of_objectAt a).1
  have c' := (slot_of_objectAt a').1
  grind

/-- A write of the record of a live process and of contexts keeps the invariants, when what it
stages fits, its cursor is settled, only the thread of the former cursor changes its context, and
that thread has a cursor or a context after the write. -/
theorem written_holds {r : Record} {X : List (Option Context)} (h : s.Holds)
    (hp : (s.core.objectAt .process p.slot.toNat).isSome = true)
    (ht : ∀ t, r.staged = some t → Fits s t)
    (hc : (written s p r X).cursorSettled p.slot.toNat = true)
    (hl : X.length = s.core.contexts.length)
    (hX : ∀ j, X.getD j none = s.core.contexts.getD j none ∨
      ∃ k, (s.recordAt p).cursor = some k ∧ s.core.threadOf k.process = some j)
    (hn : ∀ k, (s.recordAt p).cursor = some k → (∃ k', r.cursor = some k' ∧
      k'.process = k.process) ∨ ∀ j, s.core.threadOf k.process = some j →
        (X.getD j none).isSome = true) : (written s p r X).Holds := by
  have hi := slot_lt h hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hv, hd, hw, ⟨hs, hj⟩, hch, hth, hpo⟩ := h
  have hlen : (s.records.set p.slot.toNat r).length = s.records.length := List.length_set
  have hmem : ∀ f : Staged → Bool, (∀ t, Fits s t → f t = true) →
      (∀ x ∈ s.records, x.staged.all f = true) →
        ∀ x ∈ s.records.set p.slot.toNat r, x.staged.all f = true := by
    intro f hf ho x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact ho x hx
    · rcases hx : x.staged with _ | t
      · rfl
      · exact hf t (ht t hx)
  have hso : SameObjects s.core (written s p r X).core := .of_table rfl
  have hpair : Paired s.core := ⟨h4 _ (by simp), hth.1⟩
  have hcov : ∀ k j, (s.recordAt p).cursor = some k → s.core.threadOf k.process = some j →
      (X.getD j none).isSome = true ∨ (s.records.set p.slot.toNat r).any (fun r => r.cursor.any
        fun k => s.core.processOf.getD j none == some k.process) = true := by
    intro k j hk hkj
    rcases hn k hk with ⟨k', hk', he⟩ | he
    · exact .inr (List.any_eq_true.2 ⟨r, List.mem_iff_getElem?.2
        ⟨_, List.getElem?_set_self hi⟩, by simpa [hk', he] using hpair.threadOf_iff.1 hkj⟩)
    · exact .inl (he j hkj)
  refine ⟨⟨h1, h2, ?_, ?_, h5, h6, h7, hmem _ (fun t ht => ht.1) h8⟩, fun i hi' => ?_,
    hmem _ (fun t ht => ht.2.1) hd, hmem _ (fun t ht => ht.2.2) hw,
    ⟨fun i hi' => ?_, fun j hj' => ?_⟩,
    fun i hi' => (hso.linked rfl rfl rfl i).1.trans (hch i hi'),
    threadsPaired_of_same hso rfl rfl rfl (fun i hi' => (hX i).resolve_right ?_) rfl hth, hpo⟩
  · show ∀ n ∈ [(s.records.set p.slot.toNat r).length, _, _, _, _], _
    rw [hlen]; exact h3
  · show ∀ n ∈ [_, _, X.length], _
    rw [hl]; exact h4
  · by_cases e : i = p.slot.toNat
    · exact .inl (e ▸ hp)
    · exact (hv i (hlen ▸ hi')).imp id (List.getElem?_set_ne (Ne.symm e)).trans
  · by_cases e : i = p.slot.toNat
    · exact e ▸ hc
    have hg : (written s p r X).records.getD i .empty = s.records.getD i .empty := getD_set_ne e
    have old := hs i (hlen ▸ hi')
    unfold State.cursorSettled
    simp only [hg]
    rcases hk : (s.records.getD i .empty).cursor with _ | k
    · rfl
    obtain ⟨o, j, ho, hkj, -⟩ := owner_of_settled old hk
    have hx : (written s p r X).core.contexts.getD j none = s.core.contexts.getD j none :=
      (hX j).resolve_right fun ⟨k', hk', hj'⟩ => e (cursor_inj old (hs _ hi) hk hk'
        (Option.some.inj ((hpair.threadOf_iff.1 hkj).symm.trans (hpair.threadOf_iff.1 hj'))))
    have o1 : (written s p r X).core.objectAt .process i = some o := ho
    have o2 : (written s p r X).core.threadOf k.process = some j := hkj
    unfold State.cursorSettled at old
    simp only [hk, ho, hkj, Option.any_some] at old
    simp only [o1, o2, Option.any_some, hx]
    exact old
  · rcases hj j (hl ▸ hj') with a | a | a
    · exact .inl a
    · rcases hX j with e | ⟨k, hk, hkj⟩
      · exact .inr (.inl (e.symm ▸ a))
      · exact .inr (hcov k j hk hkj)
    · obtain ⟨x, hx, kx⟩ := List.any_eq_true.1 a
      obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem hx
      by_cases e : n = p.slot.toNat
      · subst e
        obtain ⟨k, hk, hkj⟩ := (Option.any_eq_true _ _).1 kx
        exact .inr (hcov k j (by simpa [State.recordAt, List.getD_eq_getElem?_getD, hi] using hk)
          (hpair.threadOf_iff.2 (by simpa using hkj)))
      · exact .inr (.inr (List.any_eq_true.2 ⟨_, List.mem_iff_getElem?.2 ⟨n, by
          rw [written, List.getElem?_set_ne (Ne.symm e), List.getElem?_eq_getElem hn']⟩, kx⟩))
  · rintro ⟨k, -, hkj⟩
    obtain ⟨⟨u, hu⟩, -⟩ := hpair.of_processOf (hpair.threadOf_iff.1 hkj)
    simp [hu] at hi'

/-- A write of the record of a live process without a cursor keeps the invariants, when what it
stages, if anything, fits. -/
theorem staging_holds {t : Option Staged} (h : s.Holds)
    (hp : (s.core.objectAt .process p.slot.toNat).isSome = true)
    (hk : (s.recordAt p).cursor = none) (ht : ∀ x, t = some x → Fits s x) :
    (staging s p t).Holds := by
  refine written_holds (r := ⟨t, none⟩) (X := s.core.contexts) h hp ht ?_ rfl
    (fun _ => .inl rfl) fun k hk' => by simp [hk] at hk'
  unfold State.cursorSettled
  simp only [getD_written (slot_lt h hp)]

/-- What a record stages without a cursor fits, and its process is live. -/
theorem fits_of_stagedBy {t : Staged} (h : s.Holds) (ht : stagedBy s p = some t) :
    (s.recordAt p).cursor = none ∧ Fits s t ∧
      (s.core.objectAt .process p.slot.toNat).isSome = true := by
  rw [← stagedBy_eq] at ht
  have hk : (s.recordAt p).cursor = none ∧ (s.recordAt p).staged = some t := by
    revert ht
    unfold Record.staging
    split <;> simp_all
  have hr : s.records[p.slot.toNat]? = some (s.recordAt p) := by
    rw [State.recordAt, List.getD_eq_getElem?_getD]
    rcases hr : s.records[p.slot.toNat]? with _ | r
    · simp [State.recordAt, List.getD_eq_getElem?_getD, hr, Record.empty] at hk
    · rfl
  have hm := List.mem_of_getElem? hr
  obtain ⟨hw, hv, hd, hp, -⟩ := h
  have f1 := hw.2.2.2.2.2.2.2 _ hm
  have f2 := hd _ hm
  have f3 := hp _ hm
  rw [hk.2] at f1 f2 f3
  refine ⟨hk.1, ⟨f1, f2, f3⟩,
    (hv _ (List.getElem?_eq_some_iff.1 hr).1).resolve_right fun he => ?_⟩
  rw [Option.some.inj (hr.symm.trans he)] at hk
  cases hk.2

/-! ## The checks of the staging operations -/

private theorem both_ok {α β : Type} {x : Except Error α} {y : Except Error β} {a : α} {b : β}
    (h : both x y = .ok (a, b)) : x = .ok a ∧ y = .ok b := by
  cases x <;> cases y <;> cases h
  exact ⟨rfl, rfl⟩

private theorem checkSlot_ok {c : Core} {i : UInt64} (h : c.checkSlot i = .ok ()) :
    i.toNat < c.caps.state.slots := by
  unfold Core.checkSlot at h
  split at h
  · assumption
  · cases h

private theorem except_map_ok {α β ε : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- The process that the lookup of `create` finds is live. -/
theorem lookupCreate_live {c : Core} {hd : UInt64} {f : Capabilities.Found}
    (h : c.lookupCreate p hd = .ok f) :
    c.objectAt .process f.object.slot.toNat = some f.object := by
  have h : c.caps.state.lookupFor p hd .create = .ok f := by
    revert h
    unfold Core.lookupCreate
    cases c.caps.state.lookupFor p hd .create <;> simp [Except.mapError]
  unfold Capabilities.State.lookupFor Capabilities.State.lookup at h
  obtain ⟨⟨i, e⟩, h', hf⟩ := except_bind_ok.1 h
  cases hf
  obtain ⟨-, -, -, -, -, ho, -, -, -, hk, -⟩ := InstallEffectLemmas.resolve_iff.1 h'
  obtain ⟨x, hx⟩ := ho rfl
  have hk : e.kind = .process :=
    (bne_eq_false_iff_eq.1 (show (Objects.Kind.process != e.kind) = false from hk)).symm
  rw [hk] at hx
  exact (objectAt_of_resolve hx rfl).1

private theorem field_lt (r : UInt64) (lo : Nat) : (field r lo 5).toNat < 32 := by
  unfold field
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

private theorem segmentStep_none (g : Loader.Segment) (l : Loader.Limits) :
    ∃ e, Loader.segmentStep none g l = .error e := by
  unfold Loader.segmentStep
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | contradiction

private theorem validate_segment {q q' : Loader.Plan} {g : Loader.Segment} {l : Loader.Limits}
    (e : Loader.segmentStep (some q) g l = .ok q') :
    Loader.validate (some q) (.segment g) l = .ok (.segment q') := by
  rw [Loader.validate, e]; rfl

/-- An accepted segment keeps a plan well-formed and within its image and its limits. -/
private theorem plan_snoc {q q' : Loader.Plan} {g : Loader.Segment} {l : Loader.Limits}
    {d : List DirectoryEntry} (e : Loader.segmentStep (some q) g l = .ok q')
    (w : q.checkWellFormed = true) (p : planWithin d l q = true) :
    q'.checkWellFormed = true ∧ planWithin d l q' = true := by
  obtain ⟨rfl, f⟩ := Proofs.Loader.segment_ok (validate_segment e)
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, f1, f2, f3, f4, f5, f6, f7, f8⟩ := f
  simp only [Loader.Plan.checkWellFormed, Bool.and_eq_true, decide_eq_true_eq] at w
  simp only [planWithin, Loader.Plan.checkDisjoint, Loader.Plan.checkInWindow,
    Loader.Plan.checkInImage, Loader.Plan.checkSizesFit, Loader.Plan.checkSegmentsWithin,
    Loader.Plan.checkPrivateWithin, Bool.and_eq_true, decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ := p
  rw [← Proofs.Loader.rwPages_eq] at f8
  constructor
  · simp only [Loader.Plan.checkWellFormed, List.length_append, List.length_singleton,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false]
    simp only [Loader.Segment.memoryPages, Loader.Segment.memoryEnd, Loader.Segment.fileEnd,
      Loader.PAGE, Loader.MAX_SEGMENTS]
    exact ⟨by omega, w.2, ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
      s7⟩
  · simp only [planWithin, Loader.Plan.checkDisjoint, Loader.Plan.checkInWindow,
      Loader.Plan.checkInImage, Loader.Plan.checkSizesFit, Loader.Plan.checkSegmentsWithin,
      Loader.Plan.checkPrivateWithin, Bool.and_eq_true, decide_eq_true_eq, List.all_append,
      List.length_append, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨⟨⟨⟨⟨p1, ?_⟩, p3, ?_⟩, p4, ?_⟩, p5, ?_, ?_⟩, by omega⟩, f8⟩
    · refine List.pairwise_append.2 ⟨p2, List.pairwise_singleton _ _, fun t ht x hx => ?_⟩
      rw [List.mem_singleton.1 hx]
      have := f6 t ht
      simp only [Loader.Segment.meets, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      simp only [Loader.Segment.memoryEnd]
      omega
    · simp only [Loader.Limits.inSegmentRange, Bool.and_eq_true, decide_eq_true_eq]
      simp only [Loader.Limits.stackBytes, Loader.Limits.top, Loader.Segment.memoryEnd,
        Loader.IMAGE_BASE, Loader.PAGE]
      omega
    · simp only [Loader.pageCeil, Loader.Segment.fileEnd, Loader.PAGE]
      omega
    · exact UInt64.le_iff_toNat_le.2 f1
    · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq]
      by_cases c : g.flags = 4 ∨ g.flags = 5
      · exact .inr (UInt64.toNat_inj.1 (f2 c))
      · exact .inl (by simpa [Loader.FLAGS_R, Loader.FLAGS_RX, not_or] using c)

/-! ## The state after each entry -/

/-- A write of the record of `p` and of contexts stays within the items `keys`. -/
private theorem written_sameOutside {keys : List Key} {r : Record} {X : List (Option Context)}
    (hr : Key.slot .process p.slot.toNat ∈ keys) (hl : X.length = s.core.contexts.length)
    (hX : ∀ i, Key.slot .thread i ∉ keys → X[i]? = s.core.contexts[i]?) :
    State.SameOutside keys s (written s p r X) := by
  refine ⟨⟨by simp [Capabilities.State.SameOutside, written],
    by simp [BudgetLedger.State.SameOutside, written], fun _ => rfl,
    fun i hi => ⟨rfl, rfl, rfl, rfl, rfl, hX i hi⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, fun _ => rfl⟩,
    List.length_set, fun i hi => ?_, rfl, rfl⟩
  exact List.getElem?_set_ne fun e => hi (by rw [← e]; exact hr)

/-- A success of `spawn_begin`: the record of the live caller, which was empty, stages the image of
the entry `d` of the directory with the fields of the registers, and what it stages fits. -/
theorem spawnBegin_ok {c r1 r2 r3 im : UInt64}
    (e : s.spawnBegin p c r1 r2 r3 im false = .ok s') :
    ∃ d ∈ s.directory[im.toNat]?, s' = staging s p (some (begun r1 r2 r3 im d)) ∧
      s.recordAt p = .empty ∧ s.core.objectAt .process p.slot.toNat = some p ∧
      Fits s (begun r1 r2 r3 im d) := by
  unfold State.spawnBegin at e
  obtain ⟨t, ht, e⟩ := except_bind_ok.1 e
  cases e
  unfold State.spawnBeginChecks at ht
  dsimp only at ht
  split at ht; · cases ht
  rename_i hf
  obtain ⟨⟨⟩, hq, ht⟩ := except_bind_ok.1 ht
  obtain ⟨⟨own, plan⟩, hb, ht⟩ := except_bind_ok.1 ht
  obtain ⟨⟨⟩, ho, ht⟩ := except_bind_ok.1 ht
  split at ht; · cases ht
  rename_i hemp
  obtain ⟨_, -, ht⟩ := except_bind_ok.1 ht
  obtain ⟨_, -, ht⟩ := except_bind_ok.1 ht
  cases ht
  obtain ⟨hc, him⟩ := both_ok hb
  have hown : own.object = p := by
    unfold checkOwn at ho
    split at ho
    · assumption
    · cases ho
  unfold Core.checkRequest at hq
  obtain ⟨⟨⟩, q1, hq⟩ := except_bind_ok.1 hq
  obtain ⟨⟨⟩, q2, hq⟩ := except_bind_ok.1 hq
  dsimp only at hq
  split at hq; · cases hq
  rename_i q3
  split at hq; · cases hq
  rename_i q4
  unfold imagePlan at him
  split at him; rotate_left; · cases him
  rename_i d hd
  split at him; rotate_left; · cases him
  rename_i hkind
  cases him
  have hreq : Staged.mk (Request.ofRegisters r1 r2 r3)
      (Loader.Plan.new im d.offset d.fileBytes) [] = begun r1 r2 r3 im d := by
    simp only [fieldsOnly, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
      decide_eq_true_eq] at hf
    have := r2.toNat_lt
    have h1 : r3.toNat / 2 ^ 42 % 2 ^ 21 = r3.toNat / 2 ^ 42 := Nat.mod_eq_of_lt (by omega)
    have h2 : r2.toNat / 2 ^ 32 % 2 ^ 32 = r2.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
    simp only [begun, Request.ofRegisters, field, h1, h2, Nat.pow_zero, Nat.div_one,
      Loader.Plan.new]
  refine ⟨d, hd, by rw [← hreq]; rfl, Decidable.not_not.1 hemp,
    hown ▸ lookupCreate_live hc, ?_⟩
  rw [← hreq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq, List.length_nil, List.all_nil,
      and_true]
    exact ⟨⟨⟨⟨⟨checkSlot_ok q1, checkSlot_ok q2⟩, field_lt r1 32⟩, by omega⟩, by decide⟩,
      rfl⟩
  · simp only [Staged.slotsDistinct, Bool.and_eq_true, bne_iff_ne, List.map_nil]
    exact ⟨q3, by decide⟩
  · rw [planWithin, Loader.Plan.new, hd, ← hkind]
    simp [Loader.Plan.checkDisjoint, Loader.Plan.checkInWindow, Loader.Plan.checkInImage,
      Loader.Plan.checkSizesFit, Loader.Plan.checkSegmentsWithin, Loader.Plan.checkPrivateWithin,
      Loader.rwPages]

/-- A success of `spawn_segment`: the staged plan gains the segment `g`, which the loading
component accepts for it. -/
theorem spawnSegment_ok {g : Loader.Segment} (e : s.spawnSegment p g false = .ok s') :
    ∃ t ∈ stagedBy s p,
      s' = staging s p (some { t with plan.segments := t.plan.segments ++ [g] }) ∧
      Loader.segmentStep (some t.plan) g s.limits =
        .ok { t.plan with segments := t.plan.segments ++ [g] } := by
  unfold State.spawnSegment at e
  rw [stagedBy_eq] at e
  obtain ⟨q, hq, e⟩ := except_bind_ok.1 e
  cases e
  rcases ht : stagedBy s p with _ | t
  · rw [ht] at hq
    obtain ⟨er, he⟩ := segmentStep_none g s.limits
    simp [he, Except.mapError] at hq
  · rw [ht] at hq
    have hq : Loader.segmentStep (some t.plan) g s.limits = .ok q := by
      revert hq
      cases h : Loader.segmentStep (some t.plan) g s.limits <;> simp [h, Except.mapError]
    obtain ⟨rfl, -⟩ := Proofs.Loader.segment_ok (validate_segment hq)
    exact ⟨t, rfl, rfl, hq⟩

/-- A success of `spawn_grant`: the staged creation gains the grant, with a well-formed mask of
rights and a slot of the table that is neither fixed nor that of another grant. -/
theorem spawnGrant_ok {source rights slot : UInt64}
    (e : s.spawnGrant p source rights slot false = .ok s') :
    ∃ t ∈ stagedBy s p,
      s' = staging s p (some { t with grants := t.grants ++ [⟨source, rights, slot⟩] }) ∧
      Capabilities.Rights.wellFormed rights.toNat = true ∧
      slot.toNat < s.core.caps.state.slots ∧ slot ≠ 0 ∧ slot ≠ 1 ∧
      (∀ g ∈ t.grants, g.slot ≠ slot) ∧ t.grants.length < SPAWN_GRANTS := by
  unfold State.spawnGrant at e
  obtain ⟨t', ht, e⟩ := except_bind_ok.1 e
  cases e
  unfold State.spawnGrantChecks at ht
  rw [stagedBy_eq] at ht
  dsimp only at ht
  split at ht; · cases ht
  rename_i g1
  obtain ⟨⟨⟩, g2, ht⟩ := except_bind_ok.1 ht
  obtain ⟨_, -, ht⟩ := except_bind_ok.1 ht
  split at ht; rotate_left; · cases ht
  rename_i t hs
  split at ht; · cases ht
  rename_i g3
  split at ht; · cases ht
  rename_i g4
  obtain ⟨_, -, ht⟩ := except_bind_ok.1 ht
  cases ht
  simp only [not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at g3
  exact ⟨t, hs, rfl, by simpa using g1, checkSlot_ok g2, g3.1, g3.2.1, g3.2.2, by omega⟩

/-- A success of `spawn_abort`: the record of the caller, which staged a creation, is empty. -/
theorem spawnAbort_ok (e : s.spawnAbort p false = .ok s') :
    s' = staging s p none ∧ (stagedBy s p).isSome = true := by
  unfold State.spawnAbort at e
  rw [stagedBy_eq] at e
  dsimp only at e
  split at e; · cases e
  rename_i h
  cases e
  exact ⟨rfl, by simpa [Option.isSome_iff_ne_none] using h⟩

/-- A success of `acknowledge`, whose record has a cursor `k` with the thread of slot `j`: the next
plan, with the step of the cursor advanced; or the result, with a context for the thread and the
record empty. -/
theorem acknowledge_ok {x : Step} (h : s.Holds) (e : s.acknowledge p = .ok (s', x)) :
    ∃ k j, (s.recordAt p).cursor = some k ∧ s.core.threadOf k.process = some j ∧
      ((∃ q, x = .plan q ∧ (s.recordAt p).next s.limits = some q ∧
          s' = written s p ⟨(s.recordAt p).staged, some { k with step := k.step + 1 }⟩
            s.core.contexts) ∨
        ∃ ctx, (∀ q, x ≠ .plan q) ∧
          s' = written s p .empty (s.core.contexts.set j (some ctx))) := by
  unfold State.acknowledge at e
  dsimp only at e
  split at e; · cases e
  split at e; rotate_left; · cases e
  rename_i k hk
  have hi : p.slot.toNat < s.records.length := Nat.lt_of_not_le fun hn => by
    simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Record.empty] at hk
  obtain ⟨-, j, -, hj, -⟩ := owner_of_settled (h.2.2.2.2.1.1 _ hi) hk
  refine ⟨k, j, hk, hj, ?_⟩
  split at e
  · rename_i q hq
    cases e
    exact .inl ⟨q, rfl, hq, rfl⟩
  · have hf : ∀ ctx, { s with core := s.core.setContext k.process ctx }.setRecord p .empty =
        written s p .empty (s.core.contexts.set j (some ctx)) := fun ctx => by
      simp only [Core.setContext, hj]; rfl
    split at e
    · cases e; exact .inr ⟨_, nofun, hf _⟩
    · cases e; exact .inr ⟨_, nofun, hf _⟩
    · cases e

/-- What a success of `acknowledge` writes: the record of its process alone for a plan, and the
thread slot of the process of the cursor with it for the result; no ASID and no frame. -/
theorem acknowledge_writes {x : Step} (h : s.Holds) (e : s.acknowledge p = .ok (s', x)) :
    let record := [Key.slot .process p.slot.toNat]
    (s'.core.asids = s.core.asids ∧ s'.core.freeFrames = s.core.freeFrames) ∧
      match x, childOf s p with
      | .plan _, _ => State.SameOutside record s s' ∧ s'.core = s.core
      | _, some (_, j) => State.SameOutside (.slot .thread j :: record) s s'
      | _, none => False := by
  obtain ⟨k, j, hk, hj, h'⟩ := acknowledge_ok h e
  have hchild : childOf s p = some (k.process, j) := by
    rw [State.recordAt, List.getD_eq_getElem?_getD] at hk
    rcases hr : s.records[p.slot.toNat]? with _ | r <;> rw [hr] at hk
    · cases hk
    · rw [Core.threadOf] at hj
      simp [childOf, hr, show r.cursor = some k from hk, hj]
  rcases h' with ⟨q, rfl, -, rfl⟩ | ⟨ctx, hx, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, written_sameOutside (by simp) rfl fun _ _ => rfl, rfl⟩
  · refine ⟨⟨rfl, rfl⟩, ?_⟩
    have hs : State.SameOutside [.slot .thread j, .slot .process p.slot.toNat] s
        (written s p .empty (s.core.contexts.set j (some ctx))) :=
      written_sameOutside (by simp) List.length_set fun i hi =>
        List.getElem?_set_ne fun e => hi (by simp [e])
    rw [hchild]
    cases x with
    | plan q => exact absurd rfl (hx q)
    | child a b => exact hs
    | root => exact hs

/-! ## The invariants after each entry -/

/-- `spawn_begin` keeps the invariants. -/
theorem spawnBegin_holds (h : s.Holds) (e : StepBy .spawnBegin s s') : s'.Holds := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  obtain ⟨d, -, rfl, hr, hp, hf⟩ := spawnBegin_ok e
  exact staging_holds h (hp ▸ rfl) (by rw [hr]; rfl) fun x hx => Option.some.inj hx ▸ hf

/-- `spawn_segment` keeps the invariants. -/
theorem spawnSegment_holds (h : s.Holds) (e : StepBy .spawnSegment s s') : s'.Holds := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  obtain ⟨t, ht, rfl, hq⟩ := spawnSegment_ok e
  obtain ⟨hk, ⟨h1, h2, h3⟩, hp⟩ := fits_of_stagedBy h ht
  refine staging_holds h hp hk fun x hx => Option.some.inj hx ▸ ?_
  simp only [Staged.shaped, Bool.and_eq_true] at h1
  obtain ⟨h4, h5⟩ := plan_snoc hq h1.2 h3
  exact ⟨by simp only [Staged.shaped, Bool.and_eq_true]; exact ⟨h1.1, h4⟩, h2, h5⟩

/-- `spawn_grant` keeps the invariants. -/
theorem spawnGrant_holds (h : s.Holds) (e : StepBy .spawnGrant s s') : s'.Holds := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  rename_i source rights slot
  obtain ⟨t, ht, rfl, g1, g2, g3, g4, g5, g6⟩ := spawnGrant_ok e
  obtain ⟨hk, ⟨h1, h2, h3⟩, hp⟩ := fits_of_stagedBy h ht
  refine staging_holds h hp hk fun x hx => Option.some.inj hx ▸ ⟨?_, ?_, h3⟩
  · simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
      List.length_singleton, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at h1 ⊢
    exact ⟨⟨⟨h1.1.1.1, g6⟩, h1.1.2, g2, g1⟩, h1.2⟩
  · simp only [Staged.slotsDistinct, Bool.and_eq_true, decide_eq_true_eq, List.map_append,
      List.map_cons, List.map_nil, ← List.cons_append] at h2 ⊢
    refine ⟨h2.1, List.nodup_append.2 ⟨h2.2, by simp, fun y hy z hz => ?_⟩⟩
    obtain rfl := List.mem_singleton.1 hz
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | rfl | ⟨g, hg, rfl⟩
    · exact g3.symm
    · exact g4.symm
    · exact g5 g hg

/-- `spawn_abort` keeps the invariants. -/
theorem spawnAbort_holds (h : s.Holds) (e : StepBy .spawnAbort s s') : s'.Holds := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  obtain ⟨rfl, ht⟩ := spawnAbort_ok e
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨hk, -, hp⟩ := fits_of_stagedBy h ht
  exact staging_holds h hp hk nofun

/-- `acknowledge` keeps the invariants. -/
theorem acknowledge_holds (h : s.Holds) (e : StepBy .acknowledge s s') : s'.Holds := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  rename_i p
  obtain ⟨⟨_, x⟩, e', rfl⟩ := except_map_ok e
  obtain ⟨k, j, hk, hj, h'⟩ := acknowledge_ok h e'
  have hi : p.slot.toNat < s.records.length := Nat.lt_of_not_le fun hn => by
    simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Record.empty] at hk
  have hm : s.recordAt p ∈ s.records := by
    simp [State.recordAt, List.getD_eq_getElem?_getD, hi]
  have hset := h.2.2.2.2.1.1 _ hi
  obtain ⟨o, -, ho, -⟩ := owner_of_settled hset hk
  have hp : (s.core.objectAt .process p.slot.toNat).isSome = true := ho ▸ rfl
  rcases h' with ⟨q, -, hq, rfl⟩ | ⟨ctx, -, rfl⟩
  · refine written_holds h hp (fun t ht => ?_) ?_ rfl (fun _ => .inl rfl) fun k' hk' => ?_
    · have f1 := h.1.2.2.2.2.2.2.2 _ hm
      have f2 := h.2.2.1 _ hm
      have f3 := h.2.2.2.1 _ hm
      rw [show (s.recordAt p).staged = some t from ht] at f1 f2 f3
      exact ⟨f1, f2, f3⟩
    · rw [PlanLemmas.next_eq hk] at hq
      have hlt := (List.getElem?_eq_some_iff.1 hq).1
      have o1 : (written s p ⟨(s.recordAt p).staged, some { k with step := k.step + 1 }⟩
        s.core.contexts).core = s.core := rfl
      have o2 : (written s p ⟨(s.recordAt p).staged, some { k with step := k.step + 1 }⟩
        s.core.contexts).limits = s.limits := rfl
      have hpl : (⟨(s.recordAt p).staged, some { k with step := k.step + 1 }⟩ : Record).plans
          s.limits = (s.recordAt p).plans s.limits := by
        unfold Record.plans
        rw [hk]
        obtain ⟨_, _, _, _ | _⟩ := k <;> cases (s.recordAt p).staged <;> rfl
      unfold State.cursorSettled at hset ⊢
      simp only [show s.records.getD p.slot.toNat .empty = s.recordAt p from rfl, hk, ho,
        Bool.and_eq_true] at hset
      simp only [getD_written hi, o1, o2, hpl, ho, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hlt, hset.1.2⟩, hset.2⟩
    · exact .inl ⟨_, rfl, by rw [Option.some.inj (hk.symm.trans hk')]⟩
  · have hpair : Paired s.core := ⟨h.1.2.2.2.1 _ (by simp), h.2.2.2.2.2.2.1.1⟩
    have hjl : j < s.core.contexts.length := by
      obtain ⟨⟨u, hu⟩, -⟩ := hpair.of_processOf (hpair.threadOf_iff.1 hj)
      rw [h.1.2.2.2.1 s.core.contexts.length (by simp)]
      exact (slot_of_objectAt hu).2
    refine written_holds h hp nofun ?_ List.length_set (fun i => ?_) fun k' hk' => .inr ?_
    · unfold State.cursorSettled
      simp only [getD_written hi]; rfl
    · by_cases e : i = j
      · exact .inr ⟨k, hk, e ▸ hj⟩
      · exact .inl (getD_set_ne e)
    · obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
      intro i hi
      obtain rfl : j = i := Option.some.inj (hj.symm.trans hi)
      simp [List.getD_eq_getElem?_getD, hjl]

/-! ## The layers below -/

/-- The entries that write neither the object table nor the ledger keep the two layers and the
dispatch as they were. -/
theorem layers_same {e : EntryPoint}
    (he : e ∈ [EntryPoint.spawnBegin, .spawnSegment, .spawnGrant, .spawnAbort, .acknowledge])
    (h : StepBy e s s') : s'.core.caps = s.core.caps ∧ s'.core.ledger = s.core.ledger ∧
      s'.core.dispatch = s.core.dispatch := by
  obtain ⟨c, rfl, h⟩ := h
  cases c <;> simp [Call.entry] at he
  · obtain ⟨_, -, rfl, -⟩ := spawnBegin_ok h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, rfl, -⟩ := spawnSegment_ok h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, rfl, -⟩ := spawnGrant_ok h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := spawnAbort_ok h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨⟨_, x⟩, h', rfl⟩ := except_map_ok h
    unfold State.acknowledge at h'
    dsimp only at h'
    split at h'; · cases h'
    split at h'; rotate_left; · cases h'
    split at h'
    · cases h'; exact ⟨rfl, rfl, rfl⟩
    · have hc : ∀ q x, (s.core.setContext q x).caps = s.core.caps ∧
          (s.core.setContext q x).ledger = s.core.ledger ∧
            (s.core.setContext q x).dispatch = s.core.dispatch := fun q x => by
        rw [setContext_eq]; exact ⟨rfl, rfl, rfl⟩
      split at h' <;> cases h' <;> exact hc _ _

/-- `OthersProject` holds. -/
theorem others_project : OthersProject := fun _ he _ _ h =>
  congrArg Capabilities.Composed.kernel (layers_same he h).1

/-- `OthersProjectLedger` holds. -/
theorem others_projectLedger : OthersProjectLedger := by
  intro e he s s' h
  by_cases hn : e ∈ [EntryPoint.spawnBegin, .spawnSegment, .spawnGrant, .spawnAbort, .acknowledge]
  · exact (layers_same hn h).2
  obtain ⟨c, rfl, h⟩ := h
  cases c <;> simp [Call.entry] at he hn
  all_goals
    obtain ⟨⟨_, _⟩, h1, rfl⟩ := except_map_ok h
    obtain ⟨⟨_, _⟩, h2, h3⟩ := except_map_ok h1
    cases h3
    obtain ⟨_, -, h4⟩ := except_bind_ok.1 h2
    obtain ⟨⟨_, _, _⟩, h5, h6⟩ := except_bind_ok.1 h4
    cases h6
    obtain ⟨_, -, h7⟩ := except_bind_ok.1 h5
    cases h7
    exact ⟨rfl, rfl⟩

end Krepi.Proofs.Creation.StagingLemmas
