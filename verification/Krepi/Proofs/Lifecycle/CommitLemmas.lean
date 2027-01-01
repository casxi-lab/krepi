module

public import Krepi.Proofs.Lifecycle.ReapLemmas
public import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
public import Krepi.Proofs.Vm.OtherLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Creation.OccupyRootLemmas
import Krepi.Proofs.Creation.SpawnTableLemmas
import Krepi.Proofs.Objects.SpawnLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the state after the start of a process

A commit of a creation and the boot of the root both occupy a process slot and a thread slot in the
object table and in the budget ledger, and then run `State.start`.

- `Seated` says what the occupation does to the object table, and `Booked` what it does to the
  ledger. The first comes from a success alone for the boot (`bootRoot_seated`), and for a commit
  from the invariants of the first capabilities with it (`spawnCommit_seated`); the second from a
  success and the invariants of the ledger (`spawn_booked`, `bootRoot_booked`).
- `started` is the explicit state after `State.start`, which a success gives (`start_ok`), and
  `entered_vm` keeps the invariants of the VM component by the occupation and the takes.
- `Entered` is the whole step. `Entered.reads` says what did not move, and `Entered.layers` puts
  `State.LayersHold` together from the invariants of each layer after the step.
- `commit_ok`: a commit that succeeds has made this step after the requeue of the owner.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.CommitLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Kernel ObjectRef ObjectTable Owner Pool Slot)
open Krepi.Spec.Creation.FirstCaps (FirstCapsHold Spawned spawnCommit)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_mapError_ok exc_pure_ok)
open Krepi.Proofs.Creation.OccupyStepLemmas (addUse charge_iff fill fill_slot? resolve_slot?)
open Krepi.Proofs.Lifecycle.EntryLemmas (charged_holds requeueOwner_eq requeued)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas (Gone getD_set)
open Krepi.SpecProperties.Creation (unlinked)
open Krepi.SpecProperties.Lifecycle (named unchained)

/-! ## The object table -/

/-- The object table `t'` is `t` with the free slots of the references `p`, of a process, and `h`,
of its thread, allocated for `o` at their generations. The slot of a process `o` may have another
record, with the same control usage of child processes, and every other slot is as before. -/
structure Seated (t t' : ObjectTable) (p h : ObjectRef) (o : Owner) : Prop where
  caps : t'.caps = t.caps
  first : t'.first = t.first
  number : t.numberNat .process = p.pool.toNat
  process : ∃ x r, t.slot? .process p.slot.toNat = some x ∧ x.isFree = true ∧
    p = ⟨t.number .process, p.slot, x.generation⟩ ∧
      t'.slot? .process p.slot.toNat = some ⟨.allocated o, x.generation, r⟩ ∧
        (r.get .childProcesses).control = 0
  thread : ∃ x, t.slot? .thread h.slot.toNat = some x ∧ x.isFree = true ∧
    h = ⟨t.number .thread, h.slot, x.generation⟩ ∧
      t'.slot? .thread h.slot.toNat = some ⟨.allocated o, x.generation, x.record⟩
  others : ∀ P x, ¬Gone p.slot.toNat h.slot.toNat P x → t'.slot? P x = t.slot? P x ∨
    P = .process ∧ (∃ q, o = .process q ∧ x = q.slot.toNat) ∧ ∃ y r, t.slot? P x = some y ∧
      t'.slot? P x = some { y with record := r } ∧
        (r.get .childProcesses).control = (y.record.get .childProcesses).control

private theorem fill_kept (k : Kernel) (p : Nat) (n : UInt64) :
    (fill k p n).table.caps = k.table.caps ∧ (fill k p n).table.first = k.table.first := by
  unfold fill
  split <;> simp [Kernel.changeHeld]

/-- **The transaction of a commit on the object table**: the child and its thread for the
creator. -/
theorem spawnCommit_seated {c c' : Capabilities.Composed} {q : ObjectRef}
    {a : Creation.FirstCaps.Spawn} {r : Spawned} (hc : FirstCapsHold c)
    (h : spawnCommit c q a = .ok (c', r)) :
    Seated c.kernel.table c'.kernel.table r.child r.thread (.process q) := by
  obtain ⟨k, s1, s2, s3, st⟩ := Creation.SpawnLemmas.spawnCommit_ok hc h
  obtain ⟨-, -, hk⟩ := st.kernel
  have hne := st.occupied.other
  obtain ⟨cs, x, y, p, t, F, ek, e1, e2⟩ := st.occupied.facts
  have hp : r.child.slot = p := congrArg ObjectRef.slot e1
  have ht : r.thread.slot = t := congrArg ObjectRef.slot e2
  have hcs := (resolve_slot? F.live).1
  have hn := Objects.poolOf?_eq_some_iff.1 (Creation.OccupyStepLemmas.choose_poolOf? F.process)
  obtain ⟨o1, o2, -⟩ := Creation.OccupyLemmas.pair_occupies F
  rw [← ek] at o1 o2
  have hs := Creation.OccupyLemmas.pair_slot? F
  rw [← ek, ← hp, ← ht] at hs
  rw [hk]
  refine
    { caps := ((fill_kept _ _ _).1.trans (fill_kept _ _ _).1).trans o1
      first := ((fill_kept _ _ _).2.trans (fill_kept _ _ _).2).trans o2
      number := by rw [hn, e1]
      process := ⟨x, addUse (Creation.OccupyStepLemmas.startRecord c.kernel.table a.shares a.pages)
        .capabilitySlots (UInt64.ofNat (a.initial r.process r.threadHandle).length),
        by rw [hp]; exact F.processVacant, F.processFree, by rw [hp]; exact e1, ?_, rfl⟩
      thread := ⟨y, by rw [ht]; exact F.threadVacant, F.threadFree, by rw [ht]; exact e2, ?_⟩
      others := fun P m hg => ?_ }
  · rw [fill_slot?, ite_eq_left ⟨rfl, rfl⟩, fill_slot?, ite_eq_right fun e => hne e.2, hs,
      ite_eq_left ⟨rfl, rfl⟩]
    rfl
  · have hno : ∀ m n : Nat, ¬(Pool.thread = Pool.process ∧ m = n) := fun _ _ e => nomatch e.1
    rw [fill_slot?, ite_eq_right (hno _ _), fill_slot?, ite_eq_right (hno _ _), hs,
      ite_eq_right (hno _ _), ite_eq_left ⟨rfl, rfl⟩]
    rfl
  · have h1 : ¬(P = .process ∧ m = r.child.slot.toNat) := fun e => hg (.inl e)
    have h2 : ¬(P = .thread ∧ m = r.thread.slot.toNat) := fun e => hg (.inr e)
    rw [fill_slot?, ite_eq_right h1, fill_slot?, hs, ite_eq_right h1, ite_eq_right h2]
    by_cases h3 : P = .process ∧ m = q.slot.toNat
    · rw [ite_eq_left h3, ite_eq_left h3]
      exact .inr ⟨h3.1, ⟨q, rfl, h3.2⟩, cs, _, by rw [h3.1, h3.2]; exact hcs, rfl, rfl⟩
    · rw [ite_eq_right h3, ite_eq_right h3]
      exact .inl rfl

/-- **The transaction of the boot of the root on the object table**, from its success alone. -/
theorem bootRoot_seated {c c' : Capabilities.Composed} {m l n : UInt64} {p h : ObjectRef}
    (e : Creation.FirstCaps.bootRoot c m l n = .ok (c', p, h)) :
    Seated c.kernel.table c'.kernel.table p h .kernel := by
  unfold Creation.FirstCaps.bootRoot at e
  obtain ⟨⟨k, p', h'⟩, e0, e⟩ := exc_bind_ok.1 e
  obtain ⟨⟨s1, _⟩, e1, e⟩ := exc_bind_ok.1 e
  obtain ⟨⟨s2, _⟩, e2, e⟩ := exc_bind_ok.1 e
  obtain ⟨rfl, rfl, rfl⟩ : c'= Capabilities.Composed.after _ s2 ∧ p' = p ∧ h' = h := by
    have := exc_pure_ok.1 e
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2⟩
  obtain ⟨x, y, i, j, F, ek, hp, ht⟩ :=
    Creation.OccupyRootLemmas.occupyRoot_ok (exc_mapError_ok.1 e0)
  have hpi : p'.slot = i := congrArg ObjectRef.slot hp
  have htj : h'.slot = j := congrArg ObjectRef.slot ht
  obtain ⟨⟨v, r, hv, hr, o1⟩, -⟩ := Capabilities.InstallLemmas.installCall_objects e1
  obtain ⟨⟨v', r', hv', hr', o2⟩, -⟩ := Capabilities.InstallLemmas.installCall_objects e2
  have hn := Objects.poolOf?_eq_some_iff.1 (Creation.OccupyStepLemmas.choose_poolOf? F.process)
  obtain ⟨c1, c2, -⟩ := Creation.OccupyRootLemmas.root_occupies (committed := m) F
    (Creation.OccupyRootLemmas.rootRecord c.kernel.table m l n)
  have hs := Creation.OccupyRootLemmas.root_slot? (committed := m) F
    (Creation.OccupyRootLemmas.rootRecord c.kernel.table m l n)
  rw [← ek] at c1 c2 hs
  rw [← hpi, ← htj] at hs
  change k.table.slot? _ _ = _ at hv
  change _ = k.table.setSlot _ _ _ at o1
  have h1 := hs .process p'.slot.toNat
  rw [ite_eq_left ⟨rfl, rfl⟩, hv] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨-, rfl⟩ := charge_iff.1 hr
  obtain ⟨-, rfl⟩ := charge_iff.1 hr'
  rw [o1, Objects.slot?_setSlot_self _ (by rw [hv]; rfl)] at hv'
  obtain rfl := Option.some.inj hv'
  rw [o1, Objects.setSlot_setSlot] at o2
  have hs' := fun P m => (congrArg (·.slot? P m) o2).trans (Objects.slot?_setSlot _ _ _ _ P m)
  simp only [hv, Option.isSome_some, and_true] at hs'
  refine
    { caps := (congrArg (·.caps) o2).trans (by simpa using c1)
      first := (congrArg (·.first) o2).trans (by simpa using c2)
      number := by rw [hn, hp]
      process := ⟨x, _, by rw [hpi]; exact F.processVacant, F.processFree, by rw [hpi]; exact hp,
        (hs' _ _).trans (ite_eq_left ⟨rfl, rfl⟩), rfl⟩
      thread := ⟨y, by rw [htj]; exact F.threadVacant, F.threadFree, by rw [htj]; exact ht,
        (hs' _ _).trans ((ite_eq_right fun e => nomatch e.1).trans ((hs _ _).trans
          ((ite_eq_right fun e => nomatch e.1).trans (ite_eq_left ⟨rfl, rfl⟩))))⟩
      others := fun P m hg => .inl ?_ }
  have h1 : ¬(P = .process ∧ m = p'.slot.toNat) := fun e => hg (.inl e)
  have h2 : ¬(P = .thread ∧ m = h'.slot.toNat) := fun e => hg (.inr e)
  exact (hs' _ _).trans ((ite_eq_right h1).trans ((hs _ _).trans
    ((ite_eq_right h1).trans (ite_eq_right h2))))

section Reads

variable {s s' : State} {p h : ObjectRef} {o : Owner}

/-- What a table with a new process and its thread reads: the references of every slot are those
of before, the two slots had no owner and have `o`, and the process is live. -/
theorem Seated.reads (hT : Seated s.table s'.table p h o) :
    (∀ P, s'.table.capacity P = s.table.capacity P) ∧
      (∀ P x, s'.ownerAt P x = if Gone p.slot.toNat h.slot.toNat P x then some o
        else s.ownerAt P x) ∧
      s'.refAt = s.refAt ∧ (∀ r, s'.live r = (s.live r || r == p)) ∧
      (s.processRef p.slot.toNat = p ∧ p.slot.toNat < s.table.capacity .process ∧
        s.ownerAt .process p.slot.toNat = none) ∧
      (s.threadRef h.slot.toNat = h ∧ h.slot.toNat < s.table.capacity .thread ∧
        s.ownerAt .thread h.slot.toNat = none) := by
  obtain ⟨hc, hf, hn, ⟨x, r, x1, x2, x3, x4, -⟩, ⟨y, y1, y2, y3, y4⟩, hs⟩ := hT
  have hnum : ∀ P, s'.table.numberNat P = s.table.numberNat P := fun P => by
    simp only [ObjectTable.numberNat, hf]
  have ho : ∀ P x, s'.ownerAt P x = if Gone p.slot.toNat h.slot.toNat P x then some o
      else s.ownerAt P x := fun P x => by
    by_cases hg : Gone p.slot.toNat h.slot.toNat P x
    · rw [ite_eq_left hg]
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [State.ownerAt, x4]; rfl
      · rw [State.ownerAt, y4]; rfl
    · rw [ite_eq_right hg]
      rcases hs P x hg with e | ⟨-, -, v, w, e1, e2, -⟩
      · rw [State.ownerAt, State.ownerAt, e]
      · rw [State.ownerAt, State.ownerAt, e1, e2]; rfl
  have hr : s'.refAt = s.refAt := by
    funext P x
    simp only [State.refAt, ObjectTable.number, hnum]
    by_cases hg : Gone p.slot.toNat h.slot.toNat P x
    · rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [x1, x4]; rfl
      · rw [y1, y4]; rfl
    · rcases hs P x hg with e | ⟨-, -, v, w, e1, e2, -⟩
      · rw [e]
      · rw [e1, e2]; rfl
  refine ⟨fun P => by simp only [ObjectTable.capacity, hc], ho, hr, fun r' => ?_,
    ⟨?_, (Objects.slot?_eq_some_iff.1 x1).1, ?_⟩, ⟨?_, (Objects.slot?_eq_some_iff.1 y1).1, ?_⟩⟩
  · rw [live_eq_named, live_eq_named]
    unfold named
    rw [hnum]
    by_cases e : r'.slot.toNat = p.slot.toNat
    · rw [e, x1, x4]
      have hx : x.owner? = none := Objects.owner?_none_of_isFree x2
      simp only [Option.any_some, hx, Option.isSome_none, Bool.false_and, Bool.and_false,
        Bool.false_or]
      rw [Bool.eq_iff_iff]
      simp only [Slot.owner?, Option.isSome_some, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨e1, e2⟩
        rw [x3]
        obtain ⟨a, b, g⟩ := r'
        simp only at e e1 e2
        have h1 : a = p.pool := UInt64.toNat_inj.1 (by rw [e1]; exact hn)
        rw [ObjectRef.mk.injEq]
        exact ⟨h1.trans (congrArg ObjectRef.pool x3), UInt32.toNat_inj.1 e, e2.symm⟩
      · rintro rfl
        exact ⟨hn.symm, (congrArg ObjectRef.generation x3).symm⟩
    · have hg : ¬Gone p.slot.toNat h.slot.toNat .process r'.slot.toNat := fun c =>
        c.elim (fun c => e c.2) fun c => nomatch c.1
      have hrp : (r' == p) = false := beq_false_of_ne fun c => e (by rw [c])
      rw [hrp, Bool.or_false]
      rcases hs _ _ hg with c | ⟨-, -, v, w, c1, c2, -⟩
      · rw [c]
      · rw [c1, c2]; rfl
  · refine Eq.trans ?_ x3.symm
    simp only [State.processRef, State.refAt, x1, UInt32.ofNat_toNat]; rfl
  · rw [State.ownerAt, x1]
    exact Objects.owner?_none_of_isFree x2
  · refine Eq.trans ?_ y3.symm
    simp only [State.threadRef, BudgetLedger.threadRef, y1, UInt32.ofNat_toNat]; rfl
  · rw [State.ownerAt, y1]
    exact Objects.owner?_none_of_isFree y2

end Reads

/-- The entries of a process that is neither the creator nor the child are filled after a commit as
before it. -/
theorem spawnCommit_filled {c c' : Capabilities.Composed} {q : ObjectRef}
    {a : Creation.FirstCaps.Spawn} {r : Spawned} (hc : FirstCapsHold c)
    (h : spawnCommit c q a = .ok (c', r)) {w : ObjectRef} (h1 : w.slot.toNat ≠ q.slot.toNat)
    (h2 : w.slot.toNat ≠ r.child.slot.toNat) (j : Nat) :
    (c'.state.view w j).filled = (c.state.view w j).filled := by
  obtain ⟨k, s1, s2, s3, st⟩ := Creation.SpawnLemmas.spawnCommit_ok hc h
  have key : ∀ (l : List Creation.Grant) (u v : Capabilities.State), u.WellFormed → u.Holds →
      u.alive r.child →
      l.foldlM (fun s g => Creation.FirstCaps.give s q r.child g) u = .ok v →
      (v.entry? w.slot.toNat j).map unlinked = (u.entry? w.slot.toNat j).map unlinked := by
    intro l
    induction l with
    | nil => intro u v _ _ _ e; rw [← Except.ok.inj e]
    | cons g l ih =>
      intro u v hw hh ha e
      rw [List.foldlM_cons] at e
      obtain ⟨m, e1, e2⟩ := exc_bind_ok.1 e
      obtain ⟨-, -, G⟩ := Creation.GiveLemmas.give_ok hw hh ha e1
      refine (ih m v G.wellFormed G.holds (G.grown.alive ha) e2).trans (G.other _ _ fun g _ e => ?_)
      exact h2 e.1
  have h3 := key _ _ _ st.second.wellFormed st.second.holds
    (st.two.2.2.alive st.occupied.childLive) st.grants
  rw [Creation.SpawnTableLemmas.Steps.entry_two st fun e => h1 e.1,
    ← Creation.SpawnTableLemmas.Steps.final st] at h3
  exact Creation.InstallEffectLemmas.unlinked_filled (Creation.InstallEffectLemmas.view_unlinked h3)

/-! ## The ledger -/

/-- The ledger `l'` is `l` with a thread of the owner `o` in the free slot `j`, and with the creator
`u` of it: the other thread slots and creators, every loan and the other sources are as before. The
invariants of the ledger hold of `l'`, and its root is admitted. -/
structure Booked (l l' : BudgetLedger.Composed) (j : Nat) (o : Owner) (u : Option Nat) : Prop where
  keeps : l'.WellFormed ∧ l'.Holds
  root : l'.state.ledger.rootAdmitted = true
  caps : l'.state.table.caps = l.state.table.caps
  first : l'.state.table.first = l.state.table.first
  slot : ∃ x, l.state.table.slot? .thread j = some x ∧
    l'.state.table.slot? .thread j = some ⟨.allocated o, x.generation, x.record⟩
  slots : ∀ x, x ≠ j → l'.state.table.slot? .thread x = l.state.table.slot? .thread x
  lentAt : l'.lentAt = l.lentAt
  creatorAt : ∀ x, l'.creatorAt x = if x = j then u else l.creatorAt x
  source : ∀ x, x ≠ j → (l'.state.recordAt x).source = (l.state.recordAt x).source

private theorem occupyThread_kept {t t' : ObjectTable} {i : UInt32} {o : Owner} {r : ObjectRef}
    (h : BudgetLedger.occupyThread t i o = .ok (t', r)) :
    t'.caps = t.caps ∧ t'.first = t.first := by
  unfold BudgetLedger.occupyThread at h
  split at h
  · cases h
  · obtain ⟨⟨_, _, _⟩, -, h⟩ := exc_bind_ok.1 h
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp

private theorem resolve_slot {l : BudgetLedger.State} {r : ObjectRef} {i : Nat}
    (h : l.resolve r = .ok i) : i = r.slot.toNat := by
  unfold BudgetLedger.State.resolve at h
  split at h
  · exact (Except.ok.inj h).symm
  · cases h

/-- **The admission of the thread of a child in the ledger.** -/
theorem spawn_booked {l l' : BudgetLedger.Composed} {q : ObjectRef} {i : UInt32} {o : Owner}
    {k e : BudgetLedger.Class} {a : BudgetLedger.PerClass UInt64} {now : UInt64}
    (hw : l.WellFormed) (hh : l.Holds) (hr : l.state.ledger.rootAdmitted = true)
    (h : l.spawn q i o k a e now = .ok l') :
    Booked l l' i.toNat o (some q.slot.toNat) := by
  have ha : l.apply (.spawn q i o k a e now) = some (.ok l') := by
    simp only [BudgetLedger.Composed.apply, hr, ↓reduceIte, h]
  have hk := BudgetLedger.spawn_step_keeps hw hh ha
  obtain ⟨t, d, s, h1, h2, -, rfl⟩ := BudgetLedger.spawn_apply_ok ha
  obtain ⟨c1, c2⟩ := occupyThread_kept h1
  obtain ⟨x, x1, -, -, -, x5, x6, rfl⟩ := BudgetLedger.occupyThread_ok h1
  obtain ⟨-, ci, di, -, e2, -, rfl⟩ := BudgetLedger.admit_ok h2
  obtain rfl := resolve_slot e2
  refine ⟨hk, hr, c1, c2, ⟨x, x1, x6⟩, x5, rfl, fun y => getD_set _ ?_ _ _ y, fun y hy => ?_⟩
  · rw [hw.2.1]
    exact (Objects.slot?_eq_some_iff.1 x1).1
  · refine (congrArg BudgetLedger.Record.source
      (BudgetLedger.recordAt_setRecord_ne _ _ hy)).trans ?_
    rw [BudgetLedger.recordAt_setRecord]
    split
    · next e => rw [e.1]; rfl
    · rfl

/-- **The admission of the thread of the root in the ledger**, which has no creator. -/
theorem bootRoot_booked {l l' : BudgetLedger.Composed} {i : UInt32} {now : UInt64}
    (hw : l.WellFormed) (hh : l.Holds) (hr : l.state.ledger.rootAdmitted = false)
    (hc : l.creatorAt i.toNat = none) (h : l.bootRoot i now = .ok l') :
    Booked l l' i.toNat .kernel none := by
  have ha : l.apply (.bootRoot i now) = some (.ok l') := by
    simp only [BudgetLedger.Composed.apply, hr, Bool.false_eq_true, ↓reduceIte, h]
  have hk := BudgetLedger.bootRoot_step_keeps hw hh ha
  obtain ⟨t, d, s, h1, h2, rfl⟩ := BudgetLedger.bootRoot_apply_ok ha
  obtain ⟨c1, c2⟩ := occupyThread_kept h1
  obtain ⟨x, x1, -, -, -, x5, x6, rfl⟩ := BudgetLedger.occupyThread_ok h1
  obtain ⟨di, e2, -, rfl⟩ := BudgetLedger.admitRoot_ok h2
  obtain rfl := resolve_slot e2
  refine ⟨hk, rfl, c1, c2, ⟨x, x1, x6⟩, x5, rfl, fun y => ?_, fun y hy =>
    congrArg BudgetLedger.Record.source (BudgetLedger.recordAt_setRecord_ne _ _ hy)⟩
  split
  · next e => rw [e]; exact hc
  · rfl

/-! ## The start -/

/-- The state after `State.start` with the ASID of index `a`. -/
def started (s : State) (p h : ObjectRef) (o : Owner) (x : Vm.Space) (e k : UInt64) (a : Nat) :
    State :=
  let g := (s.asids.getD a default).generation + 1
  { s with
    processes := (s.init p o).processes
    homes := s.homes.set h.slot.toNat (some p)
    threads := s.threads.set h.slot.toNat { Ipc.ThreadSlot.fresh with run := .ready }
    waiting := s.waiting.set h.slot.toNat { Waits.ThreadSlot.fresh with context := .new e k }
    pool := { s.pool with
      stack := s.pool.stack.drop x.untaken
      chains := s.pool.chains.modify p.slot.toNat
        ((s.pool.stack.take x.untaken).reverse.map (⟨·, .loaded⟩) ++ ·) }
    spaces := s.spaces.set p.slot.toNat { x with untaken := 0 }
    asids := s.asids.set a ⟨true, g⟩
    addressSpaces := s.addressSpaces.set p.slot.toNat (some ⟨a + 1, g⟩) }

/-- `State.init` reads and writes the records alone. -/
theorem init_over {s t : State} (h : t.processes = s.processes) (p : ObjectRef) (o : Owner) :
    t.init p o = { t with processes := (s.init p o).processes } := by
  cases o with
  | kernel => simp only [State.init, State.modifyRecord, h]
  | process q =>
    have e : (t.modifyRecord p.slot.toNat fun _ => .new).recordAt q.slot.toNat =
        (s.modifyRecord p.slot.toNat fun _ => .new).recordAt q.slot.toNat := by
      simp only [State.recordAt, State.modifyRecord, h]
    simp only [State.init, State.link, e]
    split <;> simp only [State.modifyRecord, h]

/-- `State.init` keeps the number of the records. -/
theorem init_length (s : State) (p : ObjectRef) (o : Owner) :
    (s.init p o).processes.length = s.processes.length := by
  cases o with
  | kernel => simp [State.init, State.modifyRecord]
  | process q =>
    simp only [State.init, State.link]
    split <;> simp [State.modifyRecord]

private theorem takes_ok {p : ObjectRef} {s' : State} : ∀ (l : List Nat) (s : State),
    l.foldlM (fun s _ => s.takePage p) s = .ok s' →
      l.length ≤ s.pool.stack.length ∧
      s' = { s with
        pool := { s.pool with
          stack := s.pool.stack.drop l.length
          chains := s.pool.chains.modify p.slot.toNat
            ((s.pool.stack.take l.length).reverse.map (⟨·, .loaded⟩) ++ ·) }
        spaces := s.spaces.modify p.slot.toNat
          fun x => { x with untaken := x.untaken - l.length } } ∧
      (s.vm.Holds → s.vm.Running p → (s.vm.spaceAt p.slot.toNat).head.inFlight = false →
        l.length ≤ (s.vm.spaceAt p.slot.toNat).untaken → s'.vm.Holds) := by
  intro l
  induction l with
  | nil =>
    intro s h
    obtain rfl := Except.ok.inj h
    refine ⟨Nat.zero_le _, ?_, fun h _ _ _ => h⟩
    have e1 : ∀ l : List (List Vm.Holding), l.modify p.slot.toNat ([] ++ ·) = l :=
      fun l => List.modify_id _ l
    have e2 : ∀ l : List Vm.Space, l.modify p.slot.toNat
        (fun x => { x with untaken := x.untaken - 0 }) = l := fun l => List.modify_id _ l
    simp only [List.length_nil, List.drop_zero, List.take_zero, List.reverse_nil, List.map_nil, e1,
      e2]
  | cons b l ih =>
    intro s h
    rw [List.foldlM_cons] at h
    obtain ⟨m, h1, h2⟩ := exc_bind_ok.1 h
    unfold State.takePage at h1
    cases hv : s.vm.take p with
    | error e => rw [hv] at h1; cases h1
    | ok g =>
      rw [hv] at h1
      obtain rfl := Except.ok.inj h1
      obtain ⟨i, hi, f, rest, hf, rfl⟩ := Vm.OperationLemmas.take_iff.1 hv
      obtain rfl : p.slot.toNat = i := by
        unfold Vm.State.resolve at hi
        split at hi
        · exact Except.ok.inj hi
        · cases hi
      obtain ⟨g1, g2, g3⟩ := ih _ h2
      have hf : s.pool.stack = f :: rest := hf
      refine ⟨?_, ?_, fun hh hr hc hu => ?_⟩
      · rw [hf]
        exact Nat.succ_le_succ g1
      · rw [g2, hf]
        simp only [State.putVm, Vm.OperationLemmas.takeState, Vm.State.changeSpace, State.vm,
          List.modify_modify_eq, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
          List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · congr 2
          funext c
          simp
        · congr 1
          funext x
          simp only [Function.comp_apply, Nat.sub_sub, Nat.add_comm]
      · have hp : 0 < (s.vm.spaceAt p.slot.toNat).untaken := Nat.lt_of_lt_of_le (Nat.succ_pos _) hu
        have hn := Vm.OperationLemmas.take_holds hh ⟨hr, hc, hp⟩ hv
        have ho := (Vm.OperationLemmas.take_ok hh hv).1
        have hs := (Vm.OperationLemmas.takeState_slot hh ho f rest).1
        have hsp := congrArg Vm.Space.untaken hs
        refine g3 hn ⟨hr.1, ?_⟩ ?_ ?_
        · exact (congrArg Vm.Space.reset hs).trans hr.2
        · exact (congrArg (·.head.inFlight) hs).trans hc
        · refine Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (Nat.le_refl _))
          refine Nat.le_trans ?_ (Nat.le_of_eq hsp.symm)
          exact Nat.le_sub_of_add_le hu

/-- **What a start that succeeds has done**, from the success alone. The takes keep the invariants
of the VM component when the new space satisfies them. -/
theorem start_ok {s s' : State} {p h : ObjectRef} {o : Owner} {x : Vm.Space} {e k : UInt64}
    (hs : s.start p h o x e k = .ok s') : ∃ a, s.chooseAsid = .ok a ∧
      x.untaken ≤ s.pool.stack.length ∧ s' = started s p h o x e k a ∧
      (({ s.vm with spaces := s.spaces.set p.slot.toNat x } : Vm.State).Holds → s.live p = true →
        p.slot.toNat < s.spaces.length → x.reset = false → x.head.inFlight = false →
          s'.vm.Holds) := by
  unfold State.start at hs
  obtain ⟨a, ha, hs⟩ := exc_bind_ok.1 hs
  obtain ⟨m, h1, h2⟩ := exc_bind_ok.1 hs
  obtain rfl := exc_pure_ok.1 h2
  obtain ⟨g1, g2, g3⟩ := takes_ok _ _ h1
  rw [List.length_range] at g1 g2 g3
  refine ⟨a, ha, g1, ?_, fun hh hl hi hr hc => ?_⟩
  · rw [g2]
    have e1 : (s.spaces.set p.slot.toNat x).modify p.slot.toNat
        (fun y => { y with untaken := y.untaken - x.untaken }) =
          s.spaces.set p.slot.toNat { x with untaken := 0 } := by
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_modify, List.getElem?_set]
      split
      · split <;> simp
      · cases s.spaces[j]? <;> rfl
    simp only [e1]
    exact (init_over (s := s) (by rfl) p o).trans (by rfl)
  · have hsp : (s.spaces.set p.slot.toNat x).getD p.slot.toNat .empty = x := by
      rw [getD_set _ hi, ite_eq_left rfl]
    have hm : m.vm.Holds := by
      refine g3 hh ⟨?_, ?_⟩ ?_ ?_
      · change (Vm.State.resolve s.vm p).isOk = true
        unfold State.live at hl
        unfold Vm.State.resolve
        change (match s.table.resolve p .process with | .ok _ => _ | .error _ => _ :
          Except Vm.Error Nat).isOk = true
        cases hq : s.table.resolve p .process with
        | error e => rw [hq] at hl; exact absurd hl (by simp [Waits.isOk])
        | ok _ => rfl
      · exact (congrArg Vm.Space.reset hsp).trans hr
      · exact (congrArg (·.head.inFlight) hsp).trans hc
      · exact Nat.le_of_eq (congrArg Vm.Space.untaken hsp).symm
    rw [init_over (s := m) rfl p o]
    exact hm

/-- The occupation of a process slot by a step `a` of the objects component keeps the invariants
of the VM component, with the space that the step creates. -/
theorem vm_seated {s : State} {p h : ObjectRef} {o : Owner} {k : Kernel} {a : Objects.Action}
    (hv : s.vm.Holds) (hk : s.caps.kernel.apply a = some (.ok k)) (ha : s.vm.admits a = true)
    (hT : Seated s.table k.table p h o) :
    ({ s.vm with kernel := k, spaces := s.spaces.set p.slot.toNat (.created a) } :
      Vm.State).Holds := by
  have r := hT.reads (s' := { s with caps := { s.caps with kernel := k } })
  obtain ⟨-, ho, -, -, ⟨-, -, hf⟩, -⟩ := r
  have hoc : ∀ (z : State) x, z.vm.occupied x = z.occupied .process x := fun z x => by
    simp only [Vm.State.occupied, State.occupied, State.ownerAt]
    change (z.table.slot? .process x).any _ = _
    cases z.table.slot? .process x <;> rfl
  have hsp : s.spaces.mapIdx (s.vm.spaceAfter a k) =
      s.spaces.set p.slot.toNat (.created a) := by
    refine List.ext_getElem? fun x => ?_
    rw [List.getElem?_mapIdx, List.getElem?_set]
    have e1 : s.vm.occupied x = s.occupied .process x := hoc s x
    have e2 : ({ s.vm with kernel := k } : Vm.State).occupied x =
        (decide (x = p.slot.toNat) || s.occupied .process x) := by
      refine (hoc { s with caps := { s.caps with kernel := k } } x).trans ?_
      simp only [State.occupied, ho, Gone, true_and, reduceCtorEq, false_and, or_false]
      by_cases e : x = p.slot.toNat <;> simp [e]
    by_cases e : p.slot.toNat = x
    · subst e
      have e3 : s.occupied .process p.slot.toNat = false := by rw [State.occupied, hf]; rfl
      rw [ite_eq_left rfl]
      cases hx : s.spaces[p.slot.toNat]? with
      | none => rw [ite_eq_right (Nat.not_lt.2 (List.getElem?_eq_none_iff.1 hx))]; rfl
      | some y =>
        rw [ite_eq_left (List.getElem?_eq_some_iff.1 hx).1]
        simp only [Option.map_some, Vm.State.spaceAfter, e1, e2, e3, decide_true, Bool.true_or]
    · rw [ite_eq_right e]
      have e3 : decide (x = p.slot.toNat) = false := decide_eq_false fun c => e c.symm
      cases hx : s.spaces[x]? with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Vm.State.spaceAfter, e1, e2, e3, Bool.false_or]
        cases s.occupied .process x <;> rfl
  refine Vm.OtherLemmas.other_holds hv ⟨.kernel a, ?_⟩
  simp only [Vm.State.other, show s.vm.kernel.apply a = _ from hk, ha, ↓reduceIte]
  exact congrArg (fun l => some ({ s.vm with kernel := k, spaces := l } : Vm.State)) hsp

/-! ## What did not move -/

/-- The thread that created the thread of a process of the owner `o`. -/
def creatorOf (s : State) : Owner → Option Nat
  | .process q => s.threadOf q
  | .kernel => none

/-- The step from `s` to `s'` that puts the process `p` with its thread `h` into the state for the
owner `o`: the occupation in the two layers, and `State.start`. -/
structure Entered (s s' : State) (p h : ObjectRef) (o : Owner) : Prop where
  table : Seated s.table s'.table p h o
  ledger : Booked s.ledger s'.ledger h.slot.toNat o (creatorOf s o)
  owner : ∀ q, o = .process q → s.alive q = true
  start : ∃ x e k a, s.chooseAsid = .ok a ∧ x.reset = false ∧
    s' = { started s p h o x e k a with
      caps := s'.caps, ledger := s'.ledger, staged := s'.staged }
  staged : s'.staged.length = s.staged.length ∧
    ∀ y, s.staged.getD y false = false → s'.staged.getD y false = false
  filled : ∀ w : ObjectRef, w.slot.toNat ≠ p.slot.toNat →
    (∀ q, o = .process q → w.slot.toNat ≠ q.slot.toNat) →
      ∀ j, (s'.caps.state.view w j).filled = (s.caps.state.view w j).filled

/-- What the state after the entry of the process `p` with its thread `h` reads as before, and what
it reads in the two slots. -/
structure Enters (s s' : State) (p h : ObjectRef) (o : Owner) : Prop where
  capacity : ∀ P, s'.table.capacity P = s.table.capacity P
  slots : s'.caps.state.slots = s.caps.state.slots
  ownerAt : ∀ P x, s'.ownerAt P x = if Gone p.slot.toNat h.slot.toNat P x then some o
    else s.ownerAt P x
  refAt : s'.refAt = s.refAt
  live : ∀ r, s'.live r = (s.live r || r == p)
  process : s.processRef p.slot.toNat = p ∧ p.slot.toNat < s.table.capacity .process ∧
    s.ownerAt .process p.slot.toNat = none
  thread : s.threadRef h.slot.toNat = h ∧ h.slot.toNat < s.table.capacity .thread ∧
    s.ownerAt .thread h.slot.toNat = none
  homeAt : ∀ x, s'.homeAt x = if x = h.slot.toNat then some p else s.homeAt x
  threadOf : ∀ r, s'.threadOf r = if r = p then some h.slot.toNat else s.threadOf r
  length : s'.processes.length = s.processes.length
  record : unchained (s'.recordAt p.slot.toNat) = .new
  records : ∀ x, x ≠ p.slot.toNat → unchained (s'.recordAt x) = unchained (s.recordAt x)
  free : ∀ x, x ≠ p.slot.toNat → s.occupied .process x = false → s'.recordAt x = s.recordAt x
  shaped : ∀ r ∈ s'.processes, s'.recordShaped r = true
  idle : ∀ x < s.table.capacity .process, x ≠ p.slot.toNat → (s.recordAt x).state ≠ .alive →
    (s'.recordAt x).firstChild = (s.recordAt x).firstChild ∧ s'.usageAt x = s.usageAt x ∧
      ∀ j, (s'.caps.state.view (s.processRef x) j).filled =
        (s.caps.state.view (s.processRef x) j).filled
  rows : ∀ x, x ≠ h.slot.toNat → s'.ipc.threadAt x = s.ipc.threadAt x ∧
    s'.waits.threadAt x = s.waits.threadAt x
  row : s'.ipc.threadAt h.slot.toNat = { Ipc.ThreadSlot.fresh with run := .ready }
  queue : ∀ k, ∀ c ∈ s'.ipc.queue k, c ∈ s.ipc.queue k
  space : (s'.spaceAt p.slot.toNat).reset = false ∧ ∀ x, x ≠ p.slot.toNat →
    s'.spaceAt x = s.spaceAt x ∧ s'.pool.chainAt x = s.pool.chainAt x

private theorem findIdx?_set {p : ObjectRef} : ∀ (l : List (Option ObjectRef)) (j : Nat)
    (_ : j < l.length) (_ : l.getD j none = none) (_ : ∀ x, l.getD x none ≠ some p)
    (r : ObjectRef), (l.set j (some p)).findIdx? (· == some r) =
      if r = p then some j else l.findIdx? (· == some r)
  | [], _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _, h, _, r => by
    obtain rfl : a = none := by simpa using h
    by_cases e : r = p
    · simp [List.findIdx?_cons, e]
    · simp [List.findIdx?_cons, e, Ne.symm e]
  | a :: l, j + 1, hj, h, hn, r => by
    have ih := findIdx?_set l j (by simpa using hj) (by simpa using h)
      (fun x => by simpa using hn (x + 1)) r
    have ha : a ≠ some p := by simpa using hn 0
    rw [List.set_cons_succ, List.findIdx?_cons, List.findIdx?_cons, ih]
    by_cases e : r = p
    · simp [e, ha]
    · simp [e]

private theorem queueFrom_sub {a b : Ipc.State} {t : Nat}
    (h : ∀ c, c ≠ t → b.waitAt c = a.waitAt c) (ht : (b.waitAt t).next = none) :
    ∀ (n : Nat) (x : Option Nat), ∀ c ∈ b.queueFrom n x, c ∈ a.queueFrom n x
  | 0, _, _, hc => hc
  | n + 1, none, _, hc => hc
  | n + 1, some d, c, hc => by
    have e : ∀ z : Ipc.State, z.queueFrom (n + 1) (some d) =
      d :: z.queueFrom n (z.waitAt d).next := fun _ => rfl
    rw [e, List.mem_cons] at hc ⊢
    rcases hc with hc | hc
    · exact .inl hc
    · by_cases hd : d = t
      · rw [hd, ht] at hc
        cases n <;> cases hc
      · rw [h d hd] at hc
        exact .inr (queueFrom_sub h ht n _ c hc)

/-- The records after `init`: that of the new process, and in each other one at most links changed,
to slots of the pool; those of a slot without a process not at all, and the first child only of the
owner. -/
private theorem init_records {s : State} {p : ObjectRef} {o : Owner} (hw : s.WellFormed)
    (hc : s.ChildrenLinked) (hi : p.slot.toNat < s.table.capacity .process)
    (hf : s.ownerAt .process p.slot.toNat = none) (ho : ∀ q, o = .process q → s.live q = true) :
    unchained ((s.init p o).recordAt p.slot.toNat) = .new ∧
    (∀ x, x ≠ p.slot.toNat →
      unchained ((s.init p o).recordAt x) = unchained (s.recordAt x) ∧
      (s.occupied .process x = false → (s.init p o).recordAt x = s.recordAt x) ∧
      ((∀ q, o = .process q → x ≠ q.slot.toNat) →
        ((s.init p o).recordAt x).firstChild = (s.recordAt x).firstChild)) ∧
    ∀ x < s.table.capacity .process, s.recordShaped ((s.init p o).recordAt x) = true := by
  have hlen := ChainLemmas.processes_length hw
  have hsh : ∀ x < s.table.capacity .process, s.recordShaped (s.recordAt x) = true := fun x hx => by
    refine hw.2.1 _ ?_
    simp only [State.recordAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen.symm ▸ hx), Option.getD_some]
    exact List.getElem_mem _
  cases o with
  | kernel =>
    have e : ∀ x, (s.init p .kernel).recordAt x =
        if x = p.slot.toNat then .new else s.recordAt x := fun x =>
      recordAt_modifyRecord (hlen.symm ▸ hi) (fun _ => .new) x
    refine ⟨by rw [e, ite_eq_left rfl]; rfl, fun x hx => ?_, fun x hx => ?_⟩
    · rw [e, ite_eq_right hx]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [e]
      split
      · simp [State.recordShaped, Record.new, noWatches]
      · exact hsh x hx
  | process q =>
    obtain ⟨-, hq, hoq⟩ := processRef_of_live (ho q rfl)
    have hlk := hc _ hq hoq
    have hmem : ∀ y ∈ s.childrenAt q.slot.toNat, y < s.table.capacity .process ∧
        s.occupied .process y = true := fun y hy =>
      ⟨ChainLemmas.childrenAt_lt hw hy,
        occupied_iff.2 ⟨_, (ChainLemmas.owner_of_child hw hc hy).2⟩⟩
    have hno : s.occupied .process p.slot.toNat = false := by rw [State.occupied, hf]; rfl
    have hne : p.slot.toNat ≠ q.slot.toNat := fun e => by rw [e, hoq] at hno; cases hno
    obtain ⟨h1, h2⟩ := ChainLemmas.init_recordAt (s := s) (r := p) (w := q) rfl rfl
      (ChainLemmas.chained_of_linked hq hlk) hne
      (fun hm => by rw [(hmem _ hm).2] at hno; cases hno) (by rw [hlen]; exact hi)
      (by rw [hlen]; exact hq) (fun y hy => by rw [hlen]; exact (hmem y hy).1)
    have hlast : ∀ y, (s.childrenAt q.slot.toNat).getLast? = some y →
        y < s.table.capacity .process ∧ s.occupied .process y = true := fun y hy =>
      hmem y (List.mem_of_getLast? hy)
    have lt : ∀ {u : Option Nat}, (∀ y, u = some y → y < s.table.capacity .process) →
        u.all (· < s.table.capacity .process) = true := fun {u} hu => by
      cases u with
      | none => rfl
      | some y => simpa using hu y rfl
    have hfirst : ∀ y, (s.childrenAt q.slot.toNat ++ [p.slot.toNat]).head? = some y →
        y < s.table.capacity .process := fun y hy => by
      rcases List.mem_append.1 (List.mem_of_head? hy) with h | h
      · exact (hmem y h).1
      · rw [List.mem_singleton.1 h]; exact hi
    refine ⟨by rw [h1]; rfl, fun x hx => ?_, fun x hx => ?_⟩
    · rw [h2 x hx]
      refine ⟨rfl, fun hfree => ?_, fun hn => ite_eq_right (hn q rfl)⟩
      have n1 : x ≠ q.slot.toNat := fun e => by rw [e, hoq] at hfree; cases hfree
      have n2 : (s.childrenAt q.slot.toNat).getLast? ≠ some x := fun e => by
        rw [(hlast x e).2] at hfree; cases hfree
      simp only [n1, n2, ↓reduceIte]
    · by_cases e : x = p.slot.toNat
      · rw [e, h1]
        have := lt fun y hy => (hlast y hy).1
        simp only [State.recordShaped, Record.new, noWatches, List.all_cons, this]
        simp
      · have h := hsh x hx
        rw [h2 x e]
        simp only [State.recordShaped, Bool.and_eq_true, List.all_cons, List.all_nil,
          Bool.and_true] at h ⊢
        obtain ⟨g1, g2, g3, g4, g5⟩ := h
        refine ⟨g1, ?_, ?_, g4, ?_⟩ <;> split
        · exact lt hfirst
        · exact g2
        · exact lt fun y hy => Option.some.inj hy ▸ hi
        · exact g3
        · exact lt fun y hy => Option.some.inj hy ▸ hi
        · exact g5

/-- **What the entry of a process leaves is as before**, and what its two slots read after it. -/
theorem Entered.reads {s s' : State} {p h : ObjectRef} {o : Owner} (hE : Entered s s' p h o)
    (hw : s.WellFormed) (hp : s.ThreadsPaired) (hc : s.ChildrenLinked) : Enters s s' p h o := by
  obtain ⟨hT, -, ho, ⟨x, e, k, a, -, hx, hs⟩, -, hfill⟩ := hE
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hT.reads
  obtain ⟨⟨w1, w2, -, -, -, w6, w7, w8, -, -⟩, -⟩ := id hw
  have hlive : ∀ q, o = .process q → s.live q = true := fun q hq => by
    have := ho q hq
    rw [State.alive, Bool.and_eq_true] at this
    exact this.1
  obtain ⟨i1, i2, i3⟩ := init_records hw hc r5.2.1 r5.2.2 hlive
  have hslots : s'.caps.state.slots = s.caps.state.slots :=
    congrArg (fun c => c.record.capabilitySlots.toNat) hT.caps
  have hrec : s'.recordAt = (s.init p o).recordAt := by rw [hs]; rfl
  have hsh : s'.recordShaped = s.recordShaped := by
    have e1 : s'.registrationShaped = s.registrationShaped := by
      funext w
      simp only [State.registrationShaped, ObjectTable.number, ObjectTable.numberNat, hT.first, r1]
    have e2 : s'.cursorWithin = s.cursorWithin := by
      funext p
      unfold State.cursorWithin
      simp only [r1, hslots]
    funext r
    simp only [State.recordShaped, e1, e2, r1]
  have hlen : s'.processes.length = s.processes.length := by
    rw [hs]
    exact init_length s p o
  have hj : s.homeAt h.slot.toNat = none := by
    cases hh : s.homeAt h.slot.toNat with
    | none => rfl
    | some r =>
      have := (home_unique hw hp hh).2.2.2.2.1
      rw [State.occupied, r6.2.2] at this
      cases this
  have hnp : ∀ x, s.homeAt x ≠ some p := fun x hx => by
    have := (processRef_of_live (home_unique hw hp hx).2.2.2.1).2.2
    rw [State.occupied, r5.2.2] at this
    cases this
  have hrow : ∀ x, s'.ipc.threadAt x = if x = h.slot.toNat then
      { Ipc.ThreadSlot.fresh with run := .ready } else s.ipc.threadAt x := fun x => by
    rw [hs]
    exact getD_set _ (by rw [w7]; exact r6.2.1) _ _ x
  refine
    { capacity := r1, slots := hslots, ownerAt := r2, refAt := r3, live := r4, process := r5
      thread := r6
      homeAt := fun x => by
        rw [hs]
        exact getD_set _ (by rw [w6]; exact r6.2.1) _ _ x
      threadOf := fun r => by
        rw [hs]
        exact findIdx?_set _ _ (by rw [w6]; exact r6.2.1) hj hnp r
      length := hlen
      record := by rw [hrec]; exact i1
      records := fun x hx => by rw [hrec]; exact (i2 x hx).1
      free := fun x hx hf => by rw [hrec]; exact (i2 x hx).2.1 hf
      shaped := fun r hr => ?_
      idle := fun x hl hx hn => ?_
      rows := fun x hx => ⟨(hrow x).trans (ite_eq_right hx), ?_⟩
      row := (hrow _).trans (ite_eq_left rfl)
      queue := fun k => ?_
      space := ⟨?_, fun x hx => ⟨?_, ?_⟩⟩ }
  · obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.1 hr
    have := i3 y (w1 ▸ hlen ▸ hy)
    rwa [← hrec, ← hsh, State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
      Option.getD_some] at this
  · have hq : ∀ q, o = .process q → x ≠ q.slot.toNat := fun q hq e => by
      have := ho q hq
      simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at this
      exact hn (e ▸ this.2)
    refine ⟨by rw [hrec]; exact (i2 x hx).2.2 hq, ?_, fun j => ?_⟩
    · have hg : ¬Gone p.slot.toNat h.slot.toNat .process x := by simp [Gone, hx]
      rcases hT.others .process x hg with e | ⟨-, ⟨q, e1, e2⟩, -⟩
      · funext y
        rw [State.usageAt, State.usageAt, e]
      · exact absurd e2 (hq q e1)
    · have hsl : (s.processRef x).slot.toNat = x := refAt_slot hl
      exact hfill _ (by rw [hsl]; exact hx) (fun q e => by rw [hsl]; exact hq q e) j
  · rw [hs]
    exact (getD_set _ (by rw [w8]; exact r6.2.1) _ _ x).trans (ite_eq_right hx)
  · have h1 : s'.ipc.threadCapacity = s.ipc.threadCapacity := r1 .thread
    have h2 : s'.ipc.endpointAt k = s.ipc.endpointAt k := by rw [hs]; rfl
    unfold Ipc.State.queue
    rw [h1, h2]
    exact queueFrom_sub (fun c hc => congrArg Ipc.ThreadSlot.wait ((hrow c).trans
      (ite_eq_right hc))) (congrArg (·.wait.next) ((hrow _).trans (ite_eq_left rfl))) _ _
  · rw [hs]
    refine (congrArg Vm.Space.reset ((getD_set _ (by rw [w2]; exact r5.2.1) _ _ _).trans
      (ite_eq_left rfl))).trans ?_
    exact hx
  · rw [hs]
    exact (getD_set _ (by rw [w2]; exact r5.2.1) _ _ x).trans (ite_eq_right hx)
  · rw [hs]
    simp only [started, Vm.Pool.chainAt, List.getD_eq_getElem?_getD,
      List.getElem?_modify_ne _ _ (Ne.symm hx)]

/-! ## The layers below -/

/-- The invariants of the VM component after the entry of a process by the step `a` of the objects
component. -/
theorem entered_vm {s s' : State} {c : Capabilities.Composed} {l : BudgetLedger.Composed}
    {p h : ObjectRef} {o : Owner} {a : Objects.Action} {e k : UInt64} (hv : s.vm.Holds)
    (hk : s.caps.kernel.apply a = some (.ok c.kernel)) (ha : s.vm.admits a = true)
    (hT : Seated s.table c.kernel.table p h o)
    (hl : s.spaces.length = s.table.capacity .process) (hr : (Vm.Space.created a).reset = false)
    (hn : (Vm.Space.created a).head.inFlight = false)
    (hs : { s with caps := c, ledger := l }.start p h o (.created a) e k = .ok s') :
    s'.vm.Holds := by
  have r := hT.reads (s' := { s with caps := c, ledger := l })
  obtain ⟨b, -, -, -, hh⟩ := start_ok hs
  refine hh (vm_seated (s := s) hv hk ha hT) ?_ (by rw [hl]; exact r.2.2.2.2.1.2.1) hr hn
  rw [r.2.2.2.1, beq_self_eq_true, Bool.or_true]

/-- The layers below after the entry of a process, from the invariants of each of them. -/
theorem Entered.layers {s s' : State} {p h : ObjectRef} {o : Owner} (hE : Entered s s' p h o)
    (hc : Creation.FirstCaps.Holds s'.caps) (hk : s'.caps.kernel.WellFormed ∧ s'.caps.kernel.Holds)
    (hb : s'.caps.kernel.booted = true) (hv : s'.vm.Holds)
    (h0 : ∀ i < s.table.capacity .process, ((s.table.slot? .process i).all fun slot =>
      (slot.record.get .childProcesses).control == 0) = true) : s'.LayersHold := by
  refine ⟨hc, hk, hE.ledger.keeps, hv, hb, hE.ledger.root, fun i hi => ?_⟩
  rw [hE.table.reads.1] at hi
  have h1 := h0 i hi
  by_cases e : i = p.slot.toNat
  · obtain ⟨x, r, -, -, -, h2, h3⟩ := hE.table.process
    rw [e, h2]
    simp [h3]
  · rcases hE.table.others .process i (by simp [Gone, e]) with h2 | ⟨-, -, y, r, h2, h3, h4⟩
    · rw [h2]; exact h1
    · rw [h2] at h1
      rw [h3]
      simpa [h4] using h1

/-! ## The commit -/

/-- What a commit has run on the state `z` after the requeue of the owner. -/
structure Committed (z s' : State) (c : Ipc.Party) (a : Commit) (now : UInt64) (r : Spawned) :
    Prop where
  caps : spawnCommit z.caps c.process a.spawn = .ok (s'.caps, r)
  ledger : z.ledger.spawn c.thread r.thread.slot (.process c.process) a.cls a.amounts a.ceiling
    now = .ok s'.ledger
  state : ∃ b, z.chooseAsid = .ok b ∧ a.spawn.pages.toNat ≤ z.pool.stack.length ∧
    s' = { started z r.child r.thread (.process c.process)
        (.created (.spawn c.process a.spawn.shares a.spawn.pages 0 false)) a.entry a.stack b with
      caps := s'.caps, ledger := s'.ledger, staged := z.staged.set c.process.slot.toNat false }

/-- **What a commit that succeeds has done**: after the requeue of the owner it has put the child
with its thread into the state, and the layers below hold. -/
theorem commit_ok {s s' : State} {c : Ipc.Party} {a : Commit} {now : UInt64} {r : Spawned}
    (hs : s.Holds) (hr : s.Running c) (h : s.commit c a now = .ok (s', r)) :
    (requeued s c.thread now).Holds ∧ Committed (requeued s c.thread now) s' c a now r ∧
      Entered (requeued s c.thread now) s' r.child r.thread (.process c.process) ∧
      s'.LayersHold := by
  obtain ⟨hq, hch⟩ := requeueOwner_eq hs hr now
  have hz := charged_holds hs hch
  unfold State.commit at h
  dsimp only at h
  rw [hq] at h
  obtain ⟨d, -, -, -, hth, -, htc, -, -, -⟩ := running_thread hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hr
  have hal : (requeued s c.thread now).alive c.process = true := hr.1
  have hto : (requeued s c.thread now).threadOf c.process = some c.thread.slot.toNat := by
    rw [hth]; exact htc
  generalize requeued s c.thread now = z at *
  obtain ⟨_, hz0, h⟩ := exc_bind_ok.1 h
  obtain rfl := Except.ok.inj hz0
  obtain ⟨⟨k, r'⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨l, h2, h⟩ := exc_bind_ok.1 h
  obtain ⟨m, h3, h⟩ := exc_bind_ok.1 h
  have h := exc_pure_ok.1 h
  rw [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have h1 := exc_mapError_ok.1 h1
  have h2 := exc_mapError_ok.1 h2
  obtain ⟨b, hb, hn, he, -⟩ := start_ok h3
  have hL := hz.2.2.2.2.2.2.2.2.2.2.2
  have hT := spawnCommit_seated hL.1.1 h1
  have hst : m = { started z r'.child r'.thread (.process c.process)
      (.created (.spawn c.process a.spawn.shares a.spawn.pages 0 false)) a.entry a.stack b with
        caps := k, ledger := l } := by
    rw [he]
    unfold started
    rw [init_over (s := z) (t := { z with caps := k, ledger := l }) rfl]
  have hmc : m.caps = k := by rw [hst]
  have hml : m.ledger = l := by rw [hst]
  have hms : m.staged = z.staged := by rw [hst]; rfl
  have hE : Entered z { m with staged := m.staged.set c.process.slot.toNat false } r'.child
      r'.thread (.process c.process) :=
    { table := by rw [← hmc] at hT; exact hT
      ledger := by
        have := spawn_booked hL.2.2.1.1 hL.2.2.1.2 hL.2.2.2.2.2.1 h2
        rw [← hml, ← hto] at this
        exact this
      owner := fun q e => by cases e; exact hal
      start := ⟨_, _, _, b, hb, rfl, by
        rw [hst]⟩
      staged := by
        refine ⟨by simp [hms], fun y hy => ?_⟩
        rw [← hms] at hy
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at hy ⊢
        split
        · split <;> rfl
        · exact hy
      filled := fun w h1' h2' j => by
        have := spawnCommit_filled hL.1.1 h1 (h2' _ rfl) h1' j
        rw [← hmc] at this
        exact this }
  obtain ⟨hk, -⟩ := Creation.SpawnLemmas.spawnCommit_projects hL.1.1 hL.2.2.2.2.1 h1
  have hkh := Objects.spawn_holds hL.2.1.1 hL.2.1.2 hk
  refine ⟨hz, ⟨by rw [← hmc] at h1; exact h1, by rw [← hml] at h2; exact h2, b, hb, hn, ?_⟩, hE,
    hE.layers ?_ ?_ ?_ ?_ hL.2.2.2.2.2.2⟩
  · rw [hst]
    rfl
  · have := Creation.SpawnLemmas.spawnCommit_keeps hL.1 h1
    rw [← hmc] at this
    exact this
  · rw [← hmc] at hkh
    exact hkh
  · rw [← hmc] at hk
    exact (Vm.KernelLemmas.spawn_effect hL.2.1.1 hk).2.1.booted
  · have := entered_vm hL.2.2.2.1 hk rfl hT hz.1.1.2.1 rfl rfl h3
    exact this

end Krepi.Proofs.Lifecycle.CommitLemmas
