module

public import Krepi.SpecProperties.Lifecycle.AlignCreation
public import Krepi.Proofs.Lifecycle.CommitLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.Lifecycle.ChainLemmas
import Krepi.Proofs.Lifecycle.OwnerLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a creation writes what the creation component writes

- `commit_matches`: a commit against the transaction, the start and the link of the creation
  component, and the steps of the ledger.
- `boot_matches`: the boot of the root against the start alone, from its success alone.
- `isAlive_matches`: `is_alive` against the predicate of the creation component.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.InitMatchLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_mapError_ok)
open Krepi.Proofs.Lifecycle.CommitLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas (requeueOwner_eq requeued)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas (Gone getD_set ledger_live)

variable {s s' : State} {c : Creation.Core} {p h : ObjectRef} {o : Owner}

/-! ## The start -/

/-- `State.init` makes the new process alive and changes no other state. -/
private theorem init_states (s : State) (p : ObjectRef) (o : Owner) :
    (s.init p o).processes.map (·.state == .alive) =
      (s.processes.map (·.state == .alive)).set p.slot.toNat true := by
  have h1 : ∀ (l : List Record) (j : Nat) (f : Record → Record), (∀ r, (f r).state = r.state) →
      (l.modify j f).map (·.state == .alive) = l.map (·.state == .alive) := fun l j f hf => by
    refine List.ext_getElem? fun x => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases l[x]? with
    | none => rfl
    | some r => by_cases e : j = x <;> simp [e, hf]
  have h2 : (s.processes.modify p.slot.toNat fun _ => .new).map (·.state == .alive) =
      (s.processes.map (·.state == .alive)).set p.slot.toNat true := by
    refine List.ext_getElem? fun x => ?_
    simp only [List.getElem?_map, List.getElem?_modify, List.getElem?_set, List.length_map]
    by_cases e : p.slot.toNat = x
    · by_cases hx : x < s.processes.length
      · simp [e, hx, Record.new]
      · simp [e, hx]
    · simp [e]
  cases o with
  | kernel => exact h2
  | process q =>
    simp only [State.init, State.link]
    split <;> simp only [State.modifyRecord] <;> rw [h1, h1, h1, h2] <;> intro _ <;> rfl

/-- `Core.start` abstracts `State.start` but for the links. -/
private theorem start_abstracts {x : Vm.Space} {e k : UInt64} {a : Nat} (hc : Abstracts c s)
    (hs : ∃ u v w, s' = { started s p h o x e k a with caps := u, ledger := v, staged := w }) :
    (c.start p h a).alive = s'.processes.map (·.state == .alive) ∧
      (c.start p h a).processOf = s'.homes ∧
      (c.start p h a).asids = s'.asids.map (fun a => ⟨a.held, a.generation⟩) ∧
      (c.start p h a).spaces =
        s'.addressSpaces.map (·.map fun x => ⟨x.asid, x.generation⟩) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hc
  obtain ⟨_, _, _, rfl⟩ := hs
  have hg : (c.asids.getD a default).generation = (s.asids.getD a default).generation := by
    rw [h4]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s.asids[a]? <;> rfl
  refine ⟨?_, by rw [Creation.Core.start, h3]; rfl, ?_, ?_⟩
  · exact (congrArg (·.set p.slot.toNat true) h2).trans (init_states s p o).symm
  · simp only [Creation.Core.start, started, hg]
    rw [h4, List.map_set]
  · simp only [Creation.Core.start, started, hg]
    rw [h5, List.map_set]
    rfl

/-! ## The commit -/

/-- `Core.linkChild` abstracts the links that `State.init` writes. -/
private theorem link_abstracts {q : ObjectRef} (hs : s.Holds)
    (hc : c.links = s.processes.map linksOf)
    (hi : p.slot.toNat < s.table.capacity .process)
    (hf : s.occupied .process p.slot.toNat = false)
    (ho : s.occupied .process q.slot.toNat = true) :
    (c.linkChild q.slot.toNat p.slot.toNat).links =
      (s.init p (.process q)).processes.map linksOf := by
  have hw := hs.1
  have hq := occupied_lt ho
  have hlen := ChainLemmas.processes_length hw
  have hch := ChainLemmas.chained_of_linked hq (hs.2.2.2.1 _ hq ho)
  have hmem : ∀ y ∈ s.childrenAt q.slot.toNat, y ≠ p.slot.toNat ∧ y ≠ q.slot.toNat := fun y hy => by
    have h1 := (ChainLemmas.owner_of_child hw hs.2.2.2.1 hy).2
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, ChainLemmas.free_iff.1 hf] at h1; cases h1
    · rw [e] at h1
      exact OwnerLemmas.not_self_owner hs.2.2.2.2.1 h1 (refAt_slot hq)
  have hne : p.slot.toNat ≠ q.slot.toNat := fun e => by rw [e, ho] at hf; cases hf
  obtain ⟨h1, h2⟩ := ChainLemmas.init_recordAt (s := s) (r := p) (w := q) rfl rfl hch hne
    (fun hm => (hmem _ hm).1 rfl) (hlen ▸ hi) (hlen ▸ hq)
    (fun y hy => hlen ▸ ChainLemmas.childrenAt_lt hw hy)
  have hat : ∀ (t : State) (x : Nat), x < t.processes.length →
      (t.processes.map linksOf)[x]? = some (linksOf (t.recordAt x)) := fun t x hx => by
    simp [State.recordAt, List.getD_eq_getElem?_getD, hx]
  have hown : c.linksAt q.slot.toNat = linksOf (s.recordAt q.slot.toNat) := by
    rw [Creation.Core.linksAt, hc, List.getD_eq_getElem?_getD, hat s _ (hlen ▸ hq)]; rfl
  have hl := init_length s p (.process q)
  refine List.ext_getElem? fun x => ?_
  by_cases hx : x < s.processes.length
  · rw [hat _ x (hl ▸ hx)]
    have h3 : ((c.links.set p.slot.toNat
        ⟨none, none, (s.childrenAt q.slot.toNat).getLast?, none⟩))[x]? =
        some (if x = p.slot.toNat then ⟨none, none, (s.childrenAt q.slot.toNat).getLast?, none⟩
          else linksOf (s.recordAt x)) := by
      rw [List.getElem?_set, hc, List.length_map, hat s x hx]
      by_cases e : x = p.slot.toNat
      · simp [← e, hx]
      · simp [e, Ne.symm e]
    have h4 : (linksOf (s.recordAt q.slot.toNat)).last = (s.childrenAt q.slot.toNat).getLast? :=
      hch.last
    have h5 : (linksOf (s.recordAt q.slot.toNat)).first = (s.childrenAt q.slot.toNat).head? :=
      hch.first
    simp only [Creation.Core.linkChild, hown, h4, h5]
    by_cases e : x = q.slot.toNat
    · subst e
      rw [List.getElem?_set_self (by split <;> simpa [hc] using hx), h2 _ (Ne.symm hne)]
      have h6 : (s.childrenAt q.slot.toNat).getLast? ≠ some q.slot.toNat := fun e =>
        (hmem _ (List.mem_of_getLast? e)).2 rfl
      simp [linksOf, h6, List.head?_append]
    · rw [List.getElem?_set_ne (Ne.symm e)]
      cases hz : (s.childrenAt q.slot.toNat).getLast? with
      | none =>
        rw [hz] at h3
        refine h3.trans (congrArg some ?_)
        by_cases e' : x = p.slot.toNat
        · rw [e', h1, hz]; simp [linksOf, Record.new]
        · rw [h2 x e', hz]; simp [linksOf, e, e']
      | some y =>
        rw [hz] at h3
        have h7 := (hmem y (List.mem_of_getLast? hz)).1
        rw [List.getElem?_modify, h3]
        change some _ = some _
        refine congrArg some ?_
        by_cases e' : x = p.slot.toNat
        · rw [e', h1, hz]; simp [linksOf, Record.new, h7]
        · rw [h2 x e', hz]
          by_cases e'' : y = x <;> simp [linksOf, e, e', e'']
  · have e : ((s.init p (.process q)).processes.map linksOf)[x]? = none :=
      List.getElem?_eq_none (by simpa [hl] using Nat.le_of_not_lt hx)
    rw [e]
    refine List.getElem?_eq_none ?_
    simp only [Creation.Core.linkChild]
    split <;> simpa [hc] using Nat.le_of_not_lt hx

/-- **The first part of `InitMatchesCreation`**, for a commit that succeeds. -/
theorem commit_matches {r : Ipc.Party} {a : Commit} {now : UInt64}
    {new : Creation.FirstCaps.Spawned} (hs : s.Holds) (hp : s.Permits (.init r a now))
    (h : s.commit r a now = .ok (s', new)) (hc : Abstracts c s) :
    let charged := s.dispatch.toList.filter (·.owner == r.thread)
    let l : List BudgetLedger.Action := charged.map (fun d =>
        .account (.charge (s.threadRef d.thread) d.owner d.since now)) ++
      [.spawn r.thread new.thread.slot (.process r.process) a.cls a.amounts a.ceiling now]
    (∀ x ∈ s'.spaces, x.untaken = 0) ∧
      Creation.FirstCaps.spawnCommit s.caps r.process a.spawn = .ok (s'.caps, new) ∧
      (ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now) ∧
      startsAlone s s' a r.process.slot.toNat new.child.slot.toNat new.thread.slot.toNat ∧
      ∃ asid, (s.asids[asid]?).any (!·.held) = true ∧
        Abstracts ((c.start new.child new.thread asid).linkChild r.process.slot.toNat
          new.child.slot.toNat) s' := by
  obtain ⟨hz, ⟨k1, k2, b, hb, -, hst⟩, hE, -⟩ := commit_ok hs hp.1 h
  have hr := hE.reads hz.1 hz.2.2.2.2.2.2.2.2.2.2.1 hz.2.2.2.1
  have hq := hE.owner _ rfl
  rw [State.alive, Bool.and_eq_true] at hq
  have hqo := (processRef_of_live hq.1).2.2
  obtain ⟨hch, hch'⟩ := (requeueOwner_eq hs hp.1 now).2.source, hE.ledger.source
  have hsp : s'.spaces = s.spaces.set new.child.slot.toNat { Vm.Space.empty with tables := 1 } := by
    rw [hst]; rfl
  refine ⟨fun x hx => ?_, k1, ?_, ⟨hr.row, ?_, hr.record, ?_, by rw [hst]; rfl, by rw [hst]; rfl,
    hr.rows, fun j hj => ⟨hr.records j hj, hr.space.2 j hj⟩, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl⟩, b, ?_, ?_⟩
  · rw [hsp] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact (hp.2.2 x hx).2
    · rfl
  · have hpa := hs.2.2.2.2.2.2.2.2.2.2.1
    have hl := hs.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨d, hd, -, hct, -, hh, hu, -, -, -⟩ := running_thread hs.1 hpa hp.1
    have hsa : (requeued s r.thread now).ledger.apply (.spawn r.thread new.thread.slot
        (.process r.process) a.cls a.amounts a.ceiling now) = some (.ok s'.ledger) := by
      have := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [BudgetLedger.Composed.apply, this, ↓reduceIte, k2]
    have hdis : s'.dispatch = (requeued s r.thread now).dispatch := by rw [hst]; rfl
    have hne : d.thread ≠ new.thread.slot.toNat := fun e => by
      have h1 := (home_unique hs.1 hpa hh).2.2.2.2.1
      have h2 : s.ownerAt .thread new.thread.slot.toNat = none := hr.thread.2.2
      rw [e, State.occupied, h2] at h1; cases h1
    have hco : s'.ipc.contextOwner d.thread = s.ipc.contextOwner d.thread := by
      have e1 := (hch' _ hne).trans (hch d.thread)
      have e2 : s'.threadRef d.thread = s.threadRef d.thread :=
        congrFun (congrFun hr.refAt .thread) _
      unfold Ipc.State.contextOwner
      rw [show s'.ipc.ledger = s'.ledger from rfl, e1, show s.ipc.ledger = s.ledger from rfl,
        show s'.ipc.threadRef d.thread = s'.threadRef d.thread from rfl, e2]
      rfl
    rw [hdis]
    simp only [requeued, hd] at hsa ⊢
    cases hb : (d.owner == r.thread) with
    | false =>
      simp only [Option.filter, hb, Bool.false_eq_true, ↓reduceIte] at hsa
      simp [ledgerAfter, hsa, dispatchAfter, hd, hb]
      exact fun e => absurd (beq_iff_eq.2 e) (by rw [hb]; decide)
    | true =>
      have hn : Creation.LedgerLemmas.Live s.ledger (s.threadRef d.thread) :=
        ledger_live hpa.2.2 ((named_eq (k := .thread) rfl _).symm.trans (named_refAt (q := .thread)
          hl.2.1.1.1 (home_unique hs.1 hpa hh).2.2.2.2.1))
      have hno : Creation.LedgerLemmas.Live s.ledger d.owner := by
        rw [beq_iff_eq.1 hb, hct]; exact hn
      have hch := Creation.LedgerLemmas.charge_apply hn hno d.since now hl.2.2.2.2.2.1
      simp only [Option.filter, hb, ↓reduceIte] at hsa
      simp [ledgerAfter, hsa, dispatchAfter, hd, hb, hch, hco]
      exact fun e => absurd (beq_iff_eq.1 hb) e
  · rw [hst]
    exact (getD_set _ (by
      rw [show (requeued s r.thread now).waiting.length = _ from hz.1.1.2.2.2.2.2.2.2.1]
      exact hr.thread.2.1) _ _ _).trans (ite_eq_left rfl)
  · rw [State.spaceAt, hsp]
    exact (getD_set _ (by rw [hs.1.1.2.1]; exact hr.process.2.1) _ _ _).trans (ite_eq_left rfl)
  · unfold State.chooseAsid at hb
    split at hb
    · next i hi =>
      obtain rfl := Except.ok.inj hb
      obtain ⟨hi1, hi2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      have hi1 : i < s.asids.length := hi1
      have hi2 : (!s.asids[i].held && _) = true := hi2
      rw [List.getElem?_eq_getElem hi1]
      exact (Bool.and_eq_true _ _ ▸ hi2).1
    · cases hb
  · obtain ⟨h2, h3, h4, h5⟩ := start_abstracts (s := requeued s r.thread now) hc ⟨_, _, _, hst⟩
    refine ⟨?_, h2, h3, h4, h5⟩
    rw [link_abstracts (s := s) hs (c := c.start new.child new.thread b) hc.1 hr.process.2.1
      (ChainLemmas.free_iff.2 hr.process.2.2) hqo, hst]
    exact congrArg (List.map linksOf) (congrArg State.processes
      (init_over (s := s) (t := requeued s r.thread now) rfl new.child (.process r.process))).symm

/-! ## The boot -/

/-- **The second part of `InitMatchesCreation`**, for a boot that succeeds: nothing is asked of the
object table or of the tables of capabilities. -/
theorem boot_matches {t : ObjectTable} {tables : List (List Capabilities.Entry)}
    {l : BudgetLedger.Ledger} {config : Vm.Config} {base : UInt64} {bounds : Context.Bounds}
    {a : Root} {now : UInt64} (h : (State.before t tables l config base bounds).boot a now = .ok s)
    (hc : Abstracts c (State.before t tables l config base bounds)) :
    (∀ x ∈ s.spaces, x.untaken = 0) ∧
      ∃ root thread, s.live root = true ∧ s.ownerAt .process root.slot.toNat = some .kernel ∧
        s.homeAt thread.slot.toNat = some root ∧ Abstracts (c.start root thread 0) s := by
  unfold State.boot at h
  obtain ⟨⟨k, p, q⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨m, -, h⟩ := exc_bind_ok.1 h
  have hT := bootRoot_seated (exc_mapError_ok.1 h1)
  obtain ⟨b, hb, -, he, -⟩ := start_ok h
  have hsk : s.caps = k := by rw [he]; rfl
  rw [← hsk] at hT
  have r := hT.reads (s := State.before t tables l config base bounds) (s' := s)
  have hb0 : b = 0 := by
    have hb : ((match (List.replicate (t.capacity .process) (⟨false, 0⟩ : AsidSlot)).findIdx?
      fun a => !a.held && a.generation.toNat < 2 ^ 64 - 1 with
      | some i => .ok i
      | none => .error (.broken .addressSpace)) : Except Krepi.Spec.Lifecycle.Error Nat) =
        .ok b := hb
    cases hn : t.capacity .process with
    | zero => rw [hn] at hb; cases hb
    | succ n =>
      rw [hn, List.replicate_succ, List.findIdx?_cons, ite_eq_left (by decide)] at hb
      exact (Except.ok.inj hb).symm
  subst hb0
  obtain ⟨g2, g3, g4, g5⟩ := start_abstracts (o := .kernel) hc ⟨k, m, _, he⟩
  refine ⟨fun x hx => ?_, p, q, ?_, ?_, ?_, ?_, g2, g3, g4, g5⟩
  · rw [he] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · rw [List.eq_of_mem_replicate hx]; rfl
    · rfl
  · rw [r.2.2.2.1, beq_self_eq_true, Bool.or_true]
  · rw [r.2.1, ite_eq_left (.inl ⟨rfl, rfl⟩)]
  · rw [he]
    exact (getD_set _ (by rw [State.before, List.length_replicate]; exact r.2.2.2.2.2.2.1) _ _
      _).trans (ite_eq_left rfl)
  · refine hc.1.trans ?_
    rw [he]
    refine List.ext_getElem? fun x => ?_
    simp only [started, State.init, State.modifyRecord, State.before, List.getElem?_map,
      List.getElem?_modify, List.getElem?_replicate]
    split
    · by_cases e : p.slot.toNat = x <;> simp [e, linksOf, Record.new, Record.cleared]
    · rfl

/-! ## `is_alive` -/

/-- **`IsAliveMatchesCreation`**, which needs the abstraction alone. -/
theorem isAlive_matches (hc : Abstracts c s) (ht : c.table = s.table) :
    (∀ p : ObjectRef, s.isAlive p = c.isAlive p) ∧
      ∀ t < s.table.capacity .thread, c.threadAlive (s.threadRef t) = s.schedulable t := by
  have h1 : ∀ p : ObjectRef, s.isAlive p = c.isAlive p := fun p => by
    unfold State.isAlive State.alive State.live Creation.Core.isAlive
    rw [ht, hc.2.1]
    congr 1
    simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s.processes[p.slot.toNat]? <;> rfl
  refine ⟨h1, fun t ht' => ?_⟩
  have h2 : (s.threadRef t).slot.toNat = t := refAt_slot (q := .thread) ht'
  rw [Creation.Core.threadAlive, hc.2.2.1, h2, State.schedulable, State.homeAt]
  cases s.homes.getD t none with
  | none => rfl
  | some p => exact (h1 p).symm

end Krepi.Proofs.Lifecycle.InitMatchLemmas
