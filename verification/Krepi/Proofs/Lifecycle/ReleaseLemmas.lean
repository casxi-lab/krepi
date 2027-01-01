module

public import Krepi.Proofs.Lifecycle.ReapLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Creation.OtherLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants after the release of a dead process

`release_holds`: the release of a dead process by its owner keeps the twelve invariants. Each is
read off `Reads`, what the release leaves as it was; the layers below keep theirs by one step each.
The entry `reap` is a requeue and a release (`reap_run`, `ran_of_reap`), so it keeps them too
(`reap_holds`); a destruction that finds a dead child runs the release alone.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReleaseLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Item ObjectRef Owner Pool Slot)
open Krepi.Proofs.Lifecycle.EntryLemmas (Charged charged_holds lookup_ok requeueOwner_eq requeued)
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas
open Krepi.SpecProperties.Lifecycle (named unchained)

variable {s s' : State} {i t u : Nat} {q : ObjectRef} {now : UInt64}

/-- A release that succeeds is the one that `release_total` evaluates. -/
theorem reaped_of_release (hs : s.Holds) (hd : (s.recordAt i).state = .dead)
    (ho : s.ownerAt .process i = some (.process q))
    (h : s.release i q.slot.toNat now = .ok s') : ∃ t u, Reaped s s' i t u q now := by
  obtain ⟨t, u, s₁, h₁, hr⟩ := release_total hs hd ho now
  obtain rfl := Except.ok.inj (h₁.symm.trans h)
  exact ⟨t, u, hr⟩

section Invariants

private theorem occupied_reaped (r : Reads s s' i t) (P : Pool) (x : Nat) :
    s'.occupied P x = true ↔ ¬Gone i t P x ∧ s.occupied P x = true := by
  simp only [State.occupied, r.ownerAt]
  by_cases h : Gone i t P x <;> simp [h]

private theorem gone_process {x : Nat} : Gone i t .process x ↔ x = i := by simp [Gone]

private theorem gone_thread {x : Nat} : Gone i t .thread x ↔ x = t := by simp [Gone]

private theorem gone_other {P : Pool} (h1 : P ≠ .process) (h2 : P ≠ .thread) (x : Nat) :
    ¬Gone i t P x := by simp [Gone, h1, h2]

private theorem capacity_reaped (r : Reads s s' i t) (P : Pool) :
    s'.table.capacity P = s.table.capacity P := by
  simp only [Objects.ObjectTable.capacity, r.caps]

/-- No process is owned by the released one. -/
private theorem owner_slot_ne (hs : s.Holds) (hf : Found s i t u q) {x : Nat} {r : ObjectRef}
    (ho : s.ownerAt .process x = some (.process r)) : r.slot.toNat ≠ i := fun e => by
  have hr := (processRef_of_live (OwnerLemmas.live_owner hs.2.2.2.2.1 ho)).1
  rw [e] at hr
  have hl := hs.2.2.2.1 i (occupied_lt hf.process) hf.process
  have hx := (ChainLemmas.mem_childrenAt hs.1 hl).2 (ho.trans (by rw [hr]))
  rw [ChainLemmas.childrenAt_of_first hf.childless] at hx
  exact nomatch hx

private theorem mem_processes (r : Reads s s' i t) (hl : s'.processes.length = s.processes.length)
    {y : Record} (hy : y ∈ s'.processes) :
    y = .cleared ∨ ∃ x, x ≠ i ∧ y = s'.recordAt x ∧ s.recordAt x ∈ s.processes := by
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hy
  have e : ∀ {z : State} {x : Nat} (h : x < z.processes.length), z.processes[x] = z.recordAt x :=
    fun h => by simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [e hx]
  by_cases hi : x = i
  · exact .inl (by rw [hi, r.cleared])
  · exact .inr ⟨x, hi, rfl, by rw [← e (hl ▸ hx)]; exact List.getElem_mem _⟩

private theorem wellFormed_reaped (hs : s.Holds) (h : Reaped s s' i t u q now)
    (r : Reads s s' i t) : s'.WellFormed := by
  obtain ⟨⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hsh, hfree, hn, he⟩, -⟩ := hs
  have hc := capacity_reaped r
  have hlen : s'.processes.length = s.processes.length := by
    rw [h.state]; simp [unlink_length]
  refine ⟨⟨by rw [hlen, hc, l1], ?_⟩, fun y hy => ?_, fun x hx ho => ?_, fun k hk ho => ?_,
    fun k hk ho => ?_⟩
  · simp only [hc]
    rw [h.state]
    simp [l2, l3, l4, l5, l6, l7, l8, l9, l10]
  · rcases mem_processes r hlen hy with rfl | ⟨x, hx, rfl, hm⟩
    · simp [State.recordShaped, Record.cleared, Record.new, noWatches]
    · exact r.shaped x hx (hsh _ hm)
  · rw [hc] at hx
    by_cases e : x = i
    · refine ⟨by rw [e, r.cleared], ?_⟩
      rw [h.state, e]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set, ↓reduceIte]
      split <;> rfl
    · have hox : s.occupied .process x = false := by
        cases hox : s.occupied .process x with
        | false => rfl
        | true => rw [(occupied_reaped r _ x).2 ⟨by simpa [Gone] using e, hox⟩] at ho; cases ho
      obtain ⟨h1, h2⟩ := hfree x hx hox
      refine ⟨(r.free x e hox).trans h1, ?_⟩
      rw [h.state]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using h2
  · rw [hc] at hk
    have e : s'.waits.notificationAt k = s.waits.notificationAt k := by rw [h.state]; rfl
    rw [e]
    refine hn k hk ?_
    cases hox : s.occupied .notification k with
    | false => rfl
    | true =>
      rw [(occupied_reaped r _ k).2 ⟨gone_other (by decide) (by decide) k, hox⟩] at ho; cases ho
  · rw [hc] at hk
    have e : s'.ipc.endpointAt k = s.ipc.endpointAt k := by rw [h.state]; rfl
    rw [e, he k hk ((occupied_reaped r _ k).1 ho).2]
    simp only [Objects.ObjectTable.number, Objects.ObjectTable.numberNat, r.first]

private theorem acyclic_reaped (hs : s.Holds) (hf : Found s i t u q) (r : Reads s s' i t) :
    s'.OwnersAcyclic := by
  have ho : ∀ x, x ≠ i → s'.ownerAt .process x = s.ownerAt .process x := fun x hx =>
    (r.ownerAt .process x).trans (ite_eq_right (by rwa [gone_process]))
  obtain ⟨h1, h2⟩ := hs.2.2.2.2.1
  refine ⟨fun x hx hox => ?_, ?_⟩
  · obtain ⟨hg, hox⟩ := (occupied_reaped r _ x).1 hox
    rw [capacity_reaped r] at hx ⊢
    rw [OwnerLemmas.reachesKernel_congr (P := (· ≠ i)) (fun y hy => ⟨ho y hy, fun w hw => ?_⟩) _
      (by rwa [gone_process] at hg)]
    · exact h1 x hx hox
    · have hw := owner_slot_ne hs hf hw
      exact ⟨by rw [r.live, bne_iff_ne.2 hw, Bool.and_true], fun _ => hw⟩
  · rw [capacity_reaped r, ← h2]
    refine congrArg List.length (List.filter_congr fun x _ => ?_)
    by_cases hx : x = i
    · rw [hx, hf.owner, r.ownerAt, ite_eq_left (gone_process.2 rfl)]
      rfl
    · rw [ho x hx]

private theorem removed_reaped (hs : s.Holds) (h : Reaped s s' i t u q now) (r : Reads s s' i t) :
    s'.ThreadsRemoved := by
  intro x hx p hp ha
  rw [Option.mem_def, r.homeAt] at hp
  by_cases e : x = t
  · simp [e] at hp
  · rw [ite_eq_right e] at hp
    rw [capacity_reaped r] at hx
    rw [r.alive] at ha
    have := hs.2.2.2.2.2.1 x hx p hp ha
    have e1 : s'.isCurrent x = s.isCurrent x := by rw [h.state]; rfl
    have e2 : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k := fun k => by rw [h.state]; rfl
    simpa only [State.removed, Waits.State.waitAt, Ipc.State.waitAt, Ipc.State.replyAt,
      r.waits x e, r.threads x e, e1, e2, r.queue, capacity_reaped r] using this

/-- The thread of a process that stays is not that of the released one. -/
private theorem thread_ne (hf : Found s i t u q) {x y : Nat}
    (hx : x < s.table.capacity .process) (e : x ≠ i) (hy : s.threadOf (s.processRef x) = some y) :
    y ≠ t := fun e' => by
  have h1 := (threadOf_some hy).2
  rw [e', hf.home] at h1
  exact e (ChainLemmas.processRef_inj (occupied_lt hf.process) hx (Option.some.inj h1)).symm

private theorem swept_reaped (hs : s.Holds) (h : Reaped s s' i t u q now) (r : Reads s s' i t) :
    s'.Swept := by
  intro x hx ho
  obtain ⟨hg, ho⟩ := (occupied_reaped r _ x).1 ho
  have hx' := hx
  rw [capacity_reaped r] at hx
  have hxi : x ≠ i := by rwa [gone_process] at hg
  obtain ⟨⟨g2, g3, g4, g5⟩, g6, g9, g11⟩ := hs.2.2.2.2.2.2.1 x hx ho
  obtain ⟨-, hst, hpa, -⟩ := fields_of_unchained (r.records x hxi)
  have hp : s'.processRef x = s.processRef x := r.refAt .process x hg
  have hth : s'.threadOf (s.processRef x) = s.threadOf (s.processRef x) := r.threadOf _ fun e =>
    hxi (ChainLemmas.processRef_inj hx (occupied_lt h.found.process) e)
  have hown : ∀ P k, s.owns (s.processRef x) P k = false →
      s'.owns (s.processRef x) P k = false := fun P k hk => by
    rw [State.owns, r.ownerAt]
    split
    · rfl
    · exact hk
  have hend : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k := fun k => by rw [h.state]; rfl
  have hview : s'.caps.state.view = s.caps.state.view := by
    funext p j
    simp only [Capabilities.State.view, Capabilities.State.entry?, Capabilities.Composed.state,
      h.tables]
  have hslots : s'.caps.state.slots = s.caps.state.slots :=
    congrArg (fun c => c.record.capabilitySlots.toNat) r.caps
  have hcap := capacity_reaped r
  unfold State.scansSwept State.stagesSwept
  simp only [hst, hpa, hp, hth, hcap, hview, hslots, hend, r.lentAt]
  refine ⟨⟨fun k hk hk' => hown _ _ (g2 k hk hk'), fun k hk hk' hok y hy hb => ?_,
    fun k hk hk' => hown _ _ (g4 k hk hk'), g5⟩, fun h6 y hy => ?_, fun h9 => ?_, fun h11 => ?_⟩
  · have hyt := thread_ne h.found hx hxi hy
    have hr : s'.threadRef y = s.threadRef y := r.refAt .thread y (by rwa [gone_thread])
    have hd := g3 k hk hk' ((occupied_reaped r _ k).1 hok).2 y hy (hb.trans hr)
    have hre := r.refAt .endpoint k (gone_other (by decide) (by decide) k)
    simp only [State.drainedAt, hend, hcap, hre, Bool.and_eq_true, List.all_eq_true] at hd ⊢
    refine ⟨hd.1, fun z hz => ?_⟩
    by_cases e : z = t
    · rw [e, r.endedCall]
      rfl
    · simpa only [Ipc.State.waitAt, Ipc.State.replyAt, r.threads z e] using hd.2 z hz
  · have hyt := thread_ne h.found hx hxi hy
    simpa only [Ipc.State.replyAt, r.threads y hyt, r.source y hyt] using g6 h6 y hy
  · rw [r.spaceAt, ite_eq_right hxi, show s'.pool = s.pool by rw [h.state]]
    exact g9 h9
  · obtain ⟨h1, h2, h3⟩ := g11 h11
    obtain ⟨c1, c2⟩ := r.childless x hxi h1
    refine ⟨c1, by rw [c2]; exact h2, fun y hy => ⟨(h3 y hy).1, fun z hz => ?_⟩⟩
    rw [r.creatorAt]
    split
    · exact fun e => nomatch e
    · exact (h3 y hy).2 z hz

private theorem spaces_reaped (hs : s.Holds) (h : Reaped s s' i t u q now) (r : Reads s s' i t) :
    s'.SpacesMatch ∧ s'.PlansSettled := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨h1, h2⟩, h10, -⟩ := hs
  have hc := capacity_reaped r
  have ha : s'.addressSpaces = s.addressSpaces := by rw [h.state]
  have hb : s'.asids = s.asids := by rw [h.state]
  refine ⟨⟨fun x hx => ?_, by rw [ha, hb, hc]; exact h2⟩, fun x hx ho => ?_⟩
  · rw [hc] at hx
    have hm := h1 x hx
    unfold State.spaceMatched at hm ⊢
    rw [ha, hb]
    by_cases e : x = i
    · rw [e] at hm ⊢
      have ho : s'.occupied .process i = false := ChainLemmas.free_iff.2
        ((r.ownerAt _ _).trans (ite_eq_left (gone_process.2 rfl)))
      cases hx : s.addressSpaces.getD i none with
      | none => simp [ho]
      | some y => rw [hx] at hm; simp [Record.stage, h.found.dead] at hm
    · have ho : s'.occupied .process x = s.occupied .process x := by
        simp only [State.occupied, r.ownerAt, gone_process, e, ↓reduceIte]
      rw [ho, (fields_of_unchained (r.records x e)).2.1]
      exact hm
  · obtain ⟨hg, ho⟩ := (occupied_reaped r _ x).1 ho
    rw [hc] at hx
    rw [gone_process] at hg
    have := h10 x hx ho
    rw [r.spaceAt, ite_eq_right hg]
    obtain ⟨e1, e2, -, -, -, e3⟩ := fields_of_unchained (r.records x hg)
    rw [e1, e2, e3]
    exact this

private theorem paired_reaped (hs : s.Holds) (h : Reaped s s' i t u q now) (r : Reads s s' i t) :
    s'.ThreadsPaired := by
  obtain ⟨h1, h2, h3⟩ := hs.2.2.2.2.2.2.2.2.2.2.1
  have hc := capacity_reaped r
  have hli := occupied_lt h.found.process
  refine ⟨fun x hx => ?_, fun x hx ho => ?_, ?_⟩
  · rw [hc] at hx
    have hm := h1 x hx
    unfold State.paired at hm ⊢
    rw [r.homeAt]
    by_cases e : x = t
    · have ho : s'.occupied .thread t = false := ChainLemmas.free_iff.2
        ((r.ownerAt _ _).trans (ite_eq_left (gone_thread.2 rfl)))
      simp [e, ho]
    · have ho : ∀ y, y ≠ t → s'.ownerAt .thread y = s.ownerAt .thread y := fun y hy =>
        (r.ownerAt _ _).trans (ite_eq_right (by rwa [gone_thread]))
      rw [ite_eq_right e]
      cases hh : s.homeAt x with
      | none =>
        rw [hh] at hm
        simpa only [State.occupied, ho x e] using hm
      | some p =>
        obtain ⟨-, hp, hpt, hpl, -, -⟩ := home_unique hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hh
        have hpr : p ≠ s.processRef i := fun e' => e (Option.some.inj
          (hpt.symm.trans ((congrArg s.threadOf e').trans h.found.thread)))
        have hpi : p.slot.toNat ≠ i := fun e' => hpr (by rw [← hp, e'])
        rw [hh] at hm
        have hop : s'.ownerAt .process p.slot.toNat = s.ownerAt .process p.slot.toNat :=
          (r.ownerAt _ _).trans (ite_eq_right (by rwa [gone_process]))
        have hthr : ∀ w, s.ownerAt .process p.slot.toNat = some (.process w) →
            s'.threadOf w = s.threadOf w := fun w hw => r.threadOf w fun e' =>
          owner_slot_ne hs h.found hw (by rw [e']; exact refAt_slot hli)
        simp only [State.occupied, ho x e, r.live, bne_iff_ne.2 hpi, Bool.and_true, hop,
          r.threadOf p hpr, r.creatorAt, e, ↓reduceIte] at hm ⊢
        cases hw : s.ownerAt .process p.slot.toNat with
        | none => rw [hw] at hm; exact hm
        | some w =>
          cases w with
          | kernel => rw [hw] at hm; exact hm
          | process w => rw [hw] at hm; simpa only [hthr w hw] using hm
  · obtain ⟨hg, ho⟩ := (occupied_reaped r _ x).1 ho
    rw [hc] at hx
    rw [show s'.processRef x = s.processRef x from r.refAt .process x hg, r.threadOf _ fun e =>
      hg (gone_process.2 (ChainLemmas.processRef_inj hx hli e))]
    exact h2 x hx ho
  · obtain ⟨_, ts, _, _, _, _, -, ⟨-, hts, -⟩, -, hsl, -, hled⟩ := h.facts
    have hlc : s'.ledger.state.table.caps = s.ledger.state.table.caps := by
      rw [hled]; simp [reapedLedger]
    have hlf : s'.ledger.state.table.first = s.ledger.state.table.first := by
      rw [hled]; simp [reapedLedger]
    refine ⟨by rw [hlf, r.first]; exact h3.1, ?_, fun x hx => ?_⟩
    · rw [hc, ← h3.2.1]
      simp only [Objects.ObjectTable.capacity, hlc]
    · rw [hc] at hx
      rw [hsl, hled]
      simp only [reapedLedger, Objects.slot?_setCounts, Objects.slot?_setSlot]
      by_cases e : x = t
      · subst e
        simp [h3.2.2 x hx, hts]
      · simp [e, h3.2.2 x hx]

private theorem layers_reaped (hs : s.Holds) (h : Reaped s s' i t u q now) (r : Reads s s' i t) :
    s'.LayersHold := by
  have hsw := hs.2.2.2.2.2.2.1 i (occupied_lt h.found.process) h.found.process
  obtain ⟨hf, hk, hl, hv, hb, hr, hq⟩ := hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, k, hka, hck⟩ :=
    Krepi.Proofs.Capabilities.ComposedKernelLemmas.apply_kernel_ok h.caps
  have hkk : s'.caps.kernel = k := congrArg (fun c : Capabilities.Composed => c.kernel) hck
  obtain ⟨ps, ts, os, r₁, r₂, rr, hfa, ⟨-, -, hos⟩, -, hsl, -, hled⟩ := h.facts
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt h.found.process)
  refine ⟨Krepi.Proofs.Creation.OtherLemmas.other_holds hf ⟨.other (.kernel (.reap (s.processRef i)
      (s.threadRef t) .ordinary false)), rfl, h.caps⟩,
    Krepi.Proofs.Capabilities.ComposedKernelLemmas.kernel_objects hk.1 hk.2 h.caps,
    BudgetLedger.reap_step_keeps hl.1 hl.2 h.ledger, ?_, ?_, by rw [hled]; exact hr,
    fun x hx => ?_⟩
  · have had : s.vm.admits (.reap (s.processRef i) (s.threadRef t) .ordinary false) = true := by
      have hst : (s.recordAt i).stage = 11 := by simp [Record.stage, h.found.dead]
      have hh := (hsw.2.2.1 (by omega)).2
      change ((s.spaceAt (s.processRef i).slot.toNat).head == .new) = true
      rw [hi, hh]
      rfl
    have ho : ∀ (z : State) x, z.vm.occupied x = z.occupied .process x := fun z x => by
      simp only [Vm.State.occupied, State.occupied, State.ownerAt]
      change (z.table.slot? .process x).any _ = _
      cases z.table.slot? .process x <;> rfl
    have ho' : ∀ x, ({ s.vm with kernel := k } : Vm.State).occupied x = s'.occupied .process x :=
      fun x => by rw [← ho, ← hkk]; rfl
    have hsp : s.spaces.mapIdx (s.vm.spaceAfter (.reap (s.processRef i) (s.threadRef t) .ordinary
        false) k) = s'.spaces := by
      rw [show s'.spaces = s.spaces.set i .empty by rw [h.state]]
      refine List.ext_getElem? fun x => ?_
      rw [List.getElem?_mapIdx, List.getElem?_set]
      cases hsx : s.spaces[x]? with
      | none =>
        have := List.getElem?_eq_none_iff.1 hsx
        simp only [Option.map_none]
        split
        · rw [ite_eq_right (by omega)]
        · rfl
      | some y =>
        have hlt := (List.getElem?_eq_some_iff.1 hsx).1
        have hox : s'.occupied .process x = (s.occupied .process x && x != i) := by
          simp only [State.occupied, r.ownerAt, gone_process]
          by_cases e : x = i <;> simp [e]
        simp only [Option.map_some, Vm.State.spaceAfter, ho, ho', hox]
        by_cases e : x = i
        · subst e
          simp [h.found.process, hlt]
        · rw [bne_iff_ne.2 e, Bool.and_true, ite_eq_right (Ne.symm e)]
          cases s.occupied .process x <;> rfl
    have hvv : s.vm.other (.kernel (.reap (s.processRef i) (s.threadRef t) .ordinary false)) =
        some s'.vm := by
      have hvm : s'.vm = { s.vm with kernel := k, spaces := s'.spaces } := by
        rw [← hkk, h.state]; rfl
      rw [hvm, ← hsp]
      simp only [Vm.State.other, show s.vm.kernel.apply _ = _ from hka, had, ↓reduceIte]
      rfl
    exact Krepi.Proofs.Vm.OtherLemmas.other_holds hv ⟨_, hvv⟩
  · obtain ⟨_, he⟩ := reap_eq hfa
    rw [hkk, Except.ok.inj ((Objects.apply_reap_ok.1 hka).2.symm.trans he)]
    exact hb
  · rw [capacity_reaped r] at hx
    have hx' := hq x hx
    rw [hsl]
    split
    · simp only [Option.all_some, vacated]
      split <;> rfl
    · split
      · next e => cases e.1
      · split
        · next e =>
          rw [e.2, hos] at hx'
          obtain ⟨-, rfl⟩ := Objects.credit_ordinary_ok.1 hfa.credit
          have hm := (Objects.merge_ok hfa.merge).2.2.1 .childProcesses
          simp only [Option.all_some, Objects.quota_get_set]
          rw [show r₁.get .childProcesses = _ from hm]
          exact hx'
        · exact hx'

end Invariants

/-- **The release of a dead process keeps the twelve invariants**, in the entry `reap` and for a
dead child in a destruction. -/
theorem release_holds (hs : s.Holds) (h : Reaped s s' i t u q now) : s'.Holds := by
  have r := h.reads hs
  have hc := capacity_reaped r
  have hlen : s'.processes.length = s.processes.length := by
    rw [h.state]; simp [unlink_length]
  refine ⟨wellFormed_reaped hs h r, fun x hx ho => ?_, fun y hy => ?_, r.children.1,
    acyclic_reaped hs h.found r, removed_reaped hs h r, swept_reaped hs h r, fun x hx ho => ?_,
    (spaces_reaped hs h r).1, (spaces_reaped hs h r).2, paired_reaped hs h r, layers_reaped hs h r⟩
  · obtain ⟨hg, ho⟩ := (occupied_reaped r _ x).1 ho
    rw [gone_process] at hg
    rw [(fields_of_unchained (r.records x hg)).2.2.2.1]
    exact hs.2.1 x (hc _ ▸ hx) ho
  · rcases mem_processes r hlen hy with rfl | ⟨x, hx, rfl, hm⟩
    · simp [Record.cleared, Record.new, noWatches]
    · rw [(fields_of_unchained (r.records x hx)).2.2.2.2.1]
      refine ⟨(hs.2.2.1 _ hm).1, fun w hw => ?_⟩
      rw [State.generationAt, r.refAt _ _ (gone_other (by decide) (by decide) _)]
      exact (hs.2.2.1 _ hm).2 w hw
  · rw [r.ownerAt] at ho
    split at ho
    · cases ho
    · next hg =>
      rw [(fields_of_unchained (r.records x (by rwa [gone_process] at hg))).1]
      exact hs.2.2.2.2.2.2.2.1 x (hc _ ▸ hx) ho

/-! ## The entry -/

variable {c : Ipc.Party} {h : UInt64}

/-- What a successful `reap` has run: the lookup gives the live process `p`, the requeue leaves the
state `requeued`, in which the invariants hold, and the release of `p` by the caller leaves `s'`. -/
structure Ran (s s' : State) (c : Ipc.Party) (h now : UInt64) (p : ObjectRef) (t u : Nat) :
    Prop where
  lookup : s.lookup c.process h .reap = .ok p
  ref : s.processRef p.slot.toNat = p
  charged : Charged s (requeued s c.thread now)
  holds : (requeued s c.thread now).Holds
  release : Reaped (requeued s c.thread now) s' p.slot.toNat t u c.process now

/-- **`reap` succeeds** when its lookup does, the caller owns the process that it gives, and this
process is dead; and then it is a requeue and a release. `ran_of_reap` is the converse. -/
theorem reap_run (hs : s.Holds) (hr : s.Running c) {p : ObjectRef}
    (hp : s.lookup c.process h .reap = .ok p)
    (ho : s.ownerAt .process p.slot.toNat = some (.process c.process))
    (hd : (s.recordAt p.slot.toNat).state = .dead) :
    ∃ t u s', s.reap c h now false = .ok s' ∧ Ran s s' c h now p t u := by
  obtain ⟨e, hc⟩ := requeueOwner_eq hs hr now
  have hs1 := charged_holds hs hc
  obtain ⟨t, u, s', h₁, hr'⟩ := release_total (s := requeued s c.thread now) hs1 hd ho now
  have hl : s.live p = true := by rw [live_eq_named]; exact lookup_ok hp rfl
  refine ⟨t, u, s', ?_, hp, (processRef_of_live hl).1, hc, hs1, hr'⟩
  simp only [State.reap, hp, ho, hd, e, h₁, bind, Except.bind, ne_eq, not_true_eq_false, ↓reduceIte,
    inject, Bool.false_eq_true, pure, Except.pure]

/-- The converse of `reap_run`. -/
theorem ran_of_reap (hs : s.Holds) (hr : s.Running c) (e : s.reap c h now false = .ok s') :
    ∃ p t u, s.ownerAt .process p.slot.toNat = some (.process c.process) ∧
      (s.recordAt p.slot.toNat).state = .dead ∧ Ran s s' c h now p t u := by
  have e' := e
  unfold State.reap at e
  cases hp : s.lookup c.process h .reap with
  | error x => rw [hp] at e; cases e
  | ok p =>
    rw [hp] at e
    by_cases ho : s.ownerAt .process p.slot.toNat = some (.process c.process)
    · by_cases hd : (s.recordAt p.slot.toNat).state = .dead
      · obtain ⟨t, u, s₂, e₂, hr'⟩ := reap_run (now := now) hs hr hp ho hd
        obtain rfl := Except.ok.inj (e₂.symm.trans e')
        exact ⟨p, t, u, ho, hd, hr'⟩
      · simp [bind, Except.bind, ho, hd, throw, throwThe, MonadExceptOf.throw] at e
    · simp [bind, Except.bind, ho, throw, throwThe, MonadExceptOf.throw] at e

/-- A step by the entry `reap` is a run of it. -/
theorem ran_of_step (hs : s.Holds) (h : State.StepBy .reap s s') :
    ∃ c h now p t u, Ran s s' c h now p t u := by
  obtain ⟨x, hx, hp, e⟩ := h
  cases x with
  | reap c h now =>
    obtain ⟨p, t, u, -, -, hr⟩ := ran_of_reap hs hp.1 e
    exact ⟨c, h, now, p, t, u, hr⟩
  | _ => cases hx

/-- **`reap` keeps the twelve invariants.** -/
theorem reap_holds (hs : s.Holds) (h : State.StepBy .reap s s') : s'.Holds :=
  have ⟨_, _, _, _, _, _, hr⟩ := ran_of_step hs h
  release_holds hr.holds hr.release

end Krepi.Proofs.Lifecycle.ReleaseLemmas
