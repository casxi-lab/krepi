module

public import Krepi.Proofs.Lifecycle.KernelLemmas
public import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Creation.OtherLemmas
import Krepi.Proofs.Ipc.LedgerStepLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.SlotLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants of the layers below after each kind of step

An entry changes the four layers below this component by steps of these layers, and each keeps
`State.LayersHold`:

- moves of the budget ledger (`layers_moves`);
- the release of an endpoint or a notification (`layers_release`);
- a step of the teardown of a capability table (`layers_teardown`);
- the reset of the tables of a process, a step of the revocation of its frames and the
  acknowledgement of a frame (`layers_reset`, `layers_revoke`, `layers_acknowledge`), the last with
  a count of the objects layer (`layers_count`).

The other writes of an entry change nothing that the invariants read, so these hold again by their
definition. From them follow bounds of the capacities (`capacity_pos`, `slots_pos`) and that a
process that owns nothing has no usage but its page tables (`usages_zero`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LayerLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (AllocClass CountedItem Direction Domain Item ItemQuota ObjectRef
  ObjectTable Pool QuotaRecord SimpleKind Slot)
open Krepi.Proofs.Objects (apply_count_ok apply_releaseObject_ok liveAt_iff mem_pool_all
  ownedIn_eq_countP perPool_ext slot?_eq_some_iff wf_mem_domains wf_slot?)
open Krepi.Proofs.Capabilities.CapReachableLemmas (entry_projects resolve_ref steps_holds)
open Krepi.Proofs.Capabilities.CapTableLemmas (entry?_lt mem_cells)
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (clearReleased_get epochOk_iff filledIn_zero
  holders_zero kernel_objects)
open Krepi.Proofs.Ipc.ComposedLemmas (Moves)
open Krepi.Proofs.Ipc.LedgerStepLemmas (moves_keeps moves_ledger)
open Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Vm.AcknowledgeLemmas (acknowledge_cursor acknowledge_holds acknowledge_revoke)
open Krepi.Proofs.Vm.KernelLemmas (count_effect releaseObject_effect)
open Krepi.Proofs.Vm.OperationLemmas (revokeStep_holds revokeStep_ok)

/-- What the invariants of the layers read: the capabilities, the VM view, the ledger and, of the
quota records of the processes, the usage of child processes. -/
private theorem layers_of {s s' : State} (h : s.LayersHold) (hc : Creation.FirstCaps.Holds s'.caps)
    (hk : s'.caps.kernel.WellFormed ∧ s'.caps.kernel.Holds) (hv : s'.vm.Holds)
    (hb : s'.caps.kernel.booted = true) (hl : s'.ledger = s.ledger)
    (ht : s'.table.caps = s.table.caps)
    (hi : ∀ j, (s'.table.slot? .process j).map (·.record.get .childProcesses) =
      (s.table.slot? .process j).map (·.record.get .childProcesses)) : s'.LayersHold := by
  have e : ∀ o : Option Slot, (o.all fun slot => (slot.record.get .childProcesses).control == 0) =
      (o.map fun x : Slot => x.record.get .childProcesses).all
        fun q : ItemQuota => q.control == 0 := by
    rintro (_ | _) <;> rfl
  refine ⟨hc, hk, by rw [hl]; exact h.2.2.1, hv, hb, by rw [hl]; exact h.2.2.2.2.2.1,
    fun i hi' => ?_⟩
  rw [e, hi, ← e]
  exact h.2.2.2.2.2.2 i (Nat.lt_of_lt_of_eq hi'
    (congrArg (fun c : Objects.Capacities => c.capacity .process) ht))

/-! ## The ledger -/

/-- A function of the IPC component that changes the ledger by moves keeps the layers. -/
theorem layers_moves {s : State} {i : Ipc.State} (h : s.LayersHold) (hm : Moves s.ipc i) :
    (s.putIpc i).LayersHold := by
  obtain ⟨hc, hk, hl, hv, hb, hr, hq⟩ := h
  have hr' : s.ipc.RootBooted := hr
  exact ⟨hc, hk, moves_keeps hr' hl.1 hl.2 hm, hv, hb,
    (congrArg (fun l : BudgetLedger.Ledger => l.rootAdmitted) (moves_ledger hm)).trans hr, hq⟩

/-! ## The capabilities and the objects -/

/-- A step of the capabilities layer that is no creation keeps the invariants of the first
capabilities. -/
private theorem holds_apply {c c' : Capabilities.Composed} {a : Capabilities.Action}
    (h : Creation.FirstCaps.Holds c) (e : c.apply a = some (.ok c'))
    (hn : Creation.FirstCaps.creates a = false) : Creation.FirstCaps.Holds c' := by
  refine Krepi.Proofs.Creation.OtherLemmas.other_holds h ⟨.other a, rfl, ?_⟩
  simp only [Creation.FirstCaps.apply, hn, Bool.false_eq_true, ↓reduceIte]
  exact e

/-- The release of an endpoint or a notification (phases 2 and 4) keeps the layers. -/
theorem layers_release {s s' : State} {r : ObjectRef} {sk : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {a : Bool} (h : s.LayersHold)
    (e : s.objectStep (.releaseObject r sk cls holder a) = .ok s') : s'.LayersHold := by
  obtain ⟨c, hc, hk, -, -, rfl⟩ := objectStep_ok e
  obtain ⟨ht, -, -, -, -, hi⟩ := releaseObject_slots (apply_releaseObject_ok.1 hk).2
  have hn : Item.childProcesses ≠ sk.item := by cases sk <;> decide
  have hf := holds_apply h.1 hc rfl
  have hv := vm_holds_of_release h.2.2.2.1 hk
  exact layers_of h hf (kernel_objects h.2.1.1 h.2.1.2 hc) hv
    (releaseObject_effect h.2.1.1 hk).2.1.booted rfl ht
    (hi .childProcesses hn (Or.inl (by decide)))

/-- A step of the teardown of the table of a live process (phase 5) is a step of the capabilities
layer. It keeps the layers, and it releases endpoints and notifications alone. -/
theorem layers_teardown {s : State} {p : ObjectRef} {n : UInt64} {c' : Capabilities.State}
    {v : Capabilities.TeardownResult} (h : s.LayersHold) (hp : s.live p = true)
    (e : s.caps.state.teardownStep p n = .ok (c', v)) :
    s.caps.apply (.teardownStep p n) = some (.ok (s.caps.after c')) ∧
      (s.putCaps (s.caps.after c')).LayersHold ∧
      Sheds s.table (s.putCaps (s.caps.after c')).table := by
  have hb := h.2.2.2.2.1
  have he : s.caps.entry (.teardownStep p n) = .ok (s.caps.after c') := by
    cases hr : s.caps.kernel.table.resolve p .process with
    | error x =>
      have hf : s.live p = false := congrArg Waits.isOk hr
      rw [hf] at hp
      cases hp
    | ok x =>
      simp only [Capabilities.Composed.entry, Capabilities.Composed.run, List.forM, hr, e, bind,
        Except.bind, pure, Except.pure, Except.map]
  have ha : s.caps.apply (.teardownStep p n) = some (.ok (s.caps.after c')) := by
    simp only [Capabilities.Composed.apply, hb, ↓reduceIte, he]
  have hs := entry_projects h.1.1.1 h.1.1.2 h.2.1.1 h.2.1.2 hb he
  have hd := objectSteps_sheds hs
  have hc := holds_apply h.1 ha rfl
  have hv := vm_holds_of_objectSteps h.2.2.2.1 hs
  exact ⟨ha, layers_of h hc (steps_holds hs h.2.1.1 h.2.1.2) hv hb rfl hd.caps
    (objectSteps_items hs (by decide) (by decide) (by decide)), hd⟩

/-! ## The VM component -/

/-- Where the slots keep their owners, `clearReleased` changes no count: that of a slot without an
object is 0. -/
private theorem clearReleased_self {c : Capabilities.Composed} {t : ObjectTable}
    (hw : c.WellFormed) (hh : c.Holds)
    (ht : ∀ q i, (t.slot? q i).bind (·.owner?) = (c.kernel.table.slot? q i).bind (·.owner?)) :
    Capabilities.State.clearReleased ⟨t, c.tables, c.counts⟩ = c.counts := by
  refine perPool_ext fun q => ?_
  rw [clearReleased_get]
  change ((c.counts.get q).mapIdx fun i n =>
    if ((t.slot? q i).bind (·.owner?)).isSome then n else 0) = c.counts.get q
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_mapIdx]
  cases hn : (c.counts.get q)[i]? with
  | none => rfl
  | some n =>
    refine congrArg some ?_
    by_cases ho : ((t.slot? q i).bind (·.owner?)).isSome = true
    · exact ite_eq_left ho
    · refine (ite_eq_right ho).trans ?_
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hn
      have hi : i < c.state.objects.capacity q :=
        Nat.lt_of_lt_of_eq hl (hw.1.2.2.2.1 q (mem_pool_all q))
      have hz : c.state.holders q i = 0 := holders_zero fun y hy => by
        have hy' : c.kernel.table.slot? q i = some y := hy
        rw [ht, hy'] at ho
        exact Option.not_isSome_iff_eq_none.1 ho
      have hc : c.state.countAt q i = n := by
        change (c.counts.get q).getD i 0 = n
        simp [List.getD_eq_getElem?_getD, hn]
      exact hz.symm.trans ((hh.1.2.2.2.2.2.2.2.1 q (mem_pool_all q) i hi).symm.trans hc)

private theorem putVm_vm {s : State} {v : Vm.State} (h : v.config = s.config) :
    (s.putVm v).vm = v := by
  obtain ⟨k, c, p, n, x⟩ := v
  change c = s.config at h
  subst h
  rfl

/-- A count of pages in the objects layer, with the VM state that goes with it, keeps the
layers. -/
theorem layers_count {s : State} {v : Vm.State} {p : ObjectRef} {c : CountedItem} {n : UInt64}
    {dir : Direction} (h : s.LayersHold) (hn : c ≠ .capabilitySlots)
    (hk : s.caps.kernel.count p c n dir false = .ok v.kernel) (hg : v.config = s.config)
    (hv : v.Holds) : (s.putVm v).LayersHold := by
  have hb := h.2.2.2.2.1
  have hk' : s.caps.kernel.apply (.count p c n dir false) = some (.ok v.kernel) :=
    apply_count_ok.2 ⟨hb, hk⟩
  have ha : s.caps.admits (.count p c n dir false) = true := by
    cases c <;> first | rfl | exact absurd rfl hn
  have hi : Item.childProcesses ≠ c.item := by cases c <;> decide
  obtain ⟨ht, -, hs, hq⟩ := count_slots hk
  have hc : s.caps.apply (.kernel (.count p c n dir false)) = some (.ok ⟨v.kernel, s.caps.tables,
      Capabilities.State.clearReleased ⟨v.kernel.table, s.caps.tables, s.caps.counts⟩⟩) := by
    simp only [Capabilities.Composed.apply, ha, hk', Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.map_some]
  rw [clearReleased_self h.1.1.1 h.1.1.2 fun q i => (reads_of_mark (hs q i)).1] at hc
  have hf := holds_apply h.1 hc rfl
  have hw := kernel_objects h.2.1.1 h.2.1.2 hc
  exact layers_of h hf hw (by rw [putVm_vm hg]; exact hv)
    ((count_effect h.2.1.1 hk).2.2.1.trans hb) rfl ht (hq .childProcesses hi)

private theorem layers_space {s : State} {v : Vm.State} (h : s.LayersHold)
    (hk : v.kernel = s.caps.kernel) (hg : v.config = s.config) (hv : v.Holds) :
    (s.putVm v).LayersHold := by
  have hc : (s.putVm v).caps = s.caps :=
    congrArg (fun k : Objects.Kernel =>
      (⟨k, s.caps.tables, s.caps.counts⟩ : Capabilities.Composed)) hk
  have ht : (s.putVm v).table = s.table :=
    congrArg (fun k : Objects.Kernel => k.table) hk
  exact layers_of h (by rw [hc]; exact h.1) (by rw [hc]; exact h.2.1)
    (by rw [putVm_vm hg]; exact hv) (by rw [hc]; exact h.2.2.2.2.1) rfl (by rw [ht])
    fun j => by rw [ht]

/-- The reset of the tables of a process (sub-step 6b) keeps the layers, and with them the kernel
state. -/
theorem layers_reset {s : State} {p : ObjectRef} {v : Vm.State} (h : s.LayersHold)
    (e : s.vm.other (.reset p) = some v) :
    (s.putVm v).LayersHold ∧ v.kernel = s.caps.kernel := by
  obtain ⟨-, hv⟩ := Krepi.Proofs.Vm.OtherLemmas.other_reset e
  have hk : v.kernel = s.caps.kernel := congrArg (fun u : Vm.State => u.kernel) hv
  exact ⟨layers_space h hk (congrArg (fun u : Vm.State => u.config) hv)
    (Krepi.Proofs.Vm.OtherLemmas.other_holds h.2.2.2.1 ⟨_, e⟩), hk⟩

/-- A step of the revocation of the frames of a process whose tables are reset (sub-step 6c) keeps
the layers, and with them the kernel state. -/
theorem layers_revoke {s : State} {p : ObjectRef} {v : Vm.State} {st : Vm.Step}
    (h : s.LayersHold) (hp : s.vm.Reset p) (e : s.vm.revokeStep p = .ok (v, st)) :
    (s.putVm v).LayersHold ∧ v.kernel = s.caps.kernel := by
  have hr : v.kernel = s.caps.kernel ∧ v.config = s.config := by
    obtain ⟨-, -, -, ⟨-, hv, -⟩ | ⟨_, _, -, hv, -⟩⟩ := revokeStep_ok h.2.2.2.1 e <;>
      exact ⟨congrArg (fun u : Vm.State => u.kernel) hv,
        congrArg (fun u : Vm.State => u.config) hv⟩
  exact ⟨layers_space h hr.1 hr.2 (revokeStep_holds h.2.2.2.1 hp e), hr.1⟩

/-- The plan in flight of a process whose tables are reset is one of the revocation. -/
private theorem cursor_revoke {v : Vm.State} {i : Nat} {cu : Vm.Cursor} (h : v.Holds)
    (hi : i < v.spaces.length) (hr : (v.spaceAt i).reset = true)
    (hc : (v.spaceAt i).head.cursor = some cu) : ∃ f left, cu = .revoke f left := by
  have hs : v.cursorSettled i = true := h.2.2.2.2.2.2.2.2.2.2 i hi
  cases cu with
  | revoke f left => exact ⟨f, left, rfl⟩
  | _ => simp [Vm.State.cursorSettled, hc, hr] at hs

/-- The acknowledgement of a frame of a process whose tables are reset (sub-step 6c) keeps the
layers: it is the credit of one page of the process. -/
theorem layers_acknowledge {s : State} {p : ObjectRef} {v : Vm.State} {st : Vm.Step}
    (h : s.LayersHold) (hp : s.vm.Reset p) (e : s.vm.acknowledge p = .ok (v, st)) :
    (s.putVm v).LayersHold ∧ ∃ c : CountedItem, c ≠ .capabilitySlots ∧
      s.caps.kernel.count p c 1 .credit false = .ok v.kernel := by
  have hv := h.2.2.2.1
  obtain ⟨i, cu, hi, hc⟩ := acknowledge_cursor e
  obtain ⟨rfl, -, hl⟩ := Krepi.Proofs.Vm.SlotLemmas.resolve_ok hv hi
  obtain ⟨f, left, rfl⟩ := cursor_revoke hv hl hp.2 hc
  obtain ⟨k, rest, -, kernel, hk, ha⟩ := acknowledge_revoke hv hi hc
  have hg := congrArg Prod.fst (Except.ok.inj (e.symm.trans ha))
  have hkv : kernel = v.kernel := (congrArg (fun u : Vm.State => u.kernel) hg).symm
  have hgv : v.config = s.config := congrArg (fun u : Vm.State => u.config) hg
  have hn : k.item ≠ .capabilitySlots := by cases k <;> decide
  have hk' : s.caps.kernel.count p k.item 1 .credit false = .ok v.kernel :=
    hk.trans (congrArg Except.ok hkv)
  exact ⟨layers_count h hn hk' hgv (acknowledge_holds hv e), k.item, hn, hk'⟩

/-! ## Capacities -/

/-- Every pool has a slot. -/
theorem capacity_pos {s : State} (h : s.LayersHold) (q : Pool) : 1 ≤ s.table.capacity q := by
  have hv : s.caps.kernel.table.caps.valid = true := h.2.1.1.1.1
  change 1 ≤ s.caps.kernel.table.caps.capacity q
  simp only [Objects.Capacities.valid, Objects.Record.check2, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  cases q <;> simp only [Objects.Capacities.capacity] <;> omega

/-- A capability table has a slot, and at most $2^{16}$. -/
theorem slots_pos {s : State} (h : s.LayersHold) :
    1 ≤ s.caps.state.slots ∧ s.caps.state.slots ≤ 65536 := by
  have hv : s.caps.kernel.table.caps.valid = true := h.2.1.1.1.1
  change 1 ≤ s.caps.kernel.table.caps.record.capabilitySlots.toNat ∧
    s.caps.kernel.table.caps.record.capabilitySlots.toNat ≤ 65536
  simp only [Objects.Capacities.valid, Objects.Record.check2, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  simp only [Objects.MAX_CAPABILITY_SLOTS] at hv
  omega

/-! ## A process without anything -/

private theorem ownedIn_zero {s : State} (ht : s.table.WellFormed) {q : Pool} {p : ObjectRef}
    (h : ∀ k < s.table.capacity q, s.owns p q k = false) :
    s.table.ownedIn q (.process p) = 0 := by
  rw [ownedIn_eq_countP, List.countP_eq_zero]
  intro y hy e
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hy
  have hs : s.table.slot? q k = some y := (wf_slot? ht q k).trans hk
  have ho : s.owns p q k = true := by
    unfold State.owns State.ownerAt
    rw [hs]
    exact e
  rw [h k (slot?_eq_some_iff.1 hs).1] at ho
  cases ho

/-- A table of which its process sees no filled slot has no filled entry: a filled one has the
generation of the process. -/
private theorem filledIn_none {s : State} {i : Nat} {sl : Slot} (h : s.LayersHold)
    (hsl : s.table.slot? .process i = some sl) (hr : (s.processRef i).slot.toNat = i)
    (hg : (s.processRef i).generation = sl.generation)
    (hf : ∀ j < s.caps.state.slots, (s.caps.state.view (s.processRef i) j).filled = false) :
    s.caps.state.filledIn i = 0 := by
  refine filledIn_zero fun cl hm hp => ?_
  cases he : cl.entry.filled with
  | false => rfl
  | true =>
    have hc := mem_cells.1 hm
    obtain ⟨y, hy, -, hl⟩ := epochOk_iff.1 (h.1.1.2.1.1 cl hm)
    rw [hp] at hc hy
    have hys : y = sl := Option.some.inj (hy.symm.trans hsl)
    have hgen : (s.processRef i).generation = cl.entry.epoch :=
      hg.trans ((congrArg Slot.generation hys).symm.trans ((liveAt_iff _ _).1 (hl he)).2)
    have hv : s.caps.state.view (s.processRef i) cl.slot = cl.entry := by
      simp only [Capabilities.State.view, hr, hc, hgen, beq_self_eq_true, ↓reduceIte]
    exact he.symm.trans ((congrArg Capabilities.Entry.filled hv).symm.trans
      (hf _ (entry?_lt h.1.1.1.1 hc).2))

/-- **A process that owns nothing has no usage but its page tables**: the process of slot `i`, not
the root, with no child, endpoint or notification of its own, no filled slot in its table, no frame
on its chain and no private page left to take. -/
theorem usages_zero {s : State} {i : Nat} (h : s.LayersHold)
    (ho : s.occupied .process i = true) (hk : s.ownerAt .process i ≠ some .kernel)
    (hp : ∀ k < s.table.capacity .process, s.owns (s.processRef i) .process k = false)
    (he : ∀ k < s.table.capacity .endpoint, s.owns (s.processRef i) .endpoint k = false)
    (hn : ∀ k < s.table.capacity .notification, s.owns (s.processRef i) .notification k = false)
    (hf : ∀ j < s.caps.state.slots, (s.caps.state.view (s.processRef i) j).filled = false)
    (hc : s.pool.chainAt i = []) (hu : (s.spaceAt i).untaken = 0) :
    ∀ x ∈ Item.all, x ≠ .pageTables → s.usageAt i x = 0 := by
  have ht : s.table.WellFormed := h.2.1.1.1
  cases hsl : s.table.slot? .process i with
  | none =>
    have hz : s.occupied .process i = false :=
      congrArg (fun o : Option Slot => (o.bind (·.owner?)).isSome) hsl
    rw [hz] at ho
    cases ho
  | some sl =>
    have hos : sl.owner?.isSome = true :=
      (congrArg (fun o : Option Slot => (o.bind (·.owner?)).isSome) hsl).symm.trans ho
    have hg : (s.processRef i).generation = sl.generation :=
      congrArg (fun o : Option Slot => (o.map fun x : Slot => x.generation).getD 0) hsl
    have hr : s.processRef i = s.table.processRef i sl :=
      congrArg (fun g => (⟨s.table.number .process, UInt32.ofNat i, g⟩ : ObjectRef)) hg
    obtain ⟨hres, hsn⟩ := resolve_ref ht hsl hos
    rw [← hr] at hres hsn
    have hus : ∀ x, s.usageAt i x = (sl.record.get x).used := fun x =>
      congrArg (fun o : Option Slot => o.elim 0 fun y => (y.record.get x).used) hsl
    have hD : (⟨.process (s.processRef i), sl.record, some i⟩ : Domain) ∈ s.table.domains :=
      (wf_mem_domains ht).2 (Or.inr ⟨i, sl, hsl, hos, by rw [hr]⟩)
    have hown : ∀ x ∈ Item.all, s.usageAt i x =
        s.caps.kernel.owned ⟨.process (s.processRef i), sl.record, some i⟩ x := fun x hx =>
      (hus x).trans (h.2.1.2.2.2.2.2.2.1 _ hD x hx)
    have hrec : s.vm.recordAt i = sl.record :=
      congrArg (fun o : Option Slot => o.elim QuotaRecord.zero (·.record)) hsl
    have hz : ∀ k, s.vm.pool.heldBy i k = 0 := fun k =>
      (congrArg (List.countP fun f : Vm.Holding => f.kind == k) hc).trans List.countP_nil
    have hi : i < s.vm.spaces.length :=
      Nat.lt_of_lt_of_eq (slot?_eq_some_iff.1 hsl).1 h.2.2.2.1.1.2.2.1.symm
    obtain ⟨⟨c₁, c₂, -⟩, -, ⟨l₁, l₂, -⟩, hout⟩ := h.2.2.2.1.2.2.2.2.2.2.2.1 i hi
    rw [hrec] at c₁ c₂ l₁ l₂
    rw [hz] at c₁ l₁
    rw [ite_eq_right (show ¬s.vm.ownerAt i = some .kernel from hk)] at hout
    rw [show (s.vm.spaceAt i).untaken = 0 from hu, hout] at l₁
    have zero : ∀ q : ItemQuota, q.ordinary.toNat = 0 → q.control.toNat = 0 → q.used = 0 :=
      fun q a b => by unfold ItemQuota.used; omega
    intro x hx hne
    cases x with
    | childProcesses => exact (hown _ hx).trans (ownedIn_zero (s := s) ht hp)
    | endpoints => exact (hown _ hx).trans (ownedIn_zero (s := s) ht he)
    | notifications => exact (hown _ hx).trans (ownedIn_zero (s := s) ht hn)
    | capabilitySlots =>
      obtain ⟨e₁, e₂⟩ := Krepi.Proofs.Creation.OtherLemmas.empty_counts h.1 hres
        (by rw [hsn]; exact filledIn_none h hsl hsn hg hf)
      exact (hus _).trans (by simp [ItemQuota.used, e₁, e₂])
    | committedPages => exact (hus _).trans (zero _ c₁ c₂)
    | loadedPages => exact (hus _).trans (zero _ l₁ l₂)
    | pageTables => exact absurd rfl hne

end Krepi.Proofs.Lifecycle.LayerLemmas
