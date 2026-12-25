module

public import Krepi.SpecProperties.Creation.AlignIpc
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.RowLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the new endpoint in the IPC component

`create_endpoint` and `ipc::init_endpoint` agree on the new endpoint (`endpoint_aligned`), on
every state: a call that succeeds gives by itself what the proof needs. Its lookup of the thread
resolves the reference, whose slot the creation keeps; and its choice of a slot gives one below
the capacity. This module alone of the lemma modules of the component imports the specification
of the IPC component.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.EndpointLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.CreateLayerLemmas Krepi.Proofs.Creation.CreateLemmas

/-- The checks of `create_endpoint` give what the lookup of `thread` found, a live thread. -/
private theorem checks_ok {c : Core} {caller : ObjectRef} {create thread slot : UInt64}
    {f : Capabilities.Found} (h : c.createEndpointChecks caller create thread slot = .ok f) :
    c.caps.state.lookupFor caller thread .bindReceiver = .ok f ∧
      ∃ sl, c.table.resolve f.object .thread = .ok sl := by
  unfold Core.createEndpointChecks at h
  obtain ⟨-, -, h⟩ := except_bind_ok.1 h
  obtain ⟨⟨own, f'⟩, hb, h⟩ := except_bind_ok.1 h
  obtain ⟨-, -, h⟩ := except_bind_ok.1 h
  obtain ⟨-, -, h⟩ := except_bind_ok.1 h
  obtain ⟨-, -, h⟩ := except_bind_ok.1 h
  cases h
  have hl : c.caps.state.lookupFor caller thread .bindReceiver = .ok f := by
    unfold Core.lookupThread at hb
    cases h1 : c.lookupCreate caller create <;>
      cases h2 : c.caps.state.lookupFor caller thread .bindReceiver <;> rw [h1, h2] at hb <;>
      cases hb
    rfl
  have hr := RowLemmas.lookupFor_cases c.caps.state caller thread .bindReceiver
  rw [hl] at hr
  exact ⟨hl, hr⟩

/-- A creation keeps every live thread: `resolve` reads the slot of the thread, the capacities and
the first pool number. -/
private theorem thread_kept {c c' : Capabilities.Composed} {caller r t : ObjectRef}
    {kind : Objects.SimpleKind} {slot : UInt64} {cs x sl : Objects.Slot}
    (h : Created c c' caller r kind slot cs x)
    (ht : c.kernel.table.resolve t .thread = .ok sl) :
    c'.kernel.table.resolve t .thread = .ok sl := by
  have hs (j) : c'.kernel.table.slot? .thread j = c.kernel.table.slot? .thread j := by
    rw [h.slot?, ite_eq_right (by cases kind <;> simp [Objects.SimpleKind.pool]),
      ite_eq_right (by simp)]
  have hn : c'.kernel.table.numberNat .thread = c.kernel.table.numberNat .thread := by
    unfold ObjectTable.numberNat
    rw [show c'.kernel.table.first = _ from h.same.2.1]; rfl
  unfold ObjectTable.resolve at ht ⊢
  simp only [Objects.Kind.pool?, hs, hn] at ht ⊢
  exact ht

/-- **A new endpoint is that of `init_endpoint`.** -/
theorem endpoint_aligned : EndpointAligned := by
  intro s s' i caller create thread slot h e hi hl
  obtain ⟨caps, f, r, hf, hm, rfl⟩ := createEndpoint_ok e
  obtain ⟨cs, x, hC, -⟩ := created hm.layer
  obtain ⟨hlook, sl, hsl⟩ := checks_ok hf
  have hres : i.table.resolve f.object .thread = .ok sl := by
    rw [Ipc.State.table, hi]
    exact thread_kept hC hsl
  have hlt : r.slot.toNat < i.endpoints.length := by
    rw [hl]
    exact (slot?_eq_some_iff.1 hC.facts.vacant).1
  refine ⟨r, f, i.setEndpoint r.slot.toNat ⟨f.object, none, none, none⟩, ?_, hlook, ?_, ?_, rfl⟩
  · show (caps.state.entry? _ _).map _ = _
    rw [hC.entry]; rfl
  · unfold Ipc.State.initEndpoint Ipc.State.resolveThread
    rw [hres]; rfl
  · simp [Ipc.State.endpointAt, Ipc.State.setEndpoint, List.getD_eq_getElem?_getD, hlt]

end Krepi.Proofs.Creation.EndpointLemmas
