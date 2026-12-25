module

public import Krepi.Spec.Creation.Staging
public import Krepi.Spec.Ipc.Receive

/-!
# Creation: the alignment of a new endpoint with the IPC component

`create_endpoint` composes `ipc::init_endpoint(endpoint, thread)` in the write
set that occupies the slot of the endpoint
(`docs/domains/objects-capabilities/creation/contract.md`, `Endpoints`, Write;
the IPC contract, `Endpoint queues`). The state of this component keeps only the
bound thread of each endpoint, `Core.bound`, a local abstraction of the endpoint
slots of the IPC component. The statement of this module relates the two: what
`create_endpoint` writes there is what the entry of the IPC component writes for
the new endpoint and the thread that the lookup of `thread` gave. It is the only
module of the specification and the properties of this component that imports the
specification of the IPC component.
-/

@[expose] public section

namespace Krepi.SpecProperties.Creation

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Found)
open Krepi.Spec.Objects (ObjectRef)

/-- **A new endpoint is that of `init_endpoint`.** Let a `create_endpoint`
succeed, let `endpoint` be the object of the entry that it filled in the table of
the caller and `found` what the lookup of `thread` gives in the state before it.
On every state of the IPC component with the object table, the capability tables
and the counts of the state after the creation, and a slot for each endpoint,
`init_endpoint(endpoint, found.object)` succeeds: the endpoint is bound to that
thread, its queue is empty and it has no receiver. The creation records the same
thread as the bound thread of the endpoint, and changes that of no other. The
call is that of the entry, on the whole state of this component. -/
def EndpointAligned : Prop :=
  ∀ (s s' : State) (i : Ipc.State) (caller : ObjectRef) (create thread slot h : UInt64),
    s.createEndpoint caller create thread slot false = .ok (s', h) →
      i.caps = s'.core.caps.state → i.endpoints.length = s.core.table.capacity .endpoint →
        ∃ (endpoint : ObjectRef) (found : Found) (i' : Ipc.State),
          (s'.core.caps.state.entry? caller.slot.toNat slot.toNat).map (·.object) = some endpoint ∧
            s.core.caps.state.lookupFor caller thread .bindReceiver = .ok found ∧
            i.initEndpoint endpoint found.object = .ok i' ∧
            i'.endpointAt endpoint.slot.toNat = ⟨found.object, none, none, none⟩ ∧
            s'.core.bound = s.core.bound.set endpoint.slot.toNat (some found.object)

end Krepi.SpecProperties.Creation
