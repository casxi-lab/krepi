module

public import Krepi.Statements.Ipc.Premises
public import Krepi.Spec.Ipc.Receive

/-!
# IPC: refinement of the entries on an endpoint alone

The statements of `ipc::init_endpoint`, `ipc::check_receiver` and
`ipc::has_call`, three lines of the entry table of the contract
(`docs/domains/ipc-waits/ipc/contract.md`). The three read and write endpoint
records and resolve references, so each takes the first layer of the relation
alone (`EndpointsRepr`), and none takes an assumption on the waits or on the
scheduler.

`init_endpoint` is a write entry on the copies of a write set. It resolves the
thread, its only check, and then writes the record of the endpoint and stages
its slot; the result relates to `State.initEndpoint`. Its premises:

- `SameLive` of threads: the code resolves the thread on the object table, and
  the specification on the table that the write set would leave. The two differ
  on a thread that the write set in progress has occupied or released.
- `EndpointHere`: the endpoint is the present one of its slot. The code does not
  resolve it, since its creation occupies the slot in the same write set. The
  record of an endpoint of another generation would read as cleared, while the
  specification writes the slot by its number.
- `Room` for the key of the endpoint, of a call that the specification accepts
  alone: a thread that does not resolve is refused before the first key, with
  a full buffer as with any other.

It takes no premise on what the slot held: both sides write a new record over
any.

`check_receiver` and `has_call` are read entries, without a buffer: the code
gives the answer of the specification on any copies that stand for its state
with some buffer. Each takes `SameLive` of endpoints, since each resolves its
endpoint on the object table.
-/

@[expose] public section

open Aeneas
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (Kept)

namespace Krepi.Statements.Ipc

/-- `init_endpoint(endpoint, thread)`: the state of `State.initEndpoint`, the
buffer with the key of the endpoint slot, and the record of every other endpoint
slot and the copies of the reply records as they were; or its error, with the
copies and the buffer unchanged.
Feature: `krepi.kernel.ipc`. -/
def InitEndpoint : Prop :=
  Usize64 →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (endpoint thread : objects.ObjectRef),
    let result := s.initEndpoint (refOf endpoint) (refOf thread)
    EndpointsRepr I c t ws B s → SameLive t s .thread → EndpointHere s (refOf endpoint) →
    (∀ s', result = .ok s' → Room B [E endpoint.slot.val] 0) →
    ipc.init_endpoint c t ws endpoint thread ⦃ r c' t' back ws' =>
      TableKept t t' back ∧ c'.reply_places = c.reply_places ∧ c'.replies = c.replies ∧
        match r, result with
        | .Ok (), .ok s' =>
          (∃ B', EndpointsRepr I c' t ws' B' s') ∧
            (∀ i ≠ endpoint.slot.val, rawEndpoint I c' i = rawEndpoint I c i) ∧
            Kept ws ws' [] ∧ Stages ws ws' [E endpoint.slot.val] 0
        | .Err e, .error y => ErrRel e y ∧ c' = c ∧ ws' = ws
        | _, _ => False ⦄

/-- `check_receiver(endpoint, thread)`: it succeeds where `State.checkReceiver`
does, and gives its error otherwise.
Feature: `krepi.kernel.ipc`. -/
def CheckReceiver : Prop :=
  Usize64 →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (endpoint thread : objects.ObjectRef),
    EndpointsRepr I c t ws B s → SameLive t s .endpoint →
    ipc.check_receiver I c t endpoint thread ⦃ r =>
      match r, s.checkReceiver (refOf endpoint) (refOf thread) with
      | .Ok (), .ok () => True
      | .Err e, .error y => ErrRel e y
      | _, _ => False ⦄

/-- `has_call(endpoint)`: the answer of `State.hasCall`, or its error.
Feature: `krepi.kernel.ipc`. -/
def HasCall : Prop :=
  Usize64 →
  ∀ (I : ipc.Ipc) (c : ipc.IpcCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State) (endpoint : objects.ObjectRef),
    EndpointsRepr I c t ws B s → SameLive t s .endpoint →
    ipc.has_call I c t endpoint ⦃ r =>
      match r, s.hasCall (refOf endpoint) with
      | .Ok a, .ok b => a = b
      | .Err e, .error y => ErrRel e y
      | _, _ => False ⦄

end Krepi.Statements.Ipc
