module

public import Krepi.Spec.Vm.Operations

/-!
# VM: the acknowledgement of plans and the revocation

`vm::acknowledge(process)` and `vm::revoke_step(process)`
(`docs/domains/memory/vm/contract.md`, `Acknowledgement and reclamation` and `Revocation
at process destruction`).

`acknowledge` is called once the architecture crate has executed the plan in flight of the
VM head of the process, a premise of this specification. It writes the effect of that plan
into the state, a leaf mapped or removed or a frame zeroed, and gives the next step of the
operation, which follows from the cursor and the state alone. The acknowledgement of a
zero plan returns the frame: the credit of its page to the item of its kind, the count of
its region, its place on the chain, its place on the free stack and the next step of the
cursor change in one step of the state, so that no state has a page credited and its frame
not back. The contract orders the writes within it, the credit in the write set and the
frame after the write-back.

`acknowledge` refuses only a call that no composer makes: a reference that does not
resolve, and a VM head without a plan in flight, `InvalidState`. The branches of a frame
that is on no chain, of a credit that the objects component refuses, of a commit whose
next page has no frame and of a cursor whose region is gone give `InvalidState` as well;
the invariants exclude them, and the statement of the errors says that where they hold
only a VM head without a plan is refused.

A step of a revocation gives zero plans alone, from the head of the chain. Neither entry
has a fault-injection point, since both follow plans that have been executed.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (ObjectRef)

/-! ## The return of a frame -/

/-- The return of the frame `f` of the process of slot `i` after its zero plan: its bytes
are 0, one page is credited to the item of its kind, the step `count` of the objects
component, and it leaves the chain for the top of the free stack. -/
def State.returnFrame (s : State) (process : ObjectRef) (i f : Nat) : Except Error State :=
  match s.pool.kindOf i f with
  | none => .error .invalidState
  | some kind => do
    let s ← s.count process kind.item 1 .credit
    pure { s with pool := s.pool.giveBack i f, contents := s.contents.set f 0 }

/-- The return of the frame of the page in flight of a decommit or a release: the count of
the row falls by one with it. It gives the row as well, for the end of a release. The
region of a frame that returns counts it, so its count is not 0 before. -/
def State.returnPage (s : State) (process : ObjectRef) (i : Nat) (w : Work) :
    Except Error (State × Region) := do
  let s ← s.returnFrame process i w.frame
  match (s.spaceAt i).head.startingAt w.region with
  | none => throw .invalidState
  | some r =>
    let r := { r with count := r.count - 1 }
    pure (s.changeHead i (·.change w.region fun _ => r), r)

/-! ## `acknowledge` -/

/-- After the map of a page of a commit: the leaf is written, and the next page is mapped
to the frame that the chain links just before that of the page; or the result. -/
def State.afterMapped (s : State) (i : Nat) (w : Work) : Except Error (State × Step) :=
  let s := s.changeSpace i (·.map ⟨w.page, w.frame, .userReadWrite⟩)
  if w.page + 1 < w.stop then
    match before w.frame (s.pool.chainAt i) with
    | none => .error .invalidState
    | some f => .ok (s.give i (.commit { w with page := w.page + 1, frame := f }))
  else .ok (s.settle i .done)

/-- `vm::acknowledge(process)`: the effect of the plan in flight, and the next step. -/
def State.acknowledge (s : State) (process : ObjectRef) : Except Error (State × Step) := do
  let i ← s.resolve process
  match (s.spaceAt i).head.cursor with
  | none => throw .invalidState
  | some (.commit w) => s.afterMapped i w
  | some (.decommit w false) =>
    pure ((s.changeSpace i (·.unmap w.page)).give i (.decommit w true))
  | some (.decommit w true) =>
    let (s, _) ← s.returnPage process i w
    match (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
    | none => pure (s.settle i .done)
    | some w => pure (s.give i (.decommit w false))
  | some (.mprotect w kind false) =>
    pure ((s.changeSpace i (·.unmap w.page)).give i (.mprotect w kind true))
  | some (.mprotect w kind true) =>
    let s := s.changeSpace i (·.map ⟨w.page, w.frame, kind⟩)
    match (s.spaceAt i).next (·.kind != kind) w.region (w.page + 1) w.stop with
    | none => pure (s.settle i .done)
    | some w => pure (s.give i (.mprotect w kind false))
  | some (.release w false) =>
    pure ((s.changeSpace i (·.unmap w.page)).give i (.release w true))
  | some (.release w true) =>
    let (s, r) ← s.returnPage process i w
    match (s.spaceAt i).next (fun _ => true) w.region (w.page + 1) w.stop with
    | none => pure (s.endRelease i r)
    | some w => pure (s.give i (.release w false))
  | some (.revoke f left) =>
    let s ← s.returnFrame process i f
    match s.pool.chainAt i, left with
    | h :: _, n + 2 => pure (s.give i (.revoke h.frame (n + 1)))
    | [], _ | _, 0 | _, 1 => pure (s.settle i .again)

/-! ## `revoke_step` -/

/-- `vm::revoke_step(process)`: one step of the revocation of the frames of a process
whose tables have been reset. With an empty chain it writes `Regions::new()` into the VM
head, which frees every row, and gives the result; otherwise it gives the zero plan of the
frame at the head of the chain, the first of at most `RELEASE_BATCH`, and the
acknowledgement of the last of them gives `Again`, also when the chain is then empty. -/
def State.revokeStep (s : State) (process : ObjectRef) : Except Error (State × Step) := do
  let i ← s.resolve process
  (s.spaceAt i).head.checkIdle
  match s.pool.chainAt i with
  | [] => pure (s.changeHead i fun _ => .new, .done)
  | h :: rest => pure (s.give i (.revoke h.frame (min RELEASE_BATCH (rest.length + 1))))

end Krepi.Spec.Vm
