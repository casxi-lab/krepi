module

public import Krepi.Spec.Ipc.State

/-!
# IPC: the call graph and the walk of a call

The call edges and the walk that `call` makes before its first write
(`docs/domains/ipc-waits/ipc/contract.md`, Calls to oneself and cycles):

1. if the bound thread of the endpoint is the caller, the call is refused
   with `SelfCall`;
2. otherwise, from $t_0$, the bound thread, while $t_i$ is live and its call
   is live, queued or delivered, the walk takes $t_{i+1}$, the bound thread
   of the endpoint of that call; if $t_{i+1}$ is the caller, the call is
   refused with `Cycle`;
3. the walk ends without an error at a thread that is not live or has no
   live call.

A queued call is an edge as a delivered one is, and the walk does not read
the time: a wait whose deadline has passed is an edge until its settlement,
which the composer makes before the operation of the transition. Each step
reads the slot of $t_i$, with its wait record and its reply record, and the
slot of the endpoint of its call, and writes nothing. The walk takes at most
the thread capacity less one steps. On the states that the entries reach the
graph has no cycle, and every walk ends within the thread capacity steps,
its last step perhaps to a bound thread that is not live; the caller runs
and has no call, so a walk that reaches it passes only other live threads
and reaches it within the thread capacity less one steps, an invariant of
the properties. A walk that has taken that many steps without reaching the
caller accepts the call.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef)

/-! ## Call edges -/

/-- The endpoint slot of the live call of thread slot `i`, queued or
delivered: the endpoint of its wait. None without a live call. -/
def State.callEndpoint? (s : State) (i : Nat) : Option Nat :=
  if (s.replyAt i).call == .none then none else some (s.waitAt i).source.slot.toNat

/-- The call edge of thread slot `i` (`Terms`, Call edge): the bound thread of
the endpoint of its live call, none without a live call. -/
def State.edge? (s : State) (i : Nat) : Option ObjectRef :=
  (s.callEndpoint? i).map fun e => (s.endpointAt e).bound

/-- Whether the call graph has the edge from thread slot `i` to thread slot
`j`: `i` has a live call whose endpoint has its bound thread in slot `j`. -/
def State.edgeTo (s : State) (i j : Nat) : Bool := (s.edge? i).any (·.slot.toNat == j)

/-! ## The walk -/

/-- One step of the walk from the thread `t`: the bound thread of the
endpoint of its live call, none when `t` is not live or has no live call. -/
def State.walkStep (s : State) (t : ObjectRef) : Option ObjectRef :=
  if s.liveThread t then s.edge? t.slot.toNat else none

/-- Whether the walk from `t` reaches the caller within `n` steps. -/
def State.reaches (s : State) (caller : ObjectRef) : Nat → ObjectRef → Bool
  | 0, _ => false
  | n + 1, t =>
    match s.walkStep t with
    | none => false
    | some t' => t' == caller || s.reaches caller n t'

/-- Whether the walk from `t` ends within `n` steps, at a thread that is not
live or has no live call. -/
def State.walkEnds (s : State) : Nat → ObjectRef → Bool
  | 0, t => (s.walkStep t).isNone
  | n + 1, t =>
    match s.walkStep t with
    | none => true
    | some t' => s.walkEnds n t'

/-- The threads that the walk from `t` visits in at most `n` steps, `t`
first. -/
def State.walkPath (s : State) : Nat → ObjectRef → List ObjectRef
  | 0, t => [t]
  | n + 1, t =>
    t :: match s.walkStep t with
      | none => []
      | some t' => s.walkPath n t'

/-- The items that the walk from `t` reads in at most `n` steps: for each
thread of the walk with a live call, its thread slot and the slot of the
endpoint of its call; two items for each step (`Work bounds`). -/
def State.walkReads (s : State) (n : Nat) (t : ObjectRef) : List Key :=
  (s.walkPath n t).flatMap fun u =>
    match s.callEndpoint? u.slot.toNat with
    | some e => [.thread u.slot.toNat, .endpoint e]
    | none => [.thread u.slot.toNat]

/-- The bound of the walk: the thread capacity less one steps. -/
def State.walkBound (s : State) : Nat := s.threadCapacity - 1

/-- Check 4 of `call`: `SelfCall` when the bound thread is the caller, then
`Cycle` when the walk from the bound thread reaches the caller. -/
def State.checkCycle (s : State) (caller bound : ObjectRef) : Except IpcError Unit :=
  if bound == caller then .error .selfCall
  else if s.reaches caller s.walkBound bound then .error .cycle
  else .ok ()

end Krepi.Spec.Ipc
