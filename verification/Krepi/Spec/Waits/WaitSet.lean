module

public import Krepi.Spec.Waits.Record

/-!
# Waits: registrations and waits on a wait set

`waits::check_source`, `waits::wait_set_add`, `waits::wait_set_remove`,
`waits::sources` and `waits::wait_set_wait` of the contract's entry table
(`docs/domains/ipc-waits/waits/contract.md`), with the rules of `Wait sets`,
`Deadlines and sleep` and `Check and execute`.

`check_source(caller, position, handle)` checks that the position is below
`WAIT_SET_SOURCES` (`InvalidPosition`) and makes one lookup: for a
notification with WAIT when the slot that the handle names holds a
notification capability, otherwise for an endpoint with RECEIVE, so that a
capability of another kind fails with `WrongType`. It gives the source.

`wait_set_add(caller, position, source)` registers a source that
`check_source` gave and, for an endpoint, whose bound thread
`ipc::check_receiver` found to be the caller: it checks the position
(`InvalidPosition`, which answers a call that no composer makes), that no
other position registers the same object (`DuplicateSource`) and that the
position is free (`PositionOccupied`).

`wait_set_remove(caller, position)` checks the position (`InvalidPosition`) and
that it holds a registration (`PositionEmpty`), and clears it.

`sources(caller)` gives, by position, the endpoints that are registered and
live, for which the composer reads `ipc::has_call`; an endpoint that has been
released is not given, and `wait_set_wait` finds it removed by its own lookup.

`wait_set_wait(caller, deadline, queued, now)`, with `queued` the answers of
`ipc::has_call` by position, checks that the wait set holds a registration
(`EmptyWaitSet`). Then a deadline that has passed ends the call at once with
`Timeout`, the registrations kept; otherwise each registration is looked up
again: a position whose lookup fails is removed, and another is ready when
the word of its notification is not 0 or a call is queued on its endpoint.
When a position is ready or removed, the call returns at once with success and
both sets, the removed registrations cleared. Otherwise the wait blocks,
unless the generation of the thread is $2^{64} - 1$ (`GenerationExhausted`):
the thread joins the tail of the waiter queue of each notification source and,
with a deadline, the deadline table. The answer at a position whose lookup
fails or that registers a notification is not read.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)

/-! ## `waits::check_source` -/

/-- The kind for which `check_source` looks up the handle `h`: a notification
when the slot that it names, as the caller sees it, holds a notification
capability, an endpoint otherwise. -/
def State.sourceKind (s : State) (p : Party) (h : UInt64) : SourceKind :=
  let e := s.caps.view p.process (Capabilities.Handle.slot h)
  if e.filled && e.kind == .notification then .notification else .endpoint

/-- `waits::check_source(caller, position, handle)`: the position, then the
lookup of the handle for the kind of its capability, and the source that it
names. It writes nothing. -/
def State.checkSource (s : State) (p : Party) (position h : UInt64) :
    Except WaitsError Source := do
  if WAIT_SET_SOURCES ≤ position.toNat then throw .invalidPosition
  let k := s.sourceKind p h
  let f ← (s.caps.lookupFor p.process h k.use).mapError .ofCapability
  pure ⟨k, f.object, f.entry⟩

/-! ## `waits::wait_set_add` and `waits::wait_set_remove` -/

/-- `waits::wait_set_add(caller, position, source)`: the three checks in their
order, then the registration, in no queue. -/
def State.waitSetAdd (s : State) (p : Party) (position : UInt64) (x : Source) :
    Except WaitsError State := do
  if WAIT_SET_SOURCES ≤ position.toNat then throw .invalidPosition
  let t := p.thread.slot.toNat
  if (s.positionsWith t (·.object == x.object)).any (· != position.toNat) then
    throw .duplicateSource
  if (s.registrationAt t position.toNat).isSome then throw .positionOccupied
  pure (s.setRegistration t position.toNat (some ⟨x, .none⟩))

/-- The keys of the write set of `wait_set_add`: the slot of the caller, none
for a call that it refuses. -/
def State.waitSetAddKeys (s : State) (p : Party) (position : UInt64) (x : Source) : List Key :=
  if isOk (s.waitSetAdd p position x) then [.thread p.thread.slot.toNat] else []

/-- `waits::wait_set_remove(caller, position)`: the position, a registration at
it, then the registration cleared. -/
def State.waitSetRemove (s : State) (p : Party) (position : UInt64) :
    Except WaitsError State := do
  if WAIT_SET_SOURCES ≤ position.toNat then throw .invalidPosition
  let t := p.thread.slot.toNat
  if (s.registrationAt t position.toNat).isNone then throw .positionEmpty
  pure (s.setRegistration t position.toNat none)

/-- The keys of the write set of `wait_set_remove`: the slot of the caller,
none for a call that it refuses. -/
def State.waitSetRemoveKeys (s : State) (p : Party) (position : UInt64) : List Key :=
  if isOk (s.waitSetRemove p position) then [.thread p.thread.slot.toNat] else []

/-! ## `waits::sources` -/

/-- `waits::sources(caller)`: by position, the reference of the endpoint that
the position registers, none for a position that is free, that registers a
notification or whose endpoint is not live. It writes nothing. -/
def State.sources (s : State) (p : Party) : List (Option ObjectRef) :=
  positions.map fun i =>
    match s.registrationAt p.thread.slot.toNat i with
    | some r =>
      if r.source.kind == .endpoint && isOk (s.table.resolve r.source.object .endpoint) then
        some r.source.object
      else none
    | none => none

/-! ## `waits::wait_set_wait` -/

/-- Whether the source of a registration of `p` is removed: the lookup of its
capability, with its kind and right, fails (`Wait sets`, Wait). -/
def State.sourceRemoved (s : State) (p : Party) (x : Source) : Bool :=
  !isOk (s.caps.lookupFor p.process (handleOf x.entry) x.kind.use)

/-- The report of a wait set of `p` when it is checked (`Wait sets`, Wait): the
positions whose sources are removed; and of the others as ready those of a
notification whose word is not 0 and those of an endpoint on which a call is
queued, as the answers `queued` give it by position. -/
def State.checkSources (s : State) (p : Party) (queued : List Bool) : Report :=
  let t := p.thread.slot.toNat
  ⟨positions.filter fun i => (s.registrationAt t i).any fun r =>
      !s.sourceRemoved p r.source &&
        match r.source.kind with
        | .notification => s.signalled r.source
        | .endpoint => queued.getD i false,
    s.positionsWith t (s.sourceRemoved p)⟩

/-- Whether a report names no position. -/
def Report.isEmpty (r : Report) : Bool := r.ready.isEmpty && r.removed.isEmpty

/-- The block of the wait of thread slot `t` on its wait set: its wait begun,
and the thread at the tail of the waiter queue of each notification
source. -/
def State.blockSources (s : State) (t : Nat) (deadline : UInt64) : State :=
  (s.sourceSlots t).foldl (fun s i => s.append (.waiters i) t)
    (s.startWait t .waitSet none [] deadline)

/-- The keys of the block of a wait on a wait set: the slot of the caller with
its neighbours in the deadline table, and for each notification source its
slot and the last thread of its waiter queue. -/
def State.blockSourcesKeys (s : State) (t : Nat) (deadline : UInt64) : List Key :=
  s.startKeys t deadline ++ (s.sourceSlots t).flatMap (s.appendKeys <| .waiters ·)

/-- `waits::wait_set_wait(caller, deadline, queued, now)`: a registration, then
`Timeout` at once, the report at once with the removed registrations cleared,
or the block of the caller. -/
def State.waitSetWait (s : State) (p : Party) (deadline : UInt64) (queued : List Bool)
    (now : UInt64) : Except WaitsError (State × WaitReturn) := do
  let t := p.thread.slot.toNat
  if (s.positionsWith t fun _ => true).isEmpty then throw .emptyWaitSet
  if passed deadline now then return (s, .results (.only .timeout))
  let r := s.checkSources p queued
  if !r.isEmpty then
    return (s.clearPositions t r.removed, .results ⟨.success, .report r⟩)
  if (s.waitAt t).generation.toNat == GENERATION_LIMIT then throw .generationExhausted
  pure (s.blockSources t deadline, .blocked)

/-- The keys of the write set of `wait_set_wait`: none for a call that it
refuses or that clears no registration; the slot of the caller for one that
returns at once with a removed position; and the items of its block. -/
def State.waitSetWaitKeys (s : State) (p : Party) (deadline : UInt64) (queued : List Bool)
    (now : UInt64) : List Key :=
  match s.waitSetWait p deadline queued now with
  | .ok (_, .blocked) => s.blockSourcesKeys p.thread.slot.toNat deadline
  | .ok (_, .results ⟨_, .report r⟩) =>
    if r.removed.isEmpty then [] else [.thread p.thread.slot.toNat]
  | _ => []

end Krepi.Spec.Waits
