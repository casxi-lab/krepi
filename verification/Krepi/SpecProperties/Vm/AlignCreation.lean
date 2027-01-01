module

public import Krepi.SpecProperties.Vm.Invariants
public import Krepi.Spec.Creation.Commit
public import Krepi.Spec.Creation.Plans

/-!
# VM: the alignment with the creation of a process

The commit of a creation charges the private pages of the image of the child with its objects, and
lends them from the page pool (`docs/domains/objects-capabilities/creation/contract.md`, `Child
processes`, After the write-back). The creation component counts the free frames alone,
`freeFrames`, which the commit lowers by the private pages at once, and numbers these pages from 0
in the order of its plans. This component has the frames: `Pool::take` gives the child one for each
page, after the write-back, and `Pool::next` names them to the plans of the creation. Two statements
align them:

- `TakesMatchCreation`: from the state after the charge, as many takes as there are private pages
  succeed, each of the top of the free stack, and leave as many free frames as the creation counts;
- `PrivatePagesInOrder`: the chain of the child then holds the frames in the order of the pages, and
  `Pool::next` gives them one after the other, and none after the last.

The creation component charges the pages and lends the frames in one step, so its count and the
free stack agree before the first take and after the last, and not in between. The boot of the root
takes no frame: its private pages are in its own allocation.
-/

@[expose] public section

namespace Krepi.SpecProperties.Vm

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (Limits ObjectRef)

/-- The physical address of the frame `f`, as `Pool::take` and `Pool::next` give it. -/
def physicalAddress (p : Pool) (f : Nat) : UInt64 := UInt64.ofNat (p.base.toNat + 4096 * f)

/-! ## The takes -/

/-- `n` calls of `Pool::take` for one process, one after the other: the state after the last and the
addresses in the order of the calls; none when one is refused. -/
def takes (process : ObjectRef) : Nat → State → Option (State × List UInt64)
  | 0, s => some (s, [])
  | n + 1, s =>
    match s.take process with
    | .ok (s, address) => (takes process n s).map fun (s, rest) => (s, address :: rest)
    | .error _ => none

/-- Whether a process waits for the takes of its creation: the premise of its operations holds and
no plan is in flight, its chain is empty, and `n` private pages are charged and not yet taken. -/
def Awaits (s : State) (process : ObjectRef) (n : Nat) : Prop :=
  let x := s.spaceAt process.slot.toNat
  s.Running process ∧ x.head.inFlight = false ∧ s.pool.chainAt process.slot.toNat = [] ∧
    x.untaken = n

/-- **The takes of a creation match its count of the free frames** (`Configuration and the page
pool`; `Quotas`).

- The step `spawn` of the objects component, to which the commit of a creation projects with the
  number of the private pages, creates a process that waits for that many takes, and changes nothing
  of the pool.
- For every commit of a creation that succeeds, every state with as many free frames as the creation
  counted before it, and a process that waits for as many takes as the image of the child has
  private pages, these takes succeed. They give the addresses of the frames of the top of the free
  stack, each the top at its call, and link each at the head of the chain, so that of the last take
  heads it. The process has then no page left to take, the other chains and the state of the objects
  component are as they were, and `Pool::free` is what the creation counts after its commit.
Feature: `krepi.kernel.kernel-memory`. -/
def TakesMatchCreation : Prop :=
  (∀ (s s' : State) (creator : ObjectRef) (shares : Limits) (pages caps : UInt64), s.Holds →
    s.other (.kernel (.spawn creator shares pages caps false)) = some s' →
      s'.pool = s.pool ∧ ∃ child : ObjectRef,
        s.occupied child.slot.toNat = false ∧ Awaits s' child pages.toNat) ∧
  ∀ (c c' : Creation.State) (decode : Creation.ClassDecoding) (creator thread : ObjectRef)
    (a : Creation.CommitArguments) (now : UInt64) (given : Creation.Step),
    c.spawnCommit decode creator thread a now false = .ok (c', given) →
      ∃ staged ∈ (c.recordAt creator).staging,
        let n := staged.plan.privatePages c.limits
        ∀ (s : State) (child : ObjectRef), s.Holds → s.pool.free = c.core.freeFrames →
          Awaits s child n → ∃ r ∈ takes child n s,
            let i := child.slot.toNat
            let frames := s.pool.stack.take n
            frames.length = n ∧ r.2 = frames.map (physicalAddress s.pool) ∧
              r.1.pool.stack = s.pool.stack.drop n ∧
              r.1.pool.chainAt i = frames.reverse.map (⟨·, .loaded⟩) ∧
              (∀ j, j ≠ i → r.1.pool.chainAt j = s.pool.chainAt j) ∧
              (r.1.spaceAt i).untaken = 0 ∧ r.1.kernel = s.kernel ∧
              r.1.pool.free = c'.core.freeFrames

/-! ## The private pages -/

/-- The private pages that a list of plans of a creation names, in the order of the plans, each with
the frame that the cursor of the creation holds for it: `frame` for the first, and after the plan
that maps a page `Pool::next` of that frame. -/
def pagesNamed (p : Pool) : Option UInt64 → List Creation.Plan → List (Nat × Option UInt64)
  | _, [] => []
  | frame, .cloneKernel :: rest | frame, .map _ (.bundle _) _ :: rest => pagesNamed p frame rest
  | frame, .copy _ page _ :: rest => (page, frame) :: pagesNamed p frame rest
  | frame, .map _ (.privatePage page) _ :: rest =>
    (page, frame) :: pagesNamed p (frame.bind p.next) rest

/-- **The private pages of a child are the frames of its chain, in order** (`Configuration and the
page pool`, `Pool::next`; the creation of a process, The frame of a private page).

- For a frame on the chain of a process, `Pool::next` gives the address of the frame linked after it
  on that chain, and none for the last; and for an address that is not that of a frame on a chain, a
  free frame among them, it gives none.
- For the plans of the commit of an image, when the chain of the child has a frame for each of its
  private pages, the frame that the cursor of the creation holds at each plan that names the private
  page `k` is the frame `k` of the chain, from the head at 0: that of the last take for the first
  page, and `Pool::next` of the frame of the page before for each next one.
Feature: `krepi.kernel.kernel-memory`. -/
def PrivatePagesInOrder : Prop :=
  ∀ s : State, s.Holds →
    (∀ i < s.pool.chains.length, ∀ k : Nat, ∀ h ∈ (s.pool.chainAt i)[k]?,
      s.pool.next (physicalAddress s.pool h.frame) =
        (s.pool.chainAt i)[k + 1]?.map (physicalAddress s.pool ·.frame)) ∧
    (∀ address : UInt64, (∀ chain ∈ s.pool.chains, ∀ h ∈ chain,
      physicalAddress s.pool h.frame ≠ address) → s.pool.next address = none) ∧
    ∀ (i : Nat) (plan : Loader.Plan) (limits : Loader.Limits),
      let chain := (s.pool.chainAt i).map (physicalAddress s.pool ·.frame)
      chain.length = plan.privatePages limits →
        ∀ named ∈ pagesNamed s.pool chain.head? (Creation.commitPlans plan limits),
          named.1 < chain.length ∧ named.2 = chain[named.1]?

end Krepi.SpecProperties.Vm
