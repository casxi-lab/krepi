module

public import Krepi.Spec.Vm.Basic

/-!
# VM: the page pool

`Pool::new`, `Pool::free`, `Pool::next` and the take of a frame, which `Pool::take` and a
commit share, with the return of a frame to the pool
(`docs/domains/memory/vm/contract.md`, `Configuration and the page pool`; `Determinism`,
Frames).

The pool is the range of RAM that the boot carves, as its base and its number of frames;
the free stack; and for each process slot the committed chain of its process, the frames
that it holds with the kind of each. The contract keeps the stack and the chains in the
metadata of the frames, whose links in both directions are here the neighbours of a frame
in the list of its chain. A frame is its number in the pool, so that no rule of this
component reads a physical address; `Pool.new`, `Pool::take` and `Pool::next` alone have
one.

`Pool.new` makes no check, as the contract gives none: that the base is a multiple of
4096, that the frames end within the physical addresses, that there are at least one and
at most `MAX_POOL_PAGES` of them and that each is zero are what the boot wiring passes,
premises of the statement that the state before the boot of the root establishes the
invariants. The bytes of the frames are in the state beside the pool
(`Krepi.Spec.Vm.State`).
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (CountedItem)
open Krepi.Spec.PageTables (PAGE_SIZE)

/-! ## Frames and chains -/

/-- The kind of a frame that a process holds (`Terms`, Frame): committed, taken by a
commit for a page of the process, or loaded, a private page of an image loaded into it. -/
inductive FrameKind where
  | committed
  | loaded
  deriving DecidableEq, Repr, Inhabited

/-- The quota item that counts a frame of the kind (`Quotas`): committed VM pages, or
private pages of loaded images. -/
def FrameKind.item : FrameKind → CountedItem
  | .committed => .committedPages
  | .loaded => .loadedPages

/-- A frame on a committed chain, with its kind. -/
structure Holding where
  frame : Nat
  kind : FrameKind
  deriving DecidableEq, Repr, Inhabited

/-- The frame linked after `f`, away from the head, on a chain, its head first: none at
the end of the chain and for a frame that is not on it. -/
def after (f : Nat) : List Holding → Option Nat
  | [] | [_] => none
  | h :: g :: rest => if h.frame = f then some g.frame else after f (g :: rest)

/-- The frame linked just before `f`, towards the head, on a chain: none at its head and
for a frame that is not on it. -/
def before (f : Nat) : List Holding → Option Nat
  | [] | [_] => none
  | h :: g :: rest => if g.frame = f then some h.frame else before f (g :: rest)

/-! ## The pool -/

/-- `vm::Pool` (`Terms`, Page pool; Committed chain): the physical address of frame 0, the
number of frames, the free stack with its top first, and the committed chain of each
process slot with its head first. -/
structure Pool where
  base : UInt64
  frames : Nat
  stack : List Nat
  chains : List (List Holding)
  deriving DecidableEq, Repr, Inhabited

/-- `Pool::new(base, pages, metadata, processes)`: every frame free, the lowest on top of
the free stack, and an empty chain for each process slot. The metadata that the boot
wiring passes is the storage of the stack and the chains, which the list values stand
for. -/
def Pool.new (base : UInt64) (frames processes : Nat) : Pool :=
  { base, frames, stack := List.range frames, chains := List.replicate processes [] }

/-- `Pool::free()`: the number of the free frames. -/
def Pool.free (p : Pool) : Nat := p.stack.length

/-- The committed chain of process slot `i`. -/
def Pool.chainAt (p : Pool) (i : Nat) : List Holding := p.chains.getD i []

/-- The kind of the frame `f` on the chain of process slot `i`, none when it is not on
it. -/
def Pool.kindOf (p : Pool) (i f : Nat) : Option FrameKind :=
  ((p.chainAt i).find? (·.frame == f)).map (·.kind)

/-! ## Physical addresses -/

/-- The physical address of frame `f`, exact. For the frames of a pool that the boot
wiring passes it fits 64 bits. -/
def Pool.addressOf (p : Pool) (f : Nat) : Nat := p.base.toNat + PAGE_SIZE * f

/-- The frame of the pool at a physical address, none for an address that is not that of a
frame of the pool. -/
def Pool.frameAt (p : Pool) (address : UInt64) : Option Nat :=
  (List.range p.frames).find? (p.addressOf · == address.toNat)

/-! ## Takes and returns -/

/-- The take of a frame of the kind `k` for the process of slot `i`: the top frame of the
free stack, linked at the head of the chain; none when no frame is free. -/
def Pool.take (p : Pool) (i : Nat) (k : FrameKind) : Option (Nat × Pool) :=
  match p.stack with
  | [] => none
  | f :: rest => some (f, { p with stack := rest, chains := p.chains.modify i (⟨f, k⟩ :: ·) })

/-- The return of the frame `f` that the process of slot `i` holds: it leaves the chain at
whatever place it has there and goes on top of the free stack. -/
def Pool.giveBack (p : Pool) (i f : Nat) : Pool :=
  { p with stack := f :: p.stack, chains := p.chains.modify i (·.filter (·.frame != f)) }

/-! ## `Pool::next` -/

/-- `Pool::next(frame)`: for the physical address of a frame of the pool, that of the
frame linked after it on the chain that holds it; none at the end of the chain, for a free
frame and for an address that is not that of a frame of the pool, calls that no composer
makes. It writes nothing. -/
def Pool.next (p : Pool) (frame : UInt64) : Option UInt64 := do
  let f ← p.frameAt frame
  let g ← p.chains.findSome? (after f)
  pure (UInt64.ofNat (p.addressOf g))

end Krepi.Spec.Vm
