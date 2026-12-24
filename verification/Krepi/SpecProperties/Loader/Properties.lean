module

public import Krepi.SpecProperties.Loader.Invariants

/-!
# Loader: properties

The cross-cutting properties of the module `loader`, each a proposition that a
theorem below `Krepi.Proofs.Loader` proves, drawn from its requirements
(`docs/domains/runtime-sdk/dispatch/requirements.md`):

1. `NoWritableExecutablePage`: no page of an image that the loading component
   accepts would be mapped writable and executable (DISP-R10).
2. `SegmentsBelowGuard`: every segment lies in the window below the guard, so no
   segment has a byte of the guard or of the stack (DISP-R11).
3. `CommitWithinPrivatePages`: a commit is accepted only with private pages within
   the limit, counted with those of the stack, and with an entry whose whole
   instruction lies in an RX segment (DISP-R10).
4. `LimitsKeepWindow`: with the limits that the boot accepts, the window of every
   child ends at most at the VM window, holds a page for the segments below its
   guard and its stack, and needs no more tables than the table pool leaves
   (DISP-R11, DISP-R12).

The first three are of the reachable plans of any limits (`Plan.Reachable`), one
value of the limits for all the steps of a plan and its commit, whether or not the
step `Limits` accepts them.
-/

@[expose] public section

namespace Krepi.SpecProperties.Loader

open Krepi.Spec.Loader

/-- **No page is writable and executable.** For any limits and every plan that
`Plan::new` and segment steps with these limits form, no page `n` is a page of the
stack or of a segment whose access has W, and also a page of a segment whose access
has X. That holds of one segment, since no step accepts W with X; of two segments,
since they share no page; and of the stack, since the guard lies between it and the
segments. -/
def NoWritableExecutablePage : Prop :=
  ∀ (l : Limits) (p : Plan), Plan.Reachable l p →
    ∀ n : Nat, ¬ (p.writablePage l n = true ∧ p.executablePage n = true)

/-- **Every segment lies below the guard.** For any limits and every plan that they
form, each address `a` of a segment is at least `IMAGE_BASE` and below the guard
page of the window, and is therefore in neither the guard nor the stack. -/
def SegmentsBelowGuard : Prop :=
  ∀ (l : Limits) (p : Plan), Plan.Reachable l p → ∀ s ∈ p.segments, ∀ a : Nat,
    s.address.toNat ≤ a → a < s.address.toNat + s.memoryBytes.toNat →
      0x4020000000 ≤ a ∧
        a + 4096 * (l.imageStackPages.toNat + 1) < 0x4020000000 + 4096 * l.imageWindowPages.toNat ∧
        l.inGuard a = false ∧ l.inStack a = false

/-- **An accepted commit is within the private pages.** For any limits and every plan
that they form, a commit at `entry` that is accepted gives the pages of the RW
segments and of the stack, at most `image_private_pages`, and `entry` starts an
instruction whose four bytes lie in an RX segment of the plan. -/
def CommitWithinPrivatePages : Prop :=
  ∀ (l : Limits) (p : Plan) (entry : UInt64) (n : Nat), Plan.Reachable l p →
    validate (some p) (.commit entry) l = .ok (.commit n) →
      n = privatePagesOf p.segments + l.imageStackPages.toNat ∧
        n ≤ l.imagePrivatePages.toNat ∧ entry.toNat % 4 = 0 ∧
        ∃ s ∈ p.segments, s.flags = 5 ∧ s.address.toNat ≤ entry.toNat ∧
          entry.toNat + 4 ≤ s.address.toNat + s.memoryBytes.toNat

/-- **The accepted limits keep the window.** When the step `Limits` accepts limits
with the facts of a boot, it gives them as they were, and with them:

- the window starts at `IMAGE_BASE` and ends at most at `IMAGE_END`, `0x4040000000`,
  where the VM window starts;
- the stack is the highest `image_stack_pages` pages of the window, the guard is the
  page below it, and both lie above `IMAGE_BASE` by a page at least, which a segment
  may take;
- the stack is within the private pages of an image, and no image has more than 8
  segments;
- the level 2 tables of the window and of the VM window, a level 3 table for each 2
  MiB of the window, and one of the VM window are at most the tables that the table
  pool of the child leaves. -/
def LimitsKeepWindow : Prop :=
  ∀ (plan : Option Plan) (b : Boot) (l l' : Limits),
    validate plan (.limits b) l = .ok (.limits l') →
      l' = l ∧ l.top = 0x4020000000 + 4096 * l.imageWindowPages.toNat ∧ l.top ≤ IMAGE_END ∧
        IMAGE_END = 0x4040000000 ∧
        (∀ a : Nat, l.inStack a = true ↔
          l.top - 4096 * l.imageStackPages.toNat ≤ a ∧ a < l.top) ∧
        (∀ a : Nat, l.inGuard a = true ↔
          l.top - 4096 * (l.imageStackPages.toNat + 1) ≤ a ∧
            a < l.top - 4096 * l.imageStackPages.toNat) ∧
        0x4020000000 + 4096 ≤ l.top - 4096 * (l.imageStackPages.toNat + 1) ∧
        l.imageStackPages.toNat ≤ l.imagePrivatePages.toNat ∧ l.imageSegments.toNat ≤ 8 ∧
        l.imageWindowPages.toNat ≤ 512 * (b.tables.toNat - 3)

end Krepi.SpecProperties.Loader
