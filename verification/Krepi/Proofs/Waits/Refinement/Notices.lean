module

public import Krepi.Statements.Waits.Notices
import Krepi.Proofs.Waits.Refinement.NoticeSlotLemmas
import Krepi.Proofs.Waits.Refinement.NoticesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the notifications that threads wait on

One theorem for each statement of `Krepi.Statements.Waits.Notices`,
whose type is exactly that statement. The proofs of the first two are in
`NoticesLemmas`, those of the other two in `NoticeSlotLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Waits.Refinement.Notices

open Krepi.Statements.Waits

/-- Proves `BootNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem bootNoticesCurrent : BootNoticesCurrent :=
  fun _ h => NoticesLemmas.boot_current h

/-- Proves `StepNoticesCurrent`. Feature: `krepi.kernel.waits`. -/
public theorem stepNoticesCurrent : StepNoticesCurrent :=
  fun _ _ _ hw hs hn h => NoticesLemmas.step_current hw hs hn h

/-- Proves `ReleaseKeepsNotices`. Feature: `krepi.kernel.waits`. -/
public theorem releaseKeepsNotices : ReleaseKeepsNotices :=
  fun _ _ _ _ _ _ _ hn hl hq hi _ _ hS => NoticeSlotLemmas.release_current hn hl hq hi hS

/-- Proves `OccupyKeepsNotices`. Feature: `krepi.kernel.waits`. -/
public theorem occupyKeepsNotices : OccupyKeepsNotices :=
  fun _ _ _ _ _ _ _ _ _ hn hx ho hS => NoticeSlotLemmas.occupy_current hn hx ho hS

end Krepi.Proofs.Waits.Refinement.Notices
