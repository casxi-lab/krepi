module

public import Krepi.Statements.Waits.Notices
public import Krepi.Proofs.Waits.WaitStepLemmas
import Krepi.Proofs.Waits.WaitKeysLemmas
import Krepi.Proofs.Waits.WaitBootLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the notifications that threads wait on stay live

`NoticesCurrent` reads the object table and, of each thread that waits, the kind and the source
of its record and the sources of its registrations. So every change that keeps these keeps it:
`noticesCurrent_of_kept`, with the two cases that the entries need between their writes, the
writes of queues (`noticesCurrent_core`) and those of words (`noticesCurrent_words`).
`noticesCurrent_opened` is the beginning of a wait on notifications that resolve.

No write entry writes the object table (`step_table`). A thread that waits before and after a
step has the wait that it had, and a wait begins on what the lookups of `wait` and of
`wait_set_wait` have resolved, or on no notification at all: `step_current`. After the boot no
thread waits: `boot_current`.
-/

@[expose] public section

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Waits
open Krepi.SpecProperties.Waits (Keeps)
open Krepi.Statements.Waits (NoticesCurrent)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEntryLemmas Krepi.Proofs.Waits.WaitKeysLemmas
open Krepi.Proofs.Waits.WaitBootLemmas Krepi.Proofs.Waits.WaitStepLemmas

namespace Krepi.Proofs.Waits.Refinement.NoticesLemmas

variable {s s' : State} {t : Nat} {e : WriteEntry}

/-! ## What keeps it -/

/-- The threads that wait after a change have the kind, the source and the registered sources
that they had, and the object table is as it was. -/
theorem noticesCurrent_of_kept (hT : s'.table = s.table)
    (h : ∀ t, (s'.waitAt t).kind ≠ .none → (s'.waitAt t).kind = (s.waitAt t).kind ∧
      (s'.waitAt t).source = (s.waitAt t).source ∧
      ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source))
    (hn : NoticesCurrent s) : NoticesCurrent s' := by
  intro t ht
  have hC : s'.threadCapacity = s.threadCapacity := congrArg (·.capacity .thread) hT
  rw [hT]
  refine ⟨fun hk r hr => ?_, fun hk p hp x hx hxk => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h t (by rw [hk]; decide)
    exact (hn t (hC ▸ ht)).1 (h1.symm.trans hk) r (h2.symm.trans hr)
  · obtain ⟨h1, -, h3⟩ := h t (by rw [hk]; decide)
    have hs := h3 p
    rw [hx] at hs
    obtain ⟨y, hy, (e : y.source = x.source)⟩ := Option.map_eq_some_iff.1 hs.symm
    rw [← e] at hxk ⊢
    exact (hn t (hC ▸ ht)).2 (h1.symm.trans hk) p hp y hy hxk

/-- The writes of queues keep it. -/
theorem noticesCurrent_core (h : SameCore s s') (hn : NoticesCurrent s) : NoticesCurrent s' :=
  noticesCurrent_of_kept h.table (fun t _ => ⟨h.kind t, h.source t, h.sources t⟩) hn

/-- The writes of words keep it. -/
theorem noticesCurrent_words (h : SameButWords s s') (hn : NoticesCurrent s) : NoticesCurrent s' :=
  noticesCurrent_of_kept h.table
    (fun t _ => by rw [h.waitAt, h.registrationAt]; exact ⟨rfl, rfl, fun _ => rfl⟩) hn

/-- The beginning of a wait keeps it when the notifications of the new wait resolve: the source
of a direct wait, and the notifications that the thread has registered for one on its wait
set. -/
theorem noticesCurrent_opened {k : WaitKind} {src : Option ObjectRef} {es : List EntryRef}
    {d : UInt64} (hn : NoticesCurrent s)
    (h1 : k = .notification → ∀ r, src = some r → isOk (s.table.resolve r .notification) = true)
    (h2 : k = .waitSet → ∀ p < WAIT_SET_SOURCES, ∀ x, s.registrationAt t p = some x →
      x.source.kind = .notification →
        isOk (s.table.resolve x.source.object .notification) = true) :
    NoticesCurrent (opened s t k src es d) := by
  obtain ⟨hc, -⟩ := modifyWait_frame s t (started · k src es d)
  have hT : (opened s t k src es d).table = s.table := congrArg (·.objects) hc
  intro u hu
  unfold State.threadCapacity at hu
  rw [hT] at hu
  rw [hT, waitAt_opened]
  simp only [registrationAt_opened]
  split
  · rename_i h
    rw [h.1]
    exact ⟨h1, h2⟩
  · exact hn u hu

/-! ## The write entries -/

/-- No write entry writes the object table. -/
theorem step_table (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s') :
    s'.table = s.table := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := writesWithinKeys
  refine congrArg Krepi.Spec.Capabilities.State.objects ?_
  cases e with
  | signal => obtain ⟨_, _, _, h⟩ := h; exact (h1 _ _ _ _ _ hw hs h).1
  | wait => obtain ⟨_, _, _, _, _, hr, h⟩ := h; exact (h2 _ _ _ _ _ _ _ hw hs hr h).1
  | sleep => obtain ⟨_, _, _, _, hr, h⟩ := h; exact (h3 _ _ _ _ _ _ hw hs hr h).1
  | waitSetAdd => obtain ⟨_, _, _, _, -, -, h⟩ := h; exact (h4 _ _ _ _ _ hw hs h).1
  | waitSetRemove => obtain ⟨_, _, -, h⟩ := h; exact (h5 _ _ _ _ hw hs h).1
  | waitSetWait => obtain ⟨_, _, _, _, _, hr, h⟩ := h; exact (h6 _ _ _ _ _ _ _ hw hs hr h).1
  | begin => obtain ⟨_, _, _, _, _, _, _, h⟩ := h; exact (h7 _ _ _ _ _ _ _ _ _ hw hs h).1
  | deliver => obtain ⟨_, h⟩ := h; exact (h8 _ _ _ hw hs h).1
  | complete => obtain ⟨_, _, _, _, h⟩ := h; exact (h9 _ _ _ _ _ _ hw hs h).1
  | sourceReady => obtain ⟨_, _, _, h⟩ := h; exact (h10 _ _ _ _ _ hw hs h).1
  | drain => obtain ⟨_, _, h⟩ := h; exact (h11 _ _ _ _ hw hs h).1
  | unpause => obtain ⟨_, _, _, h⟩ := h; exact (h12 _ _ _ _ _ hw hs h).1
  | cancel => obtain ⟨_, h⟩ := h; exact (h13 _ _ _ hw hs h).1

/-- A notification reference that the component resolves is live. -/
theorem isOk_of_resolved {r : ObjectRef} {i : Nat} (h : s.resolveNotification r = .ok i) :
    isOk (s.table.resolve r .notification) = true := by
  unfold State.resolveNotification at h
  split at h
  · rename_i x hx
    rw [hx]; rfl
  · cases h

/-- A step that begins a wait keeps it: `wait` has looked its notification up, `wait_set_wait`
every source of the wait set, and the other waits are on no notification. -/
theorem noticesCurrent_begins {u : Nat} {k : WaitKind} {src : Option ObjectRef}
    {es : List EntryRef} {d : UInt64} {ws ds : List Nat} (hw : s.WellFormed) (hs : s.Holds)
    (hn : NoticesCurrent s) (h : State.Step e s s') (hb : BeginsBy e s s' u k src es d ws ds) :
    NoticesCurrent s' := by
  have hq : ¬ Quiet e s s' := fun q =>
    quiet_not_begun q ((beginStep_begun_iff hb.toBeginStep).2 rfl)
  have he := hb.entry
  cases e with
  | wait =>
    obtain ⟨a, hd, d, now, w, hr, h⟩ := h
    obtain ⟨f, hf, ⟨-, rfl, -⟩ | ⟨-, -, g, -⟩ | ⟨-, -, -, g⟩⟩ := wait_step hw hs hr h
    · exact hn
    · exact absurd (quiet_words g.same) hq
    · refine noticesCurrent_core g.core (noticesCurrent_opened hn ?_ nofun)
      rintro - r hr'
      obtain rfl := Option.some.inj hr'
      exact isOk_of_resolved (lookupFor_notification hf rfl).1
  | sleep =>
    obtain ⟨a, d, now, w, hr, h⟩ := h
    obtain ⟨-, rfl, -⟩ | ⟨-, -, g⟩ := sleep_step hw hs hr h
    · exact hn
    · exact noticesCurrent_core g.core (noticesCurrent_opened hn nofun nofun)
  | waitSetWait =>
    obtain ⟨a, d, queued, now, w, hr, h⟩ := h
    obtain ⟨-, rfl, -⟩ | ⟨-, -, -, -, g⟩ | ⟨-, he, -, g⟩ := waitSetWait_step hw hs hr h
    · exact hn
    · exact absurd g hq
    · refine noticesCurrent_core g.core (noticesCurrent_opened hn nofun ?_)
      intro _ p hp x hx hk
      exact isOk_of_resolved
        (source_live hw hs.2.2.2.1 hr hp hx hk (checkSources_empty he p hp x hx).1)
  | begin =>
    obtain ⟨c, i, ep, y, z, d, now, h⟩ := h
    have g := begin_step hw hs h
    cases i <;> exact noticesCurrent_core g.core (noticesCurrent_opened hn nofun nofun)
  | _ => exact absurd he (by decide)

/-- Every write entry keeps the notifications that threads wait on live. -/
theorem step_current (hw : s.WellFormed) (hs : s.Holds) (hn : NoticesCurrent s)
    (h : State.Step e s s') : NoticesCurrent s' := by
  have hT := step_table hw hs h
  have of_keeps : (∀ t, (s'.waitAt t).kind ≠ .none → Keeps s s' t) → NoticesCurrent s' := fun g =>
    noticesCurrent_of_kept hT (fun t ht => ⟨(g t ht).1, (g t ht).2.1, (g t ht).2.2.2.2.2.2.1⟩) hn
  rcases step_cases hw hs h with q | ⟨u, r, p, gone, q⟩ | ⟨u, k, src, es, d, ws, ds, q⟩
  · exact of_keeps fun t ht => quiet_keeps q ((q.fields t).1 ▸ ht)
  · exact of_keeps fun t ht => q.keeps t fun hu => ht (hu ▸ q.kind)
  · exact noticesCurrent_begins hw hs hn h q

/-! ## The boot -/

/-- After the boot no thread waits. -/
theorem boot_current (h : s.Boot) : NoticesCurrent s := by
  have hk : ∀ t, (s.waitAt t).kind = .none := fun t => by
    unfold State.waitAt State.threadAt
    rw [(boot_facts h).2.2.1, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  intro t _
  rw [hk]
  exact ⟨nofun, nofun⟩

end Krepi.Proofs.Waits.Refinement.NoticesLemmas
