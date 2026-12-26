module

public import Krepi.Statements.Waits.Notifications
public import Krepi.Proofs.Waits.Refinement.AppendLemmas
public import Krepi.Proofs.Waits.Refinement.LookupsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the signal and the wait on a notification

`signal` and `wait`, each in the form of its statement. An entry has first an equation of its code
on every path (`signal_code_eq`, `wait_code_eq`), over the view that the copies read, whether or
not the buffer takes the keys. Both write the word of the notification under its staged key
(`put_word_spec`). A signal then ends the wait of the first direct waiter or of the first waiter
(`signal_end_spec`); the word of a direct waiter is 0 before that end, as `signal_eq` has it. A
wait that finds no bits begins and joins the two queues of the notification (`block_wait_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff eq_of_spec word64_toNat word64_eq_iff
  word64_inj)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas (startWait_core)
open Krepi.Proofs.Waits.Refinement.CapsLemmas (foundOf)
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.NoticesLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas Krepi.Proofs.Waits.Refinement.SpecLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-! ## The word of a notification -/

/-- The copies with the word `a` in the notification `o`. -/
abbrev putWord (w : waits.Waits) (wc : waits.WaitCopies) (o : objects.ObjectRef) (a : U64) :
    waits.WaitCopies :=
  (copies w).putNotice wc { (viewOf w wc).noticeOf o with word := a }

theorem shaped_putWord (h : WaitsShaped wc) (o : objects.ObjectRef) (a : U64) :
    WaitsShaped (putWord w wc o a) :=
  (shaped_stable w (.Waiters o)).notice nofun _ _ h

/-- The key of a present notification is staged and its word is written. -/
theorem put_word_spec (hU : Usize64) (h : StateRepr w wc t ws B s) {o : objects.ObjectRef}
    (ho : Present s.table .notification o.slot.val o)
    (hR : Room B [.slot .notification o.slot.val] 0) (a : U64) :
    objects.write_set.WriteSet.stage ws t (.Slot .Notification o.slot) ⦃ _ ws' =>
      Wrote w wc (putWord w wc o a) t ws ws' s (setWord s o.slot.val (word64 a))
        [.slot .notification o.slot.val] ∧
      (putWord w wc o a).completion = wc.completion ⦄ := by
  obtain ⟨⟨u, b⟩, e, g⟩ := spec_iff.1 (stage_wrote hU h (k := .Slot .Notification o.slot) rfl hR)
  obtain ⟨B₁, h₁, -, x₁⟩ := Wrote.room (ks' := []) g h hR fun k hk => hk
  obtain ⟨g₂, n₂⟩ := eq_of_spec (set_word_eq h.shaped o a)
    (set_word_spec h₁ ho ((x₁ _).2 (.inr List.mem_cons_self)) a)
  rw [e]
  exact (spec_ok _).2 ⟨Wrote.trans g g₂ rfl, n₂⟩

/-! ## Signal -/

/-- `signal` on every path: without bits or without a notification nothing is written; otherwise
the key is staged and the word written, cleared for a direct waiter, and at most one wait ends. -/
theorem signal_code_eq (h : WaitsShaped wc) (T : capabilities.Tables) (x : waits.SignalTarget)
    (b : U64) : waits.signal w wc T t ws x b = (do
      if b = 0#u64 then ok (.Err .InvalidBits, wc, t, putBack t, ws) else
        let (y, _, _) ← waits.signalled T t x
        match y with
        | .Err e => ok (.Err e, wc, t, putBack t, ws)
        | .Ok o =>
          let n := (viewOf w wc).noticeOf o
          let (_, ws₁) ← objects.write_set.WriteSet.stage ws t (.Slot .Notification o.slot)
          match n.direct.first, n.waiters.first with
          | some j, _ =>
            let V := viewOf w (putWord w wc o 0#u64)
            let (y, wc', ws') ← waits.end_wait w (putWord w wc o 0#u64) t ws₁ (V.wait j.val).wait
              (endingOf V (V.wait j.val).wait (.Success
                (Std.Array.make 5#usize [n.word ||| b, 0#u64, 0#u64, 0#u64, 0#u64])))
            ok (.Ok y, wc', t, putBack t, ws')
          | none, some j =>
            let V := viewOf w (putWord w wc o (n.word ||| b))
            let (y, wc', ws') ← waits.end_wait w (putWord w wc o (n.word ||| b)) t ws₁
              (V.wait j.val).wait (reportedEnd V (V.wait j.val).wait.thread noMarks noMarks)
            ok (.Ok y, wc', t, putBack t, ws')
          | none, none => ok (.Ok none, putWord w wc o (n.word ||| b), t, putBack t, ws₁)) := by
  rw [waits.signal]
  by_cases hb : b = 0#u64
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  have hm : ∃ m, waits.signalled T t x = (do let y ← m; ok (y, t, putBack t)) := by
    rw [signalled_eq]
    cases x with
    | Handle p hd =>
      exact ⟨do
        let r ← capabilities.Tables.lookup T t p.process hd .Notification
          capabilities.Rights.SIGNAL
        ok (mapResult (·.object) refusedIn r), by simp only [Aeneas.Std.bind_assoc, bind_ok]⟩
    | Reference o =>
      exact ⟨do
        let r ← objects.table.ObjectTable.resolve t o .Notification
        ok (mapResult (fun _ => o) refusal r), by simp only [Aeneas.Std.bind_assoc, bind_ok]⟩
  obtain ⟨m, hm⟩ := hm
  rw [ite_eq_right hb, ite_eq_right hb, hm, Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind m) (funext fun y => ?_)
  cases y with
  | Err e => simp only [bind_ok, uncurry_apply_pair, branch_err, from_residual_err]; rfl
  | Ok o =>
    simp only [bind_ok, uncurry_apply_pair, branch_ok, notification_of_eq h, lift,
      notification_key_eq, set_word_eq h, waits_no_position_eq]
    refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
    cases ((viewOf w wc).noticeOf o).direct.first with
    | some j =>
      simp only [uncurry, wait_at_eq (shaped_putWord h o _), ending_eq (shaped_putWord h o _),
        bind_ok]
      rfl
    | none =>
      cases ((viewOf w wc).noticeOf o).waiters.first with
      | some j =>
        simp only [uncurry, wait_at_eq (shaped_putWord h o _),
          reported_eq (shaped_putWord h o _), bind_ok]
        rfl
      | none => rfl

/-- The word is written and then the wait of the thread `j` ends with the results `r`: the thread
is made ready, and the completion has the results. -/
theorem signal_end_spec (hU : Usize64) (h : StateRepr w wc t ws B s) (hw : s.WellFormed)
    (hs : Settled s) (hN : NoticesCurrent s) {o : objects.ObjectRef}
    (ho : Present s.table .notification o.slot.val o) (a : U64) {j : U32}
    (hk : (s.waitAt j.val).kind ≠ .none) {e : waits.Ending} {r : Results}
    (he : Shows s.table (viewOf w (putWord w wc o a)) (viewOf w (putWord w wc o a))
        (setWord s o.slot.val (word64 a)) → NoticesCurrent (setWord s o.slot.val (word64 a)) →
      EndsAs e (some r) none [])
    (hR : Room B (.slot .notification o.slot.val :: (s.endKeys j.val).map itemKey) 0) :
    ∃ u b₁ y wc' ws',
      objects.write_set.WriteSet.stage ws t (.Slot .Notification o.slot) = ok (u, b₁) ∧
      waits.end_wait w (putWord w wc o a) t b₁ ((viewOf w (putWord w wc o a)).wait j.val).wait e =
        ok (y, wc', ws') ∧
      y.map refOf = some (s.threadRef j.val) ∧
      Wrote w wc wc' t ws ws' s
        ((setWord s o.slot.val (word64 a)).endWait j.val (some r) none [])
        (.slot .notification o.slot.val :: (s.endKeys j.val).map itemKey) ∧
      ∃ d, wc'.completion = some d ∧ Handed s j.val d r := by
  obtain ⟨⟨u, b₁⟩, e₁, w₁, -⟩ := spec_iff.1 (put_word_spec hU h ho (Room.mono hR (fun k hk =>
    .inr (List.mem_singleton.1 hk ▸ List.mem_cons_self)) (Nat.le_refl 0)) a)
  obtain ⟨B₁, h₁, R₁, -⟩ := Wrote.room (ks' := (s.endKeys j.val).map itemKey) w₁ h hR
    fun k hk => hk
  obtain ⟨k₁, k₂, k₃, k₄⟩ := setWord_kept (i := o.slot.val) (a := word64 a) hw hs hN
  have he := he (shows_of_repr h₁) k₃
  rw [← k₄] at R₁
  obtain ⟨⟨y, c₂, b₂⟩, e₂, hy, w₂, hc⟩ :=
    spec_iff.1 (end_wait_spec hU h₁ k₁ k₂ k₃ hk rfl he R₁)
  rw [k₄] at w₂
  refine ⟨u, b₁, y, c₂, b₂, e₁, e₂, ?_, Wrote.trans w₁ w₂ rfl,
    match c₂.completion, hc with | none, hc => hc.elim | some d, hc => ⟨d, rfl, hc⟩⟩
  rw [show y = _ from hy]
  rcases e with ⟨_ | v, _ | p, g⟩
  · exact he.outcome.elim
  · exact he.outcome.elim
  · exact congrArg some ((shows_of_repr h₁).waiting hk).1.1
  · cases he.pause

theorem signal_refines : Signal := by
  intro hU w wc T t ws B s target bits x b keys h hL hw hs hN hR
  rw [signal_code_eq h.shaped]
  by_cases hb : bits = 0#u64
  · rw [ite_eq_left hb, show s.signal x b = .error .invalidBits from by subst hb; rfl]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hb' : b ≠ 0 := fun e => hb (word64_inj.1 (show word64 bits = word64 0#u64 from e))
  rw [ite_eq_right hb]
  rcases signalled_spec hU h target hL with ⟨e, hx, hr⟩ | ⟨o, hx, hr, ho⟩ <;>
    rw [hx, bind_ok, uncurry_apply_pair]
  · rw [show s.signal x b = _ from signal_refused hb' hr]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hn := (shows_of_repr h).noticeOf ho
  have h1 : (s.notificationAt o.slot.val).word ||| b =
      word64 (((viewOf w wc).noticeOf o).word ||| bits) := by
    rw [← show word64 ((viewOf w wc).noticeOf o).word = (s.notificationAt o.slot.val).word from
      congrArg Notification.word hn, eq_comm, word64_eq_iff, UInt64.toNat_or, word64_toNat,
      word64_toNat, UScalar.val_or]
  have h2 : (s.notificationAt o.slot.val).direct.first =
    ((viewOf w wc).noticeOf o).direct.first.map (·.val) :=
      congrArg (fun n : Notification => n.direct.first) hn.symm
  have h3 : (s.notificationAt o.slot.val).waiters.first =
    ((viewOf w wc).noticeOf o).waiters.first.map (·.val) :=
      congrArg (fun n : Notification => n.waiters.first) hn.symm
  have hs' := (holds_iff.1 hs).1
  have hK : keys = _ := congrArg (List.map itemKey) (signalKeys_eq hb' hr)
  clear_value keys; subst hK
  rw [show s.signal x b = _ from signal_eq hb' hr]
  dsimp only
  cases hd : ((viewOf w wc).noticeOf o).direct.first with
  | some j =>
    rw [hd] at h2
    rw [h2] at hR ⊢
    have hk := kind_of_mem_queuesOf
      ((first_of_settled hw hs' (.direct o.slot.val)).2 j.val h2)
    have hv : OutcomeRel (.Success (Std.Array.make 5#usize
          [((viewOf w wc).noticeOf o).word ||| bits, 0#u64, 0#u64, 0#u64, 0#u64]))
        (.success (.bits ((s.notificationAt o.slot.val).word ||| b))) :=
      congrArg (· :: [0, 0, 0, 0]) h1.symm
    obtain ⟨u, b₁, y, wc', ws', e₁, e₂, hy, hW, hc⟩ := signal_end_spec hU h hw hs' hN ho 0#u64 hk
      (fun S N => (S.ending N hk hv).1) hR
    simp only [e₁, bind_ok, uncurry_apply_pair, e₂]
    exact (spec_ok _).2 ⟨tableKept_refl t, hy, hW, _, hr, by rw [signalEnds, h2]; exact hc⟩
  | none =>
    rw [hd] at h2
    cases hf : ((viewOf w wc).noticeOf o).waiters.first with
    | some j =>
      rw [hf] at h3
      rw [h2, h3] at hR ⊢
      have hk := waitSet_of_first hw hs' h2 h3
      obtain ⟨u, b₁, y, wc', ws', e₁, e₂, hy, hW, hc⟩ := signal_end_spec hU h hw hs' hN ho
        (((viewOf w wc).noticeOf o).word ||| bits) (by rw [hk]; nofun)
        (fun S N => S.reported N hk (ready := []) (gone := []) (b := noMarks) (c := noMarks)
          (fun _ => Iff.rfl) fun _ => Iff.rfl) hR
      rw [← h1] at hW hc
      simp only [e₁, bind_ok, uncurry_apply_pair, e₂]
      exact (spec_ok _).2 ⟨tableKept_refl t, hy, hW, _, hr, by
        rw [signalEnds, h2, h3]; exact hc⟩
    | none =>
      rw [hf] at h3
      rw [h2, h3] at hR ⊢
      obtain ⟨⟨u, b₁⟩, e₁, hW, hc⟩ := spec_iff.1 (put_word_spec hU h ho hR
        (((viewOf w wc).noticeOf o).word ||| bits))
      rw [← h1] at hW
      simp only [e₁, bind_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨tableKept_refl t, rfl, hW, _, hr, by
        rw [signalEnds, h2, h3]; exact hc⟩

/-! ## Wait -/

/-- Whether a deadline has passed is the same on both sides. -/
theorem passedIn_eq (d n : U64) : passedIn d n = passed (word64 d) (word64 n) := by
  simp only [passedIn, passed, bne, word64_beq_zero, word64_toNat, ne_eq, decide_not]
  rfl

/-- `wait` on every path: the error of the lookup and of the last generation and the return of a
time that has passed write nothing; bits are taken at once; otherwise the wait begins and the
thread joins the two queues of the notification. -/
theorem wait_code_eq (h : WaitsShaped wc) (T : capabilities.Tables) (c : waits.Party)
    (hd d n : U64) : waits.wait w wc T t ws c hd d n = (do
      let y ← capabilities.Tables.lookup T t c.process hd .Notification capabilities.Rights.WAIT
      match y with
      | .Err e => ok (.Err (refusedIn e), wc, t, putBack t, ws)
      | .Ok f =>
        let a := ((viewOf w wc).noticeOf f.object).word
        if passed (word64 d) (word64 n) = true then
          ok (.Ok (.Results .Timeout), wc, t, putBack t, ws)
        else if word64 a ≠ 0 then do
          let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Notification f.object.slot)
          ok (.Ok (.Results (.Success (Std.Array.make 5#usize [a, 0#u64, 0#u64, 0#u64, 0#u64]))),
            putWord w wc f.object 0#u64, t, putBack t, ws')
        else if (word64 ((viewOf w wc).waitOf c.thread).generation).toNat = GENERATION_LIMIT then
          ok (.Err .GenerationExhausted, wc, t, putBack t, ws)
        else do
          let (c₁, b₁) ← waits.start_wait w wc t ws c.thread .Notification (some f.object)
            (Std.Array.make 2#usize [some f.entry, none]) d
          let (c₂, b₂) ← waits.append w c₁ t b₁ (.Waiters f.object) c.thread.slot
          let (c₃, b₃) ← waits.append w c₂ t b₂ (.Direct f.object) c.thread.slot
          ok (.Ok .Blocked, c₃, t, putBack t, b₃)) := by
  rw [waits.wait]
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [found_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok f =>
    have hz : ∀ a : U64, (a != 0#u64) = true ↔ word64 a ≠ 0 := fun a => by
      rw [bne_iff_ne]; exact not_congr (word64_inj (y := 0#u64)).symm
    have hg : waits.records.check_generation ((viewOf w wc).waitOf c.thread) =
        ok (if (word64 ((viewOf w wc).waitOf c.thread).generation).toNat = GENERATION_LIMIT then
          .Err .GenerationExhausted else .Ok ()) := by
      rw [check_generation_eq, word64_toNat]; rfl
    simp only [found_eq, mapResult, id, branch_ok, bind_ok, passed_eq, passedIn_eq,
      notification_of_eq h, notification_key_eq, set_word_eq h, wait_of_eq h, hz, hg]
    by_cases hl : (word64 ((viewOf w wc).waitOf c.thread).generation).toNat = GENERATION_LIMIT
    · simp only [hl, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
    · simp only [hl, ↓reduceIte, branch_ok, bind_ok]; rfl

/-- The block of `wait`: the wait begins, and the thread joins the waiter queue and then the direct
queue of the notification. -/
theorem block_wait_spec (hU : Usize64) (h : StateRepr w wc t ws B s) (hw : s.WellFormed)
    (hs : Settled s) (hN : NoticesCurrent s) {c : waits.Party} (hr : s.PartyRuns (partyOf c))
    {x : UInt64} {f : capabilities.Found}
    (hf : s.caps.lookupFor (partyOf c).process x .wait = .ok (foundOf f)) (d : U64)
    (hg : (s.waitAt c.thread.slot.val).generation.toNat ≠ GENERATION_LIMIT)
    (hR : Room B ((s.blockWaitKeys c.thread.slot.val f.object.slot.val (word64 d)).map
      itemKey) 0) : ∃ c₁ b₁ c₂ b₂ c₃ b₃,
      waits.start_wait w wc t ws c.thread .Notification (some f.object)
        (Std.Array.make 2#usize [some f.entry, none]) d = ok (c₁, b₁) ∧
      waits.append w c₁ t b₁ (.Waiters f.object) c.thread.slot = ok (c₂, b₂) ∧
      waits.append w c₂ t b₂ (.Direct f.object) c.thread.slot = ok (c₃, b₃) ∧
      Wrote w wc c₃ t ws b₃ s (s.blockWait c.thread.slot.val (foundOf f) (word64 d))
        ((s.blockWaitKeys c.thread.slot.val f.object.slot.val (word64 d)).map itemKey) ∧
      c₃.completion = wc.completion := by
  have hi : (partyOf c).thread.slot.toNat = c.thread.slot.val := refOf_slot_toNat c.thread
  have hj : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat f.object
  obtain ⟨g, m₁, m₂⟩ := joined_notification (d := word64 d) hw hs hN hr hf
  rw [hi, hj] at m₁ m₂
  rw [hi] at g
  have hO : Present s.table .notification f.object.slot.val f.object :=
    present_of_isOk (k := .notification) rfl
      (isOk_of_resolved (r := (foundOf f).object) (lookupFor_notification hf rfl).1)
  -- the keys of the two queues, over the state before
  obtain ⟨m₁, k₁, j₁⟩ := g.append m₁ nofun List.not_mem_nil
  obtain ⟨m₂, k₂, j₂⟩ := j₁.append m₂ nofun (by simp)
  rw [State.blockWaitKeys, List.map_append, List.map_append] at hR ⊢
  obtain ⟨⟨c₁, b₁⟩, e₁, w₁, n₁⟩ := spec_iff.1 (start_wait_spec hU h hw hs (present_of_runs hr)
    (hi ▸ hr.2.1) hg (k := .Notification) rfl nofun (src := some f.object)
    (es := Std.Array.make 2#usize [some f.entry, none]) (l := [(foundOf f).entry]) rfl
    (by exact fun h => nomatch h) (d := d) (Room.mono hR (fun k hk =>
      .inr (List.mem_append_left _ (List.mem_append_left _ hk))) (Nat.le_refl 0)))
  have t₁ := (startWait_core s c.thread.slot.val .notification (some (foundOf f).object)
    [(foundOf f).entry] (word64 d)).table
  obtain ⟨B₁, h₁, R₁, x₁⟩ := Wrote.room w₁ h hR fun k hk => List.mem_append_left _ hk
  rw [← k₁] at R₁
  obtain ⟨⟨c₂, b₂⟩, e₂, w₂, n₂⟩ := spec_iff.1 (append_spec hU h₁ g.chained g.notices
    (q := .Waiters f.object) (t₁ ▸ hO) m₁ ((x₁ _).2 (.inr List.mem_cons_self)) R₁)
  have w₂ := Wrote.trans w₁ (k₁ ▸ w₂) t₁
  obtain ⟨B₂, h₂, R₂, x₂⟩ := Wrote.room w₂ h hR fun k hk => hk
  rw [← k₂] at R₂
  obtain ⟨⟨c₃, b₃⟩, e₃, w₃, n₃⟩ := spec_iff.1 (append_spec hU h₂ j₁.chained j₁.notices
    (q := .Direct f.object) (j₁.core.table.trans t₁ ▸ hO) m₂
    ((x₂ _).2 (.inr (List.mem_append_left _ List.mem_cons_self))) R₂)
  have w₃ := Wrote.trans w₂ (k₂ ▸ w₃) (j₁.core.table.trans t₁)
  exact ⟨c₁, b₁, c₂, b₂, c₃, b₃, e₁, e₂, e₃, by rw [State.blockWait, hj]; exact w₃,
    n₃.trans (n₂.trans n₁)⟩

theorem wait_refines : Wait := by
  intro hU w wc T t ws B s c hd d n p keys h hC hr hw hs hN hR
  rw [wait_code_eq h.shaped]
  rcases looked_up hU hC c.process hd (u := .wait) (useOf_use .Notification).1
    (useOf_use .Notification).2 with ⟨e, hx, hf⟩ | ⟨f, hx, hf⟩ <;>
    rw [show capabilities.Tables.lookup T t c.process hd .Notification capabilities.Rights.WAIT = _
      from hx, bind_ok]
  · rw [show s.wait p (word64 hd) (word64 d) (word64 n) = _ from wait_refused hf]
    exact (spec_ok _).2 ⟨tableKept_refl t, errorOf_refusedIn e, rfl, rfl⟩
  replace hf : s.caps.lookupFor p.process (word64 hd) .wait = .ok (foundOf f) := hf
  have hi : p.thread.slot.toNat = c.thread.slot.val := refOf_slot_toNat c.thread
  have hj : (foundOf f).object.slot.toNat = f.object.slot.val := refOf_slot_toNat f.object
  have hO : Present s.table .notification f.object.slot.val f.object :=
    present_of_isOk (k := .notification) rfl
      (isOk_of_resolved (r := (foundOf f).object) (lookupFor_notification hf rfl).1)
  have h1 : word64 ((viewOf w wc).noticeOf f.object).word =
    (s.notificationAt f.object.slot.val).word :=
      congrArg Notification.word ((shows_of_repr h).noticeOf hO)
  have h2 : word64 ((viewOf w wc).waitOf c.thread).generation =
    (s.waitAt c.thread.slot.val).generation :=
      congrArg WaitRecord.generation ((shows_of_repr h).waitOf (present_of_runs hr))
  have hE : s.wait p (word64 hd) (word64 d) (word64 n) = _ := wait_eq (p := p) hf
  rw [hi, hj] at hE
  dsimp only
  rw [h1, h2]
  by_cases hc : passed (word64 d) (word64 n) = true
  · simp only [hc, ↓reduceIte] at hE ⊢
    have hK := waitKeys_eq (p := p) hf hE
    simp only [hc, ↓reduceIte] at hK
    replace hK : keys = [] := congrArg (List.map itemKey) hK
    clear_value keys; subst hK
    rw [hE]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, Wrote.refl h, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  by_cases hz : (s.notificationAt f.object.slot.val).word ≠ 0
  · rw [ite_eq_right hc, ite_eq_left hz] at hE ⊢
    have hK := waitKeys_eq (p := p) hf hE
    dsimp only at hK
    rw [ite_eq_right hc, hj] at hK
    replace hK : keys = [.slot .notification f.object.slot.val] :=
      congrArg (List.map itemKey) hK
    clear_value keys; subst hK
    obtain ⟨⟨_, ws'⟩, e₁, hW, hc'⟩ := spec_iff.1 (put_word_spec hU h hO hR 0#u64)
    rw [hE, e₁, bind_ok, uncurry_apply_pair]
    exact (spec_ok _).2
      ⟨tableKept_refl t, ⟨rfl, congrArg (· :: [0, 0, 0, 0]) h1⟩, hW, hc', nofun⟩
  by_cases hg : (s.waitAt c.thread.slot.val).generation.toNat = GENERATION_LIMIT
  · rw [ite_eq_right hc, ite_eq_right hz, ite_eq_left hg] at hE ⊢
    rw [hE]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hz, ite_eq_right hg] at hE ⊢
    have hK := waitKeys_eq (p := p) hf hE
    simp only [hi, hj] at hK
    replace hK : keys = (s.blockWaitKeys c.thread.slot.val f.object.slot.val (word64 d)).map
      itemKey := congrArg (List.map itemKey) hK
    clear_value keys; subst hK
    obtain ⟨c₁, b₁, c₂, b₂, c₃, b₃, e₁, e₂, e₃, hW, hc'⟩ :=
      block_wait_spec hU h hw (holds_iff.1 hs).1 hN hr hf d hg hR
    rw [hE]
    simp only [e₁, bind_ok, uncurry_apply_pair, e₂, e₃]
    exact (spec_ok _).2 ⟨tableKept_refl t, hW, hc'⟩

end Krepi.Proofs.Waits.Refinement.EntryLemmas
