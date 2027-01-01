module

public import Krepi.Proofs.Vm.CommitLemmas
public import Krepi.Proofs.Vm.Refinement.DecommitLemmas
import Krepi.Proofs.PageTables.Refinement.BasicLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.PoolLemmas
import Krepi.Proofs.Vm.ReturnLemmas
import Krepi.Proofs.Vm.Refinement.PoolCallsLemmas
import Krepi.Proofs.Vm.Refinement.PoolHoldLemmas
import Krepi.Proofs.Vm.Refinement.StandsAfterLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: `commit`

- `checks_commit_spec`: the checks of a `commit` refuse what `State.commit` refuses, in its order,
  and otherwise give the row of the region, the slots and the pages of the cursor (`Allowed`);
- `operations_commit_spec`: the operation at any fault-injection point, and
  `operations_commit_refused`, with any buffer, when its write-back is refused;
- `commit_refines`: the statement `Commit`.

Before them stand the checks that no other operation has, each as the calls of the code that decide
it: the pages (`find_read`), the quota (`quota_read`), the cap (`cap_read`), the tables
(`tables_read`) and the free frames (`free_read`); `commit_row` is what the checks compute last,
and `commit_leaves` what the write-back leaves.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (Capacities Kernel ObjectRef)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.PageTables
open Krepi.Statements.Vm.Objects hiding slotOf
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat agrees_err_iff)
open Krepi.Proofs.PageTables.Refinement (usize_cast_u64_val)
open Krepi.Proofs.Vm.CommitLemmas
open Krepi.Proofs.Vm.KernelLemmas (count_charge count_effect)
open Krepi.Proofs.Vm.OperationLemmas (ranged spaceAt_self)
open Krepi.Proofs.Vm.PoolLemmas (takeCommitted_eq)
open Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.StandsLemmas
open Krepi.Proofs.Vm.ReturnLemmas (isOk_of_resolve)
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok fits_of_holds holds_iff lt_of_occupied)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.PoolLemmas (free_spec sound_of_holds take_committed_spec
  top_frame_spec)
open Krepi.Proofs.Vm.Refinement.TablesLemmas Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {tables : LowerTables} {base : U64} {bits : U8} {pool : vm.Pool} {cap : U32}
  {buffer : objects.WriteSet} {process : objects.ObjectRef} {address pages stop : U64}
  {s : State} {i : Nat}

/-! ## The specification of a commit -/

/-- The end of a commit whose checks have passed: the charge, the fault-injection point, and the
write-back and the takes with the first plan. -/
def commitAt (s : State) (p : ObjectRef) (i : Nat) (a n : UInt64) (r : Region) (armed : Bool)
    (top : Nat) : Except Krepi.Spec.Vm.Error (State × Step) :=
  match s.kernel.count p .committedPages n .charge false with
  | .error e => .error (.ofObject e)
  | .ok kernel => if armed = true then .error .injectedFault
      else .ok ((charged s i n.toNat kernel).changeSpace i (written r a.toNat n.toNat top),
        .plan (.map (addressOf (pageOf a.toNat)) top .userReadWrite))

/-- `State.commit` as its checks in their order and its end. -/
theorem commit_eq (s : State) (p : ObjectRef) (a n : UInt64) (armed : Bool) :
    s.commit p a n armed =
      (checkRange WINDOW a n).bind fun _ => (s.resolve p).bind fun i =>
        ((s.spaceAt i).head.checkRegion a n).bind fun r => r.checkLive.bind fun _ =>
          (s.spaceAt i).head.checkIdle.bind fun _ =>
            ((s.spaceAt i).checkNoneCommitted a n).bind fun _ => (s.checkQuota i n).bind fun _ =>
              (s.checkCap i n).bind fun _ => ((s.spaceAt i).checkTables a n).bind fun _ =>
                (s.pool.checkFree n).bind fun top => commitAt s p i a n r armed top := by
  unfold State.commit
  refine bind_same fun _ => bind_same fun i => bind_same fun r => bind_same fun _ =>
    bind_same fun _ => bind_same fun _ => bind_same fun _ => bind_same fun _ =>
    bind_same fun _ => bind_same fun top => ?_
  unfold commitAt State.count
  cases s.kernel.count p .committedPages n .charge false <;> cases armed <;> rfl

/-! ## The checks of a commit alone -/

/-- A test of a body that decides the next check `e` of the specification `g`. -/
theorem spec_test {α β γ : Type} {A B : Result β} {p : β → Prop} {c : Prop} [Decidable c]
    {x : vm.Error} {g : Bool → Except Krepi.Spec.Vm.Error γ} {e : Except Krepi.Spec.Vm.Error α}
    {F : Bool → α → Except Krepi.Spec.Vm.Error γ} (he : ∀ armed, g armed = e.bind (F armed))
    (h : c ∧ e = .error (errorOf x) ∨ ¬ c ∧ ∃ v, e = .ok v)
    (bad : (∀ armed, g armed = .error (errorOf x)) → A ⦃ p ⦄)
    (good : ∀ v, e = .ok v → (∀ armed, g armed = F armed v) → B ⦃ p ⦄) :
    (if c then A else B) ⦃ p ⦄ := by
  rcases h with ⟨hc, k⟩ | ⟨hc, v, k⟩
  · rw [ite_eq_left hc]
    exact bad fun armed => (he armed).trans (check_error k _)
  · rw [ite_eq_right hc]
    exact good v k fun armed => (he armed).trans (check_ok k _)

/-- `find` of any committed page of a range: one, when a page is committed already. -/
theorem find_read {w : vm.Work} {x : Region} (h : s.Holds) (ho : s.occupied i = true)
    (hl : i < s.spaces.length) (H : Represents (lowerOf tables) (word64 base) (byte bits) s i)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val)
    (L : Located regions rows s i address stop w x) :
    ∃ o, vm.checks.find tables base bits w none = ok o ∧
      (s.spaceAt i).checkNoneCommitted (word64 address) (word64 pages) = match o with
        | none => .ok ()
        | some _ => .error (errorOf .AlreadyCommitted) := by
  obtain ⟨-, -, S⟩ := represents_iff.1 H
  obtain ⟨p1, p2, p3, p4, -, -⟩ := L.bounds c hs
  obtain ⟨o, e, k⟩ := spec_iff.1 (find_spec S (fits_of_holds h hl ho).shape
    (frames_in_pool h hl) p3 p4 none x.start)
  refine ⟨o, e, ?_⟩
  rw [← p1, ← p2] at k
  cases hn : (s.spaceAt i).next (wanted none) x.start (pageOf (word64 address).toNat)
      (pageOf (word64 address).toNat + (word64 pages).toNat) with
  | none =>
    rw [hn] at k
    cases o with
    | some c => exact False.elim k
    | none =>
      refine checkNoneCommitted_ok.2 fun q h1 h2 => ?_
      cases hq : (s.spaceAt i).leafAt q with
      | none => rfl
      | some m =>
        exact nomatch (show true = false from next_eq_none.1 hn q h1 h2 m hq)
  | some v =>
    rw [hn] at k
    cases o with
    | none => exact False.elim k
    | some c =>
      obtain ⟨m, -, h1, h2, h3, -⟩ := next_eq_some hn
      show (if (pagesFrom (word64 address).toNat (word64 pages).toNat).any
        (s.spaceAt i).committed = true then _ else _) = _
      refine ite_eq_left (Decidable.byContradiction fun a => ?_)
      have a : (s.spaceAt i).checkNoneCommitted (word64 address) (word64 pages) = .ok () :=
        ite_eq_right a
      exact nomatch h3.symm.trans (checkNoneCommitted_ok.1 a m.page h1 h2)

/-- `QuotaRecord::check` of the pages, with its error as one of the component. -/
theorem quota_read {R : objects.QuotaRecord} (hR : recordOf R = s.recordAt i) (pages : U64) :
    ∃ r, objects.quota.QuotaRecord.check R .CommittedPages pages = ok r ∧
      vm.checks.carried r ⦃ r => Agrees (fun _ _ => True) errorOf r
        (s.checkQuota i (word64 pages)) ⦄ := by
  have e : objects.quota.QuotaRecord.check R .CommittedPages pages =
      ok (if ((s.recordAt i).get .committedPages).ordinary.toNat + pages.val ≤
        ((s.recordAt i).get .committedPages).limit.toNat then .Ok () else .Err .QuotaExceeded) := by
    have e := quota_check_eq R .CommittedPages pages
    rw [hR] at e
    exact e
  by_cases q : ((s.recordAt i).get .committedPages).ordinary.toNat + pages.val ≤
      ((s.recordAt i).get .committedPages).limit.toNat
  · refine ⟨.Ok (), e.trans (congrArg ok (ite_eq_left q)), spec_iff.2 ⟨.Ok (), carried_eq _, ?_⟩⟩
    have c : s.checkQuota i (word64 pages) = .ok () :=
      checkQuota_ok.2 (by rw [word64_toNat]; exact q)
    rw [c]
    exact True.intro
  · refine ⟨.Err .QuotaExceeded, e.trans (congrArg ok (ite_eq_right q)),
      spec_iff.2 ⟨.Err .QuotaExceeded, carried_eq _, agrees_err_iff.2 ?_⟩⟩
    have c : (s.recordAt i).check .committedPages (word64 pages) = .error .quotaExceeded :=
      ite_eq_right (by rw [word64_toNat]; exact q)
    exact congrArg (Except.mapError Krepi.Spec.Vm.Error.ofObject) c

/-- The usage of the pages with those of the call, against the cap of the `Config`. -/
theorem cap_read {R : objects.QuotaRecord} (hR : recordOf R = s.recordAt i)
    (hC : CapGiven cap s) {u : Unit} (c : s.checkQuota i (word64 pages) = .ok u) :
    ∃ q n, objects.quota.QuotaRecord.usage R .CommittedPages = ok q ∧ q.ordinary + pages = ok n ∧
      (n > UScalar.cast .U64 cap ∧
          s.checkCap i (word64 pages) = .error (errorOf .CommitLimit) ∨
        ¬ n > UScalar.cast .U64 cap ∧ ∃ v, s.checkCap i (word64 pages) = .ok v) := by
  have c := checkQuota_ok.1 c
  rw [word64_toNat] at c
  obtain ⟨q, e1, k⟩ := spec_iff.1 (quota_usage_spec R .CommittedPages)
  have k : itemQuotaOf q = (s.recordAt i).get .committedPages := by
    rw [← hR]
    exact k
  have o : q.ordinary.val = ((s.recordAt i).get .committedPages).ordinary.toNat := by
    rw [← k]
    exact (word64_toNat q.ordinary).symm
  have small := UInt64.toNat_lt ((s.recordAt i).get .committedPages).limit
  obtain ⟨n, e2, v⟩ := spec_iff.1 (U64.add_spec (x := q.ordinary) (y := pages)
    (by rw [U64.max_eq]; omega))
  have v : n.val = q.ordinary.val + pages.val := v
  have w : (UScalar.cast .U64 cap).val = cap.val := U32.cast_U64_val_eq cap
  have hC : cap.val = s.config.vmPageCap.toNat := hC
  refine ⟨q, n, e1, e2, ?_⟩
  by_cases k : ((s.recordAt i).get .committedPages).ordinary.toNat + pages.val ≤
      s.config.vmPageCap.toNat
  · have le : ¬ (UScalar.cast .U64 cap).val < n.val := by omega
    exact .inr ⟨le, (), checkCap_ok.2 (by rw [word64_toNat]; exact k)⟩
  · have lt : (UScalar.cast .U64 cap).val < n.val := by omega
    exact .inl ⟨lt, ite_eq_right (by rw [word64_toNat]; exact k)⟩

/-- The tables in use with those that the range needs, against the segment of a process. -/
theorem tables_read {w : vm.Work} {x : Region} (h : s.Holds) (ho : s.occupied i = true)
    (hl : i < s.spaces.length) (hH : HeadRepr regions rows s i)
    (H : Represents (lowerOf tables) (word64 base) (byte bits) s i)
    (hc : (s.spaceAt i).head.cursor = none)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val)
    (L : Located regions rows s i address stop w x) :
    ∃ first before last n m k, vm.checks.slot_of w.next = ok first ∧
      stop - 1#u64 = ok before ∧ vm.checks.slot_of before = ok last ∧
      page_tables.walk.Tables.used tables = ok n ∧
      vm.checks.missing_tables regions.slots first last = ok m ∧
      UScalar.cast .U64 n + m = ok k ∧
      (k > address_space.TABLES_PER_SPACE ∧
          (s.spaceAt i).checkTables (word64 address) (word64 pages) =
            .error (errorOf .OutOfTables) ∨
        ¬ k > address_space.TABLES_PER_SPACE ∧
          ∃ v, (s.spaceAt i).checkTables (word64 address) (word64 pages) = .ok v) ∧
      (first.val = slotOf (pageOf (word64 address).toNat) ∧ first.val < 512) ∧
      last.val = slotOf (pageOf (word64 address).toNat + (word64 pages).toNat - 1) ∧
        last.val < 512 := by
  obtain ⟨-, reset, S⟩ := represents_iff.1 H
  have counted := (fits_of_holds h hl ho).shape.counted reset
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := L.bounds c hs
  have last' : w.stop.val = stop.val := congrArg UScalar.val L.last
  have p3' : 275951648768 ≤ 4096 * w.next.val := p3
  have p4' : 4096 * w.stop.val ≤ 277025390592 := p4
  obtain ⟨first, e1, f1, f2⟩ := spec_iff.1 (slot_of_spec (page := w.next) p3
    (show 4096 * w.next.val < 277025390592 by omega))
  obtain ⟨before, e2, v2⟩ := spec_iff.1 (UScalar.sub_spec (x := stop) (y := 1#u64)
    (show 1 ≤ stop.val by omega))
  have v2 : before.val = stop.val - 1 := v2.1
  obtain ⟨last, e3, g1, g2⟩ := spec_iff.1 (slot_of_spec (page := before)
    (show 275951648768 ≤ 4096 * before.val by omega)
    (show 4096 * before.val < 277025390592 by omega))
  obtain ⟨n, e4, v4⟩ := spec_iff.1 (lower_used tables)
  rw [used_idle S counted fun _ o => nomatch hc.symm.trans o] at v4
  obtain ⟨m, e5, v5⟩ := spec_iff.1 (missing_tables_spec hH.2.slots_eq f2 g2)
  have small : m.val ≤ 3 := by
    rw [v5]
    split <;> split <;> split <;> omega
  have bound : (s.spaceAt i).tables ≤ 32 := counted.bound
  have v4' : (UScalar.cast .U64 n).val = n.val := usize_cast_u64_val n
  obtain ⟨k, e6, v6⟩ := spec_iff.1 (U64.add_spec (x := UScalar.cast .U64 n) (y := m)
    (by rw [U64.max_eq]; omega))
  have v6 : k.val = (UScalar.cast .U64 n).val + m.val := v6
  have f : first.val = slotOf (pageOf (word64 address).toNat) := by rw [p1]; exact f1
  have g : last.val = slotOf (pageOf (word64 address).toNat + (word64 pages).toNat - 1) := by
    rw [p2, last', ← v2]
    exact g1
  have need : m.val = (s.spaceAt i).head.newTables (word64 address).toNat (word64 pages).toNat := by
    obtain ⟨-, h1, h2, -⟩ := checkRange_ok.1 c
    rw [newTables_two h1 h2, ← f, ← g]
    exact v5
  refine ⟨first, before, last, n, m, k, e1, e2, e3, e4, e5, e6, ?_, ⟨f, f2⟩, g, g2⟩
  rw [tables_per_space_eq]
  by_cases q : (s.spaceAt i).tables +
      (s.spaceAt i).head.newTables (word64 address).toNat (word64 pages).toNat ≤ 32
  · have le : ¬ 32 < k.val := by omega
    exact .inr ⟨le, (), checkTables_ok.2 q⟩
  · have lt : 32 < k.val := by omega
    exact .inl ⟨lt, ite_eq_right q⟩

/-- The free frames of the pool, against the pages of the call. -/
theorem free_read (hP : PoolRepr pool s.pool) (c : 1 ≤ pages.val) :
    ∃ n, vm.pool.Pool.free pool = ok n ∧
      (n < pages ∧ s.pool.checkFree (word64 pages) = .error (errorOf .OutOfPages) ∨
        ¬ n < pages ∧ ∃ top, s.pool.checkFree (word64 pages) = .ok top) := by
  obtain ⟨n, e, v⟩ := spec_iff.1 (free_spec hP.sizes)
  have v' : n.val = s.pool.stack.length := v
  refine ⟨n, e, ?_⟩
  by_cases q : n.val < pages.val
  · refine .inl ⟨q, ?_⟩
    unfold Pool.checkFree
    split
    · rfl
    · exact ite_eq_right (by rw [word64_toNat, ← v]; exact Nat.not_le.2 q)
  · refine .inr ⟨q, ?_⟩
    cases hst : s.pool.stack with
    | nil =>
      have empty : s.pool.stack.length = 0 := congrArg List.length hst
      omega
    | cons top rest =>
      exact ⟨top, checkFree_ok.2 ⟨congrArg List.head? hst, by rw [word64_toNat]; omega⟩⟩

/-! ## What the checks give -/

/-- What the checks give last, for the region `x` of the row: its count with the pages of the call,
the slots that have a table with those of the range, and the pages of the cursor, with the first in
flight and the frame `top`. -/
theorem commit_row {w : vm.Work} {x : Region} {row : vm.Row} {first last : Usize} {top : Nat}
    (h : s.Holds) (ho : s.occupied i = true) (hl : i < s.spaces.length)
    (hH : HeadRepr regions rows s i) (hP : PoolRepr pool s.pool)
    (c : checkRange WINDOW (word64 address) (word64 pages) = .ok ())
    (hs : stop.val = pageOf address.val + pages.val)
    (L : Located regions rows s i address stop w x) (hr : regionOfRow row = some x)
    (hf : first.val = slotOf (pageOf (word64 address).toNat) ∧ first.val < 512)
    (hg : last.val = slotOf (pageOf (word64 address).toNat + (word64 pages).toNat - 1) ∧
      last.val < 512) (ht : s.pool.stack.head? = some top) :
    ∃ m a b f w', row.count + pages = ok m ∧ vm.regions.added regions.slots first = ok a ∧
      vm.regions.added a last = ok b ∧ vm.pool.Pool.top_frame pool = ok f ∧
      vm.checks.planned w w.next f = ok w' ∧ m.val = x.count + pages.val ∧
      (∀ k, bitAt b k = true ↔ k ∈ (s.spaceAt i).head.slots ++
        (s.spaceAt i).head.newSlots (word64 address).toNat (word64 pages).toNat) ∧
      w'.row = w.row ∧ w'.next.val = pageOf (word64 address).toNat + 1 ∧
      w'.stop.val = pageOf (word64 address).toNat + (word64 pages).toNat ∧
      w'.frame.val = s.pool.addressOf top := by
  have hW := (fits_of_holds h hl ho).shape.rows
  obtain ⟨-, h1, h2, -⟩ := checkRange_ok.1 c
  obtain ⟨p1, p2, -, p4, p5, -⟩ := L.bounds c hs
  have p4 : 4096 * w.stop.val ≤ 277025390592 := p4
  have small := (range_fields c).2.2.1
  have count := (region_fields hr).2.2.1
  have le := (hW.shape x L.mem).2.2.2.1
  have top' : x.start + 4096 * x.pages ≤ 277025390592 := (window_of_rows hW L.mem).2.1
  obtain ⟨m, e1, v1⟩ := spec_iff.1 (U64.add_spec (x := row.count) (y := pages)
    (by rw [U64.max_eq]; omega))
  have v1 : m.val = row.count.val + pages.val := v1
  obtain ⟨a, e2, v2⟩ := spec_iff.1 (added_spec regions.slots first
    (show first.val < 64 * 8 by omega))
  obtain ⟨b, e3, v3⟩ := spec_iff.1 (added_spec a last (show last.val < 64 * 8 by omega))
  obtain ⟨rest, hst⟩ := List.head?_eq_some_iff.1 ht
  obtain ⟨f, e4, v4⟩ := spec_iff.1 (top_frame_spec hP (sound_of_holds h) hst)
  obtain ⟨w', e5, v5, v6⟩ := spec_iff.1 (planned_spec w f
    (show w.next.val < U64.max by rw [U64.max_eq]; omega))
  refine ⟨m, a, b, f, w', e1, e2, e3, e4, e5, by rw [count]; exact v1, fun k => ?_,
    (congrArg vm.Work.row v5 :), by rw [p1]; exact v6, ?_, ?_⟩
  · rw [v3, v2, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      hH.2.slots_eq, mem_slots_after h1 h2, hf.1, hg.1]
  · rw [p2]
    exact (congrArg (fun z : vm.Work => z.stop.val) v5 :)
  · exact (congrArg (fun z : vm.Work => z.frame.val) v5 :).trans v4

/-- What the checks give for a commit that the specification allows: in the region `x`, with the
frame `top` for its first page and the charged layer `kernel`. -/
structure Allowed (regions : vm.Regions) (rows : Slice vm.Row) (tables : LowerTables) (base : U64)
    (bits : U8) (s : State) (i : Nat) (p : ObjectRef) (address pages : U64)
    (c : vm.checks.Committed) (x : Region) (top : Nat) (kernel : Kernel) : Prop where
  able : Committable s i (word64 address) (word64 pages) x top
  resolved : s.resolve p = .ok i
  stands : Represents (lowerOf tables) (word64 base) (byte bits) s i
  charge : s.kernel.count p .committedPages (word64 pages) .charge false = .ok kernel
  inRow : InRow regions rows x.start c.work.row.val
  row : ∃ n row, vm.regions.index c.work.row = ok n ∧ n.val + 1 = c.work.row.val ∧
    rowAt rows c.work.row.val = some row ∧ regionOfRow row = some x ∧
    ∃ m : U64, c.region = { row with count := m } ∧ m.val = x.count + pages.val
  slots : ∀ k, bitAt c.slots k = true ↔ k ∈ (s.spaceAt i).head.slots ++
    (s.spaceAt i).head.newSlots (word64 address).toNat (word64 pages).toNat
  work : c.work.next.val = pageOf (word64 address).toNat + 1 ∧
    c.work.stop.val = pageOf (word64 address).toNat + (word64 pages).toNat ∧
    c.work.frame.val = s.pool.addressOf top
  starts : ∀ armed, s.commit p (word64 address) (word64 pages) armed =
    if armed = true then .error .injectedFault
    else .ok ((charged s i (word64 pages).toNat kernel).changeSpace i
        (written x (word64 address).toNat (word64 pages).toNat top),
      .plan (.map (addressOf (pageOf (word64 address).toNat)) top .userReadWrite))

/-- `checks.commit`: the first error of `State.commit`, whatever its fault-injection point, or what
the write-back and the first plan of the commit need. -/
theorem checks_commit_spec (address pages : U64) (h : s.Holds)
    (hT : tableOf t = s.kernel.table) (hi : (refOf process).slot.toNat = i)
    (hH : HeadRepr regions rows s i) (hP : PoolRepr pool s.pool) (hC : CapGiven cap s)
    (hG : TablesGiven tables base bits s (refOf process)) :
    vm.checks.commit t regions rows tables base bits pool cap process address pages ⦃
      r t' back pool' poolBack =>
      ((t' = t ∧ InPlace t back) ∧ pool' = pool ∧ PoolInPlace pool pool' poolBack) ∧ match r with
        | .Err e => ∀ armed, s.commit (refOf process) (word64 address) (word64 pages) armed =
            .error (errorOf e)
        | .Ok c => ∃ x top kernel, Allowed regions rows tables base bits s i (refOf process)
            address pages c x top kernel ⦄ := by
  have he := commit_eq s (refOf process) (word64 address) (word64 pages)
  have hp := poolInPlace_refl pool
  unfold vm.checks.commit
  refine spec_check he (range_call address pages)
    (fun _ he => spec_out rfl ⟨⟨⟨rfl, inPlace_refl t⟩, rfl, hp⟩, he⟩) fun _ _ c1 he hs => ?_
  refine spec_record he hT hi
    (fun _ _ hb he => spec_out rfl ⟨⟨⟨rfl, inPlace_handed hb⟩, rfl, hp⟩, he⟩)
    fun _ _ hb c2 hR he => ?_
  obtain ⟨-, ho, hl⟩ := resolve_ok h c2
  have hb := inPlace_handed hb
  refine spec_check he (region_read h ho hl hH c1 hs)
    (fun _ he => spec_out rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ x c3 he L => ?_
  obtain ⟨n, row, e1, e2, e3, e4, hr⟩ := L.row
  refine spec_bind_eq e1 (spec_bind_eq e2 (spec_check he (live_spec hr)
    (fun _ he => spec_out rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ _ c4 he _ => ?_))
  refine spec_check he (idle_spec hH.2.cursor_eq)
    (fun _ he => spec_out rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ _ c5 he hc => ?_
  have H := (given_at hi c2 hc.2 hG).1
  obtain ⟨o, k1, c6⟩ := find_read h ho hl H c1 hs L
  refine spec_bind_eq k1 ?_
  cases o with
  | some v =>
    exact spec_of_eq rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, fun armed => (he armed).trans (check_error c6 _)⟩
  | none =>
  have c6 : (s.spaceAt i).checkNoneCommitted (word64 address) (word64 pages) = .ok () := c6
  have he := fun armed => (he armed).trans (check_ok c6 _)
  obtain ⟨r, k2, k3⟩ := quota_read hR pages
  refine spec_bind_eq k2 (spec_check he k3
    (fun _ he => spec_out rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ _ c7 he _ => ?_)
  obtain ⟨q, n1, k4, k5, test⟩ := cap_read hR hC c7
  refine spec_bind_eq k4 (spec_bind_eq k5 (spec_bind_eq rfl (spec_test he test
    (fun he => spec_of_eq rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ c8 he => ?_)))
  obtain ⟨first, before, last, n2, m, n3, t1, t2, t3, t4, t5, t6, test, hf, hg⟩ :=
    tables_read h ho hl hH H hc.2 c1 hs L
  refine spec_bind_eq t1 (spec_bind_eq t2 (spec_bind_eq t3 (spec_bind_eq t4 (spec_bind_eq rfl
    (spec_bind_eq t5 (spec_bind_eq t6 (spec_test he test
      (fun he => spec_of_eq rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun _ c9 he => ?_)))))))
  obtain ⟨n4, k6, test⟩ := free_read hP (range_fields c1).2.1
  refine spec_bind_eq k6 (spec_test he test
    (fun he => spec_of_eq rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, he⟩) fun top c10 he => ?_)
  have free := checkFree_ok.1 c10
  obtain ⟨m, a, b, f, w', d1, d2, d3, d4, d5, v1, v2, v3, v4⟩ :=
    commit_row h ho hl hH hP c1 hs L hr hf hg free.1
  have able : Committable s i (word64 address) (word64 pages) x top :=
    ⟨(ranged h c1 c2 c3 c4 c5).2, checkNoneCommitted_ok.1 c6, checkQuota_ok.1 c7, checkCap_ok.1 c8,
      checkTables_ok.1 c9, free.1, free.2⟩
  obtain ⟨kernel, charge⟩ := count_charge (c := .committedPages) (n := word64 pages)
    (holds_iff.1 h).1.kernel (isOk_of_resolve c2) (by rw [hi]; exact able.quota)
  refine spec_bind_eq d1 (spec_bind_eq d2 (spec_bind_eq d3 (spec_bind_eq d4 (spec_bind_eq d5
    (spec_of_eq rfl ⟨⟨⟨rfl, hb⟩, rfl, hp⟩, x, top, kernel, able, c2, H, charge, ?_, ?_, v2, v4,
      fun armed => (he armed).trans (by simp only [commitAt, charge])⟩)))))
  · exact (congrArg (fun link : U32 => InRow regions rows x.start link.val) v3).mpr L.inRow
  · exact ⟨n, row, (congrArg vm.regions.index v3).trans e1,
      e3.trans (congrArg UScalar.val v3).symm,
      (congrArg (fun link : U32 => rowAt rows link.val) v3).trans e4, hr, m, rfl, v1⟩

/-! ## The operation -/

/-- What the write-back of a commit leaves of the rows and of the VM head, with its first plan. -/
theorem commit_leaves {c : vm.checks.Committed} {x : Region} {top : Nat} {kernel : Kernel}
    (h : s.Holds) (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (A : Allowed regions rows tables base bits s i (refOf process) address pages c x top kernel) :
    let s' := (charged s i (word64 pages).toNat kernel).changeSpace i
      (written x (word64 address).toNat (word64 pages).toNat top)
    let regions' : vm.Regions := { regions with slots := c.slots, cursor := .Commit c.work }
    ∃ n o tables', vm.regions.index c.work.row = ok n ∧ n.val < rows.val.length ∧
      vm.operations.plan tables base bits (.Commit c.work) = ok (.Ok o, tables') ∧
      TableStep tables tables' base bits s'.pool o
        (.plan (.map (addressOf (pageOf (word64 address).toNat)) top .userReadWrite)) ∧
      TablesBetween tables' base bits s' i ∧ HeadRepr regions' (rows.set n c.region) s' i ∧
      RowsKept i regions regions' rows (rows.set n c.region) (s'.spaceAt i).head
        [recordKey i, itemKey i 0, itemKey i c.work.row.val] := by
  intro s' regions'
  obtain ⟨n, row, e1, v1, hrow, hf, m, hm, em⟩ := A.row
  have hl := A.able.range.slot
  have hW := (fits_of_holds h hl A.able.range.occupied).shape.rows
  have head : (s'.spaceAt i).head =
      (written x (word64 address).toNat (word64 pages).toNat top (s.spaceAt i)).head :=
    congrArg Space.head (spaceAt_self (s := charged s i (word64 pages).toNat kernel) hl
      (written x (word64 address).toNat (word64 pages).toNat top))
  have same : s'.pool.base = s.pool.base :=
    (congrArg Pool.base (takeCommitted_eq (i := i) A.able.free) :)
  have caps := (count_effect (holds_iff.1 h).1.kernel A.charge).2.1
  obtain ⟨R1, R2, R3⟩ := rewrite_rows (r := regions) (r' := regions') (row' := c.region)
    (f := ({ · with count := x.count + (word64 pages).toNat })) hH.2.rows_eq hW v1 hrow A.inRow.2
    (by rw [hm]; exact ⟨rfl, rfl, rfl⟩)
    (fun y _ hy => by
      obtain rfl : x = y := Option.some.inj (hf.symm.trans hy)
      rw [hm, (region_fields hf).2.2.2.2.2 m, em, word64_toNat]) rfl rfl
  rw [← (region_fields hf).1] at R1
  have work : CursorRepr regions rows s.pool (.Commit c.work) (some (.commit ⟨x.start,
      pageOf (word64 address).toNat, pageOf (word64 address).toNat + (word64 pages).toNat,
      top⟩)) := ⟨A.inRow, A.work⟩
  have work := cursorRepr_congr same R2 work
  have holds : s'.Holds := commit_holds h
    ⟨congrArg Except.isOk A.resolved, by rw [hi]; exact (represents_iff.1 A.stands).2.1⟩
    ((A.starts false).trans (ite_eq_right Bool.false_ne_true))
  obtain ⟨o, tables', e5, st, bt⟩ := plan_ready holds
    (represents_commit A.able h A.charge A.stands)
    (congrArg Regions.cursor head :) work
  have K := R3 i (s'.spaceAt i).head [recordKey i, itemKey i 0, itemKey i c.work.row.val]
    (.tail _ (.tail _ (.head _))) fun o => (o (.tail _ (.head _))).elim
  refine ⟨n, o, tables', e1, ?_, e5, st, bt, ⟨?_, ?_⟩, K⟩
  · have := (rowAt_some hrow).2
    omega
  · exact K.length_eq.trans (hH.1.trans
      (congrArg (fun z : Capacities => z.record.vmRegions.toNat) caps).symm)
  · rw [head]
    exact ⟨R1, A.slots, work⟩

/-- `operations.commit` with any buffer, when the checks pass and the write-back is refused, as by a
full buffer: that error, with the VM head, the rows, the tables and the pool as they were. -/
theorem operations_commit_refused {t₂ : objects.ObjectTable} {q : vm.Pool → vm.Pool}
    {b₁ b₂ : objects.ObjectTable → objects.ObjectTable} {ws : objects.WriteSet}
    {audit au : objects.Audit} {point : objects.FaultPoint} {c : vm.checks.Committed} {e : vm.Error}
    (h1 : vm.checks.commit t regions rows tables base bits pool cap process address pages =
      ok (.Ok c, t, b₁, pool, q)) (hb₁ : InPlace t b₁) (hq : PoolInPlace pool pool q)
    (h2 : vm.operations.write_charge t buffer audit process.slot c.work.row pages point =
      ok (.Err e, t₂, b₂, ws, au)) (hb₂ : InPlace t b₂) :
    ∃ back poolBack, vm.operations.commit t regions rows tables base bits pool cap buffer audit
      process address pages point = ok (.Err e, t₂, back, regions, rows, tables, pool, poolBack,
        { ws with len := 0#usize }, au) ∧ InPlace t back ∧ PoolInPlace pool pool poolBack :=
  ⟨_, _, by simp only [vm.operations.commit, h1, h2, bind_ok, uncurry_apply_pair, kept_ok,
    branch_ok, kept_err, branch_err, from_residual_err], inPlace_seq hb₁ hb₂,
    poolInPlace_handed hq⟩

/-- `operations.commit` into an empty buffer, at any fault-injection point: the state and the step
of `State.commit`, or its error with nothing changed. -/
theorem operations_commit_spec (hU : Usize64) (audit : objects.Audit) (address pages : U64)
    (point : objects.FaultPoint) (h : s.Holds) (hT : tableOf t = s.kernel.table)
    (hi : (refOf process).slot.toNat = i) (hH : HeadRepr regions rows s i)
    (hP : PoolRepr pool s.pool) (hC : CapGiven cap s) (h0 : WriteSetRepr buffer .empty)
    (hG : TablesGiven tables base bits s (refOf process)) :
    vm.operations.commit t regions rows tables base bits pool cap buffer audit process address
      pages point ⦃ r t' back regions' rows' tables' pool' poolBack buffer' audit' =>
      (ObjectsKept t t' back buffer' audit audit' ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.commit (refOf process) (word64 address) (word64 pages) point.armed with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            PoolRepr pool' s'.pool ∧ TablesBetween tables' base bits s' i ∧
            ∃ x link, (s.spaceAt i).head.regionAt address.val = some x ∧
              InRow regions rows x.start link ∧
              let keys := [recordKey i, itemKey i 0, itemKey i link]
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables ∧
            pool' = pool
        | _, _ => False ⦄ := by
  unfold vm.operations.commit
  refine spec_bind_of (checks_commit_spec address pages h hT hi hH hP hC hG) ?_
  rintro ⟨o, t1, b1, pool1, q1⟩ ⟨⟨⟨ht, hb⟩, hp, hq⟩, k⟩
  obtain rfl : t = t1 := ht.symm
  obtain rfl : pool = pool1 := hp.symm
  iterate 4 rw [uncurry_apply_pair]
  cases o with
  | Err e =>
    have k : s.commit (refOf process) (word64 address) (word64 pages) point.armed =
      .error (errorOf e) := k _
    refine spec_bind_eq (kept_err e buffer) ?_
    rw [uncurry_apply_pair]
    refine spec_bind_eq (branch_err e) (spec_out rfl
      ⟨⟨objectsKept_same audit (inPlace_handed hb) rfl, poolInPlace_handed hq⟩, ?_⟩)
    rw [k]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Ok c =>
    obtain ⟨x, top, kernel, A⟩ := k
    have slot : process.slot.val = i := (refOf_slot_toNat process).symm.trans hi
    have ho := A.able.range.occupied
    obtain ⟨n, o, tables', e1, hn, e2, st, bt, hH', kept⟩ := commit_leaves h hi hH A
    refine spec_bind_eq (kept_ok c buffer) ?_
    rw [uncurry_apply_pair]
    refine spec_bind_eq (branch_ok c) (spec_bind_of (write_charge_spec hU audit point hT A.resolved
      A.charge h0 (link := c.work.row) ?_) ?_)
    · obtain ⟨_, _, -, -, hrow, -⟩ := A.row
      exact (rowAt_some hrow).1
    rintro ⟨r, t2, b2, ws, au⟩ ⟨⟨K, S⟩, w1, w2⟩
    iterate 4 rw [uncurry_apply_pair]
    by_cases ha : point.armed = true
    · obtain ⟨rfl, ht⟩ := w1 ha
      obtain rfl : t = t2 := ht.symm
      have k := (A.starts point.armed).trans (ite_eq_left ha)
      refine spec_bind_eq (kept_err _ ws) ?_
      rw [uncurry_apply_pair]
      refine spec_bind_eq (branch_err _) (spec_out rfl ⟨⟨⟨repr_emptied ws,
        inPlace_seq hb K.in_place, K.counts_eq, K.entries_eq, K.audit_eq⟩,
        poolInPlace_handed hq⟩, ?_⟩)
      rw [k]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, ht⟩ := w2 (Bool.eq_false_iff.2 ha)
      have k := (A.starts point.armed).trans (ite_eq_right ha)
      refine spec_bind_eq (kept_ok () ws) ?_
      rw [uncurry_apply_pair]
      refine spec_bind_eq (branch_ok ()) (spec_bind_eq e1 (spec_bind_eq
        (slice_update_eq rows n c.region hn) (spec_bind_of (take_committed_spec hP
          (sound_of_holds h) (by rw [slot]; exact (lt_of_occupied h ho).2)
          (by rw [← word64_toNat pages]; exact A.able.free)) ?_)))
      rintro ⟨pool2, q2⟩ ⟨T1, T2, -⟩
      rw [slot, ← word64_toNat pages] at T2
      rw [uncurry_apply_pair]
      refine spec_bind_eq e2 ?_
      rw [uncurry_apply_pair]
      have step : vm.operations.given (.Ok o) = ok o := given_eq (.Ok o)
      refine spec_bind_eq step (spec_of_eq rfl
        ⟨⟨kept_back K (inPlace_seq hb K.in_place),
          poolInPlace_seq hq (poolInPlace_given T1 pool2)⟩, ?_⟩)
      rw [k]
      have holds := A.able.range.contains
      rw [word64_toNat] at holds
      exact ⟨st, ht, hH', T2, bt, x, c.work.row.val,
        (regionAt_eq_some (fits_of_holds h A.able.range.slot ho).shape.rows).2
          ⟨A.able.range.mem, holds⟩, A.inRow, S, kept⟩

/-- **The statement `Commit`.** -/
theorem commit_refines : Commit := by
  intro hU t regions rows tables base bits pool cap buffer audit s process address pages i h hT hH
    hP hC h0 hG
  have k := operations_commit_spec (process := process) hU audit address pages
    objects.FaultPoint.NONE h hT rfl hH hP hC h0 hG
  rw [none_armed] at k
  obtain ⟨⟨r, t', back, regions', rows', tables', pool', poolBack, buffer', audit'⟩, e, ⟨K, K'⟩,
    k⟩ := spec_iff.1 k
  unfold vm.commit
  refine spec_bind_eq e ?_
  iterate 9 rw [uncurry_apply_pair]
  exact spec_of_eq rfl ⟨⟨kept_back K (inPlace_handed K.in_place), poolInPlace_handed K'⟩, k⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
