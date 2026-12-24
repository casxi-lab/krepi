module

public import Krepi.Proofs.Loader.StepLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Loader: a step is its table of checks

Lemmas that compare the steps of `loader::validate` with the tables of checks
of `Krepi.SpecProperties.Loader.Rules`:

- `result` is what a table and a value give, the error of the first broken row
  and otherwise the value, and `rules_of_result` states the two parts of a rule
  for a step that gives such a result;
- `segmentStep_eq`, `commitStep_eq` and `limitsStep_eq`: each step gives the
  result of its table. The proof goes row by row (`result_cons`): the condition
  of the step and that of the row are equivalent when no earlier row is broken.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Loader

open Krepi.Spec.Loader
open Krepi.SpecProperties.Loader

/-- The error of the first broken row of the table `t`, and `v` when no row is
broken. -/
def result {α : Type} (t : List (Bool × Error)) (v : α) : Except Error α :=
  match firstBroken t with
  | some e => .error e
  | none => .ok v

/-- The two parts of a rule for a step that gives the result of a table, with `f` around
its value: the error of the first broken row, and `f v` when no row is broken. -/
theorem rules_of_result {α : Type} {x : Except Error α} {t : List (Bool × Error)} {v : α}
    (f : α → Accepted) (h : x = result t v) :
    (∀ e, firstBroken t = some e → x.map f = .error e) ∧
      (firstBroken t = none → x.map f = .ok (f v)) := by
  subst h
  constructor
  · intro e h
    simp only [result, h, Except.map]
  · intro h
    simp only [result, h, Except.map]

/-- A broken row gives its error. -/
private theorem result_broken {α : Type} {b : Prop} {_ : Decidable b} {e : Error}
    {t : List (Bool × Error)} {v : α} (h : b) : .error e = result ((decide b, e) :: t) v := by
  simp only [result, firstBroken, List.find?_cons, h, decide_true, Option.map_some]

/-- A row that is not broken gives the result of the rest of the table. -/
private theorem result_kept {α : Type} {b : Prop} {_ : Decidable b} {e : Error}
    {t : List (Bool × Error)} {v : α} {x : Except Error α} (h : ¬ b) (hx : x = result t v) :
    x = result ((decide b, e) :: t) v := by
  simp only [hx, result, firstBroken, List.find?_cons, h, decide_false]

/-- A check of a step is the first row of a table when their conditions are equivalent
and the rest of the step is the rest of the table whenever the row is not broken. -/
private theorem result_cons {α : Type} {b c : Prop} {_ : Decidable b} {_ : Decidable c} {e : Error}
    {t : List (Bool × Error)} {v : α} {x : Except Error α} (h : c ↔ b)
    (hx : ¬ b → x = result t v) :
    (if c then .error e else x) = result ((decide b, e) :: t) v := by
  by_cases hb : b
  · rw [ite_eq_left (h.mpr hb)]
    exact result_broken hb
  · rw [ite_eq_right (mt h.mp hb)]
    exact result_kept hb (hx hb)

/-- A segment step gives the result of its table, the value being the plan, the default
one for a plan of none, with the segment after the segments that it held. -/
theorem segmentStep_eq (plan : Option Plan) (s : Segment) (l : Limits) :
    segmentStep plan s l = result (segmentTable plan s l)
      { plan.getD default with segments := segmentsOf plan ++ [s] } := by
  unfold segmentStep segmentTable
  refine result_cons ?_ fun _ => result_cons .rfl fun _ => result_cons .rfl fun _ =>
    result_cons ?_ fun h => result_cons ?_ fun _ => result_cons ?_ fun _ => ?_
  · simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_zero]
  · simp [FLAGS_R, FLAGS_RX, FLAGS_RW]
  · have h := Decidable.not_not.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> simp [h, FLAGS_RW, UInt64.toNat_inj]
  · simp only [Limits.inSegmentRange, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    simp only [Limits.stackBytes, Limits.top, Segment.memoryEnd, IMAGE_BASE, PAGE]
    omega
  · cases plan with
    | none => exact result_broken rfl
    | some p =>
      refine result_kept nofun (result_cons ?_ fun _ => result_cons ?_ fun _ =>
        result_cons .rfl fun _ => result_cons ?_ fun _ => rfl)
      · simp only [pageCeil, PAGE, Segment.fileEnd, Option.map_some, Option.getD_some]
        omega
      · simp only [List.any_eq_true, Segment.meets, Bool.and_eq_true, decide_eq_true_eq]
        exact .rfl
      · rw [rwPages_eq]
        exact .rfl

/-- A commit step gives the result of its table, the value being the pages of the RW
segments and of the initial stack. -/
theorem commitStep_eq (plan : Option Plan) (entry : UInt64) (l : Limits) :
    commitStep plan entry l = result (commitTable plan entry l)
      (privatePagesOf (segmentsOf plan) + l.imageStackPages.toNat) := by
  unfold commitStep commitTable
  refine result_cons .rfl fun _ => ?_
  cases plan with
  | none => exact result_broken rfl
  | some p =>
    refine result_kept nofun (result_cons .rfl fun _ => result_cons ?_ fun _ =>
      result_cons ?_ fun _ => ?_)
    · rw [Bool.not_eq_true', ← Bool.not_eq_true]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Segment.contains,
        decide_eq_true_eq]
      exact .rfl
    · rw [Plan.privatePages, rwPages_eq]
      exact .rfl
    · rw [Plan.privatePages, rwPages_eq]
      rfl

/-- The step `Limits` gives the result of its table, the value being the limits. -/
theorem limitsStep_eq (b : Boot) (l : Limits) :
    limitsStep b l = result (limitsTable b l) l := by
  unfold limitsStep limitsTable
  refine result_cons .rfl fun _ => result_cons ?_ fun _ => result_cons ?_ fun _ =>
    result_cons .rfl fun _ => result_cons .rfl fun _ => result_cons .rfl fun _ => rfl
  · simp only [MAX_WINDOW_PAGES, MAX_SEGMENTS, MAX_BUNDLE_PAGES]
    omega
  · omega

end Krepi.Proofs.Loader
