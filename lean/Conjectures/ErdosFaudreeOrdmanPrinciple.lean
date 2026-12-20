import Conjectures.ErdosFaudreeOrdmanLimit

/-! A sufficient objective inequality for any one of the remaining
cover numbers. The objective may attain the endpoint. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
open ErdosFaudreeOrdmanRectangle.Lift ErdosFaudreeOrdmanRectangle.Profiles
open scoped Classical
noncomputable section

def Objective (q : ℕ) := ∀ x ∈ laws (Finset (Fin q)), ∀ Y, Dual (masks q) Y →
  bilinear x Y x / 2 ≤ (q:ℝ)/56

theorem of_objective {q : ℕ} (hq : 0 < q) (ok : Objective q) : FixedUpper q := by
  intro ε pos
  let z := (1/56 + ε) * q
  have lt : (q:ℝ)/56 < z := by
    unfold z
    linarith [mul_pos pos (show (0:ℝ) < q by exact_mod_cast hq)]
  have plans : ∀ x ∈ laws (Finset (Fin q)), Template (meet (masks q)) z x := by
    intro x h
    obtain ⟨A,fa,p,b,good,cost,exact'⟩ := nonnegative_bound (masks q)
      (by positivity) lt (ok x h) h.1 h.2
    exact template h.1 h.2 (fun a => (good a).1.le) exact' cost
  filter_upwards [cost_of_plans plans,eventually_gt_atTop 0] with n h hn
  intro G _ eq
  exact (rate_bound G hn hq eq (h G eq)).le

end
end ErdosFaudreeOrdmanCliqueRatio
