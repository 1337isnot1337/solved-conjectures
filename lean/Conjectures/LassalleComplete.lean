import Conjectures.LassalleOriginalReduction
import Conjectures.LassalleLonelyCount
import Conjectures.LassalleWordBridge
import Conjectures.LassalleUniform

/-! # Strict log-concavity for the first entry of uniquely sorted permutations

Combine the existing base rows and interval boxes with the two new
bridges. The estimate uses the inverse-series recurrence directly.
No Bessel product expansion is required.
-/

namespace LassalleRefinement

theorem refined_coefficient_bridge : RefinedCoefficientBridge := by
  intro k a ha
  rw [refinement_eq_combA]
  exact LassalleCombBridge.combA_eq_quotientRow k a ha

theorem exact_lassalle : ExactLassalleConjecture :=
  exactLassalleConjecture_of_source_inputs refined_coefficient_bridge uniform_estimate_unconditional

theorem strict_refinement (k a : ℕ) (ha : 0 < a) (hi : a < 2 * k) :
    refinement k (a - 1) * refinement k (a + 1) < refinement k a ^ 2 := by
  have h : quotientRow k (a - 1) * quotientRow k (a + 1) < quotientRow k a ^ 2 := by
    by_cases hk : k < 54
    · exact quotientRow_strict_through_53 k a hk ha hi
    · exact lassalle_eventual_from_uniform_estimate uniform_estimate_unconditional k a (by omega) ha hi
  rw [← refined_coefficient_bridge k (a-1) (by omega),
      ← refined_coefficient_bridge k (a+1) (by omega), ← refined_coefficient_bridge k a hi.le] at h
  exact_mod_cast h

end LassalleRefinement
