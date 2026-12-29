import StarSharpPath
import StarSharpNestedStrict
import StarSharpNested

/-! # Two nested selections with an arbitrary prescribed gap -/

namespace Stars.Extras
open Finset Sharp

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
  {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q d : ℕ}

private theorem nested_input (hq : 0 < q) {j s : ℕ}
    (no : ¬ NestedRows I X C q (j+1))
    (_bad : ¬ ∀ i ∈ X, Disjoint I (C i)) (mi : MaxMiss I X C s)
    (fit : Fit q j I.card X.card s) : Sharp.Nested q j I.card X.card s := by
  rintro rfl
  exact nested_strict hq no mi fit

/-- At the boundary a nested failure consists entirely of full rows. -/
theorem sharp_nested_rigidity (hq : 0 < q) (shift : q+1 ≤ d)
    (many : I.card+d+q ≤ X.card+1) (fail : ¬ NestedRows I X C q d) :
    X.card+1 = I.card+d+q ∧ ∀ i ∈ X, Disjoint I (C i) := by
  obtain _ | j := d
  · omega
  have rules := nested_rules C q
  have full : ∀ i ∈ X, Disjoint I (C i) := by
    by_contra bad
    obtain ⟨s,mi,fit⟩ := choose_miss (q := q) (j := j) (by omega) bad
    have path := failure_path (G := Sharp.Nested) rules (nested_input hq) fail bad mi fit
    exact nested hq path (by omega)
  have cap := full_bound (by omega : 1 ≤ j+1) (rules.fail (j := j) fail) full
  exact ⟨by omega,full⟩

/-- The row count h+d+q suffices at every shift d ≥ q+1. -/
theorem sharp_nested (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    {q d : ℕ} (hq : 0 < q) (shift : q+1 ≤ d) (many : I.card+d+q ≤ X.card) :
    Sharp.NestedRows I X C q d := by
  by_contra fail
  have := (sharp_nested_rigidity hq shift (by omega) fail).1
  omega

end Stars.Extras
