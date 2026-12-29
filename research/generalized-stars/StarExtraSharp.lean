import StarSharpPath
import StarSharpFinite
import StarSharpLarge

/-! # Selecting rows with q extra indices for d ≥ 2q + 1 -/

namespace Stars.Extras
open Finset Sharp

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
  {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q d : ℕ}

private theorem extra_rules (C : ι → Finset V) (q : ℕ) :
    Rules C q (fun I X j => ¬ ExtraRows I X C q (j+1)) where
  fail := fun no => no
  row := fun no hi => restrict_row no hi
  column := fun no hi hx => restrict_column no hi hx

/-- The shift-one bound supplies the starting ratio. -/
private theorem basic_input {j s : ℕ} (fail : ¬ ExtraRows I X C q (j+1))
    (_bad : ¬ ∀ i ∈ X, Disjoint I (C i)) (_mi : MaxMiss I X C s)
    (fit : Fit q j I.card X.card s) : Basic q j I.card X.card s := by
  rintro rfl
  have h : 1 ≤ I.card := fit.ps.trans fit.sh
  have bound := shift_one fail
  have many := fit.many
  omega

/-- A failure at shift d and h+d+q−1 or more rows has equality in
the row count and every row contains every column. -/
theorem improved_rigidity (hq : 1 ≤ q) (shift : 2*q+1 ≤ d ∨ 35*q+57 ≤ 19*d)
    (many : I.card+d+q ≤ X.card+1) (fail : ¬ ExtraRows I X C q d) :
    X.card+1 = I.card+d+q ∧ ∀ i ∈ X, Disjoint I (C i) := by
  obtain _ | j := d
  · omega
  have full : ∀ i ∈ X, Disjoint I (C i) := by
    by_contra bad
    obtain ⟨s,mi,fit⟩ := choose_miss (q := q) (j := j) (by omega) bad
    rcases lt_or_ge q 12 with small | big
    · have path := failure_path (G := Basic) (extra_rules C q) basic_input fail bad mi fit
      exact Sharp.finite hq small path (by omega)
    · have path := failure_path (G := Wide) (extra_rules C q) wide_input fail bad mi fit
      exact Sharp.large big path (by omega)
  have cap := full_bound (by omega : 1 ≤ j+1) fail full
  exact ⟨by omega,full⟩

/-- The uniform shift 2q+1 is always admissible. -/
theorem sharp_rigidity (hq : 1 ≤ q) (shift : 2*q+1 ≤ d)
    (many : I.card+d+q ≤ X.card+1) (fail : ¬ ExtraRows I X C q d) :
    X.card+1 = I.card+d+q ∧ ∀ i ∈ X, Disjoint I (C i) :=
  improved_rigidity hq (Or.inl shift) many fail

/-- The reciprocal estimate allows a smaller shift as q grows. -/
theorem improved_rows (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (shift : 2*q+1 ≤ d ∨ 35*q+57 ≤ 19*d)
    (many : I.card+d+q ≤ X.card) : ExtraRows I X C q d := by
  by_contra fail
  have := (improved_rigidity hq shift (by omega) fail).1
  omega

/-- Select a nonempty family and q extra indices containing its intersection. -/
theorem sharp_rows (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    {q d : ℕ} (hq : 1 ≤ q) (shift : 2*q+1 ≤ d) (many : I.card+d+q ≤ X.card) :
    ExtraRows I X C q d :=
  improved_rows I X C hq (Or.inl shift) many

end Stars.Extras
