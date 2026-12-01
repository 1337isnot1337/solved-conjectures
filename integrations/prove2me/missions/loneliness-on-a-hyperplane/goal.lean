import Definitions.Def_Prove2MeLonelinessHyperplane

open Prove2MeLonelinessHyperplane

open scoped BigOperators

theorem Prove2MeLonelinessHyperplane.bound_and_uniform_rate (k : ℕ) (_hk : 2 ≤ k) (m : Fin k → ℤ) (_hm : PrimitiveNormal m)
    (_hadm : Admissible m) :
    (∀ N : ℕ, ∀ v ∈ box m N, ∀ s : Fin k → ℝ, shifted v s ≤ upper m s) ∧
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (box m N).Nonempty ∧ failureFraction m N ε ≤ C/(N : ℝ) := by sorry
