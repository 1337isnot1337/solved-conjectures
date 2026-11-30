import Definitions.Def_Prove2MePermanentFace

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.threshold_unique_minimizer (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (m : ℝ) + Real.sqrt m ≤ n) :
    let A₀ := boundaryMinimizer m n
    Face m n A₀ ∧
    Matrix.permanent A₀ =
      ((n.factorial : ℝ) * m.factorial * ((n : ℝ)-m)^(n-m)) /
        ((n-m).factorial * (n : ℝ)^(n+m)) ∧
    ∀ A, Face m n A → Matrix.permanent A₀ ≤ Matrix.permanent A ∧
      (Matrix.permanent A₀ = Matrix.permanent A → A = A₀) := by sorry
