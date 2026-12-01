import Mathlib

namespace Prove2MeVishnyakovaWeightedRootDisk

noncomputable def transformed {n : ℕ} (a : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X + Polynomial.C (a i))

noncomputable def rising (b : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (b + i)

noncomputable def falling (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℂ))

noncomputable def interpolation {n : ℕ} (b : ℝ) (a : Fin n → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((transformed a).coeff k / rising b k : ℝ) : ℂ) * falling k

end Prove2MeVishnyakovaWeightedRootDisk
