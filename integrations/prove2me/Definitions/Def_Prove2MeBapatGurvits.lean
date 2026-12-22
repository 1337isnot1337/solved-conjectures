import Mathlib

namespace Prove2MeBapatGurvits

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def mixed {n : ℕ} (A : Fin n → Mat n) : ℂ :=
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)
  MvPolynomial.coeff (∑ i : Fin n, Finsupp.single i 1) M.det

noncomputable def varianceSum {n : ℕ} (A : Fin n → Mat n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2

end Prove2MeBapatGurvits
