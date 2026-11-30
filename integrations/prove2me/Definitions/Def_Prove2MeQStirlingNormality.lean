import Mathlib

namespace Prove2MeQStirlingNormality

noncomputable def qInteger (a : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range a, Polynomial.X ^ j

noncomputable def elementary (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin L)), ∏ i ∈ S, v i

noncomputable def homogeneous (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin L → Fin (m+1))).filter (fun a =>
    (∑ i, (a i).val) = m), ∏ i, (v i) ^ (a i).val

noncomputable def stirling (family : Fin 4) (n k : ℕ) : Polynomial ℝ :=
  match family with
  | 0 => elementary (n-1) (n-k) (fun i => qInteger (i.val+1))
  | 1 => elementary n (n-k) (fun i => qInteger (2*i.val+1))
  | 2 => homogeneous k (n-k) (fun i => qInteger (i.val+1))
  | 3 => homogeneous (k+1) (n-k) (fun i => qInteger (2*i.val+1))

noncomputable def mass (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  P.coeff j / P.eval 1

noncomputable def mean (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, (j : ℝ) * mass P j

noncomputable def variance (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, ((j : ℝ) - mean P)^2 * mass P j

noncomputable def standardizedCDF (P : Polynomial ℝ) (x : ℝ) : ℝ := by
  classical
  exact ∑ j ∈ P.support.filter (fun j : ℕ => ((j : ℝ)-mean P)/Real.sqrt (variance P) ≤ x),
    mass P j

end Prove2MeQStirlingNormality
