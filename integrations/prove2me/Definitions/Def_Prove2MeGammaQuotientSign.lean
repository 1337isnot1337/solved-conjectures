import Mathlib

namespace Prove2MeGammaQuotientSign

noncomputable def kernelMatrix {r : ℕ} (d : ℝ) (x y : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => Real.Gamma (x i+y j+d) / Real.Gamma (x i+y j)

noncomputable def signature (r : ℕ) (d : ℝ) : ℝ :=
  (-1 : ℝ)^(r*(r-1)/2) * ∏ j ∈ Finset.range r, ∏ k ∈ Finset.range j, (d-k)

def MatchesSign (a b : ℝ) : Prop :=
  (a=0 ↔ b=0) ∧ (0<a ↔ 0<b) ∧ (a<0 ↔ b<0)

end Prove2MeGammaQuotientSign
