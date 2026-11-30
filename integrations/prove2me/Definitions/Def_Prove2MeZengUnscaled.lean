import Mathlib

namespace Prove2MeZengUnscaled

noncomputable def qPochhammer (a q : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1-a*q^j)

noncomputable def b (q c : ℝ) (k : ℕ) : ℝ :=
  qPochhammer q q k * qPochhammer c q k

noncomputable def row (q c : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n+1),
    Polynomial.monomial k (q^(k*(k-1))*b q c n / (b q c k * b q c (n-k)))

end Prove2MeZengUnscaled
