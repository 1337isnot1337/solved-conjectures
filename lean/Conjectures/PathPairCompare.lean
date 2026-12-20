import Conjectures.PathPairScale

namespace PathPair.Packing
open Filter Real
open scoped Classical
noncomputable section

theorem room {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ g h : ℕ, (g:ℝ) ≤ (1+η)*D n → (h:ℝ) ≤ η*D n →
      2 + 2*g*h < n := by
  filter_upwards [D_pow_le (a:=3) (b:=1) zero_lt_one,
    D_tendsto.eventually (eventually_ge_atTop 2),
    D_tendsto.eventually (eventually_ge_atTop (2*(1+η)*η+1))] with n hp low high
  intro g h hg hh
  have p : D n ^ 3 ≤ (n:ℝ) := by simpa using hp
  have q : 2 < D n ^ 2 := by nlinarith only [low]
  have t := mul_le_mul_of_nonneg_right high (sq_nonneg (D n))
  have u := mul_le_mul hg hh (Nat.cast_nonneg _) (by positivity)
  have a : (2:ℝ) + 2*g*h < n := by linarith only [p,q,t,u]
  exact_mod_cast a

end
end PathPair.Packing
