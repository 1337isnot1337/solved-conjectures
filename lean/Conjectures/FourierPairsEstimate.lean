import Conjectures.FourierPairsDense
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The numerical pair-sum obstruction after quotienting in Lemma 4.
All powers use the original Fourier sparsity, even if some cosets cancel. -/

namespace FourierDim.Pairs
open Finset Real Filter
open scoped Classical
noncomputable section

private theorem compare {s l b m a : ℝ} (one : 1 ≤ s) (large : 200 ≤ s^(0.05:ℝ))
    (lnn : 0 ≤ l) (size : l ≤ s^(0.50725:ℝ)) (bad : b ≤ s^(1.95:ℝ))
    (incl : a ≤ m) (mass : m ≤ s)
    (bound : a^2 ≤ 96*(b+(m-a)*m)+24*l^3) : a < 0.997*s := by
  have pos : 0 < s := by linarith
  have gain : s^(1.95:ℝ)*200 ≤ s^2 := calc
    _ ≤ s^(1.95:ℝ)*s^(0.05:ℝ) :=
      mul_le_mul_of_nonneg_left large (by positivity)
    _ = s^2 := by rw [← rpow_add pos,show (1.95:ℝ)+0.05 = (2:ℕ) by norm_num,rpow_natCast]
  have cube : l^3 ≤ s^(1.95:ℝ) := calc
    _ ≤ (s^(0.50725:ℝ))^3 := pow_le_pow_left₀ lnn size _
    _ ≤ s^(1.95:ℝ) := by
      rw [← rpow_mul_natCast pos.le]
      exact rpow_le_rpow_of_exponent_le one (by norm_num)
  by_contra! high
  have missed : (m-a)*m ≤ (0.003*s)*s :=
    (mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr incl)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mass,high]) pos.le)
  have low := pow_le_pow_left₀ (show 0 ≤ 0.997*s by positivity) high 2
  linarith only [gain,cube,bad,bound,missed,low,sq_pos_of_pos pos]

/-- If all but at most s^1.95 of the four-sets are stable, then the
translated pair sums cover fewer than 0.997 s nonzero coefficients. -/
theorem estimate : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G]
    (L : Finset G) (bad : Finset (Finset G)) (z : G) (f : G → ℝ),
    (L.card:ℝ) ≤ (s:ℝ)^(0.50725:ℝ) → (bad.card:ℝ) ≤ (s:ℝ)^(1.95:ℝ) →
    (∀ Q ⊆ L, Q.card = 4 → Q ∉ bad → Stable L Q) → (support f).card ≤ s →
    (∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) → ((covered L z f).card:ℝ) < 0.997*s := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 0.05 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,grow.eventually_ge_atTop 200] with s one large
  intro G _ _ _ _ L bad z f size few clean mass corr
  have incl : (covered L z f).card ≤ (support f).card := card_le_card (filter_subset _ _)
  apply compare (by exact_mod_cast one) large (Nat.cast_nonneg _) size few
    (Nat.cast_le.mpr incl) (Nat.cast_le.mpr mass)
  rw [← Nat.cast_sub incl]
  exact_mod_cast finite_bound L bad z f clean corr

end
end FourierDim.Pairs
