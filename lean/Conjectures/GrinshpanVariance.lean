import Conjectures.GrinshpanDelete

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

theorem split {u v : ℂ} {b m : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hv : ‖v‖ ≤ b) (hu : ‖(b+m) • u - v‖ ≤ m) :
    ‖v - b • u‖ ^ 2 ≤ b*m*(1 - ‖u‖^2) := by
  have hi : b * ‖(b+m) • u - v‖ ^ 2 + m * ‖v‖ ^ 2 =
      (b+m) * (‖v-b • u‖ ^ 2 + b*m*‖u‖ ^ 2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hb.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hm.le)
  rw [hi] at he
  apply le_of_mul_le_mul_left _ (add_pos hb hm)
  linarith

/-- Separating the constant term of a single square-root factor controls
the change to the remaining coefficient. -/
theorem variance (h : Prefix c) (hc : coeff 0 c = 1) (hr : 1 ≤ r)
    (hf : Major f (L r)) (j : ℕ) {u : ℂ}
    (hu : coeff (j+1) (c*f) = B (r+1) (j+1) • u) :
    ‖coeff (j+1) f - B r (j+1) • u‖ ^ 2 ≤
      ((r:ℝ)/(j+1)) * B (r+1) j ^ 2 * (1 - ‖u‖ ^ 2) := by
  have ht := without_zero h hc hr hf j
  rw [hu,bin_step] at ht
  have hy := split (positive hr (j+1)) (positive (by omega : 0 < r+1) j) (hf (j+1)) ht
  rw [sq (B _ j),← mul_assoc,← bin_ratio hr]
  exact hy

end
end Grinshpan.Root
