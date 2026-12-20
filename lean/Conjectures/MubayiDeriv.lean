import Conjectures.MubayiPolys

/-! A two-sided cubic variation at a maximum has zero linear term.
This elementary version also applies to transfers between children. -/
namespace LiuMubayiNonjump.Canopy

private theorem one_sided {b c d r : ℝ} (hr : 0 < r)
    (opt : ∀ z : ℝ, 0 ≤ z → z ≤ r → b*z + c*z^2 + d*z^3 ≤ 0) : b ≤ 0 := by
  by_contra! hb
  let K := 1 + |c| + |d|
  have hk : 0 < K := by unfold K; positivity
  let z := min (min 1 r) (b/K)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : z ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h₂ : z ≤ r := le_trans (min_le_left _ _) (min_le_right _ _)
  have h₃ : z * K ≤ b := (le_div_iff₀ hk).mp (min_le_right _ _)
  have hc := mul_le_mul_of_nonneg_right (neg_abs_le c) hz.le
  have hd := mul_le_mul_of_nonneg_right (neg_abs_le d) (sq_nonneg z)
  have hs := mul_le_mul_of_nonneg_left
    (show z^2 ≤ z by nlinarith only [hz,h₁]) (abs_nonneg d)
  have hg : 0 < b + c*z + d*z^2 := by
    unfold K at h₃
    linarith only [hz, h₃, hc, hd, hs]
  exact (not_lt_of_ge (opt z hz.le h₂)) (by
    nlinarith only [mul_pos hg hz])

theorem cubic_variation {b c d r : ℝ} (hr : 0 < r)
    (opt : ∀ z : ℝ, -r ≤ z → z ≤ r → b*z + c*z^2 + d*z^3 ≤ 0) : b = 0 := by
  have lo : -b ≤ 0 := by
    apply one_sided (c := c) (d := -d) hr
    intro z hz hz'
    linarith only [opt (-z) (neg_le_neg hz') (by linarith)]
  exact le_antisymm (one_sided hr fun z hz => opt z (by linarith)) (by linarith)

theorem root_identity {t E F κ : ℝ} (ht : 0 < t) (ht' : t < 1)
    (opt : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      q*(1-q)^2*E+(1-q)^3*F+κ*q*(1-q) ≤
      t*(1-t)^2*E+(1-t)^3*F+κ*t*(1-t)) :
    κ*(1-2*t) = (1-t)*(3*t-1)*E + 3*(1-t)^2*F := by
  apply sub_eq_zero.mp
  refine cubic_variation (c := (3*t-2)*E+3*(1-t)*F-κ) (d := E-F)
    (r := min t (1-t)) (lt_min ht (by linarith)) ?_
  intro z hl hu
  have h₁ := le_trans (neg_le_neg (min_le_left _ _)) hl
  have h₂ := le_trans hu (min_le_right _ _)
  linarith only [opt (t+z) (by linarith) (by linarith)]

end LiuMubayiNonjump.Canopy
