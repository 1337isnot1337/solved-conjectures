import Conjectures.MubayiSharp

/-! Write the contribution below a continuing root as a quadratic and
a cubic in the remaining mass. The proportions are fixed during the
root variation. -/
namespace LiuMubayiNonjump.Canopy

variable {t a b u v x y κ : ℝ}

private theorem quadratic (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ a*b + a^2*u*(1-u) + b^2*v*(1-v) ∧
      a*b + a^2*u*(1-u) + b^2*v*(1-v) ≤ 5/12 := by
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg ha hb)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hu.1) (sub_nonneg.mpr hu.2)))
      (mul_nonneg (mul_nonneg (sq_nonneg _) hv.1) (sub_nonneg.mpr hv.2))
  have eq := congrArg (fun q : ℝ => q^2) hs
  linarith only [eq, sq_nonneg (a-b), mul_nonneg (sq_nonneg a) (sq_nonneg (u-1/2)),
    mul_nonneg (sq_nonneg b) (sq_nonneg (v-1/2))]

private theorem cubic (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hs : a+b=1)
    (hx : 0 ≤ x ∧ x ≤ g) (hy : 0 ≤ y ∧ y ≤ g) :
    0 ≤ a^3*x + b^3*y ∧ a^3*x + b^3*y ≤ 7*g/16 := by
  have h₁ : 0 ≤ a^3 := pow_nonneg (by linarith) _
  have h₂ : 0 ≤ b^3 := pow_nonneg (by linarith) _
  have eq : a^3+b^3 = 1-3*a*b := by
    rw [show b = 1-a by linarith]
    ring
  have le : a^3+b^3 ≤ 7/16 := by
    nlinarith only [eq, hs, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  refine ⟨add_nonneg (mul_nonneg h₁ hx.1) (mul_nonneg h₂ hy.1), ?_⟩
  unfold g at hx hy ⊢
  linarith only [le, mul_le_mul_of_nonneg_left hx.2 h₁, mul_le_mul_of_nonneg_left hy.2 h₂]

theorem join_root (ht : 37/100 < t) (ht' : t < 13/20)
    (ha : (1-t)/4 < a) (hb : (1-t)/4 < b) (hs : t+a+b=1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ g) (hy : 0 ≤ y ∧ y ≤ g) (hk : 3/4 ≤ κ)
    (opt : ∀ z, 0 ≤ z → z ≤ 1 →
      joinVal z ((1-z)*(a/(1-t))) ((1-z)*(b/(1-t))) u v x y + κ*z*(1-z) ≤
      joinVal t a b u v x y + κ*t*(1-t)) :
    43/100 < t ∧ t ≤ 1/2 ∧ (11/10 ≤ κ → 45/100 < t) := by
  have ht₀ : 0 < t := by linarith
  have ht₁ : t < 1 := by linarith
  have pos : 0 < 1-t := by linarith
  let l := a/(1-t)
  let r := b/(1-t)
  have hl : 1/4 ≤ l := (le_div_iff₀ pos).mpr (by linarith)
  have hr : 1/4 ≤ r := (le_div_iff₀ pos).mpr (by linarith)
  have sum : l+r = 1 := by
    unfold l r
    rw [← add_div, div_eq_iff pos.ne']
    linarith
  let E := l*r + l^2*u*(1-u) + r^2*v*(1-v)
  let F := l^3*x + r^3*y
  have he : 0 ≤ E ∧ E ≤ 5/12 := quadratic (by linarith) (by linarith) sum hu hv
  have hf : 0 ≤ F ∧ F ≤ 7*g/16 := cubic hl hr sum hx hy
  have h₁ : 3*(1-t)^2*F ≤ 3*(63/100)^2*(7*g/16) := by
    exact mul_le_mul (by nlinarith) hf.2 hf.1 (by norm_num)
  have val (z : ℝ) : z*(1-z)^2*E+(1-z)^3*F =
      joinVal z ((1-z)*l) ((1-z)*r) u v x y := by
    unfold E F joinVal
    ring
  refine root_sharp ht₀ ht₁ he hf h₁ hk (root_identity ht₀ ht₁ ?_)
  intro z hz hz'
  rw [val, val, show (1-t)*l = a by unfold l; field_simp,
    show (1-t)*r = b by unfold r; field_simp]
  exact opt z hz hz'

end LiuMubayiNonjump.Canopy
