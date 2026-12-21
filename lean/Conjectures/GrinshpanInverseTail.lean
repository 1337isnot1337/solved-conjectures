import Conjectures.GrinshpanSlitLimits

/-!
# Consecutive inverse coefficients in the linear range

The reciprocal tail estimate passes to coefficientwise limits of direct
chains. With H(v) = −f⁻¹(−v) and a₂ = [z²]f, the identity
(1−a₂v)H = v + v H (1/v−1/H−a₂) then gives (2) for all powers at once.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Filter
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

private abbrev PS := PowerSeries ℂ

variable {f : PS} {F : ℕ → PS} {G : ℕ → ℝ → PS} {d : ℕ → ℝ → ℂ}

private theorem toward (hf : Tendsto F atTop (𝓝 f)) (j : ℕ) :
    Tendsto (fun i => coeff j (F i)) atTop (𝓝 (coeff j f)) :=
  (WithPiTopology.tendsto_iff_coeff_tendsto ℂ _ _ _).mp hf j

private theorem recip_limit (hf : Tendsto F atTop (𝓝 f)) (j : ℕ) :
    Tendsto (fun i => recip (F i) j) atTop (𝓝 (recip f j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp_rw [recip.eq_1 f j,fun i => recip.eq_1 (F i) j]
    apply ((toward hf _).sub tendsto_const_nhds).sub
    exact tendsto_finsetSum _ fun i _ => (ih i i.isLt).mul (toward hf _)

private theorem tail_limit (hf : Tendsto F atTop (𝓝 f)) (j : ℕ) :
    Tendsto (fun i => coeff j (tail (F i))) atTop (𝓝 (coeff j (tail f))) := by
  simp only [tail,map_sub,shifted,coeff_mk,coeff_C]
  apply (recip_limit hf _).sub
  by_cases hj : j = 0
  · simp only [hj]
    exact toward hf _
  · simp only [ite_eq_right hj]
    exact tendsto_const_nhds

theorem inverse_major (h : Approximates G d f) :
    Major (reflect (rev f)) positiveInverse := by
  intro j
  exact le_of_tendsto' (toward h.inverses j).norm fun i => (h.direct i).major j

theorem tail_major (h : Approximates G d f) :
    Major (tail (reflect (rev f))) positiveInverse := by
  intro j
  exact le_of_tendsto' (tail_limit h.inverses j).norm fun i =>
    (h.direct i).inverse.reciprocal.2 j

private theorem factor (h : Approximates G d f) :
    (1-C (coeff 2 f)*X)*reflect (rev f) =
      X + X * tail (reflect (rev f)) * reflect (rev f) := by
  let H := reflect (rev f)
  obtain ⟨h₀,h₁⟩ := h.normalized
  have hz : constantCoeff H = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_reflect,coeff_zero_eq_constantCoeff_apply,
      rev_const,mul_zero,neg_zero]
  have hl : coeff 1 H = 1 := by rw [coeff_reflect,rev_linear h₀ h₁]; simp
  have hq : coeff 2 H = coeff 2 f := by rw [coeff_reflect,rev_quadratic h₀ h₁]; simp
  have hx : X * shifted H = J H := by
    ext j
    rw [coeff_J]
    cases j with
    | zero => rw [Radial.zero hl,coeff_zero_X_mul]
    | succ j => rw [coeff_succ_X_mul,shifted,coeff_mk]
  have he := equation hz hl
  rw [← hx] at he
  change (1-C (coeff 2 f)*X)*H = X + X * tail H * H
  rw [tail,hq]
  linear_combination he

private theorem positive_factor :
    (1-C 2*X)*positiveInverse = X + X * positiveInverse * positiveInverse := by
  have hc : 1 + positiveInverse = cat := by
    rw [positiveInverse,mul_comm,add_comm,cat_eq]
  have he : positiveInverse = X * (1+positiveInverse)^2 := by rw [hc]; rfl
  rw [map_ofNat]
  linear_combination he

theorem inverse_difference (h : Approximates G d f) {k : ℕ} (hk : 0 < k) :
    Major ((1-C (coeff 2 f)*X)*reflect (rev f)^k) ((1-C 2*X)*positiveInverse^k) := by
  obtain _|k := k
  · omega
  rw [pow_succ',pow_succ' positiveInverse,← mul_assoc,← mul_assoc,factor h,positive_factor]
  have hi := inverse_major h
  exact (major_X.add ((major_X.mul (tail_major h)).mul hi)).mul (hi.pow _)

/-- Equation (2), with an arbitrary coefficient index and any positive power. -/
theorem inverse_pair (h : Approximates G d f) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    ‖coeff (p+1) (reflect (rev f)^k) - coeff 2 f * coeff p (reflect (rev f)^k)‖ ≤
      coeff (p+1) (positiveInverse^k) - 2 * coeff p (positiveInverse^k) := by
  have he := inverse_difference h hk (p+1)
  simpa only [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul] using he

end
end Grinshpan.Linear
