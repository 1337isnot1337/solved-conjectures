import Conjectures.TaylorSeriesCentre.Packet

/-!
# Uniform bounds for packets after a change of variables

For a change of variables `ψ` with `ψ 0 = 0` and derivative `p` at `0`, the function
`wavelet F h p ψ` is `F` on the scale `h`, transported by `ψ`, with the linear part of the phase
removed. It and its Fourier transform decay quadratically with constants that depend only on
bounds for the first two derivatives of `ψ`.
-/

namespace TaylorSeriesCentre

open MeasureTheory Real FourierTransform SchwartzMap Filter Topology

noncomputable section

/-- `σ ↦ e^{i(ψ(hσ) - p h σ)/h²} F(ψ(hσ)/h)`. -/
def wavelet (F : ℝ → ℂ) (h p : ℝ) (ψ : ℝ → ℝ) (σ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((ψ (h * σ) - p * (h * σ)) / h ^ 2 : ℝ) : ℂ)) * F (ψ (h * σ) / h)

lemma norm_hat_le {X : ℝ → ℂ} {M : ℝ} (hX : ∀ x, ‖X x‖ ≤ M * (1 + x ^ 2)⁻¹) (ξ : ℝ) :
    ‖hat X ξ‖ ≤ M / 2 := by
  rw [norm_hat]
  have h1 : ‖𝓕 X (ξ / (2 * π))‖ ≤ ∫ x, ‖X x‖ := Real.norm_fourier_le_integral_norm _ _
  have h2 : ∫ x, ‖X x‖ ≤ M * π := by
    rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (integrable_inv_one_add_sq.const_mul M) (Eventually.of_forall hX)
  calc (2 * π)⁻¹ * ‖𝓕 X (ξ / (2 * π))‖ ≤ (2 * π)⁻¹ * (M * π) := by gcongr; exact h1.trans h2
    _ = M / 2 := by field_simp

lemma integrable_of_decay {X : ℝ → ℂ} {M : ℝ} (hm : AEStronglyMeasurable X volume)
    (hX : ∀ x, ‖X x‖ ≤ M * (1 + x ^ 2)⁻¹) : Integrable X :=
  (integrable_inv_one_add_sq.const_mul M).mono' hm (Eventually.of_forall hX)

lemma hat_decay {X X' X'' : ℝ → ℂ} {M : ℝ} (h1 : ∀ x, HasDerivAt X (X' x) x)
    (h2 : ∀ x, HasDerivAt X' (X'' x) x) (b0 : ∀ x, ‖X x‖ ≤ M * (1 + x ^ 2)⁻¹)
    (b1 : ∀ x, ‖X' x‖ ≤ M * (1 + x ^ 2)⁻¹) (b2 : ∀ x, ‖X'' x‖ ≤ M * (1 + x ^ 2)⁻¹) (ξ : ℝ) :
    ‖hat X ξ‖ ≤ M * (1 + ξ ^ 2)⁻¹ := by
  have d1 : Differentiable ℝ X := fun x => (h1 x).differentiableAt
  have d2 : Differentiable ℝ X' := fun x => (h2 x).differentiableAt
  have e1 : deriv X = X' := funext fun x => (h1 x).deriv
  have e2 : deriv X' = X'' := funext fun x => (h2 x).deriv
  have m2 : AEStronglyMeasurable X'' volume := by
    rw [← e2]; exact (measurable_deriv X').aestronglyMeasurable
  have i0 := integrable_of_decay d1.continuous.aestronglyMeasurable b0
  have i1 := integrable_of_decay d2.continuous.aestronglyMeasurable b1
  have i2 := integrable_of_decay m2 b2
  have f1 := congrFun (Real.fourier_deriv i0 d1 (by rwa [e1])) (ξ / (2 * π))
  have f2 := congrFun (Real.fourier_deriv i1 d2 (by rwa [e2])) (ξ / (2 * π))
  rw [e1] at f1
  rw [e2, f1] at f2
  have hn : ‖hat X'' ξ‖ = ξ ^ 2 * ‖hat X ξ‖ := by
    rw [norm_hat, norm_hat, f2]
    have : ‖(2 * π * Complex.I * ((ξ / (2 * π) : ℝ) : ℂ) : ℂ)‖ = |ξ| := by
      rw [show (2 * π * Complex.I * ((ξ / (2 * π) : ℝ) : ℂ) : ℂ) = (ξ : ℂ) * Complex.I by
        have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
        push_cast; field_simp]
      simp
    rw [smul_smul, norm_smul, norm_mul, this, abs_mul_abs_self]
    ring
  have g0 := norm_hat_le b0 ξ
  have g2 := norm_hat_le b2 ξ
  rw [hn] at g2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

lemma schwartz_decay4 (F : 𝓢(ℝ, ℂ)) : ∃ D : ℝ, 0 < D ∧
    ∀ y : ℝ, ‖F y‖ ≤ D / (1 + y ^ 2) ^ 2 := by
  obtain ⟨c0, p0, h0⟩ := F.decay 0 0
  obtain ⟨c2, p2, h2⟩ := F.decay 2 0
  obtain ⟨c4, p4, h4⟩ := F.decay 4 0
  refine ⟨c0 + 2 * c2 + c4, by positivity, fun y => ?_⟩
  have g0 := h0 y
  have g2 := h2 y
  have g4 := h4 y
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs, sq_abs] at g0 g2
  have e4 : ‖y‖ ^ 4 = y ^ 4 := by
    rw [Real.norm_eq_abs, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [norm_iteratedFDeriv_zero, e4] at g4
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma abs_le_of_deriv {ψ ψ1 : ℝ → ℝ} {a : ℝ} (h1 : ∀ u, HasDerivAt ψ (ψ1 u) u) (h0 : ψ 0 = 0)
    (ha : ∀ u, a ≤ ψ1 u) (u : ℝ) : a ^ 2 * u ^ 2 ≤ ψ u ^ 2 ∨ a < 0 := by
  rcases lt_or_ge a 0 with ha0 | ha0
  · exact Or.inr ha0
  left
  have hm : Monotone fun u => ψ u - a * u := by
    apply monotone_of_deriv_nonneg
    · exact fun u => ((h1 u).sub ((hasDerivAt_id' u).const_mul a)).differentiableAt
    · intro u
      have := ((h1 u).fun_sub ((hasDerivAt_id' u).const_mul a)).deriv
      rw [this]; linarith [ha u]
  rcases le_total 0 u with hu | hu
  · have := hm hu
    simp only [h0, mul_zero, sub_zero] at this
    have h2 : 0 ≤ a * u := by positivity
    rw [← mul_pow]; gcongr; linarith
  · have := hm hu
    simp only [h0, mul_zero, sub_zero] at this
    have h2 : 0 ≤ -(a * u) := by nlinarith
    nlinarith

theorem wavelet_bounds (F : 𝓢(ℝ, ℂ)) {a A1 A2 : ℝ} (ha : 0 < a) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (ψ ψ1 ψ2 : ℝ → ℝ), 0 < h → h ≤ 1 →
      (∀ u, HasDerivAt ψ (ψ1 u) u) → (∀ u, HasDerivAt ψ1 (ψ2 u) u) → ψ 0 = 0 →
      (∀ u, a ≤ ψ1 u) → (∀ u, |ψ1 u| ≤ A1) → (∀ u, |ψ2 u| ≤ A2) →
      Continuous (wavelet F h (ψ1 0) ψ) ∧
      (∀ σ, ‖wavelet F h (ψ1 0) ψ σ‖ ≤ C * (1 + σ ^ 2)⁻¹) ∧
      ∀ ξ, ‖hat (wavelet F h (ψ1 0) ψ) ξ‖ ≤ C * (1 + ξ ^ 2)⁻¹ := by
  obtain ⟨D0, q0, hD0⟩ := schwartz_decay4 F
  obtain ⟨D1, q1, hD1⟩ := schwartz_decay4 (derivCLM ℂ ℂ F)
  obtain ⟨D2, q2, hD2⟩ := schwartz_decay4 (derivCLM ℂ ℂ (derivCLM ℂ ℂ F))
  set F1 : 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ F with hF1
  set F2 : 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ F1 with hF2
  have dF : ∀ y, HasDerivAt F (F1 y) y := fun y => F.differentiableAt.hasDerivAt
  have dF1 : ∀ y, HasDerivAt F1 (F2 y) y := fun y => F1.differentiableAt.hasDerivAt
  set D := D0 + D1 + D2
  have hD : 0 < D := by positivity
  set m := a ^ 2 / (1 + a ^ 2) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := by rw [hm, div_le_one (by positivity)]; linarith
  have hma : m ≤ a ^ 2 := by
    rw [hm, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  set K := (A1 + A2 + 1) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (2 * D / m ^ 2), by positivity, ?_⟩
  intro h ψ ψ1 ψ2 hh hh1 d1 d2 h0 l1 u1 u2
  set p := ψ1 0
  set τ : ℝ → ℝ := fun σ => ψ (h * σ) / h with hτ
  set θ : ℝ → ℝ := fun σ => (ψ (h * σ) - p * (h * σ)) / h ^ 2 with hθ
  have dh : ∀ σ, HasDerivAt (fun σ : ℝ => h * σ) h σ := fun σ => by
    simpa using (hasDerivAt_id' σ).const_mul h
  have dτ : ∀ σ, HasDerivAt τ (ψ1 (h * σ)) σ := fun σ => by
    refine (((d1 (h * σ)).comp σ (dh σ)).div_const h).congr_deriv ?_
    field_simp
  have dτ' : ∀ σ, HasDerivAt (fun σ => ψ1 (h * σ)) (ψ2 (h * σ) * h) σ := fun σ =>
    (d2 (h * σ)).comp σ (dh σ)
  have dθ : ∀ σ, HasDerivAt θ ((ψ1 (h * σ) - p) / h) σ := fun σ => by
    refine ((((d1 (h * σ)).comp σ (dh σ)).sub ((dh σ).const_mul p)).div_const (h ^ 2)).congr_deriv ?_
    field_simp
  have dθ' : ∀ σ, HasDerivAt (fun σ => (ψ1 (h * σ) - p) / h) (ψ2 (h * σ)) σ := fun σ => by
    refine (((dτ' σ).sub_const p).div_const h).congr_deriv ?_
    field_simp
  set e : ℝ → ℂ := fun σ => Complex.exp (Complex.I * ((θ σ : ℝ) : ℂ)) with he
  have ne : ∀ σ, ‖e σ‖ = 1 := fun σ => norm_phase _
  have de : ∀ σ, HasDerivAt e (e σ * (Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ))) σ := fun σ =>
    ((dθ σ).ofReal_comp.const_mul Complex.I).cexp
  have cF : ∀ σ, HasDerivAt (fun σ => F (τ σ)) ((ψ1 (h * σ) : ℂ) * F1 (τ σ)) σ := fun σ => by
    have := (dF (τ σ)).scomp σ (dτ σ)
    simpa [Function.comp_def] using this
  have cF1 : ∀ σ, HasDerivAt (fun σ => F1 (τ σ)) ((ψ1 (h * σ) : ℂ) * F2 (τ σ)) σ := fun σ => by
    have := (dF1 (τ σ)).scomp σ (dτ σ)
    simpa [Function.comp_def] using this
  set X1 : ℝ → ℂ := fun σ => e σ * ((Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ)) * F (τ σ) +
    (ψ1 (h * σ) : ℂ) * F1 (τ σ)) with hX1
  set X2 : ℝ → ℂ := fun σ => e σ * ((Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ)) *
      ((Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ)) * F (τ σ) + (ψ1 (h * σ) : ℂ) * F1 (τ σ)) +
      (Complex.I * (ψ2 (h * σ) : ℂ) * F (τ σ) +
        (Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ)) * ((ψ1 (h * σ) : ℂ) * F1 (τ σ)) +
        (((ψ2 (h * σ) * h : ℝ) : ℂ) * F1 (τ σ) +
          (ψ1 (h * σ) : ℂ) * ((ψ1 (h * σ) : ℂ) * F2 (τ σ))))) with hX2
  have D1' : ∀ σ, HasDerivAt (wavelet F h p ψ) (X1 σ) σ := fun σ => by
    refine ((de σ).mul (cF σ)).congr_deriv ?_
    rw [hX1]; ring
  have D2' : ∀ σ, HasDerivAt X1 (X2 σ) σ := fun σ => by
    refine ((de σ).mul ((((dθ' σ).ofReal_comp.const_mul Complex.I).mul (cF σ)).add
      ((dτ' σ).ofReal_comp.mul (cF1 σ)))).congr_deriv ?_
    rw [hX2]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  -- bounds
  have bθ : ∀ σ, |(ψ1 (h * σ) - p) / h| ≤ A2 * |σ| := fun σ => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ1) (f' := ψ2) (C := A2)
      (s := Set.univ) (fun x _ => (d2 x).hasDerivWithinAt) (fun x _ => u2 x) convex_univ
      (Set.mem_univ 0) (Set.mem_univ (h * σ))
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at this
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith
  have hW : ∀ σ, D / (1 + τ σ ^ 2) ^ 2 * (1 + |σ|) ^ 2 ≤ 2 * D / m ^ 2 * (1 + σ ^ 2)⁻¹ := by
    intro σ
    have h1 : m * (1 + σ ^ 2) ≤ 1 + τ σ ^ 2 := by
      have h2 := (abs_le_of_deriv d1 h0 l1 (h * σ)).resolve_right (by linarith)
      have h3 : a ^ 2 * σ ^ 2 ≤ τ σ ^ 2 := by
        rw [hτ]; simp only [div_pow]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [sq_nonneg σ]
    have h4 : (1 + |σ|) ^ 2 ≤ 2 * (1 + σ ^ 2) := by
      nlinarith [sq_nonneg (1 - |σ|), sq_abs σ]
    calc D / (1 + τ σ ^ 2) ^ 2 * (1 + |σ|) ^ 2
        ≤ D / (m * (1 + σ ^ 2)) ^ 2 * (2 * (1 + σ ^ 2)) := by gcongr
      _ = _ := by field_simp
  have hone : ∀ σ : ℝ, 1 ≤ (1 + |σ|) ^ 2 := fun σ => one_le_pow₀ (by linarith [abs_nonneg σ])
  have g0 : ∀ y, ‖F y‖ ≤ D / (1 + y ^ 2) ^ 2 := fun y => (hD0 y).trans (by
    gcongr; simp only [D]; linarith)
  have g1 : ∀ y, ‖F1 y‖ ≤ D / (1 + y ^ 2) ^ 2 := fun y => (hD1 y).trans (by
    gcongr; simp only [D]; linarith)
  have g2 : ∀ y, ‖F2 y‖ ≤ D / (1 + y ^ 2) ^ 2 := fun y => (hD2 y).trans (by
    gcongr; simp only [D]; linarith)
  have final : ∀ (Z : ℂ) (σ : ℝ), ‖Z‖ ≤ (D / (1 + τ σ ^ 2) ^ 2) *
      ((A2 * |σ| + A1) ^ 2 + 2 * A2 + 1) → ‖Z‖ ≤ K * (2 * D / m ^ 2) * (1 + σ ^ 2)⁻¹ := by
    intro Z σ hZ
    set W := D / (1 + τ σ ^ 2) ^ 2 with hWdef
    have hW0 : 0 ≤ W := by positivity
    have hs := abs_nonneg σ
    have h1 : (A2 * |σ| + A1) ^ 2 ≤ (A1 + A2) ^ 2 * (1 + |σ|) ^ 2 := by
      rw [← mul_pow]; gcongr; nlinarith
    have h2 : (A2 * |σ| + A1) ^ 2 + 2 * A2 + 1 ≤ K * (1 + |σ|) ^ 2 := by
      have h3 := hone σ
      have h4 : (2 * A2 + 1) * 1 ≤ (2 * A2 + 1) * (1 + |σ|) ^ 2 := by gcongr
      have h5 : ((A1 + A2) ^ 2 + (2 * A2 + 1)) * (1 + |σ|) ^ 2 ≤ K * (1 + |σ|) ^ 2 := by
        gcongr; rw [hK]; nlinarith
      linarith
    calc ‖Z‖ ≤ W * ((A2 * |σ| + A1) ^ 2 + 2 * A2 + 1) := hZ
      _ ≤ W * (K * (1 + |σ|) ^ 2) := by gcongr
      _ = K * (W * (1 + |σ|) ^ 2) := by ring
      _ ≤ K * (2 * D / m ^ 2 * (1 + σ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hW σ) hK0.le
      _ = _ := by ring
  have k0 : ∀ σ, ‖wavelet F h p ψ σ‖ ≤ K * (2 * D / m ^ 2) * (1 + σ ^ 2)⁻¹ := fun σ => by
    refine final _ σ ?_
    have h1 : ‖wavelet F h p ψ σ‖ = ‖F (τ σ)‖ := by
      change ‖e σ * F (τ σ)‖ = _
      rw [norm_mul, ne, one_mul]
    rw [h1]
    refine (g0 _).trans ?_
    have : (1 : ℝ) ≤ (A2 * |σ| + A1) ^ 2 + 2 * A2 + 1 := by
      have := sq_nonneg (A2 * |σ| + A1); linarith
    have hW0 : 0 ≤ D / (1 + τ σ ^ 2) ^ 2 := by positivity
    nlinarith
  have nI : ∀ r : ℝ, ‖Complex.I * (r : ℂ)‖ = |r| := fun r => by simp
  have nR : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => by simp
  have k1 : ∀ σ, ‖X1 σ‖ ≤ K * (2 * D / m ^ 2) * (1 + σ ^ 2)⁻¹ := fun σ => by
    refine final _ σ ?_
    set W := D / (1 + τ σ ^ 2) ^ 2 with hWdef
    have hW0 : 0 ≤ W := by positivity
    have hb0 : 0 ≤ A2 * |σ| := by positivity
    rw [hX1]
    simp only [norm_mul, ne, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, nI, norm_mul, nR]
    have t1 := mul_le_mul (bθ σ) (g0 (τ σ)) (norm_nonneg _) hb0
    have t2 := mul_le_mul (u1 (h * σ)) (g1 (τ σ)) (norm_nonneg _) hA1
    calc _ ≤ A2 * |σ| * W + A1 * W := add_le_add t1 t2
      _ = W * (A2 * |σ| + A1) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hW0
        have hx : 0 ≤ A2 * |σ| + A1 := by linarith
        generalize A2 * |σ| + A1 = x at hx ⊢
        nlinarith [sq_nonneg (x - 1)]
  have k2 : ∀ σ, ‖X2 σ‖ ≤ K * (2 * D / m ^ 2) * (1 + σ ^ 2)⁻¹ := fun σ => by
    refine final _ σ ?_
    set W := D / (1 + τ σ ^ 2) ^ 2 with hWdef
    have hW0 : 0 ≤ W := by positivity
    have hb0 : 0 ≤ A2 * |σ| := by positivity
    have hψh : |ψ2 (h * σ) * h| ≤ A2 := by
      rw [abs_mul, abs_of_pos hh]
      calc |ψ2 (h * σ)| * h ≤ A2 * 1 := by gcongr; exact u2 _
        _ = A2 := mul_one _
    rw [hX2]
    simp only [norm_mul (e σ), ne, one_mul]
    have t1 := mul_le_mul (bθ σ) (g0 (τ σ)) (norm_nonneg _) hb0
    have t2 := mul_le_mul (u1 (h * σ)) (g1 (τ σ)) (norm_nonneg _) hA1
    have t3 := mul_le_mul (u2 (h * σ)) (g0 (τ σ)) (norm_nonneg _) hA2
    have t4 := mul_le_mul hψh (g1 (τ σ)) (norm_nonneg _) hA2
    have t5 := mul_le_mul (u1 (h * σ)) (g2 (τ σ)) (norm_nonneg _) hA1
    have s1 : ‖(Complex.I * (((ψ1 (h * σ) - p) / h : ℝ) : ℂ)) * F (τ σ) +
        (ψ1 (h * σ) : ℂ) * F1 (τ σ)‖ ≤ A2 * |σ| * W + A1 * W := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, nI, norm_mul, nR]
      exact add_le_add t1 t2
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ A2 * |σ| * (A2 * |σ| * W + A1 * W) +
          (A2 * W + A2 * |σ| * (A1 * W) + (A2 * W + A1 * (A1 * W))) := by
          refine add_le_add ?_ ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            ((norm_add_le _ _).trans (add_le_add ?_ ?_))))
          · rw [norm_mul, nI]
            exact mul_le_mul (bθ σ) s1 (norm_nonneg _) hb0
          · rw [norm_mul, nI]; exact t3
          · rw [norm_mul, nI, norm_mul, nR]
            exact mul_le_mul (bθ σ) t2 (by positivity) hb0
          · rw [norm_mul, nR]; exact t4
          · rw [norm_mul, nR, norm_mul, nR]
            exact mul_le_mul (u1 _) t5 (by positivity) hA1
      _ = W * ((A2 * |σ| + A1) ^ 2 + 2 * A2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hW0
  refine ⟨?_, k0, hat_decay D1' D2' k0 k1 k2⟩
  exact continuous_iff_continuousAt.2 fun σ => (D1' σ).continuousAt

end

end TaylorSeriesCentre
