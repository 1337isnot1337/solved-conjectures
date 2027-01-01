import Conjectures.ConstantinescuSewing.Tiling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The half-strip

`z ↦ cosh (π z)` maps the half-strip `Hs = {0 < Re z, 0 < Im z < 1}` conformally onto the upper
half-plane. We compose it with an affine map and with the conformal map of the upper half-plane
onto the cut strip, and describe the boundary values of the result.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- The half-strip `{z : 0 < Re z, 0 < Im z < 1}`. -/
def Hs : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.im < 1}

/-- The closed half-strip. -/
def Hc : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ 1}

lemma isOpen_Hs : IsOpen Hs :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

lemma isClosed_Hc : IsClosed Hc :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const))

lemma Hs_sub : Hs ⊆ Hc := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma Hc_sub_closure : Hc ⊆ closure Hs := by
  intro z hz
  have h1 : Tendsto (fun s : ℝ => z + s * (⟨1, 1 / 2 - z.im⟩ : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z + s * (⟨1, 1 / 2 - z.im⟩ : ℂ) := by fun_prop
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  obtain ⟨a1, a2, a3⟩ := hz
  have e1 : (z + s * (⟨1, 1 / 2 - z.im⟩ : ℂ)).re = z.re + s := by simp
  have e2 : (z + s * (⟨1, 1 / 2 - z.im⟩ : ℂ)).im = z.im * (1 - s) + s / 2 := by
    simp; ring
  refine ⟨by rw [e1]; linarith [hs.1], ?_, ?_⟩
  · rw [e2]; nlinarith [hs.1, hs.2]
  · rw [e2]; nlinarith [hs.1, hs.2]

/-- The conformal map of the half-strip onto the upper half-plane. -/
noncomputable def ch (z : ℂ) : ℂ := cosh (π * z)

lemma ch_re (z : ℂ) : (ch z).re = Real.cosh (π * z.re) * Real.cos (π * z.im) := by
  have : (π : ℂ) * z = ((π * z.re : ℝ) : ℂ) + ((π * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [ch, this, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
    ← ofReal_sin]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

lemma ch_im (z : ℂ) : (ch z).im = Real.sinh (π * z.re) * Real.sin (π * z.im) := by
  have : (π : ℂ) * z = ((π * z.re : ℝ) : ℂ) + ((π * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [ch, this, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
    ← ofReal_sin]
  simp only [add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

lemma ch_cont : Continuous ch := by unfold ch; fun_prop
lemma ch_diff : Differentiable ℂ ch :=
  (differentiable_id.const_mul _).ccosh

lemma ch_mem {z : ℂ} (hz : z ∈ Hs) : ch z ∈ upper := by
  rw [mem_upper, ch_im]
  exact mul_pos (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hz.1))
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.2.1) (by nlinarith [Real.pi_pos, hz.2.2]))

lemma ch_im_zero {z : ℂ} (hz : z ∈ Hc) (h : z ∉ Hs) : (ch z).im = 0 := by
  rw [ch_im]
  rcases hz.1.eq_or_lt with h1 | h1
  · simp [← h1]
  rcases hz.2.1.eq_or_lt with h2 | h2
  · simp [← h2]
  rcases hz.2.2.eq_or_lt with h3 | h3
  · simp [h3]
  · exact absurd ⟨h1, h2, h3⟩ h

lemma ch_lower {z : ℂ} (h : z.im = 0) : (ch z).re = Real.cosh (π * z.re) := by simp [ch_re, h]
lemma ch_upper {z : ℂ} (h : z.im = 1) : (ch z).re = -Real.cosh (π * z.re) := by simp [ch_re, h]

lemma ch_left {z : ℂ} (h : z.re = 0) : (ch z).re ∈ Icc (-1) 1 := by
  rw [ch_re, h]; simpa using ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

lemma ch_inj {z z' : ℂ} (hz : z ∈ Hs) (hz' : z' ∈ Hs) (h : ch z = ch z') : z = z' := by
  have e : ∀ w : ℂ, ch w = cos (π * w * I) := fun w => by rw [ch, cos_mul_I]
  rw [e, e, cos_eq_cos_iff] at h
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨k, h | h⟩ := h
  · have h1 : z' = z - 2 * k * I := by
      have : (π * I) * (z' - (z - 2 * k * I)) = 0 := by
        linear_combination h + 2 * π * k * I_mul_I
      rcases mul_eq_zero.1 this with h2 | h2
      · simp [hp] at h2
      · exact sub_eq_zero.1 h2
    have h2 : z'.im = z.im - 2 * k := by simpa using congrArg im h1
    have h3 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by linarith [hz.2.2, hz'.2.1]
      have a2 : (-1 : ℝ) < k := by linarith [hz.2.1, hz'.2.2]
      have a1 : k < 1 := by exact_mod_cast a1
      have a2 : -1 < k := by exact_mod_cast a2
      omega
    rw [h1, h3]; simp
  · have h1 : z' = -z - 2 * k * I := by
      have : (π * I) * (z' - (-z - 2 * k * I)) = 0 := by
        linear_combination h + 2 * π * k * I_mul_I
      rcases mul_eq_zero.1 this with h2 | h2
      · simp [hp] at h2
      · exact sub_eq_zero.1 h2
    have h2 : z'.re = -z.re := by simpa using congrArg re h1
    linarith [hz.1, hz'.1]

lemma ch_surj {w : ℂ} (hw : w ∈ upper) : ∃ z ∈ Hs, ch z = w := by
  obtain ⟨y, hy⟩ := cos_surjective w
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ∀ u : ℂ, 0 ≤ u.re → ch u = w → ∃ z ∈ Hs, ch z = w := by
    intro u hu h
    -- reduce the imaginary part modulo 2
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (two_pos (α := ℝ)) u.im (-1)
    set v : ℂ := u - 2 * n * I
    have hv : ch v = w := by
      rw [← h, ch, ch, show (π : ℂ) * v = π * u - n * (2 * π * I) by simp only [v]; ring]
      exact cosh_periodic.sub_int_mul_eq n
    have v1 : v.re = u.re := by simp [v]
    have v2 : v.im = u.im - n * 2 := by simp [v]; ring
    rw [zsmul_eq_mul, ← v2] at hn
    rw [mem_upper, ← hv, ch_im] at hw
    have h0 : 0 < v.re := by
      refine lt_of_le_of_ne (v1 ▸ hu) fun h0 => ?_
      rw [← h0] at hw; simp at hw
    have h1 : 0 < Real.sin (π * v.im) :=
      pos_of_mul_pos_right hw (Real.sinh_nonneg_iff.2 (by positivity))
    have h2 : 0 < v.im := by
      by_contra h2
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := π * v.im)
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (not_lt.1 h2))
        (by nlinarith [Real.pi_pos, hn.1])
      linarith
    exact ⟨v, ⟨h0, h2, by linarith [hn.2]⟩, hv⟩
  have e : ch (-I * y / π) = w := by
    rw [ch, mul_div_cancel₀ _ hp, ← hy, ← cosh_mul_I, ← cosh_neg]; congr 1; ring
  rcases le_total 0 (-I * y / π).re with h | h
  · exact key _ h e
  · refine key (-(-I * y / π)) (by rw [neg_re]; linarith) ?_
    rw [← e, ch, ch, mul_neg, cosh_neg]

lemma ch_norm (z : ℂ) : π * z.re - 1 ≤ 2 * ‖ch z‖ := by
  have h1 : ‖ch z‖ ^ 2 = Real.cosh (π * z.re) ^ 2 - Real.sin (π * z.im) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, ch_re, ch_im]
    have := Real.cosh_sq (π * z.re); have := Real.sin_sq_add_cos_sq (π * z.im)
    nlinarith
  have h2 : Real.sin (π * z.im) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h3 : π * z.re + 1 ≤ Real.exp (π * z.re) := Real.add_one_le_exp _
  have h4 : Real.exp (π * z.re) ≤ 2 * Real.cosh (π * z.re) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(π * z.re))]
  have h5 := norm_nonneg (ch z)
  have h6 := Real.one_le_cosh (π * z.re)
  nlinarith [sq_nonneg (‖ch z‖ + 1 - Real.cosh (π * z.re))]

lemma ch_tendsto : Tendsto ch (cocompact ℂ ⊓ 𝓟 Hs) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hs) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [h1.eventually_ge_atTop (2 * b + 2), mem_inf_of_right (mem_principal_self Hs)]
    with z hz hz'
  have h2 := norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hz'.1, abs_of_pos hz'.2.1] at h2
  have h3 := ch_norm z
  have h4 := hz'.2.2
  have h5 := Real.pi_gt_three
  have h6 := hz'.1
  nlinarith

end ConstantinescuSewing
