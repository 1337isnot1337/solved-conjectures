import Conjectures.PlanarShortWindows.Transform

/-! # Limits of the joint transform and of the crossing count -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The constant `c = 2 log 2`. -/
noncomputable def cc : ℝ := 2 * Real.log 2

lemma cc_pos : 0 < cc := by unfold cc; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith

lemma cc_eq : cc = π * dd := by unfold cc dd κ; field_simp

lemma loglogR : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp Real.tendsto_log_atTop

variable {ι : Type*} {l : Filter ι} {r G : ι → ℝ}

lemma eps_tendsto (hr : Tendsto r l atTop) : Tendsto (fun i => eps (r i)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop hr

/-- The setting: `r → ∞` and `log r = o(log G)`. -/
structure Wide (l : Filter ι) (r G : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < G i
  r_top : Tendsto r l atTop
  log_top : Tendsto (fun i => Real.log (G i)) l atTop
  small : Tendsto (fun i => Real.log (r i) / Real.log (G i)) l (𝓝 0)

namespace Wide

/-- The scale `H = 2 log G`. -/
lemma H_top (h : Wide l r G) : Tendsto (fun i => 2 * Real.log (G i)) l atTop :=
  h.log_top.const_mul_atTop (by norm_num)

lemma D_ratio (h : Wide l r G) :
    Tendsto (fun i => (al (G i) - al (r i)) / (2 * Real.log (G i))) l (𝓝 (κ / 2)) := by
  have h1 : Tendsto (fun i => κ / 2 * (1 - Real.log (r i) / Real.log (G i))) l (𝓝 (κ / 2 * (1 - 0))) :=
    (tendsto_const_nhds.sub h.small).const_mul _
  rw [sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [h.log_top.eventually_gt_atTop 0] with i hi
  unfold al; field_simp; ring

lemma D_top (h : Wide l r G) : Tendsto (fun i => al (G i) - al (r i)) l atTop := by
  have := h.D_ratio.pos_mul_atTop (by have := κ_pos; positivity) h.H_top
  refine this.congr' ?_
  filter_upwards [h.log_top.eventually_gt_atTop 0] with i hi
  field_simp

lemma H_div_D (h : Wide l r G) :
    Tendsto (fun i => 2 * Real.log (G i) / (al (G i) - al (r i))) l (𝓝 (2 / κ)) := by
  have := h.D_ratio.inv₀ (by have := κ_pos; positivity)
  refine (this.congr fun i => by rw [inv_div]).trans (le_of_eq ?_)
  congr 1; field_simp

/-- The geometric side conditions hold eventually. -/
lemma ev (h : Wide l r G) : ∀ᶠ i in l, 4 ≤ r i ∧ 2 * r i + 1 ≤ G i ∧ 0 < al (G i) - al (r i) ∧
    2 * eps (r i) ≤ al (G i) - al (2 * r i) ∧ 2 * eps (r i) ≤ dd / 2 ∧ lamU (r i) (G i) < 1 ∧
    0 ≤ lamL (r i) (G i) := by
  have he : ∀ᶠ i in l, 2 * eps (r i) < dd / 2 := by
    have := (eps_tendsto h.r_top).const_mul 2
    rw [mul_zero] at this
    exact this.eventually_lt_const (by have := dd_pos; linarith)
  have hG : ∀ᶠ i in l, 2 * Real.log (r i) < Real.log (G i) := by
    filter_upwards [h.small.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      h.log_top.eventually_gt_atTop 0] with i h1 h2
    rw [div_lt_iff₀ h2] at h1; linarith
  filter_upwards [h.r_top.eventually_ge_atTop 4, he, hG, h.D_top.eventually_ge_atTop (2 * dd),
    h.pos] with i h1 h2 h3 h4 h5
  have hr0 : 0 < r i := by linarith
  have hd := dd_pos
  have h6 := al_two hr0
  have h7 : 0 < al (G i) - al (r i) := by linarith
  have h8 : 2 * r i + 1 ≤ G i := by
    have h9 : r i ^ 2 < G i := by
      rw [← Real.log_lt_log_iff (by positivity) h5, Real.log_pow]; push_cast; exact h3
    nlinarith
  refine ⟨h1, h8, h7, by linarith, h2.le, ?_, ?_⟩
  · rw [lamU, div_lt_one h7]; linarith
  · rw [lamL]; exact div_nonneg (by linarith) h7.le

lemma lamU_lim (h : Wide l r G) :
    Tendsto (fun i => 2 * Real.log (G i) * (1 - lamU (r i) (G i))) l (𝓝 cc) := by
  have h1 := h.H_div_D.mul ((eps_tendsto h.r_top).const_mul 2 |>.const_sub dd)
  refine (h1.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [h.ev] with i hi
    have h3 : al (G i) - al (r i) ≠ 0 := hi.2.2.1.ne'
    rw [lamU, al_two (by linarith [hi.1])]; field_simp; ring
  · rw [mul_zero, sub_zero, cc_eq]; unfold κ; congr 1; field_simp

lemma lamL_lim (h : Wide l r G) :
    Tendsto (fun i => 2 * Real.log (G i) * (1 - lamL (r i) (G i))) l (𝓝 cc) := by
  have h1 := h.H_div_D.mul ((eps_tendsto h.r_top).const_mul 2 |>.const_add dd)
  refine (h1.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [h.ev] with i hi
    have h3 : al (G i) - al (r i) ≠ 0 := hi.2.2.1.ne'
    rw [lamL, al_two (by linarith [hi.1])]; field_simp; ring
  · rw [mul_zero, add_zero, cc_eq]; unfold κ; congr 1; field_simp

lemma al_ratio (h : Wide l r G) : Tendsto (fun i => al (r i) / (2 * Real.log (G i))) l (𝓝 0) := by
  have h1 := (h.small.const_mul (κ / 2)).add (h.H_top.inv_tendsto_atTop.const_mul c₀)
  rw [mul_zero, mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.log_top.eventually_gt_atTop 0] with i hi
  simp only [Pi.inv_apply]; unfold al; field_simp

end Wide

lemma exp_expand {t : ℝ} (h : |t| ≤ 1) : ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ t ^ 2 := by
  have h1 : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * t) (by rw [h1]; exact h)
  rwa [h1, sq_abs] at this

/-- A remainder of second order is negligible. -/
lemma second_order {H θ : ι → ℝ} (hH : Tendsto H l atTop) (h : Tendsto (fun i => H i * θ i ^ 2) l (𝓝 0))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun i => (H i : ℂ) * (Complex.exp (Complex.I * (s * θ i : ℝ)) - 1 -
      Complex.I * (s * θ i : ℝ))) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hθ : ∀ᶠ i in l, |θ i| ≤ 1 := by
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hH.eventually_ge_atTop 1] with i h1 h2
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (θ i)]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h
  filter_upwards [hθ, hH.eventually_ge_atTop 0] with i h1 h2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
  refine mul_le_mul_of_nonneg_left ?_ h2
  have h3 : |s * θ i| = |θ i| := by rcases hs with rfl | rfl <;> simp
  refine (exp_expand (by rw [h3]; exact h1)).trans (le_of_eq ?_)
  rcases hs with rfl | rfl <;> ring

/-- **The limit of the joint characteristic function** of visits and crossings. -/
lemma char_lim (h : Wide l r G) {θ ψ : ι → ℝ} {u w : ℝ} (hw : 0 ≤ w)
    (h1 : Tendsto (fun i => 2 * Real.log (G i) * (θ i * dd + ψ i)) l (𝓝 (cc * u)))
    (h2 : Tendsto (fun i => 2 * Real.log (G i) * θ i * ψ i * al (r i)) l (𝓝 (-(cc * w))))
    (h3 : Tendsto (fun i => 2 * Real.log (G i) * θ i ^ 2) l (𝓝 0))
    (h4 : Tendsto (fun i => 2 * Real.log (G i) * ψ i ^ 2) l (𝓝 0))
    (h5 : Tendsto (fun i => θ i * al (r i)) l (𝓝 0)) (h6 : Tendsto (fun i => ψ i * al (r i)) l (𝓝 0))
    (h7 : Tendsto (fun i => 2 * Real.log (G i) * θ i * eps (r i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, Complex.exp (Complex.I * ((θ i * ell (tau (G i) ω) ω +
      ψ i * Cnt (r i) (G i) ω : ℝ) : ℂ)) ∂W) l (𝓝 (1 / (1 + w - Complex.I * u))) := by
  set H : ι → ℝ := fun i => 2 * Real.log (G i) with hH
  have hHt : Tendsto H l atTop := h.H_top
  let σ : ι → ℂ := fun i => Complex.exp (Complex.I * θ i)
  let z : ι → ℂ := fun i => Complex.exp (Complex.I * ψ i)
  let β : ι → ℂ := fun i => (σ i)⁻¹ - 1
  let lam : ι → ℝ := fun i => (al (G i) - al (2 * r i)) / (al (G i) - al (r i))
  let Q : ι → ℂ := fun i => 1 + β i * al (2 * r i) - z i * lam i * (1 + β i * al (r i))
  have hσ : ∀ i, ‖σ i‖ = 1 := fun i => by
    simp only [σ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hz : ∀ i, ‖z i‖ = 1 := fun i => by
    simp only [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  -- small quantities
  have hinvH : Tendsto (fun i => (H i)⁻¹) l (𝓝 0) := hHt.inv_tendsto_atTop
  have hz2 : ∀ θ : ι → ℝ, Tendsto (fun i => H i * θ i ^ 2) l (𝓝 0) → Tendsto θ l (𝓝 0) := by
    intro θ hθ
    have h8 : Tendsto (fun i => θ i ^ 2) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_ hθ
      filter_upwards [hHt.eventually_ge_atTop 1] with i hi
      nlinarith [sq_nonneg (θ i)]
    have := h8.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact tendsto_zero_iff_abs_tendsto_zero θ |>.2 this
  have hθ0 := hz2 θ h3
  have hψ0 := hz2 ψ h4
  have ofR : ∀ {f : ι → ℝ} {a : ℝ}, Tendsto f l (𝓝 a) → Tendsto (fun i => (f i : ℂ)) l (𝓝 (a : ℂ)) :=
    fun hf => (Complex.continuous_ofReal.tendsto _).comp hf
  have hz1 : Tendsto z l (𝓝 1) := by
    have : Tendsto (fun i => Complex.exp (Complex.I * (ψ i : ℂ))) l (𝓝 (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp ((ofR hψ0).const_mul _)
    simpa using this
  have hρ1 := second_order hHt h3 (-1) (Or.inr rfl)
  have hρ2 := second_order hHt h4 1 (Or.inl rfl)
  let ρ1 : ι → ℂ := fun i => Complex.exp (Complex.I * (-1 * θ i : ℝ)) - 1 - Complex.I * (-1 * θ i : ℝ)
  let ρ2 : ι → ℂ := fun i => Complex.exp (Complex.I * (1 * ψ i : ℝ)) - 1 - Complex.I * (1 * ψ i : ℝ)
  have hρ1' : Tendsto (fun i => (H i : ℂ) * ρ1 i) l (𝓝 0) := hρ1
  have hρ2' : Tendsto (fun i => (H i : ℂ) * ρ2 i) l (𝓝 0) := hρ2
  have hβ : ∀ i, β i = -Complex.I * θ i + ρ1 i := by
    intro i
    simp only [β, σ, ρ1, ← Complex.exp_neg]
    rw [show Complex.I * ((-1 * θ i : ℝ) : ℂ) = -(Complex.I * θ i) by push_cast; ring]; ring
  have hze : ∀ i, 1 - z i = -Complex.I * ψ i - ρ2 i := by
    intro i
    simp only [z, ρ2]
    rw [show Complex.I * ((1 * ψ i : ℝ) : ℂ) = Complex.I * ψ i by push_cast; ring]; ring
  have hαH := ofR h.al_ratio
  have hαρ1 : Tendsto (fun i => (al (r i) : ℂ) * ρ1 i) l (𝓝 0) := by
    have := hαH.mul hρ1'
    simp only [Complex.ofReal_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hHt.eventually_gt_atTop 0] with i hi
    have hL : (Real.log (G i) : ℂ) ≠ 0 := by
      have : Real.log (G i) ≠ 0 := by intro h0; simp only [hH, h0, mul_zero] at hi; exact lt_irrefl _ hi
      exact_mod_cast this
    simp only [hH]; push_cast; field_simp
  have hβα : Tendsto (fun i => β i * al (r i)) l (𝓝 0) := by
    have := ((ofR h5).const_mul (-Complex.I)).add hαρ1
    simp only [Complex.ofReal_zero, mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    rw [hβ]; push_cast; ring
  have hlam : Tendsto (fun i => (H i : ℂ) * (1 - lam i)) l (𝓝 cc) := by
    have h8 : Tendsto (fun i => H i * (1 - lam i)) l (𝓝 cc) := by
      have h9 := h.H_div_D.mul_const dd
      refine (h9.congr' ?_).trans (le_of_eq ?_)
      · filter_upwards [h.ev] with i hi
        have h3 : al (G i) - al (r i) ≠ 0 := hi.2.2.1.ne'
        simp only [lam, hH]
        rw [al_two (by linarith [hi.1])]; field_simp; ring
      · rw [cc_eq]; unfold κ; congr 1; field_simp
    exact (ofR h8).congr fun i => by push_cast; rfl
  have hQ : Tendsto (fun i => (H i : ℂ) * Q i) l (𝓝 (cc * (1 + w - Complex.I * u))) := by
    have t1 := (ofR h1).const_mul (-Complex.I)
    have t2 := hρ1'.const_mul (dd : ℂ)
    have t3 := hρ2'
    have t4 := hz1.mul hlam
    have t5 := hβα.mul t4
    have t6 := (ofR h2)
    have t7 := (ofR h5).const_mul (-Complex.I) |>.mul hρ2'
    have t9 : Tendsto (fun i => (H i : ℂ) * ρ1 i * (al (r i) * (1 - z i))) l (𝓝 (0 * 0)) := by
      refine hρ1'.mul ?_
      have a1 := (ofR h6).const_mul (-Complex.I)
      have a2 := hαH.mul hρ2'
      have a3 := a1.sub a2
      simp only [Complex.ofReal_zero, mul_zero, sub_zero] at a3
      refine a3.congr' ?_
      filter_upwards [hHt.eventually_gt_atTop 0] with i hi
      have hL : (Real.log (G i) : ℂ) ≠ 0 := by
        have : Real.log (G i) ≠ 0 := by intro h0; simp only [hH, h0, mul_zero] at hi; exact lt_irrefl _ hi
        exact_mod_cast this
      rw [hze]; simp only [hH]; push_cast; field_simp
    have t := ((((((t1.add t2).sub t3).add t4).add t5).sub t6).sub t7).add t9
    refine (t.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [h.ev] with i hi
      have h10 : al (2 * r i) = al (r i) + dd := al_two (by linarith [hi.1])
      have e1 : Q i = β i * dd + (1 - z i) + z i * (1 - lam i) + β i * al (r i) * (z i * (1 - lam i)) +
          β i * al (r i) * (1 - z i) := by
        simp only [Q]; rw [h10]; push_cast; ring
      have e2 : β i * al (r i) * (1 - z i) = ((θ i * ψ i * al (r i) : ℝ) : ℂ) * (-1) +
          Complex.I * (θ i * al (r i) : ℝ) * ρ2 i + ρ1 i * (al (r i) * (1 - z i)) := by
        rw [hβ i]
        have e3 := hze i
        push_cast
        linear_combination (-Complex.I * θ i * al (r i)) * e3 + (θ i * ψ i * al (r i) : ℂ) * Complex.I_sq
      have e4 : β i * dd + (1 - z i) = -Complex.I * ((θ i * dd + ψ i : ℝ) : ℂ) + dd * ρ1 i - ρ2 i := by
        rw [hβ i, hze i]; push_cast; ring
      rw [e1, e2, e4]; simp only [hH]; push_cast; ring
    · congr 1; push_cast; ring
  have hlim0 : (1 + w - Complex.I * u : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this; linarith
  have hccne : (cc : ℂ) ≠ 0 := by exact_mod_cast cc_pos.ne'
  have hQ0 : ∀ᶠ i in l, Q i ≠ 0 := by
    have := hQ.eventually_ne (mul_ne_zero hccne hlim0)
    filter_upwards [this] with i hi h0
    exact hi (by rw [h0, mul_zero])
  have hA : Tendsto (fun i => trA (r i) (G i) (σ i) (z i)) l (𝓝 (1 / (1 + w - Complex.I * u))) := by
    have := (hz1.mul hlam).div hQ (mul_ne_zero hccne hlim0)
    refine (this.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [hHt.eventually_gt_atTop 0] with i hi
      have h0 : (H i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      simp only [Pi.div_apply]
      rw [show z i * ((H i : ℂ) * (1 - lam i)) = H i * (z i * (1 - lam i)) by ring,
        mul_div_mul_left _ _ h0]
      rfl
    · congr 1; field_simp
  -- the error term
  let δ : ι → ℝ := fun i => (‖trA (r i) (G i) (σ i) (z i)‖ * ‖β i‖ +
      ‖trA (r i) (G i) (σ i) (z i) * (1 + β i * al (r i)) - 1‖ / (al (G i) - al (r i))) * eps (r i)
  have hU := h.lamU_lim
  have herr : Tendsto (fun i => δ i * (2 * (1 / (1 - lamU (r i) (G i))) + 2)) l (𝓝 0) := by
    have he := eps_tendsto h.r_top
    have b1 : Tendsto (fun i => H i * ‖β i‖ * eps (r i)) l (𝓝 0) := by
      have c1 := (h7.abs).add ((hρ1'.norm).mul he)
      simp only [abs_zero, norm_zero, mul_zero, add_zero] at c1
      refine squeeze_zero' ?_ ?_ c1
      · filter_upwards [hHt.eventually_ge_atTop 0, h.ev] with i hi h9
        exact mul_nonneg (mul_nonneg hi (norm_nonneg _)) (eps_nonneg (by linarith [h9.1]))
      · filter_upwards [hHt.eventually_ge_atTop 0, h.ev] with i hi h9
        have hei := eps_nonneg (r := r i) (by linarith [h9.1])
        have hi' : 0 ≤ 2 * Real.log (G i) := hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi, abs_mul, abs_mul,
          abs_of_nonneg hi', abs_of_nonneg hei, ← add_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hi) hei
        rw [hβ]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp
    have b2 : Tendsto (fun i => H i * δ i) l (𝓝 0) := by
      have c1 := (hA.norm.mul b1).add
        ((((hA.mul (hβα.const_add 1)).sub_const 1).norm.mul h.H_div_D).mul he)
      simp only [mul_zero, add_zero] at c1
      refine c1.congr fun i => ?_
      simp only [δ, hH]; ring
    have b3 := (b2.mul (hU.inv₀ cc_pos.ne')).const_mul 2
    have b4 := (b2.mul hinvH).const_mul 2
    have b5 := b3.add b4
    simp only [zero_mul, mul_zero, add_zero] at b5
    refine b5.congr' ?_
    filter_upwards [hHt.eventually_gt_atTop 0, h.ev] with i hi h9
    have h10 : 1 - lamU (r i) (G i) ≠ 0 := by linarith [h9.2.2.2.2.2.1]
    have h11 : H i ≠ 0 := hi.ne'
    have h12 : 2 * Real.log (G i) = H i := rfl
    rw [h12]; field_simp
  rw [← sub_zero (1 / (1 + w - Complex.I * u) : ℂ)]
  have hdiff : Tendsto (fun i => trA (r i) (G i) (σ i) (z i) -
      ∫ ω, σ i ^ ell (tau (G i) ω) ω * z i ^ Cnt (r i) (G i) ω ∂W) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ herr
    filter_upwards [h.ev, hQ0] with i hi h0
    exact transform (by linarith [hi.1]) hi.2.1
      (by linarith [hi.2.2.2.1, eps_nonneg (r := r i) (by linarith [hi.1])]) hi.2.2.2.2.2.1 (hσ i) (hz i) h0 le_rfl
  refine (hA.sub hdiff).congr fun i => ?_
  rw [sub_sub_cancel]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [σ, z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

end PlanarShortWindows
