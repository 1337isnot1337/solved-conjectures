import Conjectures.PlanarShortWindows.Counts

/-! # The joint limit law of the local time and the logarithmic ratio -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {b r : ι → ℝ}

lemma measurable_natFun {Ω : Type*} [MeasurableSpace Ω] {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => (N ω : ℝ) := (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp hN

/-- The joint law at the exit time. -/
lemma joint_exit [l.IsCountablyGenerated] (h : Win l n m) (hM : Mid l m b r)
    (he : Tendsto (fun i => √(Real.log (n i) / Real.log (m i)) * eps (r i)) l (𝓝 0)) :
    TendstoInDistribution (fun i (p : Steps × Steps) =>
      (π * ell (tau (sq (n i)) p.2) p.2 / Real.log (n i),
        (cc * Cnt (r i) (sq (n i)) p.2 - π * ell (tau (sq (n i)) p.2) p.2) / √(Real.log (n i) * Real.log (m i)))) l
      (fun q : ℝ × ℝ => (q.1, √(2 * q.1) * q.2)) (fun _ => W2) ((expMeasure 1).prod (gaussianReal 0 1)) := by
  have hf := h.far hM
  have hHi := h.H_top.inv_tendsto_atTop
  have hLi := h.L_top.inv_tendsto_atTop
  have hLH : Tendsto (fun i => √(Real.log (m i) / Real.log (n i))) l (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h.small
    rwa [Real.sqrt_zero] at h2
  have hpos : ∀ᶠ i in l, 0 < √(Real.log (n i)) ∧ 0 < √(Real.log (m i)) ∧
      Real.log (n i) = √(Real.log (n i)) ^ 2 ∧ Real.log (m i) = √(Real.log (m i)) ^ 2 := by
    filter_upwards [h.H_top.eventually_gt_atTop 0, h.L_top.eventually_gt_atTop 0] with i h1 h2
    exact ⟨Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, (Real.sq_sqrt h1.le).symm, (Real.sq_sqrt h2.le).symm⟩
  -- products of square roots
  have hsm : ∀ᶠ i in l, √(Real.log (n i) * Real.log (m i)) = √(Real.log (n i)) * √(Real.log (m i)) ∧
      √(Real.log (m i) / Real.log (n i)) = √(Real.log (m i)) / √(Real.log (n i)) ∧
      √(Real.log (n i) / Real.log (m i)) = √(Real.log (n i)) / √(Real.log (m i)) := by
    filter_upwards [h.H_top.eventually_gt_atTop 0, h.L_top.eventually_gt_atTop 0] with i h1 h2
    exact ⟨Real.sqrt_mul h1.le _, Real.sqrt_div h2.le _, Real.sqrt_div h1.le _⟩
  have hmE : ∀ i, Measurable fun p : Steps × Steps => (ell (tau (sq (n i)) p.2) p.2 : ℝ) := fun i =>
    (measurable_natFun (measurable_ell_tau _)).comp measurable_snd
  have hmC : ∀ i, Measurable fun p : Steps × Steps => (Cnt (r i) (sq (n i)) p.2 : ℝ) := fun i =>
    (measurable_natFun (measurable_Cnt _ _)).comp measurable_snd
  have hκ : κ = 2 / π := rfl
  refine levy_pair (fun i => ((hmE i).const_mul _).div_const _)
    (fun i => (((hmC i).const_mul _).sub ((hmE i).const_mul _)).div_const _)
    measurable_fst (by fun_prop) fun u v => ?_
  rw [mixed_transform]
  have hc := hf.char (θ := fun i => u * π / Real.log (n i) - v * π / √(Real.log (n i) * Real.log (m i)))
    (ψ := fun i => v * cc / √(Real.log (n i) * Real.log (m i))) (u := u) (w := v ^ 2) (sq_nonneg v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine hc.congr fun i => ?_
    rw [W2, integral_fun_snd (μ := W) (ν := W) (fun ω => Complex.exp (Complex.I * (u * (π * ell (tau (sq (n i)) ω) ω / Real.log (n i)) +
      v * ((cc * Cnt (r i) (sq (n i)) ω - π * ell (tau (sq (n i)) ω) ω) / √(Real.log (n i) * Real.log (m i))) : ℝ)))]
    rw [probReal_univ, one_smul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [sq]; congr 3; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, _⟩
    rw [h5, cc_eq]; rw [h3] ; field_simp; rw [Real.sqrt_sq h1.le]; ring
  · have h1 := ((hM.al_lim.mul hLH).const_mul (u * v * π * cc)).sub (hM.al_lim.const_mul (v ^ 2 * π * cc))
    rw [hκ, show u * v * π * cc * (2 / π / 2 * 0) - v ^ 2 * π * cc * (2 / π / 2) = -(cc * v ^ 2) by field_simp; ring] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, h6, _⟩
    rw [h5, h6]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h3, h4]; field_simp
  · have h1 := (((hHi.const_mul (u ^ 2)).sub ((hHi.mul hLH).const_mul 0)).add (hLi.const_mul (v ^ 2))).sub
      (((hHi.mul hLi).sqrt).const_mul (2 * u * v))
    simp only [mul_zero, sub_zero, add_zero, Real.sqrt_zero] at h1
    have h1 := h1.const_mul (π ^ 2)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, h6, _⟩
    have h7 : √((Real.log (n i))⁻¹ * (Real.log (m i))⁻¹) = (√(Real.log (n i)) * √(Real.log (m i)))⁻¹ := by
      rw [← mul_inv, Real.sqrt_inv, h5]
    simp only [Pi.inv_apply, h7, h5]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h3, h4]; field_simp; ring
  · have h1 := hLi.const_mul ((v * cc) ^ 2)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, h6, _⟩
    simp only [Pi.inv_apply, h5]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h3, h4]; field_simp
  · have h1 := (hf.al_small.const_mul (u * π)).sub ((hM.al_lim.mul hLH).const_mul (v * π))
    simp only [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, h6, _⟩
    rw [h5, h6]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h3, h4]; field_simp
  · have h1 := (hM.al_lim.mul hLH).const_mul (v * cc)
    simp only [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, h6, _⟩
    rw [h5, h6]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h4]; field_simp
  · have h1 := ((eps_tendsto hM.r_top).const_mul (u * π)).sub (he.const_mul (v * π))
    simp only [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hsm] with i ⟨h1, h2, h3, h4⟩ ⟨h5, _, h6⟩
    rw [h5, h6]
    generalize √(Real.log (n i)) = s at *
    generalize √(Real.log (m i)) = t at *
    rw [h3]; field_simp

/-- The second coordinate of Theorem 3, in the two-walk form. -/
noncomputable def fluct (n m : ℕ) (V : Finset Site) (ω : Steps) : ℝ :=
  √(Real.log m / Real.log n) * (lr V (unv V n ω) - π * ell n ω / Real.log m)

/-- **Theorem 3 in the two-walk form.** -/
lemma joint_time [l.IsCountablyGenerated] (h : Win l n m)
    (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0)) :
    TendstoInDistribution (fun i (p : Steps × Steps) =>
      (En (n i) p.2, fluct (n i) (m i) (rng (m i) p.1) p.2)) l
      (fun q : ℝ × ℝ => (q.1, √(2 * q.1) * q.2)) (fun _ => W2) ((expMeasure 1).prod (gaussianReal 0 1)) := by
  have hM := mid_big h hL
  set r : ι → ℝ := fun i => √(m i) * Real.exp (Real.log (m i) / √(Real.log (n i))) with hr
  have he : Tendsto (fun i => √(Real.log (n i) / Real.log (m i)) * eps (r i)) l (𝓝 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp hL).mul hM.eps_lim
    rw [Real.sqrt_zero, mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hM.r_top.eventually_ge_atTop 0] with i hi
      exact mul_nonneg (Real.sqrt_nonneg _) (eps_nonneg hi)
    · filter_upwards [hM.r_top.eventually_ge_atTop 0, h.L_top.eventually_ge_atTop 1, h.H_top.eventually_ge_atTop 0]
        with i hi h2 h3
      have h4 := eps_nonneg hi
      have h5 : √(Real.log (n i) / Real.log (m i)) ≤ √(Real.log (n i) / Real.log (m i) ^ 2) * Real.log (m i) ^ 2 := by
        rw [Real.sqrt_div h3, Real.sqrt_div h3, Real.sqrt_sq (by linarith)]
        have h6 : 1 ≤ √(Real.log (m i)) := Real.one_le_sqrt.2 h2
        calc _ ≤ √(Real.log (n i)) := div_le_self (Real.sqrt_nonneg _) h6
          _ ≤ √(Real.log (n i)) * Real.log (m i) := le_mul_of_one_le_right (Real.sqrt_nonneg _) h2
          _ = _ := by field_simp
      calc _ ≤ √(Real.log (n i) / Real.log (m i) ^ 2) * Real.log (m i) ^ 2 * eps (r i) :=
            mul_le_mul_of_nonneg_right h5 h4
        _ = _ := by simp only [Function.comp]; ring
  have hmeas : ∀ i, Measurable fun p : Steps × Steps => fluct (n i) (m i) (rng (m i) p.1) p.2 := fun i =>
    meas_joint_fun (m i) (f := fun V ω => fluct (n i) (m i) V ω) fun V => Dep.measurable (k := n i)
      fun ω ω' hω => by rw [fluct, fluct, dep_unv V _ ω ω' hω, dep_ell _ ω ω' hω]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (joint_exit h hM he) (tim_of_prob fun ε hε => ?_)
    fun i => (((measurable_En _).comp measurable_snd).prodMk (hmeas i)).aemeasurable
  have h1 := (lr_time h hL hε).add (h.far hM).same_lim
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h1
  filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0,
    h.small.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with i h2 h3 h4
  refine (PP_mono ?_).trans ((PP_union _ _).trans (add_le_add_right (PP_snd_le _) _))
  intro p hp
  by_cases hs : Same (r i) (sq (n i)) (n i) p.2
  · left
    have hp' : ε ≤ ‖(En (n i) p.2, fluct (n i) (m i) (rng (m i) p.1) p.2) -
      (π * ell (tau (sq (n i)) p.2) p.2 / Real.log (n i),
        (cc * Cnt (r i) (sq (n i)) p.2 - π * ell (tau (sq (n i)) p.2) p.2) / √(Real.log (n i) * Real.log (m i)))‖ := hp
    rw [← hs.1] at hp'
    have e1 : √(Real.log (n i) * Real.log (m i)) = Real.log (m i) / √(Real.log (m i) / Real.log (n i)) := by
      rw [Real.sqrt_mul h3.le, Real.sqrt_div h2.le]
      have h5 := Real.sq_sqrt h2.le
      have h6 := Real.sqrt_pos.2 h2
      have h7 := Real.sqrt_pos.2 h3
      field_simp; linarith
    have hq : 0 < √(Real.log (m i) / Real.log (n i)) := Real.sqrt_pos.2 (by positivity)
    have e2 : fluct (n i) (m i) (rng (m i) p.1) p.2 - (cc * Cnt (r i) (sq (n i)) p.2 - π * ell (n i) p.2) /
        √(Real.log (n i) * Real.log (m i)) = √(Real.log (m i) / Real.log (n i)) *
        (lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) - cc * Cnt (r i) (sq (n i)) p.2 / Real.log (m i)) := by
      rw [fluct, e1]; field_simp; ring
    rw [Prod.mk_sub_mk, e2, En, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq] at hp'
    exact hp'.trans (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 h4))
  · exact Or.inr hs

end PlanarShortWindows
