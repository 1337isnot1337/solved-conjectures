import Conjectures.ErdosReddyRational.Asymptotic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The positive factor `A` of Section 6, and growth forced by zeros

`exists_positive_factor` constructs `A`, with its positivity, its growth bound and the limit of
`x ^ b * A x`. `norm_mul_two_pow_le` bounds the maximum modulus from below by the number of zeros;
it replaces Jensen's formula by the maximum principle applied after dividing out the zeros.
-/

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology

namespace ErdosReddyRational

/-- Zeros of an entire function force growth: `‖h 0‖ 2 ^ n ≤ max ‖h‖` on the circle of radius
`2 r` when `h` has `n` distinct zeros of modulus at most `r`. -/
lemma norm_mul_two_pow_le {r M : ℝ} (hr : 0 < r) (s : Finset ℂ) :
    ∀ h : ℂ → ℂ, Differentiable ℂ h → (∀ z ∈ s, h z = 0) → (∀ z ∈ s, z ≠ 0) →
      (∀ z ∈ s, ‖z‖ ≤ r) → (∀ z : ℂ, ‖z‖ = 2 * r → ‖h z‖ ≤ M) →
      ‖h 0‖ * 2 ^ s.card ≤ M := by
  -- the statement with a general bounded factor, proved by removing one zero at a time
  suffices H : ∀ (s : Finset ℂ) (h : ℂ → ℂ), Differentiable ℂ h → (∀ z ∈ s, h z = 0) →
      (∀ z ∈ s, z ≠ 0) → (∀ z ∈ s, ‖z‖ ≤ r) → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ‖h 0‖ * 2 ^ s.card ≤ ‖g 0‖ ∧ ∀ z : ℂ, ‖z‖ = 2 * r → ‖g z‖ = ‖h z‖ by
    intro h hh h0 hne hle hM
    obtain ⟨g, hg, hg0, hgs⟩ := H s h hh h0 hne hle
    refine hg0.trans ?_
    have h2r : (0 : ℝ) < 2 * r := by linarith
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl
      (fun z hz => ?_) (subset_closure (mem_ball_self h2r))
    rw [frontier_ball _ h2r.ne', mem_sphere_zero_iff_norm] at hz
    rw [hgs z hz]
    exact hM z hz
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h hh _ _ _
    exact ⟨h, hh, by simp, fun _ _ => rfl⟩
  | insert a s ha ih =>
    intro h hh h0 hne hle
    have haa : a ∈ insert a s := Finset.mem_insert_self _ _
    set g1 := dslope h a with hg1
    have hg1d : Differentiable ℂ g1 := by
      have h1 := (Complex.differentiableOn_dslope (s := univ) (c := a) univ_mem).2
        hh.differentiableOn
      exact differentiableOn_univ.1 h1
    have hfac : ∀ z, h z = (z - a) * g1 z := by
      intro z
      have h1 := sub_smul_dslope h a z
      rw [h0 a haa, sub_zero, smul_eq_mul] at h1
      exact h1.symm
    have hg10 : ∀ z ∈ s, g1 z = 0 := by
      intro z hz
      have h1 := hfac z
      rw [h0 z (Finset.mem_insert_of_mem hz)] at h1
      have h2 : z - a ≠ 0 := sub_ne_zero.2 fun h => ha (h ▸ hz)
      exact (mul_eq_zero.1 h1.symm).resolve_left h2
    obtain ⟨g, hg, hg0, hgs⟩ := ih g1 hg1d hg10
      (fun z hz => hne z (Finset.mem_insert_of_mem hz))
      (fun z hz => hle z (Finset.mem_insert_of_mem hz))
    set B : ℂ → ℂ := fun z => (((2 * r) ^ 2 : ℝ) - starRingEnd ℂ a * z) / ((2 * r : ℝ) : ℂ) with hB
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hBd : Differentiable ℂ B :=
      ((differentiable_const _).sub (differentiable_id.const_mul _)).div_const _
    refine ⟨fun z => B z * g z, hBd.mul hg, ?_, fun z hz => ?_⟩
    · have hB0 : B 0 = ((2 * r : ℝ) : ℂ) := by
        simp only [hB, mul_zero, sub_zero, ofReal_pow]
        rw [sq, mul_self_div_self]
      have ha0 : ‖a‖ ≤ r := hle a haa
      have h1 : ‖h 0‖ ≤ r * ‖g1 0‖ := by
        rw [hfac 0, zero_sub, norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_right ha0 (norm_nonneg _)
      rw [Finset.card_insert_of_notMem ha, norm_mul, hB0, Complex.norm_real,
        Real.norm_of_nonneg h2r.le, pow_succ]
      have h2 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ 2 ^ s.card * 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_left hg0 h2r.le
      nlinarith
    · have h1 : ‖B z‖ = ‖z - a‖ := by
        have e : (((2 * r) ^ 2 : ℝ) : ℂ) - starRingEnd ℂ a * z
            = z * starRingEnd ℂ (z - a) := by
          rw [map_sub, mul_sub, mul_conj, normSq_eq_norm_sq, hz]
          ring
        simp only [hB]
        rw [e, norm_div, norm_mul, Complex.norm_conj, hz, Complex.norm_real,
          Real.norm_of_nonneg h2r.le, mul_div_cancel_left₀ _ h2r.ne']
      rw [norm_mul, h1, hgs z hz, hfac z, norm_mul]

/-- The real function `sin x / x`. -/
noncomputable def sincR (x : ℝ) : ℝ := (S x).re

lemma S_ofReal (x : ℝ) : S x = (sincR x : ℂ) := by
  refine Complex.ext (by simp [sincR]) ?_
  rw [ofReal_im]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [S_zero]
  · rw [S_of_ne (ofReal_ne_zero.2 hx), ← ofReal_sin, ← ofReal_div, ofReal_im]

lemma exists_positive_factor {b : ℝ} (hb : 0 < b) (m : ℕ) (hm : b < m) :
    ∃ (A : ℂ → ℂ) (B0 : ℝ), Differentiable ℂ A ∧ (∀ x : ℝ, (A x).im = 0) ∧ A 0 = (b : ℂ)⁻¹ ∧
      (∀ z, ‖A z‖ ≤ Real.exp (2 * m * √‖z‖) / b) ∧
      (∀ x : ℝ, 0 ≤ x → 0 < (A x).re ∧ (A x).re ≤ b⁻¹) ∧ 0 < B0 ∧
      Tendsto (fun x : ℝ => x ^ b * (A x).re) atTop (𝓝 B0) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hm
    linarith
  obtain ⟨G, hG, hGS⟩ := exists_comp_sq (H := fun w => S w ^ (2 * m))
    (differentiable_S.pow _) fun w => by rw [S_neg]
  have hsq : ∀ z : ℂ, (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z := fun z => cpow_ofNat_inv_pow z 2
  have hGb : ∀ z : ℂ, ‖G z‖ ≤ Real.exp (2 * m * √‖z‖) := by
    intro z
    set w := z ^ ((2 : ℂ)⁻¹) with hw
    have hwn : ‖w‖ = √‖z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w), ← norm_pow, hw, hsq]
    have h1 := hGS w
    rw [hsq] at h1
    rw [h1, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_S_le_exp w).trans
      (Real.exp_le_exp.2 ((abs_im_le_norm w).trans hwn.le))) _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast; ring_nf
  set s : ℝ → ℝ := fun u => sincR (√u) ^ (2 * m) with hs
  have hGr : ∀ u : ℝ, 0 ≤ u → G u = (s u : ℂ) := by
    intro u hu
    have e : (u : ℂ) = ((√u : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hu]
    rw [e, hGS, S_ofReal]
    simp [hs]
  have hsc : Continuous s := by
    have h : Continuous sincR :=
      continuous_re.comp (differentiable_S.continuous.comp continuous_ofReal)
    exact (h.comp Real.continuous_sqrt).pow _
  have hs0 : ∀ u, 0 ≤ s u := fun u => by
    simp only [hs, pow_mul]; positivity
  have hs1 : ∀ u : ℝ, 0 ≤ u → s u ≤ 1 := by
    intro u hu
    have h := norm_S_le_exp ((√u : ℝ) : ℂ)
    rw [ofReal_im, abs_zero, Real.exp_zero, S_ofReal, Complex.norm_real] at h
    simp only [hs, pow_mul]
    refine pow_le_one₀ (sq_nonneg _) ?_
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_one₀ (norm_nonneg _) h
  set A : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, ((t ^ (b - 1) : ℝ) : ℂ) * G (t * z) with hA
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (b - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hwm : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => ((t ^ (b - 1) : ℝ) : ℂ) * G (t * z))
      (volume.restrict (uIoc 0 1)) := by
    intro z
    have h1 : Measurable fun t : ℝ => ((t ^ (b - 1) : ℝ) : ℂ) := by fun_prop
    exact (h1.mul (hG.continuous.comp
      (continuous_ofReal.mul continuous_const)).measurable).aestronglyMeasurable
  have hbound : ∀ z : ℂ, ∀ t ∈ uIoc (0 : ℝ) 1, ‖((t ^ (b - 1) : ℝ) : ℂ) * G (t * z)‖
      ≤ t ^ (b - 1) * Real.exp (2 * m * √‖z‖) := by
    intro z t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine mul_le_mul_of_nonneg_left ((hGb _).trans (Real.exp_le_exp.2 ?_))
      (Real.rpow_nonneg ht.1.le _)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hIi : ∀ z : ℂ, IntervalIntegrable (fun t : ℝ => ((t ^ (b - 1) : ℝ) : ℂ) * G (t * z))
      volume 0 1 := by
    intro z
    refine (hw.mul_const (Real.exp (2 * m * √‖z‖))).mono_fun' (hwm z) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht using hbound z t ht
  have hG' : Differentiable ℂ (deriv G) := fun z => (hG.analyticAt z).deriv.differentiableAt
  have hAd : Differentiable ℂ A := by
    intro z0
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (‖z0‖ + 1)).exists_bound_of_continuousOn
      hG'.continuous.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity)))
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := z0) (s := ball z0 1)
      (F := fun (z : ℂ) (t : ℝ) => ((t ^ (b - 1) : ℝ) : ℂ) * G (t * z))
      (F' := fun (z : ℂ) (t : ℝ) => ((t ^ (b - 1) : ℝ) : ℂ) * (deriv G (t * z) * t))
      (bound := fun t : ℝ => t ^ (b - 1) * M) (ball_mem_nhds _ one_pos)
      (Eventually.of_forall hwm) (hIi z0)
      (by
        have h1 : Measurable fun t : ℝ => ((t ^ (b - 1) : ℝ) : ℂ) := by fun_prop
        exact (h1.mul ((hG'.continuous.comp (continuous_ofReal.mul continuous_const)).mul
          continuous_ofReal).measurable).aestronglyMeasurable)
      (by
        refine ae_of_all _ fun t ht z hz => ?_
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.norm_of_nonneg ht.1.le]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
        refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ht.2) (hM _ ?_)
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
        rw [mem_ball, dist_eq_norm] at hz
        have := norm_le_norm_add_norm_sub' z z0
        linarith)
      (hw.mul_const M)
      (by
        refine ae_of_all _ fun t _ z _ => ?_
        exact ((hG _).hasDerivAt.comp z
          ((hasDerivAt_id z).const_mul (t : ℂ))).const_mul _ |>.congr_deriv
              (by simp only [id]; ring))
    exact h.2.differentiableAt
  have hAr : ∀ x : ℝ, 0 ≤ x → A x = ((∫ t in (0 : ℝ)..1, t ^ (b - 1) * s (t * x) : ℝ) : ℂ) := by
    intro x hx
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [← ofReal_mul]
    rw [hGr _ (mul_nonneg ht.1 hx), ← ofReal_mul]
  have hAim : ∀ x : ℝ, (A x).im = 0 := by
    intro x
    have hGc : ∀ y : ℝ, (G y).im = 0 := by
      intro y
      rcases le_total 0 y with hy | hy
      · rw [hGr y hy, ofReal_im]
      · have e : (y : ℂ) = (((√(-y) : ℝ) : ℂ) * I) ^ 2 := by
          rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (neg_nonneg.2 hy), I_sq]
          push_cast; ring
        rw [e, hGS]
        have h : S (((√(-y) : ℝ) : ℂ) * I) = (((S (((√(-y) : ℝ) : ℂ) * I)).re : ℝ) : ℂ) := by
          refine Complex.ext (by simp) ?_
          rw [ofReal_im]
          rcases eq_or_ne (√(-y)) 0 with h0 | h0
          · simp [h0, S_zero]
          · have h1 : ((√(-y) : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 h0) I_ne_zero
            rw [S_of_ne h1, Complex.sin_mul_I, mul_div_mul_right _ _ I_ne_zero, ← ofReal_sinh,
              ← ofReal_div, ofReal_im]
        rw [h, ← ofReal_pow, ofReal_im]
    have e : A x = ∫ t in (0 : ℝ)..1, ((t ^ (b - 1) * (G (t * x)).re : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h : G (t * x) = (((G (t * x)).re : ℝ) : ℂ) := by
        refine Complex.ext (by simp) ?_
        rw [ofReal_im, ← ofReal_mul]
        exact hGc _
      conv_lhs => rw [h]
      rw [← ofReal_mul]
    rw [e, intervalIntegral.integral_ofReal, ofReal_im]
  have hA0 : A 0 = (b : ℂ)⁻¹ := by
    have h := hAr 0 le_rfl
    rw [ofReal_zero] at h
    have h1 : ∀ t : ℝ, t ^ (b - 1) * s (t * 0) = t ^ (b - 1) := by
      intro t
      have : s 0 = 1 := by simp [hs, sincR, S_zero]
      rw [mul_zero, this, mul_one]
    simp only [h1] at h
    rw [h, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hb.ne', sub_zero, one_div, ofReal_inv]
  -- the integrand after the substitution `u = t x`
  set g : ℝ → ℝ := fun u => u ^ (b - 1) * s u with hg
  have hg0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u hu =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (hs0 u)
  have hgm : Measurable g := (measurable_id.pow_const _).mul hsc.measurable
  have hgi : IntegrableOn g (Ioi 0) := by
    have h1 : IntegrableOn g (Ioc 0 1) := by
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hw
      refine Integrable.mono' h2 hgm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (hg0 u hu.1)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (hs1 u hu.1.le)
    have h3 : IntegrableOn g (Ioi 1) := by
      refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := b - 1 - m) (by linarith) one_pos)
        hgm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
      rw [Real.norm_of_nonneg (hg0 u hu0)]
      have h4 : s u ≤ (u⁻¹) ^ m := by
        have h5 : sincR (√u) ^ 2 ≤ u⁻¹ := by
          have h6 : S ((√u : ℝ) : ℂ) = Complex.sin ((√u : ℝ) : ℂ) / ((√u : ℝ) : ℂ) :=
            S_of_ne (ofReal_ne_zero.2 (Real.sqrt_pos.2 hu0).ne')
          rw [S_ofReal, ← ofReal_sin, ← ofReal_div] at h6
          have h7 := ofReal_injective h6
          rw [h7, div_pow, Real.sq_sqrt hu0.le, ← one_div]
          refine div_le_div_of_nonneg_right ?_ hu0.le
          exact Real.sin_sq_le_one _
        simp only [hs, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) h5 m
      refine (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hu0.le _)).trans (le_of_eq ?_)
      rw [Real.rpow_sub hu0 (b - 1), Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h3
  set B0 := ∫ u in Ioi (0 : ℝ), g u with hB0
  have hgc : ContinuousOn g (Ioi 0) := fun u hu =>
    ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu))).mul
      hsc.continuousAt).continuousWithinAt
  -- a small interval on which `s` is positive
  have hsev : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) δ, 0 < s u := by
    have h0 : 0 < s 0 := by simp [hs, sincR, S_zero]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      (hsc.continuousAt.eventually (lt_mem_nhds h0))
    refine ⟨δ / 2, by positivity, fun u hu => h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2]
  obtain ⟨δ, hδ, hsp⟩ := hsev
  have hB00 : 0 < B0 := by
    have h1 : 0 < ∫ u in (0 : ℝ)..δ, g u := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun u hu => ?_) hδ
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2
          (hgi.mono_set Ioc_subset_Ioi_self)
      · exact mul_pos (Real.rpow_pos_of_pos hu.1 _) (hsp u ⟨hu.1.le, hu.2.le⟩)
    rw [intervalIntegral.integral_of_le hδ.le] at h1
    refine h1.trans_le (setIntegral_mono_set hgi ?_ Ioc_subset_Ioi_self.eventuallyLE)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hg0 u hu
  have hsub : ∀ x : ℝ, 0 < x → x ^ b * (A x).re = ∫ u in (0 : ℝ)..x, g u := by
    intro x hx
    rw [hAr x hx.le, ofReal_re]
    have h := intervalIntegral.integral_comp_mul_right g (a := 0) (b := 1) hx.ne'
    rw [zero_mul, one_mul, smul_eq_mul] at h
    have e : ∫ t in (0 : ℝ)..1, g (t * x)
        = x ^ (b - 1) * ∫ t in (0 : ℝ)..1, t ^ (b - 1) * s (t * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hg]
      rw [Real.mul_rpow ht.1 hx.le]; ring
    rw [e] at h
    have e2 : x ^ b = x ^ (b - 1) * x := by
      conv_rhs => rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    rw [e2, mul_right_comm, h]
    field_simp
  refine ⟨A, B0, hAd, hAim, hA0, fun z => ?_, fun x hx => ⟨?_, ?_⟩, hB00, ?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun t ht => hbound z t (by rwa [uIoc_of_le zero_le_one]))
      (hw.mul_const (Real.exp (2 * m * √‖z‖)))
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hb.ne', sub_zero]
    ring
  · rw [hAr x hx, ofReal_re]
    set δ' := min 1 (δ / (x + 1)) with hδ'
    have hδ'0 : 0 < δ' := lt_min one_pos (div_pos hδ (by linarith))
    have hcont : Continuous fun t => s (t * x) := hsc.comp (continuous_id.mul continuous_const)
    have hi : IntervalIntegrable (fun t => t ^ (b - 1) * s (t * x)) volume 0 1 :=
      hw.mul_continuousOn hcont.continuousOn
    have hsmall : 0 < ∫ t in (0 : ℝ)..δ', t ^ (b - 1) * s (t * x) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hδ'0
      · exact hi.mono_set (by
          rw [uIcc_of_le hδ'0.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc le_rfl (min_le_left _ _))
      · refine mul_pos (Real.rpow_pos_of_pos ht.1 _) (hsp _ ⟨mul_nonneg ht.1.le hx, ?_⟩)
        have h1 : t ≤ δ / (x + 1) := ht.2.le.trans (min_le_right _ _)
        rw [le_div_iff₀ (by linarith)] at h1
        have := ht.1
        nlinarith
    refine hsmall.trans_le (intervalIntegral.integral_mono_interval le_rfl hδ'0.le
      (min_le_left _ _) ?_ hi)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (hs0 _)
  · rw [hAr x hx, ofReal_re]
    have h1 : ∫ t in (0 : ℝ)..1, t ^ (b - 1) * s (t * x) ≤ ∫ t in (0 : ℝ)..1, t ^ (b - 1) := by
      refine intervalIntegral.integral_mono_on zero_le_one (hw.mul_continuousOn
        (hsc.comp (continuous_id.mul continuous_const)).continuousOn) hw fun t ht => ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) (hs1 _ (mul_nonneg ht.1 hx))
    refine h1.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hb.ne', sub_zero, one_div]
  · have h := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hgi tendsto_id
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hsub x hx).symm

end ErdosReddyRational
