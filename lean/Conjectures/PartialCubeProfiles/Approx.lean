import Conjectures.PartialCubeProfiles.Dual

/-! # Approximation and equicontinuity

Functions of bounded gradient energy are limits of smooth compactly supported functions. Their translates
depend on the shift in a uniform way. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The volume of the unit ball. -/
noncomputable def vb (d : ℕ) : ℝ≥0∞ := volume (Metric.ball (0 : Eu d) 1)

lemma vol_ball (hd : 3 ≤ d) (x : Eu d) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball x R) ^ (1 / (d : ℝ)) = ENNReal.ofReal R * vb d ^ (1 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_one_div_cancel hd0.ne', Real.rpow_one]; rfl

/-- The growth constant belonging to a bound of the critical norm. -/
noncomputable def gN (d : ℕ) (S : ℝ≥0∞) : ℝ := ((S * vb d ^ (1 / (d : ℝ))) ^ 2).toReal

lemma ball_sq (hd : 3 ≤ d) {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) {S : ℝ≥0∞} (hS : S < ∞)
    (hh : eLpNorm h (ps d) volume ≤ S) (x : Eu d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => h x ^ 2) (Metric.ball x R) ∧ ∫ x in Metric.ball x R, h x ^ 2 ≤ gN d S * R ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hv : vb d ^ (1 / (d : ℝ)) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  have hf : (S * vb d ^ (1 / (d : ℝ))) ^ 2 < ∞ := ENNReal.pow_lt_top (ENNReal.mul_lt_top hS hv)
  have h1 : ∫⁻ x in Metric.ball x R, ENNReal.ofReal (h x ^ 2) ≤ ENNReal.ofReal (gN d S * R ^ 2) := by
    refine (set_sq_le hd hm _).trans ?_
    rw [vol_ball hd x hR, gN, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.ne,
      ENNReal.ofReal_pow hR.le, ← mul_pow, mul_assoc S, mul_comm (vb d ^ _)]
    gcongr
  have hi : IntegrableOn (fun x => h x ^ 2) (Metric.ball x R) := by
    refine ⟨(hm.pow 2).restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (by positivity))).1 h1

lemma grow_of_norm (hd : 3 ≤ d) {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) {S : ℝ≥0∞} (hS : S < ∞)
    (hh : eLpNorm h (ps d) volume ≤ S) : Grow volume (fun x => h x ^ 2) (gN d S) := by
  refine ⟨fun x => by positivity, fun R => ?_, fun R hR => (ball_sq hd hm hS hh 0 (by linarith)).2⟩
  exact (ball_sq hd hm hS hh 0 (R := max R 1) (by positivity)).1.mono_set (Metric.ball_subset_ball (le_max_left _ _))

lemma Hom.meas {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) : AEStronglyMeasurable h volume := H.1.aestronglyMeasurable

/-- The critical norm allowed by the energy. -/
noncomputable def nS (d : ℕ) (D : ℝ) : ℝ≥0∞ := sobC d * ENNReal.ofReal (√(2 * D))

lemma nS_lt (D : ℝ) : nS d D < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- The smoothed functions. -/
lemma Hom.mol (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) :
    (∀ n, Smooth (mol n volume h)) ∧ (∀ n, Integrable (gsq (mol n volume h))) ∧
    (∀ n, ∫ x, gsq (PartialCubeProfiles.mol n volume h) x ≤ D) ∧
    (∃ A, ∀ n, Grow volume (fun x => PartialCubeProfiles.mol n volume h x ^ 2) A) ∧
    ∀ᵐ x, Tendsto (fun n => PartialCubeProfiles.mol n volume h x) atTop (𝓝 (h x)) := by
  have hg := grow_of_norm hd H.meas H.1.eLpNorm_lt_top le_rfl
  have hl : LocallyIntegrable h := locInt_of_balls (hg.locInt H.meas)
  have hl2 : LocallyIntegrable fun x => h x ^ 2 := locInt_of_balls hg.int
  obtain ⟨G, hG, hw, hD⟩ := H.2
  have hGi : Integrable fun x => ‖G x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hGm : ∀ i, AEStronglyMeasurable (fun x => G x i) volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hGs : ∀ x, ‖G x‖ ^ 2 = ∑ i, G x i ^ 2 := fun x => by rw [EuclideanSpace.norm_sq_eq]; simp
  have hGi2 : ∀ i, Integrable fun x => G x i ^ 2 := fun i => hGi.mono' ((hGm i).pow 2) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hGs]
    exact Finset.single_le_sum (f := fun i => G x i ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have hGl : ∀ i, LocallyIntegrable fun x => G x i := fun i =>
    ((memLp_two_iff_integrable_sq (hGm i)).2 (hGi2 i)).locallyIntegrable one_le_two
  have hs : ∀ n, Smooth (PartialCubeProfiles.mol n volume h) := fun n => mol_smooth n hl
  have hle : ∀ n x, gsq (PartialCubeProfiles.mol n volume h) x ≤ ∑ i, PartialCubeProfiles.mol n volume (fun x => G x i ^ 2) x := by
    intro n x
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mol_pd n hl hw]; exact mol_sq n (hGl i) (hGi2 i).locallyIntegrable x
  have hsi : ∀ n, Integrable fun x => ∑ i, PartialCubeProfiles.mol n volume (fun x => G x i ^ 2) x := fun n =>
    integrable_finsetSum _ fun i _ => (mol_int n (hGi2 i)).1
  have hi : ∀ n, Integrable (gsq (PartialCubeProfiles.mol n volume h)) := fun n =>
    (hsi n).mono' (gsq_cont (hs n)).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gsq_nonneg _ _)]; exact hle n x)
  refine ⟨hs, hi, fun n => ?_, ⟨9 * gN d (eLpNorm h (ps d) volume), fun n => ?_⟩, mol_ae hl⟩
  · refine (integral_mono (hi n) (hsi n) (hle n)).trans (le_trans (le_of_eq ?_) hD)
    rw [integral_finsetSum _ fun i _ => (mol_int n (hGi2 i)).1]
    simp only [hGs]
    rw [integral_finsetSum _ fun i _ => hGi2 i]
    exact Finset.sum_congr rfl fun i _ => (mol_int n (hGi2 i)).2
  · have h1 := hg.mol n
    have h2 : ∀ x, PartialCubeProfiles.mol n volume h x ^ 2 ≤ PartialCubeProfiles.mol n volume (fun x => h x ^ 2) x :=
      fun x => mol_sq n hl hl2 x
    have h3 : ∀ R, IntegrableOn (fun x => PartialCubeProfiles.mol n volume h x ^ 2) (Metric.ball 0 R) := fun R =>
      (h1.int R).mono' ((hs n).pow 2).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h2 x)
    exact ⟨fun x => by positivity, h3, fun R hR => (integral_mono (h3 R) (h1.int R) h2).trans (h1.le R hR)⟩

/-- The Sobolev bound. -/
lemma Hom.norm_le (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) : eLpNorm h (ps d) volume ≤ nS d D := by
  obtain ⟨h1, h2, h3, ⟨A, h4⟩, h5⟩ := H.mol hd
  exact (closure_smooth hd h1 h4 h2 h3 tendsto_const_nhds h5).2.1

/-- The growth constant belonging to an energy bound. -/
noncomputable def gA (d : ℕ) (D : ℝ) : ℝ := gN d (nS d D)

lemma gA_nonneg (D : ℝ) : 0 ≤ gA d D := ENNReal.toReal_nonneg

lemma Hom.ball (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) (x : Eu d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => h x ^ 2) (Metric.ball x R) ∧ ∫ x in Metric.ball x R, h x ^ 2 ≤ gA d D * R ^ 2 :=
  ball_sq hd H.meas (nS_lt D) (H.norm_le hd) x hR

lemma Hom.grow (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) : Grow volume (fun x => h x ^ 2) (gA d D) :=
  grow_of_norm hd H.meas (nS_lt D) (H.norm_le hd)

/-- The translation estimate for smooth functions. -/
lemma trans_smooth {u : Eu d → ℝ} (h : Smooth u) (hi : Integrable (gsq u)) (v : Eu d) :
    ∫⁻ x, ENNReal.ofReal ((u (x + v) - u x) ^ 2) ≤ ENNReal.ofReal (‖v‖ ^ 2 * ∫ x, gsq u x) := by
  have h1 : ∀ x, ENNReal.ofReal ((u (x + v) - u x) ^ 2) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖v‖ ^ 2 * gsq u (x + t • v)) := fun x => by
    let g : ℝ → ℝ := fun t => fderiv ℝ u (x + t • v) v
    have hd : ∀ t, HasDerivAt (fun t : ℝ => u (x + t • v)) (g t) t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact (h.diff (x + t • v)).hasFDerivAt.comp_hasDerivAt t h2
    have hgc : Continuous g := by
      have := (h.continuous_fderiv (by simp) : Continuous (fderiv ℝ u))
      fun_prop
    have e : u (x + v) - u x = ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hgc.intervalIntegrable _ _)]; simp
    have hj : (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
      set c := ∫ t in (0 : ℝ)..1, g t with hc
      have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - c) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
      have e2 : ∀ t, (g t - c) ^ 2 = g t ^ 2 - 2 * c * g t + c ^ 2 := fun t => by ring
      have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := (hgc.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => 2 * c * g t) volume 0 1 := (continuous_const.mul hgc).intervalIntegrable _ _
      simp only [e2] at h0
      rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, ← hc] at h0
      simp at h0; linarith
    have hb : ∀ t, g t ^ 2 ≤ ‖v‖ ^ 2 * gsq u (x + t • v) := fun t => by
      have h3 : |g t| ≤ ‖grad u (x + t • v)‖ * ‖v‖ := by
        simp only [g]; rw [fderiv_eq_inner]; exact abs_real_inner_le_norm _ _
      rw [← norm_grad_sq, ← sq_abs, ← mul_pow, mul_comm ‖v‖]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hqc : Continuous fun t : ℝ => ‖v‖ ^ 2 * gsq u (x + t • v) := by have := gsq_cont h; fun_prop
    rw [e]
    have h4 : (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, ‖v‖ ^ 2 * gsq u (x + t • v) := by
      refine hj.trans ((intervalIntegral.integral_mono_on zero_le_one ((hgc.pow 2).intervalIntegrable _ _)
        (hqc.intervalIntegrable _ _) fun t _ => hb t).trans (le_of_eq ?_))
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hqc.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun t => mul_nonneg (by positivity) (gsq_nonneg _ _))
  have hmeas : Measurable fun p : Eu d × ℝ => ENNReal.ofReal (‖v‖ ^ 2 * gsq u (p.1 + p.2 • v)) := by
    have := gsq_cont h
    exact (by fun_prop : Continuous fun p : Eu d × ℝ => ‖v‖ ^ 2 * gsq u (p.1 + p.2 • v)).measurable.ennreal_ofReal
  calc _ ≤ ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖v‖ ^ 2 * gsq u (x + t • v)) := lintegral_mono h1
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (‖v‖ ^ 2 * gsq u (x + t • v)) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖v‖ ^ 2 * ∫ x, gsq u x) := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_add_right_eq_self (fun x => ENNReal.ofReal (‖v‖ ^ 2 * gsq u x)) (t • v),
          ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
            (ae_of_all _ fun t => mul_nonneg (by positivity) (gsq_nonneg _ _)), integral_const_mul]
    _ = _ := by rw [setLIntegral_const]; simp

/-- The translation estimate. -/
lemma Hom.trans (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) (v : Eu d) :
    ∫⁻ x, ENNReal.ofReal ((h (x + v) - h x) ^ 2) ≤ ENNReal.ofReal (‖v‖ ^ 2 * D) := by
  obtain ⟨h1, h2, h3, _, h5⟩ := H.mol hd
  have h6 : ∀ᵐ x, Tendsto (fun n => PartialCubeProfiles.mol n volume h (x + v)) atTop (𝓝 (h (x + v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h5
  have h7 : ∫⁻ x, ENNReal.ofReal ((h (x + v) - h x) ^ 2) = ∫⁻ x, liminf (fun n => ENNReal.ofReal
      ((PartialCubeProfiles.mol n volume h (x + v) - PartialCubeProfiles.mol n volume h x) ^ 2)) atTop := by
    refine lintegral_congr_ae ?_
    filter_upwards [h5, h6] with x a b
    exact ((ENNReal.continuous_ofReal.tendsto _).comp ((b.sub a).pow 2)).liminf_eq.symm
  rw [h7]
  refine (lintegral_liminf_le fun n => ?_).trans ?_
  · have := (h1 n).continuous
    exact (by fun_prop : Continuous fun x => (PartialCubeProfiles.mol n volume h (x + v) -
      PartialCubeProfiles.mol n volume h x) ^ 2).measurable.ennreal_ofReal
  · refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ((trans_smooth (h1 n) (h2 n) v).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (h3 n) (by positivity)

end PartialCubeProfiles
