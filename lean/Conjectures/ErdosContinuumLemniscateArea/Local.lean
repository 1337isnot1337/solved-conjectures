import Conjectures.ErdosContinuumLemniscateArea.GradientBound
import Conjectures.ErdosContinuumLemniscateArea.TestFunction
import Conjectures.ErdosContinuumLemniscateArea.Means

/-!
# The local estimate

Let `B` be a disc of radius `d` contained in `{|Q| < 1}` and touching the boundary of that set, with
centre at a point where `|p| ≥ 1`. We bound the integral of the negative part of the logarithmic
potential of `Q` against the smoothed equilibrium density of `p` over `B` by a product of two
averages of gradients.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The normalized logarithm of a product with real leading constant `c`. -/
def logp {n : ℕ} (c : ℝ) (y : Fin n → ℂ) (z : ℂ) : ℝ := 1 / n * Real.log ‖prodFun c y z‖

/-- The size of the gradient of `k log |q|` on `{|q| > 1}`. -/
def lgrad (k : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℝ :=
  {z | 1 < ‖q z‖}.indicator (fun z => ‖(k : ℂ) * deriv q z / q z‖) z

variable {k ε : ℝ} {q : ℂ → ℂ}

lemma lgrad_nonneg (z : ℂ) : 0 ≤ lgrad k q z := indicator_nonneg (fun _ _ => norm_nonneg _) z

lemma measurable_lgrad (hq : Differentiable ℂ q) : Measurable (lgrad k q) :=
  Measurable.indicator (((measurable_deriv q).const_mul _).div hq.continuous.measurable).norm
    (measurableSet_lt measurable_const hq.continuous.measurable.norm)

lemma two_dpot_le (hε : 0 < ε) (z : ℂ) : 2 * ‖dpot k ε q z‖ ≤ lgrad k q z := by
  by_cases hz : 1 < ‖q z‖
  · have h0 : q z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [lgrad, indicator_of_mem (show z ∈ {z | 1 < ‖q z‖} from hz), dpot_eq h0, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (ramp_nonneg _ _)]
    have e : ‖(k : ℂ) * deriv q z / (2 * q z)‖ = ‖(k : ℂ) * deriv q z / q z‖ / 2 := by
      rw [mul_comm (2 : ℂ), ← div_div, norm_div _ (2 : ℂ)]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right (ramp_le_one ε (‖q z‖ ^ 2))
      (norm_nonneg ((k : ℂ) * deriv q z / q z))
    linarith
  · rw [dpot_eq_zero hε (not_lt.1 hz), norm_zero, mul_zero]
    exact lgrad_nonneg z

lemma integrableOn_lgrad (hq : Differentiable ℂ q) (a : ℂ) (ρ : ℝ) :
    IntegrableOn (lgrad k q) (ball a ρ) := by
  have hc : Continuous fun z => ‖(k : ℂ) * deriv q z‖ :=
    (continuous_const.mul (hq.contDiff.continuous_deriv (n := 1) le_rfl)).norm
  refine Integrable.mono' ((hc.continuousOn.integrableOn_compact
    (isCompact_closedBall a ρ)).mono_set ball_subset_closedBall)
    (measurable_lgrad hq).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (lgrad_nonneg z)]
  by_cases hz : 1 < ‖q z‖
  · rw [lgrad, indicator_of_mem (show z ∈ {z | 1 < ‖q z‖} from hz), norm_div]
    exact div_le_self (norm_nonneg _) hz.le
  · rw [lgrad, indicator_of_notMem (show z ∉ {z | 1 < ‖q z‖} from hz)]
    exact norm_nonneg _

lemma integrableOn_ball {f : ℂ → ℝ} (hf : Continuous f) (a : ℂ) (ρ : ℝ) :
    IntegrableOn f (ball a ρ) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall a ρ)).mono_set ball_subset_closedBall

lemma le_of_lintegral_le {f g : ℂ → ℝ} {S : Set ℂ} {C : ℝ} (hf : IntegrableOn f S)
    (hg : IntegrableOn g S) (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) (hC : 0 ≤ C)
    (h : ∫⁻ z in S, ENNReal.ofReal (f z) ≤
      ENNReal.ofReal C * ∫⁻ z in S, ENNReal.ofReal (g z)) :
    ∫ z in S, f z ≤ C * ∫ z in S, g z := by
  have h0 : 0 ≤ ∫ z in S, g z := integral_nonneg hg0
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0),
    ← ENNReal.ofReal_mul hC] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC h0)).1 h

/-! ### Discs about points with a repeated level -/

variable {F : ℂ → ℝ} {dF : ℂ → ℂ} {w : ℂ → ℝ}

lemma osc_le (h : SmoothPot F dF w) {b : ℂ} {ρ c : ℝ} (hρ : 0 < ρ)
    (hq : ∀ t ∈ Ioo 0 ρ, ∃ q ∈ sphere b t, F q = c) :
    ∫ z in ball b ρ, |F z - c| ≤ 2 * Real.pi * ρ * ∫ z in ball b ρ, 2 * ‖dF z‖ := by
  have hc1 : Continuous fun z => |F z - c| := (h.smooth.continuous.sub continuous_const).abs
  have hc2 : Continuous fun z => 2 * ‖dF z‖ := continuous_const.mul h.smooth'.continuous.norm
  refine le_of_lintegral_le (integrableOn_ball hc1 b ρ) (integrableOn_ball hc2 b ρ)
    (fun _ => abs_nonneg _) (fun _ => by positivity) (by positivity)
    (poincare_circle hc1.measurable.ennreal_ofReal hc2.measurable.ennreal_ofReal ?_)
  intro t ht θ hθ
  obtain ⟨q, hq, hqc⟩ := hq t ht
  have hqe : circleMap b t (Complex.arg (q - b)) = q := by
    have h1 : ‖q - b‖ = t := by rw [← dist_eq_norm]; exact mem_sphere.1 hq
    rw [circleMap, ← h1, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have h2 := abs_sub_le_integral h.wirt h.smooth'.continuous (γ := circleMap b t)
    (γ' := fun θ => circleMap 0 t θ * Complex.I) (hasDerivAt_circleMap b t)
    ((continuous_circleMap 0 t).mul continuous_const) (k := t)
    (fun s => by simp [abs_of_pos ht.1]) (s := Complex.arg (q - b)) (t := θ)
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩ ⟨hθ.1.le, hθ.2.le⟩
  rwa [hqe, hqc] at h2

/-! ### Discs of the logarithmic potential -/

variable {n : ℕ} {c : ℝ} {y : Fin n → ℂ}

lemma logp_eq (hc : 0 < c) {z : ℂ} (hz : ∀ j, z ≠ y j) :
    logp c y z = 1 / n * (Real.log c + ∑ j, Real.log ‖z - y j‖) := by
  rw [logp, log_prodFun (by exact_mod_cast hc.ne') hz, Complex.norm_real, Real.norm_of_nonneg hc.le]

lemma ae_ne (y : Fin n → ℂ) : ∀ᵐ z : ℂ, ∀ j, z ≠ y j := by
  rw [ae_all_iff]; exact fun j => compl_mem_ae_iff.2 (measure_singleton _)

lemma logp_ae (hc : 0 < c) :
    logp c y =ᵐ[volume] fun z => 1 / n * (Real.log c + ∑ j, Real.log ‖z - y j‖) := by
  filter_upwards [ae_ne y] with z hz using logp_eq hc hz

lemma integrableOn_logp (hc : 0 < c) (a : ℂ) (ρ : ℝ) : IntegrableOn (logp c y) (ball a ρ) := by
  have h1 : IntegrableOn (fun z => 1 / n * (Real.log c + ∑ j, Real.log ‖z - y j‖)) (ball a ρ) :=
    Integrable.const_mul (Integrable.add (integrableOn_ball continuous_const a ρ)
      (integrable_finsetSum _ fun j _ => integrableOn_log (y j) a ρ)) _
  exact h1.congr (ae_restrict_of_ae (logp_ae hc).symm)

lemma integral_logp (hc : 0 < c) (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z in ball a ρ, logp c y z =
      1 / n * (Real.pi * ρ ^ 2 * Real.log c + ∑ j, ∫ z in ball a ρ, Real.log ‖z - y j‖) := by
  rw [integral_congr_ae (ae_restrict_of_ae (logp_ae hc)), integral_const_mul,
    integral_add (integrableOn_ball continuous_const a ρ)
      (integrable_finsetSum _ fun j _ => integrableOn_log (y j) a ρ),
    integral_finsetSum _ fun j _ => integrableOn_log (y j) a ρ, setIntegral_const,
    volume_real_ball' a hρ, smul_eq_mul]

lemma measurable_logp : Measurable (logp c y) :=
  (Real.measurable_log.comp (differentiable_prodFun _ _).continuous.measurable.norm).const_mul _

/-- The mean over a disc is at least the value at the centre, with a gain from close zeros. -/
lemma logp_mean_ge (hc : 0 < c) {a : ℂ} (ha : ∀ j, a ≠ y j) {ρ : ℝ} (hρ : 0 < ρ)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, ‖a - y j‖ ≤ ρ / 2) :
    Real.pi * ρ ^ 2 * (logp c y a + s.card / n / 8) ≤ ∫ z in ball a ρ, logp c y z := by
  classical
  have h1 : ∀ j, Real.pi * ρ ^ 2 * (Real.log ‖a - y j‖ + if j ∈ s then 1 / 8 else 0) ≤
      ∫ z in ball a ρ, Real.log ‖z - y j‖ := fun j => by
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]; exact disc_log_ge_near (ha j) hρ (hs j hj)
    · rw [ite_eq_right hj, add_zero]; exact disc_log_ge (ha j) hρ
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at h2
  rw [integral_logp hc a hρ, logp_eq hc ha]
  calc _ = 1 / (n : ℝ) * (Real.pi * ρ ^ 2 * Real.log c + Real.pi * ρ ^ 2 *
        (∑ j, Real.log ‖a - y j‖ + s.card * (1 / 8))) := by ring
    _ ≤ _ := by gcongr

/-- The mean over a disc is at most the value at the centre plus truncated logarithms. -/
lemma logp_mean_le (hc : 0 < c) {a : ℂ} (ha : ∀ j, a ≠ y j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z in ball a ρ, logp c y z ≤ Real.pi * ρ ^ 2 *
      (logp c y a + 1 / n * ∑ j, max 0 (Real.log ρ - Real.log ‖a - y j‖)) := by
  have h1 : ∀ j, ∫ z in ball a ρ, Real.log ‖z - y j‖ ≤ Real.pi * ρ ^ 2 *
      (Real.log ‖a - y j‖ + max 0 (Real.log ρ - Real.log ‖a - y j‖)) := fun j => by
    rw [← max_add_add_left, add_zero, add_sub_cancel]; exact disc_log_le (ha j) hρ
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  rw [integral_logp hc a hρ, logp_eq hc ha]
  calc _ ≤ 1 / (n : ℝ) * (Real.pi * ρ ^ 2 * Real.log c + Real.pi * ρ ^ 2 *
        (∑ j, Real.log ‖a - y j‖ + ∑ j, max 0 (Real.log ρ - Real.log ‖a - y j‖))) := by gcongr
    _ = _ := by ring

lemma logp_nonpos {z : ℂ} (hz : ‖prodFun c y z‖ ≤ 1) : logp c y z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _) hz)

/-- The Poincaré inequality for the positive part along rays from the centre. -/
lemma pos_part_le (hn : 0 < n) {o : ℂ} {d : ℝ} (hd : 0 < d)
    (hE : ∀ z ∈ ball o d, ‖prodFun c y z‖ < 1) :
    (∀ z ∈ closedBall o d, ‖prodFun c y z‖ ≤ 1) ∧ (0 < c →
    ∫ z in ball o (7 * d), max 0 (logp c y z) ≤
      49 * d * ∫ z in ball o (7 * d), lgrad (1 / n) (prodFun c y) z) := by
  set Q := prodFun (c : ℂ) y with hQ
  have hQd : Differentiable ℂ Q := differentiable_prodFun _ y
  have hcl : ∀ z ∈ closedBall o d, ‖Q z‖ ≤ 1 := by
    intro z hz
    rw [← closure_ball o hd.ne'] at hz
    exact closure_minimal (fun u hu => (hE u hu).le)
      (isClosed_le hQd.continuous.norm continuous_const) hz
  refine ⟨hcl, fun hc => ?_⟩
  have hU : IntegrableOn (fun z => max 0 (logp c y z)) (ball o (7 * d)) :=
    (integrableOn_zero.sup (integrableOn_logp hc o _))
  refine le_of_lintegral_le hU (integrableOn_lgrad hQd o _) (fun _ => le_max_left _ _)
    lgrad_nonneg (by positivity) ?_
  have key := poincare_ray (u := fun z => ENNReal.ofReal (max 0 (logp c y z)))
    (g := fun z => ENNReal.ofReal (lgrad (1 / n) Q z)) (x := o) (d := d) (ρ := 7 * d)
    (measurable_const.max measurable_logp).ennreal_ofReal
    (measurable_lgrad hQd).ennreal_ofReal hd (by positivity) ?_
  · rwa [show (7 * d) ^ 2 / d = 49 * d by field_simp; norm_num] at key
  intro s hs θ
  by_cases hz : ‖Q (circleMap o s θ)‖ ≤ 1
  · rw [max_eq_left (logp_nonpos hz), ENNReal.ofReal_zero]; exact zero_le
  push Not at hz
  have hds : d < s := by
    by_contra hcon
    push Not at hcon
    refine absurd (hcl _ ?_) (not_le.2 hz)
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs.1]
    exact hcon
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  set ε : ℝ := min (‖Q (circleMap o s θ)‖ ^ 2 - 1) (e : ℝ) with hεd
  have hε : 0 < ε := lt_min (by nlinarith) (by exact_mod_cast he)
  have hV : SmoothPot (pot (1 / n) ε Q) (dpot (1 / n) ε Q) (dens (1 / n) ε Q) :=
    smoothPot_pot hn (by exact_mod_cast hc.ne') hε (1 / n)
  have hγ : ∀ t : ℝ, HasDerivAt (fun r : ℝ => circleMap o r θ) (Complex.exp (θ * Complex.I)) t :=
    fun t => by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
        (Complex.exp (θ * Complex.I))).const_add o
      simpa [circleMap] using this
  have h2 := abs_sub_le_integral hV.wirt hV.smooth'.continuous (γ := fun r => circleMap o r θ)
    hγ continuous_const (k := 1) (fun _ => (Complex.norm_exp_ofReal_mul_I θ).le) (a := d)
    (b := 7 * d) (s := d) (t := s) ⟨le_rfl, by linarith⟩ ⟨hds.le, hs.2.le⟩
  have h0 : pot (1 / n) ε Q (circleMap o d θ) = 0 := pot_eq_zero hε (hcl _ (by
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hd]))
  have h1 := pot_eq (k := 1 / n) (q := Q) (z := circleMap o s θ) hε
    (by linarith [min_le_left (‖Q (circleMap o s θ)‖ ^ 2 - 1) (e : ℝ)])
  have hdef : 1 / (n : ℝ) * defect ε ≤ e := by
    have h3 := defect_le hε
    have h4 := defect_nonneg hε
    have h5 : ε ≤ e := min_le_right _ _
    have h7 : (0 : ℝ) ≤ 1 / n := by positivity
    have h6 : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
    nlinarith
  have hU0 : 0 ≤ logp c y (circleMap o s θ) := mul_nonneg (by positivity) (Real.log_nonneg hz.le)
  rw [h0, sub_zero, ENNReal.ofReal_one, one_mul] at h2
  have h7 : logp c y (circleMap o s θ) ≤ |pot (1 / n) ε Q (circleMap o s θ)| + e := by
    have h8 := le_abs_self (pot (1 / n) ε Q (circleMap o s θ))
    have h9 : logp c y (circleMap o s θ) = 1 / n * Real.log ‖Q (circleMap o s θ)‖ := rfl
    linarith
  rw [max_eq_right hU0]
  calc _ ≤ ENNReal.ofReal (|pot (1 / n) ε Q (circleMap o s θ)| + e) := ENNReal.ofReal_le_ofReal h7
    _ = ENNReal.ofReal |pot (1 / n) ε Q (circleMap o s θ)| + e := by
        rw [ENNReal.ofReal_add (abs_nonneg _) e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
        gcongr
        exact h2.trans (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (two_dpot_le hε _))

lemma integrable_mul_cont {f g : ℂ → ℝ} (hf : ∀ a ρ, IntegrableOn f (ball a ρ)) (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable fun z => f z * g z := by
  have h1 : LocallyIntegrable f := fun a => ⟨ball a 1, ball_mem_nhds a one_pos, hf a 1⟩
  have h2 := h1.integrable_smul_left_of_hasCompactSupport hg hs
  exact h2.congr (Eventually.of_forall fun z => mul_comm _ _)

lemma integrableOn_trunc (a : ℂ) (t : ℝ) (b : ℂ) (ρ : ℝ) :
    IntegrableOn (fun z => max 0 (t - Real.log ‖z - a‖)) (ball b ρ) :=
  integrableOn_zero.sup ((integrableOn_ball continuous_const b ρ).sub (integrableOn_log a b ρ))

variable {K : Set ℂ} {m : ℕ} {x : Fin m → ℂ}

/-- **The local estimate.** -/
theorem Encloses.local_estimate (h : Encloses K x) (hn : 0 < n) (hc : 0 < c) (hy : ∀ j, y j ∈ K)
    (hε : 0 < ε) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B) {o y₀ : ℂ} {d : ℝ} (hd : 0 < d)
    (hd4 : 4 * d ≤ 1) (ho : 1 ≤ ‖prodFun 1 x o‖) (hE : ∀ z ∈ ball o d, ‖prodFun c y z‖ < 1)
    (hy₀ : ‖y₀ - o‖ = d) (hQ : ‖prodFun c y y₀‖ = 1) :
    ∫ z in ball o d, max 0 (-logp c y z) * dens (1 / m) ε (prodFun 1 x) z ≤
      1764 * (5 * B + 2) * ((∫ z in ball o (7 * d), lgrad (1 / n) (prodFun c y) z) / d) *
        ((∫ z in ball o (4 * d), lgrad (1 / m) (prodFun 1 x) z) / d) := by
  classical
  set P := prodFun 1 x with hP
  have hPd : Differentiable ℂ P := differentiable_prodFun 1 x
  have hG : SmoothPot (pot (1 / m) ε P) (dpot (1 / m) ε P) (dens (1 / m) ε P) :=
    smoothPot_pot h.pos one_ne_zero hε _
  set w := dens (1 / m) ε P with hw
  have hw0 : ∀ z, 0 ≤ w z := dens_nonneg (by positivity) hε
  have hπ := Real.pi_pos
  set Y := ∫ z in ball o (4 * d), lgrad (1 / m) P z with hY
  set X := ∫ z in ball o (7 * d), lgrad (1 / n) (prodFun c y) z with hX
  set S := ∫ z in ball o (7 * d), max 0 (logp c y z) with hS
  have hY0 : 0 ≤ Y := integral_nonneg lgrad_nonneg
  have hS0 : 0 ≤ S := integral_nonneg fun _ => le_max_left _ _
  have hSX : S ≤ 49 * d * X := (pos_part_le hn hd hE).2 hc
  -- gradient integrals over smaller discs
  have hgr : ∀ b, ball b (2 * d) ⊆ ball o (4 * d) →
      ∫ z in ball b (2 * d), 2 * ‖dpot (1 / m) ε P z‖ ≤ Y := fun b hb =>
    (setIntegral_mono (integrableOn_ball (continuous_const.mul hG.smooth'.continuous.norm) _ _)
      (integrableOn_lgrad hPd _ _) fun z => two_dpot_le hε z).trans
      (setIntegral_mono_set (integrableOn_lgrad hPd _ _) (Eventually.of_forall lgrad_nonneg)
        (Eventually.of_forall hb))
  -- the mass of the disc
  have hmass : ∫ z in ball o d, w z ≤ 16 * Real.pi * (5 * B + 2) / d * Y := by
    refine (mass_le hG hw0 hd hB0 hB o).trans ?_
    have h1 := osc_le hG (b := o) (ρ := 2 * d) (c := pot (1 / m) ε P o) (by positivity) fun t ht => by
      obtain ⟨u, hu, hu1⟩ := h.circle_level ho ht.1 (by linarith [ht.2])
      exact ⟨u, hu, by simp only [pot]; rw [hu1]⟩
    have h2 := hgr o (ball_subset_ball (by linarith))
    calc _ ≤ 4 * (5 * B + 2) / d ^ 2 * (2 * Real.pi * (2 * d) * Y) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by field_simp; ring
  -- the truncated logarithms
  set s := Finset.univ.filter fun j => ‖o - y j‖ < 2 * d with hs
  set l : Fin n → ℂ → ℝ := fun j z => max 0 (Real.log d - Real.log ‖z - y j‖) with hl
  have hli : ∀ j, Integrable fun z => l j z * w z := fun j =>
    integrable_mul_cont (integrableOn_trunc (y j) _) hG.cont hG.supp
  have hlog : ∀ j ∈ s, ∫ z, l j z * w z ≤ 4 * Real.pi * (5 * B + 2) / d * Y := by
    intro j hj
    have hj' : ‖o - y j‖ < 2 * d := (Finset.mem_filter.1 hj).2
    obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ z, ‖z - y j‖ < ρ → w z = 0 := by
      have h1 : {z | ‖P z‖ < 1} ∈ 𝓝 (y j) :=
        (isOpen_lt hPd.continuous.norm continuous_const).mem_nhds (h.small _ (hy j))
      obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨ρ, hρ, fun z hz => dens_eq_zero hε (Or.inl ?_)⟩
      have : ‖P z‖ < 1 := h2 (by rwa [mem_ball, dist_eq_norm])
      exact pow_le_one₀ (norm_nonneg _) this.le
    refine (log_mass_le hG (pot_nonneg (by positivity) hε) hw0 hd hB0 hB hρ hρ').trans ?_
    have h1 := osc_le hG (b := y j) (ρ := 2 * d) (c := 0) (by positivity) fun t ht => by
      obtain ⟨u, hu, hu1⟩ := h.circle_meets (hy j) ht.1 (by linarith [ht.2])
      exact ⟨u, hu, pot_eq_zero hε hu1⟩
    simp only [sub_zero, abs_of_nonneg (pot_nonneg (show (0 : ℝ) ≤ 1 / m by positivity) hε _)] at h1
    have h2 := hgr (y j) (ball_subset_ball' (by
      rw [dist_comm, dist_eq_norm]; linarith))
    calc _ ≤ (5 * B + 2) / d ^ 2 * (2 * Real.pi * (2 * d) * Y) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by field_simp; ring
  -- the boundary point
  have hy₀j : ∀ j, y₀ ≠ y j := fun j hj => by
    have : prodFun (c : ℂ) y y₀ = 0 :=
      (prodFun_eq_zero_iff (by exact_mod_cast hc.ne')).2 ⟨j, hj⟩
    rw [this, norm_zero] at hQ; norm_num at hQ
  have hU0 : logp c y y₀ = 0 := by rw [logp, hQ, Real.log_one, mul_zero]
  have hUi : ∀ a ρ, IntegrableOn (logp c y) (ball a ρ) := integrableOn_logp hc
  have hUp : ∀ a ρ, IntegrableOn (fun z => max 0 (logp c y z)) (ball a ρ) := fun a ρ =>
    integrableOn_zero.sup (hUi a ρ)
  have hsub : ∀ ρ, ρ ≤ 6 * d → ∫ z in ball y₀ ρ, max 0 (logp c y z) ≤ S := fun ρ hρ =>
    setIntegral_mono_set (hUp _ _) (Eventually.of_forall fun _ => le_max_left _ _)
      (Eventually.of_forall (ball_subset_ball' (by rw [dist_eq_norm, hy₀]; linarith)))
  have hcount : (s.card : ℝ) / n ≤ S / (Real.pi * d ^ 2) := by
    have h1 := (logp_mean_ge hc hy₀j (ρ := 6 * d) (by positivity) s fun j hj => by
      have hj' : ‖o - y j‖ < 2 * d := (Finset.mem_filter.1 hj).2
      calc ‖y₀ - y j‖ = ‖(y₀ - o) + (o - y j)‖ := by congr 1; ring
        _ ≤ d + 2 * d := (norm_add_le _ _).trans (by rw [hy₀]; gcongr)
        _ = 6 * d / 2 := by ring).trans
      ((setIntegral_mono (hUi _ _) (hUp _ _) fun z => le_max_right _ _).trans (hsub _ le_rfl))
    rw [hU0, zero_add] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 0 ≤ (s.card : ℝ) / n * (Real.pi * d ^ 2) := by positivity
    linarith [show Real.pi * (6 * d) ^ 2 * ((s.card : ℝ) / n / 8) =
      9 / 2 * ((s.card : ℝ) / n * (Real.pi * d ^ 2)) by ring]
  have habs : ∫ z in ball y₀ (3 * d), |logp c y z| ≤ 2 * S := by
    have h1 := logp_mean_ge hc hy₀j (ρ := 3 * d) (by positivity) ∅ (by simp)
    rw [hU0] at h1
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, mul_zero] at h1
    have h2 : ∫ z in ball y₀ (3 * d), |logp c y z| =
        2 * (∫ z in ball y₀ (3 * d), max 0 (logp c y z)) - ∫ z in ball y₀ (3 * d), logp c y z := by
      rw [← integral_const_mul, ← integral_sub ((hUp _ _).const_mul 2) (hUi _ _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rcases le_total 0 (logp c y z) with h | h
      · rw [abs_of_nonneg h, max_eq_right h]; ring
      · rw [abs_of_nonpos h, max_eq_left h]; ring
    linarith [hsub (3 * d) (by linarith)]
  -- the pointwise bound
  have hpt : ∀ᵐ z, z ∈ ball o d → max 0 (-logp c y z) * w z ≤
      2 * S / (Real.pi * d ^ 2) * w z + 1 / n * ∑ j ∈ s, l j z * w z := by
    filter_upwards [ae_ne y] with z hz hzo
    have hzo' : ‖z - o‖ < d := by rw [← dist_eq_norm]; exact hzo
    have h1 := logp_mean_le hc hz hd
    have h2 : -(2 * S) ≤ ∫ u in ball z d, logp c y u := by
      have h3 : ∫ u in ball z d, |logp c y u| ≤ ∫ u in ball y₀ (3 * d), |logp c y u| :=
        setIntegral_mono_set (hUi _ _).abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall (ball_subset_ball' (by
            have := dist_triangle z o y₀
            rw [dist_eq_norm z o, dist_comm o y₀, dist_eq_norm y₀ o, hy₀] at this
            linarith)))
      have h4 := neg_abs_le (∫ u in ball z d, logp c y u)
      have h5 := abs_integral_le_integral_abs (μ := volume.restrict (ball z d)) (f := logp c y)
      linarith
    have h3 : ∑ j, l j z = ∑ j ∈ s, l j z := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_).symm
      have hj' : 2 * d ≤ ‖o - y j‖ := by
        by_contra hcon
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, not_le.1 hcon⟩)
      have h6 : ‖o - y j‖ ≤ ‖z - o‖ + ‖z - y j‖ := by
        calc ‖o - y j‖ = ‖(z - y j) - (z - o)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (add_comm _ _).le
      refine max_eq_left (sub_nonpos.2 (Real.log_le_log hd (by linarith)))
    have h4 : -logp c y z ≤ 2 * S / (Real.pi * d ^ 2) + 1 / n * ∑ j ∈ s, l j z := by
      have h5 := h2.trans h1
      change _ ≤ Real.pi * d ^ 2 * (logp c y z + 1 / n * ∑ j, l j z) at h5
      rw [h3] at h5
      have h6 : 2 * S / (Real.pi * d ^ 2) * (Real.pi * d ^ 2) = 2 * S :=
        div_mul_cancel₀ _ (by positivity)
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon (show 0 < Real.pi * d ^ 2 by positivity)]
    have h5 : 0 ≤ 2 * S / (Real.pi * d ^ 2) + 1 / n * ∑ j ∈ s, l j z :=
      add_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ => le_max_left _ _))
    calc _ ≤ (2 * S / (Real.pi * d ^ 2) + 1 / n * ∑ j ∈ s, l j z) * w z :=
          mul_le_mul_of_nonneg_right (max_le h5 h4) (hw0 z)
      _ = _ := by rw [add_mul, mul_assoc (1 / (n : ℝ)), Finset.sum_mul]
  have hwi : Integrable w := hG.cont.integrable_of_hasCompactSupport hG.supp
  have hLi : Integrable fun z => max 0 (-logp c y z) * w z :=
    integrable_mul_cont (fun a ρ => integrableOn_zero.sup (hUi a ρ).neg) hG.cont hG.supp
  have hsum : Integrable fun z => 1 / (n : ℝ) * ∑ j ∈ s, l j z * w z :=
    (integrable_finsetSum _ fun j _ => hli j).const_mul _
  have h1 : ∫ z in ball o d, max 0 (-logp c y z) * w z ≤
      2 * S / (Real.pi * d ^ 2) * (∫ z in ball o d, w z) +
        1 / n * ∑ j ∈ s, ∫ z in ball o d, l j z * w z := by
    have ha := integral_add (μ := volume.restrict (ball o d))
      (hwi.const_mul (2 * S / (Real.pi * d ^ 2))).integrableOn hsum.integrableOn
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => (hli j).integrableOn] at ha
    rw [← ha]
    exact integral_mono_ae hLi.integrableOn ((hwi.const_mul _).add hsum).integrableOn
      ((ae_restrict_iff' measurableSet_ball).2 hpt)
  have h2 : ∑ j ∈ s, ∫ z in ball o d, l j z * w z ≤
      s.card * (4 * Real.pi * (5 * B + 2) / d * Y) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
    exact (setIntegral_le_integral (hli j) (Eventually.of_forall fun z =>
      mul_nonneg (le_max_left _ _) (hw0 z))).trans (hlog j hj)
  calc _ ≤ 2 * S / (Real.pi * d ^ 2) * (16 * Real.pi * (5 * B + 2) / d * Y) +
        1 / n * (s.card * (4 * Real.pi * (5 * B + 2) / d * Y)) := by
        refine h1.trans ?_; gcongr
    _ = 2 * S / (Real.pi * d ^ 2) * (16 * Real.pi * (5 * B + 2) / d * Y) +
        s.card / n * (4 * Real.pi * (5 * B + 2) / d * Y) := by ring
    _ ≤ 2 * S / (Real.pi * d ^ 2) * (16 * Real.pi * (5 * B + 2) / d * Y) +
        S / (Real.pi * d ^ 2) * (4 * Real.pi * (5 * B + 2) / d * Y) := by gcongr
    _ = 36 * (5 * B + 2) * Y / d ^ 3 * S := by field_simp; ring
    _ ≤ 36 * (5 * B + 2) * Y / d ^ 3 * (49 * d * X) := by gcongr
    _ = _ := by field_simp; ring

end

end ErdosContinuumLemniscateArea
