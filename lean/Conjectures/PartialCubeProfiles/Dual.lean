import Conjectures.PartialCubeProfiles.Mollify
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.UrysohnsLemma

/-! # The dual characterisation of the energy

A measure of quadratic growth that passes all the smooth tests at level `D` has a density `h²`, where `h`
has gradient energy at most `D`. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma pd_trans (φ : Eu d → ℝ) (z : Eu d) (i : Fin d) : pd i (fun y => φ (z + y)) = fun y => pd i φ (z + y) := by
  funext y; simp only [pd]; rw [fderiv_comp_add_left]

lemma tst_trans (φ : Eu d → ℝ) (z y : Eu d) : tst (fun y => φ (z + y)) y = tst φ (z + y) := by
  simp only [tst, lap, gsq, pd_trans]

/-- Smoothed measures converge vaguely. -/
lemma mol_vague {m : Measure (Eu d)} [SFinite m] (hm : ∀ R, IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball 0 R) m)
    {g : Eu d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, g x * mol n m (fun _ => 1) x) atTop (𝓝 (∫ x, g x ∂m)) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have hg0 : ∀ x, R ≤ ‖x‖ → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => absurd (by simpa using hR h') (not_lt.2 hx)
  have hgi : ∀ z, Integrable (fun y => g (z + y)) m := fun z => by
    obtain ⟨M, _, hM⟩ := bdd_of_supp hg hc
    have h1 : IntegrableOn (fun y => g (z + y) * 1) (Metric.ball 0 (R + ‖z‖)) m :=
      (hm _).bdd_mul (c := M) (by fun_prop : Continuous fun y => g (z + y)).aestronglyMeasurable (ae_of_all _ fun y => hM _)
    simp only [mul_one] at h1
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
    by_contra h'
    refine hy (hg0 _ ?_)
    have h2 : R + ‖z‖ ≤ ‖y‖ := by simpa using h'
    have := norm_sub_le (z + y) z; rw [add_sub_cancel_left] at this; linarith
  set B := m.real (Metric.ball 0 (R + 1)) with hB
  have hB0 : 0 ≤ B := measureReal_nonneg
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hg) (ε / (2 * (B + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hi, hF⟩ := mol_fubini n hm hg hc
  simp only [mul_one] at hi hF
  rw [Real.dist_eq, hF]
  have e : ∫ x, g x ∂m = ∫ z, ker d n z * ∫ x, g x ∂m := by rw [integral_mul_const, ker_int, one_mul]
  rw [e, ← integral_sub hi ((ker_integrable n).mul_const _)]
  have key : ∀ z, |ker d n z * ∫ y, g (z + y) ∂m - ker d n z * ∫ x, g x ∂m| ≤ ker d n z * (ε / 2) := fun z => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (ker_nonneg _ _)]
    by_cases hz : ‖z‖ < 1 / ((n : ℝ) + 1)
    · refine mul_le_mul_of_nonneg_left ?_ (ker_nonneg _ _)
      have hzδ : ‖z‖ < δ := hz.trans_le ((one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith)).trans hN.le)
      have hz1 : ‖z‖ < 1 := hz.trans_le ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      have h0 := hgi 0
      simp only [zero_add] at h0
      rw [← integral_sub (hgi z) h0]
      have hz2 : ∀ y ∉ Metric.ball (0 : Eu d) (R + 1), g (z + y) - g y = 0 := fun y hy => by
        have h2 : R + 1 ≤ ‖y‖ := by simpa using hy
        have h3 := norm_sub_le (z + y) z; rw [add_sub_cancel_left] at h3
        rw [hg0 _ (by linarith), hg0 _ (by linarith), sub_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz2, ← Real.norm_eq_abs]
      have hfm : m (Metric.ball 0 (R + 1)) < ∞ := by
        have := hm (R + 1)
        rw [integrableOn_const_iff] at this
        exact this.resolve_left (by simp)
      refine (norm_setIntegral_le_of_norm_le_const (C := ε / (2 * (B + 1))) hfm fun y _ => ?_).trans ?_
      · have := hu (a := z + y) (b := y) (by rw [dist_eq_norm]; simpa using hzδ)
        rw [Real.dist_eq] at this; exact this.le
      · rw [← hB, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    · rw [ker_zero n (not_lt.1 hz), zero_mul, zero_mul]
  calc _ ≤ ∫ z, |ker d n z * ∫ y, g (z + y) ∂m - ker d n z * ∫ x, g x ∂m| := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, ker d n z * (ε / 2) := integral_mono (hi.sub ((ker_integrable n).mul_const _)).abs
        ((ker_integrable n).mul_const _) key
    _ = ε / 2 := by rw [integral_mul_const, ker_int, one_mul]
    _ < ε := by linarith

/-- The regularised square root. -/
noncomputable def rt (ε : ℝ) (f : Eu d → ℝ) (x : Eu d) : ℝ := √(f x + ε) - √ε

lemma rt_nonneg {ε : ℝ} {f : Eu d → ℝ} (h : ∀ x, 0 ≤ f x) (x : Eu d) : 0 ≤ rt ε f x :=
  sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith [h x]))

lemma rt_bounds {ε : ℝ} (hε : 0 < ε) {f : Eu d → ℝ} (h : ∀ x, 0 ≤ f x) (x : Eu d) :
    rt ε f x ^ 2 ≤ f x ∧ f x ≤ 2 * rt ε f x ^ 2 + ε := by
  have h0 := rt_nonneg (ε := ε) h x
  have h1 := Real.sq_sqrt (by linarith [h x] : 0 ≤ f x + ε)
  have h2 := Real.sq_sqrt hε.le
  have h3 := Real.sqrt_nonneg ε
  have e : √(f x + ε) = rt ε f x + √ε := by simp [rt]
  rw [e] at h1
  constructor
  · nlinarith
  · nlinarith [_root_.sq_nonneg (rt ε f x - √ε)]

lemma rt_smooth {ε : ℝ} (hε : 0 < ε) {f : Eu d → ℝ} (h : ∀ x, 0 ≤ f x) (hf : Smooth f) : Smooth (rt ε f) :=
  ((hf.add contDiff_const).sqrt fun x => by linarith [h x]).sub contDiff_const

lemma rt_gsq {ε : ℝ} (hε : 0 < ε) {f : Eu d → ℝ} (h : ∀ x, 0 ≤ f x) (hf : Smooth f) (x : Eu d) :
    gsq (rt ε f) x = gsq f x / (4 * (f x + ε)) := by
  have hw : 0 < f x + ε := by linarith [h x]
  have h1 : HasDerivAt (fun t : ℝ => √(t + ε) - √ε) (1 / (2 * √(f x + ε))) (f x) :=
    (((hasDerivAt_id (f x)).add_const ε).sqrt hw.ne').sub_const _
  simp only [gsq]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : pd i (rt ε f) x = 1 / (2 * √(f x + ε)) * pd i f x := pd_comp (hf.diff x) h1 i
  rw [h2, mul_pow, div_pow, mul_pow, Real.sq_sqrt hw.le]; field_simp; ring

lemma ps_two_le (hd : 3 ≤ d) : (2 : ℝ≥0∞) ≤ ps d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ps, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith)).2 (by linarith))

lemma ps_toReal (hd : 3 ≤ d) : 1 / (2 : ℝ≥0∞).toReal - 1 / (ps d).toReal = 1 / d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : (d : ℝ) - 2 ≠ 0 := by linarith
  rw [ps, ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith)), ENNReal.toReal_ofNat]
  field_simp; ring

/-- Hölder's inequality on a set. -/
lemma set_sq_le (hd : 3 ≤ d) {u : Eu d → ℝ} (hu : AEStronglyMeasurable u volume) (U : Set (Eu d)) :
    ∫⁻ x in U, ENNReal.ofReal (u x ^ 2) ≤ (eLpNorm u (ps d) volume * volume U ^ (1 / (d : ℝ))) ^ 2 := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (ps_two_le hd) hu.restrict
  rw [ps_toReal hd, Measure.restrict_apply_univ] at h1
  have h2 : ∫⁻ x in U, ENNReal.ofReal (u x ^ 2) = eLpNorm u 2 (volume.restrict U) ^ 2 := by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := volume.restrict U) (p := 2) two_ne_zero hu.restrict
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at this
    rw [this]
    refine lintegral_congr fun x => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  rw [h2]
  gcongr
  exact h1.trans (by gcongr; exact Measure.restrict_le_self)

/-- **The dual characterisation.** -/
theorem dual (hd : 3 ≤ d) {m : Measure (Eu d)} {A D : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x R, 1 ≤ R → m (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ 2))
    (hD : ∀ φ : Eu d → ℝ, Smooth φ → HasCompactSupport φ → ∫ x, tst φ x ∂m ≤ D) :
    ∃ h : Eu d → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ Hom h D ∧
      eLpNorm h (ps d) volume ≤ sobC d * ENNReal.ofReal (√(2 * D)) ∧ Grow volume (fun x => h x ^ 2) (9 * A) ∧
      m = volume.withDensity fun x => ENNReal.ofReal (h x ^ 2) := by
  have hfin : ∀ x R, m (Metric.ball x R) < ∞ := fun x R =>
    (measure_mono (Metric.ball_subset_ball (le_max_left R 1))).trans_lt
      ((hA x _ (le_max_right _ _)).trans_lt ENNReal.ofReal_lt_top)
  have : IsLocallyFiniteMeasure m := ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, hfin x 1⟩⟩
  have hm1 : ∀ R, IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball 0 R) m := fun R => integrableOn_const (hfin 0 R).ne
  have hg : Grow m (fun _ => 1) A := ⟨fun _ => zero_le_one, hm1, fun R hR => by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hA 0 R hR)⟩
  let f : ℕ → Eu d → ℝ := fun n => mol n m fun _ => 1
  have hfs : ∀ n, Smooth (f n) := fun n => mol_smooth n (locInt_of_balls hm1)
  have hfg : ∀ n, Grow volume (f n) (9 * A) := fun n => hg.mol n
  have hf0 : ∀ n x, 0 ≤ f n x := fun n => (hfg n).nonneg
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the smoothed measures pass the tests
  have hE : ∀ n, Integrable (fun x => gsq (f n) x / (4 * (f n x + ε n))) ∧
      ∫ x, gsq (f n) x / (4 * (f n x + ε n)) ≤ D := fun n => by
    obtain ⟨N, hN0, hN⟩ := bdd_of_supp (ker_smooth (d := d) n).continuous (ker_supp n)
    refine energy_of_tests (hfs n) (hfg n) (B := N * A) (fun x => ?_) (fun φ hφ hc => ?_) (hε n)
    · have h1 : ∀ y ∉ Metric.ball x 1, 1 * ker d n (x - y) = 0 := fun y hy => by
        rw [ker_zero_one n (by rw [← dist_eq_norm, dist_comm]; simpa using hy), mul_zero]
      have h2 : f n x = ∫ y in Metric.ball x 1, 1 * ker d n (x - y) ∂m :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero h1).symm
      rw [h2]
      have h3 := norm_setIntegral_le_of_norm_le_const (f := fun y => 1 * ker d n (x - y)) (C := N) (hfin x 1)
        fun y _ => by rw [one_mul]; exact hN _
      refine (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_left ?_ hN0))
      exact ENNReal.toReal_le_of_le_ofReal hA0 ((hA x 1 le_rfl).trans (by simp))
    · obtain ⟨hi, hF⟩ := mol_fubini n hm1 (tst_cont hφ) (tst_supp hc)
      change ∫ x, tst φ x * mol n m (fun _ => 1) x ≤ D
      rw [hF]
      refine ker_avg_le n hi fun z _ => ?_
      simp only [mul_one, ← tst_trans φ z]
      exact hD _ (hφ.comp (contDiff_const.add contDiff_id)) (hc.comp_homeomorph (Homeomorph.addLeft z))
  let u : ℕ → Eu d → ℝ := fun n => rt (ε n) (f n)
  have hus : ∀ n, Smooth (u n) := fun n => rt_smooth (hε n) (hf0 n) (hfs n)
  have hug : ∀ n, Grow volume (fun x => u n x ^ 2) (9 * A) := fun n => by
    have h1 : ∀ R, IntegrableOn (fun x => u n x ^ 2) (Metric.ball 0 R) := fun R =>
      ((hfg n).int R).mono' ((hus n).pow 2).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact (rt_bounds (hε n) (hf0 n) x).1)
    exact ⟨fun x => by positivity, h1, fun R hR =>
      (integral_mono (h1 R) ((hfg n).int R) fun x => (rt_bounds (hε n) (hf0 n) x).1).trans ((hfg n).le R hR)⟩
  have hue : ∀ n, gsq (u n) = fun x => gsq (f n) x / (4 * (f n x + ε n)) := fun n =>
    funext fun x => rt_gsq (hε n) (hf0 n) (hfs n) x
  have hui : ∀ n, Integrable (gsq (u n)) := fun n => by rw [hue]; exact (hE n).1
  have huD : ∀ n, ∫ x, gsq (u n) x ≤ D := fun n => by rw [hue]; exact (hE n).2
  set S : ℝ≥0∞ := sobC d * ENNReal.ofReal (√(2 * D)) with hS
  have hSt : S < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have huS : ∀ n, eLpNorm (u n) (ps d) volume ≤ S := fun n => sob_smooth hd (hus n) (hug n) (hui n) (huD n)
  -- absolute continuity
  have hopen : ∀ U : Set (Eu d), IsOpen U → volume U < ∞ → m U ≤ 2 * (S * volume U ^ (1 / (d : ℝ))) ^ 2 := by
    intro U hU hUf
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    obtain ⟨g, hg1, hgc, hg01, hgU⟩ : ∃ g : Eu d → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        (∀ x ∈ K, g x = 1) ∧ ∀ x ∉ U, g x = 0 := by
      obtain ⟨g, h1, h2, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
        (disjoint_compl_right_iff_subset.2 hKU)
      exact ⟨g, g.continuous, h3, h4, h1, h2⟩
    have h1 : m K ≤ ENNReal.ofReal (∫ x, g x ∂m) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg1.integrable_of_hasCompactSupport hgc) (ae_of_all _ fun x => (hg01 x).1),
        ← setLIntegral_one]
      refine (setLIntegral_mono' hK.measurableSet fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [hgU.1 x hx]; simp
    have h2 : ∀ n, ENNReal.ofReal (∫ x, g x * f n x) ≤
        2 * (S * volume U ^ (1 / (d : ℝ))) ^ 2 + ENNReal.ofReal (ε n) * volume U := fun n => by
      rw [ofReal_integral_eq_lintegral_ofReal (int_cs hg1 hgc (hfs n).continuous)
        (ae_of_all _ fun x => mul_nonneg (hg01 x).1 (hf0 n x))]
      calc _ ≤ ∫⁻ x in U, (2 * ENNReal.ofReal (u n x ^ 2) + ENNReal.ofReal (ε n)) := by
            rw [← lintegral_indicator hU.measurableSet]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ U
            · rw [indicator_of_mem hx, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (hε n).le]
              refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (hf0 n x) (hg01 x).2).trans ?_)
              exact (rt_bounds (hε n) (hf0 n) x).2
            · rw [indicator_of_notMem hx, hgU.2 x hx]; simp
        _ = 2 * (∫⁻ x in U, ENNReal.ofReal (u n x ^ 2)) + ENNReal.ofReal (ε n) * volume U := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp), setLIntegral_const]
        _ ≤ _ := by
            gcongr
            refine (set_sq_le hd (hus n).continuous.aestronglyMeasurable U).trans ?_
            gcongr; exact huS n
    refine h1.trans ?_
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (mol_vague hm1 hg1 hgc)
    have h4 : Tendsto (fun n => 2 * (S * volume U ^ (1 / (d : ℝ))) ^ 2 + ENNReal.ofReal (ε n) * volume U) atTop
        (𝓝 (2 * (S * volume U ^ (1 / (d : ℝ))) ^ 2 + ENNReal.ofReal 0 * volume U)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hεl) (Or.inr hUf.ne))
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at h4
    exact le_of_tendsto_of_tendsto' h3 h4 h2
  have hac : m ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun N _ hN => ?_
    have h1 : Tendsto (fun t : ℝ≥0∞ => 2 * (S * t ^ (1 / (d : ℝ))) ^ 2) (𝓝 0) (𝓝 0) := by
      have hd0 : (0 : ℝ) < 1 / d := by have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                                       positivity
      have h2 : Tendsto (fun t : ℝ≥0∞ => t ^ (1 / (d : ℝ))) (𝓝 0) (𝓝 0) := by
        have := (ENNReal.continuous_rpow_const (y := 1 / (d : ℝ))).tendsto 0
        rwa [ENNReal.zero_rpow_of_pos hd0] at this
      have h3 := ENNReal.Tendsto.const_mul (a := S) h2 (Or.inr hSt.ne)
      rw [mul_zero] at h3
      have h4 := ENNReal.Tendsto.const_mul (a := 2) ((ENNReal.continuous_pow 2).tendsto 0 |>.comp h3)
        (Or.inr (by simp))
      simpa using h4
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) zero_le
    rw [zero_add]
    have h2 : ∀ᶠ t : ℝ≥0∞ in 𝓝 0, 2 * (S * t ^ (1 / (d : ℝ))) ^ 2 < η := h1.eventually_lt_const (by simpa using hη)
    obtain ⟨δ, hδ, h3⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 h2
    obtain ⟨U, hNU, hUo, hU⟩ := N.exists_isOpen_lt_of_lt (μ := volume) (min δ 1) (by rw [hN]; exact lt_min hδ one_pos)
    exact (measure_mono hNU).trans ((hopen U hUo (hU.trans (min_lt_of_right_lt ENNReal.one_lt_top))).trans
      (h3 (hU.trans_le (min_le_left _ _))).le)
  -- the density
  set F : Eu d → ℝ := fun x => (m.rnDeriv volume x).toReal with hF
  have hFm : Measurable F := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hF0 : ∀ x, 0 ≤ F x := fun x => ENNReal.toReal_nonneg
  have hmF : m = volume.withDensity fun x => ENNReal.ofReal (F x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq m volume hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top m volume] with x hx
    rw [ENNReal.ofReal_toReal hx.ne]
  have hFi : ∀ R, IntegrableOn F (Metric.ball 0 R) := fun R => by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0), ← withDensity_apply _ Metric.isOpen_ball.measurableSet, ← hmF]
    exact hfin 0 R
  have hfF : ∀ n x, f n x = mol n volume F x := fun n x => by
    change ∫ y, 1 * ker d n (x - y) ∂m = ∫ y, F y * ker d n (x - y)
    rw [hmF, integral_withDensity_eq_integral_toReal_smul hFm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hF0 y), one_mul, smul_eq_mul]
  have hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (√(F x))) := by
    filter_upwards [mol_ae (locInt_of_balls hFi)] with x hx
    simp only [← hfF] at hx
    have h1 := ((Real.continuous_sqrt.tendsto _).comp (hx.add hεl)).sub ((Real.continuous_sqrt.tendsto _).comp hεl)
    rw [Real.sqrt_zero, add_zero, sub_zero] at h1
    exact h1
  obtain ⟨h1, h2, h3⟩ := closure_smooth hd hus hug hui huD tendsto_const_nhds hlim
  refine ⟨fun x => √(F x), hFm.sqrt, fun x => Real.sqrt_nonneg _, h1, h2, h3, ?_⟩
  simp only [Real.sq_sqrt (hF0 _)]; exact hmF

end PartialCubeProfiles
