import Conjectures.EffectiveSelfSimilarNormality.Energy
import Mathlib.MeasureTheory.Function.Floor

/-!
# From frequency energy to a random exponent

The suprema of `|F| ^ 2` over unit intervals inside an interval of length `R` have sum at most
`C R ^ (1 - σ)`. Consequently `|F (T b ^ (-Y))| ^ 2` has small mean if the random variable `Y` does
not concentrate on intervals of length about `1 / T`.
-/

open MeasureTheory Filter Topology Set
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma ft_eq_ftg (t : ℝ) : ft μ t = ftg μ (fun _ => 1) t := by simp [ft, ftg]

lemma hasDerivAt_ft {D : ℝ} (hD : ∀ᵐ u ∂μ, |u| ≤ D) (t : ℝ) :
    HasDerivAt (ft μ) (ftg μ (fun u => 2 * Real.pi * Complex.I * u) t) t := by
  have h1 : ∀ u s : ℝ, HasDerivAt (fun s : ℝ => ex (s * u))
      (2 * Real.pi * Complex.I * u * ex (s * u)) s := by
    intro u s
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * ((s * u : ℝ) : ℂ))
        (2 * Real.pi * Complex.I * u) s := by
      have := ((hasDerivAt_id s).mul_const u).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
      simpa using this
    have h3 := h2.cexp
    unfold ex
    exact h3.congr_deriv (mul_comm _ _)
  have hm : ∀ s : ℝ, Measurable fun u : ℝ => ex (s * u) := fun s =>
    (continuous_ex.comp (by fun_prop)).measurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (F := fun s u => ex (s * u))
    (F' := fun s u => 2 * Real.pi * Complex.I * u * ex (s * u))
    (bound := fun _ => 2 * Real.pi * D) univ_mem
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (Integrable.of_bound (hm t).aestronglyMeasurable 1 (ae_of_all _ fun u => (norm_ex _).le))
    (((by fun_prop : Measurable fun u : ℝ => 2 * Real.pi * Complex.I * (u : ℂ))).mul
      (hm t)).aestronglyMeasurable
    (by
      filter_upwards [hD] with u hu s _
      rw [norm_mul, norm_ex, mul_one]
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      gcongr) (integrable_const _) (ae_of_all _ fun u s _ => h1 u s)).2

/-- Sum of the suprema of `|F| ^ 2` over consecutive unit intervals. -/
lemma exists_unit_sup {σ : ℝ} (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D : ℝ}
    (hD : ∀ᵐ u ∂μ, |u| ≤ D) :
    ∃ (sq : ℤ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ v, 0 ≤ sq v) ∧ (∀ t, ‖ft μ t‖ ^ 2 ≤ sq ⌊t⌋) ∧
      ∀ a : ℤ, ∀ n : ℕ, 0 < n →
        ∑ i ∈ Finset.range n, sq (a + i) ≤ C * (n : ℝ) ^ (1 - σ) := by
  set g : ℝ → ℂ := fun u => 2 * Real.pi * Complex.I * u with hg
  have hgm : Measurable g := by fun_prop
  have hgb : ∀ᵐ u ∂μ, ‖g u‖ ≤ 2 * Real.pi * D := by
    filter_upwards [hD] with u hu
    simp only [g, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    gcongr
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_energy hσ1 hμ (g := fun _ => 1) measurable_const (G := 1)
    (ae_of_all _ fun _ => by simp)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_energy hσ1 hμ hgm hgb
  have hc1 : Continuous (ft μ) := continuous_ft μ
  have hc2 : Continuous (ftg μ g) := continuous_ftg hgm hgb
  let en : ℝ → ℝ := fun t => 2 * (‖ft μ t‖ ^ 2 + ‖ftg μ g t‖ ^ 2)
  have hen : Continuous en := by fun_prop
  have hen0 : ∀ t, 0 ≤ en t := fun t => by positivity
  refine ⟨fun v => ∫ t in (v : ℝ)..(v + 1), en t, 2 * (C₁ + C₂), by positivity, fun v =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hen0 t, fun t => ?_,
    fun a n hn => ?_⟩
  · set v : ℝ := (⌊t⌋ : ℝ) with hv
    have ht1 : v ≤ t := Int.floor_le t
    have ht2 : t ≤ v + 1 := (Int.lt_floor_add_one t).le
    set I := ∫ s in v..(v + 1), ‖ftg μ g s‖ with hI
    set I2 := ∫ s in v..(v + 1), ‖ftg μ g s‖ ^ 2 with hI2
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
    have hint : ∀ {f : ℝ → ℝ}, Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
      fun hf a b => hf.intervalIntegrable a b
    have hcs : I ^ 2 ≤ I2 := by
      have h0 : 0 ≤ ∫ s in v..(v + 1), (‖ftg μ g s‖ - I) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have h1 : ∫ s in v..(v + 1), (‖ftg μ g s‖ - I) ^ 2 = I2 - 2 * I * I + I ^ 2 := by
        have : ∀ s, (‖ftg μ g s‖ - I) ^ 2 = (‖ftg μ g s‖ ^ 2 - 2 * I * ‖ftg μ g s‖) + I ^ 2 :=
          fun s => by ring
        simp only [this]
        rw [intervalIntegral.integral_add (hint (by fun_prop) _ _) (hint (by fun_prop) _ _),
          intervalIntegral.integral_sub (hint (by fun_prop) _ _) (hint (by fun_prop) _ _),
          intervalIntegral.integral_const_mul]
        simp [hI, hI2]
      nlinarith
    have hpt : ∀ s ∈ Icc v (v + 1), ‖ft μ t‖ ^ 2 ≤ 2 * ‖ft μ s‖ ^ 2 + 2 * I2 := by
      intro s hs
      have h1 : ∫ x in s..t, ftg μ g x = ft μ t - ft μ s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_ft hD x)
          (hc2.intervalIntegrable _ _)
      have h2 : ‖ft μ t - ft μ s‖ ≤ I := by
        rw [← h1]
        refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
        have h3 : |∫ x in s..t, ‖ftg μ g x‖| ≤ ∫ x in v..(v + 1), ‖ftg μ g x‖ := by
          rcases le_total s t with hst | hst
          · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _)]
            exact intervalIntegral.integral_mono_interval hs.1 hst ht2
              (ae_of_all _ fun _ => norm_nonneg _) (hint hc2.norm _ _)
          · rw [intervalIntegral.integral_symm, abs_neg,
              abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _)]
            exact intervalIntegral.integral_mono_interval ht1 hst hs.2
              (ae_of_all _ fun _ => norm_nonneg _) (hint hc2.norm _ _)
        exact h3
      have h4 : ‖ft μ t‖ ≤ ‖ft μ s‖ + I := by
        calc ‖ft μ t‖ = ‖ft μ s + (ft μ t - ft μ s)‖ := by rw [add_sub_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      nlinarith [sq_nonneg (‖ft μ s‖ - I)]
    calc ‖ft μ t‖ ^ 2 = ∫ _s in v..(v + 1), ‖ft μ t‖ ^ 2 := by simp
      _ ≤ ∫ s in v..(v + 1), (2 * ‖ft μ s‖ ^ 2 + 2 * I2) :=
          intervalIntegral.integral_mono_on (by linarith) (hint (by fun_prop) _ _)
            (hint (by fun_prop) _ _) hpt
      _ = ∫ s in v..(v + 1), en s := by
          simp only [en, mul_add]
          rw [intervalIntegral.integral_add (hint (by fun_prop) _ _) (hint (by fun_prop) _ _),
            intervalIntegral.integral_add (hint (by fun_prop) _ _) (hint (by fun_prop) _ _),
            intervalIntegral.integral_const_mul 2 fun s => ‖ftg μ g s‖ ^ 2]
          simp [hI2]
  · have hint : ∀ {f : ℝ → ℝ}, Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
      fun hf a b => hf.intervalIntegrable a b
    have e1 : ∑ i ∈ Finset.range n, ∫ t in (((a + (i : ℤ) : ℤ)) : ℝ)..(((a + (i : ℤ) : ℤ) : ℝ) + 1), en t
        = ∫ t in (a : ℝ)..(a + n), en t := by
      have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := en)
        (a := fun i : ℕ => (a : ℝ) + i) (n := n) fun i _ => hint hen _ _
      simp only [Nat.cast_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; rw [add_assoc]
    rw [e1]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := hC₁ a n hn'
    have h2 := hC₂ a n hn'
    simp only [← ft_eq_ftg] at h1
    simp only [en]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint (by fun_prop) _ _) (hint (by fun_prop) _ _)]
    linarith

/-- **Transfer.** If `Y` lies in `[lo, hi]` on the event `E` and gives mass at most `κ` to every
interval of length `b ^ hi / (T log b)`, then `|F (T b ^ (-Y))| ^ 2` has mean at most
`C κ R ^ (1 - σ)` on `E`, where `R ≥ 1` bounds `T (hi - lo) log b`. -/
theorem exists_transfer {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D : ℝ}
    (hD : ∀ᵐ u ∂μ, |u| ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → ℝ) (_ : Measurable Y) (E : Set Ω) (_ : MeasurableSet E) (b T lo hi κ R : ℝ),
      1 < b → 0 < T → 0 ≤ lo → lo ≤ hi → (∀ ω ∈ E, lo ≤ Y ω ∧ Y ω ≤ hi) →
      (∀ x, P.real {ω | x ≤ Y ω ∧ Y ω ≤ x + b ^ hi / (T * Real.log b)} ≤ κ) →
      1 ≤ R → T * ((hi - lo) * Real.log b) ≤ R →
      ∫ ω in E, ‖ft μ (T * b ^ (-Y ω))‖ ^ 2 ∂P ≤ C * κ * R ^ (1 - σ) := by
  obtain ⟨sq, C, hC0, hsq0, hsq, hsum⟩ := exists_unit_sup hσ1 hμ hD
  refine ⟨C * 3, by positivity, ?_⟩
  intro Ω _ P _ Y hY E hE b T lo hi κ R hb hT hlo hlh hYE hκ hR hTR
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hκ0 : 0 ≤ κ := measureReal_nonneg.trans (hκ 0)
  set δ := b ^ hi / (T * Real.log b)
  set a : ℤ := ⌊T * b ^ (-hi)⌋ with ha
  have ha0 : 0 ≤ a := Int.floor_nonneg.2 (by positivity)
  have hab : T * b ^ (-hi) ≤ T * b ^ (-lo) := by
    gcongr
    exact hb.le
  set n : ℕ := (⌊T * b ^ (-lo)⌋ - a).toNat + 1 with hn
  have hnz : (n : ℤ) = ⌊T * b ^ (-lo)⌋ - a + 1 := by
    rw [hn]; push_cast
    rw [Int.toNat_of_nonneg (sub_nonneg.2 (Int.floor_le_floor hab))]
  -- the number of unit intervals
  have hnR : (n : ℝ) ≤ 3 * R := by
    have h1 : (n : ℝ) = (⌊T * b ^ (-lo)⌋ : ℝ) - a + 1 := by exact_mod_cast hnz
    have h2 := Int.floor_le (T * b ^ (-lo))
    have h3 := (Int.lt_floor_add_one (T * b ^ (-hi))).le
    have h4 : b ^ (-lo) - b ^ (-hi) ≤ (hi - lo) * Real.log b := by
      have h5 : b ^ (-hi) = b ^ (-lo) * b ^ (-(hi - lo)) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      have h6 : b ^ (-lo) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)
      have h7 : 1 - (hi - lo) * Real.log b ≤ b ^ (-(hi - lo)) := by
        rw [Real.rpow_def_of_pos hb0]
        have := Real.add_one_le_exp (Real.log b * -(hi - lo))
        linarith
      have h8 : b ^ (-(hi - lo)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)
      have h9 : 0 < b ^ (-lo) := Real.rpow_pos_of_pos hb0 _
      rw [h5]
      calc _ = b ^ (-lo) * (1 - b ^ (-(hi - lo))) := by ring
        _ ≤ 1 * (1 - b ^ (-(hi - lo))) := mul_le_mul_of_nonneg_right h6 (by linarith)
        _ ≤ _ := by linarith
    have h5 : T * b ^ (-lo) - T * b ^ (-hi) ≤ R := by
      rw [← mul_sub]; exact (mul_le_mul_of_nonneg_left h4 hT.le).trans hTR
    rw [← ha] at h3
    linarith
  -- one unit interval
  let S : ℕ → Set Ω := fun i => {ω | ω ∈ E ∧ ⌊T * b ^ (-Y ω)⌋ = a + i}
  have hfm : Measurable fun ω => T * b ^ (-Y ω) :=
    ((measurable_const.pow hY.neg)).const_mul T
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    hE.inter ((Int.measurable_floor.comp hfm) (measurableSet_singleton _))
  have hS : ∀ i, P.real (S i) ≤ κ := by
    intro i
    set w : ℝ := (a + i : ℤ) + 1 with hw
    have hw0 : 0 < w := by
      have : (0 : ℤ) ≤ a + i := by positivity
      have : (0 : ℝ) ≤ ((a + i : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    set x := Real.logb b (T / w) with hx
    have hbx : T * b ^ (-x) = w := by
      rw [Real.rpow_neg hb0.le, hx, Real.rpow_logb hb0 hb.ne' (by positivity)]
      field_simp
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (hκ x)
    obtain ⟨hω1, hω2⟩ := hω
    have h1 : T * b ^ (-Y ω) < w := by
      have := Int.lt_floor_add_one (T * b ^ (-Y ω)); rwa [hω2] at this
    have h2 : w - 1 ≤ T * b ^ (-Y ω) := by
      have := Int.floor_le (T * b ^ (-Y ω)); rw [hω2] at this; linarith
    have h3 : x < Y ω := by
      rw [← hbx] at h1
      have := (Real.rpow_lt_rpow_left_iff hb).1 (lt_of_mul_lt_mul_left h1 hT.le)
      linarith
    refine ⟨h3.le, ?_⟩
    have h4 : T * b ^ (-x) - T * b ^ (-Y ω) ≤ 1 := by linarith
    have h5 : b ^ (-hi) * ((Y ω - x) * Real.log b) ≤ b ^ (-x) - b ^ (-Y ω) := by
      have h6 : b ^ (-x) = b ^ (-Y ω) * b ^ (Y ω - x) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      have h7 : 1 + (Y ω - x) * Real.log b ≤ b ^ (Y ω - x) := by
        rw [Real.rpow_def_of_pos hb0]
        have := Real.add_one_le_exp (Real.log b * (Y ω - x))
        linarith
      have h8 : b ^ (-hi) ≤ b ^ (-Y ω) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg (hYE ω hω1).2)
      have h9 : 0 ≤ (Y ω - x) * Real.log b := mul_nonneg (by linarith) hlb.le
      rw [h6]
      calc _ ≤ b ^ (-Y ω) * ((Y ω - x) * Real.log b) := by gcongr
        _ ≤ b ^ (-Y ω) * (b ^ (Y ω - x) - 1) := by gcongr; linarith
        _ = _ := by ring
    have h6 : T * (b ^ (-hi) * ((Y ω - x) * Real.log b)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h5 hT.le).trans ?_
      rw [mul_sub]; exact h4
    have h7 : Y ω - x ≤ δ := by
      simp only [δ]
      rw [le_div_iff₀ (by positivity)]
      rw [Real.rpow_neg hb0.le] at h6
      have h8 : 0 < b ^ hi := Real.rpow_pos_of_pos hb0 _
      field_simp at h6
      linarith
    linarith
  -- pointwise bound
  have hpt : ∀ ω ∈ E, ‖ft μ (T * b ^ (-Y ω))‖ ^ 2
      ≤ ∑ i ∈ Finset.range n, (S i).indicator (fun _ => sq (a + i)) ω := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hYE ω hω
    have h3 : a ≤ ⌊T * b ^ (-Y ω)⌋ := Int.floor_le_floor (by
      gcongr
      exact hb.le)
    have h4 : ⌊T * b ^ (-Y ω)⌋ ≤ ⌊T * b ^ (-lo)⌋ := Int.floor_le_floor (by
      gcongr
      exact hb.le)
    set i := (⌊T * b ^ (-Y ω)⌋ - a).toNat with hi'
    have hiz : (i : ℤ) = ⌊T * b ^ (-Y ω)⌋ - a := Int.toNat_of_nonneg (by linarith)
    have hin : i ∈ Finset.range n := by
      rw [Finset.mem_range]; zify; rw [hiz, hnz]; linarith
    refine le_trans ?_ (Finset.single_le_sum (fun j _ =>
      indicator_nonneg (fun _ _ => hsq0 _) ω) hin)
    have hS' : ω ∈ S i := ⟨hω, by rw [hiz]; ring⟩
    rw [indicator_of_mem hS', hiz, add_sub_cancel]
    exact hsq _
  calc _ ≤ ∫ ω in E, ∑ i ∈ Finset.range n, (S i).indicator (fun _ => sq (a + i)) ω ∂P := by
        refine setIntegral_mono_on ?_ ?_ hE hpt
        · refine (Integrable.of_bound (((continuous_ft μ).measurable.comp hfm).norm.pow_const
            2).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)).integrableOn
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)
        · exact (integrable_finsetSum _ fun i _ =>
            (integrable_const _).indicator (hSm i)).integrableOn
    _ ≤ ∫ ω, ∑ i ∈ Finset.range n, (S i).indicator (fun _ => sq (a + i)) ω ∂P :=
        setIntegral_le_integral (integrable_finsetSum _ fun i _ =>
            (integrable_const _).indicator (hSm i)) (ae_of_all _ fun ω =>
              Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hsq0 _) ω)
    _ = ∑ i ∈ Finset.range n, P.real (S i) * sq (a + i) := by
        rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hSm i)]
        exact Finset.sum_congr rfl fun i _ => by
          rw [integral_indicator (hSm i), setIntegral_const, smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range n, κ * sq (a + i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hS i) (hsq0 _)
    _ ≤ κ * (C * (n : ℝ) ^ (1 - σ)) := by
        rw [← Finset.mul_sum]; gcongr; exact hsum a n (Nat.succ_pos _)
    _ ≤ κ * (C * (3 * R ^ (1 - σ))) := by
        gcongr
        calc (n : ℝ) ^ (1 - σ) ≤ (3 * R) ^ (1 - σ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hnR (by linarith)
          _ = 3 ^ (1 - σ) * R ^ (1 - σ) := Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 3 ^ (1 : ℝ) * R ^ (1 - σ) := by
              gcongr
              · norm_num
              · linarith
          _ = _ := by rw [Real.rpow_one]
    _ = _ := by ring

end

end EffectiveSelfSimilarNormality
