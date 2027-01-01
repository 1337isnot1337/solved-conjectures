import Conjectures.PlanarShortWindows.Range

/-! # The range: limits -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

lemma log_cast_top : Tendsto (fun i : ℕ => Real.log i) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The kernel at radius `√i (log i)^p`. -/
lemma al_sqrt (p : ℝ) : Tendsto (fun i : ℕ => al (√i * Real.log i ^ p) / Real.log i) atTop (𝓝 (κ / 2)) := by
  have h1 := ((loglogR.comp tendsto_natCast_atTop_atTop).const_mul (κ * p)).const_add (κ / 2)
    |>.add (log_cast_top.inv_tendsto_atTop.const_mul c₀)
  rw [mul_zero, mul_zero, add_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0] with i hi hl
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  simp only [Function.comp, Pi.inv_apply]
  unfold al
  rw [Real.log_mul (Real.sqrt_pos.2 hi0).ne' (Real.rpow_pos_of_pos hl _).ne', Real.log_sqrt hi0.le,
    Real.log_rpow hl]
  field_simp

lemma sqrt_log_top (p : ℝ) : Tendsto (fun i : ℕ => √i * Real.log i ^ p) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (-p) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (-p) (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x ^ (-p) / x ^ (1 / 2 : ℝ))⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    exact div_pos (Real.rpow_pos_of_pos this _) (Real.rpow_pos_of_pos (by linarith) _)
  refine (h2.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [log_cast_top.eventually_gt_atTop 0] with i hl
  simp only [Function.comp]
  rw [inv_div, Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow, div_inv_eq_mul]

lemma two_div_kappa : 2 / κ = π := by unfold κ; field_simp

/-- **The probability of no return**: `b_i log i → π`. -/
lemma bb_lim : Tendsto (fun i : ℕ => bb i * Real.log i) atTop (𝓝 π) := by
  have hk2 : κ / 2 ≠ 0 := by have := κ_pos; positivity
  have hLi := log_cast_top.inv_tendsto_atTop
  have key : Tendsto (fun i : ℕ => bb (i + 1) * Real.log i) atTop (𝓝 π) := by
    have hup : Tendsto (fun i : ℕ => (al (√i * Real.log i ^ (-1 : ℝ)) / Real.log i -
        eps (√i * Real.log i ^ (-1 : ℝ)) * (Real.log i)⁻¹)⁻¹ + 4 * (Real.log i)⁻¹) atTop (𝓝 π) := by
      have := (((al_sqrt (-1)).sub ((eps_tendsto (sqrt_log_top (-1))).mul hLi)).inv₀
        (by simpa using hk2)).add (hLi.const_mul 4)
      simpa [two_div_kappa] using this
    have hlo : Tendsto (fun i : ℕ => (al (√i * Real.log i ^ (1 : ℝ)) / Real.log i +
        eps (√i * Real.log i ^ (1 : ℝ)) * (Real.log i)⁻¹)⁻¹ - 4 * (Real.log i)⁻¹) atTop (𝓝 π) := by
      have := (((al_sqrt 1).add ((eps_tendsto (sqrt_log_top 1)).mul hLi)).inv₀
        (by simpa using hk2)).sub (hLi.const_mul 4)
      simpa [two_div_kappa] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0,
        (sqrt_log_top 1).eventually_ge_atTop 2,
        (al_tendsto.comp (sqrt_log_top 1)).eventually_gt_atTop 0] with i hi hl hs hal
      set s := √(i : ℝ) * Real.log i ^ (1 : ℝ) with hsdef
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hp : 0 < al s + eps s := add_pos_of_pos_of_nonneg hal (eps_nonneg (by linarith))
      have h1 := mul_le_mul_of_nonneg_right (bb_ge hs hp i) hl.le
      refine le_trans ?_ h1
      have h2 : (i : ℝ) / (s - 1) ^ 2 * Real.log i ≤ 4 * (Real.log i)⁻¹ := by
        have h3 : (s / 2) ^ 2 ≤ (s - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h4 : s ^ 2 = i * Real.log i ^ 2 := by
          rw [hsdef, Real.rpow_one, mul_pow, Real.sq_sqrt hi0.le]
        have h5 : 0 < (s / 2) ^ 2 := by positivity
        calc _ ≤ (i : ℝ) / (s / 2) ^ 2 * Real.log i := by gcongr
          _ = _ := by rw [div_pow, h4]; field_simp; norm_num
      have h6 : (al s / Real.log i + eps s * (Real.log i)⁻¹)⁻¹ = 1 / (al s + eps s) * Real.log i := by
        rw [← div_eq_mul_inv, ← add_div, inv_div]; ring
      rw [h6, sub_mul]; linarith
    · filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0,
        (sqrt_log_top (-1)).eventually_ge_atTop 2,
        (al_tendsto.comp (sqrt_log_top (-1))).eventually_gt_atTop 1,
        (eps_tendsto (sqrt_log_top (-1))).eventually_lt_const zero_lt_one] with i hi hl hs hal he
      set s := √(i : ℝ) * Real.log i ^ (-1 : ℝ) with hsdef
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hal' : 1 < al s := hal
      have hp : 0 < al s - eps s := by linarith
      have h1 := mul_le_mul_of_nonneg_right (bb_le hs hp (i := i) (by omega)) hl.le
      refine h1.trans ?_
      have h2 : (s + 1) ^ 2 / (i : ℝ) * Real.log i ≤ 4 * (Real.log i)⁻¹ := by
        have h3 : (s + 1) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h4 : s ^ 2 = i * (Real.log i)⁻¹ ^ 2 := by
          rw [hsdef, Real.rpow_neg_one, mul_pow, Real.sq_sqrt hi0.le]
        calc _ ≤ (2 * s) ^ 2 / (i : ℝ) * Real.log i := by gcongr
          _ = _ := by rw [mul_pow, h4]; field_simp; norm_num
      have h6 : (al s / Real.log i - eps s * (Real.log i)⁻¹)⁻¹ = 1 / (al s - eps s) * Real.log i := by
        rw [← div_eq_mul_inv, ← sub_div, inv_div]; ring
      rw [h6, add_mul]; linarith
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdiff : Tendsto (fun i : ℕ => bb (i + 1) * (Real.log ((i + 1 : ℕ) : ℝ) - Real.log i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
      exact mul_nonneg (bb_nonneg _) (sub_nonneg.2 (Real.log_le_log hi0 (by push_cast; linarith)))
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
      have h1 : Real.log ((i + 1 : ℕ) : ℝ) - Real.log i ≤ 1 / i := by
        rw [← Real.log_div (by positivity) hi0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        push_cast; field_simp; ring
      have h2 : 0 ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log i :=
        sub_nonneg.2 (Real.log_le_log hi0 (by push_cast; linarith))
      exact (mul_le_of_le_one_left h2 (bb_le_one _)).trans h1
  have := key.add hdiff
  rw [add_zero] at this
  exact this.congr fun i => by ring

/-- The cutoff `⌊m / log³ m⌋`. -/
noncomputable def qq (m : ℕ) : ℕ := ⌊(m : ℝ) / Real.log m ^ 3⌋₊

lemma qq_top : Tendsto (fun m : ℕ => (m : ℝ) / Real.log m ^ 3) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    refine this.congr fun x => ?_
    rw [Real.rpow_one]; norm_cast
  have h2 : Tendsto (fun x : ℝ => (Real.log x ^ 3 / x)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    exact div_pos (pow_pos this 3) (by linarith)
  exact (h2.comp tendsto_natCast_atTop_atTop).congr fun i => by simp [Function.comp]

lemma bq_lim : Tendsto (fun m : ℕ => bb (qq m) * Real.log m) atTop (𝓝 π) := by
  have hq : Tendsto qq atTop atTop := tendsto_nat_floor_atTop.comp qq_top
  have h1 := bb_lim.comp hq
  -- `log q / log m → 1`
  have h2 : Tendsto (fun m : ℕ => Real.log (qq m) / Real.log m) atTop (𝓝 1) := by
    have hlo : Tendsto (fun m : ℕ => 1 - 3 * (Real.log (Real.log m) / Real.log m) -
        Real.log 2 * (Real.log m)⁻¹) atTop (𝓝 1) := by
      have := (((loglogR.comp tendsto_natCast_atTop_atTop).const_mul 3).const_sub 1).sub
        (log_cast_top.inv_tendsto_atTop.const_mul (Real.log 2))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0,
        qq_top.eventually_ge_atTop 2] with m hm hl hq2
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have h3 : (m : ℝ) / Real.log m ^ 3 / 2 ≤ qq m := by
        have := Nat.lt_floor_add_one ((m : ℝ) / Real.log m ^ 3); unfold qq; linarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div hm0.ne' (by positivity), Real.log_pow] at h4
      rw [le_div_iff₀ hl]
      refine le_trans (le_of_eq ?_) h4
      push_cast; field_simp
    · filter_upwards [eventually_ge_atTop 3, log_cast_top.eventually_ge_atTop 1,
        qq_top.eventually_ge_atTop 2] with m hm hl hq2
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_one (by linarith)]
      have h3 : (qq m : ℝ) ≤ m := (Nat.floor_le (by positivity)).trans
        (div_le_self hm0.le (one_le_pow₀ hl))
      have h4 : 1 ≤ qq m := Nat.le_floor (by push_cast; linarith)
      exact Real.log_le_log (by exact_mod_cast h4) h3
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [log_cast_top.eventually_gt_atTop 0, hq.eventually_ge_atTop 2] with m hl hq2
  have : Real.log (qq m) ≠ 0 := (Real.log_pos (by exact_mod_cast hq2)).ne'
  simp only [Function.comp, Pi.div_apply]
  field_simp

/-- The scale `m / log m` of the range. -/
lemma ER_lim : Tendsto (fun m : ℕ => ER m * (Real.log m / m)) atTop (𝓝 π) := by
  have hLi := log_cast_top.inv_tendsto_atTop
  have hmi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlo : Tendsto (fun m : ℕ => bb m * Real.log m) atTop (𝓝 π) := bb_lim
  have hup : Tendsto (fun m : ℕ => bb (qq m) * Real.log m * (1 + (m : ℝ)⁻¹) + (Real.log m)⁻¹ ^ 2) atTop (𝓝 π) := by
    have := (bq_lim.mul (hmi.const_add 1)).add (hLi.pow 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0] with m hm hl
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 : (m : ℝ) * bb m ≤ ER m := by
      rw [ER_eq]
      have := Finset.card_nsmul_le_sum (Finset.range (m + 1)) bb (bb m) fun i hi =>
        bb_anti (by have := Finset.mem_range.1 hi; omega)
      rw [Finset.card_range, nsmul_eq_mul] at this; push_cast at this
      linarith [bb_nonneg m]
    calc bb m * Real.log m = (m * bb m) * (Real.log m / m) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0] with m hm hl
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 : ER m ≤ (m + 1) * bb (qq m) + qq m := by
      rw [ER_eq]
      have h2 : ∀ i ∈ Finset.range (m + 1), bb i ≤ bb (qq m) + if i < qq m then 1 else 0 := by
        intro i _
        split_ifs with h
        · linarith [bb_le_one i, bb_nonneg (qq m)]
        · rw [add_zero]; exact bb_anti (not_lt.1 h)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_boole]
      have h5 : ((Finset.range (m + 1)).filter (· < qq m)).card ≤ qq m := by
        calc _ ≤ (Finset.range (qq m)).card := Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2
          _ = _ := Finset.card_range _
      have h5' : (((Finset.range (m + 1)).filter (· < qq m)).card : ℝ) ≤ qq m := by exact_mod_cast h5
      push_cast; linarith
    have h3 : (qq m : ℝ) ≤ m / Real.log m ^ 3 := Nat.floor_le (by positivity)
    calc ER m * (Real.log m / m) ≤ ((m + 1) * bb (qq m) + m / Real.log m ^ 3) * (Real.log m / m) := by
          gcongr; linarith
      _ = _ := by field_simp

lemma card_int (m q : ℕ) : Integrable (fun η => ((rng m η).card : ℝ) ^ q) W :=
  int_rng m fun V => (V.card : ℝ) ^ q

/-- The mean squared error of `R log m / (π m)` tends to zero. -/
lemma mse_lim : Tendsto (fun m : ℕ => ∫ η, (((rng m η).card : ℝ) * (Real.log m / (π * m)) - 1) ^ 2 ∂W)
    atTop (𝓝 0) := by
  have hLi := log_cast_top.inv_tendsto_atTop
  have hmi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hE := ER_lim.const_mul (π⁻¹)
  have hup : Tendsto (fun m : ℕ => π⁻¹ ^ 2 * ((bb (qq m) * Real.log m) ^ 2 * ((1 + (m : ℝ)⁻¹) * (1 + 2 * (m : ℝ)⁻¹)) +
      4 * (Real.log m)⁻¹ * (1 + (m : ℝ)⁻¹)) - 2 * (π⁻¹ * (ER m * (Real.log m / m))) + 1) atTop (𝓝 0) := by
    have h1 := (((bq_lim.pow 2).mul ((hmi.const_add 1).mul ((hmi.const_mul 2).const_add 1))).add
      ((hLi.const_mul 4).mul (hmi.const_add 1))).const_mul (π⁻¹ ^ 2)
    have h2 := (h1.sub (hE.const_mul 2)).add_const 1
    refine h2.trans (le_of_eq ?_)
    congr 1; field_simp; ring
  refine squeeze_zero' (Eventually.of_forall fun m => integral_nonneg fun _ => sq_nonneg _) ?_ hup
  filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0] with m hm hl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : Integrable (fun η => ((rng m η).card : ℝ)) W := int_rng m fun V => (V.card : ℝ)
  set a := Real.log m / (π * m) with ha
  have e : ∫ η, (((rng m η).card : ℝ) * a - 1) ^ 2 ∂W =
      a ^ 2 * ∫ η, ((rng m η).card : ℝ) ^ 2 ∂W - 2 * a * ER m + 1 := by
    have e1 : ∀ η, (((rng m η).card : ℝ) * a - 1) ^ 2 =
        a ^ 2 * ((rng m η).card : ℝ) ^ 2 - 2 * a * ((rng m η).card : ℝ) + 1 := fun η => by ring
    simp only [e1]
    have i1 : Integrable (fun η => a ^ 2 * ((rng m η).card : ℝ) ^ 2) W := (card_int m 2).const_mul _
    have i2 : Integrable (fun η => 2 * a * ((rng m η).card : ℝ)) W := h1.const_mul _
    have i3 : Integrable (fun η => a ^ 2 * ((rng m η).card : ℝ) ^ 2 - 2 * a * ((rng m η).card : ℝ)) W := i1.sub i2
    rw [integral_add i3 (integrable_const 1), integral_sub i1 i2, integral_const_mul, integral_const_mul]
    simp [ER]
  rw [e]
  have h2 := ER2_le m (qq m)
  have h3 : (qq m : ℝ) ≤ m / Real.log m ^ 3 := Nat.floor_le (by positivity)
  have h4 : a ^ 2 * ∫ η, ((rng m η).card : ℝ) ^ 2 ∂W ≤
      a ^ 2 * (bb (qq m) ^ 2 * ((m + 1) * (m + 2)) + 4 * (m / Real.log m ^ 3) * (m + 1)) := by
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg a)
    gcongr
  have h5 : a ^ 2 * (bb (qq m) ^ 2 * ((m + 1) * (m + 2)) + 4 * (m / Real.log m ^ 3) * (m + 1)) =
      π⁻¹ ^ 2 * ((bb (qq m) * Real.log m) ^ 2 * ((1 + (m : ℝ)⁻¹) * (1 + 2 * (m : ℝ)⁻¹)) +
      4 * (Real.log m)⁻¹ * (1 + (m : ℝ)⁻¹)) := by rw [ha]; field_simp
  have h6 : 2 * a * ER m = 2 * (π⁻¹ * (ER m * (Real.log m / m))) := by rw [ha]; field_simp
  rw [h6, ← h5]; linarith

/-- Chebyshev's inequality for functions of finitely many steps. -/
lemma cheb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (h0 : ∀ ω, 0 ≤ f ω) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ f ω} ≤ (∫ ω, f ω ∂μ) / ε := by
  rw [le_div_iff₀ hε, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hf ε

/-- **The law of large numbers for the range.** -/
lemma range_law {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => Pr {η | ε ≤ |((rng m η).card : ℝ) * (Real.log m / (π * m)) - 1|}) atTop (𝓝 0) := by
  have h := mse_lim.div_const (ε ^ 2)
  rw [zero_div] at h
  refine squeeze_zero (fun m => Pr_nonneg _) (fun m => ?_) h
  refine le_trans (Pr_mono fun η hη => ?_) (cheb (int_rng m fun V =>
    ((V.card : ℝ) * (Real.log m / (π * m)) - 1) ^ 2) (fun _ => sq_nonneg _) (by positivity : 0 < ε ^ 2))
  have : ε ≤ |((rng m η).card : ℝ) * (Real.log m / (π * m)) - 1| := hη
  change ε ^ 2 ≤ _
  rw [← sq_abs (_ - 1)]; exact pow_le_pow_left₀ hε.le this 2

/-- Uniform bounds for the normalized moments. -/
lemma moment_lim (q : ℕ) : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
    ∫ η, (((rng m η).card : ℝ) * (Real.log m / (π * m))) ^ q ∂W ≤ C := by
  obtain ⟨C, hC, h⟩ := moment_bound q
  refine ⟨C * 4 ^ q, ?_⟩
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) / Real.log m) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ qq_top
    filter_upwards [log_cast_top.eventually_ge_atTop 1] with m hl
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (le_self_pow₀ hl (by norm_num))
  filter_upwards [eventually_ge_atTop 2, log_cast_top.eventually_gt_atTop 0,
    ER_lim.eventually_lt_const (show π < 3 / 2 * π by linarith [Real.pi_pos]),
    h1.eventually_ge_atTop 1] with m hm hl hER h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  set x := π * m / Real.log m with hx
  have hx1 : 2 ≤ x := by
    have : x = π * (m / Real.log m) := by rw [hx]; ring
    rw [this]; nlinarith
  set a := ⌈3 * x⌉₊ with ha
  have ha1 : 3 * x ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ 4 * x := by have := Nat.ceil_lt_add_one (show 0 ≤ 3 * x by linarith); linarith
  have ha3 : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hER' : ER m ≤ 3 / 2 * x := by
    have : ER m = ER m * (Real.log m / m) * (m / Real.log m) := by field_simp
    rw [this, show 3 / 2 * x = 3 / 2 * π * (m / Real.log m) by rw [hx]; ring]
    gcongr
  have hP : Pr {η | a ≤ (rng m η).card} ≤ 1 / 2 := by
    have h3 := cheb (μ := W) (f := fun η => ((rng m η).card : ℝ)) (int_rng m fun V => (V.card : ℝ))
      (fun _ => Nat.cast_nonneg _) (show 0 < 3 * x by linarith)
    refine (Pr_mono fun η hη => ?_).trans (h3.trans ?_)
    · have : (a : ℝ) ≤ (rng m η).card := by exact_mod_cast hη
      exact ha1.trans this
    · rw [div_le_iff₀ (by linarith)]; change ER m ≤ _; linarith
  have h4 := h m a ha3 hP
  have e : ∀ η, (((rng m η).card : ℝ) * (Real.log m / (π * m))) ^ q = ((rng m η).card : ℝ) ^ q * (x⁻¹) ^ q := by
    intro η; rw [mul_pow, hx, inv_div]
  simp only [e]
  rw [integral_mul_const]
  calc _ ≤ C * (a : ℝ) ^ q * (x⁻¹) ^ q := by gcongr
    _ ≤ C * (4 * x) ^ q * (x⁻¹) ^ q := by gcongr
    _ = C * 4 ^ q := by rw [mul_pow, mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow, mul_one]

end PlanarShortWindows
