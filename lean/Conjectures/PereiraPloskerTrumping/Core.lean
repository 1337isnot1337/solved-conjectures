module

public import Conjectures.PereiraPloskerTrumping.Rounding

/-! # Existence of an integral positive multiplier -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {J : Type*}

/-- For a fine enough grid the generating function of the rounded cumulative sums is positive on
the closed unit interval and has summable coefficients. -/
lemma exists_grid [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J)
    (ha0 : 0 < a j₀) (hl0 : lam j₀ = 0) {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → η ≤ lam j)
    (hg : ∀ u > 0, 0 < ∑' j, a j * Real.exp (-u * lam j))
    (hint : IntegrableOn (cum a lam) (Ici 0)) (hI : 0 < ∫ t in Ici (0 : ℝ), cum a lam t) :
    ∃ δ > 0, (Summable fun n => |grid a lam δ n|) ∧
      ∀ w ∈ Icc (0 : ℝ) 1, 0 < ∑' n, grid a lam δ n * w ^ n := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    by_cases h : j = j₀
    · rw [h, hl0]
    · exact hη.le.trans (hl j h)
  set V := ∑' j, |a j| with hV
  have hV0 : 0 ≤ V := tsum_nonneg fun _ => abs_nonneg _
  -- the cutoff for large frequencies
  obtain ⟨T, hT0, hT⟩ : ∃ T > 0, Real.exp (-η * T) * (a j₀ + V) < a j₀ := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-η * T) * (a j₀ + V)) atTop (𝓝 (0 * (a j₀ + V))) := by
      refine Tendsto.mul_const _ (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [zero_mul] at h1
    obtain ⟨T, h2, h3⟩ := ((h1.eventually (gt_mem_nhds ha0)).and (eventually_gt_atTop 0)).exists
    exact ⟨T, h3, h2⟩
  -- minimum on the compact part
  set G : ℝ → ℝ := fun u => ∫ t in Ici (0 : ℝ), Real.exp (-u * t) * cum a lam t with hG
  have hmeas := measurable_cum ha lam
  have hexp1 : ∀ u : ℝ, 0 ≤ u → ∀ t ∈ Ici (0 : ℝ), Real.exp (-u * t) ≤ 1 := fun u hu t ht =>
    Real.exp_le_one_iff.2 (by nlinarith [mem_Ici.1 ht])
  have hGc : ContinuousOn G (Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun t => |cum a lam t|)
      (fun u _ => ((by fun_prop : Measurable fun t : ℝ => Real.exp (-u * t)).mul
        hmeas).aestronglyMeasurable) (fun u hu => ?_) hint.abs
      (Eventually.of_forall fun t => by fun_prop)
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hexp1 u hu.1 t ht)
  have hGpos : ∀ u ∈ Icc (0 : ℝ) T, 0 < G u := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]; simpa [hG] using hI
    · simp only [hG]
      rw [integral_Ici_eq_integral_Ioi, integral_exp_cum ha hlam h]
      exact div_pos (hg u h) h
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT0.le) hGc
  have hc := hGpos u₀ hu₀
  -- choose the grid
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * η * V / G u₀)
  have hK1 : 0 < K + 1 := Nat.succ_pos K
  have hKR : (0 : ℝ) < K + 1 := by positivity
  set δ := η / (K + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδK : δ * (K + 1) = η := by rw [hδdef]; field_simp
  have hsmall : 2 * δ * V < G u₀ := by
    rw [div_lt_iff₀ hc] at hK
    have : 2 * δ * V * (K + 1) < G u₀ * (K + 1) := by
      calc 2 * δ * V * (K + 1) = 2 * (δ * (K + 1)) * V := by ring
        _ = 2 * η * V := by rw [hδK]
        _ < _ := by nlinarith
    exact lt_of_mul_lt_mul_right this hKR.le
  obtain ⟨hdi, hdle⟩ := cum_sub_rcum_integrable ha lam hδ
  have hri : IntegrableOn (rcum a lam δ) (Ici 0) := by
    have := hint.sub hdi
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp
  have hsum : Summable fun n => |grid a lam δ n| := by
    have h := step_integral hδ (fun n => |grid a lam δ n|) 0 (by
      refine hri.abs.congr (Eventually.of_forall fun t => ?_)
      simp [rcum])
    simpa using h.summable
  refine ⟨δ, hδ, hsum, fun w hw => ?_⟩
  have hsw : Summable fun n => grid a lam δ n * w ^ n := by
    refine Summable.of_norm_bounded hsum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw.1 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1 hw.2)
  rcases lt_or_ge w (Real.exp (-δ * T)) with hlt | hge
  · -- small w : large frequencies
    have hw1 : w < 1 := hlt.trans_le (Real.exp_le_one_iff.2 (by nlinarith))
    have hwK : w ^ (K + 1) * (a j₀ + V) < a j₀ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hT
      calc w ^ (K + 1) ≤ Real.exp (-δ * T) ^ (K + 1) := pow_le_pow_left₀ hw.1 hlt.le _
        _ = Real.exp (-η * T) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [← hδK]; ring
    have hgr : ∀ n < K + 1, grid a lam δ n = a j₀ := by
      intro n hn
      have hn1 : ((n : ℝ) + 1) * δ ≤ η := by
        have : (n : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hn
        rw [← hδK, mul_comm δ]; exact mul_le_mul_of_nonneg_right this hδ.le
      unfold grid
      rw [tsum_eq_single j₀]
      · rw [hl0, ite_eq_left (by positivity), ite_eq_left (by positivity), max_sub_max]
      · intro j hj
        have := hl j hj
        rw [ite_eq_right (by push Not; nlinarith), ite_eq_right (by push Not; linarith), sub_zero]
    rw [← hsw.sum_add_tsum_nat_add (K + 1)]
    have h1 : ∑ i ∈ Finset.range (K + 1), grid a lam δ i * w ^ i =
        a j₀ * ((1 - w ^ (K + 1)) / (1 - w)) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hgr i (Finset.mem_range.1 hi)], ← Finset.mul_sum,
        geom_sum_eq hw1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have h2 : |∑' i, grid a lam δ (i + (K + 1)) * w ^ (i + (K + 1))| ≤
        V * w ^ (K + 1) * (1 - w)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hw.1 hw1, ← tsum_mul_left]
      refine abs_tsum_le ((summable_geometric_of_lt_one hw.1 hw1).mul_left _) fun i => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hw.1 _), pow_add]
      calc _ ≤ V * (w ^ i * w ^ (K + 1)) :=
            mul_le_mul_of_nonneg_right (abs_grid_le ha lam δ _) (by have := hw.1; positivity)
        _ = _ := by ring
    have h3 : 0 < 1 - w := by linarith
    have h4 := (abs_le.1 h2).1
    have h5 : 0 < (a j₀ - w ^ (K + 1) * (a j₀ + V)) * (1 - w)⁻¹ :=
      mul_pos (by linarith) (inv_pos.2 h3)
    rw [h1, div_eq_mul_inv]
    nlinarith
  · -- w = exp (-u δ) with u in the compact range
    have hw0 : 0 < w := (Real.exp_pos _).trans_le hge
    set u := -Real.log w / δ with hu
    have huδ : -u * δ = Real.log w := by rw [hu]; field_simp
    have hu0 : 0 ≤ u := div_nonneg (neg_nonneg.2 (Real.log_nonpos hw.1 hw.2)) hδ.le
    have huT : u ≤ T := by
      rw [hu, div_le_iff₀ hδ]
      have := (Real.le_log_iff_exp_le hw0).2 hge
      linarith
    have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-u * t) * grid a lam δ ⌊t / δ⌋₊) (Ici 0) := by
      refine Integrable.mono hri (((by fun_prop : Measurable fun t : ℝ => Real.exp (-u * t)).mul
        (measurable_rcum a lam δ)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hexp1 u hu0 t ht)
    have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-u * t) * cum a lam t) (Ici 0) := by
      refine Integrable.mono hint (((by fun_prop : Measurable fun t : ℝ => Real.exp (-u * t)).mul
        hmeas).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hexp1 u hu0 t ht)
    have h := step_integral hδ (grid a lam δ) u hint2
    rw [huδ, Real.exp_log hw0] at h
    rw [h.tsum_eq]
    refine div_pos ?_ ?_
    · have h1 : G u - ∫ t in Ici (0 : ℝ), Real.exp (-u * t) * grid a lam δ ⌊t / δ⌋₊ ≤
          2 * δ * V := by
        refine le_trans (le_of_eq (integral_sub hint1 hint2).symm) (le_trans ?_ hdle)
        refine setIntegral_mono_on (hint1.sub hint2) hdi measurableSet_Ici fun t ht => ?_
        obtain ⟨h1, h2⟩ := floor_bounds hδ ht
        have h3 := sub_nonneg.2 (grid_le_cum ha lam h1 h2)
        rw [← mul_sub]
        exact mul_le_of_le_one_left h3 (hexp1 u hu0 t ht)
      have h2 : G u₀ ≤ G u := hmin ⟨hu0, huT⟩
      linarith
    · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
      exact intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable
        (by fun_prop) _ _) (fun t => Real.exp_pos _) hδ

/-- **Existence of integral multipliers**, with the smallest exponent moved to zero. -/
lemma exists_multiplier_zero [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J)
    (ha0 : 0 < a j₀) (hl0 : lam j₀ = 0) {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → η ≤ lam j)
    (hg : ∀ u > 0, 0 < ∑' j, a j * Real.exp (-u * lam j))
    (hint : IntegrableOn (cum a lam) (Ici 0)) (hI : 0 < ∫ t in Ici (0 : ℝ), cum a lam t) :
    ∃ δ > 0, ∃ m : ℕ → ℕ, m 0 = 1 ∧ (∀ n, 0 < m n) ∧
      (Summable fun n => (m n : ℝ) * Real.exp (-(n * δ))) ∧
      ∀ t, 0 ≤ ∑' n, (m n : ℝ) * Real.exp (-(n * δ)) * cum a lam (t - n * δ) := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    by_cases h : j = j₀
    · rw [h, hl0]
    · exact hη.le.trans (hl j h)
  obtain ⟨δ, hδ, hs, hpos⟩ := exists_grid ha j₀ ha0 hl0 hη hl hg hint hI
  obtain ⟨B, hB, hB0, hBs, hBA⟩ := positive_multiplier _ hs hpos
  obtain ⟨L, m, hL, hDs, hm0, hm, hD⟩ := integer_multiplicities B hB hB0 hBs
    (R := Real.exp δ) (Real.one_lt_exp_iff.2 hδ)
  have hexp : ∀ n : ℕ, (Real.exp δ)⁻¹ ^ n = Real.exp (-(n * δ)) := fun n => by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  simp only [hexp] at hD
  refine ⟨δ, hδ, m, hm0, hm, ?_, fun t => ?_⟩
  · unfold L1 at hDs
    simp only [hD] at hDs
    exact hDs.of_abs
  · have hz : ∀ s < 0, cum a lam s = 0 := fun s hs => cum_eq_zero (fun j _ => hlam j) hs
    rcases lt_or_ge t 0 with ht | ht
    · refine tsum_nonneg fun n => ?_
      rw [hz _ (by nlinarith [show (0 : ℝ) ≤ n * δ by positivity]), mul_zero]
    · obtain ⟨h1, h2⟩ := floor_bounds hδ ht
      set N := ⌊t / δ⌋₊
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · have h3 : 0 ≤ PowerSeries.coeff N (PowerSeries.mk (grid a lam δ) * B * L) := hBA.mul hL N
        rw [mul_assoc, mul_comm, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
        refine h3.trans (Finset.sum_le_sum fun n hn => ?_)
        rw [hD, PowerSeries.coeff_mk]
        refine mul_le_mul_of_nonneg_left (grid_le_cum ha lam ?_ ?_) (by positivity)
        · rw [Nat.cast_sub (by have := Finset.mem_range.1 hn; omega)]; linarith
        · rw [Nat.cast_sub (by have := Finset.mem_range.1 hn; omega)]; linarith
      · intro n hn
        have h3 : (N : ℝ) + 1 ≤ n := by exact_mod_cast not_lt.1 (fun h => hn (Finset.mem_range.2 h))
        rw [hz _ (by nlinarith), mul_zero]

lemma cum_shift (a lam : J → ℝ) (c t : ℝ) :
    cum a (fun j => lam j - c) t = cum a lam (t + c) := by
  unfold cum; refine tsum_congr fun j => ?_; simp only [sub_le_iff_le_add]

/-- **Existence of integral multipliers.** -/
theorem exists_multiplier [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J)
    (ha0 : 0 < a j₀) {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → lam j₀ + η ≤ lam j)
    (hg : ∀ u > 0, 0 < ∑' j, a j * Real.exp (-u * lam j))
    (hint : Integrable (cum a lam)) (hI : 0 < ∫ t, cum a lam t) :
    ∃ δ > 0, ∃ m : ℕ → ℕ, m 0 = 1 ∧ (∀ n, 0 < m n) ∧
      (Summable fun n => (m n : ℝ) * Real.exp (-(n * δ))) ∧
      ∀ t, 0 ≤ ∑' n, (m n : ℝ) * Real.exp (-(n * δ)) * cum a lam (t - n * δ) := by
  set lam' : J → ℝ := fun j => lam j - lam j₀ with hlam'
  have hc : cum a lam' = fun t => cum a lam (t + lam j₀) := by
    funext t; exact cum_shift a lam _ t
  have h0 : ∀ t < 0, cum a lam' t = 0 := fun t ht => cum_eq_zero (c := 0) (fun j _ => by
    by_cases h : j = j₀
    · simp [hlam', h]
    · have := hl j h; simp only [hlam']; linarith) ht
  have hint' : Integrable (cum a lam') := by rw [hc]; exact hint.comp_add_right _
  have hI' : 0 < ∫ t in Ici (0 : ℝ), cum a lam' t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => h0 t (by simpa using ht)), hc,
      integral_add_right_eq_self (cum a lam)]
    exact hI
  obtain ⟨δ, hδ, m, h1, h2, h3, h4⟩ := exists_multiplier_zero ha j₀ ha0 (lam := lam')
    (by simp [hlam']) hη (fun j hj => by have := hl j hj; simp only [hlam']; linarith)
    (fun u hu => by
      have e : ∀ j, a j * Real.exp (-u * lam' j) =
          Real.exp (u * lam j₀) * (a j * Real.exp (-u * lam j)) := fun j => by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; simp only [hlam']; ring
      simp only [e]
      rw [tsum_mul_left]
      exact mul_pos (Real.exp_pos _) (hg u hu)) hint'.integrableOn hI'
  refine ⟨δ, hδ, m, h1, h2, h3, fun t => ?_⟩
  have := h4 (t - lam j₀)
  rw [hc] at this
  refine this.trans_eq (tsum_congr fun n => ?_)
  dsimp only
  rw [show t - lam j₀ - n * δ + lam j₀ = t - n * δ by ring]

end PereiraPloskerTrumping
