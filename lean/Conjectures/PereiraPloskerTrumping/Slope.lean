module

public import Conjectures.PereiraPloskerTrumping.Dirichlet

/-! # The catalyst criterion for vectors with a finite boundary slope

No entropy is assumed finite.  The hypothesis is that the difference of power sums has a finite
right derivative at one. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {ι κ J : Type*}

/-- The sum of the entries that are at least `e^{-t}`. -/
noncomputable def headSum (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, if Real.exp (-t) ≤ x i then x i else 0

lemma summable_head {x : ι → ℝ} (h : IsProb x) (t : ℝ) :
    Summable fun i => if Real.exp (-t) ≤ x i then x i else 0 := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h.2.summable
  · split_ifs
    exacts [h.1 i, le_rfl]
  · split_ifs
    exacts [le_rfl, h.1 i]

lemma cum_mass_eq {x : ι → ℝ} {y : κ → ℝ} (hx : IsProb x) (hy : IsProb y) (t : ℝ) :
    cum (mass x y) (expo x y) t = headSum y t - headSum x t := by
  have h := diff_hasSum hx hy (fun p => if Real.exp (-t) ≤ p then p else 0) (by simp)
    (summable_head hx t) (summable_head hy t)
  unfold headSum
  rw [← h.tsum_eq, cum]
  refine tsum_congr fun w => ?_
  have : expo x y w ≤ t ↔ Real.exp (-t) ≤ w.1 := by
    rw [expo, ← Real.le_log_iff_exp_le w.2.1, neg_le]
  simp only [this, mass]
  split_ifs <;> ring

/-- The integral of a cumulative sum is the slope of its transform at zero. -/
lemma integral_cum_of_slope [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|)
    (hlam : ∀ j, 0 ≤ lam j) (hint : IntegrableOn (cum a lam) (Ioi 0)) {d : ℝ}
    (hd : Tendsto (fun u => (∑' j, a j * Real.exp (-u * lam j)) / u) (𝓝[>] 0) (𝓝 d)) :
    Integrable (cum a lam) ∧ ∫ t, cum a lam t = d := by
  have hz : ∀ t < 0, cum a lam t = 0 := fun t ht => cum_eq_zero (fun j _ => hlam j) ht
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset (s := Ici 0) fun t ht => ?_).1
      ((integrableOn_Ici_iff_integrableOn_Ioi).2 hint)
    by_contra h; exact ht (hz t (by simpa using h))
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)
      (fun t ht => hz t (by simpa using ht)), integral_Ici_eq_integral_Ioi]
    refine tendsto_nhds_unique (f := fun u : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-u * t) * cum a lam t) (l := 𝓝[>] 0) ?_ ?_
    · refine tendsto_integral_filter_of_dominated_convergence (fun t => |cum a lam t|)
        (Eventually.of_forall fun u => ((by fun_prop : Measurable fun t : ℝ => Real.exp (-u * t)).mul
          (measurable_cum ha _)).aestronglyMeasurable) ?_ hint.abs ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
          (by nlinarith [mem_Ioi.1 hu, mem_Ioi.1 ht]))
      · refine Eventually.of_forall fun t => ?_
        have : Continuous fun u : ℝ => Real.exp (-u * t) * cum a lam t := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [integral_exp_cum ha hlam hu]

/-- A nonnegative continuous function whose Laplace transform stays bounded near zero is
integrable. -/
lemma integrableOn_of_lap_le {F : ℝ → ℝ} (hFc : Continuous F) (hF0 : ∀ t, 0 ≤ F t) {V : ℝ}
    (hFb : ∀ t, |F t| ≤ V) {C : ℝ} (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), lap F 0 u ≤ C) :
    IntegrableOn F (Ioi 0) := by
  have hnn : ∀ u t : ℝ, 0 ≤ t ^ 0 * Real.exp (-(u * t)) * F t := fun u t => by
    have := hF0 t; rw [pow_zero]; positivity
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun T : ℝ => T)
    C 0 (fun T => (hFc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_of_le hT]
  simp only [Real.norm_of_nonneg (hF0 _)]
  have h1 : Tendsto (fun u : ℝ => Real.exp (u * T) * C) (𝓝[>] 0) (𝓝 C) := by
    have : Continuous fun u : ℝ => Real.exp (u * T) * C := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, h] with u hu hC
  have hu : 0 < u := hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _))
  have hi := (lap_integrable hFc.measurable hFb 0 hu).const_mul (Real.exp (u * T))
  unfold lap
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall fun t =>
    mul_nonneg (Real.exp_nonneg _) (hnn u t)) (Eventually.of_forall fun t (ht : t ∈ Ioc 0 T) => ht.1))
  refine setIntegral_mono_on ((hFc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (IntegrableOn.mono_set hi fun t ht => ht.1) measurableSet_Ioc fun t ht => ?_
  rw [pow_zero, one_mul, ← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (hF0 t) (Real.one_le_exp ?_)
  nlinarith [ht.2]

/-- A catalyst forces the cumulative sum of the difference to be integrable. -/
theorem catalyst_integrable [Countable ι] [Countable κ] {x : ι → ℝ} {y : κ → ℝ} {c : ℕ → ℝ}
    (hx : IsProb x) (hy : IsProb y) {d : ℝ}
    (hd : Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0) (𝓝 d))
    (hne : ¬ SamePositive x y) (hc : IsProb c) (hmaj : Majorized (tensor x c) (tensor y c)) :
    IntegrableOn (cum (mass x y) (expo x y)) (Ioi 0) := by
  have := countable_diff hx hy
  have ha := mass_summable hx hy
  have hlam := expo_nonneg hx hy
  have hX := hx.tensor hc
  have hY := hy.tensor hc
  have hstrict := (catalyst_necessity_of_slope hx hy hd hne hc hmaj).2
  have hphi := (majorized_iff_phi hX.1 hY.1 hX.2.summable hY.2.summable
    (by rw [hX.2.tsum_eq, hY.2.tsum_eq])).1 hmaj
  set k : ℕ → ℝ := fun n => -Real.log (c n) with hk
  have hk0 : ∀ n, 0 ≤ k n := fun n => neg_nonneg.2 (Real.log_nonpos (hc.1 n) (hc.le_one n))
  set a : ℕ × Diff x y → ℝ := fun p => c p.1 * mass x y p.2 with hadef
  set lam : ℕ × Diff x y → ℝ := fun p => expo x y p.2 + k p.1 with hlamdef
  have hcabs : Summable fun n => |c n| := hc.2.summable.abs
  have has : Summable fun p => |a p| := by
    refine (hcabs.mul_of_nonneg ha (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
      fun p => ?_
    rw [hadef, abs_mul]
  have hl0 : ∀ p, 0 ≤ lam p := fun p => add_nonneg (hlam _) (hk0 _)
  set F := hh a lam with hF
  have hFt : ∀ t, F t = ∑' n, c n * hh (mass x y) (expo x y) (t - k n) := by
    intro t
    rw [hF]; unfold hh
    rw [(summable_hh has _ t).tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_assoc, show expo x y j + k n - t = expo x y j - (t - k n) by ring]
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t
    have hp := Real.exp_pos (-t)
    obtain ⟨hs1, h1⟩ := phi_tensor hx hc hp
    obtain ⟨hs2, h2⟩ := phi_tensor hy hc hp
    have h3 := sub_nonneg.2 (hphi _ hp)
    rw [h1, h2, ← hs2.tsum_sub hs1] at h3
    rw [hFt]
    refine h3.trans_eq (tsum_congr fun n => ?_)
    rcases (hc.1 n).eq_or_lt with h0 | h0
    · simp [← h0, hp.le]
    · rw [phi_scale_sub hx hy h0 hp, Real.log_exp]
      congr 2; rw [hk]; ring
  have hFi : IntegrableOn F (Ioi 0) := by
    refine integrableOn_of_lap_le (continuous_hh has lam) hF0 (abs_hh_le has lam) (C := d + 1) ?_
    filter_upwards [self_mem_nhdsWithin, hd.eventually (gt_mem_nhds (lt_add_one d))] with u hu hlt
    have hu : 0 < u := hu
    have hD : 0 < powerSum y (1 + u) - powerSum x (1 + u) := sub_pos.2 (hstrict _ (by linarith))
    have e1 : ∀ n, 0 ≤ c n * Real.exp (-(u * k n)) := fun n => mul_nonneg (hc.1 n) (Real.exp_nonneg _)
    have e2 : ∀ n, c n * Real.exp (-(u * k n)) ≤ c n := fun n =>
      mul_le_of_le_one_right (hc.1 n) (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hu.le (hk0 n); linarith))
    have hsc : Summable fun n => c n * Real.exp (-(u * k n)) :=
      Summable.of_nonneg_of_le e1 e2 hc.2.summable
    have hsm : Summable fun w => ‖mass x y w * Real.exp (-(u * expo x y w))‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) ha
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hu.le (hlam w); linarith))
    have hle1 : ∑' n, c n * Real.exp (-(u * k n)) ≤ 1 := by
      rw [← hc.2.tsum_eq]; exact hsc.tsum_le_tsum e2 hc.2.summable
    have hprod : ∑' p, a p * Real.exp (-(u * lam p)) =
        (∑' n, c n * Real.exp (-(u * k n))) * (powerSum y (1 + u) - powerSum x (1 + u)) := by
      rw [← mass_transform hx hy hu]
      simp only [neg_mul]
      rw [tsum_mul_tsum_of_summable_norm hsc.norm hsm]
      refine tsum_congr fun p => ?_
      rw [show -(u * (expo x y p.2 + k p.1)) = -(u * k p.1) + -(u * expo x y p.2) by ring,
        Real.exp_add]
      ring
    rw [lap_hh has hl0 hu, hprod]
    refine le_trans ?_ hlt.le
    rw [div_le_div_iff₀ (by positivity) hu]
    have h4 := mul_le_mul_of_nonneg_right hle1 hD.le
    have h5 : (∑' n, c n * Real.exp (-(u * k n))) * (powerSum y (1 + u) - powerSum x (1 + u)) * u ≤
        1 * (powerSum y (1 + u) - powerSum x (1 + u)) * u := mul_le_mul_of_nonneg_right h4 hu.le
    nlinarith [mul_pos hD hu, mul_pos (mul_pos hD hu) hu]
  have hhi : IntegrableOn (hh (mass x y) (expo x y)) (Ioi 0) := by
    refine integrable_hh_of_combo ha hlam hc.1 hc.2.summable hk0 ?_
      (hFi.congr (Eventually.of_forall fun t => hFt t))
    rw [hc.2.tsum_eq]; exact one_pos
  refine (hhi.sub (hh_sub_cum_integrable ha (expo x y)).integrableOn).congr
    (Eventually.of_forall fun t => ?_)
  simp

/-- **The catalyst criterion at a finite boundary slope.**  Let `x, y` be finite or countable
probability vectors whose multisets of positive entries differ, and suppose
`(∑ yᵢ^(1+u) - ∑ xᵢ^(1+u)) / u` has a finite limit `d` as `u ↓ 0`.  Entropies may be infinite.
A countable probability vector `c` with `x ⊗ c ≺ y ⊗ c` exists if and only if the power sums are
strictly ordered for every real `s > 1`, `d > 0`, and the difference of the sums of the entries at
least `e^{-t}` is absolutely integrable in `t`. -/
theorem countable_catalyst_iff_of_slope [Countable ι] [Countable κ] {x : ι → ℝ} {y : κ → ℝ}
    (hx : IsProb x) (hy : IsProb y) (hne : ¬ SamePositive x y) {d : ℝ}
    (hd : Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0) (𝓝 d)) :
    (∃ c : ℕ → ℝ, IsProb c ∧ Majorized (tensor x c) (tensor y c)) ↔
      (∀ s : ℝ, 1 < s → powerSum x s < powerSum y s) ∧ 0 < d ∧
        IntegrableOn (fun t => headSum y t - headSum x t) (Ioi 0) := by
  have := countable_diff hx hy
  have e : (fun t => headSum y t - headSum x t) = cum (mass x y) (expo x y) :=
    funext fun t => (cum_mass_eq hx hy t).symm
  rw [e]
  constructor
  · rintro ⟨c, hc, hmaj⟩
    obtain ⟨h1, h2⟩ := catalyst_necessity_of_slope hx hy hd hne hc hmaj
    exact ⟨h2, h1, catalyst_integrable hx hy hd hne hc hmaj⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := integral_cum_of_slope (d := d) (mass_summable hx hy) (expo_nonneg hx hy) h3 (by
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [mass_transform hx hy hu])
    obtain ⟨c, hc, -, h⟩ := exists_catalyst_of_integrable hx hy hne h4 (by rw [h5]; exact h2) h1
    exact ⟨c, hc, h⟩

end PereiraPloskerTrumping
