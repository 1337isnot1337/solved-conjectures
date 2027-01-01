import Conjectures.PlanarShortWindows.Moments

/-! # The conditional law of the count

When `(log m)² / log n → 0`, the law of `log F / log m` given `F > 0` tends to the uniform law on `[0, 1]`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ}

lemma F_le (n m : ℕ) (ω : Steps) : F n m ω ≤ m := by
  refine (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Nat.card_Icc]; omega

lemma Win.L_sq_pos (h : Win l n m) : ∀ᶠ i in l, 0 < Real.log (m i) ^ 2 / Real.log (n i) := by
  filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h1 h2; positivity

/-- Below the transition, `P(F > 0) ~ (log m)² / log n`. -/
lemma positive_small (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω} / (Real.log (m i) ^ 2 / Real.log (n i))) l (𝓝 1) := by
  have h1 := (positive_law hD h).mul (one_sub_exp_lim h.L_sq_pos ha)
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [h.L_sq_pos] with i hi
  refine div_mul_div_cancel₀ ?_
  rw [sub_ne_zero]; exact ((Real.exp_lt_one_iff.2 (neg_lt_zero.2 hi)).ne).symm

/-- The conditional probability that the fraction is at least `m^{-v}`. -/
lemma cond_frac (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    Tendsto (fun i => Pr {ω | Real.exp (-(v * Real.log (m i))) ≤ frac (n i) (m i) ω} /
      Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 v) := by
  have hL := h.L_top.const_mul_atTop hv
  have h1 : Tendsto (fun i => Pr {ω | Real.exp (-(v * Real.log (m i))) ≤ frac (n i) (m i) ω} /
      (1 - Real.exp (-(v * (Real.log (m i) ^ 2 / Real.log (n i)))))) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tail_law hD h one_pos (half_pos hε), hL.eventually_ge_atTop 1,
      h.L_top.eventually_gt_atTop 0] with i h1 h2 h3
    have h4 := h1 _ h2
    rw [min_eq_left (mul_le_of_le_one_left h3.le hv1), mul_assoc, ← pow_two, mul_div_assoc] at h4
    rw [Real.dist_eq]; exact h4.trans_lt (half_lt_self hε)
  have h2 : Tendsto (fun i => v * (Real.log (m i) ^ 2 / Real.log (n i))) l (𝓝 0) := by
    have := ha.const_mul v; rwa [mul_zero] at this
  have h3 := one_sub_exp_lim (h.L_sq_pos.mono fun i hi => mul_pos hv hi) h2
  have h4 := ((h1.mul h3).mul_const v).div (positive_small hD h ha) one_ne_zero
  rw [one_mul, one_mul, div_one] at h4
  refine h4.congr' ?_
  filter_upwards [h.L_sq_pos] with i hi
  have h5 : 0 < 1 - Real.exp (-(v * (Real.log (m i) ^ 2 / Real.log (n i)))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; have := mul_pos hv hi; linarith
  simp only [Pi.div_apply]
  generalize 1 - Real.exp (-(v * (Real.log (m i) ^ 2 / Real.log (n i)))) = D at h5 ⊢
  generalize Real.log (m i) ^ 2 / Real.log (n i) = y at hi ⊢
  have hv' := hv.ne'
  rw [div_mul_div_comm, mul_comm D, div_mul_eq_mul_div, mul_assoc (Pr _), mul_comm D v, ← mul_assoc,
    mul_div_mul_right _ _ h5.ne', mul_comm v y, mul_div_mul_right _ _ hv', div_div_div_cancel_right₀ hi.ne']

/-- An unlikely event for the future range is unlikely given a discovery. -/
lemma cond_rare (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) (Q : ι → ℕ → Prop)
    (hQ : Tendsto (fun i => Pr {η | Q i (rng (m i) η).card}) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω ∧ Q i (R (n i) (m i) ω)} / Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 0) := by
  have h1 := (hQ.const_mul 387).div (positive_small hD h ha) one_ne_zero
  rw [mul_zero, zero_div] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (Pr_nonneg _) (Pr_nonneg _)) ?_ h1
  filter_upwards [cond_tail_time h, h.L_sq_pos, h.L_top.eventually_ge_atTop 1, h.H_top.eventually_gt_atTop 0,
    h.m_top.eventually_ge_atTop 1] with i h2 h3 h4 h5 h6
  have hm : (1 : ℝ) ≤ m i := by exact_mod_cast h6
  have hlog : Real.log (m i + 1) ≤ Real.log (m i) + 1 := by
    have h7 : Real.log (m i + 1) ≤ Real.log (m i * Real.exp 1) := by
      refine Real.log_le_log (by linarith) ?_
      have h8 : (m i : ℝ) * 2 ≤ m i * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by have := Real.add_one_le_exp (1 : ℝ); linarith) (by linarith)
      linarith
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h7
  have hlog0 : 0 ≤ Real.log (m i + 1) := Real.log_nonneg (by linarith)
  classical
  have h7 : Pr {ω | 0 < F (n i) (m i) ω ∧ Q i (R (n i) (m i) ω)} ≤
      Pr {η | Q i (rng (m i) η).card} * (387 * (Real.log (m i) ^ 2 / Real.log (n i))) := by
    rw [one_walk (n i) (m i) fun ρ f _ => 0 < f ∧ Q i ρ]
    refine (PP_rng_le (m i) (Q := fun V ω => 0 < (unv V (n i) ω).card ∧ Q i V.card)
      (fun V => ((dep_unv V (n i)).comp fun T => 0 < T.card ∧ Q i V.card).measurableSet)
      (f := fun V => if Q i V.card then 387 * (Real.log (m i) ^ 2 / Real.log (n i)) else 0) fun η => ?_).trans ?_
    · by_cases hq : Q i (rng (m i) η).card
      · rw [ite_eq_left hq]
        have h8 := h2 (rng (m i) η) (card_rng_pos _ _) (fun y hy => by
          obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
          exact (nm_pos_le η j).trans (by exact_mod_cast hj)) _ hlog0
        refine (Pr_mono fun ω hω => ?_).trans (h8.trans ?_)
        · have h9 : 0 < (unv (rng (m i) η) (n i) ω).card := hω.1
          change Real.exp (-Real.log (m i + 1)) * ((rng (m i) η).card : ℝ) ≤ ((unv (rng (m i) η) (n i) ω).card : ℝ)
          have h10 : ((rng (m i) η).card : ℝ) ≤ m i + 1 := by exact_mod_cast card_rng_le (m i) η
          have h11 : (1 : ℝ) ≤ (unv (rng (m i) η) (n i) ω).card := by exact_mod_cast h9
          rw [Real.exp_neg, Real.exp_log (by linarith), inv_mul_le_iff₀ (by linarith)]
          exact h10.trans (le_mul_of_one_le_right (by linarith) h11)
        · rw [pow_two, mul_div_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      · rw [ite_eq_right hq]
        refine (Pr_mono (B := ∅) fun ω hω => hq hω.2).trans (le_of_eq ?_)
        simp [Pr]
    · have h8 : (fun η => if Q i (rng (m i) η).card then 387 * (Real.log (m i) ^ 2 / Real.log (n i)) else 0) =
          {η | Q i (rng (m i) η).card}.indicator fun _ => 387 * (Real.log (m i) ^ 2 / Real.log (n i)) := by
        ext η; simp [indicator_apply]
      rw [h8, integral_indicator_const _ (meas_rng (m i) fun V => Q i V.card), smul_eq_mul]; rfl
  refine (div_le_div_of_nonneg_right h7 (Pr_nonneg _)).trans (le_of_eq ?_)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]; congr 1; ring

/-- The future range is rarely below `m^{1-δ}`. -/
lemma range_low (hm : Tendsto m l atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => Pr {η | ((rng (m i) η).card : ℝ) < Real.exp ((1 - δ) * Real.log (m i))}) l (𝓝 0) := by
  have h1 := (range_law (show (0 : ℝ) < 1 / 2 by norm_num)).comp hm
  have hL : Tendsto (fun i => Real.log (m i)) l atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have h2 : Tendsto (fun i => Real.exp (-(δ * Real.log (m i))) * (Real.log (m i) + 0)) l (𝓝 0) := poly_small hL hδ 0
  refine squeeze_zero' (Eventually.of_forall fun i => Pr_nonneg _) ?_ h1
  filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), hm.eventually_gt_atTop 0,
    hL.eventually_gt_atTop 0] with i h3 h4 h5
  refine Pr_mono fun η hη => ?_
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast h4
  have h6 : ((rng (m i) η).card : ℝ) < Real.exp ((1 - δ) * Real.log (m i)) := hη
  have h7 : Real.exp ((1 - δ) * Real.log (m i)) = m i * Real.exp (-(δ * Real.log (m i))) := by
    nth_rewrite 2 [← Real.exp_log hm0]; rw [← Real.exp_add]; congr 1; ring
  have h8 : ((rng (m i) η).card : ℝ) * (Real.log (m i) / (π * m i)) ≤ 1 / 2 := by
    rw [h7] at h6
    refine (mul_le_mul_of_nonneg_right h6.le (by positivity)).trans ?_
    have h9 : m i * Real.exp (-(δ * Real.log (m i))) * (Real.log (m i) / (π * m i)) =
        Real.exp (-(δ * Real.log (m i))) * (Real.log (m i) + 0) / π := by field_simp; ring
    rw [h9, div_le_iff₀ Real.pi_pos]
    have := Real.two_le_pi; linarith
  change (1 / 2 : ℝ) ≤ |_|
  rw [abs_sub_comm]
  exact (by linarith : (1 / 2 : ℝ) ≤ 1 - _).trans (le_abs_self _)

/-- The upper tail of `log F / log m` given a discovery. -/
lemma cond_upper (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω ∧ ¬ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ x} /
      Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 (1 - x)) := by
  have hP : ∀ᶠ i in l, 0 < Pr {ω | 0 < F (n i) (m i) ω} := by
    filter_upwards [(positive_small hD h ha).eventually_const_lt (show (0 : ℝ) < 1 by norm_num), h.L_sq_pos] with i h1 h2
    exact (div_pos_iff_of_pos_right h2).1 h1
  refine tendsto_order.2 ⟨fun a hax => ?_, fun a hax => ?_⟩
  · -- the lower bound
    set δ := min ((1 - x - a) / 4) ((1 - x) / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ (1 - x - a) / 4 := min_le_left _ _
    have hδ2 : δ ≤ (1 - x) / 4 := min_le_right _ _
    have h1 := (cond_frac hD h ha (v := 1 - x - 2 * δ) (by linarith) (by linarith)).sub
      (cond_rare hD h ha (fun i ρ => (ρ : ℝ) < Real.exp ((1 - δ) * Real.log (m i))) (range_low h.m_top hδ0))
    filter_upwards [h1.eventually_const_lt (show a < 1 - x - 2 * δ - 0 by linarith), hP,
      h.L_top.eventually_gt_atTop 0] with i h2 h3 h4
    refine h2.trans_le ?_
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ h3.le
    rw [sub_le_iff_le_add]
    refine (Pr_mono fun ω hω => ?_).trans (Pr_union _ _)
    have h5 : Real.exp (-((1 - x - 2 * δ) * Real.log (m i))) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω := hω
    have hR : (0 : ℝ) < R (n i) (m i) ω := by exact_mod_cast R_pos _ _ _
    rw [le_div_iff₀ hR] at h5
    have h6 : (0 : ℝ) < F (n i) (m i) ω := lt_of_lt_of_le (by positivity) h5
    by_cases h7 : (R (n i) (m i) ω : ℝ) < Real.exp ((1 - δ) * Real.log (m i))
    · exact Or.inr ⟨by exact_mod_cast h6, h7⟩
    · refine Or.inl ⟨by exact_mod_cast h6, not_le.2 ?_⟩
      rw [lt_div_iff₀ h4, Real.lt_log_iff_exp_lt h6]
      refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left (not_lt.1 h7) (Real.exp_pos _).le).trans h5)
      rw [← Real.exp_add, Real.exp_lt_exp]
      have : 0 < δ * Real.log (m i) := by positivity
      linarith
  · -- the upper bound
    set δ := min ((a - (1 - x)) / 2) x with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hx
    have hδ1 : δ ≤ (a - (1 - x)) / 2 := min_le_left _ _
    have hδ2 : δ ≤ x := min_le_right _ _
    have h1 := cond_frac hD h ha (v := 1 - x + δ) (by linarith) (by linarith)
    filter_upwards [h1.eventually_lt_const (show 1 - x + δ < a by linarith), hP,
      (h.L_top.const_mul_atTop hδ0).eventually_ge_atTop (Real.log 2), h.L_top.eventually_gt_atTop 0,
      h.m_top.eventually_ge_atTop 1] with i h2 h3 h4 h5 h6
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Pr_mono fun ω hω => ?_) h3.le) h2
    have h7 : (0 : ℝ) < F (n i) (m i) ω := by exact_mod_cast hω.1
    have h8 := not_le.1 hω.2
    rw [lt_div_iff₀ h5, Real.lt_log_iff_exp_lt h7] at h8
    have hR : (0 : ℝ) < R (n i) (m i) ω := by exact_mod_cast R_pos _ _ _
    have hm : (1 : ℝ) ≤ m i := by exact_mod_cast h6
    have hR2 : (R (n i) (m i) ω : ℝ) ≤ Real.exp (Real.log 2 + Real.log (m i)) := by
      have : (R (n i) (m i) ω : ℝ) ≤ m i + 1 := by exact_mod_cast R_le _ _ _
      rw [Real.exp_add, Real.exp_log two_pos, Real.exp_log (by linarith)]; linarith
    change Real.exp _ ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω
    rw [le_div_iff₀ hR]
    refine (mul_le_mul_of_nonneg_left hR2 (Real.exp_pos _).le).trans (le_trans ?_ h8.le)
    rw [← Real.exp_add, Real.exp_le_exp]; linarith

/-- **Theorem 2**: the conditional law of `log F / log m` given `F > 0` tends to the uniform law on `[0, 1]`. -/
theorem uniform_law (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω ∧ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ x} /
      Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 (max 0 (min x 1))) := by
  have hP : ∀ᶠ i in l, 0 < Pr {ω | 0 < F (n i) (m i) ω} := by
    filter_upwards [(positive_small hD h ha).eventually_const_lt (show (0 : ℝ) < 1 by norm_num), h.L_sq_pos] with i h1 h2
    exact (div_pos_iff_of_pos_right h2).1 h1
  have hmid : ∀ y : ℝ, 0 < y → y < 1 → Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω ∧
      Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ y} / Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 y) := by
    intro y hy hy1
    have h1 := (cond_upper hD h ha hy hy1).const_sub 1
    rw [sub_sub_cancel] at h1
    refine h1.congr' ?_
    filter_upwards [hP] with i hi
    rw [one_sub_div hi.ne']; congr 1
    have h2 : Pr {ω | 0 < F (n i) (m i) ω} =
        Pr {ω | 0 < F (n i) (m i) ω ∧ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ y} +
        Pr {ω | 0 < F (n i) (m i) ω ∧ ¬ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ y} := by
      have hM : MeasurableSet {ω | Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ y} :=
        ((dep_F (n i) (m i)).comp fun k : ℕ => Real.log k / Real.log (m i) ≤ y).measurableSet
      exact (measureReal_inter_add_sdiff (μ := W) (s := {ω | 0 < F (n i) (m i) ω}) hM).symm
    linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [max_eq_left ((min_le_left _ _).trans hx.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.L_top.eventually_gt_atTop 0] with i hi
    have h1 : {ω | 0 < F (n i) (m i) ω ∧ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ x} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have h2 : 0 ≤ Real.log (F (n i) (m i) ω) / Real.log (m i) :=
        div_nonneg (Real.log_natCast_nonneg _) hi.le
      linarith [hω.2]
    rw [h1]; simp [Pr]
  · rw [hx, min_eq_left zero_le_one, max_self]
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
      ha.trans_le (div_nonneg (Pr_nonneg _) (Pr_nonneg _)), fun a ha => ?_⟩
    have hy : 0 < min (a / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    filter_upwards [(hmid _ hy ((min_le_right _ _).trans_lt (by norm_num))).eventually_lt_const
      ((min_le_left _ _).trans_lt (half_lt_self ha))] with i hi
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Pr_mono (B := {ω | 0 < F (n i) (m i) ω ∧
      Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ min (a / 2) (1 / 2)}) fun ω hω => ⟨hω.1, hω.2.trans hy.le⟩) (Pr_nonneg _)) hi
  · rcases lt_or_ge x 1 with h1 | h1
    · rw [min_eq_left h1.le, max_eq_right hx.le]; exact hmid x hx h1
    · rw [min_eq_right h1, max_eq_right zero_le_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hP, h.L_top.eventually_gt_atTop 0] with i hi h2
      have h3 : {ω | 0 < F (n i) (m i) ω ∧ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ x} =
          {ω | 0 < F (n i) (m i) ω} := by
        ext ω
        refine ⟨fun h => h.1, fun h4 => ⟨h4, ?_⟩⟩
        have h5 : (0 : ℝ) < F (n i) (m i) ω := by exact_mod_cast h4
        have h6 : Real.log (F (n i) (m i) ω) ≤ Real.log (m i) :=
          Real.log_le_log h5 (by exact_mod_cast F_le _ _ _)
        exact ((div_le_one h2).2 h6).trans h1
      rw [h3, div_self hi.ne']

end PlanarShortWindows
