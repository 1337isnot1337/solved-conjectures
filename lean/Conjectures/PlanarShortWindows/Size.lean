import Conjectures.PlanarShortWindows.Levels
import Conjectures.PlanarShortWindows.Walk

/-! # The size of the count

The first theorem: the logarithmic size of the number of new sites is a function of the local time. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {b r : ι → ℝ}

/-- Equation (8), uniformly in the crossing index. -/
lemma level (hD : DPRZ) (hM : Mid l m b r) {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j →
      PP {p | ε ≤ |Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / Real.log (m i) -
        max (1 - cc * j / Real.log (m i) ^ 2) 0|} ≤ a := by
  have hc := cc_pos
  have hL := hM.L_top
  set ε' := min ε (1 / 2) with hε'
  have h0 : 0 < ε' := lt_min hε (by norm_num)
  have h1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlim : Tendsto (fun i => 4 * Real.exp (-(ε' / 4 * Real.log (m i)) + cc * (Real.log (m i))⁻¹)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => -(ε' / 4 * Real.log (m i)) + cc * (Real.log (m i))⁻¹) l atBot :=
      (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop (show 0 < ε' / 4 by positivity))).atBot_add
        (hL.inv_tendsto_atTop.const_mul cc)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul 4
    simpa using this
  filter_upwards [level_up hM (show 0 < ε' / 4 by positivity), level_low hD hM h0 h1 (show 0 < a / 3 by positivity),
    hlim.eventually_lt_const (show 0 < a / 3 by positivity), hL.eventually_ge_atTop (2 * Real.log 2 / ε'),
    (inside_lim hM).eventually_lt_const (show 0 < a / 3 by positivity), hM.ev] with i h2 h3 h4 h5 h6 h7 j hj
  set L := Real.log (m i) with hLd
  have hL0 : 0 < L := by linarith [h7.2.1]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [div_le_iff₀ h0] at h5
  set u := cc * j / L ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  -- upper deviation
  have hup : PP {p | Inside (r i) (rng (m i) p.1) ∧
      ε' ≤ Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0} ≤ a / 3 := by
    refine (PP_mono ?_).trans ((h2 j hj (L * (max (1 - u) 0 + ε' / 2))).trans (le_trans ?_ h4.le))
    · rintro p ⟨h8, h9⟩
      refine ⟨h8, ?_⟩
      set z : ℝ := ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ)
      have hz : 0 ≤ z := Nat.cast_nonneg _
      rw [le_sub_iff_add_le, le_div_iff₀ hL0] at h9
      have h10 : Real.exp (L * (max (1 - u) 0 + ε' / 2)) * 2 ≤ 1 + z := by
        rw [← Real.exp_log (by linarith : 0 < 1 + z)]
        nth_rewrite 2 [← Real.exp_log two_pos]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h11 : (ε' + max (1 - u) 0) * L = L * (max (1 - u) 0 + ε' / 2) + L * ε' / 2 := by ring
        linarith
      have h12 : 1 ≤ Real.exp (L * (max (1 - u) 0 + ε' / 2)) :=
        Real.one_le_exp (mul_nonneg hL0.le (add_nonneg (le_max_right _ _) (by linarith)))
      linarith
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have h8 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
      have h9 : ((j - 1 : ℕ) : ℝ) * ((1 - ε' / 4) * cc / L) =
          (1 - ε' / 4) * (u * L) - (1 - ε' / 4) * (cc * L⁻¹) := by
        rw [h8, hu]; field_simp
      have h10 : 0 ≤ ε' / 4 * (cc * L⁻¹) := by positivity
      have h11 : L * (1 - max (1 - u) 0 - (1 - ε' / 4) * u) ≤ L * (ε' / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ hL0.le
        rcases le_total u 1 with h12 | h12
        · rw [max_eq_left (by linarith)]
          have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ ε' / 4 by positivity); linarith
        · rw [max_eq_right (by linarith)]
          have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 1 - ε' / 4 by linarith); linarith
      linarith
  -- lower deviation
  have hlow : PP {p | Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0 ≤ -ε'} ≤ a / 3 := by
    by_cases h8 : u ≤ 1 - ε'
    · refine (PP_mono ?_).trans (h3 j hj h8)
      intro p h9
      have h9' : Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0 ≤ -ε' := h9
      change ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ) ≤ _
      set z : ℝ := ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ)
      have hz : 0 ≤ z := Nat.cast_nonneg _
      rw [max_eq_left (by linarith), sub_le_iff_le_add, div_le_iff₀ hL0] at h9'
      calc z ≤ 1 + z := by linarith
        _ = Real.exp (Real.log (1 + z)) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · refine (le_of_eq ?_).trans (show (0 : ℝ) ≤ a / 3 by positivity)
      rw [PP, measureReal_eq_zero_iff]
      refine measure_mono_null (fun p hp => ?_) measure_empty
      have h9 : Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0 ≤ -ε' := hp
      have h10 : 0 ≤ Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L :=
        div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (mis (r i) (rng (m i) p.1) j p.2).card; linarith)) hL0.le
      have h11 : max (1 - u) 0 < ε' := max_lt (by linarith) h0
      linarith
  have hall : PP {p | ε ≤ |Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0|} ≤
      a / 3 + Pr {η | ¬ Inside (r i) (rng (m i) η)} + a / 3 := by
    refine (PP_mono ?_).trans ((PP_union _ _).trans (add_le_add ((PP_union _ _).trans
      (add_le_add hup (PP_fst_le {η | ¬ Inside (r i) (rng (m i) η)}))) hlow))
    intro p hp
    have hp' : ε' ≤ |Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0| :=
      (min_le_left _ _).trans hp
    rcases le_abs.1 hp' with h8 | h8
    · by_cases h9 : Inside (r i) (rng (m i) p.1)
      · exact Or.inl (Or.inl ⟨h9, h8⟩)
      · exact Or.inl (Or.inr h9)
    · refine Or.inr ?_
      change Real.log (1 + (mis (r i) (rng (m i) p.1) j p.2).card) / L - max (1 - u) 0 ≤ -ε'
      linarith
  linarith

/-- Replacing the local time inside the limiting curve. -/
lemma curve_close {a x y ε δ : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hδ : 0 < δ) (h : |x - y| ≤ δ)
    (he : ε ≤ |max (1 - a * x) 0 - max (1 - a * y) 0|) : y ≤ δ / ε + δ := by
  have h1 : |max (1 - a * x) 0 - max (1 - a * y) 0| ≤ a * |x - y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [show 1 - a * x - (1 - a * y) = -(a * (x - y)) by ring, abs_neg, abs_mul, abs_of_nonneg ha]
  have h2 : ε ≤ a * δ := he.trans (h1.trans (mul_le_mul_of_nonneg_left h ha))
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h3 | h3
    · exact h3
    · rw [← h3] at h2; linarith
  by_contra h3
  have h3 := not_le.1 h3
  have h4 : 1 ≤ a * (δ / ε) := by rw [mul_div_assoc', le_div_iff₀ hε]; linarith
  have h5 := (abs_le.1 h).1
  have h6 : a * (δ / ε) ≤ a * x := mul_le_mul_of_nonneg_left (by linarith) ha
  have h7 : a * (δ / ε) ≤ a * y := mul_le_mul_of_nonneg_left (by linarith) ha
  rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero, abs_zero] at he
  linarith

lemma exp_Iic {s : ℝ} (hs : 0 ≤ s) : (expMeasure 1).real (Iic s) = 1 - Real.exp (-s) := by
  have h := cdf_expMeasure_eq one_pos s
  rw [cdf_eq_real] at h
  rw [h, ite_eq_left hs, one_mul]

lemma exp_frontier {A : Set ℝ} (h : (frontier A).Countable) : expMeasure 1 (frontier A) = 0 := by
  unfold expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _ (h.measure_zero _)

lemma map_En' (n : ℕ) : Measure.map (En' n) W = Measure.map (En n) W := by
  have h1 : Measure.map (En' n) W = Measure.map (fun p : Steps × Steps => π * ell n p.2 / Real.log n) W2 :=
    one_walk_map n 0 fun _ _ k => π * (k : ℝ) / Real.log n
  have h2 : Measure.map (fun p : Steps × Steps => π * ell n p.2 / Real.log n) W2 = Measure.map (En n) W := by
    rw [← mp_snd.map_eq, Measure.map_map (measurable_En _) measurable_snd]; rfl
  rw [h1, h2]

/-- **The local time limit** for the single walk. -/
theorem En'_law [l.IsCountablyGenerated] (hn : Tendsto n l atTop) :
    TendstoInDistribution (fun i => En' (n i)) l id (fun _ => W) (expMeasure 1) := by
  have h := (far_log hn).en_law
  exact ⟨fun i => (measurable_En' _).aemeasurable, h.aemeasurable_limit,
    h.tendsto.congr fun i => Subtype.ext (map_En' (n i)).symm⟩

lemma En'_le [l.IsCountablyGenerated] (hn : Tendsto n l atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => Pr {ω | En' (n i) ω ≤ s}) l (𝓝 (1 - Real.exp (-s))) := by
  rw [← exp_Iic hs]
  have h0 : expMeasure 1 (id ⁻¹' frontier (Iic s)) = 0 :=
    exp_frontier (A := Iic s) (by rw [frontier_Iic]; exact countable_singleton s)
  have h1 := dist_prob (En'_law hn) (fun i => measurable_En' (n i)) measurable_id (measurableSet_Iic (a := s)) h0
  rw [preimage_id] at h1
  exact h1

lemma En_le [l.IsCountablyGenerated] (hn : Tendsto n l atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => Pr {ω | En (n i) ω ≤ s}) l (𝓝 (1 - Real.exp (-s))) := by
  refine (En'_le hn hs).congr fun i => ?_
  exact Pr_loc (n i) fun k : ℕ => π * (k : ℝ) / Real.log (n i) ≤ s

/-- **Theorem 1**, equation (1). -/
theorem size_law [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ε ≤ |Real.log (1 + F (n i) (m i) ω) / Real.log (m i) -
      max (1 - Real.log (n i) * En' (n i) ω / Real.log (m i) ^ 2) 0|}) l (𝓝 0) := by
  have hM := mid_of h.m_top
  have h1 := at_time h hM (Q := fun i j _ T => ε / 2 ≤ |Real.log (1 + T.card) / Real.log (m i) -
      max (1 - cc * j / Real.log (m i) ^ 2) 0|) fun A _ k hk _ => by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
    filter_upwards [level hD hM (half_pos hε) (half_pos ha)] with i hi
    exact (hi (k i) (hk i)).trans_lt (half_lt_self ha)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (Pr_nonneg _), fun a ha => ?_⟩
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ / (ε / 2) + δ < a / 3 := by
    refine ⟨a / 3 / (1 / (ε / 2) + 1) / 2, by positivity, ?_⟩
    have : a / 3 / (1 / (ε / 2) + 1) / 2 / (ε / 2) + a / 3 / (1 / (ε / 2) + 1) / 2 = a / 3 / 2 := by field_simp
    rw [this]; linarith
  have hs : 0 ≤ δ / (ε / 2) + δ := by positivity
  have h3 : 1 - Real.exp (-(δ / (ε / 2) + δ)) < a / 3 := by
    have := Real.add_one_le_exp (-(δ / (ε / 2) + δ)); linarith
  filter_upwards [h1.eventually_lt_const (show 0 < a / 3 by positivity),
    ((h.far hM).cnt_en hδ).eventually_lt_const (show 0 < a / 3 by positivity),
    (En_le h.n_top hs).eventually_lt_const h3, h.H_top.eventually_gt_atTop 0] with i h4 h5 h6 h7
  have h8 := one_walk (n i) (m i) fun _ f k => ε ≤ |Real.log (1 + f) / Real.log (m i) -
      max (1 - Real.log (n i) * (π * k / Real.log (n i)) / Real.log (m i) ^ 2) 0|
  refine (le_of_eq h8).trans_lt ?_
  refine lt_of_le_of_lt (PP_three fun p hp => ?_) (show _ < a by
      have := add_lt_add h4 (add_lt_add h5 h6)
      rwa [show a / 3 + (a / 3 + a / 3) = a by ring] at this)
  have hp' : ε ≤ |Real.log (1 + (unv (rng (m i) p.1) (n i) p.2).card) / Real.log (m i) -
      max (1 - Real.log (n i) * En (n i) p.2 / Real.log (m i) ^ 2) 0| := hp
  by_contra h9
  simp only [mem_ofPred_eq, not_or, not_le] at h9
  obtain ⟨h10, h11, h12⟩ := h9
  set N : ℝ := (Cnt (√(m i) * Real.exp √(Real.log (m i))) (sq (n i)) p.2 : ℝ) with hN
  have h13 : cc * N / Real.log (m i) ^ 2 = Real.log (n i) / Real.log (m i) ^ 2 * (cc * N / Real.log (n i)) := by
    field_simp
  rw [h13] at h10
  rw [show Real.log (n i) * En (n i) p.2 / Real.log (m i) ^ 2 =
    Real.log (n i) / Real.log (m i) ^ 2 * En (n i) p.2 by ring] at hp'
  have h14 : |cc * N / Real.log (n i) - En (n i) p.2| < δ := h11
  have := abs_sub_abs_le_abs_sub (Real.log (1 + (unv (rng (m i) p.1) (n i) p.2).card) / Real.log (m i) -
      max (1 - Real.log (n i) / Real.log (m i) ^ 2 * En (n i) p.2) 0)
    (Real.log (1 + (unv (rng (m i) p.1) (n i) p.2).card) / Real.log (m i) -
      max (1 - Real.log (n i) / Real.log (m i) ^ 2 * (cc * N / Real.log (n i))) 0)
  rw [sub_sub_sub_cancel_left] at this
  exact absurd (curve_close (a := Real.log (n i) / Real.log (m i) ^ 2) (by positivity) (half_pos hε) hδ h14.le
    (by linarith)) (not_le.2 h12)

end PlanarShortWindows
