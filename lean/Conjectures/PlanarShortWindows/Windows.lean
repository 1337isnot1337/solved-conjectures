import Conjectures.PlanarShortWindows.Size

/-! # Positivity of the count, and the count above the transition

The remaining statements of the first theorem for a single window. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {b r : ι → ℝ}

/-- Coverage above the threshold and survivors below it, uniformly in the crossing index. -/
lemma zero_level (hD : DPRZ) (hM : Mid l m b r) {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j →
      PP {p | (mis (r i) (rng (m i) p.1) j p.2 = ∅ ∧ cc * j / Real.log (m i) ^ 2 ≤ 1 - δ) ∨
        (mis (r i) (rng (m i) p.1) j p.2 ≠ ∅ ∧ 1 + δ ≤ cc * j / Real.log (m i) ^ 2)} ≤ a := by
  have hc := cc_pos
  have hL := hM.L_top
  set ε := min δ (1 / 2) with hε
  have h0 : 0 < ε := lt_min hδ (by norm_num)
  have h1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlim : Tendsto (fun i => 4 * Real.exp (-(ε / 8 * Real.log (m i)) + cc * (Real.log (m i))⁻¹)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => -(ε / 8 * Real.log (m i)) + cc * (Real.log (m i))⁻¹) l atBot :=
      (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop (show 0 < ε / 8 by positivity))).atBot_add
        (hL.inv_tendsto_atTop.const_mul cc)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul 4
    simpa using this
  filter_upwards [level_up hM (show 0 < ε / 4 by positivity), level_low hD hM h0 h1 (show 0 < a / 3 by positivity),
    hlim.eventually_lt_const (show 0 < a / 3 by positivity),
    (inside_lim hM).eventually_lt_const (show 0 < a / 3 by positivity), hM.ev] with i h2 h3 h4 h6 h7 j hj
  set L := Real.log (m i) with hLd
  have hL0 : 0 < L := by linarith [h7.2.1]
  set u := cc * j / L ^ 2 with hu
  by_cases h8 : u ≤ 1 - ε
  · refine (PP_mono fun p hp => ?_).trans ((h3 j hj h8).trans (by linarith))
    rcases hp with hp | hp
    · change ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ) ≤ _
      rw [hp.1, Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
    · linarith [hp.2]
  · by_cases h9 : 1 + ε ≤ u
    · have hup : 4 * Real.exp (L - 0 - ((j - 1 : ℕ) : ℝ) * ((1 - ε / 4) * cc / L)) ≤ a / 3 := by
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)) h4.le
        have h10 : ((j - 1 : ℕ) : ℝ) * ((1 - ε / 4) * cc / L) =
            (1 - ε / 4) * (u * L) - (1 - ε / 4) * (cc * L⁻¹) := by
          rw [Nat.cast_sub hj, Nat.cast_one, hu]; field_simp
        have h11 : 0 ≤ ε / 4 * (cc * L⁻¹) := by positivity
        have h12 : (1 + ε / 8) * L ≤ (1 - ε / 4) * (u * L) := by
          have h13 : (1 + ε / 8) ≤ (1 - ε / 4) * (1 + ε) := by
            have := mul_le_mul_of_nonneg_left h1.le h0.le; linarith
          have h14 : (1 - ε / 4) * (1 + ε) * L ≤ (1 - ε / 4) * u * L := by gcongr; linarith
          linarith [mul_le_mul_of_nonneg_right h13 hL0.le]
        linarith
      refine (PP_mono ?_).trans ((PP_union _ _).trans (add_le_add ((h2 j hj 0).trans hup)
        (PP_fst_le {η | ¬ Inside (r i) (rng (m i) η)}))) |>.trans (by linarith)
      intro p hp
      by_cases h10 : Inside (r i) (rng (m i) p.1)
      · left
        refine ⟨h10, ?_⟩
        rw [Real.exp_zero]
        rcases hp with hp | hp
        · have := min_le_left δ (1 / 2); linarith [hp.2]
        · exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hp.1)
      · exact Or.inr h10
    · refine (le_of_eq ?_).trans ha.le
      rw [PP, measureReal_eq_zero_iff]
      refine measure_mono_null (fun p hp => ?_) measure_empty
      have := min_le_left δ (1 / 2)
      rcases hp with hp | hp <;> linarith [hp.2]

/-- The two kinds of errors in predicting whether the window contains a new site. -/
lemma zero_lim [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {δ : ℝ} (hδ : 0 < δ)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun i => Pr {ω |
      (F (n i) (m i) ω = 0 ∧ En' (n i) ω + σ ≤ (1 - δ) * (Real.log (m i) ^ 2 / Real.log (n i))) ∨
      (F (n i) (m i) ω ≠ 0 ∧ (1 + δ) * (Real.log (m i) ^ 2 / Real.log (n i)) + σ ≤ En' (n i) ω)}) l (𝓝 0) := by
  have hM := mid_of h.m_top
  have h1 := at_time h hM (Q := fun i j _ T => (T = ∅ ∧ cc * j / Real.log (m i) ^ 2 ≤ 1 - δ) ∨
      (T ≠ ∅ ∧ 1 + δ ≤ cc * j / Real.log (m i) ^ 2)) fun A _ k hk _ => by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
    filter_upwards [zero_level hD hM hδ (half_pos ha)] with i hi
    exact (hi (k i) (hk i)).trans_lt (half_lt_self ha)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (Pr_nonneg _), fun a ha => ?_⟩
  filter_upwards [h1.eventually_lt_const (half_pos ha), ((h.far hM).cnt_en hσ).eventually_lt_const (half_pos ha),
    h.H_top.eventually_gt_atTop 0, h.L_top.eventually_gt_atTop 0] with i h4 h5 h6 h7
  have h10 := one_walk (n i) (m i) fun _ f k =>
      (f = 0 ∧ π * k / Real.log (n i) + σ ≤ (1 - δ) * (Real.log (m i) ^ 2 / Real.log (n i))) ∨
      (f ≠ 0 ∧ (1 + δ) * (Real.log (m i) ^ 2 / Real.log (n i)) + σ ≤ π * k / Real.log (n i))
  refine (le_of_eq h10).trans_lt (lt_of_le_of_lt (PP_two fun p hp => ?_) (show _ < a by
      have := add_lt_add h4 h5
      rwa [add_halves] at this))
  set N : ℝ := (Cnt (√(m i) * Real.exp √(Real.log (m i))) (sq (n i)) p.2 : ℝ) with hN
  by_contra h11
  simp only [mem_ofPred_eq, not_or, not_le] at h11
  obtain ⟨h12, h13⟩ := h11
  have h14 : |cc * N / Real.log (n i) - En (n i) p.2| < σ := h13
  have h15 : cc * N / Real.log (n i) = cc * N / Real.log (m i) ^ 2 * (Real.log (m i) ^ 2 / Real.log (n i)) := by
    field_simp
  have h16 : 0 < Real.log (m i) ^ 2 / Real.log (n i) := by positivity
  rw [h15] at h14
  have h17 := abs_lt.1 h14
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hp2' : En (n i) p.2 + σ ≤ (1 - δ) * (Real.log (m i) ^ 2 / Real.log (n i)) := hp2
    refine h12.1 ⟨Finset.card_eq_zero.1 hp1, le_of_mul_le_mul_right ?_ h16⟩
    linarith
  · have hp2' : (1 + δ) * (Real.log (m i) ^ 2 / Real.log (n i)) + σ ≤ En (n i) p.2 := hp2
    refine h12.2 ⟨fun h => hp1 (by rw [h, Finset.card_empty]), le_of_mul_le_mul_right ?_ h16⟩
    linarith

/-- **Theorem 1**, below the transition. -/
theorem no_discovery [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | F (n i) (m i) ω ≠ 0}) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h1 => Eventually.of_forall fun i => h1.trans_le (Pr_nonneg _), fun a h1 => ?_⟩
  have h2 := zero_lim hD h (δ := 1) one_pos (σ := a / 4) (by positivity)
  have h3 : 1 - Real.exp (-(a / 2)) < a := by
    have := Real.add_one_le_exp (-(a / 2)); linarith
  have h4 := h2.add (En'_le h.n_top (show 0 ≤ a / 2 by positivity))
  rw [zero_add] at h4
  filter_upwards [h4.eventually_lt_const h3, ha.eventually_lt_const (show 0 < a / 8 by positivity)] with i h5 h6
  refine ((Pr_mono ?_).trans (Pr_union _ _)).trans_lt h5
  intro ω hω
  rcases le_total (En' (n i) ω) (a / 2) with h7 | h7
  · exact Or.inr h7
  · exact Or.inl (Or.inr ⟨hω, by linarith⟩)

/-- **Theorem 1**, at the transition: the count vanishes when the local time exceeds the threshold. -/
theorem critical_zero [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {a : ℝ} (ha0 : 0 < a)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 a)) :
    Tendsto (fun i => Pr {ω | ¬ (F (n i) (m i) ω = 0 ↔ a < En' (n i) ω)}) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h1 => Eventually.of_forall fun i => h1.trans_le (Pr_nonneg _), fun e he => ?_⟩
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s, 0 < s ∧ s < a ∧ Real.exp (-(a - s)) - Real.exp (-(a + s)) < e := by
    have hc : Continuous fun s : ℝ => Real.exp (-(a - s)) - Real.exp (-(a + s)) := by fun_prop
    have h1 := hc.tendsto 0
    simp only [sub_zero, add_zero, sub_self] at h1
    obtain ⟨s, h2, h3, h4⟩ := (((h1.eventually_lt_const he).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds ha0).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
    exact ⟨s, h4, h3, h2⟩
  set δ := s / (4 * a) with hδ
  have hδa : δ * a = s / 4 := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by positivity
  have h2 := zero_lim hD h hδ0 (σ := s / 4) (by positivity)
  have h3 := h2.add ((En'_le h.n_top (show 0 ≤ a + s by positivity)).sub
    (En'_le h.n_top (show 0 ≤ a - s by linarith)))
  rw [zero_add, sub_sub_sub_cancel_left] at h3
  filter_upwards [h3.eventually_lt_const hs2, (ha.const_mul (1 - δ)).eventually_const_lt
      (show a - s / 2 < (1 - δ) * a by linarith), (ha.const_mul (1 + δ)).eventually_lt_const
      (show (1 + δ) * a < a + s / 2 by linarith)] with i h4 h5 h6
  have h7 : Pr ({ω | En' (n i) ω ≤ a + s} \ {ω | En' (n i) ω ≤ a - s}) =
      Pr {ω | En' (n i) ω ≤ a + s} - Pr {ω | En' (n i) ω ≤ a - s} :=
    measureReal_sdiff (fun ω (hω : En' (n i) ω ≤ a - s) => by
      change En' (n i) ω ≤ a + s; linarith) (measurable_En' _ measurableSet_Iic)
  rw [← h7] at h4
  refine ((Pr_mono ?_).trans (Pr_union _ _)).trans_lt h4
  intro ω hω
  by_cases h8 : En' (n i) ω ≤ a + s
  · by_cases h9 : En' (n i) ω ≤ a - s
    · left; left
      refine ⟨?_, by linarith⟩
      by_contra h10
      exact hω (iff_of_false h10 (by linarith))
    · exact Or.inr ⟨h8, h9⟩
  · left; right
    have h8 := not_le.1 h8
    refine ⟨fun h10 => hω (iff_of_true h10 (by linarith)), by linarith⟩

/-- **Theorem 1**, above the transition: a new site appears. -/
theorem discovery [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) :
    Tendsto (fun i => Pr {ω | F (n i) (m i) ω = 0}) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h1 => Eventually.of_forall fun i => h1.trans_le (Pr_nonneg _), fun e he => ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ Real.exp (-M) < e := by
    obtain ⟨M, h1, h2⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const he).and
      (eventually_ge_atTop 0)).exists
    exact ⟨M, h2, h1⟩
  have h2 := (zero_lim hD h (δ := 1 / 2) (by norm_num) (σ := 1) one_pos).add
    ((En'_le h.n_top hM0).const_sub 1)
  rw [zero_add, sub_sub_cancel] at h2
  filter_upwards [h2.eventually_lt_const hM, ha.eventually_ge_atTop (2 * (M + 1))] with i h3 h4
  have h5 : Pr {ω | En' (n i) ω ≤ M}ᶜ = 1 - Pr {ω | En' (n i) ω ≤ M} := Pr_compl (measurable_En' _ measurableSet_Iic)
  rw [← h5] at h3
  refine ((Pr_mono ?_).trans (Pr_union _ _)).trans_lt h3
  intro ω hω
  by_cases h6 : En' (n i) ω ≤ M
  · exact Or.inl (Or.inl ⟨hω, by linarith⟩)
  · exact Or.inr h6

/-- **Theorem 1**, equation (2). -/
theorem ratio_law [l.IsCountablyGenerated] (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ε ≤ |Real.log (m i) / Real.log (n i) *
      Real.log (R (n i) (m i) ω / max (F (n i) (m i) ω : ℝ) 1) - En' (n i) ω|}) l (𝓝 0) := by
  have hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0) :=
    ha.inv_tendsto_atTop.congr fun i => by simp
  have h1 := (lr_time h hL one_pos).add ((h.far (mid_big h hL)).cnt_en (half_pos hε))
  rw [zero_add] at h1
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (Pr_nonneg _), fun a ha => ?_⟩
  filter_upwards [h1.eventually_lt_const ha, h.H_top.eventually_gt_atTop 0, h.L_top.eventually_gt_atTop 0,
    h.small.eventually_lt_const (half_pos hε)] with i h4 h6 h7 h8
  have h10 := one_walk (n i) (m i) fun ρ f k => ε ≤ |Real.log (m i) / Real.log (n i) *
      Real.log (ρ / max (f : ℝ) 1) - π * k / Real.log (n i)|
  refine (le_of_eq h10).trans_lt (lt_of_le_of_lt (PP_two fun p hp => ?_) h4)
  have hp' : ε ≤ |Real.log (m i) / Real.log (n i) * lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) -
    En (n i) p.2| := hp
  set N : ℝ := (Cnt (√(m i) * Real.exp (Real.log (m i) / √(Real.log (n i)))) (sq (n i)) p.2 : ℝ) with hN
  by_contra h11
  simp only [mem_ofPred_eq, not_or, not_le] at h11
  obtain ⟨h12, h13⟩ := h11
  have h14 : |cc * N / Real.log (n i) - En (n i) p.2| < ε / 2 := h13
  have h15 : Real.log (m i) / Real.log (n i) * lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) - En (n i) p.2 =
      Real.log (m i) / Real.log (n i) * (lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) -
        cc * N / Real.log (m i)) + (cc * N / Real.log (n i) - En (n i) p.2) := by field_simp; ring
  rw [h15] at hp'
  have h16 := hp'.trans (abs_add_le _ _)
  rw [abs_mul, abs_of_pos (div_pos h7 h6)] at h16
  have h17 : Real.log (m i) / Real.log (n i) * |lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) -
        cc * N / Real.log (m i)| ≤ Real.log (m i) / Real.log (n i) * 1 :=
    mul_le_mul_of_nonneg_left h12.le (div_pos h7 h6).le
  linarith

end PlanarShortWindows
