import Conjectures.ChaudharyKhmiriMazhouda.ZeroSums

/-!
# Existence of the complex Li coefficients

The complex cutoff sums converge because zeros of opposite ordinate cancel. This file proves the
convergence when `F` is a vertical shift of a function that is real on the real axis, in the form
`F s = conj (F (conj s - 2 a I))`, and `Re (F'/F)(2 + i t) = o(|t|)`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Metric Set Filter Topology ComplexConjugate

namespace StripFunction

variable {F : ℂ → ℂ} {w : ℂ}

/-- The number of zeros near height `t` is controlled by the logarithmic derivative at
`2 + i t`. -/
lemma local_count (h : StripFunction F w) (a t : ℝ) (A : Finset ℂ)
    (hA : ∀ ρ ∈ A, F ρ = 0 ∧ |ρ.im - t| ≤ a) :
    ∑ ρ ∈ A, (mult F ρ : ℝ) ≤
      (4 + a ^ 2) * (logDeriv F (2 + t * I) - logDeriv F 0).re := by
  have h1 := h.hasSum_re (z := 2 + t * I) (by simp)
  have h0 : ∀ ρ, 0 ≤ (mult F ρ : ℝ) * (1 / (2 + t * I - ρ) + 1 / ρ).re := by
    intro ρ
    by_cases hρ : F ρ = 0
    · have := h.strip ρ hρ
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [add_re, re_one_div, re_one_div]
      have h1 : 0 ≤ (2 + t * I - ρ).re := by simp; linarith
      have h2 := this.1.le
      positivity
    · rw [h.mult_eq_zero hρ]; simp
  have h2 := sum_le_hasSum A (fun ρ _ => h0 ρ) h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  obtain ⟨hz, hi⟩ := hA ρ hρ
  have hst := h.strip ρ hz
  have h3 : 1 ≤ (4 + a ^ 2) * (1 / (2 + t * I - ρ) + 1 / ρ).re := by
    rw [add_re, re_one_div, re_one_div]
    have e1 : (2 + t * I - ρ).re = 2 - ρ.re := by simp
    have e2 : (2 + t * I - ρ).im = t - ρ.im := by simp
    rw [e1, e2]
    have h4 : 0 ≤ ρ.re / (ρ.re ^ 2 + ρ.im ^ 2) := by have := hst.1.le; positivity
    have h5 : 1 / (4 + a ^ 2) ≤ (2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
      have h6 : (t - ρ.im) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; gcongr
      have h7 : 1 < 2 - ρ.re := by linarith
      apply div_le_div₀ (by linarith) h7.le (by positivity) (by nlinarith [hst.1])
    calc (1 : ℝ) = (4 + a ^ 2) * (1 / (4 + a ^ 2)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  nlinarith [(Nat.cast_nonneg (mult F ρ) : (0 : ℝ) ≤ _)]

lemma conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2

/-- The reflection `ρ ↦ conj ρ - 2 a I`. -/
noncomputable def shiftConj (a : ℝ) : ℂ ≃ ℂ where
  toFun ρ := conj ρ - 2 * a * I
  invFun ρ := conj ρ - 2 * a * I
  left_inv ρ := by simp [conj_two]
  right_inv ρ := by simp [conj_two]

lemma shiftConj_apply (a : ℝ) (ρ : ℂ) : shiftConj a ρ = conj ρ - 2 * a * I := rfl
lemma shiftConj_shiftConj (a : ℝ) (ρ : ℂ) : shiftConj a (shiftConj a ρ) = ρ :=
  (shiftConj a).left_inv ρ

/-- Existence of every complex Li coefficient. -/
theorem exists_limit (h : StripFunction F w) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ s, F s = conj (F (conj s - 2 * a * I)))
    (hl : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → (logDeriv F (2 + t * I)).re ≤ ε * |t|) (n : ℕ) :
    ∃ l : ℂ, Tendsto (liCutoff F n) atTop (𝓝 l) := by
  classical
  have hm : ∀ ρ, mult F (shiftConj a ρ) = mult F ρ := by
    intro ρ
    have := mult_reflect h.diff h.zero_ne (w := 1) (c := -(2 * a * I)) (e := 1) one_ne_zero
      one_ne_zero (fun s => by simp [conj_two]) (fun s => by rw [hc s]; ring_nf) ρ
    rw [← this, shiftConj_apply]; ring_nf
  have hz : ∀ ρ, F ρ = 0 → F (shiftConj a ρ) = 0 := by
    intro ρ hρ
    have h1 := hc (shiftConj a ρ)
    rw [h1, ← shiftConj_apply, shiftConj_shiftConj, hρ, map_zero]
  -- the paired series
  have hs1 : Summable (fun ρ => (mult F ρ : ℝ) * (1 / ‖shiftConj a ρ‖ ^ 2)) := by
    refine ((shiftConj a).summable_iff.2 h.summable_sq).congr fun ρ => ?_
    simp only [Function.comp, hm]
  have hg : Summable (fun ρ => (mult F ρ : ℂ) * (1 / ρ + 1 / shiftConj a ρ)) := by
    refine Summable.of_norm (((h.summable_sq.add hs1).mul_left (1 + a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun ρ => ?_)
    rw [norm_mult_mul]
    by_cases hρ : F ρ = 0
    · have h1 : ρ ≠ 0 := by rintro rfl; exact h.zero_ne hρ
      have h2 : shiftConj a ρ ≠ 0 := by
        intro h3; exact h.zero_ne (h3 ▸ hz ρ hρ)
      have h3 : 1 / ρ + 1 / shiftConj a ρ =
          ((2 * ρ.re : ℝ) - 2 * a * I) * (1 / ρ * (1 / shiftConj a ρ)) := by
        have : ((2 * ρ.re : ℝ) : ℂ) - 2 * a * I = ρ + shiftConj a ρ := by
          rw [shiftConj_apply, ← add_sub_assoc, add_conj]
        rw [this]; field_simp; ring
      have h4 : ‖((2 * ρ.re : ℝ) : ℂ) - 2 * a * I‖ ≤ 2 * (1 + a) := by
        refine (norm_sub_le _ _).trans ?_
        have hst := h.strip ρ hρ
        have e1 : ‖((2 * ρ.re : ℝ) : ℂ)‖ = 2 * ρ.re := by
          rw [norm_real, Real.norm_of_nonneg (by linarith)]
        have e2 : ‖2 * (a : ℂ) * I‖ = 2 * a := by simp [abs_of_nonneg ha]
        rw [e1, e2]; linarith
      rw [h3, norm_mul, norm_mul, norm_div, norm_div, norm_one]
      have h5 : 2 * (1 / ‖ρ‖ * (1 / ‖shiftConj a ρ‖)) ≤
          1 / ‖ρ‖ ^ 2 + 1 / ‖shiftConj a ρ‖ ^ 2 := by
        have := two_mul_le_add_sq (1 / ‖ρ‖) (1 / ‖shiftConj a ρ‖)
        simp only [div_pow, one_pow] at this
        linarith
      calc _ ≤ (mult F ρ : ℝ) * (2 * (1 + a) * (1 / ‖ρ‖ * (1 / ‖shiftConj a ρ‖))) := by gcongr
        _ = (mult F ρ : ℝ) * ((1 + a) * (2 * (1 / ‖ρ‖ * (1 / ‖shiftConj a ρ‖)))) := by ring
        _ ≤ (mult F ρ : ℝ) * ((1 + a) * (1 / ‖ρ‖ ^ 2 + 1 / ‖shiftConj a ρ‖ ^ 2)) := by gcongr
        _ = _ := by ring
    · rw [h.mult_eq_zero hρ]; simp
  -- cutoffs centred at ordinate `-a`
  set Cs : ℝ → Finset ℂ := fun T => (h.cutoffZeros (T + a)).filter (fun ρ => |ρ.im + a| ≤ T)
    with hCs
  have memC : ∀ T ρ, ρ ∈ Cs T ↔ F ρ = 0 ∧ |ρ.im + a| ≤ T := by
    intro T ρ
    rw [hCs, Finset.mem_filter, h.mem_cutoffZeros]
    refine ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, ?_⟩, h1.2⟩⟩
    have := abs_le.1 h1.2
    rw [abs_le]; constructor <;> linarith
  have hpair : ∀ T, ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ) =
      (1 / 2) * ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ + 1 / shiftConj a ρ) := by
    intro T
    have h1 : ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / shiftConj a ρ) =
        ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ) := by
      refine Finset.sum_bij' (fun ρ _ => shiftConj a ρ) (fun ρ _ => shiftConj a ρ) ?_ ?_
        (fun ρ _ => shiftConj_shiftConj a ρ) (fun ρ _ => shiftConj_shiftConj a ρ) ?_
      all_goals try
        intro ρ hρ
        rw [memC] at hρ ⊢
        refine ⟨hz ρ hρ.1, ?_⟩
        have e : (shiftConj a ρ).im + a = -(ρ.im + a) := by
          simp [shiftConj_apply]; ring
        rw [e, abs_neg]; exact hρ.2
      intro ρ _
      rw [hm]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1]; ring
  have hC : Tendsto (fun T => ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ)) atTop
      (𝓝 ((1 / 2) * ∑' ρ, (mult F ρ : ℂ) * (1 / ρ + 1 / shiftConj a ρ))) := by
    simp only [hpair]
    refine (tendsto_sum_exhaust hg.hasSum fun ρ hρ => ?_).const_mul _
    filter_upwards [eventually_ge_atTop |ρ.im + a|] with T hT
    exact (memC T ρ).2 ⟨h.root_of_mult hρ, hT⟩
  -- the two cutoffs differ by few zeros
  have hdiff : Tendsto (fun T => ∑ ρ ∈ h.cutoffZeros T, (mult F ρ : ℂ) * (1 / ρ) -
      ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := 4 + a ^ 2 with hK
    have hK0 : 0 < K := by positivity
    have hε' : 0 < ε / (16 * K) := by positivity
    obtain ⟨T₀, hT₀⟩ := hl _ hε'
    set c : ℝ := |(logDeriv F 0).re| with hcdef
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (2 * a + 1),
      eventually_ge_atTop (16 * K * c / ε)] with T h1 h2 h3
    have hT : 0 < T := by linarith
    have hTa : T / 2 ≤ T - a := by linarith
    rw [div_le_iff₀ hε] at h3
    set D := (h.cutoffZeros T \ Cs T) ∪ (Cs T \ h.cutoffZeros T) with hD
    have hDmem : ∀ ρ ∈ D, F ρ = 0 ∧ T - a ≤ |ρ.im| ∧ (|ρ.im - T| ≤ a ∨ |ρ.im - -T| ≤ a) := by
      intro ρ hρ
      rw [hD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, memC,
        h.mem_cutoffZeros] at hρ
      have key : F ρ = 0 ∧ T - a ≤ |ρ.im| ∧ |ρ.im| ≤ T + a := by
        rcases hρ with ⟨⟨h4, h5⟩, h6⟩ | ⟨⟨h4, h5⟩, h6⟩
        · have h7 : T < |ρ.im + a| := by by_contra h8; exact h6 ⟨h4, by linarith⟩
          have h8 := abs_add_le ρ.im a
          rw [abs_of_nonneg ha] at h8
          exact ⟨h4, by linarith, by linarith⟩
        · have h7 : T < |ρ.im| := by by_contra h8; exact h6 ⟨h4, by linarith⟩
          have h8 := abs_sub (ρ.im + a) a
          rw [abs_of_nonneg ha, add_sub_cancel_right] at h8
          exact ⟨h4, by linarith, by linarith⟩
      refine ⟨key.1, key.2.1, ?_⟩
      rcases le_total 0 ρ.im with h9 | h9
      · left; rw [abs_of_nonneg h9] at key
        rw [abs_le]; constructor <;> linarith [key.2.1, key.2.2]
      · right; rw [abs_of_nonpos h9] at key
        rw [abs_le]; constructor <;> linarith [key.2.1, key.2.2]
    have hcount : ∑ ρ ∈ D, (mult F ρ : ℝ) ≤ K * (2 * (ε / (16 * K) * T) + 2 * c) := by
      have h4 : ∑ ρ ∈ D, (mult F ρ : ℝ) ≤
          ∑ ρ ∈ D.filter (fun ρ => |ρ.im - T| ≤ a), (mult F ρ : ℝ) +
            ∑ ρ ∈ D.filter (fun ρ => |ρ.im - ((-T : ℝ))| ≤ a), (mult F ρ : ℝ) := by
        rw [← Finset.sum_union_inter]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        intro ρ hρ
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases (hDmem ρ hρ).2.2 with h5 | h5
        · exact Or.inl ⟨hρ, h5⟩
        · exact Or.inr ⟨hρ, h5⟩
      have h5 := h.local_count a T (D.filter (fun ρ => |ρ.im - T| ≤ a)) fun ρ hρ =>
        ⟨(hDmem ρ (Finset.mem_filter.1 hρ).1).1, (Finset.mem_filter.1 hρ).2⟩
      have h6 := h.local_count a (-T) (D.filter (fun ρ => |ρ.im - ((-T : ℝ))| ≤ a)) fun ρ hρ =>
        ⟨(hDmem ρ (Finset.mem_filter.1 hρ).1).1, (Finset.mem_filter.1 hρ).2⟩
      have h7 := hT₀ T (by rwa [abs_of_pos hT])
      have h8 := hT₀ (-T) (by rwa [abs_neg, abs_of_pos hT])
      rw [abs_neg] at h8
      rw [abs_of_pos hT] at h7 h8
      have h9 := neg_abs_le (logDeriv F 0).re
      rw [sub_re] at h5 h6
      have h10 : K * ((logDeriv F (2 + T * I)).re - (logDeriv F 0).re) ≤
          K * (ε / (16 * K) * T + c) := by gcongr; linarith
      have h11 : K * ((logDeriv F (2 + (-T : ℝ) * I)).re - (logDeriv F 0).re) ≤
          K * (ε / (16 * K) * T + c) := by gcongr; linarith
      linarith
    have hnorm : ‖∑ ρ ∈ h.cutoffZeros T, (mult F ρ : ℂ) * (1 / ρ) -
        ∑ ρ ∈ Cs T, (mult F ρ : ℂ) * (1 / ρ)‖ ≤ ∑ ρ ∈ D, (mult F ρ : ℝ) * (2 / T) := by
      rw [← Finset.sum_sdiff_sub_sum_sdiff]
      refine (norm_sub_le _ _).trans ?_
      rw [hD, Finset.sum_union (Finset.disjoint_left.2 fun ρ h4 h5 =>
        (Finset.mem_sdiff.1 h5).2 (Finset.mem_sdiff.1 h4).1)]
      have hb : ∀ ρ ∈ D, ‖(mult F ρ : ℂ) * (1 / ρ)‖ ≤ (mult F ρ : ℝ) * (2 / T) := by
        intro ρ hρ
        rw [norm_mult_mul, norm_div, norm_one]
        have h4 := (hDmem ρ hρ).2.1
        have h5 : T / 2 ≤ ‖ρ‖ := (hTa.trans h4).trans (abs_im_le_norm ρ)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [show 2 / T = 1 / (T / 2) by field_simp]
        exact one_div_le_one_div_of_le (by positivity) h5
      refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => hb ρ ?_))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => hb ρ ?_))
      · exact Finset.mem_union_left _ hρ
      · exact Finset.mem_union_right _ hρ
    rw [dist_zero_right]
    refine hnorm.trans_lt ?_
    rw [← Finset.sum_mul]
    calc _ ≤ K * (2 * (ε / (16 * K) * T) + 2 * c) * (2 / T) := by gcongr
      _ = ε / 4 + (16 * K * c) / (4 * T) := by field_simp; ring
      _ ≤ ε / 4 + T * ε / (4 * T) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have hE := hdiff.add hC
  simp only [sub_add_cancel, zero_add] at hE
  have h2 := tendsto_sum_exhaust (h.summable_li_tail n).hasSum (S := h.cutoffZeros)
    (fun ρ hρ => h.mem_cutoff (h.root_of_mult hρ))
  refine ⟨_, (h2.add (hE.const_mul (n : ℂ))).congr fun T => ?_⟩
  rw [h.liCutoff_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  ring

end StripFunction

end ChaudharyKhmiriMazhouda
