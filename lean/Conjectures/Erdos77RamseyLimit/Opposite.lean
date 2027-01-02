import Conjectures.Erdos77RamseyLimit.Derivative

/-!
# Two opposite choices at the same order

If `m = M` and `L < M`, there are arbitrarily late intervals `[N, N ^ (1 + c)]` of orders on which
every near-maximizer of `b_0` is imbalanced, with both signs of the imbalance occurring.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-- Near the lower exponent, near-maximizers of `b_0` at orders slightly above `r(k)` are
imbalanced. -/
theorem forced_imbalance (hmM : expm = expM) {β γ : ℝ} (hγ : 0 < γ)
    (hβ : Real.exp β * ((1 + 2 * γ) * expL) < expM) :
    ∃ η > 0, ∃ k0 : ℕ, ∀ k ≥ k0, lg (r k) / k < expL + η → ∀ n : ℕ,
      (1 + γ) * lg (r k) ≤ lg n → lg n ≤ (1 + 2 * γ) * lg (r k) →
      ∀ G : SimpleGraph (Fin n), (1 - η) * B n ≤ bp G 0 → β < |imb G| := by
  by_contra hcon
  push Not at hcon
  have hL := expL_pos
  have hM := expM_pos
  choose k hk hkL n h1 h2 G hG hi using fun j : ℕ =>
    hcon (1 / ((j : ℝ) + 1)) (by positivity) (max j 3)
  have hη : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono (fun j => (le_max_left j 3).trans (hk j)) tendsto_id
  have hr : Tendsto (fun j => lg (r (k j))) atTop atTop :=
    tendsto_lg_nat.comp (rowA.T_tendsto.comp hkt)
  have hr0 : ∀ j, 0 < lg (r (k j)) := fun j => by
    have h3 : 3 ≤ k j := (le_max_right j 3).trans (hk j)
    have h4 : (0 : ℝ) < k j := by exact_mod_cast (by omega : 0 < k j)
    linarith [lg_r_ge h3]
  have hln : ∀ j, lg (r (k j)) ≤ lg (n j) := fun j => by nlinarith [h1 j, hr0 j]
  have hn : Tendsto n atTop atTop := by
    have h3 := tendsto_atTop_mono hln hr
    rw [tendsto_atTop]
    intro b
    filter_upwards [h3.eventually_gt_atTop (max 0 (lg b))] with i hi
    by_contra hc
    have h4 := max_lt_iff.1 hi
    rcases Nat.eq_zero_or_pos (n i) with h0 | h0
    · rw [h0] at h4; simp [lg] at h4
    · exact absurd (lg_mono (by exact_mod_cast h0)
        (show ((n i : ℕ) : ℝ) ≤ b by exact_mod_cast (not_le.1 hc).le)) (not_le.2 h4.2)
  have hB : Tendsto B atTop (𝓝 expM) := bd_B.tendsto hmM.ge le_rfl
  have hb : Tendsto (fun j => bp (G j) 0) atTop (𝓝 expM) := by
    have h3 := (hη.const_sub 1).mul (hB.comp hn)
    rw [sub_zero, one_mul] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 (hB.comp hn) (Eventually.of_forall hG) ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have := fin_nonempty hj
    have := bp_zero_le_B (G j)
    rwa [Fintype.card_fin] at this
  have he : Tendsto (fun j => lg (r (k j)) / k j) atTop (𝓝 expL) := by
    have h3 := hη.const_add expL
    rw [add_zero] at h3
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [expL_eq] at ha; exact hkt.eventually (rowA.bd_e.gt_of_liminf ha)
    · filter_upwards [h3.eventually (gt_mem_nhds ha)] with j hj using (hkL j).trans hj
  obtain ⟨H, hH, s, hs, hr'⟩ := retained hn hb
  have hlog := hH.logFull hn
  -- the comparison of the two sides in the limit
  have hq := (hs.mul (he.const_mul (1 + 2 * γ))).const_mul (Real.exp β)
  rw [one_mul] at hq
  have h3 := hq.eventually_lt hb hβ
  have h4 := (hlog.const_mul (1 + γ)).eventually (lt_mem_nhds (show 1 < (1 + γ) * 1 by linarith))
  obtain ⟨j, h3, h4, h5, h6, h7, h8⟩ := (h3.and (h4.and (hr'.and ((hs.eventually (lt_mem_nhds one_pos)).and
    ((hb.eventually (lt_mem_nhds hM)).and ((hlog.card hn).eventually_ge_atTop 1)))))).exists
  have hl := hr0 j
  have hlnj : 0 < lg (n j) := hl.trans_le (hln j)
  have hkj : (0 : ℝ) < k j := by
    exact_mod_cast (by have := (le_max_right j 3).trans (hk j); omega : 0 < k j)
  -- the retained graph is larger than `r(k)`
  have h9 : lg (r (k j)) < lg (H j).card := by
    rw [← mul_div_assoc, lt_div_iff₀ hlnj, one_mul] at h4
    have := (h1 j).trans_lt h4
    exact lt_of_mul_lt_mul_left this (by linarith)
  have h10 : k j < hom ((G j).induce (H j : Set (Fin (n j)))) := by
    by_contra hc
    have := card_le_r (G := (G j).induce (H j : Set (Fin (n j)))) (not_lt.1 hc)
    rw [show Fintype.card (H j : Set (Fin (n j))) = (H j).card by simp] at this
    exact absurd (lg_mono (by exact_mod_cast h8) (by exact_mod_cast this)) (not_le.2 h9)
  have h11 : (k j : ℝ) * bp (G j) 0 ≤ s j * (lg (n j) * Real.exp β) := by
    calc (k j : ℝ) * bp (G j) 0 ≤ hom ((G j).induce (H j : Set (Fin (n j)))) * bp (G j) 0 := by
          gcongr
      _ ≤ _ := h5
      _ ≤ _ := by gcongr; exact hi j
  have h12 : s j * (lg (n j) * Real.exp β) ≤ s j * ((1 + 2 * γ) * lg (r (k j)) * Real.exp β) := by
    gcongr; exact h2 j
  have h13 := mul_lt_mul_of_pos_left h3 hkj
  have e : (k j : ℝ) * (Real.exp β * (s j * ((1 + 2 * γ) * (lg (r (k j)) / k j))))
      = s j * ((1 + 2 * γ) * lg (r (k j)) * Real.exp β) := by field_simp
  rw [e] at h13
  linarith

/-- Both graphs of a complementary pair minimizing `α ω` are near-maximizers of `b_0`, and their
signed imbalances almost cancel. -/
theorem opposite_pair (hmM : expm = expM) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ τ > 0, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), (1 - δ n) * B n ≤ bp G 0 ∧
      (1 - δ n) * B n ≤ bp Gᶜ 0 ∧ |imb G + imb Gᶜ| < τ := by
  have hM := expM_pos
  have hB : Tendsto B atTop (𝓝 expM) := bd_B.tendsto hmM.ge le_rfl
  have hw : Tendsto (wmax 0) atTop (𝓝 expM) :=
    (bd_wmax (by norm_num) (by norm_num)).tendsto (by rw [liminf_wmax_zero, hmM])
      (by rw [limsup_wmax_zero])
  have hq := hw.div hB hM.ne'
  rw [div_self hM.ne'] at hq
  refine ⟨fun n => 1 - wmax 0 n / B n, by simpa using hq.const_sub 1, fun τ hτ => ?_⟩
  have h1 := ((Real.continuousAt_log hM.ne').tendsto.comp hB).sub
    ((Real.continuousAt_log hM.ne').tendsto.comp hw)
  rw [sub_self] at h1
  have h2 := h1.const_mul 2
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hτ), eventually_ge_atTop 2,
    hB.eventually (lt_mem_nhds hM), hw.eventually (lt_mem_nhds hM)] with n h3 h4 h5 h6
  have := fin_nonempty (show 1 ≤ n by omega)
  obtain ⟨G, hG⟩ := exists_wmax 0 n
  have hGc : wp Gᶜ 0 = wmax 0 n := by rw [wp_compl, neg_zero, hG]
  have e : (1 - (1 - wmax 0 n / B n)) * B n = wmax 0 n := by field_simp; ring
  have b1 := wp_le_bp G (p := 0) (by norm_num)
  have b2 := wp_le_bp Gᶜ (p := 0) (by norm_num)
  rw [hG] at b1; rw [hGc] at b2
  refine ⟨G, by rw [e]; exact b1, by rw [e]; exact b2, ?_⟩
  have c1 := bp_zero_le_B G
  have c2 := bp_zero_le_B Gᶜ
  rw [Fintype.card_fin] at c1 c2
  -- the imbalance in terms of the two homogeneous numbers
  have key : ∀ K : SimpleGraph (Fin n), wp K 0 = wmax 0 n → imb K
      = 1 / 2 * (Real.log K.cliqueNum - Real.log K.indepNum)
        + (Real.log (bp K 0) - Real.log (wmax 0 n)) := by
    intro K hK
    have hx : 0 < xG K := by linarith [one_le_x K]
    have hy : 0 < yG K := by linarith [one_le_y K]
    have ha : (0 : ℝ) < K.indepNum := by exact_mod_cast one_le_indep K
    have hl : 0 < lg n := lg_pos (by exact_mod_cast h4)
    have d1 := congrArg Real.log (bp_zero_sq K)
    have d2 := congrArg Real.log (wp_zero_sq K)
    have hy' : (0 : ℝ) < K.cliqueNum := hy
    rw [Fintype.card_fin, Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hx.ne' hy.ne'] at d1
    rw [Fintype.card_fin, Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul ha.ne' hy'.ne', hK] at d2
    rw [imb, Real.log_div hy.ne' hx.ne']
    have e2 : Real.log (yG K) = Real.log K.cliqueNum := rfl
    rw [e2] at d1 ⊢
    push_cast at d1 d2
    linarith
  rw [key G hG, key Gᶜ hGc, SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl]
  have d1 := Real.log_le_log h6 b1
  have d2 := Real.log_le_log h6 b2
  have d3 := Real.log_le_log (h6.trans_le b1) c1
  have d4 := Real.log_le_log (h6.trans_le b2) c2
  simp only [Function.comp_apply] at h3
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **Two opposite choices.**  Assume `m = M` and `L < M`, and let `0 < β < ln (M / L)`.  There are
`c, η > 0` and a sequence `δ → 0` such that for arbitrarily large `N` every order `n` in
`[N, N ^ (1 + c)]` has the following two properties.  Every graph with `b_0 ≥ (1 - η) B(n)` has
`|(1/2) ln (y / x)| > β`.  Some graph and its complement both have `b_0 ≥ (1 - δ n) B(n)`, where
`δ n ≤ η`, and their signed imbalances are below `-β` and above `β`. -/
theorem opposite_choices (hmM : expm = expM) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.log (expM / expL)) :
    ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ (N : ℝ) ^ (1 + c) →
        (∀ G : SimpleGraph (Fin n), (1 - η) * B n ≤ bp G 0 → β < |imb G|) ∧
        δ n ≤ η ∧ ∃ G : SimpleGraph (Fin n), (1 - δ n) * B n ≤ bp G 0 ∧ (1 - δ n) * B n ≤ bp Gᶜ 0 ∧
          imb G < -β ∧ β < imb Gᶜ := by
  have hL := expL_pos
  have hM := expM_pos
  obtain ⟨γ, hγ, hγβ⟩ : ∃ γ : ℝ, 0 < γ ∧ Real.exp β * ((1 + 2 * γ) * expL) < expM := by
    have h1 : Real.exp β * expL < expM := by
      have := (Real.lt_log_iff_exp_lt (div_pos hM hL)).1 hβ
      rwa [lt_div_iff₀ hL] at this
    have h2 : 0 < Real.exp β * expL := by positivity
    refine ⟨(expM - Real.exp β * expL) / (4 * (Real.exp β * expL)), div_pos (by linarith) (by positivity), ?_⟩
    have e : Real.exp β * ((1 + 2 * ((expM - Real.exp β * expL) / (4 * (Real.exp β * expL)))) * expL)
        = Real.exp β * expL + (expM - Real.exp β * expL) / 2 := by field_simp; ring
    rw [e]; linarith
  obtain ⟨η, hη, k0, hk0⟩ := forced_imbalance hmM hγ hγβ
  obtain ⟨δ, hδ, hpair⟩ := opposite_pair hmM
  refine ⟨γ / (2 * (1 + γ)), by positivity, η, hη, δ, hδ, fun N0 => ?_⟩
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((hpair β hβ0).and (hδ.eventually (gt_mem_nhds hη)))
  have hfreq : ∃ᶠ k in atTop, rowA.e k < expL + η := by
    refine frequently_lt_of_liminf_lt rowA.bd_e.le.isCoboundedUnder_ge ?_
    rw [← expL_eq]; linarith
  have hT : Tendsto (fun k : ℕ => lg (r k)) atTop atTop := tendsto_lg_nat.comp rowA.T_tendsto
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := (hfreq.and_eventually ((eventually_ge_atTop k0).and
    ((hT.eventually_ge_atTop ((1 + γ / (2 * (1 + γ))) / (γ / 2))).and
      ((rowA.T_tendsto.eventually_ge_atTop (max 2 (max N0 N1))).and (hT.eventually_gt_atTop 0))))).exists
  change max 2 (max N0 N1) ≤ r k at h4
  have hr2 : 2 ≤ r k := (le_max_left _ _).trans h4
  have hr0 : (0 : ℝ) < r k := by exact_mod_cast (by omega : 0 < r k)
  have hr1 : (1 : ℝ) ≤ r k := by exact_mod_cast (by omega : 1 ≤ r k)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈(r k : ℝ) ^ (1 + γ)⌉₊ := ⟨_, rfl⟩
  have hNl : (r k : ℝ) ^ (1 + γ) ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hp1 : (r k : ℝ) ≤ (r k : ℝ) ^ (1 + γ) := by
    calc (r k : ℝ) = (r k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hNu : (N : ℝ) ≤ 2 * (r k : ℝ) ^ (1 + γ) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (r k : ℝ) ^ (1 + γ) by positivity)).le
    rw [← hN] at this; linarith
  have hrN : r k ≤ N := by exact_mod_cast hp1.trans hNl
  have hN2 : 2 ≤ N := hr2.trans hrN
  have hmax := max_le_iff.1 ((le_max_right _ _).trans h4)
  refine ⟨N, hmax.1.trans hrN, hN2, fun n hn hn' => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a1 : (1 + γ) * lg (r k) ≤ lg n := by
    rw [← lg_rpow hr0]
    exact lg_mono (by positivity) (hNl.trans (by exact_mod_cast hn))
  have a2 : lg n ≤ (1 + 2 * γ) * lg (r k) := by
    have b1 := lg_mono hn0 hn'
    have b2 := lg_mono hN0 hNu
    rw [lg_rpow hN0] at b1
    rw [lg_mul (by norm_num) (by positivity), lg_two, lg_rpow hr0] at b2
    rw [div_le_iff₀ (by positivity)] at h3
    have b3 : (1 + γ / (2 * (1 + γ))) * lg N
        ≤ (1 + γ / (2 * (1 + γ))) * (1 + (1 + γ) * lg (r k)) := by gcongr
    have b4 : (1 + γ / (2 * (1 + γ))) * (1 + (1 + γ) * lg (r k))
        = (1 + γ / (2 * (1 + γ))) + (1 + 3 / 2 * γ) * lg (r k) := by field_simp; ring
    linarith
  have hall := hk0 k h2 h1 n a1 a2
  obtain ⟨⟨G, c1, c2, c3⟩, c4⟩ := hN1 n (hmax.2.trans (hrN.trans hn))
  refine ⟨hall, c4.le, ?_⟩
  have hBn : 0 ≤ B n := B_nonneg n
  have c5 : (1 - η) * B n ≤ (1 - δ n) * B n := by gcongr
  have d1 := hall G (c5.trans c1)
  have d2 := hall Gᶜ (c5.trans c2)
  have d3 := abs_lt.1 c3
  rcases lt_abs.1 d1 with g1 | g1 <;> rcases lt_abs.1 d2 with g2 | g2
  · linarith
  · exact ⟨Gᶜ, c2, by rwa [compl_compl], by linarith, by rwa [compl_compl]⟩
  · exact ⟨G, c1, c2, by linarith, g2⟩
  · linarith

end Erdos77RamseyLimit
