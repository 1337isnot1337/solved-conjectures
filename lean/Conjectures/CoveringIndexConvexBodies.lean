import Conjectures.CoveringIndexConvexBodies.BallBound
import Conjectures.CoveringIndexConvexBodies.TheoremOne
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Three problems of Bezdek and Khan on the covering index

Formalization of `results/covering-index-convex-bodies/PROOF.md`. For a convex body `K` let
`covNum l K` be the least number of translates of `l • K` that cover `K`, and let `coin K` be the
infimum of `covNum l K / (1 - l)` over `0 < l ≤ 1 / 2`.

* Theorem 1 (Problems 1 and 2) is in `CoveringIndexConvexBodies.TheoremOne`:
  `coin_hexH_prod_cube_le`, `le_coin_hexK_prod_cube`, `coin_jump_banachMazur`,
  `not_upperSemicontinuous_banachMazur`, `not_upperSemicontinuousOn_hausdorff`,
  `exists_coin_add_neg_lt` and `exists_coin_sum_lt`.
* Theorem 2 (Problem 3) is in this file, together with Proposition 7 (`coin_discPow`,
  `coin_discPow_prod_cube`) and Proposition 11 (`coin_ball_le`, `ballBound_lt`):
  `coin_ball_lt_coin_discPow`, `coin_ball_lt_coin_discPow_prod`, `ball_not_maximizer`,
  `quotient_growth_even` and `quotient_growth_odd`.
-/

open Set Metric Module Filter Topology
open scoped Real

namespace CoveringIndexConvexBodies

lemma sqrt_seven_pow_two_mul (k : ℕ) : √7 ^ (2 * k) = 7 ^ k := by
  rw [pow_mul, Real.sq_sqrt (by norm_num)]

lemma two_lt_sqrt_seven : 2 < √7 := Real.lt_sqrt_of_sq_lt (by norm_num)

lemma four_mul_le_even {k : ℕ} (hk : 1 ≤ k) : 4 * √7 ^ (2 * k - 1) ≤ 2 * 7 ^ k := by
  have h : (7 : ℝ) ^ k = √7 * √7 ^ (2 * k - 1) := by
    rw [← sqrt_seven_pow_two_mul, ← pow_succ']
    congr 1
    omega
  have h1 : 0 < √7 ^ (2 * k - 1) := by positivity
  rw [h]
  nlinarith [two_lt_sqrt_seven]

/-- The value `coin (D ^ k × [-1, 1]) = 4 * 7 ^ k` for `k ≥ 2`. -/
theorem coin_discPow_prod_interval {k : ℕ} (hk : 2 ≤ k) :
    coin (discPow k ×ˢ cube 1) = 4 * 7 ^ k := by
  rw [coin_discPow_prod_cube hk]
  norm_num

/-- **Theorem 2, even dimension.** For even `d = 2 k ≥ 26` the covering index of the unit ball
of `ℝ ^ d` is smaller than the covering index of `D ^ k`. -/
theorem coin_ball_lt_coin_discPow {k : ℕ} (hk : 26 ≤ 2 * k) :
    coin (closedBall (0 : Euc (2 * k)) 1) < coin (discPow k) := by
  rw [coin_discPow (by omega)]
  exact ((coin_ball_le hk).trans_lt (ballBound_lt_sqrt hk)).trans_le (four_mul_le_even (by omega))

/-- **Theorem 2, odd dimension.** For odd `d = 2 k + 1 ≥ 26` the covering index of the unit ball
of `ℝ ^ d` is smaller than the covering index of `D ^ k × [-1, 1]`. -/
theorem coin_ball_lt_coin_discPow_prod {k : ℕ} (hk : 26 ≤ 2 * k + 1) :
    coin (closedBall (0 : Euc (2 * k + 1)) 1) < coin (discPow k ×ˢ cube 1) := by
  rw [coin_discPow_prod_interval (by omega), ← sqrt_seven_pow_two_mul]
  exact (coin_ball_le hk).trans_lt (ballBound_lt_sqrt hk)

/-- **Problem 3 of Bezdek and Khan.** For every `d ≥ 26` some `d`-dimensional convex body in
`ℝ ^ d` has a larger covering index than the unit ball. -/
theorem ball_not_maximizer {d : ℕ} (hd : 26 ≤ d) :
    ∃ K : ConvexBody (Euc d), (interior (K : Set (Euc d))).Nonempty ∧
      coin (closedBall (0 : Euc d) 1) < coin (K : Set (Euc d)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · let e : (Fin k → Euc 2) ≃L[ℝ] Euc (2 * k) := ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_pi_fintype, finrank_euclideanSpace_fin]
      simp [mul_comm])
    have h := (isBody_discPow k).image e
    refine ⟨h.toConvexBody, h.interior, (coin_ball_lt_coin_discPow hd).trans_eq ?_⟩
    exact (coin_linear_image e.toLinearEquiv).symm
  · let e : ((Fin k → Euc 2) × (Fin 1 → ℝ)) ≃L[ℝ] Euc (2 * k + 1) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [finrank_prod, finrank_pi_fintype, finrank_euclideanSpace_fin, finrank_fin_fun]
        simp [mul_comm])
    have h := ((isBody_discPow k).prod (isBody_cube 1)).image e
    refine ⟨h.toConvexBody, h.interior, (coin_ball_lt_coin_discPow_prod hd).trans_eq ?_⟩
    exact (coin_linear_image e.toLinearEquiv).symm

/-- `(√7 / 2 - ε) ^ d * coin (B ^ d) ≤ 4 * √7 ^ (d - 1)` for all large `d`. -/
lemma growth_aux {ε : ℝ} (h0 : 0 < ε) (h1 : ε < √7 / 2) :
    ∃ d₀ : ℕ, 26 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      (√7 / 2 - ε) ^ d * coin (closedBall (0 : Euc d) 1) ≤ 4 * √7 ^ (d - 1) := by
  have h7 : 0 < √7 := by positivity
  set q := (√7 / 2 - ε) / (√7 / 2) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 3 hq0 hq1
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 4 / (50 * √7) by positivity))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  refine ⟨max n 26, le_max_right _ _, fun d hd => ?_⟩
  have hd26 : 26 ≤ d := (le_max_right _ _).trans hd
  have h2 := (hn d ((le_max_left _ _).trans hd)).le
  have h3 := (coin_ball_le hd26).trans (ballBound_le_crude hd26)
  have h4 : √7 ^ d = √7 * √7 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h5 : (√7 / 2 - ε) ^ d = q ^ d * (√7 / 2) ^ d := by
    rw [← mul_pow, hq, div_mul_cancel₀ _ (by positivity)]
  calc (√7 / 2 - ε) ^ d * coin (closedBall (0 : Euc d) 1)
      ≤ (√7 / 2 - ε) ^ d * (50 * (d ^ 3 * 2 ^ d)) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) d)
    _ = (d ^ 3 * q ^ d) * (50 * √7 ^ d) := by
        have h6 : √7 ^ d = (√7 / 2) ^ d * 2 ^ d := by
          rw [← mul_pow]
          congr 1
          ring
        rw [h5, h6]
        ring
    _ ≤ 4 / (50 * √7) * (50 * √7 ^ d) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 4 * √7 ^ (d - 1) := by
        rw [h4]
        field_simp

lemma coin_ball_pos (d : ℕ) : 0 < coin (closedBall (0 : Euc d) 1) :=
  one_pos.trans_le (isBody_closedBall 0).one_le_coin

/-- **Theorem 2, growth, even dimensions.** For every `0 < ε < √7 / 2` and all large even
`d = 2 k`, the quotient of `coin (D ^ k)` and `coin (B ^ d)` is at least `(√7 / 2 - ε) ^ d`. -/
theorem quotient_growth_even {ε : ℝ} (h0 : 0 < ε) (h1 : ε < √7 / 2) :
    ∃ d₀ : ℕ, ∀ k : ℕ, d₀ ≤ 2 * k → (√7 / 2 - ε) ^ (2 * k) ≤
      coin (discPow k) / coin (closedBall (0 : Euc (2 * k)) 1) := by
  obtain ⟨d₀, hd₀, h⟩ := growth_aux h0 h1
  refine ⟨d₀, fun k hk => (le_div_iff₀ (coin_ball_pos _)).2 ((h _ hk).trans ?_)⟩
  rw [coin_discPow (by omega)]
  exact four_mul_le_even (by omega)

/-- **Theorem 2, growth, odd dimensions.** For every `0 < ε < √7 / 2` and all large odd
`d = 2 k + 1`, the quotient of `coin (D ^ k × [-1, 1])` and `coin (B ^ d)` is at least
`(√7 / 2 - ε) ^ d`. -/
theorem quotient_growth_odd {ε : ℝ} (h0 : 0 < ε) (h1 : ε < √7 / 2) :
    ∃ d₀ : ℕ, ∀ k : ℕ, d₀ ≤ 2 * k + 1 → (√7 / 2 - ε) ^ (2 * k + 1) ≤
      coin (discPow k ×ˢ cube 1) / coin (closedBall (0 : Euc (2 * k + 1)) 1) := by
  obtain ⟨d₀, hd₀, h⟩ := growth_aux h0 h1
  refine ⟨d₀, fun k hk => (le_div_iff₀ (coin_ball_pos _)).2 ((h _ hk).trans_eq ?_)⟩
  rw [coin_discPow_prod_interval (by omega), Nat.add_sub_cancel, sqrt_seven_pow_two_mul]

/-! ### Further checks and the difference body -/

section Extra
open scoped Pointwise
open MeasureTheory

/-- The covering index of a cube is `2 ^ (m + 1)` for `m ≥ 1`, the value of Bezdek and Khan. -/
theorem coin_cube {m : ℕ} (hm : 1 ≤ m) : coin (cube m) = 2 ^ (m + 1) := by
  apply le_antisymm
  · obtain ⟨t, ht, hc⟩ := cube_half_cover m
    have h := coin_le_two_mul (covNum_le ht hc)
    push_cast at h
    rwa [pow_succ']
  · refine le_coin fun l hl hl' => ?_
    obtain ⟨t, ht, hc⟩ := exists_cover_card ((isBody_cube m).exists_cover hl.ne')
    have h1 := measure_le_card (volume : Measure (Fin m → ℝ)) (fun c => le_of_eq (by
      rw [measure_vadd, Measure.addHaar_smul, finrank_fin_fun, abs_of_pos (pow_pos hl m)])) ht
    have hfin : volume (cube m) ≠ ⊤ := (isBody_cube m).compact.measure_ne_top
    have hpos : 0 < (volume (cube m)).toReal := ENNReal.toReal_pos
      ((Measure.measure_pos_of_nonempty_interior _ (isBody_cube m).interior).ne') hfin
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_pos hl m).le, hc, ← mul_assoc] at h2
    have h3 : 1 ≤ (covNum l (cube m) : ℝ) * l ^ m := by
      by_contra h
      nlinarith [not_le.1 h]
    have h4 : (2 * l) ^ m ≤ 2 * l := by
      simpa using pow_le_pow_of_le_one (by linarith) (by linarith) hm
    have h5 : 2 ^ (m + 1) * (1 - l) * l ^ m ≤ 1 := by
      have : (2 : ℝ) ^ (m + 1) * (1 - l) * l ^ m = 2 * (1 - l) * (2 * l) ^ m := by
        rw [mul_pow]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (1 - l) by linarith),
        sq_nonneg (2 * l - 1)]
    exact le_of_mul_le_mul_right (h5.trans h3) (pow_pos hl m)

/-- The Banach–Mazur distance of a body to itself is one. -/
theorem IsBody.bmDist_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    (hK : IsBody K) : bmDist K K = 1 := by
  refine le_antisymm (csInf_le ⟨1, fun r hr => hr.1⟩ ?_) (hK.one_le_bmDist hK)
  obtain ⟨a, ha⟩ := hK.nonempty
  refine ⟨le_rfl, a, ha, a, ha, LinearEquiv.refl ℝ V, ?_, ?_⟩
  · exact fun x hx => ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, one_smul ℝ x⟩

/-- `coin K ≤ coin (K - K)` fails in every dimension `d ≥ 2`. -/
theorem not_forall_coin_le_coin_sub {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∀ K : ConvexBody (Euc d), (interior (K : Set (Euc d))).Nonempty →
      coin (K : Set (Euc d)) ≤ coin ((K : Set (Euc d)) - (K : Set (Euc d))) := by
  intro h
  obtain ⟨K, hK, h1, -⟩ := exists_coin_add_neg_lt hd
  rw [← sub_eq_add_neg] at h1
  exact absurd (h K hK) (not_le.2 h1)

end Extra

end CoveringIndexConvexBodies
