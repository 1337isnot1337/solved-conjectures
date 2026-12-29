import Mathlib.Tactic.IntervalCases
import Conjectures.BukhZeroSumSphere.Scalars
import Conjectures.BukhZeroSumSphere.Score

/-!
# Strict upper bounds in fixed dimensions

The rational checks for the dimensions `3, 5, 6, 8, 10, 12, 14, 16, 24`. Each bound holds in all
larger dimensions as well.
-/

noncomputable section

open MeasureTheory Filter Topology Module

namespace BukhZeroSumSphere

/-- If the spectral inequality fails at `β₀`, then the density is strictly below `(1 + β₀) / 2`. -/
theorem strict_bound {d : ℕ} (hd : 2 ≤ d) {a b β₀ r : ℝ} (hab : 0 < a + b) (hab' : b - a ≤ 2)
    (hq : ∀ j, Even j → 0 < j → qev (d - 1) (1 / 2) j ∈ Set.Icc (-a) b) (hβ : 0 < β₀)
    (hr : (2 * β₀ + (b - a) * (1 - β₀)) / (a + b) = r) (hr0 : 0 < r)
    (h : (2 - r ^ 2 - β₀ * (1 + β₀)) ^ 2 < 4 * r ^ 2 * (β₀ * (1 + β₀))) :
    maxDensity d < (1 + β₀) / 2 := by
  have := nontrivial_eu (show 1 ≤ d by lia)
  let φ : ℝ → ℝ := fun β => (2 * β + (b - a) * (1 - β)) / (a + b) - (√2 - √(β * (1 + β)))
  have hφ : Continuous φ := by fun_prop
  have hφ0 : 0 < φ β₀ := by
    have hc : 0 ≤ β₀ * (1 + β₀) := by positivity
    have h1 := Real.sq_sqrt hc
    have h2 : 2 - r ^ 2 - β₀ * (1 + β₀) < 2 * r * √(β₀ * (1 + β₀)) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, h1]; linarith
    have h3 : √2 < r + √(β₀ * (1 + β₀)) := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    simp only [φ, hr]
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hφ.continuousAt.eventually (lt_mem_nhds hφ0))
  set β₁ := β₀ - min (δ / 2) (β₀ / 2) with hβ₁
  have hm : 0 < min (δ / 2) (β₀ / 2) := by positivity
  have hm1 := min_le_left (δ / 2) (β₀ / 2)
  have hm2 := min_le_right (δ / 2) (β₀ / 2)
  have hφ1 : 0 < φ β₁ := by
    refine hball ?_
    rw [Real.dist_eq, hβ₁, show β₀ - min (δ / 2) (β₀ / 2) - β₀ = -min (δ / 2) (β₀ / 2) by ring,
      abs_neg, abs_of_pos hm]
    linarith
  have hβ1 : 0 < β₁ := by linarith
  refine lt_of_le_of_lt (maxDensity_le (by lia) (c := (1 + β₁) / 2) fun S hS => ?_) (by linarith)
  by_contra hcon
  rw [not_le] at hcon
  set β := 2 * (sph (Eu d)).real S - 1 with hβdef
  have h1 : β₁ < β := by linarith
  have h2 := spectral_inequality (by rw [finrank_euclideanSpace_fin]; exact hd) hS hab
    (by rw [finrank_euclideanSpace_fin]; exact hq) hβdef (hβ1.trans h1)
  have h3 : √(β₁ * (1 + β₁)) ≤ √(β * (1 + β)) := Real.sqrt_le_sqrt (by nlinarith)
  have h4 : (2 * β₁ + (b - a) * (1 - β₁)) / (a + b) ≤ (2 * β + (b - a) * (1 - β)) / (a + b) :=
    div_le_div_of_nonneg_right (by nlinarith) hab.le
  simp only [φ] at hφ1
  linarith

theorem qev_step {n j : ℕ} {x y z : ℝ} (hn : 0 < n) (h0 : qev n (1 / 2) j = x)
    (h1 : qev n (1 / 2) (j + 1) = y)
    (h : z = ((2 * (j + 1) + n - 1) * (1 / 2) * y - (j + 1) * x) / (j + n)) :
    qev n (1 / 2) (j + 2) = z := by
  rw [qev_succ_succ hn, h0, h1, h]

/-- A finite check that bounds all eigenvalues in positive even degrees. -/
theorem qev_mem {n J : ℕ} {a b m : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hma : m ≤ a) (hmb : m ≤ b)
    (h : 4 * energy n (1 / 2) J ≤ 3 * m ^ 2)
    (h' : ∀ j, Even j → 0 < j → j ≤ J → qev n (1 / 2) j ∈ Set.Icc (-a) b) :
    ∀ j, Even j → 0 < j → qev n (1 / 2) j ∈ Set.Icc (-a) b := by
  intro j hj hj'
  by_cases hJ : j ≤ J
  · exact h' j hj hj' hJ
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj'
    rw [zero_add] at hJ ⊢
    have h1 := qev_sq_le hn (1 / 2) (show J ≤ l by lia)
    have h2 : |qev n (1 / 2) (l + 1)| ≤ m := abs_le_of_sq_le_sq (by linarith) hm
    obtain ⟨h3, h4⟩ := abs_le.mp h2
    constructor <;> linarith

theorem maxDensity_3 : maxDensity 3 < 5/8 := by
  have q0 := qev_zero 2 (1 / 2)
  have q1 := qev_one 2 (1 / 2)
  have q2 : qev 2 (1 / 2) 2 = -1/8 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 2 (1 / 2) 3 = -7/16 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 2 (1 / 2) 4 = -37/128 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 2 (1 / 2) 5 = 23/256 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 2 (1 / 2) 6 = 331/1024 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have q7 : qev 2 (1 / 2) 7 = 457/2048 := qev_step (j := 5) (by norm_num) q5 q6 (by norm_num)
  have q8 : qev 2 (1 / 2) 8 = -2413/32768 := qev_step (j := 6) (by norm_num) q6 q7 (by norm_num)
  have q9 : qev 2 (1 / 2) 9 = -17557/65536 := qev_step (j := 7) (by norm_num) q7 q8 (by norm_num)
  have h : maxDensity 3 < (1 + 1/4) / 2 := by
    refine strict_bound (a := 37/128) (b := 331/1024) (r := 2153/2508) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 8) (m := 37/128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q9, q8]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 2 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 2 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 2 (1 / 2) 6 ∈ _
        rw [q6]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 2 (1 / 2) 8 ∈ _
        rw [q8]; constructor <;> norm_num
  norm_num at h ⊢
  exact h

theorem maxDensity_5 : maxDensity 5 < 23/40 := by
  have q0 := qev_zero 4 (1 / 2)
  have q1 := qev_one 4 (1 / 2)
  have q2 : qev 4 (1 / 2) 2 = 1/16 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 4 (1 / 2) 3 = -5/32 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 4 (1 / 2) 4 = -19/128 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 4 (1 / 2) 5 = -7/256 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 4 (1 / 2) 6 = 289/4096 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 5 < (1 + 3/20) / 2 := by
    refine strict_bound (a := 19/128) (b := 7/64) (r := 683/660) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 7/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 4 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 4 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

theorem maxDensity_6 : maxDensity 6 < 14/25 := by
  have q0 := qev_zero 5 (1 / 2)
  have q1 := qev_one 5 (1 / 2)
  have q2 : qev 5 (1 / 2) 2 = 1/10 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 5 (1 / 2) 3 = -1/10 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 5 (1 / 2) 4 = -4/35 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 5 (1 / 2) 5 = -1/28 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 5 (1 / 2) 6 = 1/28 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 6 < (1 + 3/25) / 2 := by
    refine strict_bound (a := 4/35) (b := 1/10) (r := 398/375) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 5 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 5 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

theorem maxDensity_8 : maxDensity 8 < 6/11 := by
  have q0 := qev_zero 7 (1 / 2)
  have q1 := qev_one 7 (1 / 2)
  have q2 : qev 7 (1 / 2) 2 = 1/7 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 7 (1 / 2) 3 = -1/28 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 7 (1 / 2) 4 = -1/14 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 7 (1 / 2) 5 = -1/28 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 7 (1 / 2) 6 = 1/154 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 8 < (1 + 1/11) / 2 := by
    refine strict_bound (a := 1/14) (b := 1/7) (r := 38/33) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 1/14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 7 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 7 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

theorem maxDensity_10 : maxDensity 10 < 8/15 := by
  have q0 := qev_zero 9 (1 / 2)
  have q1 := qev_one 9 (1 / 2)
  have q2 : qev 9 (1 / 2) 2 = 1/6 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 9 (1 / 2) 3 = 0 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 9 (1 / 2) 4 = -1/22 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 9 (1 / 2) 5 = -1/33 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 9 (1 / 2) 6 = -1/286 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 10 < (1 + 1/15) / 2 := by
    refine strict_bound (a := 1/22) (b := 1/6) (r := 122/105) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 1/22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 9 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 9 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

theorem maxDensity_12 : maxDensity 12 < 10/19 := by
  have q0 := qev_zero 11 (1 / 2)
  have q1 := qev_one 11 (1 / 2)
  have q2 : qev 11 (1 / 2) 2 = 2/11 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 11 (1 / 2) 3 = 1/44 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 11 (1 / 2) 4 = -4/143 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 11 (1 / 2) 5 = -7/286 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 11 (1 / 2) 6 = -1/143 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 12 < (1 + 1/19) / 2 := by
    refine strict_bound (a := 4/143) (b := 2/11) (r := 341/285) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 4/143) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 11 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 11 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

theorem maxDensity_14 : maxDensity 14 < 25/48 := by
  have q0 := qev_zero 13 (1 / 2)
  have q1 := qev_one 13 (1 / 2)
  have q2 : qev 13 (1 / 2) 2 = 5/26 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 13 (1 / 2) 3 = 1/26 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 13 (1 / 2) 4 = -1/65 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 13 (1 / 2) 5 = -1/52 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 13 (1 / 2) 6 = -7/884 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have q7 : qev 13 (1 / 2) 7 = 1/884 := qev_step (j := 5) (by norm_num) q5 q6 (by norm_num)
  have h : maxDensity 14 < (1 + 1/24) / 2 := by
    refine strict_bound (a := 1/65) (b := 5/26) (r := 263/216) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 6) (m := 1/65) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q7, q6]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 13 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 13 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 13 (1 / 2) 6 ∈ _
        rw [q6]; constructor <;> norm_num
  norm_num at h ⊢
  exact h

theorem maxDensity_16 : maxDensity 16 < 14/27 := by
  have q0 := qev_zero 15 (1 / 2)
  have q1 := qev_one 15 (1 / 2)
  have q2 : qev 15 (1 / 2) 2 = 1/5 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 15 (1 / 2) 3 = 1/20 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 15 (1 / 2) 4 = -1/170 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 15 (1 / 2) 5 = -1/68 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 15 (1 / 2) 6 = -5/646 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have q7 : qev 15 (1 / 2) 7 = -1/1615 := qev_step (j := 5) (by norm_num) q5 q6 (by norm_num)
  have h : maxDensity 16 < (1 + 1/27) / 2 := by
    refine strict_bound (a := 1/100) (b := 1/5) (r := 694/567) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 6) (m := 1/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q7, q6]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 15 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 15 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 15 (1 / 2) 6 ∈ _
        rw [q6]; constructor <;> norm_num
  norm_num at h ⊢
  exact h

theorem maxDensity_24 : maxDensity 24 < 31/60 := by
  have q0 := qev_zero 23 (1 / 2)
  have q1 := qev_one 23 (1 / 2)
  have q2 : qev 23 (1 / 2) 2 = 5/23 := qev_step (j := 0) (by norm_num) q0 q1 (by norm_num)
  have q3 : qev 23 (1 / 2) 3 = 7/92 := qev_step (j := 1) (by norm_num) q1 q2 (by norm_num)
  have q4 : qev 23 (1 / 2) 4 = 19/1150 := qev_step (j := 2) (by norm_num) q2 q3 (by norm_num)
  have q5 : qev 23 (1 / 2) 5 = -1/460 := qev_step (j := 3) (by norm_num) q3 q4 (by norm_num)
  have q6 : qev 23 (1 / 2) 6 = -1/230 := qev_step (j := 4) (by norm_num) q4 q5 (by norm_num)
  have h : maxDensity 24 < (1 + 1/30) / 2 := by
    refine strict_bound (a := 1/230) (b := 5/23) (r := 209/170) (by norm_num) (by norm_num) (by norm_num)
      (qev_mem (J := 5) (m := 1/230) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [energy, q6, q5]; norm_num
    · intro i hi hi' hi''
      interval_cases i
      · exact absurd hi (by decide)
      · change qev 23 (1 / 2) 2 ∈ _
        rw [q2]; constructor <;> norm_num
      · exact absurd hi (by decide)
      · change qev 23 (1 / 2) 4 ∈ _
        rw [q4]; constructor <;> norm_num
      · exact absurd hi (by decide)
  norm_num at h ⊢
  exact h

/-- The table of strict upper bounds, each valid in all larger dimensions. -/
theorem maxDensity_table :
    (∀ d ≥ 3, maxDensity d < 5 / 8) ∧ (∀ d ≥ 5, maxDensity d < 23 / 40) ∧
    (∀ d ≥ 6, maxDensity d < 14 / 25) ∧ (∀ d ≥ 8, maxDensity d < 6 / 11) ∧
    (∀ d ≥ 10, maxDensity d < 8 / 15) ∧ (∀ d ≥ 12, maxDensity d < 10 / 19) ∧
    (∀ d ≥ 14, maxDensity d < 25 / 48) ∧ (∀ d ≥ 16, maxDensity d < 14 / 27) ∧
    ∀ d ≥ 24, maxDensity d < 31 / 60 :=
  ⟨fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_3,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_5,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_6,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_8,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_10,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_12,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_14,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_16,
    fun _ h => (maxDensity_anti (by norm_num) h).trans_lt maxDensity_24⟩

/-- The bound in dimension five is below `71 / 120`. -/
theorem maxDensity_5_lt : maxDensity 5 < 71 / 120 := maxDensity_5.trans (by norm_num)

/-- For `d = 3` and `5 ≤ d ≤ 29` the density is strictly below the two bounds
`⌊(d + 1) ^ 2 / 2⌋ / (d (d + 1))` and `⌊d ^ 2 / 2⌋ / (d (d - 1))`. -/
theorem maxDensity_lt_previous {d : ℕ} (h : d = 3 ∨ 5 ≤ d ∧ d ≤ 29) :
    maxDensity d < ((d + 1) ^ 2 / 2 : ℕ) / (d * (d + 1) : ℝ) ∧
      maxDensity d < (d ^ 2 / 2 : ℕ) / (d * (d - 1) : ℝ) := by
  obtain ⟨t3, t5, t6, t8, t10, t12, t14, t16, t24⟩ := maxDensity_table
  rcases h with rfl | ⟨h1, h2⟩
  · have := t3 3 le_rfl
    constructor <;> refine this.trans_le ?_ <;> norm_num
  · rcases lt_or_ge d 6 with h | h
    · have := t5 d h1
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 8 with h | h'
    · have := t6 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 10 with h | h'
    · have := t8 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 12 with h | h'
    · have := t10 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 14 with h | h'
    · have := t12 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 16 with h | h'
    · have := t14 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    rcases lt_or_ge d 24 with h | h'
    · have := t16 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num
    · have := t24 d (by lia)
      constructor <;> refine this.trans_le ?_ <;> interval_cases d <;> norm_num

end BukhZeroSumSphere
