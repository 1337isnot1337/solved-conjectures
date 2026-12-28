import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# The constant 16

The three products in the proof of Theorem 2, with `b = 1/3`, are together at most `16 ^ n`. The
written proof compares the sums of the logarithms with the integrals `I₁`, `I₂`, `I₃`. Here the
antiderivatives of the integrands are used directly.
-/

open Finset

namespace DiscriminantsAndCapacity

private lemma log_step {y : ℝ} (hy : 0 < y) :
    Real.log y + 1 ≤ (y + 1) * Real.log (y + 1) - y * Real.log y := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / (y + 1) by positivity)
  rw [Real.log_div hy.ne' (by positivity)] at h
  have h2 : y / (y + 1) - 1 = -(1 / (y + 1)) := by field_simp; ring
  rw [h2] at h
  have h3 : (y + 1) * (1 / (y + 1)) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ y + 1 by positivity)]

/-- The first product: `∑ log (1 + 3 k / n) ≤ n ((4/3) log 4 - 1)`. -/
lemma sum_first (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range n, Real.log (1 + 3 * k / n) ≤ n * (4 / 3 * Real.log 4 - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ m : ℕ, ∑ k ∈ range m, Real.log (k + n / 3 : ℝ) + m ≤
      (m + n / 3 : ℝ) * Real.log (m + n / 3) - n / 3 * Real.log (n / 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := log_step (show (0 : ℝ) < m + n / 3 by positivity)
      push_cast
      rw [show (m + 1 + n / 3 : ℝ) = m + n / 3 + 1 by ring]
      linarith
  have h1 : ∀ k ∈ range n, Real.log (1 + 3 * k / n) =
      Real.log (k + n / 3 : ℝ) - Real.log (n / 3) := by
    intro k _
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
  have h2 : Real.log (n + n / 3 : ℝ) = Real.log 4 + Real.log (n / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have := key n
  rw [h2] at this
  linarith

private lemma log_one_add_exp_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.log (1 + Real.exp x) ≤
      (1 - x) * Real.log 2 + x * Real.log (1 + Real.exp 1) := by
  have he := Real.exp_pos 1
  set A : ℝ := (2 : ℝ) ^ (1 - x) * (1 + Real.exp 1) ^ x with hA
  have hApos : 0 < A := by positivity
  have hle : 1 + Real.exp x ≤ A := by
    have g1 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show 0 ≤ 1 / (1 + Real.exp 1) by positivity) (by ring)
    have g2 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show 0 ≤ Real.exp 1 / (1 + Real.exp 1) by positivity)
      (by ring)
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by positivity) (by positivity),
      Real.one_rpow] at g1 g2
    rw [Real.one_rpow] at g1
    rw [← Real.exp_mul, one_mul] at g2
    have hs : (1 + Real.exp x) / A ≤ 1 := by
      calc (1 + Real.exp x) / A = 1 / (2 : ℝ) ^ (1 - x) * (1 / (1 + Real.exp 1) ^ x) +
            1 / (2 : ℝ) ^ (1 - x) * (Real.exp x / (1 + Real.exp 1) ^ x) := by
              rw [hA]; field_simp
        _ ≤ _ := add_le_add g1 g2
        _ = 1 := by field_simp; ring
    rwa [div_le_one hApos] at hs
  calc _ ≤ Real.log A := Real.log_le_log (by positivity) hle
    _ = _ := by
      rw [hA, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
        Real.log_rpow (by positivity)]

/-- The second product: `∑ log (1 + e^{k/n}) ≤ n (log 2 + log (1 + e)) / 2`. -/
lemma sum_second (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range n, Real.log (1 + Real.exp (k / n)) ≤
      n * ((Real.log 2 + Real.log (1 + Real.exp 1)) / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 ≤ Real.log (1 + Real.exp 1) - Real.log 2 :=
    sub_nonneg.2 (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hsum : 2 * ∑ k ∈ range n, (k / n : ℝ) ≤ n := by
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ hn']
    have h : ∀ m : ℕ, 2 * ∑ k ∈ range m, (k : ℝ) ≤ m * m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; push_cast; linarith
    exact h n
  calc _ ≤ ∑ k ∈ range n, (Real.log 2 +
        (k / n : ℝ) * (Real.log (1 + Real.exp 1) - Real.log 2)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hk).le
        have := log_one_add_exp_le (x := k / n) (by positivity) ((div_le_one hn').2 hk')
        linarith
    _ = n * Real.log 2 +
        (∑ k ∈ range n, (k / n : ℝ)) * (Real.log (1 + Real.exp 1) - Real.log 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    _ ≤ _ := by nlinarith

private lemma mul_log_mono {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    x * (Real.log (x + 1) - Real.log x) ≤ (x + b) * (Real.log (x + 1 + b) - Real.log (x + b)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, zero_add]
    exact mul_nonneg (by positivity)
      (sub_nonneg.2 (Real.log_le_log (by positivity) (by linarith)))
  have h := one_add_mul_self_le_rpow_one_add (s := 1 / (x + b))
    (by have : (0 : ℝ) ≤ 1 / (x + b) := by positivity
        linarith) (p := (x + b) / x) (by rw [le_div_iff₀ hx]; linarith)
  have h1 : 1 + (x + b) / x * (1 / (x + b)) = (x + 1) / x := by field_simp
  have h2 : 1 + 1 / (x + b) = (x + 1 + b) / (x + b) := by field_simp; ring
  rw [h1, h2] at h
  have h3 := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), div_mul_eq_mul_div, le_div_iff₀ hx] at h3
  linarith

/-- The first part of the third product. -/
lemma sum_third_first (n : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ range n, Real.log (1 + n / (3 * (l + 1))) ≤
      n * (4 / 3 * Real.log (4 / 3) + 1 / 3 * Real.log 3) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ m : ℕ, ∑ l ∈ range m, Real.log (1 + n / (3 * (l + 1))) ≤
      (m + n / 3 : ℝ) * Real.log (m + n / 3) - m * Real.log m - n / 3 * Real.log (n / 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : Real.log (1 + n / (3 * (m + 1)) : ℝ) =
          Real.log (m + 1 + n / 3) - Real.log (m + 1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      have h2 := mul_log_mono (x := m) (b := n / 3) (by positivity) (by positivity)
      rw [h1]
      push_cast
      linarith
  refine (key n).trans (le_of_eq ?_)
  have h1 : Real.log (n + n / 3 : ℝ) = Real.log (4 / 3) + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h2 : Real.log (n / 3 : ℝ) = Real.log n - Real.log 3 :=
    Real.log_div (by positivity) (by norm_num)
  rw [h1, h2]
  ring

/-- The second part of the third product. -/
lemma sum_third_second (n : ℕ) (hn : 1 ≤ n) (L : ℕ) :
    ∑ j ∈ range L, Real.log (1 + n / (3 * ((n + j : ℕ) + 1)) *
      Real.exp (-(((n + j : ℕ) + 1) / n))) ≤ n * (1 / (3 * Real.exp 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.exp (-(1 / n : ℝ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqn : q ≤ n * (1 - q) := by
    have h1 := Real.add_one_le_exp (1 / n : ℝ)
    have h2 : q * Real.exp (1 / n : ℝ) = 1 := by rw [hq, ← Real.exp_add]; simp
    have h3 : q * (1 / n + 1) ≤ 1 := 
      (mul_le_mul_of_nonneg_left h1 hq0.le).trans_eq h2
    have h4 : q * (1 / n + 1) * n ≤ 1 * n := mul_le_mul_of_nonneg_right h3 hn'.le
    have h5 : q * (1 / n + 1) * n = q + q * n := by field_simp
    linarith
  have hgeom : ∀ m : ℕ, ∑ j ∈ range m, q ^ (j + 1) ≤ n * (1 - q ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [pow_pos hq0 m]
  calc _ ≤ ∑ j ∈ range L, 1 / (3 * Real.exp 1) * q ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hfac : Real.exp (-(((n + j : ℕ) + 1) / n : ℝ)) = 1 / Real.exp 1 * q ^ (j + 1) := by
          rw [hq, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_add]
          congr 1; push_cast; field_simp; ring
        have hle : (n / (3 * ((n + j : ℕ) + 1)) : ℝ) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast
          have : (0 : ℝ) ≤ j := by positivity
          linarith
        have hpos : (0 : ℝ) < n / (3 * ((n + j : ℕ) + 1)) * Real.exp (-(((n + j : ℕ) + 1) / n)) := by
          positivity
        have hlog := Real.log_le_sub_one_of_pos (add_pos one_pos hpos)
        calc _ ≤ (n / (3 * ((n + j : ℕ) + 1)) : ℝ) * Real.exp (-(((n + j : ℕ) + 1) / n)) := by
              linarith
          _ ≤ 1 / 3 * Real.exp (-(((n + j : ℕ) + 1) / n)) := by gcongr
          _ = _ := by rw [hfac]; field_simp
    _ ≤ 1 / (3 * Real.exp 1) * (n * (1 - q ^ L)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hgeom L) (by positivity)
    _ ≤ _ := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [pow_pos hq0 L]

/-- `I₁ + I₂ + I₃ ≤ log 16` for the upper bounds of the three integrals. -/
lemma constants_le :
    (4 / 3 * Real.log 4 - 1) + (Real.log 2 + Real.log (1 + Real.exp 1)) / 2 +
      (4 / 3 * Real.log (4 / 3) + 1 / 3 * Real.log 3) + 1 / (3 * Real.exp 1) ≤ Real.log 16 := by
  have h2 := Real.log_two_lt_d9
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  have h3 : 19 * Real.log 2 ≤ 12 * Real.log 3 := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 19 ≤ 3 ^ 12 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have h5 : 10 * Real.log (1 + Real.exp 1) ≤ 19 * Real.log 2 := by
    have h : (1 + Real.exp 1) ^ 10 ≤ (2 : ℝ) ^ 19 :=
      (pow_le_pow_left₀ (by positivity) (show 1 + Real.exp 1 ≤ 3.7183 by linarith) 10).trans
        (by norm_num)
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have h6 : 1 / (3 * Real.exp 1) ≤ 0.1227 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [h43, h4, h16]
  linarith

/-- The three products in the proof of Theorem 2 are together at most `16 ^ n`. -/
theorem products_le (n : ℕ) (hn : 1 ≤ n) (L : ℕ) :
    (∏ k ∈ range n, (1 + 3 * k / n : ℝ)) * ((∏ k ∈ range n, (1 + Real.exp (k / n))) *
      ∏ l ∈ range L, (1 + n / (3 * (l + 1)) * Real.exp (-((l + 1) / n)))) ≤ 16 ^ n := by
  have hp1 : 0 < ∏ k ∈ range n, (1 + 3 * k / n : ℝ) := Finset.prod_pos fun _ _ => by positivity
  have hp2 : 0 < ∏ k ∈ range n, (1 + Real.exp (k / n)) := Finset.prod_pos fun _ _ => by positivity
  have hp3 : 0 < ∏ l ∈ range L, (1 + n / (3 * (l + 1)) * Real.exp (-((l + 1) / n))) :=
    Finset.prod_pos fun _ _ => by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hp1.ne' (by positivity),
    Real.log_mul hp2.ne' hp3.ne', Real.log_prod fun _ _ => by positivity,
    Real.log_prod fun _ _ => by positivity, Real.log_prod fun _ _ => by positivity, Real.log_pow]
  have h3 : ∑ l ∈ range L, Real.log (1 + n / (3 * (l + 1)) * Real.exp (-((l + 1) / n))) ≤
      n * (4 / 3 * Real.log (4 / 3) + 1 / 3 * Real.log 3) + n * (1 / (3 * Real.exp 1)) := by
    calc _ ≤ ∑ l ∈ range (n + L), Real.log (1 + n / (3 * (l + 1)) * Real.exp (-((l + 1) / n))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun l _ _ => Real.log_nonneg ?_
          have : (0 : ℝ) ≤ n / (3 * (l + 1)) * Real.exp (-((l + 1) / n)) := by positivity
          linarith
      _ ≤ _ := by
          rw [Finset.sum_range_add]
          refine add_le_add (le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_third_first n hn))
            (sum_third_second n hn L)
          refine Real.log_le_log (by positivity) ?_
          have : Real.exp (-((l + 1) / n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : (0 : ℝ) ≤ (l + 1) / n := by positivity
            linarith)
          have h0 : (0 : ℝ) ≤ n / (3 * (l + 1)) := by positivity
          nlinarith
  have := mul_le_mul_of_nonneg_left constants_le (Nat.cast_nonneg (α := ℝ) n)
  linarith [sum_first n hn, sum_second n hn]

end DiscriminantsAndCapacity
