import Conjectures.SpanningCubeSelect
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Large dimensions meet the numerical conditions -/

noncomputable section
open Finset Real Filter

namespace SpanningCube

private lemma small (k : ℕ) {c r b : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) ^ k * r ^ n) < b := by
  have a := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg h0])).const_mul c
  rw [mul_zero] at a
  exact a.eventually (gt_mem_nhds hb)

private lemma exp_pow (a : ℝ) (n : ℕ) {D : ℕ} : exp (a / D) ^ n = exp (a * ((n : ℝ) / D)) := by
  rw [← exp_nat_mul]; congr 1; ring

/-- For large dimensions all parameters can be chosen. -/
theorem exists_big {D : ℕ} (hD : 10 ^ 24 ≤ D) {η : ℝ} (η0 : 0 ≤ η)
    (hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2)) :
    ∀ᶠ n : ℕ in atTop, (∃ L K Q, Big n D L K Q η) ∧ D ^ 3 * n * 16 ^ n ≤ 17 ^ n ∧
      10 * 16 ^ n < 17 ^ n ∧ 32 * D ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  have x1 : 33 / (D : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ D0 (by norm_num)]; linarith
  have ex : exp (33 / (D : ℝ)) ≤ 100 / 99 := by
    have a := one_sub_le_exp_neg (33 / (D : ℝ))
    rw [exp_neg] at a
    have b : (99 / 100 : ℝ) ≤ (exp (33 / (D : ℝ)))⁻¹ := by linarith
    have := inv_anti₀ (by norm_num) b
    rw [inv_inv] at this
    exact this.trans (by norm_num)
  have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have r1 : exp (-1 / 2 / (D : ℝ)) < 1 := by
    rw [exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) D0
  filter_upwards [eventually_ge_atTop (D ^ 2),
    small 1 (c := 1) (exp_pos _).le r1 one_pos,
    small 1 (c := (D : ℝ) ^ 3) (r := 16 / 17) (by norm_num) (by norm_num) one_pos,
    small 0 (c := 10) (r := 16 / 17) (by norm_num) (by norm_num) one_pos,
    small 4 (c := 32 * (D : ℝ) ^ 13 * 256 ^ 4) (r := (7 / 8) ^ 4) (by norm_num) (by norm_num) one_pos,
    small 0 (c := 2) (r := 50 / 99) (by norm_num) (by norm_num) (b := 1 / 2) (by norm_num),
    small 1 (c := 2 * (D : ℝ) ^ 7) (r := 25 / 26 * (100 / 99)) (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num),
    small 1 (c := 2) (r := 1 / 2) (by norm_num) (by norm_num) (b := 1 / 1000) (by norm_num),
    small 2 (c := 8) (r := 50 / 99) (by norm_num) (by norm_num) one_pos]
    with n h0 h1 h2 h3 h4 h5 h6 h7 h8
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) h0
  have n0' : n ≠ 0 := n0.ne'
  have nD : (D : ℝ) ^ 2 ≤ n := by exact_mod_cast h0
  have n1 : (1000 : ℝ) ≤ n := by nlinarith
  have βD : (D : ℝ) ≤ (n : ℝ) / D := by rw [le_div_iff₀ D0, ← sq]; exact nD
  have nd : (n : ℝ) ≤ exp ((n : ℝ) / D / 2) := by
    rw [exp_pow, one_mul, pow_one] at h1
    have : (n : ℝ) * exp (-1 / 2 * ((n : ℝ) / D)) * exp ((n : ℝ) / D / 2) ≤
        1 * exp ((n : ℝ) / D / 2) := by gcongr
    rwa [mul_assoc, ← exp_add, one_mul, show -1 / 2 * ((n : ℝ) / D) + (n : ℝ) / D / 2 = 0 by ring,
      exp_zero, mul_one] at this
  set β := (n : ℝ) / D with hβ
  have e33 : exp (33 * β) ≤ (100 / 99) ^ n := by
    rw [hβ, ← exp_pow]; gcongr
  let K := ⌈exp (30 * β)⌉₊
  let Q := ⌈exp (10 * β)⌉₊
  have up {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x := by
    have := (Nat.ceil_lt_add_one (exp_pos x).le).le
    have := one_le_exp hx
    linarith
  have K2 : (K : ℝ) ≤ 2 * exp (30 * β) := up (by positivity)
  have K1 : exp (30 * β) ≤ K := Nat.le_ceil _
  have Q2 : (Q : ℝ) ≤ 2 * exp (10 * β) := up (by positivity)
  have Q1 : exp (10 * β) ≤ Q := Nat.le_ceil _
  have Kdel : (K : ℝ) ≤ 2 * (100 / 99) ^ n * del n D := by
    refine K2.trans ?_
    have : exp (30 * β) = exp (33 * β) * del n D := by rw [del, ← exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    have : 0 ≤ del n D := (exp_pos _).le
    gcongr
  have d0 : 0 < del n D := exp_pos _
  refine ⟨⟨Nat.log D n, K, Q, hD, Nat.pow_log_le_self D n0', Nat.lt_pow_succ_log_self (by omega) n,
    h0, nd, ?_, ?_, ?_, ?_, ?_, η0, hη⟩, ?_, ?_, ?_⟩
  · calc
      _ ≤ (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * (2 * (100 / 99) ^ n * del n D) := by
        gcongr
      _ = (2 * ((n : ℝ) ^ 0 * (50 / 99) ^ n) +
          2 * (D : ℝ) ^ 7 * ((n : ℝ) ^ 1 * (25 / 26 * (100 / 99)) ^ n)) * (del n D * 2 ^ n) := by
        have : (100 / 99 : ℝ) ^ n = (50 / 99) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [mul_pow, pow_zero, pow_one, one_mul]
        have a : (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * (2 * (100 / 99) ^ n * del n D) =
          2 * (100 / 99) ^ n * del n D + 2 * (D : ℝ) ^ 7 * (n * ((25 / 26) ^ n * (100 / 99) ^ n)) *
            (del n D * 2 ^ n) := by ring
        rw [a]
        nth_rewrite 1 [this]
        ring
      _ ≤ 1 * (del n D * 2 ^ n) := by gcongr; linarith
      _ = _ := one_mul _
  · have a : exp (27 * β) ≤ del n D * K := by
      calc _ = del n D * exp (30 * β) := by rw [del, ← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    have b : (2 : ℝ) ^ (n * ((n + 1) * Q)) ≤ exp (n * ((n + 1) * (2 * exp (10 * β)))) := by
      calc
        _ ≤ exp 1 ^ (n * ((n + 1) * Q)) := by gcongr
        _ = exp (n * ((n + 1) * (Q : ℝ))) := by rw [← exp_nat_mul]; push_cast; rw [mul_one]
        _ ≤ _ := by gcongr
    have c : 1000 * ((n : ℝ) + 1) ≤ exp (1000 * (n + 1)) := by
      linarith [add_one_le_exp (1000 * ((n : ℝ) + 1))]
    have n2 : (n : ℝ) ^ 2 ≤ exp β := by
      calc (n : ℝ) ^ 2 ≤ exp (β / 2) ^ 2 := by gcongr
        _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have key : n * ((n + 1) * (2 * exp (10 * β))) + 1000 * ((n : ℝ) + 1) ≤ exp (27 * β) := by
      have e10 : 1 ≤ exp (10 * β) := one_le_exp (by positivity)
      have s1 : 1000 * ((n : ℝ) + 1) ≤ 2 * n ^ 2 * exp (10 * β) := by
        have : 1000 * ((n : ℝ) + 1) ≤ 2 * n ^ 2 := by nlinarith
        nlinarith [sq_nonneg (n : ℝ)]
      have s2 : n * (((n : ℝ) + 1) * (2 * exp (10 * β))) ≤ 4 * n ^ 2 * exp (10 * β) := by
        have : (n : ℝ) + 1 ≤ 2 * n := by linarith
        calc _ ≤ (n : ℝ) * (2 * n * (2 * exp (10 * β))) := by gcongr
          _ = _ := by ring
      calc
        _ ≤ 6 * n ^ 2 * exp (10 * β) := by linarith
        _ ≤ exp β * exp β * exp (10 * β) := by
          have : 6 ≤ exp β := by linarith [add_one_le_exp β]
          gcongr
        _ ≤ _ := by
          rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ = 2 ^ (n * ((n + 1) * Q)) * (1000 * ((n : ℝ) + 1)) * exp (-(del n D * K)) := by ring
      _ ≤ exp (n * ((n + 1) * (2 * exp (10 * β)))) * exp (1000 * (n + 1)) * exp (-exp (27 * β)) := by
        gcongr
      _ ≤ 1 := by
        rw [← exp_add, ← exp_add, exp_le_one_iff]; linarith
  · have a : exp (-(3 * (n : ℝ))) ≤ (1 / 4) ^ n := by
      have : exp (-(3 * (n : ℝ))) = exp (-3) ^ n := by rw [← exp_nat_mul]; congr 1; ring
      rw [this]
      gcongr
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (3 : ℝ)])
    calc
      _ ≤ (2 * (n : ℝ)) * 2 ^ n * (1 / 4) ^ n := by gcongr; linarith
      _ = 2 * ((n : ℝ) ^ 1 * (1 / 2) ^ n) := by
        rw [mul_assoc, ← mul_pow, pow_one]; norm_num; ring
      _ ≤ _ := h7.le
  · calc
      _ ≤ 2 * (100 / 99) ^ n * del n D * (2 * n) ^ 2 := by gcongr; linarith
      _ = 8 * ((n : ℝ) ^ 2 * (50 / 99) ^ n) * (del n D * 2 ^ n) := by
        have : (100 / 99 : ℝ) ^ n = (50 / 99) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [this]; ring
      _ ≤ 1 * (del n D * 2 ^ n) := by gcongr
      _ = _ := one_mul _
  · calc (1 : ℝ) = exp (10 * β) * qq n D := by rw [qq, ← exp_add]; simp [hβ]
      _ ≤ _ := by
        have : 0 ≤ qq n D := (exp_pos _).le
        gcongr
  · have : (D : ℝ) ^ 3 * n * 16 ^ n ≤ 17 ^ n := by
      rw [div_pow, pow_one] at h2
      have p : (0 : ℝ) < 17 ^ n := by positivity
      have h2 := h2.le
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_one p] at h2
      linarith
    exact_mod_cast this
  · have : (10 : ℝ) * 16 ^ n < 17 ^ n := by
      rw [div_pow, pow_zero, one_mul] at h3
      have p : (0 : ℝ) < 17 ^ n := by positivity
      rwa [← mul_div_assoc, div_lt_one p] at h3
    exact_mod_cast this
  · have : 32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
      have p : (0 : ℝ) < (8 ^ n) ^ 4 := by positivity
      have e : ((7 / 8 : ℝ) ^ 4) ^ n = (7 ^ n) ^ 4 / (8 ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm 4 n, pow_mul, div_pow, div_pow]
      rw [e, ← mul_div_assoc, ← mul_div_assoc, div_lt_one p] at h4
      calc _ = 32 * (D : ℝ) ^ 13 * 256 ^ 4 * (n ^ 4 * (7 ^ n) ^ 4) := by ring
        _ < _ := h4
    exact_mod_cast this

end SpanningCube
