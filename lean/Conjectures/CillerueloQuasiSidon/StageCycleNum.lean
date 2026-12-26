import Mathlib.Tactic

/-!
# Numerical lemmas for the parameters of the cycle of generations

The error and width conditions of one generation are inequalities of the form
`c₁ / n + c₂ / k + 2 ε ≤ 1 / (e + 1)` with natural divisions; `frac_le` and `inv_le_of` reduce them
to linear facts, `exists_width` gives a width `W'` with `448 m² ≤ 2^{W'}`.
-/

namespace CillerueloQuasiSidon

lemma natdiv_frac_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (k : ℝ) + 1 / n := by
  have h1 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  rw [add_div]
  have : ((n / k : ℕ) : ℝ) / n ≤ 1 / k := by
    rw [div_le_iff₀ hn']
    calc ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := h1
      _ = 1 / k * n := by field_simp
  linarith

/-- `1/n ≤ (1/T)/c` when `c T ≤ n`. -/
lemma inv_le_of (n T c : ℕ) (hT : 0 < T) (hc : 0 < c) (h : c * T ≤ n) :
    1 / (n : ℝ) ≤ (1 / (T : ℝ)) / c := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h' : (c : ℝ) * T ≤ n := by exact_mod_cast h
  rw [div_div, div_le_div_iff₀ (by linarith [mul_pos hc' hT']) (by positivity)]
  nlinarith

lemma exists_width (m e : ℕ) : 448 * m * m ≤ 2 ^ (2 * m + e + 10) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1.le h1.le
  have h3 : 2 ^ (2 * m + e + 10) = 2 ^ m * 2 ^ m * 2 ^ (e + 10) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have h4 : 2 ^ 9 ≤ 2 ^ (e + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h3]
  calc 448 * m * m = 448 * (m * m) := by ring
    _ ≤ 512 * (2 ^ m * 2 ^ m) := by nlinarith
    _ = 2 ^ 9 * (2 ^ m * 2 ^ m) := by norm_num
    _ ≤ 2 ^ (e + 10) * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ h4
    _ = _ := by ring

lemma le_four_pow (m : ℕ) : m ≤ 4 ^ m := by
  have : m < 2 ^ m := Nat.lt_two_pow_self
  have h : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  omega

/-- The error sequence of the generations. -/
noncomputable def epsSeq (e : ℕ) : ℝ := 1 / (16 * ((e : ℝ) + 1))

lemma epsSeq_pos (e : ℕ) : 0 < epsSeq e := by unfold epsSeq; positivity

lemma epsSeq_succ_le (e : ℕ) : epsSeq (e + 1) ≤ epsSeq e := by
  unfold epsSeq
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

/-- `2 * epsSeq e ≤ (1/(e+1)) / 8`. -/
lemma two_epsSeq (e : ℕ) : 2 * epsSeq e = (1 / ((e : ℝ) + 1)) / 8 := by
  unfold epsSeq
  have : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  field_simp
  ring

lemma two_epsSeq_succ_le (e : ℕ) : 2 * epsSeq (e + 1) ≤ (1 / ((e : ℝ) + 1)) / 8 := by
  have := epsSeq_succ_le e
  rw [← two_epsSeq]
  linarith

/-- The four inequalities of the error budget with the divisions by `k`. -/
lemma budget1 (e n k : ℕ) (hn : 512 * (e + 1) ≤ n) (hk : 64 * (e + 1) ≤ k) (c : ℝ) (_hc0 : 0 ≤ c) (hc : c ≤ 4) :
    c / n + 2 * epsSeq e + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / ((e : ℝ) + 1) := by
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have h1 := inv_le_of n (e + 1) 512 (by omega) (by norm_num) hn
  have h2 := inv_le_of k (e + 1) 64 (by omega) (by norm_num) hk
  have h3 := natdiv_frac_le n k hn0 hk0
  have h4 := two_epsSeq e
  push_cast at h1 h2
  have hu : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  have h5 : c / (n : ℝ) ≤ 4 * (1 / (n : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith

lemma budget_P (e n₃ nT kF : ℕ) (hn : 512 * (e + 1) ≤ n₃) (hk : 64 * (e + 1) ≤ kF)
    (hT : 64 * (e + 1) ≤ nT) :
    (3 : ℝ) / n₃ + 2 * epsSeq e + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ + ((n₃ / kF + 1 : ℕ) : ℝ) / n₃
      ≤ 1 / ((e : ℝ) + 1) := by
  have hn0 : 0 < n₃ := by omega
  have hk0 : 0 < kF := by omega
  have hT0 : 0 < nT := by omega
  have h1 := inv_le_of n₃ (e + 1) 512 (by omega) (by norm_num) hn
  have h2 := inv_le_of kF (e + 1) 64 (by omega) (by norm_num) hk
  have h2' := inv_le_of nT (e + 1) 64 (by omega) (by norm_num) hT
  have h3 := natdiv_frac_le n₃ kF hn0 hk0
  have h3' := natdiv_frac_le n₃ nT hn0 hT0
  have h4 := two_epsSeq e
  push_cast at h1 h2 h2'
  have hu : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  have h5 : (3 : ℝ) / n₃ = 3 * (1 / (n₃ : ℝ)) := by ring
  nlinarith

lemma budget_fr (e m kF : ℕ) (hn : 512 * (e + 1) ≤ m) (hk : 64 * (e + 1) ≤ kF) :
    1 / (m : ℝ) + 2 * epsSeq (e + 1) + ((m / kF + 1 : ℕ) : ℝ) / m ≤ 1 / ((e : ℝ) + 1) := by
  have hn0 : 0 < m := by omega
  have hk0 : 0 < kF := by omega
  have h1 := inv_le_of m (e + 1) 512 (by omega) (by norm_num) hn
  have h2 := inv_le_of kF (e + 1) 64 (by omega) (by norm_num) hk
  have h3 := natdiv_frac_le m kF hn0 hk0
  have h4 := two_epsSeq_succ_le e
  push_cast at h1 h2
  have hu : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  nlinarith

lemma budget_S (e n k S : ℕ) (hn : 512 * (e + 1) ≤ n) (hk : 64 * (e + 1) ≤ k)
    (hS : 64 * (e + 1) ≤ S) :
    1 / (n : ℝ) + 1 / (S : ℝ) + 1 / n + 2 * epsSeq e + ((n / k + 1 : ℕ) : ℝ) / n
      ≤ 1 / ((e : ℝ) + 1) := by
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have h1 := inv_le_of n (e + 1) 512 (by omega) (by norm_num) hn
  have h2 := inv_le_of k (e + 1) 64 (by omega) (by norm_num) hk
  have h2' := inv_le_of S (e + 1) 64 (by omega) (by norm_num) hS
  have h3 := natdiv_frac_le n k hn0 hk0
  have h4 := two_epsSeq e
  push_cast at h1 h2 h2'
  have hu : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  nlinarith

end CillerueloQuasiSidon
