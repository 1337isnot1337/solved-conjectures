import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Erdős 609: numerical constants

With `p = 1 - 1/(1024 k)` (so `q = p² ≈ e^{-a}`, `a ≈ 1/(512 k)`, in the notation of
`results/erdos-609-short-odd-cycles/PROOF.md`), `β = (1 - p²)/p` and `T = 8192 k²`:

* `beta_le`: `β ≤ 1/(480 k)`;
* `small_le`: `2^{k+1} · 4^{k+1} · p^{2T} ≤ 1/4`.
-/

namespace Erdos609ShortOddCycles

open Real

/-- The parameter `p = 1 - 1/(1024 k)`. -/
noncomputable def pk (k : ℕ) : ℝ := 1 - 1 / (1024 * k)

theorem pk_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pk k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold pk
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

theorem pk_le_one (k : ℕ) : pk k ≤ 1 := by
  unfold pk
  have : 0 ≤ 1 / (1024 * (k : ℝ)) := by positivity
  linarith

theorem beta_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ (1 - pk k ^ 2) / pk k := by
  have h0 := pk_pos hk
  have h1 := pk_le_one k
  apply div_nonneg _ h0.le
  nlinarith

theorem beta_le {k : ℕ} (hk : 1 ≤ k) : (1 - pk k ^ 2) / pk k ≤ 1 / (480 * k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ε : ℝ := 1 / (1024 * k) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε * (1024 * k) = 1 := by rw [hε]; field_simp
  have hεs : ε ≤ 1 / 1024 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp : pk k = 1 - ε := rfl
  rw [hp, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

theorem small_le {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k + 1) * (((2 : ℝ) ^ (k + 1)) ^ 2 * pk k ^ (2 * (8192 * k ^ 2))) ≤ 1 / 4 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ε : ℝ := 1 / (1024 * k) with hε
  have hp0 := pk_pos hk
  have hpe : pk k ≤ exp (-ε) := by
    have := add_one_le_exp (-ε); unfold pk; rw [← hε]; linarith
  have hpow : pk k ^ (2 * (8192 * k ^ 2)) ≤ exp (-(16 * k)) := by
    calc pk k ^ (2 * (8192 * k ^ 2)) ≤ exp (-ε) ^ (2 * (8192 * k ^ 2)) :=
          pow_le_pow_left₀ hp0.le hpe _
      _ = exp (-(16 * k)) := by
          rw [← exp_nat_mul]
          congr 1
          rw [hε]
          push_cast
          field_simp
          ring
  have he2 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp 1; linarith
  have hexp : (2 : ℝ) ^ (16 * k) ≤ exp (16 * k) := by
    calc (2 : ℝ) ^ (16 * k) ≤ exp 1 ^ (16 * k) := pow_le_pow_left₀ (by norm_num) he2 _
      _ = exp (16 * k) := by rw [← exp_nat_mul]; push_cast; ring_nf
  have hlhs : (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ 2 * 4 = 2 ^ (3 * k + 5) := by
    rw [← pow_mul, ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1; ring
  have h2 : (2 : ℝ) ^ (3 * k + 5) ≤ 2 ^ (16 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE : exp (-(16 * (k : ℝ))) * exp (16 * k) = 1 := by rw [← exp_add]; simp
  have hEpos : 0 < exp (-(16 * (k : ℝ))) := exp_pos _
  have hA : (0 : ℝ) ≤ 2 ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
  calc (2 : ℝ) ^ (k + 1) * (((2 : ℝ) ^ (k + 1)) ^ 2 * pk k ^ (2 * (8192 * k ^ 2)))
      = (2 ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ 2) * pk k ^ (2 * (8192 * k ^ 2)) := by ring
    _ ≤ (2 ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ 2) * exp (-(16 * k)) :=
        mul_le_mul_of_nonneg_left hpow hA
    _ ≤ 1 / 4 := by
        have : (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ 2 * 4 ≤ exp (16 * k) := by
          rw [hlhs]; exact h2.trans hexp
        nlinarith

end Erdos609ShortOddCycles
