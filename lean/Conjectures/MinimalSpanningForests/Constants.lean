import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The constants

Here `M` is the order of the finite group `B`. All estimates are proved for `M ≥ 200`.
-/

open scoped ENNReal

namespace MinimalSpanningForests

/-- The number `ε = 100 M 2^{-M}` of Section 3. -/
noncomputable def epsR (M : ℕ) : ℝ := 100 * M / 2 ^ M

/-- The number `ε = 100 M 2^{-M}`, as an extended nonnegative real number. -/
noncomputable def eps (M : ℕ) : ℝ≥0∞ := ENNReal.ofReal (epsR M)

/-- The probability that an edge is closed. -/
noncomputable def qq (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - p)

/-- The number `θ = (1 - p)^{2M - 1}` of Section 3. -/
noncomputable def th (M : ℕ) (p : ℝ) : ℝ≥0∞ := qq p ^ (2 * M - 1)

/-- An upper bound for the square root of `θ`. -/
noncomputable def sth (M : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 / 2 ^ M)

/-- The bound `e d` for the growth of the number of connected sets. -/
noncomputable def grow (M : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1 * ((7 * M : ℕ) : ℝ))

lemma big {M : ℕ} (h : 200 ≤ M) : 10 ^ 30 * M ^ 10 ≤ 2 ^ M := by
  induction M, h using Nat.le_induction with
  | base => norm_num
  | succ M h ih =>
    have h1 : (M + 1) ^ 10 ≤ 2 * M ^ 10 := by
      have h2 : (200 * (M + 1)) ^ 10 ≤ (201 * M) ^ 10 := Nat.pow_le_pow_left (by omega) 10
      rw [mul_pow, mul_pow] at h2
      have h3 : 201 ^ 10 ≤ 2 * 200 ^ 10 := by norm_num
      have h4 : 200 ^ 10 * (M + 1) ^ 10 ≤ 200 ^ 10 * (2 * M ^ 10) := by
        calc _ ≤ 201 ^ 10 * M ^ 10 := h2
          _ ≤ 2 * 200 ^ 10 * M ^ 10 := Nat.mul_le_mul_right _ h3
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
    calc 10 ^ 30 * (M + 1) ^ 10 ≤ 10 ^ 30 * (2 * M ^ 10) := Nat.mul_le_mul_left _ h1
      _ = 2 * (10 ^ 30 * M ^ 10) := by ring
      _ ≤ 2 * 2 ^ M := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (M + 1) := by ring

lemma bigR {M : ℕ} (h : 200 ≤ M) : (10 : ℝ) ^ 30 * M ^ 10 ≤ 2 ^ M := by exact_mod_cast big h

lemma epsR_nonneg (M : ℕ) : 0 ≤ epsR M := by unfold epsR; positivity

/-- `ε M⁹ ≤ 10⁻²⁸`. -/
lemma epsR_small {M : ℕ} (h : 200 ≤ M) : epsR M * M ^ 9 ≤ 1 / 10 ^ 28 := by
  have h1 := bigR h
  rw [epsR, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (100 * (M : ℝ)) * M ^ 9 * 10 ^ 28 = 10 ^ 30 * M ^ 10 := by ring
    _ ≤ 1 * 2 ^ M := by rw [one_mul]; exact h1

lemma epsR_pow_small {M : ℕ} (h : 200 ≤ M) {k : ℕ} (hk : k ≤ 9) :
    epsR M * M ^ k ≤ 1 / 10 ^ 28 := by
  refine le_trans ?_ (epsR_small h)
  have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this hk) (epsR_nonneg M)

lemma epsR_le {M : ℕ} (h : 200 ≤ M) : epsR M ≤ 1 / 10 ^ 28 := by
  have := epsR_pow_small h (k := 0) (by norm_num)
  simpa using this

lemma qq_le_half {p : ℝ} (h : 1 / 2 ≤ p) : qq p ≤ ENNReal.ofReal (1 / 2) :=
  ENNReal.ofReal_le_ofReal (by linarith)

lemma qq_le_one {p : ℝ} (h : 0 ≤ p) : qq p ≤ 1 := by
  rw [qq, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma th_le {M : ℕ} (hM : 200 ≤ M) {p : ℝ} (h : 1 / 2 ≤ p) : th M p ≤ sth M ^ 2 := by
  refine (pow_le_pow_left' (qq_le_half h) _).trans ?_
  rw [sth, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [this, div_pow, div_pow, ← pow_mul, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2 : ℝ) ^ ((k + 1) * 2) = 2 * 2 ^ (2 * k + 1) := by ring
  rw [e]
  have : (0 : ℝ) < 2 ^ (2 * k + 1) := by positivity
  linarith

/-- `q^{2M} = θ q`. -/
lemma qq_pow {M : ℕ} (hM : 200 ≤ M) (p : ℝ) : qq p ^ (2 * M) = th M p * qq p := by
  rw [th, ← pow_succ]; congr 1; omega

lemma th_le_one {M : ℕ} {p : ℝ} (h : 0 ≤ p) : th M p ≤ 1 := pow_le_one' (qq_le_one h) _

/-- A geometric series. -/
lemma tsum_geom {r : ℝ≥0∞} (h : r ≤ 2⁻¹) : ∑' n : ℕ, r ^ (n + 1) ≤ 2 * r := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.inv_le_iff_inv_le]
  rw [← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left h 1

lemma grow_mul {M : ℕ} {x : ℝ} : grow M * ENNReal.ofReal x ≤ ENNReal.ofReal (20 * M * |x|) := by
  rw [grow, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h1 := Real.exp_one_lt_d9
  have h2 : x ≤ |x| := le_abs_self x
  have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc Real.exp 1 * (7 * M) * x ≤ Real.exp 1 * (7 * M) * |x| := by gcongr
    _ ≤ (20 / 7) * (7 * M) * |x| := by gcongr; linarith
    _ = _ := by ring

lemma grow_sth {M : ℕ} : grow M * sth M ≤ ENNReal.ofReal (epsR M / 2) := by
  refine grow_mul.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity), epsR, mul_div_assoc', div_div, div_le_div_iff₀
    (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ M * 2 ^ M := by positivity
  nlinarith

/-- The sum `∑ (e d √θ)ⁿ` is at most `ε`. -/
lemma tsum_grow_sth {M : ℕ} (h : 200 ≤ M) : ∑' n : ℕ, (grow M * sth M) ^ (n + 1) ≤ eps M := by
  have h1 := epsR_le h
  have h2 : grow M * sth M ≤ 2⁻¹ := by
    refine grow_sth.trans ?_
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  refine (tsum_geom h2).trans ?_
  calc 2 * (grow M * sth M) ≤ 2 * ENNReal.ofReal (epsR M / 2) := by gcongr; exact grow_sth
    _ = eps M := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), eps]; congr 1; ring

lemma eps_le_one {M : ℕ} (h : 200 ≤ M) : eps M ≤ 1 := by
  rw [eps, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((epsR_le h).trans (by norm_num))

lemma sth_mul_le {M : ℕ} (h : 200 ≤ M) : sth M * (1 + eps M) ≤ eps M := by
  calc sth M * (1 + eps M) ≤ sth M * 2 := by
        gcongr
        rw [← one_add_one_eq_two]
        gcongr
        exact eps_le_one h
    _ ≤ eps M := by
      rw [sth, eps, epsR, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (200 : ℝ) ≤ M := by exact_mod_cast h
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma sth_le_one {M : ℕ} (h : 200 ≤ M) : sth M ≤ 1 := by
  refine le_trans ?_ ((sth_mul_le h).trans (eps_le_one h))
  exact le_mul_of_one_le_right' le_self_add

lemma grow_eps {M : ℕ} (h : 200 ≤ M) : grow M * eps M ≤ 2⁻¹ := by
  refine grow_mul.trans ?_
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (epsR_nonneg M)]
  have := epsR_pow_small h (k := 1) (by norm_num)
  rw [pow_one] at this
  norm_num at this
  linarith

end MinimalSpanningForests
