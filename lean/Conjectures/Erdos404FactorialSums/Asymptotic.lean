import Conjectures.Erdos404FactorialSums.Covering
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős #404, fixed start: the choice `d ≈ √(log q / log log q)`

The explicit length `(L + 1)(ρ⁻² log q + 1)` of `cover_explicit` is at most
`exp (200 √(log q · log log q))` for a suitable `d`, for every `q ≥ 3`. This gives the
theorem of `hankel.md` with the absolute constant `C = 200`.
-/

namespace Erdos404FactorialSums

open Finset Real

theorem log_six_lt_two : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]; nlinarith

theorem log_76_lt_five : Real.log 76 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h1 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  nlinarith

theorem log_three_gt : (1.0264 : ℝ) < Real.log 3 := by
  have h2 := Real.log_two_gt_d9
  have h32 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [this]; norm_num at h32; linarith

/-- `log P` for `1/ρ = P`. -/
theorem rho_eq (q d : ℕ) (hq : 1 ≤ q) :
    rho q d = 1 / (2 * ((d : ℝ) + 1) * Bc d * Real.exp (Real.log q / ((d : ℝ) + 1))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [rho, Real.rpow_def_of_pos hq0]
  have : Real.log q * (-(1 : ℝ) / ((d : ℝ) + 1)) = -(Real.log q / ((d : ℝ) + 1)) := by ring
  rw [this, Real.exp_neg]
  field_simp

theorem cover_length_small (q : ℕ) (hq3 : 3 ≤ q) (hq : q ≤ 15) :
    (Lc q 1 + 1) * (Real.log q / rho q 1 ^ 2 + 1) ≤ 2 ^ 24 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq15 : (q : ℝ) ≤ 15 := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlogq : Real.log q < 3 := by
    rw [Real.log_lt_iff_lt_exp hq0]
    have h := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h1 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlb : Real.logb 2 q < 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hq0]; norm_num; linarith
  have hlb0 : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by linarith)
  have hL : Lc q 1 + 1 ≤ 29 := by unfold Lc; push_cast; nlinarith
  have hL0 : 0 ≤ Lc q 1 + 1 := by unfold Lc; push_cast; nlinarith
  have hrho : rho q 1 ^ 2 = 1 / (11664 * q) := by
    rw [rho, Bc, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
    rw [Real.rpow_neg_one]; field_simp
  rw [hrho]
  have : Real.log q / (1 / (11664 * (q : ℝ))) = 11664 * q * Real.log q := by field_simp
  rw [this]
  have h2 : 11664 * (q : ℝ) * Real.log q + 1 ≤ 524881 := by nlinarith
  have h3 : 0 ≤ 11664 * (q : ℝ) * Real.log q + 1 := by positivity
  calc (Lc q 1 + 1) * (11664 * q * Real.log q + 1) ≤ 29 * 524881 :=
        mul_le_mul hL h2 h3 (by norm_num)
    _ ≤ 2 ^ 24 := by norm_num

theorem cover_length_large (q : ℕ) (hq3 : 3 ≤ q) (hμ : 1 ≤ Real.log (Real.log q)) :
    ∃ d : ℕ, 1 ≤ d ∧ (Lc q d + 1) * (Real.log q / rho q d ^ 2 + 1) ≤
      Real.exp (53 * Real.sqrt (Real.log q * Real.log (Real.log q))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set lam := Real.log q with hlam
  set μ := Real.log lam with hμdef
  set s := Real.sqrt (lam * μ) with hs
  have hlam1 : 1 < lam := by
    have := log_three_gt
    have : Real.log 3 ≤ lam := Real.log_le_log (by norm_num) (by exact_mod_cast hq3)
    linarith
  have hlam0 : 0 < lam := by linarith
  have hμlam : μ ≤ lam - 1 := Real.log_le_sub_one_of_pos hlam0
  have hμ0 : 0 < μ := by linarith
  set σ := Real.sqrt (lam / μ) with hσ
  have hσ2 : σ ^ 2 = lam / μ := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, Real.one_le_sqrt, le_div_iff₀ hμ0]; linarith
  have hσ0 : 0 < σ := by linarith
  have hσlam : σ ^ 2 ≤ lam := by
    rw [hσ2, div_le_iff₀ hμ0]; nlinarith
  set d := ⌈σ⌉₊ with hd
  have hd1 : σ ≤ d := Nat.le_ceil σ
  have hd2 : (d : ℝ) < σ + 1 := Nat.ceil_lt_add_one hσ0.le
  have hd1' : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := le_trans hσ1 hd1
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1'
  have hsμ : σ * μ = s := by
    rw [hs, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hσ2]
    field_simp
  have hlamσ : lam / σ = s := by
    rw [div_eq_iff hσ0.ne', ← hsμ]
    have : σ * σ = lam / μ := by rw [← sq, hσ2]
    rw [mul_comm σ μ, mul_assoc, this]; field_simp
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]; nlinarith
  have hμs : μ ≤ s := by
    rw [hs, Real.le_sqrt hμ0.le (by positivity)]; nlinarith
  have hlogσ : 2 * Real.log σ ≤ μ := by
    have e : Real.log (σ ^ 2) = 2 * Real.log σ := by rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_le_log (by positivity) hσlam
  have hlog6σ : Real.log (6 * σ) ≤ 3 * μ := by
    rw [Real.log_mul (by norm_num) hσ0.ne']
    have := log_six_lt_two
    linarith
  refine ⟨d, hd1', ?_⟩
  set P := 2 * ((d : ℝ) + 1) * Bc d * Real.exp (lam / ((d : ℝ) + 1)) with hP
  have hB : 1 ≤ Bc d := by
    unfold Bc
    have : (1 : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * d by omega)
    exact one_le_pow₀ this
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : 1 ≤ Real.exp (lam / ((d : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 * ((d : ℝ) + 1) * Bc d * Real.exp (lam / ((d : ℝ) + 1)) := by gcongr
  have hrho : rho q d = 1 / P := rho_eq q d (by omega)
  -- log P ≤ 22 s
  have hlogP : Real.log P ≤ 22 * s := by
    rw [hP, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp]
    have e1 : Real.log (2 * ((d : ℝ) + 1)) ≤ 3 * s := by
      have : 2 * ((d : ℝ) + 1) ≤ 6 * σ := by linarith
      have := Real.log_le_log (by positivity) this
      linarith
    have e2 : Real.log (Bc d) ≤ 18 * s := by
      unfold Bc
      rw [Real.log_pow]
      have h3d : ((3 * d : ℕ) : ℝ) ≤ 6 * σ := by push_cast; linarith
      have hl : Real.log ((3 * d : ℕ) : ℝ) ≤ 3 * μ :=
        (Real.log_le_log (by exact_mod_cast (show 0 < 3 * d by omega)) h3d).trans hlog6σ
      have hl0 : 0 ≤ Real.log ((3 * d : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * d by omega))
      have : ((3 * d : ℕ) : ℝ) * Real.log ((3 * d : ℕ) : ℝ) ≤ 6 * σ * (3 * μ) :=
        mul_le_mul h3d hl hl0 (by positivity)
      push_cast at this ⊢
      nlinarith [hsμ]
    have e3 : lam / ((d : ℝ) + 1) ≤ s := by
      rw [← hlamσ]
      exact div_le_div_of_nonneg_left hlam0.le hσ0 (by linarith)
    linarith
  -- second factor
  have hF2 : Real.log (lam / rho q d ^ 2 + 1) ≤ 46 * s := by
    rw [hrho]
    have : lam / (1 / P) ^ 2 = lam * P ^ 2 := by field_simp
    rw [this]
    have hge : 1 ≤ lam * P ^ 2 := by nlinarith [one_le_pow₀ hP1 (n := 2)]
    have hle : lam * P ^ 2 + 1 ≤ 2 * lam * P ^ 2 := by linarith
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hlam0.ne',
      Real.log_pow] at hl
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9; linarith
    push_cast at hl
    linarith
  -- first factor
  have hF1 : Real.log (Lc q d + 1) ≤ 7 * s := by
    have hlb : Real.logb 2 q ≤ 2 * lam := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    have hdlam : (d : ℝ) ^ 2 ≤ 4 * lam := by
      have h2σ : (d : ℝ) ≤ 2 * σ := by linarith
      calc (d : ℝ) ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
        _ = 4 * σ ^ 2 := by ring
        _ ≤ 4 * lam := by linarith
    have hL : Lc q d + 1 ≤ 76 * lam ^ 2 := by
      unfold Lc
      have hlb0 : 0 ≤ Real.logb 2 q :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
      have : (d : ℝ) * (4 * d + 1) * (1 + Real.logb 2 q) ≤ 5 * (d : ℝ) ^ 2 * (3 * lam) := by
        have hdd : (d : ℝ) ≤ (d : ℝ) * d := le_mul_of_one_le_right (by positivity) hdR
        have h1 : (d : ℝ) * (4 * d + 1) ≤ 5 * (d : ℝ) ^ 2 := by rw [sq]; linarith
        have h2 : 1 + Real.logb 2 q ≤ 3 * lam := by linarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hdd : (d : ℝ) ≤ (d : ℝ) * d := le_mul_of_one_le_right (by positivity) hdR
      have a1 : 3 * (d : ℝ) + 1 ≤ 4 * (d : ℝ) ^ 2 := by rw [sq]; linarith
      have a2 : 4 * (d : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 * lam :=
        le_mul_of_one_le_right (by positivity) hlam1.le
      have a3 : (d : ℝ) ^ 2 * lam ≤ 4 * lam * lam := mul_le_mul_of_nonneg_right hdlam hlam0.le
      linarith [a1, a2, a3, this]
    have hL0 : 0 < Lc q d + 1 := by
      unfold Lc
      have hlb0 : 0 ≤ Real.logb 2 q :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
      positivity
    have := Real.log_le_log hL0 hL
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h76 := log_76_lt_five
    simp only [Nat.cast_ofNat] at this
    linarith
  -- combine
  have hpos1 : 0 < Lc q d + 1 := by
    unfold Lc
    have hlb0 : 0 ≤ Real.logb 2 q :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
    positivity
  have hpos2 : 0 < lam / rho q d ^ 2 + 1 := by
    have : 0 ≤ lam / rho q d ^ 2 := by positivity
    linarith
  rw [← Real.exp_log (mul_pos hpos1 hpos2), Real.log_mul hpos1.ne' hpos2.ne']
  exact Real.exp_le_exp.mpr (by linarith)

/-- The absolute constant `C = 200` works for every modulus `q ≥ 3`. -/
theorem cover_length_bound (q : ℕ) (hq3 : 3 ≤ q) :
    ∃ d : ℕ, 1 ≤ d ∧ (Lc q d + 1) * (Real.log q / rho q d ^ 2 + 1) ≤
      Real.exp (200 * Real.sqrt (Real.log q * Real.log (Real.log q))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set s := Real.sqrt (Real.log q * Real.log (Real.log q)) with hs
  have hlam : (1.0264 : ℝ) < Real.log q := by
    have := log_three_gt
    have : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq3)
    linarith
  have hs0 : (0.16 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num)]
    · have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log q by linarith)
      have h2 : Real.log q * (1 - (Real.log q)⁻¹) = Real.log q - 1 := by
        field_simp
      have h3 : Real.log q * (1 - (Real.log q)⁻¹) ≤ Real.log q * Real.log (Real.log q) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    · have : 0 ≤ Real.log (Real.log q) := Real.log_nonneg (by linarith)
      positivity
  by_cases hμ : 1 ≤ Real.log (Real.log q)
  · obtain ⟨d, hd, h⟩ := cover_length_large q hq3 hμ
    refine ⟨d, hd, h.trans (Real.exp_le_exp.mpr ?_)⟩
    have : 0 ≤ s := by positivity
    linarith
  · push Not at hμ
    have hq15 : q ≤ 15 := by
      have hlame : Real.log q < Real.exp 1 := by
        rwa [Real.log_lt_iff_lt_exp (by linarith)] at hμ
      have h16 : Real.exp 1 < Real.log 16 := by
        have : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [this]
        have := Real.log_two_gt_d9
        have := Real.exp_one_lt_d9
        linarith
      have : Real.log q < Real.log 16 := by linarith
      have : (q : ℝ) < 16 := (Real.log_lt_log_iff hq0 (by norm_num)).mp this
      have : q < 16 := by exact_mod_cast this
      omega
    refine ⟨1, le_rfl, (cover_length_small q hq3 hq15).trans ?_⟩
    have h32 : (32 : ℝ) ≤ 200 * s := by linarith
    have : (2 : ℝ) ^ 24 ≤ Real.exp 32 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 32 = Real.exp 1 ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have : (2 : ℝ) ^ 32 ≤ Real.exp 1 ^ 32 := pow_le_pow_left₀ (by norm_num) (by linarith) 32
      have : (2 : ℝ) ^ 24 ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith
    exact this.trans (Real.exp_le_exp.mpr h32)

/-- **Theorem (short consecutive products cover every residue).** There is an absolute
constant `C` such that for every `q ≥ 3`, every integer `a` and all units `u_0, …, u_{N-1}`
modulo `q` with `u_{j+1} ≡ (a+j) u_j (mod q)`, if `N ≥ exp (C √(log q · log log q))` then the
subset sums of `u_0, …, u_{N-1}` cover `ℤ/qℤ`. -/
theorem subset_sums_cover : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q → ∀ (a : ℤ) (N : ℕ)
    (u : ℕ → ZMod q), (∀ j < N, IsUnit (u j)) →
    (∀ j, j + 1 < N → u (j + 1) = (a + j) * u j) →
    Real.exp (C * Real.sqrt (Real.log q * Real.log (Real.log q))) ≤ N →
    ∀ b : ZMod q, ∃ S ⊆ range N, ∑ j ∈ S, u j = b := by
  refine ⟨200, by norm_num, fun q hq a N u hu hrec hN b => ?_⟩
  obtain ⟨d, hd, hlen⟩ := cover_length_bound q hq
  exact cover_explicit q d (by omega) hd a N u hu hrec (hlen.trans hN) b

end Erdos404FactorialSums
