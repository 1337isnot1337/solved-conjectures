import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Chow–Yu in independent bases: summing on dyadic intervals (`FOURIER.md` §3)

`FOURIER.md` §3 deduces Corollary 1.7 of Chow and Yu, `∑_k |μ̂(p^k a)|^σ < ∞`, from the bound
`∑_{X < k ≤ 2X} F(k) ≪ X^{-c / log log X}` of Theorem 1.6 by summing on dyadic intervals:
"`∑_j exp(-c j / log(j+2))` converges for every `c > 0`".

* `summable_exp_neg_div_log`: `∑_j exp(-c j / log(j+2)) < ∞` for `c > 0`;
* `summable_of_dyadic_bound`: if `F ≥ 0` and `∑_{2^K < k ≤ 2^{K+1}} F(k) ≤ C X^{-c/log log X}`
  with `X = 2^K` for all large `K`, then `∑_k F(k) < ∞`.
-/

namespace ChowYuIndependentBases

open Filter Topology Real

/-- `∑_j exp(-c j / log(j + 2))` converges for every `c > 0`. -/
theorem summable_exp_neg_div_log {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => Real.exp (-c * j / Real.log (j + 2)) := by
  have hg : Summable fun j : ℕ => 1 / (j : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  -- eventually `log x ^ 2 ≤ (c/4) x`
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < c / 4 by positivity)
  have hlo' : ∀ᶠ j : ℕ in atTop, Real.log ((j : ℝ) + 2) ^ 2 ≤ c / 4 * ((j : ℝ) + 2) := by
    have h2 : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [h2.eventually hlo] with j hj
    simp only [id, norm_pow, Real.norm_eq_abs] at hj
    rw [sq_abs, abs_of_pos (by positivity)] at hj
    exact hj
  filter_upwards [hlo', eventually_ge_atTop 2] with j hj hj2
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hlogpos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
  have hlogj : Real.log j ≤ Real.log ((j : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have hlogj0 : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show (1 : ℝ) / (j : ℝ) ^ 2 = Real.exp (-(2 * Real.log j)) by
    rw [Real.exp_neg, ← Real.log_rpow (by linarith), Real.exp_log (by positivity)]
    norm_num]
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hlogpos]
  nlinarith

lemma Ioc_eq_Ico_succ (a b : ℕ) : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
  ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

/-- Summation over dyadic blocks: if `F ≥ 0` and the block sums over `(2^K, 2^{K+1}]` are
bounded for `K ≥ K₀` by a summable sequence `g K`, then `F` is summable. -/
theorem summable_of_block_le {F : ℕ → ℝ} (hF : ∀ k, 0 ≤ F k) (g : ℕ → ℝ) (hg : Summable g)
    (K0 : ℕ) (hblock : ∀ K, K0 ≤ K → ∑ k ∈ Finset.Ioc (2 ^ K) (2 ^ (K + 1)), F k ≤ g K) :
    Summable F := by
  have hgnn : ∀ i, 0 ≤ g (i + K0) := fun i =>
    le_trans (Finset.sum_nonneg fun k _ => hF k) (hblock _ (Nat.le_add_left _ _))
  have hgs : Summable fun i => g (i + K0) := (summable_nat_add_iff K0).mpr hg
  set c := ∑ k ∈ Finset.range (2 ^ K0 + 1), F k + ∑' i, g (i + K0)
  -- the sum up to `2^{K0+J}`
  have hstep : ∀ J, ∑ k ∈ Finset.range (2 ^ (K0 + J) + 1), F k ≤
      ∑ k ∈ Finset.range (2 ^ K0 + 1), F k + ∑ i ∈ Finset.range J, g (i + K0) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hsplit : ∑ k ∈ Finset.range (2 ^ (K0 + (J + 1)) + 1), F k =
          ∑ k ∈ Finset.range (2 ^ (K0 + J) + 1), F k +
            ∑ k ∈ Finset.Ioc (2 ^ (K0 + J)) (2 ^ (K0 + J + 1)), F k := by
        rw [Ioc_eq_Ico_succ, Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.sum_Ico_consecutive _ (Nat.zero_le _)]
        · rfl
        · have : 2 ^ (K0 + J) ≤ 2 ^ (K0 + J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [hsplit, Finset.sum_range_succ (fun i => g (i + K0))]
      have h := hblock (K0 + J) (Nat.le_add_right _ _)
      have e : g (J + K0) = g (K0 + J) := by rw [add_comm]
      linarith
  refine summable_of_sum_range_le hF (c := c) fun n => ?_
  have hn : n ≤ 2 ^ (K0 + n) + 1 := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have : 2 ^ n ≤ 2 ^ (K0 + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc ∑ k ∈ Finset.range n, F k ≤ ∑ k ∈ Finset.range (2 ^ (K0 + n) + 1), F k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn)
          fun k _ _ => hF k
    _ ≤ _ := hstep n
    _ ≤ c := by
        have := hgs.sum_le_tsum (Finset.range n) fun i _ => hgnn i
        simp only [c]
        linarith

/-- `FOURIER.md` §3: summing the bound of Theorem 1.6 on dyadic intervals.  If `F ≥ 0` and,
for some `c > 0`, `C` and all large `K`, with `X = 2^K`,
`∑_{X < k ≤ 2X} F(k) ≤ C X^{-c / log log X}`, then `∑_k F(k)` converges. -/
theorem summable_of_dyadic_bound {F : ℕ → ℝ} (hF : ∀ k, 0 ≤ F k) {c C : ℝ} (hc : 0 < c)
    (K0 : ℕ) (hblock : ∀ K, K0 ≤ K → ∑ k ∈ Finset.Ioc (2 ^ K) (2 ^ (K + 1)), F k ≤
      C * ((2 : ℝ) ^ K) ^ (-c / Real.log (Real.log ((2 : ℝ) ^ K)))) :
    Summable F := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    linarith
  refine summable_of_block_le hF
    (fun K => |C| * Real.exp (-(c * Real.log 2) * K / Real.log (K + 2)))
    ((summable_exp_neg_div_log (by positivity)).mul_left _) (max K0 3) fun K hK => ?_
  refine (hblock K (le_trans (le_max_left _ _) hK)).trans ?_
  have hK2 : (3 : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_right _ _) hK
  have hlogX : Real.log ((2 : ℝ) ^ K) = K * Real.log 2 := by rw [Real.log_pow]
  have hX1 : 1 < (K : ℝ) * Real.log 2 := by nlinarith
  have hll : 0 < Real.log ((K : ℝ) * Real.log 2) := Real.log_pos hX1
  have hll2 : Real.log ((K : ℝ) * Real.log 2) ≤ Real.log (K + 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.rpow_def_of_pos (by positivity), hlogX]
  calc C * Real.exp (↑K * Real.log 2 * (-c / Real.log (↑K * Real.log 2)))
      ≤ |C| * Real.exp (↑K * Real.log 2 * (-c / Real.log (↑K * Real.log 2))) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * Real.exp (-(c * Real.log 2) * ↑K / Real.log (↑K + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        apply Real.exp_le_exp.mpr
        have h := div_le_div_of_nonneg_left
          (show 0 ≤ c * Real.log 2 * K by positivity) hll hll2
        have e1 : (K : ℝ) * Real.log 2 * (-c / Real.log (K * Real.log 2)) =
            -(c * Real.log 2 * K / Real.log (K * Real.log 2)) := by ring
        have e2 : -(c * Real.log 2) * K / Real.log (K + 2) =
            -(c * Real.log 2 * K / Real.log (K + 2)) := by ring
        rw [e1, e2]
        linarith

end ChowYuIndependentBases
