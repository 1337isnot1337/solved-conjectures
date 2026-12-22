import Conjectures.DukesRevstackAllOrders.Expansions
import Mathlib.Algebra.Order.Ring.Pow

/-! The regime `t² + π² ≤ 10 (n + 1)`.

With `N = n + 1` and `R = |t - πi|`, the pole expansion is dominated by the
nearest pair of poles. At a zero of `F_n` the real part of `w_0^N` is small, so
its imaginary part, which is the main term of the derivative, is large. -/

open Polynomial Complex
open scoped Nat

namespace DukesRevstackAllOrders

open DukesRevstack RossiPermutohedron

/-- The distance from `t` to the nearest odd pole. -/
noncomputable def rad (t : ℝ) : ℝ := ‖oddPole t ((0 : ℕ) : ℤ)‖

/-- The ratio of the distances to the nearest pole and to the `k`-th pole. -/
noncomputable def ratio (t : ℝ) (k : ℕ) : ℝ := rad t * ‖oddPole t (k : ℤ)‖⁻¹

theorem rad_pos (t : ℝ) : 0 < rad t := oddPole_norm_pos t _

theorem rad_sq (t : ℝ) : rad t ^ 2 = t ^ 2 + Real.pi ^ 2 := by
  unfold rad
  rw [oddPole_normSq_nat]
  norm_num

theorem ratio_nonneg (t : ℝ) (k : ℕ) : 0 ≤ ratio t k := by
  have := rad_pos t
  unfold ratio
  positivity

theorem ratio_sq (t : ℝ) (k : ℕ) :
    ratio t k ^ 2 = rad t ^ 2 / (rad t ^ 2 + 4 * Real.pi ^ 2 * ((k : ℝ) * (k + 1))) := by
  unfold ratio
  rw [mul_pow, inv_pow, oddPole_normSq_nat, rad_sq, div_eq_mul_inv]
  congr 2
  ring

theorem ratio_le_one (t : ℝ) (k : ℕ) : ratio t k ≤ 1 := by
  have h : ratio t k ^ 2 ≤ 1 := by
    rw [ratio_sq]
    have := rad_pos t
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  exact (sq_le_one_iff₀ (ratio_nonneg t k)).mp h

theorem rad_pow_mul_norm (j : ℕ) (t : ℝ) (k : ℕ) :
    rad t ^ j * ‖poleW j t k‖ = ratio t k ^ j := by
  rw [poleW_norm, ratio, mul_pow]

theorem thirtysix_le_pi : (36 : ℝ) ≤ 4 * Real.pi ^ 2 := by
  nlinarith [Real.pi_gt_three]

/-- If `R² ≤ 10 N`, then `q_k² ≤ 1 / (1 + (18/5) k(k+1) / N)`. -/
theorem ratio_sq_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : rad t ^ 2 ≤ 10 * (N : ℝ)) (k : ℕ) :
    ratio t k ^ 2 ≤ (1 + 18 / 5 * ((k : ℝ) * (k + 1)) / N)⁻¹ := by
  have hR := rad_pos t
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (0 : ℝ) ≤ (k : ℝ) * (k + 1) := by positivity
  rw [ratio_sq, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 18 / 5 * ((k : ℝ) * (k + 1)) / N * rad t ^ 2 ≤ 36 * ((k : ℝ) * (k + 1)) := by
    calc
      _ ≤ 18 / 5 * ((k : ℝ) * (k + 1)) / N * (10 * N) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right thirtysix_le_pi hK]

/-- If `N ≥ 128` and `R² ≤ 10 N`, then `q_k^N ≤ 1 / (2 (k(k+1))²)` for `k ≥ 1`. -/
theorem ratio_pow_le {N : ℕ} (hN : 128 ≤ N) {t : ℝ} (ht : rad t ^ 2 ≤ 10 * (N : ℝ)) (k : ℕ)
    (hk : 1 ≤ k) : ratio t k ^ N ≤ (2 * ((k : ℝ) * (k + 1)) ^ 2)⁻¹ := by
  set K : ℝ := (k : ℝ) * (k + 1) with hKdef
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 2 ≤ K := by nlinarith
  have hN' : (128 : ℝ) ≤ N := by exact_mod_cast hN
  set M : ℕ := N / 8 with hM
  have hM' : (N : ℝ) ≤ 8 * M + 7 := by exact_mod_cast (show N ≤ 8 * M + 7 by omega)
  set y : ℝ := 18 / 5 * K / N with hy
  have hy0 : 0 ≤ y := by positivity
  have hMy : 21 / 50 * K ≤ M * y := by
    rw [hy, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 21 / 50 * (N : ℝ) ≤ 18 / 5 * M := by linarith
    nlinarith
  have hb : 1 + (M : ℝ) * y ≤ (1 + y) ^ M := one_add_mul_le_pow (by linarith) M
  have hq : 3 / 2 * K ≤ (1 + (M : ℝ) * y) ^ 2 := by
    calc
      3 / 2 * K ≤ (1 + 21 / 50 * K) ^ 2 := by nlinarith [sq_nonneg (K - 2)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hbig : (2 * K ^ 2) ^ 2 ≤ (1 + y) ^ N := by
    calc
      (2 * K ^ 2) ^ 2 ≤ (3 / 2 * K) ^ 4 := by nlinarith [pow_pos (show 0 < K by linarith) 4]
      _ ≤ ((1 + (M : ℝ) * y) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
      _ ≤ (((1 + y) ^ M) ^ 2) ^ 4 := by gcongr
      _ = (1 + y) ^ (M * 2 * 4) := by rw [pow_mul, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hsq : (ratio t k ^ N) ^ 2 ≤ ((2 * K ^ 2)⁻¹) ^ 2 := by
    calc
      _ = (ratio t k ^ 2) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((1 + y)⁻¹) ^ N := pow_le_pow_left₀ (sq_nonneg _) (ratio_sq_le (by omega) ht k) N
      _ = ((1 + y) ^ N)⁻¹ := inv_pow _ _
      _ ≤ ((2 * K ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hbig
      _ = _ := (inv_pow _ _).symm
  exact (sq_le_sq₀ (pow_nonneg (ratio_nonneg t k) N) (by positivity)).mp hsq

/-! ### Telescoping sums -/

theorem hasSum_telescope (f : ℕ → ℝ) (hf : ∀ k, f (k + 1) ≤ f k)
    (hl : Filter.Tendsto f Filter.atTop (nhds 0)) : HasSum (fun k => f k - f (k + 1)) (f 0) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (hf k)) _).mpr ?_
  simp_rw [Finset.sum_range_sub']
  simpa using tendsto_const_nhds.sub hl

/-- The sum of `(2k+1)/(2(k(k+1))²)` over `k ≥ 1` is `1/2`. -/
theorem hasSum_weight : HasSum
    (fun k : ℕ => (2 * ((k + 1 : ℕ) : ℝ) + 1) *
      (2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2)⁻¹) (1 / 2) := by
  have h := (hasSum_telescope (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹)
    (fun k => by push_cast; gcongr; linarith)
    summable_inv_sq.tendsto_atTop_zero).mul_left (1 / 2)
  convert h using 1
  · funext k
    push_cast
    field_simp
    ring
  · norm_num

/-- The sum of `1/(k(k+1))` over `k ≥ 1` is `1`. -/
theorem hasSum_drop : HasSum
    (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹) 1 := by
  have h := hasSum_telescope (fun k : ℕ => ((k : ℝ) + 1)⁻¹)
    (fun k => by push_cast; gcongr; linarith)
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert h using 1
  · funext k
    push_cast
    field_simp
    ring
  · norm_num

/-! ### Bounds for the orders near `n / 2` -/

/-- A crude bound for every order `m ≥ 1` when `R² ≤ 10 N`. -/
theorem S_bound {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (h0 : 0 ≤ t) (ht : rad t ^ 2 ≤ 10 * (N : ℝ))
    (m : ℕ) (hm : 1 ≤ m) : rad t ^ (m + 1) * |S m t| ≤ 2 * (m ! : ℝ) * N := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR := rad_pos t
  have hs := poleW_summable (show 2 ≤ j + 2 by omega) t
  have hterm (k : ℕ) : rad t ^ (j + 2) * ‖poleW (j + 2) t (k + 1)‖ ≤
      10 / 36 * N * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
    rw [rad_pow_mul_norm]
    calc
      _ ≤ ratio t (k + 1) ^ 2 :=
        pow_le_pow_of_le_one (ratio_nonneg _ _) (ratio_le_one _ _) (by omega)
      _ ≤ 10 * N / (36 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
        rw [ratio_sq]
        refine div_le_div₀ (by positivity) ht (by positivity) ?_
        have := mul_le_mul_of_nonneg_right thirtysix_le_pi
          (show 0 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) by positivity)
        nlinarith [sq_nonneg (rad t)]
      _ = _ := by field_simp
  have hsum : rad t ^ (j + 2) * ‖∑' k : ℕ, poleW (j + 2) t k‖ ≤ N := by
    have h1 := ((summable_nat_add_iff 1).mpr hs.norm).mul_left (rad t ^ (j + 2))
    have h2 := h1.tsum_le_tsum hterm (hasSum_drop.mul_left _).summable
    rw [(hasSum_drop.mul_left _).tsum_eq, tsum_mul_left] at h2
    calc
      _ ≤ rad t ^ (j + 2) * ∑' k : ℕ, ‖poleW (j + 2) t k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs.norm) (by positivity)
      _ = rad t ^ (j + 2) * ‖poleW (j + 2) t 0‖ +
          rad t ^ (j + 2) * ∑' k : ℕ, ‖poleW (j + 2) t (k + 1)‖ := by
        rw [hs.norm.tsum_eq_zero_add, mul_add]
      _ ≤ 1 + 10 / 36 * N * 1 := by
        refine add_le_add ?_ h2
        rw [rad_pow_mul_norm]
        exact pow_le_one₀ (ratio_nonneg _ _) (ratio_le_one _ _)
      _ ≤ N := by linarith
  rw [S_poles j h0, ← Complex.re_tsum hs, abs_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ ((j + 1)! : ℝ) by positivity)]
  have h3 := Complex.abs_re_le_norm (∑' k : ℕ, poleW (j + 2) t k)
  calc
    _ = 2 * ((j + 1)! : ℝ) * (rad t ^ (j + 2) * |(∑' k : ℕ, poleW (j + 2) t k).re|) := by
      norm_num; ring
    _ ≤ 2 * ((j + 1)! : ℝ) * (rad t ^ (j + 2) * ‖∑' k : ℕ, poleW (j + 2) t k‖) := by gcongr
    _ ≤ _ := by gcongr

/-- The product of two orders is bounded by `4 N²` times the product of the factorials. -/
theorem S_mul_bound {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (h0 : 0 ≤ t) (ht : rad t ^ 2 ≤ 10 * (N : ℝ))
    {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    rad t ^ (c + d + 2) * |S c t * S d t| ≤ 4 * (N : ℝ) ^ 2 * ((c ! : ℝ) * (d ! : ℝ)) := by
  have h1 := S_bound hN h0 ht c hc
  have h2 := S_bound hN h0 ht d hd
  have hR := rad_pos t
  calc
    _ = (rad t ^ (c + 1) * |S c t|) * (rad t ^ (d + 1) * |S d t|) := by
      rw [abs_mul]; ring
    _ ≤ (2 * (c ! : ℝ) * N) * (2 * (d ! : ℝ) * N) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-! ### Numerical bounds -/

theorem pow_two_big (n : ℕ) (hn : 128 ≤ n) : 100000 * (n + 1) ^ 5 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (n + 1 + 1) ^ 5 ≤ 2 * (n + 1) ^ 5 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 128 := ⟨n - 128, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5)]
    rw [pow_succ 2 n]
    linarith

/-- `a! b! 2^(n-1) ≤ n!` for the two sizes of the product. -/
theorem factorial_split (n : ℕ) (hn : 0 < n) :
    (leftSize n)! * (rightSize n)! * 2 ^ (n - 1) ≤ n ! := by
  have hs := split_size_add hn
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (leftSize n) (rightSize n)
  rw [← Nat.choose_symm_add, hs] at hchoose
  have hmid : (n - 1).choose (leftSize n) = (n - 1).choose ((n - 1) / 2) := rfl
  have hsum : 2 ^ (n - 1) ≤ n * (n - 1).choose (leftSize n) := by
    rw [← Nat.sum_range_choose, hmid]
    calc
      _ ≤ ∑ _i ∈ Finset.range (n - 1 + 1), (n - 1).choose ((n - 1) / 2) :=
        Finset.sum_le_sum fun i _ => Nat.choose_le_middle i _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.sub_add_cancel hn]
  calc
    _ ≤ (leftSize n)! * (rightSize n)! * (n * (n - 1).choose (leftSize n)) := by gcongr
    _ = n * ((n - 1).choose (leftSize n) * (leftSize n)! * (rightSize n)!) := by ring
    _ = n * (n - 1)! := by rw [hchoose]
    _ = n ! := Nat.mul_factorial_pred (by omega)

/-! ### The main term -/

/-- `|w_k - t/R²| ≤ (2k+1) π / R²`, where `w_k` is the reciprocal of the `k`-th pole. -/
theorem inv_oddPole_sub (t : ℝ) (k : ℕ) :
    ‖(oddPole t (k : ℤ))⁻¹ - ((t / rad t ^ 2 : ℝ) : ℂ)‖ ≤ (2 * (k : ℝ) + 1) * Real.pi / rad t ^ 2 := by
  have hz := norm_pos_iff.mp (oddPole_norm_pos t k)
  have hR := rad_pos t
  have hL := oddPole_norm_pos t k
  have hR2 : ((rad t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set c : ℝ := (2 * (k : ℝ) + 1) * Real.pi with hc
  have hpi := Real.pi_pos
  have hc0 : Real.pi ≤ c := by
    rw [hc]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hzc : oddPole t (k : ℤ) = (t : ℂ) - (c : ℂ) * I := by
    unfold oddPole; rw [hc]; push_cast; ring
  have he : (oddPole t (k : ℤ))⁻¹ - ((t / rad t ^ 2 : ℝ) : ℂ) =
      (((Real.pi ^ 2 : ℝ) : ℂ) + ((t * c : ℝ) : ℂ) * I) /
        (oddPole t (k : ℤ) * ((rad t ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    field_simp
    rw [hzc, rad_sq]
    push_cast
    ring
  have hnum : ‖((Real.pi ^ 2 : ℝ) : ℂ) + ((t * c : ℝ) : ℂ) * I‖ ≤ c * ‖oddPole t (k : ℤ)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, oddPole_normSq_nat, ← hc, Complex.sq_norm, Complex.normSq_add_mul_I]
    have h4 : (Real.pi ^ 2) ^ 2 ≤ (c ^ 2) ^ 2 := by gcongr
    nlinarith
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (c * ‖oddPole t (k : ℤ)‖) * rad t ^ 2 := by gcongr
    _ = _ := by ring

/-- For the nearest pole the difference is exactly `iπ/R²`. -/
theorem inv_oddPole_zero_sub (t : ℝ) :
    (oddPole t ((0 : ℕ) : ℤ))⁻¹ - ((t / rad t ^ 2 : ℝ) : ℂ) = ((Real.pi / rad t ^ 2 : ℝ) : ℂ) * I := by
  have hz := norm_pos_iff.mp (oddPole_norm_pos t (0 : ℕ))
  have hR := rad_pos t
  have hR2 : ((rad t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hzc : oddPole t ((0 : ℕ) : ℤ) = (t : ℂ) - (Real.pi : ℂ) * I := by
    unfold oddPole; push_cast; ring
  rw [Complex.ofReal_div, Complex.ofReal_div]
  field_simp
  rw [hzc, rad_sq]
  push_cast
  linear_combination (Real.pi : ℂ) ^ 2 * I_sq

/-- `R^N w_0^N` has modulus one. -/
theorem nearest_sq (j : ℕ) (t : ℝ) :
    (rad t ^ j * (poleW j t 0).re) ^ 2 + (rad t ^ j * (poleW j t 0).im) ^ 2 = 1 := by
  have h := rad_pow_mul_norm j t 0
  have h1 : ratio t 0 = 1 := by
    unfold ratio rad
    exact mul_inv_cancel₀ (oddPole_norm_pos t _).ne'
  rw [h1, one_pow] at h
  have h2 := Complex.sq_norm (poleW j t 0)
  rw [Complex.normSq_apply] at h2
  calc
    _ = (rad t ^ j * ‖poleW j t 0‖) ^ 2 := by rw [mul_pow _ ‖_‖, h2]; ring
    _ = 1 := by rw [h, one_pow]

/-- After multiplication by `R^N`, the poles with `k ≥ 1`, weighted by numbers of modulus at
most `(2k+1) c`, contribute at most `c/2`. -/
theorem far_bound {N : ℕ} (hN : 128 ≤ N) {t : ℝ} (ht : rad t ^ 2 ≤ 10 * (N : ℝ))
    {c : ℝ} (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ ≤ (2 * (k : ℝ) + 1) * c)
    (hs : Summable fun k => (poleW N t k * z k).re) :
    |rad t ^ N * ∑' k, (poleW N t k * z k).re - rad t ^ N * (poleW N t 0 * z 0).re| ≤ c / 2 := by
  have hR := rad_pos t
  have hw := hasSum_weight.mul_left c
  have hterm (k : ℕ) : ‖rad t ^ N * (poleW N t (k + 1) * z (k + 1)).re‖ ≤
      c * ((2 * ((k + 1 : ℕ) : ℝ) + 1) *
        (2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2)⁻¹) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hR N)]
    calc
      _ ≤ rad t ^ N * ‖poleW N t (k + 1) * z (k + 1)‖ := by
        gcongr; exact Complex.abs_re_le_norm _
      _ = ratio t (k + 1) ^ N * ‖z (k + 1)‖ := by rw [norm_mul, ← mul_assoc, rad_pow_mul_norm]
      _ ≤ (2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2)⁻¹ *
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) * c) :=
        mul_le_mul (ratio_pow_le hN ht (k + 1) (by omega)) (hz _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h := tsum_of_norm_bounded hw hterm
  rw [tsum_mul_left, Real.norm_eq_abs] at h
  rw [hs.tsum_eq_zero_add]
  convert h using 1
  · congr 1; ring
  · ring

/-- The derivative estimate at a zero of `F_n` when `R² ≤ 10 (n+1)`. -/
theorem bulk_dominated {n : ℕ} (hn : 128 ≤ n) {t : ℝ} (h0 : 0 ≤ t)
    (ht : rad t ^ 2 ≤ 10 * ((n + 1 : ℕ) : ℝ))
    (hF : S n t + S (leftSize n) t * S (rightSize n) t = 0) :
    |S (leftSize n) t * S (rightSize n + 1) t| <
      |S (n + 1) t + S (leftSize n + 1) t * S (rightSize n) t +
        S (leftSize n) t * S (rightSize n + 1) t| := by
  have hsz := split_size_add (show 0 < n by omega)
  have ha : 1 ≤ leftSize n := by unfold leftSize; omega
  have hb : 1 ≤ rightSize n := by unfold rightSize; omega
  have hfac := factorial_split n (by omega)
  set a := leftSize n
  set b := rightSize n
  clear_value a b
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = m + 2 := ⟨_, rfl⟩
  rw [show m + 1 + 1 = N by omega] at ht
  have hN : 128 ≤ N := by omega
  have hNr : (129 : ℝ) ≤ N := by exact_mod_cast (show 129 ≤ N by omega)
  have hR := rad_pos t
  have hpi := Real.pi_gt_three
  set R := rad t with hRdef
  have htR : t ≤ R := by
    refine (sq_le_sq₀ h0 hR.le).mp ?_
    rw [hRdef, rad_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hRN : R ≤ 10 * N := by nlinarith only [ht, hNr, hR]
  -- the size of the products
  set f : ℝ := (a ! : ℝ) * (b ! : ℝ) with hf
  have hf0 : 0 < f := by positivity
  have hfac' : f * (50000 * (N : ℝ) ^ 5) ≤ ((m + 1)! : ℝ) := by
    have h1 : 50000 * N ^ 5 ≤ 2 ^ (m + 1 - 1) := by
      have := pow_two_big (m + 1) hn
      rw [Nat.add_sub_cancel]
      have h2 : m + 1 + 1 = N := by omega
      rw [h2, pow_succ 2 m] at this
      omega
    have h2 : a ! * b ! * (50000 * N ^ 5) ≤ (m + 1)! :=
      (Nat.mul_le_mul_left _ h1).trans hfac
    rw [hf]
    exact_mod_cast h2
  have hab : R ^ N * |S a t * S b t| ≤ 4 * (N : ℝ) ^ 2 * f := by
    have h := S_mul_bound (show 2 ≤ N by omega) h0 ht ha hb
    rwa [show a + b + 2 = N by omega] at h
  have ha1b : R ^ (N + 1) * |S (a + 1) t * S b t| ≤ 4 * (N : ℝ) ^ 3 * f := by
    have h := S_mul_bound (show 2 ≤ N by omega) h0 ht (show 1 ≤ a + 1 by omega) hb
    rw [show a + 1 + b + 2 = N + 1 by omega, Nat.factorial_succ] at h
    have : ((a + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show a + 1 ≤ N by omega)
    refine h.trans ?_
    calc
      _ = ((a + 1 : ℕ) : ℝ) * (4 * (N : ℝ) ^ 2 * f) := by push_cast; ring
      _ ≤ N * (4 * (N : ℝ) ^ 2 * f) := by gcongr
      _ = _ := by ring
  have hab1 : R ^ (N + 1) * |S a t * S (b + 1) t| ≤ 4 * (N : ℝ) ^ 3 * f := by
    have h := S_mul_bound (show 2 ≤ N by omega) h0 ht ha (show 1 ≤ b + 1 by omega)
    rw [show a + (b + 1) + 2 = N + 1 by omega, Nat.factorial_succ] at h
    have : ((b + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show b + 1 ≤ N by omega)
    refine h.trans ?_
    calc
      _ = ((b + 1 : ℕ) : ℝ) * (4 * (N : ℝ) ^ 2 * f) := by push_cast; ring
      _ ≤ N * (4 * (N : ℝ) ^ 2 * f) := by gcongr
      _ = _ := by ring
  -- the pole sums
  set P : ℝ := ∑' k : ℕ, (poleW N t k).re with hP
  set Q : ℝ := ∑' k : ℕ, (poleW (N + 1) t k).re with hQ
  have hSn : S (m + 1) t = -2 * ((m + 1)! : ℝ) * P := by
    rw [S_poles m h0, ← hNdef]
  have hSn1 : S (m + 1 + 1) t = -2 * ((N : ℝ) * ((m + 1)! : ℝ)) * Q := by
    rw [S_poles (m + 1) h0, Nat.factorial_succ (m + 1), show m + 1 + 2 = N + 1 by omega,
      show m + 1 + 1 = N by omega]
    push_cast
    ring
  set G : ℝ := ((m + 1)! : ℝ) with hG
  have hG0 : 0 < G := by positivity
  set c : ℝ := t / R ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  clear_value f G c
  let z : ℕ → ℂ := fun k => (oddPole t (k : ℤ))⁻¹ - (c : ℂ)
  have hsP : Summable fun k : ℕ => (poleW N t k).re :=
    Complex.hasSum_re (poleW_summable (by omega) t).hasSum |>.summable
  have hsQ : Summable fun k : ℕ => (poleW (N + 1) t k).re :=
    Complex.hasSum_re (poleW_summable (by omega) t).hasSum |>.summable
  have hzterm (k : ℕ) : (poleW N t k * z k).re =
      (poleW (N + 1) t k).re - c * (poleW N t k).re := by
    simp only [z, mul_sub, poleW, pow_succ, Complex.sub_re]
    rw [mul_comm _ (c : ℂ), Complex.re_ofReal_mul]
  have hsD : Summable fun k : ℕ => (poleW N t k * z k).re := by
    simp_rw [hzterm]; exact hsQ.sub (hsP.mul_left c)
  have hD : ∑' k : ℕ, (poleW N t k * z k).re = Q - c * P := by
    simp_rw [hzterm]
    rw [hsQ.tsum_sub (hsP.mul_left c), tsum_mul_left]
  have hfarD := far_bound hN ht (c := Real.pi / R ^ 2) z
    (fun k => by
      have := inv_oddPole_sub t k
      rw [mul_div_assoc, ← hRdef] at this
      simp only [z, hc]
      exact this) hsD
  have hfarP := far_bound hN ht (c := 1) (fun _ => 1)
    (fun k => by simp) (by simpa using hsP)
  simp only [mul_one] at hfarP
  rw [hD] at hfarD
  rw [← hP] at hfarP
  have hz0 : (poleW N t 0 * z 0).re = -(Real.pi / R ^ 2 * (poleW N t 0).im) := by
    simp only [z, hc]
    rw [hRdef, inv_oddPole_zero_sub, ← mul_assoc, mul_comm _ ((_ : ℝ) : ℂ), mul_assoc,
      Complex.re_ofReal_mul]
    simp
  rw [hz0] at hfarD
  have hunit := nearest_sq N t
  rw [← hRdef] at hunit hfarD hfarP
  set A := R ^ N * (poleW N t 0).re
  set B := R ^ N * (poleW N t 0).im with hB
  clear_value A P Q B R
  -- the zero makes the real part small
  have hPprod : 2 * G * P = S a t * S b t := by
    rw [hSn] at hF; linarith
  have hPsmall : |R ^ N * P| ≤ 1 / 100 := by
    have h1 : 2 * G * |R ^ N * P| = R ^ N * |S a t * S b t| := by
      rw [← hPprod, abs_mul, abs_mul (2 * G), abs_of_pos (pow_pos hR N),
        abs_of_pos (by positivity : 0 < 2 * G)]
      ring
    have h2 : 2 * G * |R ^ N * P| ≤ 2 * G * (1 / 100) := by
      rw [h1]
      refine hab.trans ?_
      have h3 : 400 * (N : ℝ) ^ 2 ≤ 50000 * (N : ℝ) ^ 5 * 2 := by
        have : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith only [this, pow_pos (show (0 : ℝ) < N by linarith) 2]
      nlinarith only [mul_le_mul_of_nonneg_left h3 hf0.le, hfac']
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hA : |A| ≤ 51 / 100 := by
    have h1 := abs_le.mp hfarP
    have h2 := abs_le.mp hPsmall
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hBbig : 85 / 100 ≤ |B| := by
    by_contra! h
    have h1 : A ^ 2 ≤ (51 / 100) ^ 2 := by rw [← sq_abs A]; gcongr
    have h2 : B ^ 2 ≤ (85 / 100) ^ 2 := by rw [← sq_abs B]; gcongr
    norm_num at h1 h2
    linarith
  have hDbig : 1 ≤ R ^ (N + 2) * |Q - c * P| := by
    have h1 : R ^ N * -(Real.pi / R ^ 2 * (poleW N t 0).im) = -(Real.pi / R ^ 2 * B) := by
      rw [hB]; ring
    rw [h1] at hfarD
    have h2 : Real.pi / R ^ 2 * |B| ≤ |R ^ N * (Q - c * P)| + Real.pi / R ^ 2 / 2 := by
      have h3 := abs_sub_abs_le_abs_sub (-(Real.pi / R ^ 2 * B)) (R ^ N * (Q - c * P))
      rw [abs_sub_comm, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / R ^ 2)] at h3
      linarith
    rw [abs_mul (R ^ N), abs_of_pos (pow_pos hR N)] at h2
    have h4 : Real.pi / R ^ 2 * (35 / 100) ≤ R ^ N * |Q - c * P| := by
      have : Real.pi / R ^ 2 * (85 / 100) ≤ Real.pi / R ^ 2 * |B| := by gcongr
      linarith
    calc
      1 ≤ Real.pi * (35 / 100) := by linarith
      _ = R ^ 2 * (Real.pi / R ^ 2 * (35 / 100)) := by field_simp
      _ ≤ R ^ 2 * (R ^ N * |Q - c * P|) := by gcongr
      _ = _ := by ring
  -- comparison
  have hE : S (m + 1 + 1) t = -(2 * (N * G) * (Q - c * P)) - N * c * (S a t * S b t) := by
    rw [hSn1, ← hPprod]; ring
  have hcR : c * R ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, div_le_one₀ (by positivity)]
    nlinarith only [htR, hR]
  have hcprod : R ^ (N + 2) * |N * c * (S a t * S b t)| ≤ R * (4 * (N : ℝ) ^ 3 * f) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * c)]
    calc
      _ = R * (N * (c * R) * (R ^ N * |S a t * S b t|)) := by ring
      _ ≤ R * (N * 1 * (4 * (N : ℝ) ^ 2 * f)) := by gcongr
      _ = _ := by ring
  have key : R ^ (N + 2) * |S a t * S (b + 1) t| <
      R ^ (N + 2) * |S (m + 1 + 1) t + S (a + 1) t * S b t + S a t * S (b + 1) t| := by
    have tri : |2 * (N * G) * (Q - c * P)| - |N * c * (S a t * S b t)| - |S (a + 1) t * S b t| -
        |S a t * S (b + 1) t| ≤
        |S (m + 1 + 1) t + S (a + 1) t * S b t + S a t * S (b + 1) t| := by
      rw [hE]
      have e1 := neg_abs_le (N * c * (S a t * S b t))
      have e2 := le_abs_self (N * c * (S a t * S b t))
      have e3 := neg_abs_le (S (a + 1) t * S b t)
      have e4 := le_abs_self (S (a + 1) t * S b t)
      have e5 := neg_abs_le (S a t * S (b + 1) t)
      have e6 := le_abs_self (S a t * S (b + 1) t)
      rcases abs_cases (2 * (N * G) * (Q - c * P)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; refine le_trans ?_ (neg_le_abs _); linarith
      · rw [h]; refine le_trans ?_ (le_abs_self _); linarith
    have hpow : 0 < R ^ (N + 2) := pow_pos hR _
    have tri' := mul_le_mul_of_nonneg_left tri hpow.le
    have g1 : 2 * (N * G) ≤ R ^ (N + 2) * |2 * (N * G) * (Q - c * P)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ((N : ℝ) * G))]
      nlinarith only [mul_le_mul_of_nonneg_left hDbig (by positivity : 0 ≤ 2 * ((N : ℝ) * G))]
    have g2 : R ^ (N + 2) * |S (a + 1) t * S b t| ≤ R * (4 * (N : ℝ) ^ 3 * f) := by
      calc
        _ = R * (R ^ (N + 1) * |S (a + 1) t * S b t|) := by ring
        _ ≤ _ := by gcongr
    have g3 : R ^ (N + 2) * |S a t * S (b + 1) t| ≤ R * (4 * (N : ℝ) ^ 3 * f) := by
      calc
        _ = R * (R ^ (N + 1) * |S a t * S (b + 1) t|) := by ring
        _ ≤ _ := by gcongr
    have g4 : R * (4 * (N : ℝ) ^ 3 * f) ≤ 40 * (N : ℝ) ^ 4 * f := by
      calc
        _ ≤ 10 * N * (4 * (N : ℝ) ^ 3 * f) := by gcongr
        _ = _ := by ring
    have g5 : 160 * (N : ℝ) ^ 4 * f < 2 * (N * G) := by
      have h1 : (N : ℝ) * (f * (50000 * (N : ℝ) ^ 5)) ≤ N * G := by gcongr
      have h2 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 0 < (N : ℝ) ^ 4 * f := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h2 hf0.le, h1, h3]
    linarith
  exact lt_of_mul_lt_mul_left key (by positivity)

end DukesRevstackAllOrders
