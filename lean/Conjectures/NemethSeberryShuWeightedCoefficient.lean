import Conjectures.NemethSeberryShuRookCoefficientMagnitude
import Conjectures.NemethSeberryShuBinomialMode

open Finset Polynomial

namespace NemethSeberryShu

/-- The polynomial whose coefficients are elementary symmetric functions of the coordinates. -/
noncomputable def productPolynomial {n : ℕ} (x : Fin n → ℂ) : ℂ[X] :=
  ∏ i, (1 + C (x i) * X)

private theorem productPolynomial_scale {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    (productPolynomial x).comp (C (r : ℂ) * X) =
      ∏ i, (1 + C ((r : ℂ) * x i) * X) := by
  rw [productPolynomial, Polynomial.prod_comp]
  apply prod_congr rfl
  intro i _
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  rw [← mul_assoc, ← map_mul, mul_comm (x i) (r : ℂ)]

/-- The deterministic weighted coefficient bound in the interior degree range.
The Gaussian step applies this inequality to each pair of centered vectors. -/
private theorem weighted_product_coeff_le_of_pos_lt {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (x y : Fin n → ℂ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    {M : ℝ} (hM : 0 < M) (hMx : ∑ i, ‖x i‖ ^ 2 = M) (hMy : ∑ i, ‖y i‖ ^ 2 = M) :
    ((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) *
      ‖(productPolynomial x).coeff m * (productPolynomial y).coeff m‖ ≤
      (n + 1 : ℝ) * M ^ m / (m.factorial : ℝ) := by
  let N : ℝ := n
  let K : ℝ := (n - m : ℕ)
  let j : ℝ := m
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hm.trans hmn
  have hj : 0 < j := by dsimp [j]; exact_mod_cast hm
  have hK : 0 < K := by dsimp [K]; exact_mod_cast Nat.sub_pos_of_lt hmn
  have hNj : N = j + K := by
    dsimp [N, j, K]
    rw [Nat.cast_sub hmn.le]
    ring
  let r := Real.sqrt (N * j / (M * K))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = N * j / (M * K) := Real.sq_sqrt (by positivity)
  have hbase : 1 + r ^ 2 * M / N = N / K := by
    rw [hrr]
    field_simp
    linarith
  have hcoeff (z : Fin n → ℂ) (hz : ∑ i, z i = 0) (hMz : ∑ i, ‖z i‖ ^ 2 = M) :
      (‖(productPolynomial z).coeff m‖ * r ^ m) ^ 2 ≤ (N / K) ^ n := by
    have hh := centered_product_coeff_norm_sq_le (hm.trans hmn) z hz r m
    rw [← productPolynomial_scale, comp_C_mul_X_coeff, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hMz] at hh
    change _ ≤ (1 + r ^ 2 * M / N) ^ n at hh
    rwa [hbase] at hh
  let A := ‖(productPolynomial x).coeff m * (productPolynomial y).coeff m‖
  have hA : 0 ≤ A := norm_nonneg _
  have hscale : A * r ^ (2 * m) ≤ (N / K) ^ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show (A * r ^ (2 * m)) ^ 2 =
        (‖(productPolynomial x).coeff m‖ * r ^ m) ^ 2 *
          (‖(productPolynomial y).coeff m‖ * r ^ m) ^ 2 by
      dsimp [A]
      rw [norm_mul, pow_mul]
      ring]
    have hpos : 0 ≤ (N / K) ^ n := by positivity
    simpa only [pow_two] using
      mul_le_mul (hcoeff x hx hMx) (hcoeff y hy hMy) (sq_nonneg _) hpos
  have hscaled : A * (N * j) ^ m * K ^ n ≤ N ^ n * (M * K) ^ m := by
    rw [pow_mul, hrr, div_pow, div_pow, ← mul_div_assoc] at hscale
    exact (div_le_div_iff₀ (pow_pos (mul_pos hM hK) _) (pow_pos hK _)).mp hscale
  have hlen : m + (n - m) = n := Nat.add_sub_of_le hmn.le
  have hkp : K ^ n = K ^ m * K ^ (n - m) := by rw [← pow_add, hlen]
  have hnp : N ^ n = N ^ m * N ^ (n - m) := by rw [← pow_add, hlen]
  rw [mul_pow, mul_pow, hkp, hnp] at hscaled
  have hsmall : A * (j ^ m * K ^ (n - m)) ≤ N ^ (n - m) * M ^ m := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos (pow_pos hN m) (pow_pos hK m))).mp
    convert hscaled using 1 <;> ring
  have hmode :
      N ^ n ≤ (n + 1 : ℝ) * ((n.choose m : ℝ) * j ^ m * K ^ (n - m)) := by
    dsimp [N, j, K]
    exact_mod_cast binomial_mode_mass_lower_bound n m hmn.le
  have hbound : N ^ m * A ≤ (n + 1 : ℝ) * (n.choose m : ℝ) * M ^ m := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hN (n - m))).mp
    calc
      N ^ m * A * N ^ (n - m) = A * N ^ n := by rw [hnp]; ring
      _ ≤ A * ((n + 1 : ℝ) * ((n.choose m : ℝ) * j ^ m * K ^ (n - m))) :=
        mul_le_mul_of_nonneg_left hmode hA
      _ = ((n + 1 : ℝ) * (n.choose m : ℝ)) * (A * (j ^ m * K ^ (n - m))) := by ring
      _ ≤ ((n + 1 : ℝ) * (n.choose m : ℝ)) * (N ^ (n - m) * M ^ m) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  have hchoose :
      (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn.le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (n : ℝ) ^ m * ((n - m).factorial : ℝ) * A * (m.factorial : ℝ) =
        (N ^ m * A) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by dsimp [N]; ring
    _ ≤ ((n + 1 : ℝ) * (n.choose m : ℝ) * M ^ m) *
        ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by
      rw [← hchoose]
      ring


private theorem productPolynomial_coeff_top {n : ℕ} (x : Fin n → ℂ) :
    (productPolynomial x).coeff n = ∏ i, x i := by
  have hdegree (i : Fin n) : (1 + C (x i) * X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  simpa [productPolynomial, coeff_add, coeff_C_mul_X, coeff_one] using
    coeff_prod_of_natDegree_le (s := univ) (fun i : Fin n => 1 + C (x i) * X)
      1 (fun i _ => hdegree i)

private theorem productPolynomial_coeff_top_norm_sq_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    ‖(productPolynomial x).coeff n‖ ^ 2 ≤ ((∑ i, ‖x i‖ ^ 2) / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ => 1)
    (fun i => ‖x i‖ ^ 2) (by intros; norm_num) (by simpa using hn')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hmean
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => sq_nonneg _) _) hmean n
  rw [← Real.rpow_mul_natCast (prod_nonneg fun i _ => sq_nonneg _),
    inv_mul_cancel₀ hn'.ne', Real.rpow_one] at hpow
  rwa [productPolynomial_coeff_top, norm_prod, ← prod_pow]

/-- The factorially weighted product of coefficients for two centered
vectors of squared norm `M` is bounded by `(n+1)M^m/m!`. -/
theorem weighted_product_coeff_le {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (x y : Fin n → ℂ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    {M : ℝ} (hMx : ∑ i, ‖x i‖ ^ 2 = M) (hMy : ∑ i, ‖y i‖ ^ 2 = M) :
    ((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) *
      ‖(productPolynomial x).coeff m * (productPolynomial y).coeff m‖ ≤
      (n + 1 : ℝ) * M ^ m / (m.factorial : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 ≤ M := hMx ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hm0 : m = 0
  · subst m
    have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [productPolynomial, coeff_zero_eq_eval_zero, Polynomial.eval_prod, hfact]
  by_cases hM0 : M = 0
  · have hnot (i : Fin n) : ‖x i‖ ^ 2 ≤ 0 := by
      rw [← hM0, ← hMx]
      exact single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    have hzero (i : Fin n) : x i = 0 := by
      apply norm_eq_zero.mp
      nlinarith [hnot i]
    simp [productPolynomial, hzero, hm0, hM0, coeff_one]
  by_cases htop : m = n
  · subst m
    have hX := productPolynomial_coeff_top_norm_sq_le hn x
    have hY := productPolynomial_coeff_top_norm_sq_le hn y
    rw [hMx] at hX
    rw [hMy] at hY
    have hB : ‖(productPolynomial x).coeff n * (productPolynomial y).coeff n‖ ≤ (M / n) ^ n := by
      rw [norm_mul]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      simpa only [pow_two] using mul_le_mul hX hY (sq_nonneg _) (show 0 ≤ (M / n) ^ n by positivity)
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    calc
      _ ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * (M / n) ^ n :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = M ^ n / (n.factorial : ℝ) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [pow_nonneg hM n]
  exact weighted_product_coeff_le_of_pos_lt (Nat.pos_of_ne_zero hm0) (lt_of_le_of_ne hm htop)
    x y hx hy (lt_of_le_of_ne hM (Ne.symm hM0)) hMx hMy

end NemethSeberryShu
