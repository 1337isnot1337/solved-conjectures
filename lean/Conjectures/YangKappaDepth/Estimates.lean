import Conjectures.YangKappaDepth.Counterexample
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Growth of the greedy sequence and the gain in reciprocal sum
-/

namespace YangKappaDepth

/-! ## Bounds on the greedy sequence -/

/-- The quadratic bound in equation (4), with denominators cleared. -/
theorem W_upper {n : ℕ} (hn : 4 ≤ n) :
    W n = 8 * n - 24 ∨ 72 * W n ≤ (2 * (n : ℤ) + 39) ^ 2 + 72 * n - 1728 := by
  rcases W_attained hn with h | ⟨k, hk, -, h⟩
  · exact Or.inl h
  · right
    have := ell_bound (k := k) (by omega) n
    rw [h]
    nlinarith [sq_nonneg (18 * (k : ℤ) - (2 * n + 39))]

/-- Equation (4) of the written proof. -/
theorem W_le_sq {n : ℕ} (hn : 4 ≤ n) : W n ≤ (n : ℤ) ^ 2 := by
  rcases W_upper hn with h | h
  · rw [h]; nlinarith [sq_nonneg ((n : ℤ) - 4)]
  · nlinarith [sq_nonneg (34 * (n : ℤ) - 57)]

theorem ell_ge_cube {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    ((k : ℤ) + 1) * n - k ^ 3 ≤ ell k n := by
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_left (W_le_sq hk) (by linarith : (0 : ℤ) ≤ k - 3)
  have h2 := two_P k
  rw [ell, line22]
  nlinarith [sq_nonneg (26 * (k : ℤ) - 57)]

/-- The lower bound `W n ≥ (3/8) n^{3/2}` for large `n`. -/
theorem W_ge_sqrt {n : ℕ} (hn : 144 ≤ n) : 3 / 8 * √(n : ℝ) ^ 3 ≤ (W n : ℝ) := by
  set s := √(n : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs12 : 12 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    have : (144 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set k := ⌊s / 2⌋₊
  have hk1 : (k : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
  have hk2 : s / 2 < k + 1 := Nat.lt_floor_add_one _
  have hk6 : 6 ≤ k := Nat.le_floor (by push_cast; linarith)
  have h1 := (ell_ge_cube (k := k) (by omega) n).trans (ell_le_W (by omega) (by omega))
  have h1' : ((k : ℝ) + 1) * n - (k : ℝ) ^ 3 ≤ (W n : ℝ) := by exact_mod_cast h1
  have h2 : (k : ℝ) ^ 3 ≤ (s / 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk1 3
  have h3 : s / 2 * s ^ 2 ≤ ((k : ℝ) + 1) * n := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_right hk2.le (by positivity)
  nlinarith

/-! ## Summability -/

theorem summable_sqrt_cube : Summable fun n : ℕ => (√(n : ℝ) ^ 3)⁻¹ := by
  have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).2 (by norm_num)
  refine h.congr fun n => ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem summable_of_sqrt {a : ℕ → ℤ} {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : ∀ n, N ≤ n → c * √(n : ℝ) ^ 3 ≤ (a n : ℝ)) :
    Summable fun n : ℕ => (a n : ℝ)⁻¹ := by
  refine Summable.of_norm_bounded_eventually_nat (summable_sqrt_cube.mul_left c⁻¹) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1).trans hn
  have h1 : 0 < c * √(n : ℝ) ^ 3 := by positivity
  have h2 := h n ((le_max_left _ _).trans hn)
  rw [Real.norm_of_nonneg (inv_nonneg.2 (h1.le.trans h2)), ← mul_inv]
  exact inv_anti₀ h1 h2

theorem W_summable : Summable fun n : ℕ => (W n : ℝ)⁻¹ :=
  summable_of_sqrt (by norm_num) fun _ => W_ge_sqrt

theorem Above.summable {a : ℕ → ℤ} (h : Above a) : Summable fun n : ℕ => (a n : ℝ)⁻¹ :=
  summable_of_sqrt (c := 3 / 8) (by norm_num) (N := 144) fun n hn =>
    (W_ge_sqrt hn).trans (by exact_mod_cast h.ge n)

theorem A_summable : Summable fun n : ℕ => (A n : ℝ)⁻¹ :=
  summable_of_sqrt (c := 3 / 8) (by norm_num) (N := 883) fun n hn =>
    (W_ge_sqrt (by omega)).trans (by exact_mod_cast A_ge (Or.inr hn))

theorem summable_shift {a : ℕ → ℤ} (h : Summable fun n : ℕ => (a n : ℝ)⁻¹) :
    Summable fun n : ℕ => (a (n + 1) : ℝ)⁻¹ :=
  (summable_nat_add_iff (f := fun n : ℕ => (a n : ℝ)⁻¹) 1).2 h

/-- With the unused value at zero equal to zero, the reciprocal sum may start at zero. -/
theorem rhoReal_eq {a : ℕ → ℤ} (h0 : a 0 = 0) (h : Summable fun n : ℕ => (a n : ℝ)⁻¹) :
    rhoReal a = ∑' n : ℕ, (a n : ℝ)⁻¹ := by
  rw [h.tsum_eq_zero_add, h0]; simp [rhoReal]

/-- The two versions of the reciprocal sum agree whenever the series converges. -/
theorem rho_eq_ofReal {a : ℕ → ℤ} (hpos : ∀ n, 1 ≤ n → 0 < a n)
    (h : Summable fun n : ℕ => (a (n + 1) : ℝ)⁻¹) : rho a = ENNReal.ofReal (rhoReal a) :=
  (ENNReal.ofReal_tsum_of_nonneg
    (fun n => inv_nonneg.2 (by exact_mod_cast (hpos (n + 1) (by omega)).le)) h).symm

theorem rho_anti {a c : ℕ → ℤ} (hpos : ∀ n, 1 ≤ n → 0 < a n) (h : ∀ n, 1 ≤ n → a n ≤ c n) :
    rho c ≤ rho a := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (inv_anti₀ ?_ ?_)
  · exact_mod_cast hpos (n + 1) (by omega)
  · exact_mod_cast h (n + 1) (by omega)

/-! ## The gain -/

theorem ell_714 (n : ℕ) : ell 714 n = 715 * n - 19977684 := by
  have h := two_P 714
  rw [ell, line22, W_714]; push_cast; linarith

theorem W_ge_repair {n : ℕ} (hn : 83000 ≤ n) : 39367316 ≤ W n := by
  have h := ell_le_W (k := 714) (n := n) (by norm_num) (by omega)
  rw [ell_714] at h
  have : (83000 : ℤ) ≤ n := by exact_mod_cast hn
  linarith

theorem e_sum : ∑ j ∈ Finset.Ioo 714 883, e j = 7110 := by decide +kernel

theorem e_moment : ∑ j ∈ Finset.Ioo 714 883, e j * j = 5677335 := by decide +kernel

/-- The cost charged to each index of the repair interval. -/
noncomputable def cost (n : ℕ) : ℝ :=
  if n ∈ Finset.Ico 83000 113000 then 70000 / 39000000 ^ 2 else 0

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost; split_ifs <;> positivity

theorem cost_sum (s : Finset ℕ) : ∑ n ∈ s, cost n ≤ 1.4e-6 := by
  unfold cost
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have h : (s ∩ Finset.Ico 83000 113000).card ≤ 30000 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have h' : ((s ∩ Finset.Ico 83000 113000).card : ℝ) ≤ 30000 := by exact_mod_cast h
  calc _ ≤ (30000 : ℝ) * (70000 / 39000000 ^ 2) := by gcongr
    _ ≤ _ := by norm_num

/-- Outside index 82 the loss is confined to the repair interval. -/
theorem loss_le {n : ℕ} (hn : n ≠ 82) : (W n : ℝ)⁻¹ - (A n : ℝ)⁻¹ ≤ cost n := by
  by_cases hJ : 714 < n ∧ n < 883
  · have h1 := A_mid_lt hJ.1 hJ.2
    have h0 := A_isKappa.pos n (by omega)
    have h2 : (W n : ℝ)⁻¹ ≤ (A n : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast h0) (by exact_mod_cast h1.le)
    linarith [cost_nonneg n]
  by_cases hR : n ∈ Finset.Ico 83000 113000
  · rw [cost, ite_eq_left hR]
    rw [Finset.mem_Ico] at hR
    have hW := W_ge_repair hR.1
    have hge := A_ge (n := n) (by omega)
    have hlt := (A_sub_b (n := n) (by omega)).2
    rw [b, e_out (by omega), ite_eq_right hn] at hlt
    have hW' : (39000000 : ℝ) ≤ W n := by exact_mod_cast (by linarith : (39000000 : ℤ) ≤ W n)
    have hA' : (39000000 : ℝ) ≤ A n := hW'.trans (by exact_mod_cast hge)
    have hd : (A n : ℝ) - W n ≤ 70000 := by
      exact_mod_cast (by linarith : A n - W n ≤ 70000)
    have hd0 : (0 : ℝ) ≤ (A n : ℝ) - W n := by exact_mod_cast sub_nonneg.2 hge
    rw [inv_sub_inv (by linarith) (by linarith)]
    apply div_le_div₀ (by norm_num) hd (by norm_num)
    nlinarith
  · rw [A_eq_W (by rw [Finset.mem_Ico] at hR; omega), sub_self]
    exact cost_nonneg n

/-- The tangent bound used in place of the convexity inequality for `x⁻²`. -/
theorem gain_mid {n : ℕ} (h1 : 714 < n) (h2 : n < 883) :
    (e n : ℝ) * (3 * 37592.5 - 2 * (83 * n - 28683)) / 37592.5 ^ 3 ≤
      (A n : ℝ)⁻¹ - (W n : ℝ)⁻¹ := by
  have hA : (A n : ℝ) = W n - e n := by
    have := A_mid h1 h2
    rw [← e_in h1 h2] at this
    exact_mod_cast this
  have hW : (W n : ℝ) = 83 * n - 28683 := by exact_mod_cast W_mid h1.le h2.le
  have h0 : (0 : ℝ) < A n := by exact_mod_cast A_isKappa.pos n (by omega)
  have he : (0 : ℝ) ≤ e n := by exact_mod_cast e_nonneg n
  have hw0 : (0 : ℝ) < W n := by linarith
  rw [inv_sub_inv h0.ne' hw0.ne', show (W n : ℝ) - A n = e n by rw [hA]; ring, ← hW]
  have h3 : (3 * 37592.5 - 2 * (W n : ℝ)) / 37592.5 ^ 3 ≤ 1 / (W n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ((W n : ℝ) - 37592.5))
      (by linarith : (0 : ℝ) ≤ 37592.5 + 2 * W n)]
  calc _ = (e n : ℝ) * ((3 * 37592.5 - 2 * (W n : ℝ)) / 37592.5 ^ 3) := by ring
    _ ≤ e n * (1 / (W n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h3 he
    _ = e n / (W n : ℝ) ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left he (by positivity) (by nlinarith)

theorem gain_mid_sum : (5e-6 : ℝ) <
    ∑ n ∈ Finset.Ioo 714 883, ((A n : ℝ)⁻¹ - (W n : ℝ)⁻¹) := by
  have h1 : (∑ j ∈ Finset.Ioo 714 883, (e j : ℝ)) = 7110 := by exact_mod_cast e_sum
  have h2 : (∑ j ∈ Finset.Ioo 714 883, (e j : ℝ) * j) = 5677335 := by exact_mod_cast e_moment
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun n hn =>
    gain_mid (Finset.mem_Ioo.1 hn).1 (Finset.mem_Ioo.1 hn).2)
  have h3 : ∑ n ∈ Finset.Ioo 714 883,
      (e n : ℝ) * (3 * 37592.5 - 2 * (83 * n - 28683)) / 37592.5 ^ 3 =
      ((3 * 37592.5 + 57366) * (∑ j ∈ Finset.Ioo 714 883, (e j : ℝ)) -
        166 * ∑ j ∈ Finset.Ioo 714 883, (e j : ℝ) * j) / 37592.5 ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h3, h1, h2]; norm_num

theorem diff_ge (n : ℕ) :
    (if n = 82 then -(1 / (632 * 633) : ℝ) else 0) +
      (if n ∈ Finset.Ioo 714 883 then (A n : ℝ)⁻¹ - (W n : ℝ)⁻¹ else 0) - cost n ≤
    (A n : ℝ)⁻¹ - (W n : ℝ)⁻¹ := by
  by_cases h : n = 82
  · subst h
    rw [ite_eq_left rfl, ite_eq_right (by simp), cost, ite_eq_right (by simp), A_82, W_82]
    norm_num
  · rw [ite_eq_right h]
    split_ifs with hJ
    · linarith [cost_nonneg n]
    · linarith [loss_le h]

theorem rhoReal_sub : rhoReal A - rhoReal W =
    ∑ n ∈ Finset.range 113000, ((A n : ℝ)⁻¹ - (W n : ℝ)⁻¹) := by
  rw [rhoReal_eq (A_small (by norm_num)) A_summable,
    rhoReal_eq (W_small (by norm_num)) W_summable, ← A_summable.tsum_sub W_summable]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [A_eq_W (by omega), sub_self]

/-- The gain in reciprocal sum. -/
theorem rhoReal_gain : rhoReal W + 1e-6 < rhoReal A := by
  have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range 113000) => diff_ge n
  rw [← rhoReal_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (by simp), Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun n hn => by
      rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega)] at h1
  have h2 := cost_sum (Finset.range 113000)
  have h3 := gain_mid_sum
  norm_num at h1 h2 h3 ⊢
  linarith

theorem rho_gain : rho W < rho A := by
  rw [rho_eq_ofReal W_isKappa.pos (summable_shift W_summable),
    rho_eq_ofReal A_isKappa.pos (summable_shift A_summable)]
  have h0 : 0 ≤ rhoReal W := tsum_nonneg fun n =>
    inv_nonneg.2 (by exact_mod_cast (W_isKappa.pos (n + 1) (by omega)).le)
  have := rhoReal_gain
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

theorem Above.rho_le {a : ℕ → ℤ} (h : Above a) : rho a ≤ rho W :=
  rho_anti W_isKappa.pos fun n _ => h.ge n

theorem Above.rhoReal_le {a : ℕ → ℤ} (h : Above a) : rhoReal a ≤ rhoReal W :=
  (summable_shift h.summable).tsum_le_tsum (fun n => inv_anti₀
    (by exact_mod_cast W_isKappa.pos (n + 1) (by omega)) (by exact_mod_cast h.ge (n + 1)))
    (summable_shift W_summable)

end YangKappaDepth
