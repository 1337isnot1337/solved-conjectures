import Conjectures.SpanningCubeSelect

/-! # Summing the test bounds over the levels

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

lemma lim_nonneg (D i : ℕ) (α : ℝ) : 0 ≤ lim D i α := by
  unfold lim; split_ifs <;> positivity

private lemma lim_min (hD : 10 ^ 24 ≤ D) (j : ℕ) (α : ℝ) :
    min (tau D (j + 1)) (lim D (j + 1) α) ≤ tau D j * α ^ 2 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have key : tau D (j + 1) * ((D : ℝ) ^ 4 * D ^ (2 * (j + 1))) ^ 4 ≤ tau D j ^ 2 := by
    have a : ((D : ℝ) ^ 4 * D ^ (2 * (j + 1))) ^ 4 ≤ exp ((24 + 8 * j) * D) := by
      calc
        _ = (D : ℝ) ^ (24 + 8 * j) := by rw [← pow_add, ← pow_mul]; congr 1; ring
        _ ≤ exp D ^ (24 + 8 * j) := by gcongr; linarith [add_one_le_exp (D : ℝ)]
        _ = _ := by rw [← exp_nat_mul]; push_cast; rfl
    refine (mul_le_mul_of_nonneg_left a (exp_pos _).le).trans ?_
    simp only [tau]
    rw [← exp_nat_mul, ← exp_add]
    refine exp_le_exp.mpr ?_
    have b := succ_le_pow (D := D) (by omega) j
    have t1 : (1 : ℝ) ≤ D ^ j := one_le_pow₀ (by linarith)
    rw [pow_succ]; push_cast
    have c : (24 + 8 * (j : ℝ)) * D ≤ 24 * D ^ j * D := by gcongr; linarith
    have d : 4 * (D : ℝ) ^ j ≤ D ^ j * D := by nlinarith
    linarith
  by_contra hn
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (not_le.mp hn)
  have z : 0 ≤ tau D j * α ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have := mul_lt_mul'' h1 h2 z z
  rw [lim, ite_eq_right (Nat.succ_ne_zero j), mul_pow _ α] at this
  have k := mul_le_mul_of_nonneg_right key (by positivity : 0 ≤ α ^ 4)
  nlinarith

/-- The selected bounds of one test add up to less than its covered fraction. -/
theorem sum_levels (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop} {V : I → W n}
    (hC : X.Calm R V) (hF : ∀ i, 1 ≤ i → i ≤ L → Fine X R Q i {y | X.l y ≤ i} V)
    (hF0 : Fine X R Q 0 {y | X.height R V y = 0} V) (T : Fin Q → Option (Fin n) → W n)
    (h1 : dd n D * 2 ^ n ≤ #(cover R T)) (h2 : (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n) :
    ∑ y, rate R (gam n D (X.height R V y)) (Meets R D (cover R T)) (X.F (X.height R V y) y) V +
      2 * del n D * 2 ^ n ≤ #(cover R T) := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have n1 := B.n_big
  have top := xi_top (n := n) B.hD B.hL' (by have := B.hn; have := B.hD; nlinarith)
  let h := X.height R V
  let r (y : W n) : ℝ := rate R (gam n D (h y)) (Meets R D (cover R T)) (X.F (h y) y) V
  have r1 (y) : r y ≤ 1 := min_le_left _ _
  have rl (i : ℕ) (y : W n) : 0 ≤ rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V :=
    rate_nonneg (gam_pos _ _ _).le _ _ _
  set α : ℝ := #(cover R T) / 2 ^ n
  have hα : (#(cover R T) : ℝ) = α * 2 ^ n := (div_mul_cancel₀ _ m0.ne').symm
  rw [hα] at h1 h2 ⊢
  have h1 : dd n D ≤ α := le_of_mul_le_mul_right h1 m0
  have h2 : α ≤ 1 - dd n D := le_of_mul_le_mul_right (by linarith) m0
  have d0 : 0 < dd n D := exp_pos _
  have dD : dd n D * D ≤ 1 := by
    have : (D : ℝ) ≤ exp ((n : ℝ) / D) := by linarith [B.ratio, add_one_le_exp ((n : ℝ) / D)]
    calc _ ≤ dd n D * exp ((n : ℝ) / D) := by gcongr
      _ = 1 := by rw [dd, ← exp_add]; simp
  have ds : dd n D ≤ 1 / 1000 := by
    have : dd n D * 1000 ≤ dd n D * D := by gcongr; linarith
    linarith
  have d3 : del n D = dd n D ^ 3 := by rw [del, dd, ← exp_nat_mul]; congr 1; push_cast; ring
  have dn : n * dd n D ≤ 1 := by
    have a : (n : ℝ) ≤ exp ((n : ℝ) / D) := B.nd.trans (exp_le_exp.mpr (by linarith [B.ratio]))
    calc _ ≤ exp ((n : ℝ) / D) * dd n D := by gcongr
      _ = 1 := by rw [dd, ← exp_add]; simp
  have α0 : 0 ≤ α := d0.le.trans h1
  let w : ℝ := #{y | h y = 0} / 2 ^ n
  have hw : (#{y | h y = 0} : ℝ) = w * 2 ^ n := (div_mul_cancel₀ _ m0.ne').symm
  have cW : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have split0 : (#{y | h y = 0} : ℝ) + #{y | ¬h y = 0} = 2 ^ n := by
    rw [← cW]; exact_mod_cast card_filter_add_card_filter_not (s := univ) fun y => h y = 0
  have w1 : 99 / 100 ≤ w := (le_div_iff₀ m0).mpr (X.zero_count B.hD hC)
  have g0 : ∑ y with h y = 0, r y ≤ (w * α ^ 2 + 3 * del n D) * 2 ^ n := by
    have a := hF0.2.1 T
    have e : ∑ y with h y = 0, r y = ∑ y with h y = 0,
        rate R (gam n D 0) (Meets R D (cover R T)) (X.F 0 y) V :=
      sum_congr rfl fun y hy => by simp only [r, (mem_filter.mp hy).2]
    rw [e]
    refine a.trans_eq ?_
    change (#{y | h y = 0} : ℝ) * _ + _ = _
    rw [hw, lim, ite_eq_left rfl]; ring
  change ∑ y, r y + _ ≤ _
  by_cases hc : 1 / 4 ≤ α
  · rw [← sum_filter_add_sum_filter_not univ fun y => h y = 0]
    have a : ∑ y with ¬h y = 0, r y ≤ (1 - w) * 2 ^ n := by
      refine (sum_le_card_nsmul _ _ 1 fun y _ => r1 y).trans ?_
      rw [nsmul_eq_mul, mul_one]; linarith
    have b : w * α ^ 2 + 5 * del n D + (1 - w) ≤ α := by
      rw [d3]
      have c1 : 19 / 80 ≤ w * (1 + α) - 1 := by
        have : (99 / 100 : ℝ) * (5 / 4) ≤ w * (1 + α) :=
          mul_le_mul w1 (by linarith) (by norm_num) (by linarith)
        linarith
      have c2 : dd n D * (19 / 80) ≤ (1 - α) * (w * (1 + α) - 1) := by
        refine mul_le_mul (by linarith) c1 (by norm_num) (by linarith)
      have c3 : dd n D ^ 3 ≤ dd n D * (1 / 1000) := by
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_left ?_ d0.le
        calc dd n D ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ d0.le ds 2
          _ ≤ _ := by norm_num
      have c4 : α - (w * α ^ 2 + (1 - w)) = (1 - α) * (w * (1 + α) - 1) := by ring
      linarith
    calc
      _ ≤ (w * α ^ 2 + 3 * del n D) * 2 ^ n + (1 - w) * 2 ^ n + 2 * del n D * 2 ^ n := by gcongr
      _ = (w * α ^ 2 + 5 * del n D + (1 - w)) * 2 ^ n := by ring
      _ ≤ _ := by gcongr
  · have hc := (not_le.mp hc).le
    have fib : ∑ y, r y = ∑ i ∈ range L, ∑ y with h y = i + 1, r y + ∑ y with h y = 0, r y := by
      rw [← sum_range_succ' (fun i => ∑ y with h y = i, r y)]
      exact (sum_fiberwise_of_maps_to (fun y _ =>
        mem_range.mpr (Nat.lt_succ_of_le (X.height_le hC top y))) r).symm
    have each (i) (hi : i ∈ range L) : ∑ y with h y = i + 1, r y ≤
        (tau D i * α ^ 2 + 3 * del n D) * 2 ^ n := by
      have a1 : ∑ y with h y = i + 1, r y ≤ tau D (i + 1) * 2 ^ n := by
        refine (sum_le_card_nsmul _ _ 1 fun y _ => r1 y).trans ?_
        rw [nsmul_eq_mul, mul_one]
        refine le_trans ?_ (X.height_count B.hD hC (Nat.succ_pos i))
        exact Nat.cast_le.mpr (card_le_card fun y hy =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.ge⟩)
      have a2 : ∑ y with h y = i + 1, r y ≤ (lim D (i + 1) α + 3 * del n D) * 2 ^ n := by
        have a := (hF (i + 1) (Nat.succ_pos i) (mem_range.mp hi)).2.1 T
        calc
          _ = ∑ y with h y = i + 1, rate R (gam n D (i + 1)) (Meets R D (cover R T))
              (X.F (i + 1) y) V := sum_congr rfl fun y hy => by simp only [r, (mem_filter.mp hy).2]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨mem_univ _,
              (X.l_le_height R V y).trans (mem_filter.mp hy).2.le⟩) fun y _ _ => rl _ y
          _ ≤ _ := a
          _ ≤ 2 ^ n * lim D (i + 1) α + 3 * del n D * 2 ^ n := by
            have := lim_nonneg D (i + 1) α
            gcongr
            rw [← cW]; exact_mod_cast card_le_univ _
          _ = _ := by ring
      have a3 : 0 ≤ 3 * del n D := mul_nonneg (by norm_num) (exp_pos _).le
      calc
        _ ≤ (min (tau D (i + 1)) (lim D (i + 1) α) + 3 * del n D) * 2 ^ n := by
          rcases min_choice (tau D (i + 1)) (lim D (i + 1) α) with e | e <;> rw [e]
          · exact a1.trans (by gcongr; linarith)
          · exact a2
        _ ≤ _ := by gcongr; exact lim_min B.hD i α
    have tot : ∑ i ∈ range L, ∑ y with h y = i + 1, r y ≤
        (1 / 100 * α ^ 2 + 3 * L * del n D) * 2 ^ n := by
      refine (sum_le_sum each).trans ?_
      rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
      have := tau_sum (D := D) (by have := B.hD; omega) L
      gcongr ?_ * _
      have := mul_le_mul_of_nonneg_right this (sq_nonneg α)
      linarith
    have w2 : w * 2 ^ n ≤ 1 * 2 ^ n := by
      have : (0 : ℝ) ≤ #{y | ¬h y = 0} := Nat.cast_nonneg _
      linarith
    have w2 : w ≤ 1 := le_of_mul_le_mul_right w2 m0
    have hLn : L ≤ n := (Nat.lt_pow_self (by have := B.hD; omega)).le.trans B.hL
    have hLn : (L : ℝ) ≤ n := Nat.cast_le.mpr hLn
    have fin : (1 / 100 * α ^ 2 + 3 * L * del n D) + (w * α ^ 2 + 3 * del n D) + 2 * del n D ≤ α := by
      rw [d3]
      have c1 : (3 * (L : ℝ) + 5) * dd n D ≤ 4 := by
        have : (L : ℝ) * dd n D ≤ n * dd n D := mul_le_mul_of_nonneg_right hLn d0.le
        calc _ = 3 * ((L : ℝ) * dd n D) + 5 * dd n D := by ring
          _ ≤ _ := by linarith
      have c2 : (3 * (L : ℝ) + 5) * dd n D ^ 3 ≤ 4 / 1000 * dd n D := by
        calc _ = (3 * (L : ℝ) + 5) * dd n D * (dd n D * dd n D) := by ring
          _ ≤ 4 * (1 / 1000 * dd n D) := mul_le_mul c1 (mul_le_mul_of_nonneg_right ds d0.le)
            (mul_nonneg d0.le d0.le) (by norm_num)
          _ = _ := by ring
      have c3 : w * α ^ 2 ≤ 1 * α ^ 2 := mul_le_mul_of_nonneg_right w2 (sq_nonneg α)
      have c4 : α ^ 2 ≤ 1 / 4 * α := by rw [sq]; exact mul_le_mul_of_nonneg_right hc α0
      have c5 : (1 / 100 * α ^ 2 + 3 * L * dd n D ^ 3) + (w * α ^ 2 + 3 * dd n D ^ 3) +
          2 * dd n D ^ 3 = 1 / 100 * α ^ 2 + w * α ^ 2 + (3 * (L : ℝ) + 5) * dd n D ^ 3 := by ring
      rw [c5]
      linarith
    rw [fib]
    calc
      _ ≤ (1 / 100 * α ^ 2 + 3 * L * del n D) * 2 ^ n + (w * α ^ 2 + 3 * del n D) * 2 ^ n +
          2 * del n D * 2 ^ n := by gcongr
      _ = ((1 / 100 * α ^ 2 + 3 * L * del n D) + (w * α ^ 2 + 3 * del n D) + 2 * del n D) * 2 ^ n := by
        ring
      _ ≤ _ := by gcongr

end SpanningCube
