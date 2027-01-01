import Conjectures.ExcursionCoverage.Renewal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Uniform bounds for the symmetric binomial law -/

namespace ExcursionCoverage

lemma U_sq_bd (m : ℕ) : U m ^ 2 * (m + 1) ≤ 2 := by
  have h1 := U_sq_le m
  have h2 := U_le_one m
  have h3 := U_pos m
  have h4 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  nlinarith

lemma choose_le (j i : ℕ) : (j.choose i : ℝ) ≤ 2 ^ j * (2 / √(j + 1)) := by
  have key : ∀ m : ℕ, ∀ y : ℝ, 0 < y → y ≤ 2 * m + 2 → U m ≤ 2 / √y := by
    intro m y hy h
    rw [le_div_iff₀ (Real.sqrt_pos.2 hy)]
    refine le_of_sq_le_sq ?_ two_pos.le
    rw [mul_pow, Real.sq_sqrt hy.le]
    have := U_sq_bd m
    have h2 : 0 ≤ U m ^ 2 := sq_nonneg _
    nlinarith
  have hc : ∀ m i : ℕ, ((2 * m).choose i : ℝ) ≤ 4 ^ m * U m := fun m i => by
    have : (4 : ℝ) ^ m * U m = m.centralBinom := by unfold U; field_simp
    rw [this]; exact_mod_cast Nat.choose_le_centralBinom i m
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · refine (hc m i).trans ?_
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have := key m (((2 * m : ℕ) : ℝ) + 1) (by positivity) (by push_cast; linarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · have h1 : ((2 * m + 1).choose i : ℝ) ≤ 2 * (4 ^ m * U m) := by
      cases i with
      | zero =>
        have := hc m 0; simp at *; linarith [show (0 : ℝ) ≤ 4 ^ m * U m from by
          have := U_pos m; positivity]
      | succ i =>
        rw [Nat.choose_succ_succ]; push_cast
        have := hc m i; have := hc m (i + 1); simp only [Nat.succ_eq_add_one]; linarith
    refine h1.trans ?_
    have h2 := key m (((2 * m + 1 : ℕ) : ℝ) + 1) (by positivity) (by push_cast; linarith)
    rw [pow_succ, pow_mul]
    have h3 : (4 : ℝ) ^ m * U m ≤ 4 ^ m * (2 / √(((2 * m + 1 : ℕ) : ℝ) + 1)) := by gcongr
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith

lemma choose_ratio (m R : ℕ) (hR : 4 * R ≤ m) (hm : 0 < m) : ∀ r ≤ R,
    (m.centralBinom : ℝ) * Real.exp (-(4 * R / m)) ^ r ≤ (2 * m).choose (m + r) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro r
  induction r with
  | zero => intro _; simp [Nat.centralBinom]
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 : ((2 * m).choose (m + (r + 1)) : ℝ) * (m + r + 1) = (2 * m).choose (m + r) * (m - r) := by
      have := Nat.choose_succ_right_eq (2 * m) (m + r)
      have h3 : 2 * m - (m + r) = m - r := by omega
      rw [h3] at this
      have h4 : ((m - r : ℕ) : ℝ) = m - r := Nat.cast_sub (by omega)
      rw [← h4]; exact_mod_cast this
    have h5 : Real.exp (-(4 * R / m)) ≤ (m - r) / (m + r + 1) := by
      set y : ℝ := 2 * R / m with hy
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 / 2 := by
        rw [hy, div_le_iff₀ hm']
        have : (4 * R : ℝ) ≤ m := by exact_mod_cast hR
        linarith
      have e1 : Real.exp (-(4 * R / m)) ≤ 1 - y := by
        have e2 := Real.add_one_le_exp (2 * y)
        have e3 : -(4 * (R : ℝ) / m) = -(2 * y) := by rw [hy]; ring
        rw [e3, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ e2
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      refine e1.trans ?_
      have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
      rw [le_div_iff₀ (by positivity)]
      have : y * m = 2 * R := by rw [hy]; field_simp
      have : 0 ≤ y * (r + 1) := by positivity
      nlinarith
    rw [pow_succ]
    have h6 : (0 : ℝ) < m + r + 1 := by positivity
    have h7 : ((2 * m).choose (m + (r + 1)) : ℝ) = (2 * m).choose (m + r) * ((m - r) / (m + r + 1)) := by
      field_simp; linarith
    rw [h7, ← mul_assoc]
    have := Real.exp_pos (-(4 * (R : ℝ) / m))
    gcongr

/-- A local lower bound in the central range. -/
lemma choose_ge (A : ℝ) : ∃ c > 0, ∃ j0 : ℕ, ∀ j ≥ j0, ∀ i : ℕ,
    |(i : ℝ) - j / 2| ≤ A * √j → 2 ^ j * (c / √j) ≤ j.choose i := by
  -- the even case, with distance `r` from the centre
  have heven : ∀ (m r : ℕ) (D : ℝ), 0 < m → 4 * r ≤ m → (r : ℝ) ^ 2 ≤ D * m →
      (4 : ℝ) ^ m * (Real.exp (-(4 * D)) / √(4 * (m + 1 / 2))) ≤ (2 * m).choose (m + r) := by
    intro m r D hm hr hD
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine le_trans ?_ (choose_ratio m r hr hm r le_rfl)
    have h1 : (m.centralBinom : ℝ) = 4 ^ m * U m := by unfold U; field_simp
    have h2 : 1 / √(4 * ((m : ℝ) + 1 / 2)) ≤ U m := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
      refine le_of_sq_le_sq ?_ (by have := U_pos m; positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h3 := U_sq_ge m
      have h4 : (1 : ℝ) / 4 ≤ 1 / Real.pi := by
        apply one_div_le_one_div_of_le Real.pi_pos; linarith [Real.pi_le_four]
      nlinarith
    have h5 : Real.exp (-(4 * D)) ≤ Real.exp (-(4 * r / m)) ^ r := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (r : ℝ) * -(4 * r / m) = -(4 * (r ^ 2 / m)) := by ring
      rw [this, neg_le_neg_iff]
      gcongr
      rwa [div_le_iff₀ hm']
    rw [h1, mul_assoc]
    gcongr
    calc _ = 1 / √(4 * ((m : ℝ) + 1 / 2)) * Real.exp (-(4 * D)) := by ring
      _ ≤ _ := by have := U_pos m; gcongr
  set D := 3 * (A + 1) ^ 2 with hD
  refine ⟨Real.exp (-(4 * D)) / 4, by positivity, max 4 (⌈(256 * (A + 1) ^ 2)⌉₊), fun j hj i hi => ?_⟩
  have hj4 : 4 ≤ j := (le_max_left _ _).trans hj
  have hjA : 256 * (A + 1) ^ 2 ≤ j :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hj)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set m := j / 2 with hm
  have hm0 : 0 < m := by omega
  have hj1 : 2 * m ≤ j := by omega
  have hj2 : j ≤ 2 * m + 1 := by omega
  have hj1' : 2 * (m : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hj2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hsj : 1 ≤ √(j : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ j))
  have hdist : |(i : ℝ) - m| ≤ (A + 1) * √j := by
    have : |(m : ℝ) - j / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |(i : ℝ) - m| ≤ |(i : ℝ) - j / 2| + |(m : ℝ) - j / 2| := by
          rw [abs_sub_comm (m : ℝ)]; exact abs_sub_le _ _ _
      _ ≤ A * √j + 1 := add_le_add hi this
      _ ≤ _ := by linarith
  have hsq : ((i : ℝ) - m) ^ 2 ≤ (A + 1) ^ 2 * j := by
    rw [← sq_abs]
    calc _ ≤ ((A + 1) * √j) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hjpos.le]
  obtain ⟨r, hr, hir⟩ : ∃ r : ℕ, (r : ℝ) ^ 2 = ((i : ℝ) - m) ^ 2 ∧
      ((2 * m).choose i : ℝ) = (2 * m).choose (m + r) ∨ 2 * m < i := by
    rcases le_total m i with h | h
    · refine ⟨i - m, Or.inl ⟨by rw [Nat.cast_sub h], by rw [Nat.add_sub_cancel' h]⟩⟩
    · refine ⟨m - i, Or.inl ⟨by rw [Nat.cast_sub h]; ring, ?_⟩⟩
      rw [← Nat.choose_symm_of_eq_add (show 2 * m = i + (m + (m - i)) by omega)]
  · have h4r : 4 * r ≤ m := by
      have h1 : (4 * (r : ℝ)) ^ 2 ≤ m ^ 2 := by
        have : (256 * (A + 1) ^ 2) * j ≤ j * j := by gcongr
        have h3 : (j : ℝ) ≤ 4 * m := by linarith
        have h2 : (j : ℝ) * j ≤ (4 * m) * (4 * m) := by gcongr
        have : (r : ℝ) ^ 2 * 256 ≤ 4 * m * (4 * m) := by rw [hr]; nlinarith
        nlinarith [sq_nonneg (m : ℝ)]
      have := le_of_sq_le_sq h1 (by positivity)
      exact_mod_cast this
    have h1 := heven m r D hm0 h4r (by
      rw [hr, hD]; refine hsq.trans ?_
      have : (j : ℝ) ≤ 3 * m := by linarith
      nlinarith [sq_nonneg (A + 1)])
    rw [← hir] at h1
    have h2 : ((2 * m).choose i : ℝ) ≤ j.choose i := by
      exact_mod_cast Nat.choose_le_choose i hj1
    refine le_trans ?_ (h1.trans h2)
    have h3 : (2 : ℝ) ^ j ≤ 2 * 4 ^ m := by
      calc (2 : ℝ) ^ j ≤ 2 ^ (2 * m + 1) := by gcongr; norm_num
        _ = _ := by rw [pow_succ, pow_mul]; norm_num; ring
    have h4 : √(4 * ((m : ℝ) + 1 / 2)) ≤ 2 * √j := by
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le]
      gcongr; linarith
    have hpos : 0 < √(4 * ((m : ℝ) + 1 / 2)) := Real.sqrt_pos.2 (by positivity)
    calc _ ≤ 2 * 4 ^ m * (Real.exp (-(4 * D)) / 4 / √j) := by gcongr
      _ = 4 ^ m * (Real.exp (-(4 * D)) / (2 * √j)) := by field_simp; ring
      _ ≤ _ := by gcongr
  · exfalso
    have : (2 * (m : ℝ)) < i := by exact_mod_cast ‹2 * m < i›
    have h1 : (m : ℝ) ^ 2 < ((i : ℝ) - m) ^ 2 := by gcongr; linarith
    have h3 : (j : ℝ) ≤ 4 * m := by linarith
    nlinarith

/-- The variance of the symmetric binomial law. -/
lemma binom_var (j : ℕ) : (Finset.range (j + 1)).sum (fun i : ℕ => (j.choose i : ℝ) * ((i : ℝ) - j / 2) ^ 2) =
    (2 : ℝ) ^ j * ((j : ℝ) / 4) := by
  have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.variance ℝ j)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    bernsteinPolynomial, Polynomial.eval_one, nsmul_eq_mul] at h
  have h2 : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i : ℝ) - j / 2) ^ 2 =
      2 ^ j * ((j * (1 / 2) - i) ^ 2 * (j.choose i * (1 / 2) ^ i * (1 - 1 / 2) ^ (j - i))) := by
    intro i hi
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    have : (1 / 2 : ℝ) ^ i * (1 - 1 / 2) ^ (j - i) = (1 / 2) ^ j := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hi']
    have h3 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    calc _ = (j.choose i : ℝ) * ((i : ℝ) - j / 2) ^ 2 * (2 ^ j * (1 / 2) ^ j) := by rw [h3, mul_one]
      _ = _ := by rw [← this]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h]; ring

lemma binom_tail (j : ℕ) : ∑ i ∈ (Finset.range (j + 1)).filter fun i : ℕ => √j < |(i : ℝ) - j / 2|,
    (j.choose i : ℝ) ≤ 2 ^ j / 4 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [Finset.filter_singleton]
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (j : ℝ) * ∑ i ∈ (Finset.range (j + 1)).filter fun i : ℕ => √j < |(i : ℝ) - j / 2|,
      (j.choose i : ℝ) ≤ 2 ^ j * (j / 4) := by
    rw [← binom_var, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => by positivity)
    rw [Finset.mem_filter] at hi
    have : (j : ℝ) ≤ ((i : ℝ) - j / 2) ^ 2 := by
      rw [← sq_abs, ← Real.sq_sqrt hj'.le]
      have := Real.sqrt_nonneg (j : ℝ)
      gcongr
      rw [Real.sq_sqrt hj'.le]; exact hi.2.le
    rw [mul_comm]; gcongr
  have h2 : (2 : ℝ) ^ j * (j / 4) = j * (2 ^ j / 4) := by ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 hj'

/-- If a window of width `√k` around `w` carries binomial mass, so does the window `(w-1, w]`. -/
lemma binom_window (A e : ℝ) (hA : 0 < A) (he : 0 < e) : ∃ K > 0, ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
    ∀ j < k, ∀ w : ℝ,
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (if |w - i| ≤ A * √k then 1 else 0) ≤
      2 ^ j / 4 + K * √k * (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if 0 < w - i ∧ w - i ≤ 1 then 1 else 0)) +
      2 ^ j * (if (j : ℝ) + 1 ≤ e * k then 1 else 0) := by
  -- the central range has width `A' √j`
  set A' := (A + 2) * (2 / √e) with hA'
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨c, hc, j0, hlow⟩ := choose_ge A'
  refine ⟨1 / c, by positivity, max (⌈((j0 : ℝ) + 1) / e⌉₊) (⌈(16 * (A + 2) ^ 2 + 2) / (e ^ 2) + 2 / e⌉₊) + 1,
    fun k hk j hjk w => ?_⟩
  have hk1 : ((j0 : ℝ) + 1) / e ≤ k := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans (Nat.le_succ _)).trans hk)
  have hk2 : (16 * (A + 2) ^ 2 + 2) / (e ^ 2) + 2 / e ≤ k := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (Nat.le_succ _)).trans hk)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkpos
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have hL : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (if |w - i| ≤ A * √k then 1 else 0) ≤
      2 ^ j := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> simp
  have hR : 0 ≤ 1 / c * √k * (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if 0 < w - i ∧ w - i ≤ 1 then 1 else 0)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    split_ifs <;> simp
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  by_cases hje : (j : ℝ) + 1 ≤ e * k
  · rw [ite_eq_left hje, mul_one]; linarith
  rw [ite_eq_right hje, mul_zero, add_zero]
  push Not at hje
  have hjj0 : j0 ≤ j := by
    have : (j0 : ℝ) + 1 ≤ e * k := by rw [div_le_iff₀ he] at hk1; linarith
    have : (j0 : ℝ) < j := by linarith
    exact_mod_cast this.le
  have hjek : e * k / 2 ≤ j := by
    have : 2 / e ≤ k := by
      have : 0 ≤ (16 * (A + 2) ^ 2 + 2) / (e ^ 2) := by positivity
      linarith
    rw [div_le_iff₀ he] at this; linarith
  have hjpos : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hjek
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
  have hsjk : √(j : ℝ) ≤ √k := Real.sqrt_le_sqrt hjk'
  have hskj : √(k : ℝ) ≤ 2 / √e * √j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hse, ← Real.sqrt_mul hkpos.le]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hjpos.le]; nlinarith
  by_cases hex : ∃ i ∈ Finset.range (j + 1), |w - i| ≤ A * √k ∧ |(i : ℝ) - j / 2| ≤ √j
  · obtain ⟨i, -, h1, h2⟩ := hex
    have h3 : |w - j / 2| ≤ (A + 1) * √k := by
      have := abs_add_le (w - i) ((i : ℝ) - j / 2)
      rw [sub_add_sub_cancel] at this; linarith
    have hsk1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ k))
    have h4 : (A + 2) * √k ≤ j / 2 := by
      have e1 : (A + 2) * √k ≤ e * k / 4 := by
        have e2 : 16 * (A + 2) ^ 2 ≤ e ^ 2 * k := by
          have e3 : (16 * (A + 2) ^ 2 + 2) / (e ^ 2) ≤ k := by
            have : 0 ≤ 2 / e := by positivity
            linarith
          rw [div_le_iff₀ (by positivity)] at e3; linarith
        have e4 : 4 * (A + 2) ≤ e * √k := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [mul_pow, mul_pow, Real.sq_sqrt hkpos.le]; linarith
        calc _ = 4 * (A + 2) * √k / 4 := by ring
          _ ≤ e * √k * √k / 4 := by gcongr
          _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hkpos.le]
      linarith
    have h3' := abs_le.1 h3
    obtain ⟨i', hi1, hi2⟩ : ∃ i' : ℕ, 0 < w - i' ∧ w - i' ≤ 1 := by
      have hw : 0 < w := by nlinarith
      refine ⟨⌈w⌉₊ - 1, ?_, ?_⟩
      · have h5 := Nat.ceil_lt_add_one hw.le
        have h6 : 1 ≤ ⌈w⌉₊ := Nat.one_le_ceil_iff.2 hw
        rw [Nat.cast_sub h6]; push_cast; linarith
      · have h5 := Nat.le_ceil w
        have h6 : 1 ≤ ⌈w⌉₊ := Nat.one_le_ceil_iff.2 hw
        rw [Nat.cast_sub h6]; push_cast; linarith
    have h7 : |(i' : ℝ) - j / 2| ≤ (A + 2) * √k := by rw [abs_le]; constructor <;> linarith
    have h8 : i' ∈ Finset.range (j + 1) := by
      rw [Finset.mem_range]
      have := (abs_le.1 h7).2
      have : (i' : ℝ) ≤ j := by linarith
      have : i' ≤ j := by exact_mod_cast this
      omega
    have h9 : 2 ^ j * (c / √k) ≤ j.choose i' := by
      refine le_trans ?_ (hlow j hjj0 i' ?_)
      · have : 0 < √(j : ℝ) := Real.sqrt_pos.2 hjpos
        gcongr
      · refine h7.trans ?_
        rw [hA', mul_assoc]; gcongr
    have h10 : (j.choose i' : ℝ) ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if 0 < w - i ∧ w - i ≤ 1 then 1 else 0) := by
      have := Finset.single_le_sum (f := fun i : ℕ =>
        (j.choose i : ℝ) * (if 0 < w - i ∧ w - i ≤ 1 then 1 else 0))
        (fun i _ => by split_ifs <;> simp) h8
      simpa [hi1, hi2] using this
    have h11 : (2 : ℝ) ^ j = 1 / c * √k * (2 ^ j * (c / √k)) := by field_simp
    have h12 : 1 / c * √k * (2 ^ j * (c / √k)) ≤ 1 / c * √k * (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if 0 < w - i ∧ w - i ≤ 1 then 1 else 0)) := by
      gcongr; exact h9.trans h10
    linarith
  · push Not at hex
    have : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (if |w - i| ≤ A * √k then 1 else 0) ≤
        ∑ i ∈ (Finset.range (j + 1)).filter fun i : ℕ => √j < |(i : ℝ) - j / 2|,
          (j.choose i : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : |w - i| ≤ A * √k
      · rw [ite_eq_left h, ite_eq_left (hex i hi h), mul_one]
      · rw [ite_eq_right h, mul_zero]; split_ifs <;> simp
    linarith [binom_tail j]

/-- The inverse moment of a binomial variable. -/
lemma mix_sum {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (q : ℕ) :
    ∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ) * p ^ x.1 * r ^ x.2 * (1 / (x.1 + 1)) ≤
      (p + r) ^ (q + 1) / ((q + 1) * p) := by
  rw [le_div_iff₀ (by positivity), add_pow, Finset.sum_range_succ', Finset.sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    (le_add_of_nonneg_right (by positivity))
  have h1 : ((q + 1).choose (i + 1) : ℝ) * (i + 1) = (q + 1) * q.choose i := by
    exact_mod_cast (Nat.add_one_mul_choose_eq q i).symm
  have h2 : ((q + 1).choose (i + 1) : ℝ) = (q + 1) * q.choose i / (i + 1) := by
    rw [← h1]; field_simp
  rw [Nat.add_sub_add_right, h2, pow_succ]
  apply le_of_eq; field_simp

lemma mix_total (p r : ℝ) (q : ℕ) :
    ∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ) * p ^ x.1 * r ^ x.2 = (p + r) ^ q := by
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mix_sqrt {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (q : ℕ) :
    ∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ) * p ^ x.1 * r ^ x.2 * (1 / √(x.1 + 1)) ≤
      (p + r) ^ q / √(q + 1) * ((p + r) / p + 1) := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  have hsq : 0 < √((q : ℝ) + 1) := Real.sqrt_pos.2 hq
  have h1 : ∀ y : ℝ, 0 < y → 1 / √y ≤ √((q : ℝ) + 1) * (1 / y) + 1 / √((q : ℝ) + 1) := by
    intro y hy
    have hy' : 0 < √y := Real.sqrt_pos.2 hy
    have e : 1 / y = 1 / √y * (1 / √y) := by
      rw [← mul_div_mul_comm, one_mul, Real.mul_self_sqrt hy.le]
    rw [e]
    set u := 1 / √y with hu
    have hu0 : 0 < u := by positivity
    set t := √((q : ℝ) + 1)
    have : u * t ≤ t * t * (u * u) + 1 := by nlinarith [sq_nonneg (t * u - 1)]
    have h3 : t * (u * u) + 1 / t = (t * t * (u * u) + 1) / t := by field_simp
    rw [h3, le_div_iff₀ hsq]; exact this
  calc _ ≤ ∑ x ∈ Finset.antidiagonal q, ((q.choose x.1 : ℝ) * p ^ x.1 * r ^ x.2 * (1 / (x.1 + 1)) *
        √((q : ℝ) + 1) + (q.choose x.1 : ℝ) * p ^ x.1 * r ^ x.2 * (1 / √((q : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [mul_assoc _ (1 / ((x.1 : ℝ) + 1)), ← mul_add]
        gcongr
        rw [mul_comm]; exact h1 _ (by positivity)
    _ ≤ (p + r) ^ (q + 1) / ((q + 1) * p) * √((q : ℝ) + 1) + (p + r) ^ q * (1 / √((q : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mix_total]
        gcongr; exact mix_sum hp hr q
    _ = _ := by
        have : ((q : ℝ) + 1) = √((q : ℝ) + 1) * √((q : ℝ) + 1) := (Real.mul_self_sqrt hq.le).symm
        rw [pow_succ]
        nth_rw 1 [this]
        field_simp

end ExcursionCoverage
