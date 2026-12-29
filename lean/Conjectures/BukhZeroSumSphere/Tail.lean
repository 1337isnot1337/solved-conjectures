import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.BukhZeroSumSphere.Scalars

/-!
# Asymptotic estimates for the eigenvalues

For degrees up to a multiple of `log d` the eigenvalue at inner product `t` is close to `t ^ j`,
and in larger degrees it is at most `5 / d ^ 10` in absolute value.
-/

noncomputable section

open Finset

namespace BukhZeroSumSphere

theorem mom_nonneg (k i : ℕ) : 0 ≤ mom k i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [mom]
    | 1 => simp [mom]
    | i + 2 => rw [mom]; exact mul_nonneg (by positivity) (ih i (by lia))

theorem mom_even_le {k : ℕ} (hk : 0 < k) (l : ℕ) :
    mom k (2 * l) * (2 ^ l * l.factorial * k ^ l) ≤ (2 * l).factorial := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction l with
  | zero => simp [mom]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, mom, Nat.factorial_succ (2 * l + 1),
      Nat.factorial_succ (2 * l), Nat.factorial_succ l]
    push_cast
    have h1 : (2 * l + 1 : ℝ) / (k + 2 * l) ≤ (2 * l + 1) / k :=
      div_le_div_of_nonneg_left (by positivity) hk' (by linarith [Nat.cast_nonneg (α := ℝ) l])
    calc _ ≤ (2 * l + 1 : ℝ) / k * mom k (2 * l) *
          (2 ^ (l + 1) * ((l + 1) * l.factorial) * k ^ (l + 1)) := by
          gcongr; exact mom_nonneg _ _
      _ = (2 * l + 1) * (2 * l + 2) * (mom k (2 * l) * (2 ^ l * l.factorial * k ^ l)) := by
          field_simp; ring
      _ ≤ (2 * l + 1) * (2 * l + 2) * (2 * l).factorial := by gcongr
      _ = _ := by ring

theorem sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ l ∈ range N, (f (2 * l) + f (2 * l + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The eigenvalue is close to `t ^ j` when `j ^ 2` is small compared with `k t ^ 2`. -/
theorem qev_near {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (j : ℕ) :
    |qev k t j - t ^ j| ≤ t ^ j * (Real.exp ((j : ℝ) ^ 2 / (2 * k * t ^ 2)) - 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set x := (j : ℝ) ^ 2 / (2 * k * t ^ 2) with hx
  let a : ℕ → ℝ := fun i => j.choose i * t ^ (j - i) * (-(1 - t ^ 2)) ^ (i / 2) * mom k i
  have h1 : qev k t j = ∑ l ∈ range (j + 1), a (2 * l) := by
    have h2 : ∑ i ∈ range (2 * (j + 1)), a i = qev k t j := by
      rw [qev]
      refine (sum_subset (range_mono (by lia)) fun i _ hi => ?_).symm
      have : j < i := by simpa using hi
      simp [a, Nat.choose_eq_zero_of_lt this]
    rw [← h2, sum_range_two_mul]
    refine sum_congr rfl fun l _ => ?_
    simp [a, mom_odd k (odd_two_mul_add_one l)]
  have h3 (l : ℕ) : |a (2 * l)| ≤ t ^ j * (x ^ l / l.factorial) := by
    by_cases hl : 2 * l ≤ j
    · have h4 : |(-(1 - t ^ 2)) ^ l| ≤ 1 := by
        rw [abs_pow, abs_neg]
        refine pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      have h5 : (j.choose (2 * l) : ℝ) * (2 * l).factorial ≤ j ^ (2 * l) := by
        have := Nat.choose_le_pow_div (α := ℝ) (2 * l) j
        rwa [le_div_iff₀ (by positivity)] at this
      have h6 := mom_even_le hk l
      have h7 : (j.choose (2 * l) : ℝ) * mom k (2 * l) ≤
          j ^ (2 * l) / (2 ^ l * l.factorial * k ^ l) := by
        rw [le_div_iff₀ (by positivity)]
        calc _ = (j.choose (2 * l) : ℝ) * (mom k (2 * l) * (2 ^ l * l.factorial * k ^ l)) := by ring
          _ ≤ j.choose (2 * l) * (2 * l).factorial := by gcongr
          _ ≤ _ := h5
      have h8 : t ^ j * (x ^ l / l.factorial) =
          t ^ (j - 2 * l) * (j ^ (2 * l) / (2 ^ l * l.factorial * k ^ l)) := by
        have h9 : t ^ j = t ^ (j - 2 * l) * t ^ (2 * l) := by rw [← pow_add]; congr 1; lia
        rw [h9, hx, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        field_simp
      rw [h8]
      simp only [a]
      rw [Nat.mul_div_cancel_left l two_pos, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (mom_nonneg _ _), Nat.abs_cast, abs_of_pos (pow_pos ht _)]
      calc _ ≤ (j.choose (2 * l) : ℝ) * t ^ (j - 2 * l) * 1 * mom k (2 * l) := by
            gcongr; exact mom_nonneg _ _
        _ = t ^ (j - 2 * l) * (j.choose (2 * l) * mom k (2 * l)) := by ring
        _ ≤ _ := by gcongr
    · have : j.choose (2 * l) = 0 := Nat.choose_eq_zero_of_lt (by lia)
      simp only [a, this, Nat.cast_zero, zero_mul, abs_zero]
      positivity
  have h4 : a (2 * 0) = t ^ j := by simp [a, mom]
  rw [h1, sum_range_succ', h4, add_sub_cancel_right]
  calc _ ≤ ∑ l ∈ range j, t ^ j * (x ^ (l + 1) / (l + 1).factorial) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => h3 (l + 1))
    _ = t ^ j * (∑ l ∈ range (j + 1), x ^ l / l.factorial - 1) := by
        rw [sum_range_succ', ← mul_sum]; simp
    _ ≤ _ := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ x by positivity) (j + 1)
        gcongr

theorem exp_sub_one_le {x : ℝ} (hx : x ≤ 1 / 3) : Real.exp x - 1 ≤ 1 / 2 := by
  have h1 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h1
  have h2 := inv_anti₀ (by linarith) h1
  rw [inv_inv] at h2
  have h3 : (-x + 1)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- The eigenvalues in all degrees above `M` are small when those in degrees `M` and `M + 1` are
close to the powers. -/
theorem qev_tail {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 ≤ 1 / 2) {M : ℕ}
    (hM : qev k t M ∈ Set.Icc (t ^ M / 2) (3 / 2 * t ^ M))
    (hM' : qev k t (M + 1) ∈ Set.Icc (t ^ (M + 1) / 2) (3 / 2 * t ^ (M + 1))) {l : ℕ}
    (hl : M ≤ l) : |qev k t (l + 1)| ≤ 5 * t ^ M := by
  have h1 := qev_sq_le hk t hl
  have ht1 : t ≤ 1 := by nlinarith
  have hp : 0 < t ^ M := pow_pos ht M
  have h2 : qev k t (M + 1) ≤ 3 / 2 * t ^ M := by
    refine hM'.2.trans ?_
    rw [pow_succ]; nlinarith
  have h3 : 0 ≤ qev k t (M + 1) := le_trans (by positivity) hM'.1
  have h4 : 0 ≤ qev k t M := le_trans (by positivity) hM.1
  have h5 : energy k t M ≤ 9 / 2 * (t ^ M) ^ 2 := by
    have e1 := pow_le_pow_left₀ h3 h2 2
    have e2 := pow_le_pow_left₀ h4 hM.2 2
    rw [energy]
    nlinarith [mul_nonneg (mul_nonneg ht.le h3) h4]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (qev k t (l + 1))]

/-- All eigenvalue estimates for one admissible inner product. -/
theorem qev_estimates {k M : ℕ} {t δ : ℝ} (hk : 0 < k) (ht : 0 < t) (ht2 : t ^ 2 ≤ 1 / 2)
    (hM : ((M + 1 : ℕ) : ℝ) ^ 2 / (2 * k * t ^ 2) ≤ 1 / 3) (hδ : t ^ M ≤ δ) (j : ℕ) :
    (j ≤ M + 1 → qev k t j ∈ Set.Icc (t ^ j / 2) (3 / 2 * t ^ j)) ∧
      (M + 1 ≤ j → |qev k t j| ≤ 5 * δ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht1 : t ≤ 1 := by nlinarith
  have h1 : ∀ j ≤ M + 1, qev k t j ∈ Set.Icc (t ^ j / 2) (3 / 2 * t ^ j) := fun j hj => by
    have h2 := qev_near hk ht ht1 j
    have h3 : (j : ℝ) ^ 2 / (2 * k * t ^ 2) ≤ 1 / 3 := by
      refine le_trans ?_ hM
      have : (j : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast hj
      gcongr
    have h4 := mul_le_mul_of_nonneg_left (exp_sub_one_le h3) (pow_pos ht j).le
    obtain ⟨h5, h6⟩ := abs_le.mp (h2.trans h4)
    constructor <;> linarith
  refine ⟨h1 j, fun hj => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have := qev_tail hk ht ht2 (h1 M (by lia)) (h1 (M + 1) le_rfl) (show M ≤ l + M by lia)
  rw [← add_assoc]
  exact this.trans (by linarith)

section Package

variable {d : ℕ} (hL : 3 ≤ Real.log d) (hd : 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2)
include hL hd

/-- The estimates at the three inner products used for the frames, with `M` about `30 log d`. -/
theorem qev_package {k : ℕ} (hk : (d : ℝ) - 2 ≤ k) {t : ℝ} (ht : 1 / Real.log d ≤ t)
    (ht2 : t ^ 2 ≤ 1 / 2) (j : ℕ) :
    ((j : ℝ) ≤ 30 * Real.log d + 1 → qev k t j ∈ Set.Icc (t ^ j / 2) (3 / 2 * t ^ j)) ∧
      (30 * Real.log d + 1 < j → |qev k t j| ≤ 5 / d ^ 10) := by
  set L := Real.log d with hLdef
  have hL0 : 0 < L := by linarith
  have hL4 : (81 : ℝ) ≤ L ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hL 4
    norm_num at this; exact this
  have hd0 : (0 : ℝ) < d := by linarith
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set M := ⌈30 * L⌉₊ with hM
  have hM1 : 30 * L ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 30 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : ((M + 1 : ℕ) : ℝ) ^ 2 / (2 * k * t ^ 2) ≤ 1 / 3 := by
    have e1 : ((M + 1 : ℕ) : ℝ) ≤ 31 * L := by push_cast; linarith
    have e2 : 1 ≤ t * L := by rwa [div_le_iff₀ hL0] at ht
    have e3 : 1 ≤ (t * L) ^ 2 := one_le_pow₀ e2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc ((M + 1 : ℕ) : ℝ) ^ 2 * 3 ≤ (31 * L) ^ 2 * 3 := by gcongr
      _ = 2883 * L ^ 2 * 1 := by ring
      _ ≤ 2883 * L ^ 2 * (t * L) ^ 2 := by gcongr
      _ = 2883 * L ^ 4 * t ^ 2 := by ring
      _ ≤ (2 * k) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
      _ = _ := by ring
  have h2 : t ^ M ≤ 1 / (d : ℝ) ^ 10 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : (t ^ M) ^ 2 ≤ (1 / 2) ^ M := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) ht2 M
    have e2 : ((1 : ℝ) / 2) ^ M ≤ Real.exp (-(20 * L)) := by
      have e3 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      rw [e3, ← Real.exp_nat_mul, Real.exp_le_exp]
      have := Real.log_two_gt_d9
      nlinarith
    refine (e1.trans e2).trans (le_of_eq ?_)
    rw [Real.exp_neg, show 20 * L = ((20 : ℕ) : ℝ) * L by push_cast; ring, Real.exp_nat_mul, hLdef,
      Real.exp_log hd0]
    field_simp
  have h3 := qev_estimates hk0 ht0 ht2 h1 h2 j
  refine ⟨fun hj => h3.1 ?_, fun hj => ?_⟩
  · have : (j : ℝ) < M + 2 := by linarith
    have : j < M + 2 := by exact_mod_cast this
    lia
  · have e1 : (M : ℝ) < j := hM2.trans hj
    have e2 : M < j := by exact_mod_cast e1
    refine (h3.2 e2).trans (le_of_eq (by ring))

/-- Lower bounds at the inner product `1 / log d`. -/
theorem qev_small_inner {k : ℕ} (hk : (d : ℝ) - 2 ≤ k) :
    (∀ j, -(5 / (d : ℝ) ^ 10) ≤ qev k (1 / Real.log d) j) ∧
      (1 / Real.log d) ^ 2 / 2 ≤ qev k (1 / Real.log d) 2 := by
  have hL0 : 0 < Real.log d := by linarith
  have ht2 : (1 / Real.log d) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le two_pos (by nlinarith)
  have h := qev_package hL hd hk le_rfl ht2
  refine ⟨fun j => ?_, ((h 2).1 (by push_cast; linarith)).1⟩
  rcases le_or_gt (j : ℝ) (30 * Real.log d + 1) with hj | hj
  · have h1 := ((h j).1 hj).1
    have h2 : (0 : ℝ) ≤ (1 / Real.log d) ^ j / 2 := by positivity
    have h3 : (0 : ℝ) ≤ 5 / (d : ℝ) ^ 10 := by positivity
    linarith
  · exact (abs_le.mp ((h j).2 hj)).1

/-- Comparison of the eigenvalues at the inner products `(1 + 1 / log d) / 2` and `1 / √2`. -/
theorem qev_compare {k : ℕ} (hk : (d : ℝ) - 2 ≤ k) (j : ℕ) :
    qev k ((1 + 1 / Real.log d) / 2) j ≤
      6 * Real.exp 31 * qev k (√2)⁻¹ j ^ 2 + 5 / (d : ℝ) ^ 10 := by
  set L := Real.log d with hLdef
  have hL0 : 0 < L := by linarith
  have hr : 1 / L ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL
  have hr0 : 0 < 1 / L := by positivity
  have hc2 : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc0 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hb := qev_package hL hd hk (t := (1 + 1 / L) / 2) (by linarith) (by nlinarith) j
  have hc := qev_package hL hd hk (t := (√2)⁻¹) (by nlinarith) hc2.le j
  have h5 : (0 : ℝ) ≤ 5 / (d : ℝ) ^ 10 := by positivity
  rcases le_or_gt (j : ℝ) (30 * L + 1) with hj | hj
  · have h1 := (hb.1 hj).2
    have h2 := pow_le_pow_left₀ (by positivity) (hc.1 hj).1 2
    have h3 : (((√2)⁻¹ : ℝ) ^ j / 2) ^ 2 = (1 / 2) ^ j / 4 := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, hc2]; norm_num
    have h4 : ((1 + 1 / L) / 2) ^ j ≤ (1 / 2) ^ j * Real.exp 31 := by
      rw [div_eq_mul_one_div, mul_pow, mul_comm]
      gcongr
      calc (1 + 1 / L) ^ j ≤ Real.exp (1 / L) ^ j := by
            gcongr; linarith [Real.add_one_le_exp (1 / L)]
        _ = Real.exp (j * (1 / L)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 31 := by
            rw [Real.exp_le_exp, mul_one_div, div_le_iff₀ hL0]; linarith
    rw [h3] at h2
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * Real.exp 31 by positivity)
    linarith
  · have h1 := (abs_le.mp (hb.2 hj)).2
    have h2 : 0 ≤ 6 * Real.exp 31 * qev k (√2)⁻¹ j ^ 2 := by positivity
    linarith

end Package

end BukhZeroSumSphere
